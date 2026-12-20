"""Rebuild the full SPC experiment or validate and summarize the published CSVs."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import shutil
from statistics import mean
import subprocess as sp
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
SOURCE = "https://skulddata.cs.umass.edu/traces/storage/"
FILES = {name: h for h, name in (s.split() for s in (HERE / "SHA256SUMS").read_text().splitlines())}
BUDGETS = (16, 64, 128, 256, 512, 1024, 2048, 4096, 8192)
POLICIES = "Timeout LRU2 ARC S3FIFO TinyLFU WTinyLFU LRU2full TimeoutScaled LRU".split()
TRACE = "trace,records,zero_bytes,truncated,negative_address,requests,reads,distinct"
RESULT = ("trace,mib,policy,capacity,metadata_bytes,slack_bytes,timeout,requests,misses,"
          "reads,read_misses,post_requests,post_misses,distinct")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def get_raw(work, name):
    path = work / name
    if not path.exists():
        with urllib.request.urlopen(SOURCE + name, timeout=180) as src, \
                tempfile.NamedTemporaryFile(dir=work, delete=False) as tmp:
            shutil.copyfileobj(src, tmp)
        Path(tmp.name).replace(path)
    with path.open("rb") as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    require(h.hexdigest() == FILES[name], f"Incorrect SHA-256 for {path}")
    return path


def rebuild(work, out, jobs):
    work.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        tmp = Path(temp)
        for source in ("parse", "replay"):
            sp.run([os.environ.get("CXX", "c++"), "-O3", "-Wall", "-Wextra", "-std=c++17",
                    HERE / (source + ".cpp"), "-o", tmp / source], check=True)

        def parse(name):
            raw = get_raw(work, name)
            trace = name.split(".")[0]
            with (tmp / trace).open("wb") as f, sp.Popen(["bzcat", raw], stdout=sp.PIPE) as z:
                try:
                    r = sp.run([tmp / "parse"], stdin=z.stdout, stdout=f, stderr=sp.PIPE, check=True)
                finally:
                    z.stdout.close()
                require(z.wait() == 0, name)
            stats = r.stderr.decode().strip()
            print(trace, stats, flush=True)
            return trace + "," + stats

        def replay(task):
            info, mib = task
            trace, *_, unique = info.split(",")
            r = sp.check_output([tmp / "replay", tmp / trace, trace, unique, str(mib)], text=True)
            print(trace, mib, "MiB done", flush=True)
            return r

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            traces = list(pool.map(parse, FILES))
            results = list(pool.map(replay, [(t, m) for t in traces for m in BUDGETS]))
        (out / "traces.csv").write_text("\n".join([TRACE, *traces]) + "\n")
        (out / "results.csv").write_text(RESULT + "\n" + "".join(results))


def charge(p, c, u):
    entries = (u if p == "LRU2full" else 2*c if p in ("ARC", "LRU2")
               else 2*c-c//10 if p == "S3FIFO" else c)
    extra = 4 if p.startswith("LRU2") else 3 if p.endswith("TinyLFU") else 0
    return 4096 + 40*entries + extra*c


def summary(out):
    with (out / "traces.csv").open() as f:
        traces = {r["trace"]: r for r in csv.DictReader(f)}
    require(set(traces) == {n.split(".")[0] for n in FILES}, "missing trace")
    expected = {(t, m, p) for t in traces for m in BUDGETS for p in POLICIES
                if charge(p, 20, int(traces[t]["distinct"])) + 20*4096 <= m*2**20}
    rows = {}
    with (out / "results.csv").open() as f:
        for r in csv.DictReader(f):
            t, p = r.pop("trace"), r.pop("policy")
            a = {k: int(v) for k, v in r.items()}
            m, c, u = a["mib"], a["capacity"], a["distinct"]
            key = t, m, p
            require(key in expected and key not in rows, key)
            require(all(a[k] == int(traces[t][k]) for k in ("requests", "reads", "distinct")), key)
            require(c >= 20 and charge(p, c, u) == a["metadata_bytes"], key)
            require(0 <= a["slack_bytes"] == m*2**20 - 4096*c - charge(p, c, u), key)
            require(4096*(c+1) + charge(p, c+1, u) > m*2**20, key)
            ttl = {"Timeout": 102560, "TimeoutScaled": (102560*(c-1)+2048)//4096}.get(p, 0)
            require(a["timeout"] == ttl, key)
            n, fcount = a["requests"], a["misses"]
            require(u <= fcount <= n and a["post_requests"] == n-n//10, key)
            for k, l in (("reads", "read_misses"), ("post_requests", "post_misses")):
                require(0 <= a[l] <= a[k] <= n and 0 <= fcount-a[l] <= n-a[k], key)
            rows[key] = a
    require(rows.keys() == expected, expected - rows.keys())
    print(len(rows), "rows,", sum(int(t["requests"]) for t in traces.values()), "page requests")
    print("policy      cases   miss %    read %    post %   paired timeout %    timeout W/T/L")
    for policy in POLICIES:
        pairs = [(rows[t, m, "Timeout"], a) for (t, m, p), a in rows.items() if p == policy]
        def rate(j, num="misses", den="requests"):
            return mean(100*pair[j][num]/pair[j][den] for pair in pairs)
        win = sum(a["misses"] < b["misses"] for a, b in pairs)
        tie = sum(a["misses"] == b["misses"] for a, b in pairs)
        print(f"{policy:13} {len(pairs):3} {rate(1):8.3f} {rate(1,'read_misses','reads'):9.3f}"
              f" {rate(1,'post_misses','post_requests'):9.3f} {rate(0):18.3f}"
              f"       {win}/{tie}/{len(pairs)-win-tie}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work-dir", type=Path, default=HERE.parents[1]/"build"/"production")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--summary-only", action="store_true", help="read checked-in results, no downloads")
    args = ap.parse_args()
    if args.summary_only:
        summary(HERE)
    else:
        folder = args.work_dir.resolve() / "reproduced"
        rebuild(args.work_dir.resolve(), folder, args.jobs)
        summary(folder)
        for fname in ("traces.csv", "results.csv"):
            require((folder / fname).read_bytes() == (HERE / fname).read_bytes(), f"{fname} differs")
        print("Both CSVs reproduced byte for byte.")
