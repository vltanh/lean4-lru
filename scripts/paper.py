"""Compare both experiment tables in the AMS source to the archived counts."""
import csv
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXP = ROOT / "experiments"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def table(tex, heading):
    block = tex.split(heading, 1)[1].split(r"\end{tabular}", 1)[0]
    lines = block.split(r"\midrule", 1)[1].splitlines()
    return [[cell.strip() for cell in line.strip().removesuffix(r"\\").split("&")]
            for line in lines if "&" in line]


def simulation(tex):
    rows = table(tex, r"\sub{Finite runs}")
    sims = read(EXP / "simulation.csv")
    require(len(sims) == len(rows) == 6, "expected exactly six simulation rows")
    for i, (data, cells) in enumerate(zip(sims, rows)):
        name = {0: "After warm-up", 3: "From empty"}.get(i, "")
        warm, measured = ("5000000", "20000000") if i < 3 else ("0", "100000000")
        require((data["warmup"], data["measured"]) == (warm, measured), f"window {i}")
        require(cells == [name, data["seed"], data["lru_misses"], data["lru2_misses"],
                          data["stage_misses"]], f"simulation row {i}")
    for subset in (sims[:3], sims[3:]):
        a, b = (sum(int(row[k]) for row in subset) for k in ("lru2_misses", "stage_misses"))
        require(f"{a}/{b}" + r"\simeq" + f"{a/b:.2f}" in tex, "pooled comparison")


def percent(rows):
    fractions = (Fraction(int(row["misses"]), int(row["requests"])) for row in rows)
    return 100 * sum(fractions) / len(rows)


def fmt(rate):
    # Round to the nearest thousandth of one percentage point.
    i = round(rate * 1000)
    return f"{i // 1000}.{i % 1000:03d}"


def production(tex):
    rows = table(tex, r"\label{sec:replay}")
    policies = {"Fixed timeout": "Timeout", "LRU-2, bounded history": "LRU2",
                "ARC": "ARC", "S3-FIFO": "S3FIFO", "TinyLFU with LRU": "TinyLFU",
                "W-TinyLFU": "WTinyLFU", "LRU": "LRU", "Scaled timeout": "TimeoutScaled"}
    data = read(EXP / "production/results.csv")
    require(len(data) == 399, "expected 399 trace results")
    require([r[0] for r in rows] == list(policies), "policy rows")
    fixed = {(r["trace"], r["mib"]): r for r in data if r["policy"] == "Timeout"}
    require(len(fixed) == 45, "timeout cases")
    for name, *cells in rows:
        group = [r for r in data if r["policy"] == policies[name]]
        financial = [r for r in group if r["trace"].startswith("Financial")]
        search = [r for r in group if r["trace"].startswith("WebSearch")]
        require((len(group),len(financial),len(search)) == (45,18,27), name)
        rates = [percent(financial), percent(search), percent(group)]
        for num, den in [("read_misses", "reads"), ("post_misses", "post_requests")]:
            rates.append(100 * sum(Fraction(int(r[num]), int(r[den])) for r in group)/len(group))
        wins = sum(int(fixed[r["trace"], r["mib"]]["misses"]) < int(r["misses"]) for r in group)
        expected = [fmt(x) for x in rates] + ["n/a" if policies[name] == "Timeout" else str(wins)]
        require(cells == expected, f"{name} expected {expected}, found {cells}")
    full = [r for r in data if r["policy"] == "LRU2full"]
    paired = [fixed[r["trace"], r["mib"]] for r in full]
    require(len(full) == 39, "full-history paired cases")
    for values in (full, paired):
        require(f"{float(percent(values)):.2f}" + r"\%" in tex, "paired mean")
    traces = read(EXP / "production/traces.csv")
    require(f"{sum(int(r['requests']) for r in traces):,}" in tex, "page references")


if __name__ == "__main__":
    source = (ROOT / "docs/paper/main.tex").read_text(encoding="utf-8")
    simulation(source)
    production(source)
    print("Verified the simulation and production tables against the archived CSV files.")
