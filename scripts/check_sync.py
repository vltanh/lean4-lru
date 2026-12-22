"""Check agreement among the manuscript, Lean modules and Palomar entry points."""

import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def lean_file(module):
    return module.replace(".", "/") + ".lean"


def check_statements():
    config = json.loads(read("Palomar/comparator.json"))
    challenge = read(lean_file(config["challenge_module"]))
    solution = read(lean_file(config["solution_module"]))
    prefix, marker, problems = challenge.partition("namespace Paging\n")
    require(marker and prefix.rstrip() == read("Lru/Defs.lean").rstrip(),
            "Challenge definitions differ from Lru/Defs.lean")
    header, marker, proofs = solution.partition("namespace Paging\n")
    require(marker and "import Lru\n" in header and "Palomar.Challenge" not in solution,
            "Solution must import the library independently of Challenge")
    # The proof bodies in Solution occupy one line below each statement.
    statements, holes = re.subn(r" := by sorry$", "", problems, flags=re.M)
    targets, bodies = re.subn(r" :=\n  [^\n]+$", "", proofs, flags=re.M)
    names = re.findall(r"^theorem (\w+)\b", statements, flags=re.M)
    require(statements == targets and holes == bodies == len(names) > 0,
            "Challenge and Solution statements or proof boundaries differ")
    qualified = ["Paging." + name for name in names]
    require(qualified == config["theorem_names"] and len(set(names)) == len(names),
            "Comparator targets differ from Solution theorems")
    _, marker, metadata = read("Palomar/formalization.yaml").partition("  statements:\n")
    require(marker, "Missing alignment statements in formalization.yaml")
    records = re.findall(
        r'^    - source: "([^"]+)"\n      lean: (\S+)\n'
        r'      module: Palomar\.Solution\n      status: proved$', metadata, flags=re.M)
    require([name for _, name in records] == qualified,
            "Palomar alignment differs from Comparator targets")
    tex = read("docs/paper/main.tex")
    labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    sections = tex.split(r"\appendix")[0].count(r"\section{")
    labels.update(f"§{i}" for i in range(1, sections + 1))
    for source, name in records:
        require(source in labels,
                f"Missing manuscript reference {source} for {name}")
    results = read("docs/results.md")
    for name in names:
        require(f"`{name}`" in results, f"Missing result in docs/results.md: {name}")


def check_audit():
    paths = [p.relative_to(ROOT) for p in (ROOT / "Lru").rglob("*.lean")]
    layout = read("docs/layout.md")
    for path in paths:
        require(f"](../{path.as_posix()})" in layout, f"Missing module in layout: {path}")
    library = sorted(".".join(path.with_suffix("").parts) for path in paths)
    modules = ["Lru", *library, "Palomar.Solution"]
    imported = re.findall(r"^import all (\S+)$", read("scripts/Audit.lean"), re.M)
    require(modules == imported, "Audit imports differ from the library and Solution")
    for module in modules:
        source = read(lean_file(module))
        require("Palomar.Challenge" not in source,
                f"Unexpected Challenge dependency in {module}")


def check_links():
    paths = [ROOT / "README.md", *(ROOT / "docs").rglob("*.md"),
             *(ROOT / "experiments").rglob("*.md")]
    for path in paths:
        for link in re.findall(r"\]\(([^)\s]+)\)", read(path)):
            target = urlsplit(link)
            if target.scheme or not target.path:
                continue
            local = (path.parent / unquote(target.path)).resolve()
            require(local.is_relative_to(ROOT) and local.exists(),
                    f"Broken link in {path.relative_to(ROOT)}: {link}")


if __name__ == "__main__":
    check_statements()
    check_audit()
    check_links()
    print("Checked definitions, statements, alignment, audit imports and local links.")
