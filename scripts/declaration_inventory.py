"""Inventory of the public declarations of the Lean library, in source order.

Usage: python3 scripts/declaration_inventory.py [--write] [--env FILE]
--write regenerates AxiomAudit.lean.  --env takes the output of
`lake env lean scripts/EnvironmentInventory.lean` and compares the declarations of the compiled
environment, by name, with AxiomAudit.lean and with the names annotated in the paper.  Without
--env only the source text is inspected, which is a preliminary check.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "HilbertInverseGenerator"
MODULES = re.findall(rf"^import {LIB}\.(\w+)", (ROOT / f"{LIB}.lean").read_text(), re.M)
DECL = re.compile(r"^(?:noncomputable\s+)?(?:theorem|def|structure|abbrev)\s+([^\s:({\[]+)", re.M)


def main():
    names = []
    audit = [f"import {LIB}\n"]
    for mod in MODULES:
        found = [f"{LIB}.{n}" for n in DECL.findall((ROOT / LIB / f"{mod}.lean").read_text())]
        names += found
        audit.append(f"\n-- {mod} ({len(found)} declarations)\n")
        audit += [f"#print axioms {n}\n" for n in found]
        print(f"{mod}: {len(found)}")
    if "--write" in sys.argv:
        (ROOT / "AxiomAudit.lean").write_text("".join(audit))
    audited = re.findall(r"^#print axioms (\S+)", (ROOT / "AxiomAudit.lean").read_text(), re.M)
    paper = "\n".join(p.read_text() for p in (ROOT / "paper").glob("*.tex"))
    cited = {f"{LIB}.{n}" for n in re.findall(r"\\lean\{([^}#]+)\}", paper)} - {f"{LIB}.{LIB}"}
    ok = set(names) == set(audited) == cited and len(names) == len(audited) == len(set(names))
    print("library:", len(names), "audit:", len(audited), "paper:", len(cited))
    print("not in paper:", sorted(set(names) - cited), "unknown in paper:", sorted(cited - set(names)))
    if "--env" in sys.argv:
        lines = Path(sys.argv[sys.argv.index("--env") + 1]).read_text().splitlines()
        env = {ln[4:].strip() for ln in lines if ln.startswith("env ")}
        print("environment:", len(env))
        print("environment - audit:", sorted(env - set(audited)), "audit - environment:", sorted(set(audited) - env))
        print("environment - paper:", sorted(env - cited), "paper - environment:", sorted(cited - env))
        ok = ok and env == set(names) == set(audited) == cited
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
