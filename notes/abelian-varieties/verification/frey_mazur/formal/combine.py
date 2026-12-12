"""Create one fresh compilation unit from the 143 Lean files, preserving their bodies."""
import sys
from pathlib import Path
root = Path("frey_mazur")
recipe = (root/"formal/replay.sh").read_text()
order = next(line.split()[3:] for line in recipe.splitlines() if line.startswith("for mod in "))
sources = [(root / mod.replace(".", "/")).with_suffix(".lean") for mod in order]
if len(sources) != 143 or set(sources) != set(root.rglob("*.lean")):
    raise RuntimeError("Expected the 143 sources in this release")
bodies = []
seen = set()
imports = set()
for mod, source in zip(order, sources):
    body = []
    for line in source.read_text().splitlines():
        if line.startswith("import Mathlib."):
            imports.add(line)
        elif line.startswith("import frey_mazur."):
            if line.split()[1] not in seen:
                raise RuntimeError(line)
        elif line.startswith("import "):
            raise RuntimeError(line)
        else:
            body.append(line)
    seen.add("frey_mazur."+mod)
    bodies.extend(["", "-- "+str(source), "section", *body, "end", ""])
Path(sys.argv[1]).write_text("\n".join(sorted(imports) + bodies))
print("Combined", len(sources), "sources with", len(imports), "mathlib imports")
