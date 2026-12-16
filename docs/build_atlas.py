"""Build a self-contained Pages artifact from the checked registry and UI."""
import json
import os
from pathlib import Path
import re
import subprocess

from one_one_search import atlas_finding

root = Path(__file__).resolve().parents[1]
os.chdir(root)
subprocess.run(["lake", "build"], check=True)
data = json.loads(subprocess.check_output(
    ["lake", "env", "lean", "-DwarningAsError=true", "--run", "Atlas.lean"]
))
for cell in data:
    cell["oneOne"] = atlas_finding(cell)

# Resolve source links against the same revision as the deployed data.
revision = os.environ.get("GITHUB_SHA", "main")
lines = {}
for path in Path("CollatzParameterSpace").glob("*.lean"):
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if match := re.match(r"theorem (\w+)", line):
            lines[match[1]] = f"{revision}/{path.as_posix()}#L{n}"

sources = {entry[field] for row in data for entry in row.values()
           if isinstance(entry, dict)
           for field in ("source", "boundSource") if field in entry}
# The detail panel also links to the reductions and the finite (6,4,4) result.
sources.update({"offset_scale_iff", "forced_scale_iff", "six_four_four_prefix", "six_four_four_iff"})
catalog = {"cells": data, "links": {s: lines[s] for s in sorted(sources)}, "revision": revision}
payload = json.dumps(catalog, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
template = Path("docs/atlas.html").read_text(encoding="utf-8")
marker = "<!-- ATLAS_DATA -->"
if template.count(marker) != 1:
    raise ValueError("Expected one atlas data marker")
Path("_site").mkdir(exist_ok=True)
Path("_site/index.html").write_text(template.replace(marker, payload), encoding="utf-8")
