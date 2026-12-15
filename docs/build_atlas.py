"""Build a self-contained Pages artifact from the checked registry and UI."""
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
os.chdir(root)
subprocess.run(["lake", "build"], check=True)
data = json.loads(subprocess.check_output(
    ["lake", "env", "lean", "-DwarningAsError=true", "--run", "Atlas.lean"]
))

# Resolve source links against the same revision as the deployed data.
revision = os.environ.get("GITHUB_SHA", "main")
lines = {}
for path in Path("CollatzParameterSpace").glob("*.lean"):
    for n, line in enumerate(path.read_text().splitlines(), 1):
        if match := re.match(r"theorem (\w+)", line):
            lines[match[1]] = f"{revision}/{path}#L{n}"

sources = {entry[field] for row in data for entry in row.values()
           if isinstance(entry, dict)
           for field in ("source", "boundSource") if field in entry}
catalog = {"cells": data, "links": {s: lines[s] for s in sorted(sources)}}
payload = json.dumps(catalog, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
template = Path("docs/atlas.html").read_text()
marker = "<!-- ATLAS_DATA -->"
if template.count(marker) != 1:
    raise ValueError("Expected one atlas data marker")
Path("_site").mkdir(exist_ok=True)
Path("_site/index.html").write_text(template.replace(marker, payload))
