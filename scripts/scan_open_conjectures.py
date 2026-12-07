import os
import re
import json
from pathlib import Path

ROOT = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\formal-conjectures")
OUT_JSON = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\open_conjectures_raw.json")

ATTR_RE = re.compile(r"@\[([^\]]*category\s+research\s+open[^\]]*)\]")
THM_RE = re.compile(r"(?:theorem|lemma|def)\s+([A-Za-z0-9_'.]+)")
AMS_RE = re.compile(r"AMS\s+([0-9]+)")

def scan():
    if not ROOT.exists():
        print(f"Directory not found: {ROOT}")
        return
    results = []
    for path in ROOT.rglob("*.lean"):
        try:
            text = path.read_text(encoding="utf-8")
        except Exception:
            continue
        lines = text.splitlines()
        for i, line in enumerate(lines):
            m = ATTR_RE.search(line)
            if m:
                attr = m.group(1)
                ams_list = AMS_RE.findall(attr)
                # Look ahead for theorem name and statement snippet
                snippet_lines = lines[max(0, i-5):min(len(lines), i+15)]
                thm_name = None
                for j in range(i, min(len(lines), i+10)):
                    tm = THM_RE.search(lines[j])
                    if tm:
                        thm_name = tm.group(1)
                        break
                rel = str(path.relative_to(ROOT)).replace("\\", "/")
                source_type = rel.split("/")[1] if "/" in rel and rel.startswith("FormalConjectures/") else "Other"
                results.append({
                    "file": rel,
                    "line": i + 1,
                    "source": source_type,
                    "theorem": thm_name or "unknown",
                    "ams": ams_list,
                    "attr": attr,
                    "snippet": "\n".join(snippet_lines)
                })
    OUT_JSON.write_text(json.dumps(results, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"Total open conjectures found: {len(results)}")
    by_src = {}
    for r in results:
        by_src[r["source"]] = by_src.get(r["source"], 0) + 1
    for k, v in sorted(by_src.items(), key=lambda x: -x[1]):
        print(f"  {k}: {v}")

if __name__ == "__main__":
    scan()
