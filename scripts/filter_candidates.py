import json
from pathlib import Path

RAW = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\open_conjectures_raw.json")
OUT = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\candidates_preview.txt")

def main():
    data = json.loads(RAW.read_text(encoding="utf-8"))
    lines = []
    # 1. Show all WrittenOnTheWallII, OptimizationConstants, OpenQuantumProblems (first 10)
    for src in ["WrittenOnTheWallII", "OptimizationConstants", "OpenQuantumProblems"]:
        items = [d for d in data if d["source"] == src]
        lines.append(f"=== {src} ({len(items)}) ===")
        for item in items[:15]:
            lines.append(f"- {item['file']}:{item['line']} | {item['theorem']} | AMS:{item['ams']}")
            lines.append(item["snippet"])
            lines.append("")
    # 2. Show short-statement OEIS and ErdosProblems (elementary-looking)
    for src in ["OEIS", "ErdosProblems"]:
        items = [d for d in data if d["source"] == src]
        # Prefer ones without heavy analysis terms
        heavy = ["MeasureTheory", "Complex", "Integral", "Manifold", "Scheme", "Topology", "LSeries", "RiemannZeta", "Analytic"]
        elem = [d for d in items if not any(h in d["snippet"] for h in heavy)]
        lines.append(f"=== {src} Elementary-looking ({len(elem)} / {len(items)}) ===")
        for item in elem[:20]:
            lines.append(f"- {item['file']}:{item['line']} | {item['theorem']} | AMS:{item['ams']}")
            lines.append(item["snippet"])
            lines.append("")
    OUT.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote preview to {OUT} ({len(lines)} lines)")

if __name__ == "__main__":
    main()
