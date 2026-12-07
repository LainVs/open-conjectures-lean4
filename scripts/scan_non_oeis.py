import json
from pathlib import Path

RAW = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\open_conjectures_raw.json")
FC_ROOT = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\formal-conjectures")

def main():
    data = json.loads(RAW.read_text(encoding="utf-8"))
    # Look at Paper, Arxiv, Mathoverflow, Books, GreensOpenProblems, Wikipedia (non-famous), WrittenOnTheWallII
    interesting_sources = ["Paper", "Arxiv", "Mathoverflow", "Books", "WrittenOnTheWallII", "OpenQuantumProblems", "OptimizationConstants"]
    out_lines = []
    for src in interesting_sources:
        items = [d for d in data if d["source"] == src]
        out_lines.append(f"=== {src} ({len(items)}) ===")
        for d in items[:25]:
            # skip huge files
            p = FC_ROOT / d["file"]
            nlines = len(p.read_text(encoding="utf-8").splitlines())
            if nlines <= 200:
                out_lines.append(f"- {d['file']}:{d['line']} (lines={nlines}) | {d['theorem']} | AMS:{d['ams']}")
                out_lines.append(d["snippet"])
                out_lines.append("")
    out_path = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\non_oeis_shortlist.txt")
    out_path.write_text("\n".join(out_lines), encoding="utf-8")
    print(f"Wrote {len(out_lines)} lines to {out_path}")

if __name__ == "__main__":
    main()
