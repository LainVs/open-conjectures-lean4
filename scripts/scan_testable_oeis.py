import json
from pathlib import Path

RAW = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\open_conjectures_raw.json")
OUT = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\oeis_and_erdos_shortlist.txt")

def main():
    data = json.loads(RAW.read_text(encoding="utf-8"))
    lines = []
    # Scan OEIS files for short definitions and universal/existential conjectures
    oeis = [d for d in data if d["source"] == "OEIS"]
    lines.append(f"=== OEIS Open Conjectures ({len(oeis)}) ===")
    for d in oeis:
        f = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\formal-conjectures") / d["file"]
        txt = f.read_text(encoding="utf-8")
        # Prefer files under 110 lines that don't import heavy things or use noncomputable too much
        nlines = len(txt.splitlines())
        if nlines <= 100 and "noncomputable" not in txt:
            lines.append(f"\n--- {d['file']} (lines={nlines}) | {d['theorem']} ---")
            lines.append(d["snippet"])
    OUT.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {len(lines)} lines to {OUT}")

if __name__ == "__main__":
    main()
