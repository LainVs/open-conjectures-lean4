import json
from pathlib import Path

RAW = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\open_conjectures_raw.json")
FC_ROOT = Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\formal-conjectures")

def main():
    data = json.loads(RAW.read_text(encoding="utf-8"))
    # Print all OEIS theorems that have '∀' (universal) or '¬ ∃' (non-existence) and don't mention PrimeCounting/Tendsto/atTop
    oeis = [d for d in data if d["source"] == "OEIS"]
    candidates = []
    for d in oeis:
        s = d["snippet"]
        if any(bad in s for bad in ["Tendsto", "atTop", "Filter", "Infinite", "question value", "sInf", "Real", "ℝ"]):
            continue
        if "∀" in s or "¬ ∃" in s or "(n : ℕ)" in s or "n >" in s:
            candidates.append(d)
    print(f"Found {len(candidates)} computable universal/non-existence OEIS conjectures:")
    out = []
    for d in candidates:
        out.append(f"=== {d['file']}:{d['line']} | {d['theorem']} ===")
        out.append(d["snippet"])
        out.append("")
    Path(r"c:\Users\Lenovo\Desktop\uni_project\research_targets\oeis_universal_candidates.txt").write_text("\n".join(out), encoding="utf-8")

if __name__ == "__main__":
    main()
