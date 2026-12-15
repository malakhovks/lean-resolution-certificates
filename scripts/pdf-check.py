"""Check the CSJM style's text dimensions and the actual PDF word bounds."""
import pathlib
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

pdf = pathlib.Path(sys.argv[1])
log = pdf.with_suffix(".log").read_text(errors="replace")
for key, mm in (("WIDTH", 118), ("FULL-HEIGHT", 182)):
    match = re.search(r"CSJM-" + key + r"=([0-9.]+)pt", log)
    measured = float(match[1]) * 25.4 / 72.27 if match else None
    if measured is None or abs(measured - mm) > 0.02:
        sys.exit(f"FAIL {key} {measured} mm, expected {mm} mm")
    print(f"PASS {key} {measured:.3f} mm")
if pdf.stem == "manuscript":
    aux = pdf.with_suffix(".aux").read_text(errors="replace")
    if r"\bibstyle{IEEEtran}" not in aux:
        sys.exit("FAIL expected IEEEtran bibliography")
    groups = re.findall(r"^\\citation\{([^}]+)\}", aux, flags=re.MULTILINE)
    refs = list(dict.fromkeys(k.strip() for group in groups for k in group.split(",")))
    actual = re.findall(r"^\\bibcite\{([^}]+)\}\{([0-9]+)\}", aux, flags=re.MULTILINE)
    expected = [(key, str(i)) for i, key in enumerate(refs, 1)]
    if not 1 <= len(refs) <= 25 or expected != actual:
        sys.exit("FAIL citation keys or bibliography order")
    print(f"PASS IEEEtran, {len(refs)} references in first-citation order")

raw = subprocess.check_output(["pdftotext", "-bbox", str(pdf), "-"])
pages = ET.fromstring(raw).findall(".//{*}page")
if not 1 <= len(pages) <= 25:
    sys.exit(f"FAIL page count {len(pages)}")
for n, page in enumerate(pages, 1):
    width, height = (float(page.get(k)) for k in ("width", "height"))
    if abs(width * 25.4 / 72 - 148) > 0.5 or abs(height * 25.4 / 72 - 210) > 0.5:
        sys.exit(f"FAIL page {n} is not A5")
    words = page.findall(".//{*}word")
    if not words:
        sys.exit(f"FAIL empty page {n}")
    for word in words:
        x1, y1, x2, y2 = (float(word.get(k)) for k in ("xMin", "yMin", "xMax", "yMax"))
        if not (0 <= x1 <= x2 <= width and 0 <= y1 <= y2 <= height):
            sys.exit(f"FAIL page {n} has text outside the page")
    print(f"PASS page {n} A5, {len(words)} extracted words inside media box")
print(f"PASS PDF page count {len(pages)} (maximum 25)")
