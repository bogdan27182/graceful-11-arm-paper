"""Generate the complement of the checked four-arm supply bank."""
import sys
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "12" / "labelings"))
from short import BANK

assert __debug__ and len(BANK) == 926
holes = sorted(set(combinations_with_replacement(range(2, 13), 4)) - BANK)
assert len(holes) == 75
print("static const int missing[][4] = {")
for a in holes:
    print("    {" + ", ".join(map(str, a)) + "},")
print("};\nenum { nmiss = sizeof missing / sizeof *missing };")
