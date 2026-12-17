"""Check and package the Deep extension of the rational quartic project.

From Deep75, run . ./local.ps1 and then use

  python -I -B build_deep.py --warm --target 'DPBatch*' --jobs 2 --panels 2
  python -I -B build_deep.py --warm --target DPThirtySix
  python -I -B build_deep.py

Explicit targets compile their sources and dependencies without any
local development objects. The last command checks the field inputs,
rebuilds the umbrella, audits the unconditional count and image theorems
and produces the source ZIP. Include --fresh to recompile Deep modules.
Earlier archives, validation reports and objects are checked by their
digests. See Center75/build_center.py for the trust assumptions.
"""

import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
LATE = HERE.parent / "Late75"
LATE_ZIP = "477cd9e7cca0da15b9b5086a48deea39d85e6c84cbc0d5665e1479bfa8f8f837"
LATE_LOG = "fc5c0ca78edc5055968b26813820f700e37fa0c39a0d830791b563e858bc38a6"
LATE_COUNT = 131


def configuration():
    spec = importlib.util.spec_from_file_location("build_late", LATE / "build_late.py")
    preceding = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(preceding)
    driver, previous = preceding.configuration()
    late = driver.Release("Late", LATE, ("LL",), "LLThirtyFour", LATE_COUNT, LATE_ZIP, LATE_LOG)
    return driver, previous + (late,)


def main():
    driver, previous = configuration()
    driver.main(layer="Deep", folder=HERE, prefixes=("DP",), previous=previous,
                root="DPThirtySix", theorem="DeepChord.thirty_six", count=36, description=__doc__)


if __name__ == "__main__":
    main()
