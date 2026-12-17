"""Check and package the low central extension.

From Low75, source ./local.ps1 and then use

  python -I -B build_low.py --warm --core-only --target 'RCRun*' --jobs 1
  python -I -B build_low.py --warm --target LOFortyFour
  python -I -B build_low.py

The first command checks the high-precision integer recurrences. They
depend only on the installed Lean distribution. Other modules use
objects verified against the preceding source archives and reports.
The final command audits the bound and theorem assumptions and emits
the source-only ZIP. RC sources are read from Deep75 but are part of
Quartic75.Low in this archive. The scheduler runs at most two RCRun
modules concurrently and only one by default. Avoid running two
instances of this script with overlapping targets. See the shared
Center75/build_center.py for details of the cache and trust assumptions.
"""

import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEEP = HERE.parent / "Deep75"
DEEP_ZIP = "68ee79030802c0afe8bd6cc0dc73c744f639249c99f104d193092ff5ad3b2f11"
DEEP_LOG = "9ef9d12fbb0b03e7ea2c52f5a7752ed4c68fc84f67ac1114790724db7ac9b747"
DEEP_COUNT = 86


def configuration():
    spec = importlib.util.spec_from_file_location("build_deep", DEEP / "build_deep.py")
    preceding = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(preceding)
    driver, previous = preceding.configuration()
    deep = driver.Release("Deep", DEEP, ("DP",), "DPThirtySix", DEEP_COUNT, DEEP_ZIP, DEEP_LOG)
    return driver, previous + (deep,)


def main():
    driver, previous = configuration()
    driver.main(layer="Low", folder=HERE, prefixes=("LO",), previous=previous,
                root="LOFortyFour", theorem="LowChord.forty_four", count=44, description=__doc__,
                extra_sources=((DEEP, ("RC",)),), more_guides=(DEEP / "REFERENCE.txt",),
                more_lemmas=("EllipseRef.reference_bounds",))


if __name__ == "__main__":
    main()
