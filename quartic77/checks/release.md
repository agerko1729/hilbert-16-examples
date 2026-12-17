# Verification record for quartic77-v1

The 17 December 2026 revision changes the manuscript and its supporting files. The polynomial field, the two input data sets, both cycle catalogs and the Lean declarations are unchanged.

## Proof and numerical checks

- All 1,395 local Lean sources in the dependency list of `UpperAudit.lean` are tracked. They match the [proof revision](https://github.com/agerko1729/hilbert-16-examples/tree/43194ea726f2974ae555db6396693ae227b1529d). This includes 57 imports from the sibling project.
- An audit with Lean 4.30.0 and `replay.py --upper --audit-only` rechecked the theorem types against the compiled objects and reproduced [upper.txt](upper.txt) byte for byte. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. This release check did not rebuild the full proof from source. See the [earlier build and kernel checks](exact.md) and the [fresh rebuild instructions](../formal/lean/README.md).
- Both `concrete.py` and `verify77.py` passed on Linux with Python 3.13.5 and python-flint 0.9.0. The [nesting check](../verification/nesting.py) passed at 500 decimal digits. Each of the 73 gaps between successive brackets in initial energy exceeds $5\cdot10^{-35}$. This arithmetic check orders the labels. Section 16 gives the separate argument for the Jordan disks.
- `export_input.py` checked the 24 rational inputs against Lean. `appendix.py --pdf` checked the 24 numerators in the TeX source and all 36 numbers in the two typeset appendices.

## Manuscript and source package

- [Three internal readability audits](readability.md) addressed the construction, exhaustion and reproducibility.
- `paper/package.py --check` compared the metadata and all 31 ZIP members with the sources. The archive contains 25 TeX files, two vector figures and four ancillary data files. The root is `quartic77.tex`.
- The release PDF was compiled from the ZIP in an empty directory. Three pdfLaTeX passes used pdfTeX 1.40.26, TeX Live 2025/dev (Debian), and `-no-shell-escape`. The only package warning concerned disabled shell escape for EPS conversion. Neither figure needs conversion.
- The final log has no undefined references, missing characters or overfull or underfull boxes. All 69 pages were rendered for inspection. All 20 fonts are embedded. Internal links have defined destinations, and the 87 different file targets in the repository exist. The byline and PDF author field are empty.
- The PDF, source and metadata are prepared for review. [arXiv requires named authors](https://info.arxiv.org/help/prep.html#authors-required). This version has not been submitted.

## SHA-256 digests

```text
67c70070712122baf62733db20067b9f319ca1701b2b86521be4faaeb3cc829a  quartic77.pdf
62eb327448189d43772ae2cc215e16f94e8a1e71215125f85eef774c6e91d9fd  quartic77-arxiv.zip
43e9edebefb69a23d32c3cc4d0224d46a699ee9ee7a223047a76bb4c0737ba8a  checks/upper.txt
```
