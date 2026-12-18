# Regenerating the three lower-peak windows

This optional step uses Python with `python-flint==0.9.0` and assertions enabled. From the quartic77 directory, run

```sh
python -I -B verification/early/regenerate.py --check
```

The check regenerates 522 panels and compares the text of `Coordinates`, `Totals`, `Batch*` and `Results*` under `formal/lean/Quartic77/Early`, including every digit. Use `--out DIR` in place of `--check` to write the files to an empty directory. The Lean build uses the supplied integers and checks the polynomial residuals independently.
