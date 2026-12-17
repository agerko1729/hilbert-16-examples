# Optional peak-period tables

Lean verifies the twelve `PKRow*.lean` files directly. The generator is optional. It starts from the larger turning values of $Q$ in `turns.txt`, written as hexadecimal numerators over $2^{1200}$. The first pair is for the whole upper oval. The next five pairs are for divided lower ovals. The script rebuilds the contacts, arc and wall polynomials, and integral estimates using [the rational parameters](../params.py).

With Python and `python-flint==0.9.0`, run `python -B regenerate.py --check` here to compare the complete Lean sources, allowing for different line endings. To write a separate copy in a new directory, use `python -B regenerate.py --output DIR`.

[PKTotal](../../formal/lean/Quartic77/Exterior/PKTotal.lean) justifies the residual and sign tests. [PKPairs](../../formal/lean/Quartic77/Exterior/PKPairs.lean) combines the results into six windows.
