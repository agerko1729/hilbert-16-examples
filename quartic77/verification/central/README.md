# Data for the seven intermediate central brackets

[generate.py](generate.py) uses [models.py](models.py), the fixed [decimal input](../input.json) and the initial brackets in [integer77.csv](../integer77.csv). It requires Python 3.10 or later and the standard library.

From this directory run

~~~sh
python -B generate.py
~~~

The program reconstructs the proposals in memory, compares each with its [Lean source](../../formal/lean/Quartic77/Macro) and exits with an error at the first difference. To save a copy of each proposal while comparing it, pass the path to an empty directory with **--output**.

One Newton step estimates the right contact on the wall. Bisection finds the other contact and the height at the turning point. Adaptive subdivision proposes polynomial enclosures for the arc integrals. The seven paired brackets have separate value and derivative estimates. The derivative can use a coarser partition because the required error is larger.

The three shared files `ArcNumbers.lean`, `PackWallData.lean` and `CertNumbers.lean` describe the samples and the two wall endpoints. For each bracket from 5 through 11, the files ending in `V.lean` and `S.lean` bound the corresponding period and slope integrals. Each computation checks at most four panels before combining adjacent sums.

The generator supplies candidate numbers and partitions. Its printed error estimates only guide the choice of inputs. [The Lean proof](../../formal/lean/Quartic77/Macro/README.md) checks the rounded data against the fixed field, integrates the polynomial enclosures, and transfers the signs and slope bounds to the two genuine return maps.
