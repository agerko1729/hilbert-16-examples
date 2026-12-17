"""Independently compare the fixed Lean Model to the manuscript's monomials.

Run python -I -B field_crosscheck.py [path-to-quartic75-archive.zip]
Requires python-flint. Does not run any search or generator code. This
small reader interprets the particular arithmetic expressions in two
source files. It relies on a human check of the surrounding Lean syntax,
Form.poly, field, and decimal representation. It is external to Lean.
"""

from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import tarfile
from zipfile import ZipFile

from flint import fmpq as Rat, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
sys.set_int_max_str_digits(150_000)
root = Path(__file__).resolve().parents[2]
anc = root / "Paper75/arxiv/anc"
lean = root / "Paper75/lean/Quartic75"
zip_path = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "Paper75/output/quartic75-lean.zip"

def normalize(b):
    return b.replace(b"\r\n", b"\n")

with ZipFile(zip_path) as archive:
    for source in sorted(lean.glob("Field*.lean")) + sorted(lean.glob("Dynamics*.lean")):
        assert normalize(source.read_bytes()) == normalize(archive.read("lean/Quartic75/" + source.name))
    assert normalize((anc / "coefficients.json").read_bytes()) == normalize(archive.read("coefficients.json"))
print("Field and dynamics sources and inputs agree with", zip_path.name)
print("Archive SHA-256", sha256(zip_path.read_bytes()).hexdigest())
manuscript = zip_path.parent / "quartic75-arxiv.tar.gz"
if not manuscript.is_file():
    manuscript = root / "Paper75/output/quartic75-arxiv.tar.gz"
with tarfile.open(manuscript) as archive:
    for name in ("field.tex", "controls.tex", "anc/monomials.txt", "anc/coefficients.json"):
        assert normalize(archive.extractfile(name).read()) == normalize((anc.parent / name).read_bytes())
print("Field, control definitions and tables agree with", manuscript.parent.parent.name, manuscript.name)

def read(name):
    return (lean / (name + ".lean")).read_text("utf8")

raw = read("FieldData")
pieces = re.findall(r'private def (\w+) : List String :=\s*\[((?:"[0-9]+",?\s*)+)\]', raw)
tails = {k: "".join(re.findall(r"[0-9]+", s)) for k, s in pieces}
env = {}
for key, expr in re.findall(r"^def (\w+) : ℚ := (.*)$", raw, re.M):
    if expr == "1":
        env[key] = Rat(1)
    else:
        sign, prefix, name = re.fullmatch(r"(-?)\(decimal (\d+) (\w+)\)", expr).groups()
        digits = tails[name]
        env[key] = Rat(int(sign + prefix + digits), 10**(30 + len(digits)))

data = json.loads((anc / "coefficients.json").read_text("ascii"))
inputs = dict(data["geometry"])
inputs.update(zip("a0 a1 a2 a3 a4 a5 g t0 t1 t3 t5".split(), data["omega"], strict=True))
inputs.update(zip("y1 y2 y3 y4 y5 y6 gamma".split(), data["Y"], strict=True))
inputs["ordinaryScale"] = data["ordinary_scale"]
assert len(env) == 24 and env.keys() == inputs.keys()
for k, v in inputs.items():
    integer, _, digits = v.partition(".")
    assert env[k] == Rat(int(integer + digits), 10**len(digits)), k
assert data["epsilon_power"] == -50_000_000
assert "\ndef eps : ℚ := (1/10)^50000000\n" in read("FieldDecimal")
print("All 24 rational inputs and the epsilon exponent agree.")

x, z, eps = fmpq_mpoly_ctx.get(("X", "Z", "eps")).gens()
env.update(x=x, z=z, eps=eps, l=Rat(1))
functions = {"neg": (["k"], "-k")}
precedence = {"+":65, "-":65, "*":70, "/":70, "^":80, "⊞":65, "⊟":65, "⊠":70, "•ₕ":73}

def evaluate(body, values):
    tokens = list(reversed(re.findall(r"[a-zA-Z0-9]+|•ₕ|\S", body)))

    def atom():
        symbol = tokens.pop()
        if symbol == "(":
            result = expression(0)
            assert tokens.pop() == ")"
            return result
        if symbol == "-":
            return -expression(75)
        if symbol.isdigit():
            return Rat(int(symbol))
        if symbol in functions:
            names, formula = functions[symbol]
            arguments = {name: atom() for name in names}
            return evaluate(formula, env | arguments)
        return values[symbol]

    def expression(minimum):
        a = atom()
        while tokens and precedence.get(tokens[-1], -1) >= minimum:
            op = tokens.pop()
            b = expression(precedence[op] + (op not in ("^", "•ₕ")))
            if op in ("+", "⊞"):
                a = a + b
            elif op in ("-", "⊟"):
                a = a - b
            elif op == "/":
                assert b != 0
                a = a / b
            elif op == "^":
                assert b == int(b)
                a = a**int(b)
            else:
                a = a * b
        return a

    result = expression(0)
    assert not tokens, tokens
    return result

for code in (read("FieldConstants").split("theorem parameters")[0],
             read("FieldModel").split("namespace Model")[1].split("end Model")[0]):
    definitions = re.split(r"^def ", re.sub(r"/-.*?-/", "", code, flags=re.S), flags=re.M)[1:]
    for definition in definitions:
        signature, body = definition.split(":=")
        name, args = re.fullmatch(r"(\w+)(?: \(([A-Za-z ]+) : (?:ℚ|Form 4)\))? : (?:ℚ|Form [1-4]) ", signature).groups()
        if args:
            functions[name] = (args.split(), body)
        else:
            env[name] = evaluate(body, env)

table = (anc / "monomials.txt").read_text("ascii")
assert "# epsilon = 10^(-50000000)" in table.splitlines()
polys = {"dX/dt": env["P"].to_dict(), "dZ/dt": env["H"].to_dict()}
p, h = polys.values()
assert p[4, 0, 0] < -2
assert all(abs(p.get((4, 0, k), 0)) < 10**9 for k in (1, 2))
assert all(h.get((4, 0, k), 0) == 0 for k in (0, 1))
assert h[4, 0, 2] == -env["gamma"]*env["t5"] > 0
print("The two X^4 coefficients are respectively negative and positive for this epsilon.")
seen = set()
for row in table.splitlines()[4:]:
    label, i, j, *parts = row.split()
    i, j = int(i), int(j)
    assert len(parts) == 3 and min(i, j) >= 0 and i + j <= 4
    assert (label, i, j) not in seen
    seen.add((label, i, j))
    for k, entry in enumerate(parts):
        value = Rat(*map(int, entry.split("/")))
        assert value == polys[label].pop((i, j, k), Rat(0)), (label, i, j, k)
assert len(seen) == 30 and not any(polys.values())
print("All 90 rational entries of the 30 monomial rows agree. No extra terms.")
print("Monomials SHA-256 (LF)", sha256(table.encode()).hexdigest())
