"""Format the dyadic witnesses used by Quartic77.Early.Window."""

S = 2**1200
CHUNK = 12
SHIFT = 768


def lit(v):
    if v == S:
        return "Dyadic.S"
    if v < 0:
        return f"(-{lit(-v)})"
    if v.bit_length() < 80:
        return str(v)
    n = (v & -v).bit_length() - 1
    if n < 20:
        return str(v)
    return f"({v >> n}*2^{n})"


def pack(v):
    h = 2**SHIFT
    xs = [((x + h//2)//h) * h for x in v]
    while xs and xs[-1] == 0:
        xs.pop()
    return tuple(xs)


def row(name, v):
    values = ",".join(str(x >> SHIFT) for x in v)
    return f"private def {name} := unpack\n  [{values}]\n\n"


def combine(xs):
    if len(xs) == 1:
        return xs[0]
    j = len(xs)//2
    return f"(join {combine(xs[:j])} {combine(xs[j:])})"


def header(tag):
    return f"""namespace Early77.Cert.P{tag}
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

"""


def coords(rows):
    s = """/-! # Proposal points on the three lower peak intervals -/
namespace Early77.Cert
open MidChord.Poly MidChord.Poly.Model
def unpack (p : List ℤ) : P := p.map (fun x => x*2^768)

"""
    for tag, d in rows.items():
        s += f"""namespace P{tag}
def l0 : ℤ := {lit(d['l'])}
def a0 : ℤ := {lit(d['a'])}
noncomputable def F0 := Quartic77.Fixed.Dyadic.Contact.height (val l0)
end P{tag}

"""
    return s + "end Early77.Cert\n"


def panels(tag, kind, rs, emit):
    entries = []
    blocks = []
    a, ji = 0, None
    for begin in range(0, len(rs), CHUNK):
        data = ""
        proofs = []
        total = 0
        jtag = kind + str(begin//CHUNK)
        for k, panel in enumerate(rs[begin:begin+CHUNK]):
            v = {p: pack(panel.get(p, [])) for p in "jfgebuw"}
            if kind in ("top", "wall"):
                v["j"] = (S,)
            if kind == "low":
                v["u"] = pack(panel["v"])
            b = panel["h"]
            if ji is None:
                ji = sum(v["j"][::2]) - sum(v["j"][1::2])
            if not k:
                a0, j0 = a, ji
            jf = sum(v["j"])
            ids = {(): "[]", (S,): "[Dyadic.S]"}
            refs = []
            for var, xs in v.items():
                if xs not in ids:
                    ids[xs] = f"{var}{k}"
                    data += row(ids[xs], xs)
                refs.append(ids[xs])
            fields = [lit(q) for q in (a, b, ji, jf)] + refs
            name = f"panel{k}"
            amount = 2*sum(v["f"][1::2])
            if kind == "patch":
                amount = 2*sum(v["g"][1::2]) - amount
            total += amount
            data += f"""private def {name} : Arc := ⟨{','.join(fields)}⟩

private theorem ok{k} : {name}.Valid (input .{kind} l0 a0) .{kind} := by
  constructor <;> decide +kernel

private theorem amount{k} : {name}.integral .{kind} = {lit(amount)} := by decide +kernel

"""
            proofs.append(f"(ok{k}.one hl amount{k})")
            a, ji = b, jf
        filename = f"Batch{tag}{kind.title()}{begin//CHUNK}"
        data += f"""theorem check{jtag} (hl : l F0 = val l0) :
    Sum (curve .{kind} F0 (val a0)) {len(proofs)}
    {lit(a0)} {lit(b)} {lit(j0)} {lit(jf)} {lit(total)} := by
  have h := {combine(proofs)}
  exact h.replace (by decide +kernel)
end Early77.Cert.P{tag}
"""
        emit(filename, ["Coordinates"], header(tag) + data)
        entries.append(f"(check{jtag} hl)")
        blocks.append((filename, j0, total))

    total = sum(x[2] for x in blocks)
    j0 = blocks[0][1]
    amounts = f"""def {kind}Final : ℤ := {lit(jf)}
def {kind}Total : ℤ := {lit(total)}
"""
    proof = f"""theorem {kind}OK (hl : l F0 = val l0) :
    Verify.Sum (curve .{kind} F0 (val a0)) (val {kind}Final) (val {kind}Total) := by
  have h := {combine(entries)}
  have hh : Sum (curve .{kind} F0 (val a0)) {len(rs)} 0 Dyadic.S {lit(j0)} {kind}Final {kind}Total :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

"""
    return [x[0] for x in blocks], amounts, proof


def render(rows):
    files = {}

    def emit(name, imports, body):
        deps = "".join(f"import Quartic77.Early.{i}\n" for i in imports)
        files[name + ".lean"] = deps + "\n" + body.strip() + "\n"

    totals = []
    emit("Coordinates", ["Models"], coords(rows))
    for tag, d in rows.items():
        imports = []
        amounts = f"namespace Early77.Cert.P{tag}\n"
        results = header(tag)
        for kind, data in d.items():
            if isinstance(data, list):
                modules, sums, proof = panels(tag, kind, data, emit)
                imports += modules
                amounts += sums
                results += proof
        end = f"end Early77.Cert.P{tag}\n"
        totals.append(amounts + end)
        emit("Results" + tag, imports + ["Totals"], results + end)
    emit("Totals", ["Coordinates"], "\n".join(totals))
    return files
