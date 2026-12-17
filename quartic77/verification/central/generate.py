"""Recompute the Lean data for the last seven divided central ovals."""

from argparse import ArgumentParser
from pathlib import Path
from textwrap import wrap

from models import (
    C, Dec, Fail, Q, S, V, a, aC, adaptive, arc, bC, bet, c, cC, d, delta, e,
    leg, lit, m, mark, p, q, rt, run, setup, t0, t1, t3, t5, var, work, xm, xp,
)


def mid(u, v):
    return ((u + v) * lit(Dec(1) / 2, 0)).local()


def values(center, partition):
    """Propose scaled integer targets on the period partition."""
    u, v, qj, kj, r, ya, yb = setup(center)
    args = [lit(x, S // 10**24) for x in (qj, kj, r, ya, yb)]
    totals = [0, 0]
    def visit(i, j, left, right):
        middle = mid(left, right)
        if (i, j) in partition:
            radius = mid(right, -left)
            ys = arc(middle + radius * var, *args[:3])
            for mode in (0, 1):
                totals[mode] += (radius * ys[mode]).integral()[0]
        else:
            visit(2*i, j+1, left, middle)
            visit(2*i+1, j+1, middle, right)
    visit(0, 0, *args[3:])
    return totals


def draw(partition, width, indent):
    def branch(i, j):
        if (i, j) in partition:
            return '.leaf'
        return f'(.split {branch(2*i, j+1)} {branch(2*i+1, j+1)})'
    return ('\n' + ' '*indent).join(wrap(branch(0, 0), width, break_long_words=False))


def model_pair(x, y):
    return f'(fun i => if i then {scaled(y)} else {scaled(x)})'


def scaled(x):
    return f'({int(x*S)})'


def numbers(centers):
    """Return the field coefficients, contacts and targets for all the arcs."""
    s=f'''import Quartic77.Macro.PackScore

/-! # Inputs to the packed integral enclosures -/
namespace Low77.Packed.Data
def C : Bool → ℤ := {model_pair(*C)}
def invC : Bool → ℤ := {model_pair(1/p,1/q)}
def invD : ℤ := {scaled(1/delta)}
def a : Bool → ℤ := {model_pair(*aC)}
def b : Bool → ℤ := {model_pair(*bC)}
def c : Bool → ℤ := {model_pair(*cC)}

def lit (n : ℤ) := Model.literal n 16
def w : Coeff := ⟨lit ∘ C,lit ∘ invC,lit invD,lit ∘ a,lit ∘ b,lit ∘ c⟩

structure Sample where
  start : ℤ
  stop : ℤ
  r : ℤ
  q : ℤ
  k : ℤ
  mass : ℤ
  deriv : ℤ
  tree : Tree

def width (v : Bool) := if v then 1000000 else S/10^22
def tol (v : Bool) : ℤ := if v then S/10^36 else S/10^12
def Sample.inputs (j : Sample) (v : Bool) : Chord :=
  let f := fun u => Model.literal u (width v)
  ⟨f j.start,f j.stop,⟨f j.r,f j.q,f j.k⟩⟩
def Sample.value (j : Sample) (v : Bool) : ℤ := if v then j.mass else j.deriv
def Sample.ok (j : Sample) (v : Bool) : Prop :=
  score (result j.tree w (j.inputs v) v) (j.value v) (tol v)
  deriving Decidable

'''
    for k, (center, partition) in centers.items():
        _, _, qj, kj, r, ya, yb = setup(center)
        a_value, b_value = values(center, partition)
        s+=f'''def j{k} : Sample where
  start := {scaled(ya)}
  stop := {scaled(yb)}
  r := {scaled(r)}
  q := {scaled(qj)}
  k := {scaled(kj)}
  mass := {a_value}
  deriv := {b_value}
  tree := {draw(partition,110,3)}

'''
    return s + 'end Low77.Packed.Data\n'


def walls(centers):
    """Propose rounded coefficients and integrals for the left wall intervals."""
    vals=[xm, xp, a, V, c, e, c*d, e*d, bet[1], bet[0], e*bet[0]-c*bet[1],
          Dec(1)/m, t0, t1, t3, t5]
    proof=['EF false', 'EF true', 'aF', 'oneF.sub dF.sq', 'cF', 'eF',
           'cF.mul dF', 'eF.mul dF', 'betat', 'betaf',
           '(eF.mul betaf).sub (cF.mul betat)', 'oneF.div mF (by decide +kernel)',
           't0F', 't1F', 't3F', 't5F']
    h='''import Quartic77.Macro.PackLeg
namespace Low77.Packed.Data
open Low77.Fine
set_option maxRecDepth 65536

def wall : WallData :=
  ⟨'''+',\n   '.join(f'lit {scaled(v)}' for v in vals)+'⟩\n'
    h+='''\ntheorem wallFit (t : ℝ) : wall.Fit t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
'''
    for s in proof:
        h+=f'  · exact encloses_fit ({s}) (by decide +kernel)\n'
    for i, (x, _) in centers.items():
        u = setup(x)[0]
        m1, _, _ = adaptive(lambda t:leg(t,u), Dec(0), Dec(1), 42)
        vals = [u-xm, Q(u), 1/Q(u), 1/(a*(xp-u)*Q(u)**2), m1[0]]
        h+=f'\ndef leg{i} : LegData :=\n  ⟨'+',\n   '.join(map(scaled, vals))+'⟩\n'
        h+=f'theorem check{i} : legOK wall leg{i} := by decide +kernel\n'
    return h+'\nend Low77.Packed.Data\n'


def certificates(centers):
    """Targeted enclosures for the two contacts, the turn and the wall logarithms."""
    h='''import Quartic77.Macro.CertProbe

/-! # Location and wall certificates for the seven turning arcs -/
namespace Low77.Cert
open Packed.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 0
'''
    def num(x):
        return f'({int(x*10**80)})'
    def logs(x):
        return '⟨'+',\n      '.join(num(y.ln()) for y in (Q(x),rt+x,rt-x,xp-x))+'⟩'
    for k, (x, _) in centers.items():
        u, v, _, _, r, _, _ = setup(x)
        h+=f'''
def p{k} : Place :=
  ⟨{num(u)},
    {num(v)},
    {num(r)}⟩
def w{k} : Wall :=
  ⟨{logs(u)},
    {logs(v)}⟩
theorem ready{k} : Ready j{k} p{k} w{k} leg{k} {'true' if k%2 else 'false'} := by
  constructor <;> decide +kernel
'''
    return h + '\nend Low77.Cert\n'


def slope_partition(args):
    """Coarsen when the wider input box already determines the slope."""
    partition = set()
    def visit(i, j, lo, hi):
        half = mid(hi, -lo)
        middle = mid(lo, hi)
        try:
            y = arc(middle + half*var, *args[:3], slope_only=True)
            _, err = (half*y).integral()
            if 4*err <= S//10**14:
                partition.add((i,j))
                return
        except Fail:
            pass
        if j >= 24:
            raise RuntimeError(f'unresolved slope at {i}/2^{j}')
        visit(2*i, j+1, lo, middle)
        visit(2*i+1, j+1, middle, hi)
    visit(0, 0, *args[3:])
    return partition


def job(k, center, partition, slope):
    """Split a partition into separately checked bounds for at most four panels."""
    mode, code, bnd = ('false','s',S//10**22) if slope else ('true','v',1000000)
    _, _, qj, kj, r, ya, yb = setup(center)
    args = [lit(x, bnd) for x in (qj,kj,r,ya,yb)]
    if slope:
        partition = slope_partition(args)
    tree = draw(partition, 108, 2) if slope else f'j{k}.tree'
    out = ['''import Quartic77.Macro.PackBatch
namespace Low77.Packed.Data
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false
''', f'namespace Case{k}{code}\n', f'def partition : Tree := {tree}\n']

    def count(i, j):
        if (i,j) in partition:
            return 1
        return count(2*i,j+1)+count(2*i+1,j+1)

    def visit(i, j, lo, hi, node):
        split = count(i,j)>4
        if node:
            expr = f'x{node//2}.next {str(bool(i%2)).lower()}' if j else f'j{k}.task {mode} partition'
            out.append(f'def x{node} := {expr}\n')
        middle = mid(lo,hi)
        if (i,j) in partition:
            half = mid(hi,-lo)
            x = middle + half*var
            y = arc(x,*args[:3],slope_only=True) if slope else arc(x,*args[:3])[0]
            val, err = (half*y).integral()
            err = 4*err + S//(10**15 if slope else 10**39)
        else:
            a0, e0 = visit(2*i, j+1, lo, middle, 2*node if split else None)
            a1, e1 = visit(2*i+1, j+1, middle, hi, 2*node+1 if split else None)
            val, err = a0+a1, e0+e1
        if node:
            target = f'({val}) {err}' if j else f'(j{k}.value {mode}) (tol {mode})'
            decl = f'theorem ok{node} : score (x{node}.run j{k} {mode}) {target} :='
            if split:
                out.append(f'{decl}\n  Job.fit (a:=j{k}) (b:=x{node}) (v:={mode}) '
                           f'(by decide +kernel) ok{2*node} ok{2*node+1} (by decide +kernel)\n')
            else:
                out.append(f'{decl} by decide +kernel\n')
        return val, err

    _, err = visit(0, 0, *args[3:], 1)
    name = f'Case{k}{code}'
    print(f'{name} has {len(partition)} panels with estimated total error {err/S:.6g}')
    out += [f'end {name}\n',
            f'theorem mid{k}{code} : j{k}.done {mode} := ⟨{name}.partition, {name}.ok1⟩\n',
            'end Low77.Packed.Data\n']
    return '\n'.join(out)


def propose():
    centers = {}
    for k in range(5,12):
        center, partition, _ = run(mark(k),k)
        centers[k] = center, set(partition)
    yield "ArcNumbers", numbers(centers)
    yield "PackWallData", walls(centers)
    yield "CertNumbers", certificates(centers)
    for k in range(5,12):
        for slope in (False,True):
            name = f"Wave{k}{'S' if slope else 'V'}"
            yield name, job(k, *centers[k], slope)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Write copies to this directory')
    opt = parser.parse_args()
    source = work.parent / 'formal' / 'lean' / 'Quartic77' / 'Macro'
    if opt.output:
        opt.output.mkdir(parents=True, exist_ok=True)
        if any(opt.output.iterdir()):
            raise ValueError('The output directory must be empty')
    for name, contents in propose():
        path = source / (name + '.lean')
        if opt.output:
            (opt.output / path.name).write_text(contents, encoding='utf-8')
        if contents != path.read_text(encoding='utf-8'):
            raise ValueError(f'Generated data differ in {path.name}')
        print(f'Checked {path.name}', flush=True)


if __name__ == '__main__':
    main()
