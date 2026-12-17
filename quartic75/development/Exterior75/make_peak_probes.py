"""Export Peak probe constants. The Lean kernel checks every enclosure."""
from pathlib import Path
import json

directory = Path(__file__).resolve().parent

def emit(module, lines):
    p = directory / f'{module}.lean'
    s = '\n'.join(lines) + '\n'
    if not p.exists() or p.read_text(encoding='utf-8') != s:
        p.write_text(s, encoding='utf-8')

def head(imp, title):
    return [f'import {imp}', '', '/-! # ' + title + ' -/', 'namespace PKChord.Cert',
            'open MidChord.Poly.Model (val)', 'set_option autoImplicit false',
            'set_option maxRecDepth 16384', 'set_option maxHeartbeats 3000000', '']

probes = head('PKProbe', 'Numerical data for fourteen probes of the two peaks')
evidence = head('PKProbeData', 'Statements certifying each peak integral')
evidence += ['structure Evidence (full : Bool) (b0 a0 l0 r0 sr0 sl0 : ℤ) (digits mag : ℕ) (i : ℤ) : Prop where',
             '  anchor : Anchor (ell b0) (val a0) (val l0) (val r0) (val sr0) (val sl0) (1/10^digits)',
             '  signed : 1/10^mag < (i:ℝ)*N full (ell b0)', '']
rows = []
for i in range(7):
    D = json.loads((directory / f'peak{i}.json').read_text(encoding='utf-8'))
    rows.append(D)
    for j,d in enumerate(D):
        name = f'P{i}{j}'
        digs = d['digits']
        cs = [d[t] for t in ['b','a','l','r','sr','sl']]
        cs += [sum(x[-1]['j']) for x in d['arcs']]
        args = 'b0 a0 l0 r0 sr0 sl0 jr0 jl0 j10'
        probes += [f'namespace {name}']
        probes += [f'def {n} : ℤ := {v}' for n,v in zip(args.split(),cs)]
        probes += [f'theorem probe : Probe {args} {digs} := by constructor <;> decide +kernel',
                   'theorem ht : 0 < tauR b0 := probe.ht',
                   f'theorem initial : Initial (ell b0) (val a0) (val sr0) (val sl0) (1/10^{digs}) := probe.initial',
                   'theorem anchor',
                   f'    (hr : |val jr0-JJ (b (ell b0)) (val a0) (val sr0)| ≤ tau (ell b0)*(1/10^{digs})/2)',
                   f'    (hl : |val jl0-JJ (b (ell b0)) (val a0) (val sl0)| ≤ tau (ell b0)*(1/10^{digs})/2)',
                   f'    (ha : |val j10-JJ (b (ell b0)) (val a0) 1| ≤ tau (ell b0)*(1/10^{digs})/2) :',
                   f'    Anchor (ell b0) (val a0) (val l0) (val r0) (val sr0) (val sl0) (1/10^{digs}) :=',
                   '  probe.anchor hr hl ha',f'end {name}', '']
        full = 'true' if i == 0 else 'false'
        mag = [66,66,66,66,75,88,126][i]
        score = '1' if (i+j)%2 else '(-1)'
        evidence += [f'namespace {name}',
                    f'abbrev Evidence := Cert.Evidence {full} b0 a0 l0 r0 sr0 sl0 {digs} {mag} {score}',
                    f'end {name}', '']
emit('PKProbeData',probes + ['end PKChord.Cert'])
emit('PKEvidence',evidence + ['end PKChord.Cert'])

logs = [(-83725106,-5035400820),(-83723930,-5037487423),(-83280720,-6585111588),
        (-83164755,-10041230151),(-83160979,-17440222680),(-83160977,-34087252827),
        (-83160977,-79861108188)]
launch = head('PKProbeHeight\nimport PKProbeData', 'Launch heights and widths of all seven peak windows')
for i,(u,v) in enumerate(logs):
    full = 'true' if i == 0 else 'false'
    width = [52,52,52,52,58,65,84][i]
    for j in range(2):
        name = f'P{i}{j}'
        launch += [f'namespace {name}',
                   f'theorem mem : h (ell b0) ∈ Peak75.Scalar.launch {full} ∧ h (ell b0) < 15/100 :=',
                   f'  mem_of_fit (heightFit (u:=({u})) (v:=({v})) ht (by decide +kernel) (by decide +kernel))',
                   '    (by decide +kernel)',f'end {name}','']
    L,R = f'P{i}0',f'P{i}1'
    launch += [f'namespace Pair{i}',
               f'theorem order : ell {L}.b0 < ell {R}.b0 := ell_order {L}.ht (by decide +kernel)',
               f'theorem width : ell {R}.b0 - ell {L}.b0 ≤ 4/10^{width} :=',
               f'  ell_narrow {L}.ht {R}.ht (by decide +kernel) (by decide +kernel)']
    if i >= 2:
        launch += [f'theorem prev : ell {R}.b0 < ell P{i-1}0.b0 := ell_order {R}.ht (by decide +kernel)']
    launch += [f'end Pair{i}', '']
emit('PKLaunchData',launch + ['#print axioms P61.mem', 'end PKChord.Cert'])
