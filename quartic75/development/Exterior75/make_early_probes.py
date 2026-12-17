"""Export the four early peak probes for the Lean integer checks."""
from pathlib import Path
import json

directory = Path(__file__).resolve().parent
logs = [(-2170832805,1294309555), (-455403568,468494629)]
p = ['import PEProbe', '', '/-! # Coordinates of the two earlier peak probes on each window -/',
     'namespace PeakEarly.Cert', 'open MidChord.Poly.Model (val)',
     'set_option autoImplicit false', 'set_option maxRecDepth 16384', '']
for i,(u,v) in enumerate(logs):
    D = json.loads((directory / f'early{i}.json').read_text(encoding='utf-8'))
    for j,d in enumerate(D):
        name = f'P{i}{j}'
        p += [f'namespace {name}', f'def l0 : ℤ := {d["l"]}', f'def a0 : ℤ := {d["a"]}',
              'noncomputable def F0 : ℝ := Dyadic.Contact.height (val l0)',
              f'theorem probe : Probe l0 a0 ({u}) {v} := by constructor <;> decide +kernel',
              'theorem win : Window F0 := probe.win',
              'theorem good : Good F0 := win.good',
              'theorem left : l F0 = val l0 := probe.left_eq',
              'theorem turn : 1/10 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le',
              'theorem mem : h F0 ∈ Peak75.Scalar.launch false ∧ 15/100 < h F0 := launch probe.range',
              f'end {name}', '']
    p += [f'theorem Pair{i}.order : P{i}0.F0 < P{i}1.F0 :=',
          f'  Cert.order P{i}0.probe.point P{i}1.probe.point (by decide +kernel)',
          f'theorem Pair{i}.width : P{i}1.F0 - P{i}0.F0 ≤ 1/10^38 :=',
          f'  narrow P{i}0.probe.point P{i}1.probe.point (by decide +kernel) (by decide +kernel)', '']
p += ['theorem separated : P01.F0 < P10.F0 := Cert.order P01.probe.point P10.probe.point (by decide +kernel)',
      '', '#print axioms P11.good', '#print axioms P11.turn', '#print axioms Pair1.width',
      'end PeakEarly.Cert']
out = directory / 'PEProbeData.lean'
content = '\n'.join(p) + '\n'
if not out.exists() or out.read_text(encoding='utf-8') != content:
    out.write_text(content, encoding='utf-8')
