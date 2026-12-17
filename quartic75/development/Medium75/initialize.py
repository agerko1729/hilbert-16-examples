"""Seed Medium75 from Flow75. Never overwrite a worker's edits."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
old = root.parent / 'Flow75'


def rename(m):
    return m[0].replace('LM','LN').replace('UM','UN').replace(
        'Fourteen','TwentyTwo').replace('Seven','Four')


shared = {
    'LMCount': {'': 'band_traces trace_count band_count'},
    'LMFormBase': {'': 'alpha_eq theta_linear psi_linear'},
    'LMPhysicalTime': {'.Physical': 'segment_pos segment_neg'},
    'LMEnergyBase': {'.Geom': 'vi vj sl zi li zij lij pc qc cc ec uU uW nu_eq npos nc vi_size '
                     'vj_size plus minus prod sq divide n2 shift_size conics zi_true zi_false '
                     'z11 l11 zi_size li_size l1_size zij_size lij_size'},
    'LMStretchAux': {'.Wall': 'actual actual_pos actual_eq first second actual_D first_D '
                     'actual_smooth nominal nominal_D nominal_DD nominal_smooth'},
    'LMStretchBounds': {'.Wall': 'control'},
    'LMNominalPath': {'.Nominal': 'Curve', '.Nominal.Curve':
                      'z pull z_smooth pull_cont wall arc integral'},
    'UMNominalAngles': {'.Upper.Nominal': 'X Y angles'},
    'UMPrimitive': {'.Nominal.Oval': 'potential potential_cont potential_deriv short',
                    '.Nominal.Curve': 'oval full_integral'},
    'UMPolarBand': {'.Upper.Polar': 'band_growth'},
    'LMPair': {'': 'PairBound', '.PairBound': 'nonneg mono enlarge equal neg add sub '
               'mul inv_bounds inv inverseDerivative'},
}


def generate(k, text):
    text = text.replace('Cap75','Mid75')
    text = re.sub(r'\b[LU]M[A-Za-z0-9_]+', rename, text)
    if k in shared:
        deps = re.findall(r'^import ([LU]N\w+)', text, re.M)
        text = ''.join(f'import {name}\n' for name in (k, *deps))
        for ns, names in shared[k].items():
            text += f'\nnamespace Mid75{ns}\nexport Cap75{ns} ({names})\nend Mid75{ns}\n'
    if k == 'LMData':
        text = text.replace('abbrev a := Cheb.ordinary', 'def a : ℝ := 1/3000')
        text = (text[:text.index('theorem a_bounds')] +
                'theorem a_bounds : 1/10^22 < a ∧ a < 34/100000 := by norm_num [a]\n\n' +
                text[text.index('theorem a_pos'):])
    if k == 'LMEnergyBase':
        text += """
namespace Mid75.Geom
open Quartic75

theorem rotate {x y : ℝ} (hx : |x| ≤ 12/1000) (hy : |y| ≤ 26/100) :
    |Aux.U x y| ≤ 11/100 ∧ |Aux.W x y| ≤ 25/100 :=
  ⟨(minus (prod cc hx) (prod ec hy)).trans (by norm_num),
    (plus (prod ec hx) (prod cc hy)).trans (by norm_num)⟩
end Mid75.Geom
"""
    if k == 'LMEnergyData':
        text = text.replace('|a| ≤ 3/10^22', '|a| ≤ 34/100000').replace(
            '|(point X t).1| ≤ 1/100', '|(point X t).1| ≤ 12/1000').replace(
            '|Zi true X t| ≤ 2/100', '|Zi true X t| ≤ 24/1000')
    if k == 'LMStretch':
        text = ('import LMStretch\n' + text[:text.index('private theorem errors')] +
                'export Cap75.Wall (estimates)\n\n' + text[text.index('end Wall'):])
    return text


if __name__ == '__main__':
    for src in sorted(old.glob('[LU]M*.lean')):
        dest = root / re.sub(r'^[LU]M\w+', rename, src.name)
        if not dest.exists():
            text = generate(src.stem, src.read_text('utf8'))
            with dest.open('x', encoding='utf8', newline='\n') as f:
                f.write(text)
            print(dest.name)
