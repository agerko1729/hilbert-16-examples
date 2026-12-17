import Quartic77.Upper.Chord.UTail
import Quartic77.Upper.Chord.ArcFlux

/-! # Monotonicity of the regular wall primitive near its right pole -/
namespace Low77.Last
open Set Fine Fractions Fractions.High
noncomputable section
variable {F s t : ℝ}

def pole := Ico (904/1000:ℝ) (epX true)

theorem pole_pos (h : t ∈ pole) : 0 < Q t ∧ 0 ≤ Arc.numW t := by
  have e := intF 904000 932941 (10^6) (by norm_num) (x:=t)
    (by push_cast;constructor <;>linarith only [h.1,h.2,ep_right.2])
  have l := twoF.mul e
  have q := QF e
  have f := (EF true).sub e
  have h₁ := ((y4F.mul q.sq).add (l0F.mul (Z0F.add e.sq))).add (l.mul (l1F.sub gF))
  have h₂ := (((twoF.mul rootF).mul l3F).sub (l.mul (l2F.sub (mF.mul slF)))).mul q
  have hn := (f.mul (h₁.add h₂)).sub ((srF.sub slF).mul q.sq)
  have hp := (hn.range 0 10000 1 (by decide +kernel)).1
  have hq := (q.range 4 100 100 (by decide +kernel)).1
  push_cast at hp hq
  refine ⟨by linarith only [hq],?_⟩
  unfold Arc.numW Arc.v0 Arc.v1 Arc.v2 Arc.v3 Arc.v4
  simpa only [zero_div] using hp

theorem wall_mono : MonotoneOn Arc.wall pole := by
  have hd (x : ℝ) (hx : x ∈ pole) := Arc.wall_has (pole_pos hx).1 hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(hd x h).deriv]
  exact div_nonneg (pole_pos h).2 (mul_nonneg (sub_nonneg.mpr h.2.le) (sq_nonneg _))

theorem EndBand.left_wall (h : EndBand F) {l : Cert.Logs}
    (hp : l.OK (EI false) true) (hq : 1351*_root_.Dyadic.S ≤ (Arc.valueI (EI false) l).lo) :
    1350 ≤ Arc.wall (x false F) := by
  have ht := (Arc.value_fit hp (EF false)).1
  have hr : (1351:ℝ)*_root_.Dyadic.S ≤ (Arc.valueI (EI false) l).lo := by exact_mod_cast hq
  have hs : 1351 ≤ Arc.wall (epX false) := by
    apply le_of_mul_le_mul_left _ _root_.Dyadic.S_pos
    linarith only [ht,hr]
  have he := Arc.wall_diff (x:=x false F) (y:=epX false)
    ⟨(Arc.walls h.good false).1,h.good.left.le⟩
    ⟨by linarith only [ep_left.1],by linarith only [ep_left.2]⟩
  linarith only [hs,(abs_le.mp he).1,h.loc]

theorem ep_strict : 932940742316/10^12 < epX true := by
  have h := ((EF true).range 9329407423161 9329407423170 (10^13) (by decide +kernel)).1
  push_cast at h
  linarith only [h]

end
end Low77.Last
