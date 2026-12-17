import Quartic75.Medium.MCWallContact
import Quartic75.Medium.MCIntegrandSmooth

/-!
# Integral with matching wall and oval endpoints

We add the derivative of the product `wallF * offset` to the reduced
short-chord integrand to obtain `R`. This product vanishes at both
contacts.
-/

namespace MidChord
open Quartic75 Dyadic Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {b x y : ℝ}

theorem R_cont (hb : b ∈ right) : ContinuousOn (fun x => R x b) domain :=
  fun _ hx => ((R_smooth hx hb).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

theorem R_integrable (hb : b ∈ right) (hx : x ∈ domain) (hy : y ∈ domain) :
    IntervalIntegrable (fun t => R t b) volume x y :=
  ((R_cont hb).mono (ordConnected_Ioo.uIcc_subset hx hy)).intervalIntegrable

private lemma correction_deriv (hb : b ∈ right) (hx : x ∈ Icc (A b) b) :
    HasDerivAt (fun y => ChordForm.wallF y * ChordForm.offset (v b) y)
      (R x b - ChordForm.integrand x (ChordForm.offset (v b) x)) x := by
  have c := contacts hb
  have hdom : x ∈ domain := ⟨(left_sub (av hb)).1.trans_le hx.1,hx.2.trans_lt (right_sub hb).2⟩
  have hk : ChordForm.arcK (v b) x = k x b := by
    rw [ChordForm.arcK, ← c.right]
    rfl
  have hu : ChordForm.arcU (v b) x = u x b := by
    rw [ChordForm.arcU, ChordForm.usq,hk]
    rfl
  have hw : ChordForm.arcW (v b) x = w x b := by
    rw [ChordForm.arcW, ChordForm.wsq,hk]
    rfl
  obtain ⟨hq,hk'⟩ := c.arc_conics hx
  obtain ⟨hwU,hwW⟩ := ChordForm.wall_signs (c.range hx)
  obtain ⟨rU,rW⟩ := ChordForm.arc_radicals hq (c.arc_height hx) (c.arc_pos hx).2
    (c.pos hx).2 hwU hwW (c.arc_signs hx).1 (c.arc_signs hx).2
  rw [hk',hk,hu] at rU
  rw [hk',hk,hw] at rW
  have hF := (ChordForm.wallF_smooth (c.pos hx).1.ne' (c.pos hx).2.ne').differentiableAt_one
  have he : HasDerivAt (ChordForm.offset (v b)) (df x) x :=
    (f_der hdom).sub_const _
  apply (hF.hasDerivAt.mul he).congr_deriv
  simp only [R,ChordForm.integrand,← rU,← rW,ChordForm.dzCoeff,Q,K,div_eq_mul_inv,mul_inv_rev]
  ring

theorem value (hb : b ∈ right) : I b = ∫ x in A b..b, R x b := by
  have c := contacts hb
  have hR := R_integrable hb (left_sub (av hb)) (right_sub hb)
  have hG : IntervalIntegrable (fun x => ChordForm.integrand x (ChordForm.offset (v b) x))
      volume (A b) b := ContinuousOn.intervalIntegrable_of_Icc c.ab.le
    (fun _ hx => (ChordForm.wall_cont (v := v b) (c.range hx)).2.continuousWithinAt)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => correction_deriv hb (show x ∈ Icc (A b) b from (uIcc_of_le c.ab.le) ▸ hx))
    (hR.sub hG)
  rw [intervalIntegral.integral_sub hR hG] at hi
  simp only [ChordForm.offset,c.left,c.right,sub_self,mul_zero] at hi
  rw [I,ChordForm.chord_reduced (v_bounds hb).1 (v_bounds hb).2 c]
  exact (sub_eq_zero.mp hi).symm

end
end MidChord
