import Quartic75.Exterior.PEMassDiff
import Quartic75.Exterior.PEBaseWall
import Quartic75.Exterior.PEEllipse

/-! # The exact residual identity on the two early peak windows -/

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

open MeasureTheory
open Peak75.Nominal (uD_cont wD_cont prim prim_diff)
variable {F : ℝ}

lemma lowZ_der (F s : ℝ) : HasDerivAt (lowZ F) (2*(Z F-a F)*s) s := by
  apply (((((hasDerivAt_id' s).pow 2).const_mul (Z F-a F)).const_add (a F))).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

namespace Good
variable (ht : Good F)
include ht

lemma low_eq : low F = 2*(∫ z in a F..Z F, uD F z) := by
  have he : ContinuousOn (uD F) (lowZ F '' uIcc (0:ℝ) 1) := by
    rintro _ ⟨s,_,rfl⟩
    exact (uD_cont F (add_pos_of_pos_of_nonneg ht.turns.pos
      (mul_nonneg (sub_nonneg.mpr ht.lower.le) (sq_nonneg s)))).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' (fun s _ => lowZ_der F s)
    (show ContinuousOn (fun s => 2*(Z F-a F)*s) (uIcc (0:ℝ) 1) by fun_prop) he
  simp only [Function.comp_apply] at h
  rw [show lowZ F 0 = a F by unfold lowZ;ring,show lowZ F 1 = Z F by unfold lowZ;ring] at h
  rw [←h,←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (by intro s _;unfold Dlo;ring)

lemma payload :
    (∫ z in Z F..Y F, EW F z-EU F z) =
      (∫ z in Z F..Y F, uD F z) + (∫ z in Z F..Y F, wD F z) -
        ((∫ z in Z F..Y F, eU z)+(∫ z in Z F..Y F, eW z))/weight F := by
  have hd (z : ℝ) (hz : z ∈ uIcc (Z F) (Y F)) : z ∈ Icc (a F) (b F) := by
    rw [uIcc_of_le ht.ZY.le] at hz
    exact ⟨ht.lower.le.trans hz.1,hz.2.trans ht.upper.le⟩
  have hi : IntervalIntegrable (uD F) volume (Z F) (Y F) := ContinuousOn.intervalIntegrable
    (fun z hz => (uD_cont F (ht.turns.pos.trans_le (hd z hz).1)).continuousWithinAt)
  have hj : IntervalIntegrable (wD F) volume (Z F) (Y F) := ContinuousOn.intervalIntegrable
    (fun z hz => (wD_cont F (ht.turns.pos.trans_le (hd z hz).1)).continuousWithinAt)
  have hu := eU_cont.intervalIntegrable (μ:=volume) (Z F) (Y F)
  have hv := eW_cont.intervalIntegrable (μ:=volume) (Z F) (Y F)
  calc
    _ = ∫ z in Z F..Y F, (uD F z+wD F z)-(eU z+eW z)/weight F :=
      intervalIntegral.integral_congr (by
        intro z hz;dsimp only;rw [ht.u_eq (hd z hz),ht.w_eq (hd z hz).1];ring)
    _ = _ := by
      rw [intervalIntegral.integral_sub (hi.add hj) ((hu.add hv).div_const _),
        intervalIntegral.integral_add hi hj,intervalIntegral.integral_div,intervalIntegral.integral_add hu hv]

lemma bridge :
    (∫ z in Y F..Ym, EU F z) = (∫ z in Y F..Ym, eU z)/weight F - ∫ z in Y F..Ym, uD F z := by
  have hd (z : ℝ) (hz : z ∈ uIcc (Y F) Ym) : z ∈ Icc (a F) (b F) := by
    rw [uIcc_of_le ht.yr_gt.le] at hz
    exact ⟨ht.lower.le.trans (ht.ZY.le.trans hz.1),hz.2.trans ht.crest_gt.le⟩
  have hi : IntervalIntegrable (uD F) volume (Y F) Ym := ContinuousOn.intervalIntegrable
    (fun z hz => (uD_cont F (ht.turns.pos.trans_le (hd z hz).1)).continuousWithinAt)
  have hu := eU_cont.intervalIntegrable (μ:=volume) (Y F) Ym
  calc
    _ = ∫ z in Y F..Ym, eU z/weight F-uD F z :=
      intervalIntegral.integral_congr (by intro z hz; dsimp only; rw [ht.u_eq (hd z hz)];ring)
    _ = _ := by rw [intervalIntegral.integral_sub (hu.div_const _) hi,intervalIntegral.integral_div]

theorem test_eq : test F = body F + wall F + shift F + PeakEarly.crest F + LowChord.ref F := by
  have hL := EllipseRef.L_pos
  have hA := EllipseRef.A_pos
  have ha := ht.turns.pos
  have hb := ha.trans ht.turns.order
  have hZ := ht.Zp
  have hY := ht.Y_pos
  have hM := hY.trans ht.yr_gt
  have U {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (∫ z in x..y, eU z) = prim eU y - prim eU x :=
    prim_diff (fun _ => eU_cont.continuousAt) hx hy
  have W {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (∫ z in x..y, eW z) = prim eW y - prim eW x :=
    prim_diff (fun _ => eW_cont.continuousAt) hx hy
  have D {x y : ℝ} (hx : 0 < x) (hy : 0 < y) := prim_diff (uD_cont F) hx hy
  unfold test Peak75.Nominal.test h
  simp only [sub_sub_cancel,Bool.false_eq_true,if_false]
  change Peak75.Nominal.lower F (a F) (b F) (l F) (r F) = _
  rw [Peak75.Nominal.lower,ht.wall_eq,body,ht.low_eq,jump,base,patch,ht.payload,ht.bridge,
    shift,ellipse_eq,PeakEarly.crest,LowChord.ref,S,
    intervalIntegral.integral_add (eU_cont.intervalIntegrable _ _) (eW_cont.intervalIntegrable _ _)]
  change wall F + eu (r F)/weight F + (∫ z in a F..b F,uD F z) + (∫ z in Y F..b F,uD F z) +
    (∫ z in a F..Z F,uD F z)+(∫ z in Z F..Y F,wD F z) = _
  rw [show Q (r F) = Y F from rfl,D ha hb,D hY hb,D ha hZ,D hZ hY,D hY hM,D hM hb,
    U hL hZ,U hZ hY,U hY hM,U hL hA,U hY hA,U hM hA,W hL hZ,W hZ hY,W hL hY]
  ring

end Good

#print axioms Good.test_eq

end
end PeakEarly
