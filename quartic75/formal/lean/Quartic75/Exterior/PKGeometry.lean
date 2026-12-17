import Quartic75.Exterior.PKGeomBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A uniform lower bound for the radical at the two turns

The square root of k is convex in Q. The difference between the
chord of k and k itself dominates the variance of the two endpoint
square roots with weights H and 1-H.
-/
namespace PKChord
open Quartic75 Set
open Dyadic.ChordForm (delta delta_pos)
noncomputable section
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

theorem delta_range : 10 < delta ∧ delta < 12 := by
  unfold delta
  constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2,Chart.q_bounds.1,Chart.q_bounds.2]

private def root (F z : ℝ) := Real.exp (Chart.m/2*(F-Real.log z))
private theorem root_pos (F z : ℝ) : 0 < root F z := Real.exp_pos _

private theorem root_sq (F z : ℝ) : root F z ^ 2 = Peak75.Nominal.kAt F z := by
  unfold root Peak75.Nominal.kAt
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

private theorem root_chord {a b r : ℝ} (F : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : r ∈ I) :
    root F (r*a+(1-r)*b) ≤ r*root F a+(1-r)*root F b := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 ha hb hr.1 (sub_nonneg.mpr hr.2) (by ring)
  simp only [smul_eq_mul] at h
  have hn := mul_le_mul_of_nonneg_left h (show 0 ≤ Chart.m/2 by linarith only [Chart.m_pos])
  let x := Chart.m/2*(F-Real.log a)
  let y := Chart.m/2*(F-Real.log b)
  have he : Chart.m/2*(F-Real.log (r*a+(1-r)*b)) ≤ r*x+(1-r)*y := by
    unfold x y
    linarith only [hn]
  exact (Real.exp_le_exp.mpr he).trans
    (convexOn_exp.2 (mem_univ x) (mem_univ y) hr.1 (sub_nonneg.mpr hr.2) (by ring))

namespace Good

theorem D_lower (ht : Good l) (hs : s ∈ I) : 6/1000 * (t s)^2 ≤ D l s := by
  let r := H s
  let A := root (F l) (a l)
  let B := root (F l) (b l)
  have hm : r ∈ I := H_mem hs
  have hA : A^2 = kappa l := by unfold A; rw [root_sq,← ht.turns.lo]; rfl
  have hB : B^2 = tau l := by unfold B; rw [root_sq,← ht.turns.hi,qb]
  have hC : 17/100 < A := by nlinarith only [hA,ht.kleft.1,show 0 < A from root_pos _ _]
  have hD : B < 9/100 := by nlinarith only [hB,ht.scale]
  have hE : 6/1000 ≤ (A-B)^2 := by nlinarith only [hC,hD]
  have ht2 : (t s)^2 ≤ r*(1-r) := by
    rw [t,mul_pow]
    exact mul_le_mul (H_range hs).1 (H_range hs).2 (sq_nonneg _) hm.1
  have hz : z l s = r*a l+(1-r)*b l := by unfold z zz r; ring
  have hF := root_chord (F l) ht.turns.pos (ht.turns.pos.trans ht.turns.order) hm
  rw [← hz] at hF
  have hG := pow_le_pow_left₀ (root_pos _ _).le hF 2
  rw [root_sq,kAt_eq] at hG
  have hlin : q*(1-z l s)-1 = r*A^2+(1-r)*B^2 := by
    rw [hA,hB,← qb,hz,kappa]
    ring
  calc
    _ ≤ (A-B)^2*(r*(1-r)) := mul_le_mul hE ht2 (sq_nonneg _) (sq_nonneg _)
    _ = r*A^2+(1-r)*B^2 - (r*A+(1-r)*B)^2 := by ring
    _ ≤ _ := by rw [D,hlin]; exact sub_le_sub_left hG _

theorem D_nonneg (ht : Good l) (hs : s ∈ I) : 0 ≤ D l s :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans (ht.D_lower hs)

theorem U_sq (ht : Good l) (hs : s ∈ I) : (U l s)^2 = D l s / delta :=
  Real.sq_sqrt (div_nonneg (ht.D_nonneg hs) delta_pos.le)

theorem W_rad (ht : Good l) (hs : s ∈ I) :
    1/2 ≤ 1-p+p*z l s+k l s ∧ 1-p+p*z l s+k l s ≤ 3 := by
  have hp : 0 ≤ p := by linarith only [Chart.p_bounds.1]
  obtain ⟨ha,hb⟩ := ht.z_bounds hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.le hp,Chart.p_bounds.2,k_pos l s]
  · linarith only [mul_le_mul_of_nonneg_left hb.le hp,hp,ht.k_bound hs]

theorem W_sq (ht : Good l) (hs : s ∈ I) : (W l s)^2 = (1-p+p*z l s+k l s)/delta :=
  Real.sq_sqrt (div_nonneg (le_trans (by norm_num) (ht.W_rad hs).1) delta_pos.le)

theorem W_bounds (ht : Good l) (hs : s ∈ I) : 1/10 ≤ W l s ∧ W l s ≤ 1 := by
  have hw : 0 ≤ W l s := Real.sqrt_nonneg _
  obtain ⟨hl,hu⟩ := ht.W_rad hs
  constructor
  · rw [← sq_le_sq₀ (by norm_num) hw,ht.W_sq hs,le_div_iff₀ delta_pos]
    linarith only [hl,delta_range.2]
  · rw [← sq_le_sq₀ hw (by norm_num),ht.W_sq hs,div_le_iff₀ delta_pos]
    linarith only [hu,delta_range.1]

theorem U_lower (ht : Good l) (hs : s ∈ I) : 1/100*t s ≤ U l s := by
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (t_nn hs)) (Real.sqrt_nonneg _)).mp
  change _ ≤ U l s ^ 2
  rw [ht.U_sq hs,le_div_iff₀ delta_pos]
  linarith only [ht.D_lower hs,mul_le_mul_of_nonneg_left delta_range.2.le (sq_nonneg (t s)),sq_nonneg (t s)]

theorem U_upper (ht : Good l) (hs : s ∈ I) : U l s ≤ 1 := by
  have hq : 0 ≤ q := by linarith only [Chart.q_bounds.1]
  have hd : D l s ≤ kappa l := by
    unfold D kappa
    linarith only [mul_le_mul_of_nonneg_left (ht.z_mem hs).1 hq,k_pos l s]
  apply (sq_le_sq₀ (show 0 ≤ U l s from Real.sqrt_nonneg _) (by norm_num)).mp
  rw [ht.U_sq hs,div_le_iff₀ delta_pos]
  linarith only [hd,ht.kleft.2,delta_range.1]

#print axioms U_lower
end Good
end
end PKChord
