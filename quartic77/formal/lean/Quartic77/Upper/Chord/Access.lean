import Quartic77.Flow.Central
import Quartic77.Upper.Height

/-! # Points below the tangent energy in the central component -/
namespace Center77.Access
open Quartic77.Fixed Quartic77.Upper Quartic75.Dynamics Set
open Center77.Physical (deficit)
open Quartic77.Upper.Clear (dec)
noncomputable section
set_option autoImplicit false
variable {x y X t : ℝ} {j : Bool} {q : Plane}

theorem error_log : -(dec 4001) ≤ eps*Real.log eps ∧ eps*Real.log eps ≤ 0 := by
  have he := Clear.logdec 125000000
  change _ ≤ Real.log ((1/10:ℝ)^125000000) at he
  rw [←eps_power] at he
  have ht := Clear.esmall 4001 10 (by decide)
  have hu := mul_le_mul_of_nonneg_left he eps_pos.le
  have hp : eps ≤ 1 := by
    simpa only [dec,pow_zero] using Clear.eps_le (n:=0) (by decide)
  constructor
  · push_cast at hu
    linarith only [hu,ht,eps_pos]
  · exact mul_nonpos_of_nonneg_of_nonpos eps_pos.le (Real.log_nonpos eps_pos.le hp)

theorem tiny_bound : G^6*tiny ≤ dec 4001 := by
  have h := suppressed (m:=6) (n:=1) (by decide)
  change G^6*tiny ≤ 1/G^1 at h
  rw [pow_one] at h
  refine h.trans ?_
  rw [G,←one_div_pow]
  exact Clear.dec_le (by decide)

structure Data (j : Bool) (q : Plane) : Prop where
  safe : Clear.Safe q.1 q.2
  interior : 0 < Chart.K q.1 q.2
  sign : if j then 0 < Aux.L q.2 else Aux.L q.2 < 0
  height : Clear.energy q.1 q.2 < Chart.T-2*dec 4000

def offsetX (q : Plane) := q.1-xi
def distY (q : Plane) := |Aux.L q.2|

theorem Data.rep (h : Data j q) : point j (offsetX q) (distY q) = q := by
  apply Prod.ext
  · unfold point offsetX;dsimp;ring
  · have he := h.sign
    unfold point distY
    cases j <;> simp only [sgn,Bool.false_eq_true,if_false,if_true] at he ⊢
    · rw [abs_of_neg he];unfold Aux.L;ring
    · rw [abs_of_pos he];unfold Aux.L;ring

theorem Data.tile (h : Data j q) : tile j (offsetX q) (distY q) := by
  unfold Center77.tile
  rw [h.rep,G,←one_div_pow]
  have he : dec 36002 < |Chart.K q.1 q.2| := h.safe.lowerK
  rw [abs_of_pos h.interior] at he
  exact (Clear.dec_le (by decide)).trans he.le

theorem Data.estimate (h : Data j q) :
    |Chart.T+eps*Real.log eps-Clear.energy q.1 q.2-deficit q| ≤ dec 4001 := by
  have he := Energy.B_lip (b:=false) (b':=true) h.tile h.tile
  rw [sub_self,sub_self,abs_zero,add_zero,add_zero] at he
  have hf := (Geom.unclip_true h.tile).2.2
  have hh := Geom.F_eq (b:=false) h.tile
  rw [Geom.Lid,Chart.m_eq] at hh
  unfold Geom.Z Geom.u Geom.w at hh
  rw [h.rep] at hf hh
  change _ = Real.log (Chart.Q q.1 q.2)+Real.log (Chart.K q.1 q.2)/2789 at hh
  unfold B at he
  rw [hh,hf] at he
  change |Chart.T+eps*Real.log eps-
    (Real.log (Chart.Q q.1 q.2)+Real.log (Chart.K q.1 q.2)/2789+eps*Real.log (Aux.L q.2))-
    (Chart.T+eps*Real.log eps-(Aux.fstar q.1 q.2+eps*Real.log (Aux.L q.2)))| ≤ _
  convert he.trans tiny_bound using 1
  congr 1
  ring

theorem dec_margin : 10*dec 4001 ≤ dec 4000 ∧ dec 4001 ≤ 1/10 := by
  constructor
  · simpa only [pow_one] using Clear.small (n:=4000) (k:=1) (m:=4001) (by decide)
  · simpa only [dec,pow_one] using Clear.dec_le (n:=1) (m:=4001) (by decide)

theorem Data.bounds (h : Data j q) :
    dec 4000+dec 4001 < deficit q ∧ deficit q < 30 := by
  have he := abs_le.mp h.estimate
  constructor
  · linarith only [h.height,he.2,error_log.1,dec_margin.1,Clear.dec_pos 4001]
  · linarith only [h.safe.floor,he.1,error_log.2,Chart.T_ceiling,dec_margin.2]

theorem Data.Y (h : Data j q) : ∃ Y ∈ Icc (-4:ℝ) 2, stretch true Y = distY q := by
  let t := distY q
  have ht : 0 < t := abs_pos.mpr h.safe.off
  have hv : t ≤ 1 := (le_abs_self _).trans (coords h.tile).2
  have ha : Chart.Q q.1 q.2 ≤ 1 := by
    rw [Chart.Q_formula];linarith only [sq_nonneg q.1,sq_nonneg q.2]
  have hb : Chart.K q.1 q.2 ≤ 1 := by
    unfold Chart.K Aux.K
    linarith only [mul_nonneg (by linarith only [Chart.p_bounds.1] : (0:ℝ) ≤ Quartic77.Fixed.Data.p)
      (sq_nonneg (Aux.U q.1 q.2)),mul_nonneg (by linarith only [Chart.q_bounds.1] : (0:ℝ) ≤ Quartic77.Fixed.Data.q)
      (sq_nonneg (Aux.W q.1 q.2))]
  have hl : -30 ≤ eps*Real.log t := by
    have he := h.safe.floor
    change _ < Real.log (Chart.Q q.1 q.2) + Real.log (Chart.K q.1 q.2)/2789 +
      eps*Real.log (Aux.L q.2) at he
    dsimp only [t,distY]
    rw [Real.log_abs]
    linarith only [he,Real.log_nonpos h.safe.posQ.le ha,Real.log_nonpos h.interior.le hb]
  have hu := mul_nonpos_of_nonneg_of_nonpos eps_pos.le (Real.log_nonpos ht.le hv)
  let f := fun z : ℝ => z^3+eta*z
  have hc : Continuous f := by unfold f;fun_prop
  have hm : t+eta*Real.log (t/eta) ∈ Icc (f (-4)) (f 2) := by
    unfold f eta
    rw [Real.log_div ht.ne' eps_pos.ne']
    constructor <;>linarith only [ht,hv,hl,hu,eps_pos,error_log.1,error_log.2,dec_margin.2]
  obtain ⟨Y,hY,hy⟩ := intermediate_value_Icc (by norm_num : (-4:ℝ) ≤ 2) hc.continuousOn hm
  exact ⟨Y,hY,(stretch_unique ht hy.symm).symm⟩

end
end Center77.Access
