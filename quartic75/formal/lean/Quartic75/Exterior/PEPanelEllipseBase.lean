import Quartic75.Exterior.PEPanelData
import Quartic75.Exterior.PEMassBase
import Quartic75.Exterior.PKPointBase

/-! # Normalized masses on the two axes of the reference ellipse -/
namespace PeakEarly.Verify.Ell
noncomputable section
open Quartic75 Set LateChord.ArcSize
set_option autoImplicit false
local notation "m" => Chart.m

def ends := Icc (11/100:ℝ) (66/100)
def line (x s : ℝ) := x+(3*x/4-x)*s
def shape (j : Bool) (z : ℝ) := parts j z (ue z) (we z)
def raw (j : Bool) (z : ℝ) := if j then eU z-eW z else eU z+eW z
def G (j : Bool) (x z : ℝ) := (z/x)^m * shape j z / z^2
def J (j : Bool) (x : ℝ) := ∫ z in L..x, G j x z
def curve (j : Bool) (x : ℝ) : Curve := ⟨if j then .jump else .base, x,3*x/4,1⟩
def f (j : Bool) (x s : ℝ) := x/4*G j x (line x s)

variable {x s z : ℝ}

theorem Yp_mem : Yp ∈ ends := ⟨by linarith only [Yp_bounds.1],by linarith only [Yp_bounds.2]⟩
theorem Z_mem {F : ℝ} (ht : Good F) : Z F ∈ ends :=
  ⟨(ht.small.trans ht.lower).le,ht.zl.le⟩

theorem L_bounds : 2/100 ≤ L ∧ L ≤ 3/100 := by
  have hp := one_div_le_one_div_of_le (show (0:ℝ)<1025/1000 by norm_num) Peak75.p_bounds.1.le
  have hq := one_div_le_one_div_of_le Peak75.Coords.p_pos Peak75.p_bounds.2.le
  change 2/100 ≤ 1-1/p ∧ 1-1/p ≤ 3/100
  constructor <;> linarith only [hp,hq]

theorem pos (hx : x ∈ ends) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

theorem cut (hx : x ∈ ends) : L ≤ 3*x/4 ∧ 3*x/4 ≤ x :=
  ⟨by linarith only [L_bounds.2,hx.1],by linarith only [hx.1]⟩

theorem line_mem (hx : x ∈ ends) (hs : s ∈ Icc (0:ℝ) 1) : line x s ∈ Icc (3*x/4) x := by
  unfold line
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs.2 (pos hx).le]
  · linarith only [mul_nonneg (pos hx).le hs.1]

theorem raw_cont (j : Bool) : Continuous (raw j) := by
  cases j
  · exact eU_cont.add eW_cont
  · exact eU_cont.sub eW_cont

theorem raw_eq (j : Bool) (hx : 0 < x) (hz : 0 < z) :
    G j x z = (x^m)⁻¹ * raw j z := by
  unfold G shape raw parts eU eW
  rw [Real.div_rpow hz.le hx.le,Real.rpow_sub hz,Real.rpow_two]
  cases j <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring

theorem G_cont (j : Bool) (hx : 0 < x) (hz : 0 < z) : ContinuousAt (G j x) z := by
  have h : Continuous (fun z => (x^m)⁻¹*raw j z) := continuous_const.mul (raw_cont j)
  exact h.continuousAt.congr_of_eventuallyEq ((lt_mem_nhds hz).mono (fun _ hh => raw_eq j hx hh))

theorem J_eq (j : Bool) (hx : x ∈ ends) :
    J j x = (x^m)⁻¹ * (∫ z in L..x, raw j z) := by
  rw [J,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le ((cut hx).1.trans (cut hx).2)] at hz
  exact raw_eq j (pos hx) (EllipseRef.L_pos.trans_le hz.1)

theorem H_bounds (hz : z ∈ Icc (0:ℝ) 1) : |H₁ z| ≤ 18000 ∧ |H₂ z| ≤ 18000 := by
  have hv : |z| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
  exact ⟨H_size a0_size a1_size a2_size hv,H_size a3_size a4_size a5_size hv⟩

theorem root_upper (hz : z ∈ Icc (0:ℝ) 1) : |ue z| ≤ 2 ∧ |we z| ≤ 2 := by
  have hu := mul_nonneg Peak75.Coords.q_pos.le hz.1
  have hw := mul_le_mul_of_nonneg_left hz.2 Peak75.Coords.p_pos.le
  unfold ue we
  constructor <;> rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff] <;>
    refine ⟨by norm_num,(div_le_iff₀ Dyadic.ChordForm.delta_pos).mpr ?_⟩ <;>
    linarith only [hu,hw,Peak75.q_bounds.2,PKChord.delta_range.1]

theorem shape_bound (j : Bool) (hz : z ∈ Icc (0:ℝ) 1) : |shape j z| ≤ 10^5 := by
  have h1 := prod (H_bounds hz).2 (root_upper hz).1
  have h2 := prod (H_bounds hz).1 (root_upper hz).2
  cases j
  · exact (plus h1 h2).trans (by norm_num)
  · exact (minus h1 h2).trans (by norm_num)

theorem G_bound (j : Bool) (hx : x ∈ ends) (hz : z ∈ Icc L x) :
    |G j x z| ≤ 10^9*(z/x)^m := by
  have hp := EllipseRef.L_pos.trans_le hz.1
  have hr := Real.rpow_pos_of_pos (div_pos hp (pos hx)) m
  have hh : 1/10000 ≤ z^2 := by nlinarith only [L_bounds.1,hz.1]
  have hg := shape_bound j ⟨hp.le,by linarith only [hz.2,hx.2]⟩
  rw [G,abs_div,abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg z),div_le_iff₀ (sq_pos_of_pos hp)]
  linarith only [mul_le_mul_of_nonneg_left hg hr.le,mul_le_mul_of_nonneg_left hh hr.le]

end
end PeakEarly.Verify.Ell
