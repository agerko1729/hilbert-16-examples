import Quartic77.Upper.TouchMatch
import Quartic77.Upper.TouchCoords

/-! Uniform height estimates for the angular rays. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {h k : ℝ}
namespace Const
theorem small {v : ℝ} {n : ℕ} (hv : |v| ≤ 10^n) : Duo |h-k| n v v :=
  Duo.const (abs_nonneg _) hv
theorem cast {v : ℚ} {n : ℕ} (hv : |v| ≤ 10^n) : Duo |h-k| n (v:ℝ) v :=
  small (by exact_mod_cast hv)
theorem bc : Duo |h-k| 0 (Data.c:ℝ) Data.c :=
  cast (Data.c_size.trans (by norm_num))
theorem be : Duo |h-k| 0 (Data.e:ℝ) Data.e :=
  cast (Data.e_size.trans (by norm_num))
theorem bp : Duo |h-k| 2 (Data.p:ℝ) Data.p :=
  cast (Data.p_size.trans (by norm_num))
theorem bq : Duo |h-k| 2 (Data.q:ℝ) Data.q :=
  cast (Data.q_size.trans (by norm_num))
theorem bd : Duo |h-k| 0 (Data.d:ℝ) Data.d :=
  cast (by rw [abs_le];constructor <;> linarith only [Data.d_bounds.1,Data.d_bounds.2])
theorem bgamma : Duo |h-k| 0 (Data.gamma:ℝ) Data.gamma :=
  cast (Data.gamma_size.trans (by norm_num))
theorem bm : Duo |h-k| 4 (Data.m:ℝ) Data.m :=
  small (by change |Chart.m| ≤ _;rw [Chart.m_eq];norm_num)
theorem ba0 : Duo |h-k| 1 (Data.a0:ℝ) Data.a0 :=
  cast (Data.a0_size.trans (by norm_num))
theorem ba1 : Duo |h-k| 1 (Data.a1:ℝ) Data.a1 :=
  cast (Data.a1_size.trans (by norm_num))
theorem ba2 : Duo |h-k| 1 (Data.a2:ℝ) Data.a2 :=
  cast (Data.a2_size.trans (by norm_num))
theorem ba3 : Duo |h-k| 1 (Data.a3:ℝ) Data.a3 :=
  cast (Data.a3_size.trans (by norm_num))
theorem ba4 : Duo |h-k| 1 (Data.a4:ℝ) Data.a4 :=
  cast (Data.a4_size.trans (by norm_num))
theorem ba5 : Duo |h-k| 1 (Data.a5:ℝ) Data.a5 :=
  cast (Data.a5_size.trans (by norm_num))
theorem bg : Duo |h-k| 1 (Data.g:ℝ) Data.g :=
  cast (Data.g_size.trans (by norm_num))
theorem buU : Duo |h-k| 2 (Data.uU:ℝ) Data.uU :=
  cast (Data.uU_size.trans (by norm_num))
theorem buW : Duo |h-k| 2 (Data.uW:ℝ) Data.uW :=
  cast (Data.uW_size.trans (by norm_num))
theorem bt0 : Duo |h-k| 1 (Data.t0:ℝ) Data.t0 :=
  cast (Data.t0_size.trans (by norm_num))
theorem bt1 : Duo |h-k| 1 (Data.t1:ℝ) Data.t1 :=
  cast (Data.t1_size.trans (by norm_num))
theorem bt3 : Duo |h-k| 1 (Data.t3:ℝ) Data.t3 :=
  cast (Data.t3_size.trans (by norm_num))
theorem bt5 : Duo |h-k| 1 (Data.t5:ℝ) Data.t5 :=
  cast (Data.t5_size.trans (by norm_num))
theorem br0 : Duo |h-k| 5 (Data.r0:ℝ) Data.r0 :=
  cast (Data.correction_sizes.1.trans (by norm_num))
theorem br1 : Duo |h-k| 5 (Data.r1:ℝ) Data.r1 :=
  cast (Data.correction_sizes.2.1.trans (by norm_num))
theorem br2 : Duo |h-k| 5 (Data.r2:ℝ) Data.r2 :=
  cast (Data.correction_sizes.2.2.1.trans (by norm_num))
theorem bs0 : Duo |h-k| 5 (Data.s0:ℝ) Data.s0 :=
  cast (Data.correction_sizes.2.2.2.1.trans (by norm_num))
theorem bs1 : Duo |h-k| 5 (Data.s1:ℝ) Data.s1 :=
  cast (Data.correction_sizes.2.2.2.2.1.trans (by norm_num))
theorem bs2 : Duo |h-k| 5 (Data.s2:ℝ) Data.s2 :=
  cast (Data.correction_sizes.2.2.2.2.2.trans (by norm_num))
theorem one : Duo |h-k| 0 1 1 := small (by norm_num)
theorem two : Duo |h-k| 1 2 2 := small (by norm_num)
theorem three : Duo |h-k| 1 3 3 := small (by norm_num)
theorem five : Duo |h-k| 1 5 5 := small (by norm_num)
theorem mi : Duo |h-k| 0 Chart.m⁻¹ Chart.m⁻¹ := small (by rw [Chart.m_eq];norm_num)
theorem gi : Duo |h-k| 1 gamma⁻¹ gamma⁻¹ := by
  apply small
  have hb : (1:ℝ)/2 < gamma := by
    change (1:ℝ)/2 < (Data.gamma:ℝ)
    rw [div_lt_iff₀ (by norm_num)]
    exact_mod_cast (show (1:ℚ) < Data.gamma*2 by linarith only [Data.gamma_bounds.1])
  rw [abs_of_pos (inv_pos.mpr (by linarith)),←one_div,div_le_iff₀ (by linarith : 0 < gamma)]
  linarith
end Const

namespace Bound
open Const
local infixl:65 " ⊕ᵈ " => Duo.plus
local infixl:65 " ⊖ᵈ " => Duo.minus
local infixl:70 " ⊗ᵈ " => Duo.prod
variable (t : ℝ) (hh : h ∈ band) (hk : k ∈ band)
include hh hk

theorem lam : Duo |h-k| 2 (ang.lam t h) (ang.lam t k) := by
  have hv (z : ℝ) (hz : z ∈ band) : |ang.lam t z| ≤ 10^2 := by
    have ht := ang_safe t hz
    rw [abs_of_pos ht.v_pos];linarith only [ht.vhi]
  have hd (z : ℝ) (hz : z ∈ band) : ‖deriv (ang.lam t) z‖ ≤ 10^2 := by
    have ht := ang_safe t hz
    change |d2 ang.lam t z| ≤ _
    rw [ang_good.lam_inv t hz,abs_neg,abs_inv,abs_of_pos ht.speed_pos,←one_div,div_le_iff₀ ht.speed_pos]
    linarith only [ht.speed_bounds.1]
  refine ⟨hv h hh,hv k hk,?_⟩
  exact (convex_Ioo _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (d2_has ((ang_good.lam_smooth t hz).differentiableAt (by norm_num))).differentiableAt) hd hk hh

theorem bU : Duo |h-k| 3 (U t h) (U t k) := by
  have ha := (ang_safe t hh).Jhi
  unfold Rays.J at ha
  have hb : |ang.B₁ t| ≤ 10^0 := by
    rw [abs_le];constructor <;> nlinarith only [ha,sq_nonneg (ang.B₂ t)]
  exact (lam t hh hk).prod (small hb)

theorem bW : Duo |h-k| 3 (W t h) (W t k) := by
  have ha := (ang_safe t hh).Jhi
  unfold Rays.J at ha
  have hb : |ang.B₂ t| ≤ 10^0 := by
    rw [abs_le];constructor <;> nlinarith only [ha,sq_nonneg (ang.B₁ t)]
  exact (lam t hh hk).prod (small hb)
theorem bx : Duo |h-k| 5 (x t h) (x t k) := bc ⊗ᵈ bU t hh hk ⊕ᵈ be ⊗ᵈ bW t hh hk
theorem byy : Duo |h-k| 5 (y t h) (y t k) := be.flip ⊗ᵈ bU t hh hk ⊕ᵈ bc ⊗ᵈ bW t hh hk
theorem bL : Duo |h-k| 6 (L t h) (L t k) := byy t hh hk ⊕ᵈ bd
theorem bQ : Duo |h-k| 9 (Q t h) (Q t k) :=
  one ⊖ᵈ (bU t hh hk).sq ⊖ᵈ (bW t hh hk).sq
theorem bK : Duo |h-k| 12 (K t h) (K t k) :=
  one ⊖ᵈ bp ⊗ᵈ (bU t hh hk).sq ⊖ᵈ bq ⊗ᵈ (bW t hh hk).sq
theorem ab : Duo |h-k| 22 (ang.ab t h) (ang.ab t k) := bQ t hh hk ⊗ᵈ bK t hh hk
theorem qi : Duo |h-k| 11 (Q t h)⁻¹ (Q t k)⁻¹ :=
  (bQ t hh hk).inv (i:=1) ((by norm_num : (1:ℝ)/10^1 ≤ 1/2).trans (bounds t hh).1)
    ((by norm_num : (1:ℝ)/10^1 ≤ 1/2).trans (bounds t hk).1)
theorem ki : Duo |h-k| 16 (K t h)⁻¹ (K t k)⁻¹ :=
  (bK t hh hk).inv (i:=2) ((by norm_num : (1:ℝ)/10^2 ≤ 1/20).trans (bounds t hh).2.2.1)
    ((by norm_num : (1:ℝ)/10^2 ≤ 1/20).trans (bounds t hk).2.2.1)
theorem abi : Duo |h-k| 26 (ang.ab t h)⁻¹ (ang.ab t k)⁻¹ :=
  (ab t hh hk).inv (i:=2) ((by norm_num : (1:ℝ)/10^2 ≤ 1/100).trans (ranges t hh).1)
    ((by norm_num : (1:ℝ)/10^2 ≤ 1/100).trans (ranges t hk).1)
end Bound

end
end Full77.Touch
