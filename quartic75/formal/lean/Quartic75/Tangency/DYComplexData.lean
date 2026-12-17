import Quartic75.Tangency.DYForm
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-! # Quantitative continuation of the rational wall differential -/
namespace Dyadic.ComplexForm
open Quartic75 Metric
noncomputable section

def z (a : ℚ) : ℂ := ((a:ℝ):ℂ)
def U (x : ℂ) := z Data.c*x + z Data.e*z Data.d
def W (x : ℂ) := z Data.e*x - z Data.c*z Data.d
def Q (x : ℂ) := 1-U x^2-W x^2
def K (x : ℂ) := 1-z Data.p*U x^2-z Data.q*W x^2
def A (a b c : ℚ) (Z : ℂ) := z a + z b*Z + z c*Z^2
def T (x : ℂ) := z Data.t0+z Data.t1*x+z Data.t3*x^3+z Data.t5*x^5
def F (x : ℂ) :=
  (z Data.m * (A Data.a0 Data.a1 Data.a2 (Q x) * W x -
    A Data.a3 Data.a4 Data.a5 (Q x) * U x - z Data.g*K x) - T x)/(Q x*K x)

theorem U_real (x : ℝ) : U x = (ChordForm.wallU x:ℂ) := by
  unfold U z ChordForm.wallU Aux.U
  push_cast
  ring

theorem W_real (x : ℝ) : W x = (ChordForm.wallW x:ℂ) := by
  unfold W z ChordForm.wallW Aux.W
  push_cast
  ring

theorem Q_real (x : ℝ) : Q x = (Contact.Q x:ℂ) := by
  change Q x = ↑(1-ChordForm.wallU x^2-ChordForm.wallW x^2 : ℝ)
  rw [Q,U_real,W_real]
  push_cast
  rfl

theorem K_real (x : ℝ) : K x = (Contact.K x:ℂ) := by
  change K x = ↑(1-(Data.p:ℝ)*ChordForm.wallU x^2-(Data.q:ℝ)*ChordForm.wallW x^2 : ℝ)
  rw [K,U_real,W_real]
  unfold z
  push_cast
  rfl

theorem F_real (x : ℝ) : F x = (ChordForm.wallF x:ℂ) := by
  rw [F,U_real,W_real,Q_real,K_real]
  change _ = (↑((Chart.m*(Aux.A1 (Contact.Q x)*ChordForm.wallW x -
    Aux.A2 (Contact.Q x)*ChordForm.wallU x-Data.g*Contact.K x)-Aux.T x)/
      (Contact.Q x*Contact.K x) : ℝ) : ℂ)
  unfold A T z Chart.m Aux.A1 Aux.A2 Aux.T
  push_cast
  rfl

theorem nz (a : ℚ) : ‖z a‖ = |(a:ℝ)| := by rw [z,Complex.norm_real,Real.norm_eq_abs]

theorem nm : ‖z Data.m‖ ≤ 1000 := by
  rw [nz]
  change |Chart.m| ≤ _
  rw [abs_of_pos Chart.m_pos]
  linarith only [Chart.m_bounds.2]

theorem six {a : ℚ} (h : |a| ≤ 6) : ‖z a‖ ≤ 6 := by
  rw [nz]
  exact_mod_cast h

variable {x y : ℂ} {a b : ℝ}

theorem nplus (h : ‖x‖ ≤ a) (g : ‖y‖ ≤ b) : ‖x+y‖ ≤ a+b :=
  (norm_add_le _ _).trans (add_le_add h g)

theorem nminus (h : ‖x‖ ≤ a) (g : ‖y‖ ≤ b) : ‖x-y‖ ≤ a+b :=
  (norm_sub_le _ _).trans (add_le_add h g)

theorem nprod (h : ‖x‖ ≤ a) (g : ‖y‖ ≤ b) : ‖x*y‖ ≤ a*b := by
  rw [norm_mul]
  exact mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h)

theorem npow (h : ‖x‖ ≤ a) (n : ℕ) : ‖x^n‖ ≤ a^n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h n

theorem ndiv (h : ‖x‖ ≤ a) (g : b ≤ ‖y‖) (hb : 0 < b) : ‖x/y‖ ≤ a/b := by
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans h) h hb g

theorem lower_prod (h : a ≤ ‖x‖) (g : b ≤ ‖y‖) (hb : 0 ≤ b) : a*b ≤ ‖x*y‖ := by
  rw [norm_mul]
  exact mul_le_mul h g hb (norm_nonneg _)

theorem lower_pow (h : a ≤ ‖x‖) (ha : 0 ≤ a) (n : ℕ) : a^n ≤ ‖x^n‖ := by
  rw [norm_pow]
  exact pow_le_pow_left₀ ha h n

private theorem nline (h : ‖x‖ ≤ a) : ‖y‖-a ≤ ‖x+y‖ := by
  have ht := norm_sub_norm_le y (-x)
  rw [norm_neg,sub_neg_eq_add,_root_.add_comm y x] at ht
  linarith

theorem near (hx : ‖x-(Contact.xi:ℂ)‖ < 5/10000) : ‖x‖ ≤ 6/1000 := by
  have h := norm_sub_norm_le x (Contact.xi:ℂ)
  have t := ChordForm.xi_range
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith only [t.1])] at h
  linarith only [t.2,h,hx]

theorem UW_bound (hx : ‖x‖ ≤ 1/100) :
    5/100 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 11/100 ∧ 5/100 ≤ ‖W x‖ ∧ ‖W x‖ ≤ 26/100 := by
  obtain ⟨hc,hc',he,he'⟩ := Chart.rotation_bounds
  obtain ⟨hd,hd'⟩ := Chart.d_bounds
  have c0 : (0:ℝ) < Data.c := by linarith
  have e0 : (0:ℝ) < Data.e := by linarith
  have d0 : (0:ℝ) < Data.d := by linarith
  rw [← abs_of_pos c0,← nz] at hc hc'
  rw [← abs_of_pos e0,← nz] at he he'
  rw [← abs_of_pos d0,← nz] at hd hd'
  have cu := nprod hc'.le hx
  have eu := nprod he'.le hx
  have cd := lower_prod hc.le hd.le (by norm_num)
  have ed := lower_prod he.le hd.le (by norm_num)
  have hU := nline (y:=z Data.e*z Data.d) cu
  have hW := nline (y:=-(z Data.c*z Data.d)) eu
  rw [norm_neg,← sub_eq_add_neg] at hW
  unfold U W
  refine ⟨by linarith only [hU,ed],?_,by linarith only [hW,cd],?_⟩
  · exact (nplus cu (nprod he'.le hd'.le)).trans (by norm_num)
  · exact (nminus eu (nprod hc'.le hd'.le)).trans (by norm_num)

private theorem conic (h : ‖x‖ ≤ a) (g : ‖y‖ ≤ b) (ht : a+b ≤ 9/10) :
    1/10 ≤ ‖1-x-y‖ ∧ ‖1-x-y‖ ≤ 2 := by
  have hl := norm_sub_norm_le (1:ℂ) (x+y)
  rw [norm_one,← sub_sub] at hl
  have hu := nminus (nminus (le_refl ‖(1:ℂ)‖) h) g
  rw [norm_one] at hu
  constructor <;> linarith only [hl,hu,nplus h g,ht]

theorem Q_bound (hx : ‖x‖ ≤ 1/100) : 1/10 ≤ ‖Q x‖ ∧ ‖Q x‖ ≤ 2 := by
  obtain ⟨_,hu,_,hw⟩ := UW_bound hx
  exact conic (npow hu 2) (npow hw 2) (by norm_num)

theorem K_bound (hx : ‖x‖ ≤ 1/100) : 1/10 ≤ ‖K x‖ ∧ ‖K x‖ ≤ 2 := by
  obtain ⟨_,hu,_,hw⟩ := UW_bound hx
  have hp : ‖z Data.p‖ ≤ 11/10 := by
    rw [nz,abs_of_pos (by linarith only [Chart.p_bounds.1])]
    exact Chart.p_bounds.2.le
  have hq : ‖z Data.q‖ ≤ 13 := by
    rw [nz,abs_of_pos (by linarith only [Chart.q_bounds.1])]
    linarith only [Chart.q_bounds.2]
  exact conic (nprod hp (npow hu 2)) (nprod hq (npow hw 2)) (by norm_num)

theorem F_analytic (hx : ‖x‖ ≤ 1/100) : AnalyticAt ℂ F x := by
  have hd : Q x*K x ≠ 0 := mul_ne_zero
    (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/10).trans_le (Q_bound hx).1))
    (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/10).trans_le (K_bound hx).1))
  unfold F A T Q K U W
  fun_prop (disch := assumption)

private theorem A_bound {a b c : ℚ} {Z : ℂ}
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) (hZ : ‖Z‖ ≤ 2) :
    ‖A a b c Z‖ ≤ 50 :=
  (nplus (nplus (six ha) (nprod (six hb) hZ)) (nprod (six hc) (npow hZ 2))).trans (by norm_num)

private theorem F_bound (hx : ‖x‖ ≤ 1/100) : ‖F x‖ ≤ 10^7 := by
  have hT : ‖T x‖ ≤ 50 := (nplus (nplus (nplus (six Data.t0_size) (nprod (six Data.t1_size) hx))
    (nprod (six Data.t3_size) (npow hx 3))) (nprod (six Data.t5_size) (npow hx 5))).trans (by norm_num)
  obtain ⟨_,hu,_,hw⟩ := UW_bound hx
  obtain ⟨hlQ,hQ⟩ := Q_bound hx
  obtain ⟨hlK,hK⟩ := K_bound hx
  have a1 := A_bound Data.a0_size Data.a1_size Data.a2_size hQ
  have a2 := A_bound Data.a3_size Data.a4_size Data.a5_size hQ
  have num := nminus (nprod nm
    (nminus (nminus (nprod a1 hw) (nprod a2 hu)) (nprod (six Data.g_size) hK))) hT
  exact (ndiv num (lower_prod hlQ hlK (by norm_num)) (by norm_num)).trans (by norm_num)

theorem deriv_bound (hx : ‖x‖ ≤ 6/1000) : ‖deriv F x‖ ≤ 10^10 := by
  have ok {y : ℂ} (hy : y ∈ closedBall x (1/1000)) : ‖y‖ ≤ 1/100 := by
    rw [mem_closedBall,dist_eq_norm] at hy
    linarith only [norm_sub_norm_le y x,hy,hx]
  have hf : DiffContOnCl ℂ F (ball x (1/1000)) :=
    ⟨fun y hy => (F_analytic (ok (ball_subset_closedBall hy))).differentiableAt.differentiableWithinAt,
      fun y hy => (F_analytic (ok (closure_ball_subset_closedBall hy))).continuousAt.continuousWithinAt⟩
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hf
    (fun y hy => F_bound (ok (sphere_subset_closedBall hy)))).trans (by norm_num)

theorem deriv_real {x : ℝ} (hx : ‖(x:ℂ)‖ ≤ 1/100) : deriv F x = ↑(deriv ChordForm.wallF x) := by
  have h := (F_analytic hx).differentiableAt.hasDerivAt
  have h' := h.real_of_complex
  simp only [F_real,Complex.ofReal_re] at h'
  have hd := h.comp_ofReal
  simp only [F_real] at hd
  exact hd.unique h'.differentiableAt.hasDerivAt.ofReal_comp

end
end Dyadic.ComplexForm
