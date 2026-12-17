import Quartic75.Deep.DPArcBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Log-scale variation of the two square roots

Each square is affine in exp(l) at fixed s. The first and second
derivatives are bounded by multiples of k = tau / J. The factor J in
the arc integrand therefore makes its log-scale derivatives small.
-/
namespace DeepChord.ArcSize
noncomputable section
open Quartic75 Filter LateChord.ArcSize
open scoped Topology
open Dyadic.ChordForm (delta delta_pos)
set_option autoImplicit false

private def root (a b x : ℝ) := Real.sqrt (a+b*tau x)
private def slope (a b x : ℝ) := b*tau x/(2*root a b x)

private theorem root_der {a b x : ℝ} (h : 0 < a+b*tau x) :
    HasDerivAt (root a b) (slope a b x) x :=
  (((Real.hasDerivAt_exp x).const_mul b).const_add a).sqrt h.ne'

private theorem root_size {a b x k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (h : 0 < a+b*tau x) (hv : 1/30 ≤ root a b x)
    (hb : |b*tau x| ≤ 400*root a b x*k) :
    Jet (root a b) x (root a b x) (200*k) (2*10^6*k) := by
  have hp : 0 < root a b x := Real.sqrt_pos.mpr h
  have hs : |slope a b x| ≤ 200*k := by
    rw [slope,abs_div,abs_of_pos (by positivity : 0 < 2*root a b x),div_le_iff₀ (by positivity)]
    linarith only [hb]
  have hd : HasDerivAt (slope a b) (slope a b x - (slope a b x)^2/root a b x) x := by
    have hk : HasDerivAt (fun t => b*tau t) (b*tau x) x := (Real.hasDerivAt_exp x).const_mul b
    refine (hk.div ((root_der h).const_mul 2) (by positivity)).congr_deriv ?_
    unfold slope
    field_simp
  have hm : |(slope a b x)^2/root a b x| ≤ 1200000*k := by
    rw [abs_div,abs_pow,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hs 2,
      mul_le_of_le_one_right hk.le hk1,mul_le_mul_of_nonneg_right hv hk.le]
  refine ⟨(abs_of_pos hp).le,slope a b,⟨hs,_,(minus hs hm).trans (by linarith only [hk]),hd⟩,?_⟩
  have hc : Continuous (fun y => a+b*tau y) := by unfold tau; fun_prop
  exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy => root_der hy

variable {l s : ℝ}

theorem tau_eq (l s : ℝ) : tau l = k l s * J s := by rw [k,div_mul_cancel₀ _ (J_pos s).ne']

theorem tau_le_k (h : Inside l s) : tau l ≤ k l s := by
  rw [tau_eq l s]
  exact mul_le_of_le_one_right h.k_pos.le h.J_one

theorem k_le_one (h : Inside l s) : k l s ≤ 1 := h.kval.le.trans (by norm_num)
theorem k_sq (h : Inside l s) : (k l s)^2 ≤ k l s := by
  rw [pow_two]
  exact mul_le_of_le_one_right h.k_pos.le (k_le_one h)

theorem sec_weight (h : Inside l s) : sec s * J s ≤ Chart.m := by
  by_cases hs : s = 0
  · simp [hs,sec,J]
  have hp : 0 < 1-s^2 := by linarith only [h.base]
  have hh := one_add_mul_self_le_rpow_one_add
    (show (-1:ℝ) ≤ -(s^2) by linarith only [hp]) (show 1 ≤ Chart.m by linarith only [Chart.m_bounds.1])
  rw [show 1 + -(s^2) = 1-s^2 by ring,Real.rpow_def_of_pos hp,mul_comm (Real.log _) Chart.m] at hh
  change 1+Chart.m * -(s^2) ≤ J s at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hs)
  rw [←mul_assoc,sec_mul,sub_mul,div_mul_cancel₀ _ (J_pos s).ne',one_mul]
  linarith only [hh]

theorem rjet (h : Inside l s) : Jet r l 1 (k l s) (k l s) := by
  have hv : |tau l/(Data.q:ℝ)| ≤ k l s := by
    have hq : 0 < (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
    rw [abs_of_pos (div_pos (tau_pos l) hq)]
    exact (div_le_self (tau_pos l).le (by linarith only [Chart.q_bounds.1])).trans (tau_le_k h)
  refine ⟨h.r_abs,fun t => tau t/(Data.q:ℝ),⟨hv,_,hv,(Real.hasDerivAt_exp l).div_const _⟩,?_⟩
  exact Eventually.of_forall fun t => ((Real.hasDerivAt_exp t).const_add _).div_const _

theorem zjet (h : Inside l s) : Jet (fun t => z t s) l 1 (k l s) (k l s) := by
  have hv : |1-s^2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [h.base,sq_nonneg s]
  exact ((rjet h).mul (Jet.const hv)).mono (by norm_num) (by norm_num) (by norm_num)

theorem ujet (h : Inside l s) : Jet (fun t => U t s) l 1 (200*k l s) (2*10^6*k l s) := by
  let a := ((Data.q:ℝ)-1)/delta
  let b := (1+sec s)/delta
  have he (t : ℝ) : ((Data.q:ℝ)*r t+tau t*sec s)/delta = a+b*tau t := by
    rw [qr]; dsimp [a,b]; ring
  have he' : (fun t => V t s) = root a b := by
    funext t; unfold V root; rw [he]
  have ha : 0 < a := div_pos (by linarith only [Chart.q_bounds.1]) delta_pos
  have hb : 0 ≤ b*tau l := mul_nonneg
    (div_nonneg (by linarith only [h.sec_nonneg]) delta_pos.le) (tau_pos l).le
  have hu : 1/2 ≤ root a b l := by rw [←he']; exact h.V_lower
  have hv : b*tau l ≤ 100*k l s := by
    have hh := (sec_weight h).trans (Chart.m_bounds.2.le)
    have h₁ : tau l*sec s ≤ k l s*736 := by
      rw [tau_eq l s]
      linarith only [mul_le_mul_of_nonneg_left hh h.k_pos.le]
    dsimp only [b]
    rw [div_mul_eq_mul_div,div_le_iff₀ delta_pos]
    linarith only [h₁,tau_le_k h,h.k_pos,mul_le_mul_of_nonneg_right delta_bounds.1 h.k_pos.le]
  have hp := root_size (a := a) (b := b) (x := l) h.k_pos (k_le_one h)
    (by linarith only [ha,hb]) (by linarith only [hu]) (by
      rw [abs_of_nonneg hb]
      linarith only [hv,h.k_pos,mul_le_mul_of_nonneg_right hu h.k_pos.le])
  rw [←he'] at hp
  have hh : |s| * V l s ≤ 1 := by
    have hz := h.coords.1
    rw [U,abs_mul,abs_of_pos (by linarith only [h.V_lower] : 0 < V l s)] at hz
    exact hz
  have hh' := mul_le_of_le_one_left h.k_pos.le h.s_abs
  exact (hp.scale (le_refl |s|)).mono hh (by linarith only [hh']) (by linarith only [hh'])

theorem wjet (h : Inside l s) : Jet (fun t => W t s) l 1 (200*k l s) (2*10^6*k l s) := by
  let p := (Data.p:ℝ)
  let q := (Data.q:ℝ)
  let a := (1-p+p*((q-1)/q)*(1-s^2))/delta
  let b := (p*(1-s^2)/q-1/J s)/delta
  have he (t : ℝ) : (1-p+p*z t s-k t s)/delta = a+b*tau t := by
    dsimp [a,b,p,q,z,r,k]; ring
  have he' : (fun t => D t s) = root a b := by
    funext t; unfold D root; rw [he]
  have hv : 1/900 ≤ a+b*tau l := by
    rw [← he,←h.D_sq]
    linarith only [pow_le_pow_left₀ (by norm_num) h.D_lower 2]
  have hk : |b*tau l| ≤ k l s := by
    have h₁ : 0 ≤ p*(1-s^2)/q := div_nonneg (mul_nonneg
      (by linarith only [Chart.p_bounds.1]) (by linarith only [h.base])) (by linarith only [Chart.q_bounds.1])
    have h₂ : p*(1-s^2)/q ≤ 1 := by
      apply (div_le_iff₀ (by linarith only [Chart.q_bounds.1])).mpr
      linarith only [Chart.p_bounds.2,Chart.q_bounds.1,
        mul_nonneg (show 0 ≤ p by linarith only [Chart.p_bounds.1]) (sq_nonneg s)]
    rw [show b*tau l = (p*(1-s^2)/q*tau l - k l s)/delta by dsimp [b,k]; ring,
      abs_le,le_div_iff₀ delta_pos,div_le_iff₀ delta_pos]
    have h₃ := mul_nonneg h₁ (tau_pos l).le
    have h₄ := mul_le_of_le_one_left (tau_pos l).le h₂
    constructor <;> linarith only [h.k_pos,h₃,h₄,tau_le_k h,
      mul_le_mul_of_nonneg_right delta_bounds.1 h.k_pos.le]
  have h₀ : 1/30 ≤ root a b l := by rw [←he']; exact h.D_lower
  have hp := root_size (a := a) (b := b) (x := l) h.k_pos (k_le_one h)
    (by linarith only [hv]) h₀ (by
      linarith only [hk,h.k_pos,mul_le_mul_of_nonneg_right h₀ h.k_pos.le])
  rw [←he'] at hp
  have hu : D l s ≤ 1 := by
    have hh := h.coords.2
    rw [W,abs_neg] at hh
    exact le_of_abs_le hh
  exact hp.neg.mono hu le_rfl le_rfl

end
end DeepChord.ArcSize
