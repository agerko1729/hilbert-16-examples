import Quartic77.Upper.Exterior.SlopeThree

/-!
# Transporting the power along a monotone panel

Backward propagation uses relative error where the power is bounded
from below. Forward propagation uses absolute error, even when the
power is exponentially small. Neither estimate grows exponentially.
-/
namespace Lower77.Flow
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {F x y ε η t : ℝ} {b : Bool}
local notation "m" => Chart.m
abbrev unit := Icc (-1:ℝ) 1

theorem slope {w : ℝ → ℝ} (h : x ≤ y) (hd : ∀ s ∈ Icc x y, DifferentiableAt ℝ w s)
    (hv : ∀ s ∈ Ioo x y, |deriv w s| ≤ ε) :
    |w y-w x| ≤ ε*(y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope w h
    (fun _ hh => (hd _ hh).continuousAt.continuousWithinAt)
    (fun _ hh => (hd _ (Ioo_subset_Icc_self hh)).differentiableWithinAt)
  have hg := hv s hs
  rw [he,abs_div,abs_of_pos (sub_pos.mpr h)] at hg
  exact (div_le_iff₀ (sub_pos.mpr h)).mp hg

theorem k_der (F : ℝ) (hx : 0 < x) : HasDerivAt (kAt F) (-m*kAt F x/x) x := by
  apply ((((Real.hasDerivAt_log hx.ne').const_sub F).const_mul m).exp).congr_deriv
  unfold kAt
  ring

theorem k_anti (F : ℝ) (hx : 0 < x) (h : x ≤ y) : kAt F y ≤ kAt F x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hx h) _) Chart.m_pos.le)

def factor (b : Bool) (v : ℝ) := if b then v else 1
def State (b : Bool) (F z w ε : ℝ) : Prop := |w-kAt F z| ≤ ε*factor b (kAt F z)

def guard (b : Bool) (F x y : ℝ) : Prop := if b then 1/1000 ≤ kAt F x else x ≤ y

private theorem factor_pos (b : Bool) (F z : ℝ) : 0 < factor b (kAt F z) := by
  cases b
  · exact zero_lt_one
  · exact Real.exp_pos _

theorem State.nonneg {v : ℝ} (h : State b F x v ε) : 0 ≤ ε :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (factor_pos _ _ _)

theorem State.mono {v : ℝ} (h : State b F x v ε) (he : ε ≤ η) : State b F x v η :=
  h.trans (mul_le_mul_of_nonneg_right he (factor_pos _ _ _).le)

theorem State.change {u v : ℝ} (h : State b F x u ε) (hg : guard b F x x) (he : |v-u| ≤ η) :
    State b F x v (ε+1000*η) := by
  have he' := (abs_nonneg _).trans he
  have hw : 1/1000 ≤ factor b (kAt F x) := by cases b <;> first | exact hg | norm_num [factor]
  have hx := mul_le_mul_of_nonneg_left hw he'
  have hu := (abs_sub_le v u (kAt F x)).trans (add_le_add he h)
  unfold State
  linarith only [hx,hu]

theorem State.abs {v : ℝ} (h : State b F x v ε) (he : ε ≤ 1/2) (hv : v ≤ 16) :
    |v-kAt F x| ≤ 32*ε := by
  have hp := h.nonneg
  cases b
  · change |v-kAt F x| ≤ ε*1 at h
    linarith
  · change |v-kAt F x| ≤ ε*kAt F x at h
    have hh := mul_le_mul_of_nonneg_right he (Peak77.Nominal.kAt_pos F x).le
    have hy : kAt F x ≤ 32 := by linarith only [hh,(abs_le.mp h).1,hv]
    linarith only [h,mul_le_mul_of_nonneg_left hy hp]

def rate (b : Bool) : ℝ := if b then 1000 else 1

private theorem scale_le (hg : guard b F x y) (hp : 0 < x) :
    kAt F y / kAt F x ≤ rate b*factor b (kAt F y) ∧
    factor b (kAt F x)*(kAt F y/kAt F x) ≤ factor b (kAt F y) := by
  have hx := Peak77.Nominal.kAt_pos F x
  cases b
  · have he := (div_le_one hx).mpr (k_anti F hp hg)
    simp only [factor,rate,Bool.false_eq_true,if_false,one_mul]
    exact ⟨he,he⟩
  · change 1/1000 ≤ kAt F x at hg
    simp only [factor,rate,if_true]
    refine ⟨(div_le_iff₀ hx).mpr ?_,(mul_div_cancel₀ _ hx.ne').le⟩
    linarith only [mul_le_mul_of_nonneg_left hg (Peak77.Nominal.kAt_pos F y).le]

variable {z v : ℝ → ℝ}

structure Transport (b : Bool) (F : ℝ) (z v : ℝ → ℝ) (η : ℝ) : Prop where
  pos : ∀ t ∈ unit, 1/100 ≤ z t
  monotone : ∀ x ∈ unit, ∀ y ∈ unit, x ≤ y → guard b F (z x) (z y)
  dz : ∀ t ∈ unit, DifferentiableAt ℝ z t
  dv : ∀ t ∈ unit, DifferentiableAt ℝ v t
  residual : ∀ t ∈ unit, |z t*deriv v t+m*deriv z t*v t| ≤ η

theorem Transport.zp (h : Transport b F z v η) (ht : t ∈ unit) : 0 < z t :=
  lt_of_lt_of_le (by norm_num) (h.pos t ht)

theorem Transport.ratio (h : Transport b F z v η) (ht : t ∈ unit) :
    HasDerivAt (fun s => v s / kAt F (z s))
      ((z t*deriv v t+m*deriv z t*v t)/(z t*kAt F (z t))) t := by
  have hk := Peak77.Nominal.kAt_pos F (z t)
  have hz := h.zp ht
  apply ((h.dv t ht).hasDerivAt.div ((k_der F hz).comp t (h.dz t ht).hasDerivAt) hk.ne').congr_deriv
  simp only [Function.comp_apply]
  field_simp
  ring

theorem Transport.step (h : Transport b F z v η)
    (hx : State b F (z (-1)) (v (-1)) ε) (hy : y ∈ unit) :
    State b F (z y) (v y) (ε+200*rate b*η) := by
  have hh₀ : 0 ≤ rate b := by cases b <;> norm_num [rate]
  let K := fun t => kAt F (z t)
  let A := factor b (K y)
  let w := fun t => (v t / K t-1)*K y
  have kp (t : ℝ) : 0 < K t := Real.exp_pos _
  have ha : 0 < A := factor_pos _ _ _
  have hm : (-1:ℝ) ∈ unit := ⟨le_rfl,by norm_num⟩
  have hs : Icc (-1:ℝ) y ⊆ unit := Icc_subset_Icc_right hy.2
  have he := (abs_nonneg _).trans (h.residual y hy)
  have eq (t : ℝ) : w t = (v t-K t)*(K y/K t) := by
    unfold w
    field_simp [(kp t).ne']
  have hd (t : ℝ) (ht : t ∈ unit) : HasDerivAt w
      ((z t*deriv v t+m*deriv z t*v t)/(z t*K t)*K y) t :=
    ((h.ratio ht).sub_const 1).mul_const _
  have hd' (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) y) : |deriv w t| ≤ 100*rate b*η*A := by
    have hb := hs (Ioo_subset_Icc_self ht)
    have hz := h.zp hb
    have hv := (scale_le (h.monotone _ hb _ hy ht.2.le) hz).1
    have h₁ : |z t*deriv v t+m*deriv z t*v t|/z t ≤ 100*η := by
      apply (div_le_iff₀ hz).mpr
      linarith only [mul_le_mul_of_nonneg_left (h.pos _ hb) he,h.residual _ hb]
    rw [(hd t hb).deriv,abs_mul,abs_div,abs_of_pos (kp y),abs_of_pos (mul_pos hz (kp t))]
    calc
      _ = (|z t*deriv v t+m*deriv z t*v t|/z t)*(K y/K t) := by ring
      _ ≤ (100*η)*(rate b*A) := mul_le_mul h₁ hv (div_pos (kp y) (kp t)).le (by positivity)
      _ = _ := by ring
  have hb := slope hy.1 (fun _ ht => (hd _ (hs ht)).differentiableAt) hd'
  have hi : |w (-1)| ≤ ε*A := by
    rw [eq,abs_mul,abs_of_pos (div_pos (kp y) (kp (-1)))]
    refine (mul_le_mul_of_nonneg_right hx (div_pos (kp y) (kp (-1))).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (scale_le (h.monotone _ hm _ hy hy.1) (h.zp hm)).2 hx.nonneg
  have hh := (abs_sub_le (w y) (w (-1)) 0)
  simp only [sub_zero] at hh
  have hj : |w y| ≤ (ε+200*rate b*η)*A := by
    linarith only [hi,hb,hh,mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hh₀ (mul_nonneg he ha.le))]
  rw [eq,div_self (kp y).ne',mul_one] at hj
  exact hj

end
end Lower77.Flow
