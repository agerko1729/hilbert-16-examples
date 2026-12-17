import Quartic75.Center.WCWallContact
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Variation of the height and left contact with the right contact -/

namespace WideChord
open Quartic75 Set
open Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {x y b c : ℝ}

namespace Wall

private def P (x : ℝ) := Dyadic.Contact.b - Dyadic.Contact.a*x

lemma P_range (hx : x ∈ domain) : 0 ≤ P x ∧ P x ≤ 2 := by
  unfold P
  constructor <;> nlinarith only [hx.1,hx.2,a_range.1,a_range.2,b_range.1,b_range.2]

lemma right_slope (hb : b ∈ right) : -1 ≤ df b ∧ df b ≤ -1/10 := by
  have hr := right_sub hb
  have hq := Q_pos hr
  have hk := K_pos hr
  have hm := Chart.m_pos
  have hp := (P_range hr).1
  have h₁ : -1 ≤ -2*b/Q b := (le_div_iff₀ hq).mpr (by linarith only [hb.2,(Q_right hb).1])
  have h₂ : -2*b/Q b ≤ -18/100 := (div_le_iff₀ hq).mpr (by linarith only [hb.1,(Q_bounds hr).2])
  have h₃ : 0 ≤ 2*P b/(Chart.m*K b) := by positivity
  have h₄ : 2*P b/(Chart.m*K b) ≤ 8/100 := by
    apply (div_le_iff₀ (mul_pos hm hk)).mpr
    nlinarith only [(P_range hr).2,Chart.m_bounds.1,(K_right_bounds hb).1]
  change -1 ≤ -2*b/Q b + 2*P b/(Chart.m*K b) ∧ -2*b/Q b + 2*P b/(Chart.m*K b) ≤ -1/10
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private def curvature (x : ℝ) :=
  2/Q x + 4*x^2/(Q x)^2 + 2*Dyadic.Contact.a/(Chart.m*K x) + 4*(P x)^2/(Chart.m*(K x)^2)

private lemma curvature_der (hx : x ∈ domain) : HasDerivAt df (-curvature x) x := by
  have hq := (Q_pos hx).ne'
  have hk := (K_pos hx).ne'
  have hm := Chart.m_pos.ne'
  have hQ : HasDerivAt Q (-2*x) x := Dyadic.ChordForm.wall_Q_deriv x
  have hK : HasDerivAt K (2*P x) x := by
    have := (((hasDerivAt_id' x).const_mul (2*Dyadic.Contact.b)).const_add (K 0)).sub
      (((hasDerivAt_id' x).pow 2).const_mul Dyadic.Contact.a)
    apply (this.congr_of_eventuallyEq (Eventually.of_forall K_eq)).congr_deriv
    unfold P
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hP : HasDerivAt P (-Dyadic.Contact.a) x := by
    simpa only [mul_one,P] using ((hasDerivAt_id' x).const_mul Dyadic.Contact.a).const_sub Dyadic.Contact.b
  have h₁ := ((hasDerivAt_id' x).const_mul (-2:ℝ)).div hQ hq
  have h₂ := (hP.const_mul 2).div (hK.const_mul Chart.m) (mul_ne_zero hm hk)
  apply (h₁.add h₂).congr_deriv
  unfold curvature
  field_simp
  ring

private lemma curvature_bound (hx : x ∈ domain) : |curvature x| ≤ 1000 := by
  have hq := (Q_bounds hx).1
  have hk := (K_bounds hx).1
  have hq' := Q_pos hx
  have hk' := K_pos hx
  have hm := Chart.m_bounds.1.le
  have hm' := Chart.m_pos
  have ha : Dyadic.Contact.a ≤ 3 := by linarith only [a_range.2]
  have ha' := Dyadic.Contact.a_pos
  have hx' : x^2 ≤ 1/100 := by nlinarith only [hx.1,hx.2]
  obtain ⟨hl,hr⟩ := P_range hx
  unfold curvature
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2:ℝ)/(1/100) + 4*(1/100)/(1/100)^2 + 2*3/(735*(1/100)) + 4*2^2/(735*(1/100)^2) := by
      gcongr
    _ ≤ _ := by norm_num

lemma df_lip (hx : x ∈ domain) (hy : y ∈ domain) : |df x-df y| ≤ 1000*|x-y| :=
  Convex.norm_image_sub_le_of_norm_deriv_le (fun _ ht => (curvature_der ht).differentiableAt)
    (fun _ ht => by rw [Real.norm_eq_abs,(curvature_der ht).deriv,abs_neg]; exact curvature_bound ht)
    (convex_Ioo _ _) hy hx

end Wall

theorem left_slope (hx : x ∈ left) : 1/10 ≤ df x := by
  have hp := (Wall.P_range (left_sub hx)).1
  have hq := Q_pos (left_sub hx)
  have hk := K_pos (left_sub hx)
  have hm := Chart.m_pos
  have h₁ : 1/10 ≤ -2*x/Q x := (le_div_iff₀ hq).mpr (by linarith only [hx.2,(Q_bounds (left_sub hx)).2])
  exact h₁.trans (le_add_of_nonneg_right (show 0 ≤ 2*Wall.P x/(Chart.m*K x) by positivity))

theorem h_bounds (hb : b ∈ right) : 2/1000 < h b ∧ h b < 51 := by
  have hq := Q_pos (right_sub hb)
  have hk := K_pos (right_sub hb)
  have h₀ : (0:ℝ) ∈ domain := by norm_num [domain]
  have hp := Q_pos h₀
  have hj := K_pos h₀
  have hm := Chart.m_pos
  have hl : f 0 ≤ Chart.T := Chart.T_lower
  have hu : Chart.T ≤ 0 := by
    rw [← Dyadic.Contact.xi_height]
    have hξ : Dyadic.Contact.xi ∈ domain := by
      obtain ⟨l,r⟩ := Dyadic.ChordForm.xi_range
      constructor <;> linarith only [l,r]
    exact add_nonpos (Real.log_nonpos (Q_pos hξ).le (Q_bounds hξ).2)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (K_pos hξ).le (K_bounds hξ).2) hm.le)
  have h₁ : Real.log (Q b) - Real.log (Q 0) ≤ -8/1000 := by
    rw [← Real.log_div hq.ne' hp.ne']
    have hd : Q b / Q 0 ≤ 992/1000 :=
      (div_le_iff₀ hp).mpr (by linarith only [(Wall.Q_right_bounds hb).2,Wall.Q0.1])
    linarith only [hd,Real.log_le_sub_one_of_pos (div_pos hq hp)]
  have h₂ : Real.log (K b) / Chart.m - Real.log (K 0) / Chart.m ≤ 2/1000 := by
    rw [← sub_div,← Real.log_div hk.ne' hj.ne',div_le_iff₀ hm]
    have hd : K b / K 0 ≤ 2 :=
      (div_le_iff₀ hj).mpr (by linarith only [(Wall.K_right_bounds hb).2,Wall.K0.1])
    linarith only [hd,Real.log_le_sub_one_of_pos (div_pos hk hj),Chart.m_bounds.1]
  have h₃ : -1 ≤ Real.log (Q b) := by
    have hd : 1/Q b ≤ 2 := (div_le_iff₀ hq).mpr (by linarith only [(Q_right hb).1])
    rw [one_div] at hd
    linarith only [hd,Real.one_sub_inv_le_log_of_pos hq]
  have h₄ : -1 ≤ Real.log (K b)/Chart.m := by
    apply (le_div_iff₀ hm).mpr
    have hd : 1/K b ≤ 3 := (div_le_iff₀ hk).mpr (by linarith only [(Wall.K_right_bounds hb).1])
    rw [one_div] at hd
    linarith only [hd,Real.one_sub_inv_le_log_of_pos hk,Chart.m_bounds.1]
  change Real.log (Q 0) + Real.log (K 0)/Chart.m ≤ Chart.T at hl
  change 2/1000 < Chart.T - (Real.log (Q b) + Real.log (K b)/Chart.m) ∧
    Chart.T - (Real.log (Q b) + Real.log (K b)/Chart.m) < 51
  constructor <;> linarith only [hl,hu,h₁,h₂,h₃,h₄]

theorem h_der (hb : b ∈ right) : HasDerivAt h (deriv h b) b :=
  ((f_der (right_sub hb)).const_sub Chart.T).differentiableAt.hasDerivAt

theorem h_slope (hb : b ∈ right) : 1/10 ≤ deriv h b ∧ deriv h b ≤ 10 := by
  have h' : HasDerivAt h (-df b) b := (f_der (right_sub hb)).const_sub Chart.T
  rw [h'.deriv]
  obtain ⟨hl,hu⟩ := Wall.right_slope hb
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

theorem left_inverse {x y : ℝ} (hx : x ∈ left) (hy : y ∈ left) :
    |x-y| ≤ 10*|f x-f y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm x,abs_sub_comm (f x)]
    exact this hy hx (le_of_not_ge h)
  have S : Convex ℝ left := convex_Ioo _ _
  have hm : (1/10)*(x-y) ≤ f x - f y :=
    S.mul_sub_le_image_sub_of_le_deriv
      (fun _ hu => (f_der (left_sub hu)).continuousAt.continuousWithinAt)
      (fun _ hu => (f_der (left_sub (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun _ hu => (left_slope (interior_subset hu)).trans_eq
        (f_der (left_sub (interior_subset hu))).deriv.symm) y hy x hx h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hm,le_abs_self (f x-f y)]

private theorem right_abs (hb : b ∈ right) : |df b| ≤ 1 := by
  obtain ⟨hl,hu⟩ := Wall.right_slope hb
  exact abs_le.mpr ⟨hl,by linarith only [hu]⟩

theorem a_dist (hb : b ∈ right) (hc : c ∈ right) : |A b-A c| ≤ 10*|b-c| := by
  have h := left_inverse (av hb) (av hc)
  rw [a_eq hb,a_eq hc] at h
  have ht : Convex ℝ right := convex_Ioo _ _
  have he : |f b-f c| ≤ (1)*|b-c| :=
    ht.norm_image_sub_le_of_norm_deriv_le
      (fun _ hx => (f_der (right_sub hx)).differentiableAt)
      (fun _ hx => by rw [Real.norm_eq_abs,(f_der (right_sub hx)).deriv]; exact right_abs hx) hc hb
  linarith only [h,he]

private theorem a_cont (hb : b ∈ right) : ContinuousAt A b := by
  have hi : LipschitzOnWith 10 A right := LipschitzOnWith.of_dist_le_mul (by
    intro x hx y hy
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using a_dist hx hy)
  exact (hi.continuousOn b hb).continuousAt (isOpen_Ioo.mem_nhds hb)

private theorem left_pos (hb : b ∈ right) : 0 < df (A b) :=
  lt_of_lt_of_le (by norm_num) (left_slope (av hb))

theorem a_ratio (hb : b ∈ right) : HasDerivAt A (df b / df (A b)) b := by
  have he : f ∘ A =ᶠ[𝓝 b] f := mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun _ hc => a_eq hc)
  exact HasDerivAt.of_comp_left (a_cont hb) (f_der (left_sub (av hb))) (f_der (right_sub hb))
    (left_pos hb).ne' he

theorem a_der (hb : b ∈ right) : HasDerivAt A (deriv A b) b :=
  (a_ratio hb).differentiableAt.hasDerivAt

theorem a_slope (hb : b ∈ right) : |deriv A b| ≤ 10 := by
  rw [(a_ratio hb).deriv,abs_div,abs_of_pos (left_pos hb),div_le_iff₀ (left_pos hb)]
  linarith only [left_slope (av hb),right_abs hb]

theorem a_lip (hb : b ∈ right) (hc : c ∈ right) :
    |deriv A b-deriv A c| ≤ 10^8*|b-c| := by
  have he : (deriv A b-deriv A c)*df (A b) =
      (df b-df c) - deriv A c*(df (A b)-df (A c)) := by
    have hb' := (eq_div_iff (left_pos hb).ne').mp (a_ratio hb).deriv
    have hc' := (eq_div_iff (left_pos hc).ne').mp (a_ratio hc).deriv
    linear_combination hb'-hc'
  have hd := Wall.df_lip (right_sub hb) (right_sub hc)
  have ha := Wall.df_lip (left_sub (av hb)) (left_sub (av hc))
  have hl := mul_le_mul_of_nonneg_left (left_slope (av hb)) (abs_nonneg (deriv A b-deriv A c))
  have hu := mul_le_mul_of_nonneg_right (a_slope hc) (abs_nonneg (df (A b)-df (A c)))
  have hm := abs_sub (df b-df c) (deriv A c*(df (A b)-df (A c)))
  rw [← he,abs_mul,abs_of_pos (left_pos hb),abs_mul] at hm
  linarith only [hd,ha,hl,hu,hm,a_dist hb hc,abs_nonneg (b-c)]

end
end WideChord
