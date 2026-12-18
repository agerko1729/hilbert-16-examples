import Quartic77.Macro.TurnBoxes

/-! # Seven brackets on the same descending part of the positive wall -/
namespace Low77.Turn
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.Contact (xi height)
noncomputable section
variable {x y F : ℝ}

def region := Icc (126/1000:ℝ) (671/1000)

theorem wall_range (hx : x ∈ region) :
    (45/100 ≤ Q x ∧ Q x ≤ 904/1000) ∧ (4/10 ≤ K x ∧ K x ≤ 1) ∧
    0 ≤ X true x ∧ X false x ≤ -1/100 := by
  have h := Bounds.intF 126 671 1000 (by norm_num) (x:=x) (by
    push_cast; exact hx)
  have hq := (Bounds.QF h).range 450 904 1000 (by decide +kernel)
  have hu := (Bounds.XF true h).range 0 1 1 (by decide +kernel)
  have hw := (Bounds.XF false h).range (-100) (-1) 100 (by decide +kernel)
  push_cast at hq hu hw
  have ha : 218/100 ≤ Quartic77.Fixed.Dyadic.Contact.a := by linarith only [a_range.1]
  have hl : x+123/1000 ≤ x-epX false := by linarith only [ep_left.2]
  have hr : 93/100-x ≤ epX true-x := by linarith only [ep_right.1]
  have hk : 4/10 ≤ K x := by
    rw [K_split]
    have hi := mul_le_mul ha hl (by linarith only [hx.1]) (by linarith only [ha])
    have hp : 0 ≤ Quartic77.Fixed.Dyadic.Contact.a*(x-epX false) := by linarith only [hi,hx.1]
    have hh := mul_le_mul hi hr (by linarith only [hx.2]) hp
    have hb := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    linarith only [hh,hb,hx.1,hx.2]
  exact ⟨⟨by linarith only [hq.1],hq.2⟩,⟨hk,by
    change 1-C false*(X true x)^2-C true*(X false x)^2 ≤ 1
    linarith only [mul_nonneg (C_pos false).le (sq_nonneg (X true x)),
      mul_nonneg (C_pos true).le (sq_nonneg (X false x))]⟩,
    by linarith only [hu.1],hw.2⟩

theorem T_strong : -(93/1000:ℝ) ≤ Chart.T := by
  have h := Bounds.intF 1 5 1000 (x:=xi) (by norm_num) (by
    have hx := Quartic77.Fixed.Dyadic.ChordForm.xi_range
    push_cast; constructor <;> linarith only [hx.1,hx.2])
  have hq := (Bounds.QF h).range 919 920 1000 (by decide +kernel)
  push_cast at hq
  have hk := Quartic77.Fixed.Dyadic.Contact.xi_K.1
  have h₁ := (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<919/1000 by norm_num)).trans
    (Real.log_le_log (by norm_num) hq.1)
  have h₂ := (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1/10 by norm_num)).trans
    (Real.log_le_log (by norm_num) hk)
  rw [←Quartic77.Fixed.Dyadic.Contact.xi_height,Chart.m_eq]
  linarith only [h₁,h₂]

theorem height_range (hx : x ∈ region) : -95/100 ≤ height x ∧ height x ≤ -96/1000 := by
  obtain ⟨⟨hl,hr⟩,⟨hL,hR⟩,_⟩ := wall_range hx
  have he : Real.exp (9/10:ℝ) ≥ 100/45 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 9/50+1 by norm_num) (Real.add_one_le_exp (9/50)) 5
    rw [←Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have h₁ : -9/10 ≤ Real.log (Q x) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hl]),neg_div,Real.exp_neg,←one_div]
    exact (one_div_le_one_div_of_le (by norm_num) he).trans (by linarith only [hl])
  have h₂ := (Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<4/10 by norm_num)).trans
    (Real.log_le_log (by norm_num) hL)
  change _ ≤ Real.log (Q x) + Real.log (K x)/Chart.m ∧
    Real.log (Q x) + Real.log (K x)/Chart.m ≤ _
  rw [Chart.m_eq]
  have h₃ := Real.log_nonpos (by linarith only [hL]) hR
  have h₄ := Real.log_le_sub_one_of_pos (show 0 < Q x by linarith only [hl])
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hr]

theorem height_rate (hx : x ∈ region) : deriv height x ≤ -1/10 := by
  have h := wall_range hx
  have hq : 0 < Q x := by linarith only [h.1.1]
  have hk : 0 < K x := by linarith only [h.2.1.1]
  have hd : Q' x / Q x ≤ -2/10 := by
    rw [div_le_iff₀ hq,Late77.Q']
    linarith only [h.1.2,hx.1]
  have he : K' x ≤ 2 := by
    rw [Late77.K']
    linarith only [b_range.2,mul_nonneg Quartic77.Fixed.Dyadic.Contact.a_pos.le
      (show 0 ≤ x by linarith only [hx.1])]
  have hp : K' x / (Chart.m*K x) ≤ 1/10 := by
    rw [div_le_iff₀ (mul_pos Chart.m_pos hk),Chart.m_eq]
    linarith only [he,h.2.1.1]
  have hh := ((Late77.Q_der x).log hq.ne').add (((Late77.K_der x).log hk.ne').div_const Chart.m)
  change HasDerivAt height _ x at hh
  rw [hh.deriv,div_div,mul_comm (K x)]
  linarith only [hd,hp]

theorem rate (hl : x ∈ region) (hr : y ∈ region) (hw : x ≤ y) :
    height y ≤ height x - (y-x)/10 := by
  have hd : ∀ u ∈ region, DifferentiableAt ℝ height u := by
    intro u hu
    have h := wall_range hu
    exact (Late77.wall_der (by linarith only [h.1.1]) (by linarith only [h.2.1.1])).differentiableAt
  have hf : ContinuousOn height region := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hg : DifferentiableOn ℝ height (interior region) :=
    fun t ht => (hd t (interior_subset ht)).differentiableWithinAt
  have hy := (show Convex ℝ region from convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
    hf hg (fun _ h => height_rate (interior_subset h)) x hl y hr hw
  linarith only [hy]

end
end Low77.Turn
