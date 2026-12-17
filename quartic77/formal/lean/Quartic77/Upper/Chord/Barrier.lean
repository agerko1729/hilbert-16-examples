import Quartic77.Upper.Chord.ArcScore

/-! # A signed, exponentially weighted return -/
namespace Low77.Arc
open Set Quartic77.Fixed Exact Center77.Upper
open Center77 (G G_ge)
open Low77.Arc.Data (edge)
noncomputable section
variable {p j : Bool} {x₁ x₂ F : ℝ} {l r v : ℤ}

def gauge (F : ℝ) := Real.exp (2789*F)*2789/10^36
def H (p j : Bool) (F : ℝ) := (sign p:ℝ)*Real.exp (2789*F)*actual j F
def strip (l r : ℤ) := {F ∈ middle | x true F ∈ Icc (edge l) (edge r)}

theorem gauge_pos (F : ℝ) : 0 < gauge F := by unfold gauge; positivity

theorem gauge_mono : Monotone gauge := by
  intro u v h
  unfold gauge
  gcongr

theorem ordered {u v : ℝ} (hu : u ∈ middle) (hv : v ∈ middle)
    (hh : x true v ≤ x true u) : u ≤ v := by
  by_contra! hn
  have he := le_antisymm hh (abscissa hv hu hn.le)
  have hr := (middle_good hv).height true
  rw [he,(middle_good hu).height true] at hr
  exact hn.ne' hr

theorem cuts (a : x₁ ∈ strip l r) (b : x₂ ∈ strip l r) : Icc x₁ x₂ ⊆ strip l r := by
  intro t ht
  have hm : t ∈ middle := ⟨a.1.1.trans ht.1,ht.2.trans b.1.2⟩
  exact ⟨hm,b.2.1.trans (abscissa hm b.1 ht.2),(abscissa a.1 hm ht.1).trans a.2.2⟩

theorem H_der (p j : Bool) (hf : F ∈ middle) :
    HasDerivAt (H p j) ((sign p:ℝ)*Real.exp (2789*F)*(2789*actual j F+deriv (actual j) F)) F := by
  have hh := ((at_height j).diff F (middle_subset hf)).hasDerivAt
  apply (((((hasDerivAt_id' F).const_mul 2789).exp).const_mul (sign p:ℝ)).mul hh).congr_deriv
  ring

theorem tiny : 1/G ≤ 1/10^38 := one_div_le_one_div_of_le (by positivity) (G_ge _ (by decide))

theorem H_bound (hh : test p v l r) (j : Bool) (hf : F ∈ strip l r) :
    ((v:ℝ)-1)*gauge F ≤ deriv (H p j) F := by
  have ht := hh F hf.1 hf.2
  have hw := middle_subset hf.1
  have ha := abs_le.mp ((at_height j).value F hw)
  have hb := abs_le.mp ((at_height j).slope F hw)
  unfold S at ht
  have hd : 2789*((v:ℝ)-1)/10^36 ≤ (sign p:ℝ)*(2789*actual j F+deriv (actual j) F) := by
    cases p <;> norm_num [sign] at ht ⊢ <;> linarith only [ht,tiny,ha.1,ha.2,hb.1,hb.2]
  rw [(H_der p j hf.1).deriv]
  unfold gauge
  linarith only [mul_le_mul_of_nonneg_left hd (Real.exp_pos (2789*F)).le]

theorem growth {z : ℝ} (hh : test p v l r) (j : Bool) (ha : x₁ ∈ strip l r) (hb : x₂ ∈ strip l r)
    (hw : x₁ ≤ x₂) (hd : ∀ t ∈ Icc x₁ x₂, z ≤ ((v:ℝ)-1)*gauge t) :
    z*(x₂-x₁) ≤ H p j x₂-H p j x₁ := by
  have he (u : ℝ) (hu : u ∈ Icc x₁ x₂) := H_der p j (cuts ha hb hu).1
  have h := (convex_Icc (𝕜 := ℝ) x₁ x₂).mul_sub_le_image_sub_of_le_deriv
    (fun u hu => (he u hu).continuousAt.continuousWithinAt)
    (fun u hu => (he u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).trans (H_bound hh j (cuts ha hb (interior_subset hu))))
    x₁ ⟨le_rfl,hw⟩ x₂ ⟨hw,le_rfl⟩ hw
  exact h

theorem climbs (hh : test p 2 l r) (j : Bool) (ha : x₁ ∈ strip l r) (hb : x₂ ∈ strip l r)
    (hw : x₁ ≤ x₂) : H p j x₁ ≤ H p j x₂ := by
  have h := growth hh j ha hb hw (z:=0) (by
    intro t _
    exact mul_nonneg (by norm_num) (gauge_pos t).le)
  linarith only [h]

theorem H_zero (h : actual j F = 0) (p : Bool) : H p j F = 0 := by rw [H,h,mul_zero]

theorem one (hh : test p 2 l r) (j : Bool) : (zeros (actual j) (strip l r)).Subsingleton := by
  intro a ha b hb
  wlog hw : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hw)).symm
  have h := growth hh j ha.1 hb.1 hw (z:=gauge a) (by
    intro t ht
    rw [show ((2:ℤ):ℝ)-1 = 1 by norm_num,one_mul]
    exact gauge_mono ht.1)
  rw [H_zero ha.2,H_zero hb.2,sub_self] at h
  linarith only [nonpos_of_mul_nonpos_right h (gauge_pos a),hw]

end
end Low77.Arc
