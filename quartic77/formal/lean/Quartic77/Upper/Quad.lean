import Quartic77.Upper.Threshold

/-! The ellipse expressed in the unrotated plane and the two endpoints at the cut. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

namespace Clear
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
def xx : ℝ := p*c^2 + q*e^2
def yy : ℝ := p*e^2 + q*c^2
def mixed : ℝ := c*e*(q-p)
def lin (x y : ℝ) := xx*x + mixed*y
def lon (x y : ℝ) := mixed*x + yy*y
def root (i : Bool) : ℝ := if i then Concrete.xp else Input.xm

theorem r₀ : -2/10 ≤ root false ∧ root false ≤ -12/100 := by
  have h : (-2/10:ℚ) ≤ Input.xm ∧ Input.xm ≤ -12/100 := by decide +kernel
  have u := (Rat.cast_le (K:=ℝ)).mpr h.1
  have v := (Rat.cast_le (K:=ℝ)).mpr h.2
  push_cast at u v;exact ⟨u,v⟩

theorem r₁ : 93/100 ≤ root true ∧ root true ≤ 95/100 := by
  have h : (93/100:ℚ) ≤ Concrete.xp ∧ Concrete.xp ≤ 95/100 := by decide +kernel
  have u := (Rat.cast_le (K:=ℝ)).mpr h.1
  have v := (Rat.cast_le (K:=ℝ)).mpr h.2
  push_cast at u v;exact ⟨u,v⟩

theorem xx_b : 2 ≤ xx ∧ xx ≤ 3 := by
  have h : 2 ≤ Data.p*Data.c^2+Data.q*Data.e^2 ∧ Data.p*Data.c^2+Data.q*Data.e^2 ≤ 3 := by decide +kernel
  unfold xx;exact_mod_cast h
theorem yy_b : 8 ≤ yy ∧ yy ≤ 10 := by
  have h : 8 ≤ Data.p*Data.e^2+Data.q*Data.c^2 ∧ Data.p*Data.e^2+Data.q*Data.c^2 ≤ 10 := by decide +kernel
  unfold yy;exact_mod_cast h
theorem mixed_b : 3 ≤ mixed ∧ mixed ≤ 4 := by
  have h : 3 ≤ Data.c*Data.e*(Data.q-Data.p) ∧ Data.c*Data.e*(Data.q-Data.p) ≤ 4 := by decide +kernel
  unfold mixed;exact_mod_cast h
theorem prod_b : p*q ≤ 11 := by
  have h : Data.p*Data.q ≤ 11 := by decide +kernel
  exact_mod_cast h

theorem lin_eq (x y : ℝ) : K x y = 1-x*lin x y-y*lon x y := by
  unfold K Chart.K Fixed.Aux.K Fixed.Aux.U Fixed.Aux.W lin lon xx yy mixed;ring
theorem dk_eq (x y a b : ℝ) : dk x y a b = -2*(lin x y*a+lon x y*b) := by
  unfold dk Fixed.Aux.dK Fixed.Aux.U Fixed.Aux.W lin lon xx yy mixed;ring
theorem lin_sq (x y : ℝ) : (lin x y)^2 + p*q*y^2 = xx*(1-K x y) := by
  rw [lin_eq];unfold lin lon xx yy mixed
  have h := rotation 1 0
  simp only [Fixed.Aux.U,Fixed.Aux.W,mul_one,mul_zero,sub_zero,add_zero,one_pow,zero_pow (by decide : 2 ≠ 0)] at h
  linear_combination -p*q*y^2*(c^2+e^2+1)*h

theorem gapQ (h : -1/10000 ≤ K x y) : 1/100 ≤ Q x y := by
  have h₁ := mul_nonneg (show 0 ≤ p-1013/1000 by
    have u := (Rat.cast_le (K:=ℝ)).mpr Data.p_bounds.1
    push_cast at u
    linarith only [u]) (sq_nonneg (Fixed.Aux.U x y))
  have h₂ := mul_nonneg (show 0 ≤ q-1013/1000 by linarith only [Chart.q_bounds.1]) (sq_nonneg (Fixed.Aux.W x y))
  unfold K Chart.K Fixed.Aux.K at h
  unfold Q Chart.Q Fixed.Aux.Q
  linarith only [h₁,h₂,h]
theorem bandQ (h : |K x y| ≤ band) : 1/100 ≤ Q x y :=
  gapQ ((by norm_num [band] : -1/10000 ≤ -band).trans (abs_le.mp h).1)

theorem lin_far (hk : K x y ≤ 1/1000) (hy : |y| ≤ 3/10) : 1 ≤ |lin x y| := by
  have hb : p*q*y^2 ≤ 11*(3/10:ℝ)^2 := by
    exact mul_le_mul prod_b (by nlinarith only [(abs_le.mp hy).1,(abs_le.mp hy).2])
      (sq_nonneg y) (by norm_num)
  have lo := mul_le_mul xx_b.1 (show 999/1000 ≤ 1-K x y by linarith only [hk])
    (by norm_num) (by linarith only [xx_b.1])
  nlinarith only [lo,hb,lin_sq x y,sq_abs (lin x y),abs_nonneg (lin x y)]

theorem roots_sum : xx*(root true+root false) = 2*mixed*d := by
  have h := congrArg (fun t : ℚ => (t:ℝ)) Concrete.xp_plus
  push_cast at h
  change xx*(root true+root false) = 2*c*e*d*(q-p) at h
  rw [h];unfold mixed;ring
theorem factor (x : ℝ) : K x (-d) = xx*(x-root false)*(root true-x) := by
  have h : K (root false) (-d) = 0 := by
    change Dyadic.Contact.K (Input.xm:ℝ) = 0
    rw [←Dyadic.Contact.wallK,Concrete.K_xm,Rat.cast_zero]
  rw [lin_eq] at h ⊢
  unfold lin lon at h ⊢
  linear_combination h - (x-root false)*roots_sum

theorem nearest (x : ℝ) : ∃ j : Bool, |x-root j| ≤ |K x (-d)| := by
  have h₁ := le_abs_self (x-root false)
  have h₂ := le_abs_self (root true-x)
  have h₃ : 0 ≤ xx := by linarith only [xx_b.1]
  rw [factor,abs_mul,abs_mul,abs_of_nonneg h₃]
  rcases le_total (1/2:ℝ) |x-root false| with hx|hx
  · refine ⟨true,?_⟩
    rw [abs_sub_comm x]
    exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith only [xx_b.1,hx])
  · refine ⟨false,?_⟩
    have ha : 1/2 ≤ |root true-x| := by linarith only [hx,h₁,h₂,r₀.2,r₁.1]
    rw [mul_right_comm]
    exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith only [xx_b.1,ha])

theorem shift_cut (h : Disk x y) : |K x (-d)-K x y| ≤ 50*|L y| := by
  have he : K x (-d)-K x y = (2*mixed*x + yy*(y-d))*L y := by
    rw [lin_eq,lin_eq];unfold lin lon L Fixed.Aux.L;ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hm : |mixed| ≤ 4 := by rw [abs_le];constructor <;> linarith only [mixed_b.1,mixed_b.2]
  have hn : |yy| ≤ 10 := by rw [abs_le];constructor <;> linarith only [yy_b.1,yy_b.2]
  have hd : |d| ≤ 1 := by rw [abs_le];constructor <;> linarith only [Chart.d_bounds.1,Chart.d_bounds.2]
  exact ((show |(2:ℝ)| ≤ 2 by norm_num) ⊗ᵦ hm ⊗ᵦ h.left ⊕ᵦ hn ⊗ᵦ (h.right ⊖ᵦ hd)).trans (by norm_num)

theorem contact (h : Disk x y) : ∃ i, |x-root i| ≤ |K x y|+50*|L y| := by
  obtain ⟨i,hi⟩ := nearest x
  exact ⟨i,by linarith only [hi,abs_sub_abs_le_abs_sub (K x (-d)) (K x y),shift_cut h]⟩
end Clear

end
end Quartic77.Upper
