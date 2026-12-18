import Quartic77.Upper.Homogeneous

/-! Negative horizontal velocity outside a slightly shrunken disk, even on Z = 0. -/
namespace Quartic77.Upper
open Fixed
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
variable {x z : ℝ}

theorem radius_nn : 0 ≤ R x z := by unfold R; positivity

theorem axes : x^2 ≤ R x z ∧ (Y z)^2 ≤ R x z := by
  unfold R
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (sq_nonneg _)⟩

theorem k_upper (x z : ℝ) : k x z ≤ z^2 - 101/100*R x z := by
  have u := mul_le_mul_of_nonneg_right Chart.p_bounds.1.le (sq_nonneg (Fixed.Aux.U x (Y z)))
  have v := mul_le_mul_of_nonneg_right Chart.q_bounds.1.le (sq_nonneg (Fixed.Aux.W x (Y z)))
  unfold k R
  linarith only [u,v,rotation x (Y z),sq_nonneg (Fixed.Aux.W x (Y z))]

def Outer (x z : ℝ) := z^2 ≤ 501/500 * R x z

theorem Outer.sh (h : Outer x z) : (d*z)^2 ≤ R x z/10 := by
  have v := Chart.d_bounds
  have b : d^2 ≤ 9/100 := by nlinarith only [v.1,v.2]
  have t := mul_le_mul_of_nonneg_right b (sq_nonneg z)
  rw [mul_pow]
  unfold Outer at h
  linarith only [t,h, radius_nn (x:=x) (z:=z)]

theorem Outer.floor (h : Outer x z) : 2/5 ≤ R x z := by
  have y : (Y z+d*z)^2 = 1 := by unfold Y; ring
  nlinarith only [h.sh, y, (axes (x:=x) (z:=z)).2,sq_nonneg (Y z-d*z)]

theorem Outer.gap (h : Outer x z) : k x z ≤ -R x z/125 := by
  unfold Outer at h
  linarith only [h,k_upper x z]

theorem Outer.kneg (h : Outer x z) : k x z < 0 := by linarith only [h.gap,h.floor]

theorem Outer.QK (h : Outer x z) : |z^2-R x z| ≤ -k x z := by
  have a := h.gap
  unfold Outer at h
  rw [abs_le]
  constructor <;> linarith only [h,k_upper x z,a,radius_nn (x:=x) (z:=z)]

theorem Outer.dot_lo (h : Outer x z) : 13/10*R x z ≤ 2*(x^2+Y z) := by
  have u : x^2+Y z = R x z + Y z*(d*z) := by unfold R Y; ring
  nlinarith only [u,h.floor,h.sh,(axes (x:=x) (z:=z)).2,sq_nonneg (Y z+4*(d*z))]

private theorem bound2 {a : ℝ} (h : 0 ≤ a) (g : a ≤ 11) (u v : ℝ) :
    |2*a*u*v| ≤ 11*(u^2+v^2) := by
  have uv : |2*u*v| ≤ u^2+v^2 := abs_le.mpr
    ⟨by nlinarith only [sq_nonneg (u+v)],by nlinarith only [sq_nonneg (u-v)]⟩
  rw [show 2*a*u*v=a*(2*u*v) by ring,abs_mul,abs_of_nonneg h]
  exact mul_le_mul g uv (abs_nonneg _) (by norm_num)

theorem Outer.dk_bound (h : Outer x z) : |dk x z| ≤ 55*R x z := by
  let u := Fixed.Aux.U x (Y z)
  let w := Fixed.Aux.W x (Y z)
  let i := Fixed.Aux.U x 1
  let j := Fixed.Aux.W x 1
  have h₁ : u^2+w^2 = R x z := rotation x _
  have h₂ : i^2+j^2 = x^2+1^2 := rotation x _
  have A := bound2 (a:=p) (by linarith only [Chart.p_bounds.1]) (by linarith only [Chart.p_bounds.2]) u i
  have B := bound2 (a:=q) (by linarith only [Chart.q_bounds.1]) (by linarith only [Chart.q_bounds.2]) w j
  change |-2*(p*u*i+q*w*j)| ≤ _
  rw [show -2*(p*u*i+q*w*j) = -(2*p*u*i+2*q*w*j) by ring,abs_neg]
  refine (abs_add_le _ _).trans ?_
  linarith only [A,B,h₁,h₂,h.floor,(axes (x:=x) (z:=z)).1]

theorem Outer.perturb (h : Outer x z) :
    |(Fixed.field (x,z)).1-P0 x z| ≤ 1/10000*(R x z)^2 := by
  let a := 2*Real.sqrt (R x z)
  have pa : 0 ≤ a := by unfold a; positivity
  have ha : a^2 = 4*R x z := by rw [show a^2=4*(Real.sqrt (R x z))^2 by unfold a;ring, Real.sq_sqrt radius_nn]
  have u : 1 ≤ a := by nlinarith only [h.floor,pa,ha]
  have v : |x| ≤ a := by
    rw [abs_le]; constructor <;> nlinarith only [(axes (x:=x) (z:=z)).1,ha,u]
  have w : |z| ≤ a := by
    unfold Outer at h
    rw [abs_le]; constructor <;> nlinarith only [h,ha,u]
  refine (error v u w).trans ?_
  rw [show a^4 = (a^2)^2 by ring,ha]
  nlinarith only [sq_nonneg (R x z)]

theorem Outer.speed (h : Outer x z) : (Fixed.field (x,z)).1 < k x z*R x z := by
  have a := mul_le_mul_of_nonpos_left h.dot_lo h.kneg.le
  have b := mul_le_mul h.QK h.dk_bound (abs_nonneg _) (neg_nonneg.mpr h.kneg.le)
  rw [← abs_mul] at b
  have t := (abs_le.mp h.perturb).2
  have u := mul_le_mul_of_nonneg_right h.gap (radius_nn (x:=x) (z:=z))
  have v : 0 < (R x z)^2 := sq_pos_of_pos (by linarith only [h.floor])
  unfold P0 at t
  nlinarith only [a,(abs_le.mp b).1,t,u,v]

theorem Outer.neg (h : Outer x z) : (Fixed.field (x,z)).1 < 0 :=
  h.speed.trans_le (mul_nonpos_of_nonpos_of_nonneg h.kneg.le radius_nn)

theorem large_speed (h : 2*z^2 ≤ R x z) : (Fixed.field (x,z)).1 < -(R x z)^2/2 := by
  have a : Outer x z := by unfold Outer; linarith only [h,sq_nonneg z]
  have b : k x z ≤ -R x z/2 := by linarith only [h,k_upper x z,a.floor]
  nlinarith only [a.speed,mul_le_mul_of_nonneg_right b (radius_nn (x:=x) (z:=z))]

end
end Quartic77.Upper
