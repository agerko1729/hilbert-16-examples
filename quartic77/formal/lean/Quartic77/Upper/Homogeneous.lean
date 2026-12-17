import Quartic77.Upper.Size

/-! Work in homogeneous coordinates so that the estimates also cover Z = 0. -/
namespace Quartic77.Upper
open Fixed
open Quartic75 (Form)
open Cap77 (eps eps_pos sigma sigma_pos sigma_le)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)

theorem eps_small : eps < 1/10^25 := by
  have h : eps < (1/10:ℝ)^30 := by
    change (Input.eps : ℝ) < _
    have u : (Input.eps : ℝ) < (((1/10:ℚ)^30 : ℚ):ℝ) := Rat.cast_lt.mpr Concrete.eps_small
    push_cast at u
    exact u
  exact h.trans (by norm_num)

theorem nu_real : (Data.nu:ℝ) = 1/2789 := by rw [Cap77.Geom.nu_eq, Chart.m_eq]

theorem rotation (x y : ℝ) : (Fixed.Aux.U x y)^2+(Fixed.Aux.W x y)^2=x^2+y^2 := by
  have h := Chart.Q_formula x y
  unfold Chart.Q Fixed.Aux.Q at h
  linarith only [h]

theorem dot (x y a b : ℝ) :
    Fixed.Aux.U x y * Fixed.Aux.U a b + Fixed.Aux.W x y * Fixed.Aux.W a b = x*a+y*b := by
  unfold Fixed.Aux.U Fixed.Aux.W
  linear_combination (x*a+y*b)*Chart.unit_rotation

def Y (z : ℝ) := 1-d*z
def R (x z : ℝ) := x^2 + (Y z)^2
def k (x z : ℝ) := z^2-p*(Fixed.Aux.U x (Y z))^2-q*(Fixed.Aux.W x (Y z))^2
def dk (x z : ℝ) := Fixed.Aux.dK (Fixed.Aux.U x (Y z)) (Fixed.Aux.W x (Y z)) (Fixed.Aux.U x 1) (Fixed.Aux.W x 1)
def P0 (x z : ℝ) :=
  2*k x z*(x^2+Y z) - (1/2789)*(z^2-R x z)*(dk x z)

theorem leading (x z : ℝ) : (Model.P0 Concrete.raw).value x 1 z = P0 x z := by
  let u := Fixed.Aux.U x (Y z)
  let w := Fixed.Aux.W x (Y z)
  let i := Fixed.Aux.U x 1
  let j := Fixed.Aux.W x 1
  have hu : (Model.U Concrete.raw).value x 1 z = u := by
    simp only [Model.U, Model.sub, Model.neg, Form.value, Rat.cast_neg, Rat.cast_one]
    change _ = (Concrete.raw.c:ℝ)*x-Concrete.raw.e*(1-(Concrete.raw.d:ℝ)*z)
    ring
  have hw : (Model.W Concrete.raw).value x 1 z = w := by
    simp only [Model.W, Model.sub, Model.neg, Form.value, Rat.cast_neg, Rat.cast_one]
    change _ = (Concrete.raw.e:ℝ)*x+Concrete.raw.c*(1-(Concrete.raw.d:ℝ)*z)
    ring
  have hi : (Model.DU Concrete.raw).value x 1 z = i := by
    simp only [Model.DU,Model.sub,Model.neg,Form.value,Rat.cast_neg,Rat.cast_one]
    change _ = (Concrete.raw.c:ℝ)*x-Concrete.raw.e*1
    ring
  have hj : (Model.DW Concrete.raw).value x 1 z = j := rfl
  simp only [Model.P0,Model.K,Model.DQ,Model.Q,Model.DK,Model.Z2,Model.sub,Model.neg,
    Form.value,hu,hw,hi,hj,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one]
  have hr : u^2+w^2 = R x z := rotation x _
  have hd : u*i+w*j = x^2+Y z := by
    change Fixed.Aux.U x _ * Fixed.Aux.U x _ + Fixed.Aux.W x _ * Fixed.Aux.W x _ = _
    rw [dot]
    ring
  rw [hd]
  unfold P0 k dk Fixed.Aux.dK
  rw [←hr,←nu_real]
  simp only [u,w,i,j,Data.p,Data.q,Data.nu,Params.nu,Data.m]
  ring

theorem eval_bound {X L Z A : ℝ} (hx : |X| ≤ A) (hl : |L| ≤ A) (hz : |Z| ≤ A)
    {n : ℕ} (v : Form n) : |v.value X L Z| ≤ (v.size:ℝ)*A^n := by
  induction v with
  | x => simpa [Form.value,Form.size] using hx
  | l => simpa [Form.value,Form.size] using hl
  | z => simpa [Form.value,Form.size] using hz
  | scale b v h =>
    simp only [Form.value, Form.size, abs_mul, Rat.cast_mul, Rat.cast_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  | add v w h g =>
    simp only [Form.value,Form.size,Rat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h g)
  | mul v w h g =>
    simp only [Form.value,Form.size,Rat.cast_mul,pow_add,abs_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

theorem error {x z a : ℝ} (hx : |x| ≤ a) (hl : 1 ≤ a) (hz : |z| ≤ a) :
    |(Fixed.field (x,z)).1 - P0 x z| ≤ 1/10^14*a^4 := by
  have h (v : Form 4) (hv : v.size ≤ 10^9) : |v.value x 1 z| ≤ 10^9*a^4 :=
    (eval_bound hx (by simpa using hl) hz v).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity))
  obtain ⟨_,h1,h2,_⟩ := Model.fixed_sizes
  have a1 := h _ h1
  have a2 := h _ h2
  have hh : (Fixed.field (x,z)).1 - P0 x z =
      eps * ((Model.P1 Concrete.raw).value x 1 z + eps*(Model.P2 Concrete.raw).value x 1 z) := by
    change (Quartic77.field Concrete.raw (x,z)).1 - _ = _
    rw [field_eval]
    simp only [Model.P,Model.assemble,Form.value,Rat.cast_pow,leading]
    change _ = (Concrete.raw.eps:ℝ) * (_ + (Concrete.raw.eps:ℝ)*_)
    ring
  rw [hh,abs_mul,abs_of_pos eps_pos]
  calc
    _ ≤ eps * (10^9*a^4+eps*(10^9*a^4)) := by
      apply mul_le_mul_of_nonneg_left _ eps_pos.le
      refine (abs_add_le _ _).trans (add_le_add a1 ?_)
      rw [abs_mul,abs_of_pos eps_pos]
      exact mul_le_mul_of_nonneg_left a2 eps_pos.le
    _ = (eps*(1+eps)*10^9)*a^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [eps_small,eps_pos]) (by positivity)

end
end Quartic77.Upper
