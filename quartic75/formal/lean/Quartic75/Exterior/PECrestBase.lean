import Quartic75.Exterior.PEMass
import Quartic75.Exterior.PEEllipse
import Quartic75.Exterior.PEContactBase
import Quartic75.Exterior.PKGeometry

/-! # Factoring the square root at the upper turn -/
namespace PeakEarly.Crest
noncomputable section
open Quartic75 Set
set_option autoImplicit false

def band := Ioo (A-1/10^20) (A+1/10^20)
def box := Icc (919/1000:ℝ) (921/1000)
def h (x : ℝ) := x-Ym
def z (x s : ℝ) := x-h x*s^2
def P (z : ℝ) := Real.exp (Chart.m*(Real.log z-Real.log A))
def G (z : ℝ) := P z*H₂ z/z^2
def E (x s : ℝ) := Real.exp (Chart.m*(Real.log x-Real.log (z x s)))
def D (x s : ℝ) := (E x s-1)/s^2
def rad (x s : ℝ) := q/delta*(h x+(x-A)*D x s)
def V (x s : ℝ) := Real.sqrt (rad x s)
def f (x s : ℝ) := 2*h x*s^2*G (z x s)*V x s
def J (x : ℝ) := ∫ s in (0:ℝ)..1, f x s

variable {x s : ℝ}

theorem A_band : A ∈ band := ⟨sub_lt_self _ (by norm_num),lt_add_of_pos_right _ (by norm_num)⟩

theorem Ym_bounds : 919/1000 < Ym ∧ Ym < 9201/10000 :=
  Locate.qr ⟨sub_le_self _ (by norm_num),le_rfl⟩

theorem x_bounds (hx : x ∈ band) : 92012/100000 < x ∧ x < 921/1000 := by
  have hl := one_div_le_one_div_of_le (show (0:ℝ)<1253/100 by norm_num) Peak75.q_bounds.1.le
  have hu := one_div_le_one_div_of_le Peak75.Coords.q_pos Peak75.q_bounds.2.le
  change 1-1/q-1/10^20 < x ∧ x < 1-1/q+1/10^20 at hx
  constructor <;> linarith only [hl,hu,hx.1,hx.2]

theorem x_mem (hx : x ∈ band) : x ∈ box :=
  ⟨(by linarith only [(x_bounds hx).1]),(x_bounds hx).2.le⟩

theorem h_bounds (hx : x ∈ band) : 1/10^5 ≤ h x ∧ h x ≤ 1 := by
  unfold h
  constructor <;> linarith only [(x_bounds hx).1,(x_bounds hx).2,Ym_bounds.1,Ym_bounds.2]

theorem h_pos (hx : x ∈ band) : 0 < h x := lt_of_lt_of_le (by norm_num) (h_bounds hx).1
theorem z_seg (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : z x s ∈ Icc Ym x := by
  have hp := mul_le_of_le_one_right (h_pos hx).le (pow_le_one₀ hs.1 hs.2 (n:=2))
  have hn := mul_nonneg (h_pos hx).le (sq_nonneg s)
  unfold z
  exact ⟨by linarith only [hp,show h x=x-Ym from rfl],sub_le_self _ hn⟩

theorem z_mem (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : z x s ∈ box :=
  ⟨Ym_bounds.1.le.trans (z_seg hx hs).1,(z_seg hx hs).2.trans (x_mem hx).2⟩

theorem box_pos (hx : x ∈ box) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

theorem z_der (x s : ℝ) : HasDerivAt (fun y => z y s) (1-s^2) x := by
  apply ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).sub_const Ym).mul_const (s^2))).congr_deriv
  ring

theorem P_der (hx : 0 < x) : HasDerivAt P (P x*(Chart.m/x)) x :=
  (((Real.hasDerivAt_log hx.ne').sub_const (Real.log A)).const_mul Chart.m).exp

theorem D_der (hx : x ∈ band) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => D y s) (E x s*Chart.m*Ym/(x*z x s)) x := by
  have h1 := (box_pos (x_mem hx)).ne'
  have h2 := (box_pos (z_mem hx (Ioo_subset_Icc_self hs))).ne'
  have he := (((Real.hasDerivAt_log h1).sub ((z_der x s).log h2)).const_mul Chart.m).exp
  apply ((he.sub_const 1).div_const (s^2)).congr_deriv
  change E x s*(Chart.m*(x⁻¹-(1-s^2)/z x s))/s^2 = _
  field_simp [hs.1.ne']
  unfold z h
  ring

end
end PeakEarly.Crest
