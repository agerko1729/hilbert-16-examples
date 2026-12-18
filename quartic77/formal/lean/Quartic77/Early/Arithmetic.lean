import Quartic77.Early.Input

/- Adapted from Quartic75.Medium MCCheck, MCResidual, MCDensityBase
   and Quartic75.Center WCDensityBase, WCDensityRule, WCResidual. -/
namespace Mid77.Check
open MidChord.Poly
open MidChord.Poly.Model hiding p
open Mid77.Input Quartic77.Fixed Quartic77.Fixed.Dyadic
open Late77 (Q K)
set_option autoImplicit false

def one := unit 1
def two := unit 2
def threehalf := one + half
def sq (x : Model) := x*x
def arg : Model := exactP [0,S]


variable {t : ℝ}

theorem one_fit : Fits t one 1 := by
  simpa only [one,Int.cast_one] using unit_fits (t:=t) 1
theorem two_fit : Fits t two 2 := by
  simpa only [two,Int.cast_ofNat] using unit_fits (t:=t) 2
theorem threehalf_fit : Fits t threehalf (3/2) := by
  rw [show (3:ℝ)/2=1+1/2 by norm_num]
  exact one_fit.add half_fits

theorem arg_fit : Fits t arg t := by
  simpa only [arg,eval,ev,Int.cast_zero,zero_add,mul_zero,add_zero,mul_div_cancel_right₀ _ Sp.ne'] using
    exact_fits (t:=t) [0,S]

theorem sq_fit {a : Model} {x : ℝ} (ha : Fits t a x) (ht : |t| ≤ 1) :
    Fits t (sq a) (x^2) := by
  rw [pow_two]; exact ha.mul ha ht



def wallU (x : Model) := c*x-e*(-d)
def wallW (x : Model) := e*x+c*(-d)
def qv (x : Model) := one - sq x - sq d
def kv (x : Model) := one - p * sq (wallU x) - q * sq (wallW x)

def ha := p * sq c + q * sq e
def hb := (q-p)*c*e*d
def hpoly (u v w z : Model) := (m-one)*u + m*v*z + (m+threehalf)*w*(sq z)
def H1 (x : Model) := hpoly a0 a1 a2 (qv x)
def H2 (x : Model) := hpoly a3 a4 a5 (qv x)
def V (x u w : Model) := H1 x*w - H2 x*u

def A1 (z : Model) := a0 + a1*z + a2*sq z
def A2 (z : Model) := a3 + a4*z + a5*sq z
def evE (x : Model) := A1 (qv x)*wallW x - A2 (qv x)*wallU x
def evT (x : Model) := t0+t1*x+t3*(x*sq x)+t5*(x*sq (sq x))

section
variable {x u w z : ℝ} {xm um wm zm : Model} (ht : |t| ≤ 1)
include ht
theorem wallU_fit (h : Fits t xm x) : Fits t (wallU xm) (ChordForm.wallU x) :=
  (c_fits.mul h ht).sub (e_fits.mul d_fits.neg ht)
theorem wallW_fit (h : Fits t xm x) : Fits t (wallW xm) (ChordForm.wallW x) :=
  (e_fits.mul h ht).add (c_fits.mul d_fits.neg ht)

theorem qv_fit (h : Fits t xm x) : Fits t (qv xm) (Q x) := by
  rw [Q,Contact.Q,Chart.Q_formula,neg_sq]
  exact (one_fit.sub (sq_fit h ht)).sub (sq_fit d_fits ht)

theorem kv_fit (h : Fits t xm x) : Fits t (kv xm) (K x) :=
  (one_fit.sub (p_fits.mul (sq_fit (wallU_fit ht h) ht) ht)).sub
    (q_fits.mul (sq_fit (wallW_fit ht h) ht) ht)

theorem ha_fit : Fits t ha Contact.a :=
  (p_fits.mul (sq_fit c_fits ht) ht).add (q_fits.mul (sq_fit e_fits ht) ht)
theorem hb_fit : Fits t hb Contact.b :=
  ((((q_fits.sub p_fits).mul c_fits ht).mul e_fits ht).mul d_fits ht)

theorem hpoly_fit (hu : Fits t um u) (hv : Fits t xm x)
    (hw : Fits t wm w) (hz : Fits t zm z) :
    Fits t (hpoly um xm wm zm) (ChordForm.H u x w z) :=
  (((m_fits.sub one_fit).mul hu ht).add ((m_fits.mul hv ht).mul hz ht)).add
    (((m_fits.add threehalf_fit).mul hw ht).mul (sq_fit hz ht) ht)

theorem V_fit (h : Fits t xm x) (hu : Fits t um u) (hw : Fits t wm w) :
    Fits t (V xm um wm) (ChordForm.H₁ (Q x)*w - ChordForm.H₂ (Q x)*u) :=
  ((hpoly_fit ht a0_fits a1_fits a2_fits (qv_fit ht h)).mul hw ht).sub
    ((hpoly_fit ht a3_fits a4_fits a5_fits (qv_fit ht h)).mul hu ht)

theorem E_fit (h : Fits t xm x) :
    Fits t (evE xm) (ChordForm.E (Q x) (ChordForm.wallU x) (ChordForm.wallW x)) := by
  have hq := qv_fit ht h
  have h1 := (a0_fits.add (a1_fits.mul hq ht)).add (a2_fits.mul (sq_fit hq ht) ht)
  have h2 := (a3_fits.add (a4_fits.mul hq ht)).add (a5_fits.mul (sq_fit hq ht) ht)
  exact (h1.mul (wallW_fit ht h) ht).sub (h2.mul (wallU_fit ht h) ht)

theorem T_fit (h : Fits t xm x) : Fits t (evT xm) (Aux.T x) := by
  rw [Aux.T, show x^3=x*x^2 by ring, show x^5=x*(x^2)^2 by ring]
  have h2 := sq_fit h ht
  exact ((t0_fits.add (t1_fits.mul h ht)).add (t3_fits.mul (h.mul h2 ht) ht)).add
    (t5_fits.mul (h.mul (sq_fit h2 ht) ht) ht)


end
end Mid77.Check

namespace Mid77
noncomputable section
def X (a0 b t : ℝ) := (a0+b)/2 + (b-a0)*t/2
theorem X_left (a0 b : ℝ) : X a0 b (-1) = a0 := by unfold X; ring

theorem X_right (a0 b : ℝ) : X a0 b 1 = b := by unfold X; ring


theorem X_der (a0 b t : ℝ) : HasDerivAt (X a0 b) ((b-a0)/2) t := by
  apply ((((hasDerivAt_id' t).const_mul (b-a0)).div_const 2).const_add ((a0+b)/2)).congr_deriv
  ring

end
end Mid77

namespace Wide77
open Mid77 Set MeasureTheory
noncomputable section
local notation "J" => Icc (-1:ℝ) 1
def d (l r : ℝ) := (r-l)/2

theorem X_mem {l r t : ℝ} (hlr : l ≤ r) (ht : t ∈ J) : X l r t ∈ Icc l r := by
  have hl := sub_nonneg.mpr hlr
  unfold X
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht.1 hl],
    by linarith only [mul_le_mul_of_nonneg_left ht.2 hl]⟩

variable {l r u v w C : ℝ} {pr F : ℝ → ℝ}

private theorem substitute (F : ℝ → ℝ) (l r : ℝ) :
    (∫ t in (-1:ℝ)..1, d l r * F (X l r t)) = ∫ x in l..r, F x := by
  have he (t : ℝ) : (l+r)/2 + d l r*t = X l r t := by unfold d X; ring
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul, he, Mid77.X_left, Mid77.X_right] using
    intervalIntegral.smul_integral_comp_add_mul (a:=(-1:ℝ)) (b:=1) F (d l r) ((l+r)/2)

theorem panel_error (hle : l ≤ r) (hc : Continuous pr) (hf : ContinuousOn F (Icc l r))
    (he : ∀ t ∈ J, |pr t - d l r * F (X l r t)| ≤ C) :
    |(∫ x in l..r, F x) - (∫ t in (-1:ℝ)..1, pr t)| ≤ 2*C := by
  let g := fun t => d l r * F (X l r t)
  have hs : (-1:ℝ) ≤ 1 := by norm_num
  have hg : IntervalIntegrable g volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs
    exact continuousOn_const.mul (hf.comp
      (fun t _ => (Mid77.X_der l r t).continuousAt.continuousWithinAt)
      (fun _ ht => X_mem hle ht))
  have hi : |∫ t in (-1:ℝ)..1, g t - pr t| ≤ C * |(1:ℝ)-(-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => g t - pr t)
    intro t ht
    have ht' : t ∈ J := (uIcc_of_le hs) ▸ uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact he t ht'
  rw [← substitute F l r]
  change |(∫ t in (-1:ℝ)..1, g t) - (∫ t in (-1:ℝ)..1, pr t)| ≤ _
  rw [← intervalIntegral.integral_sub hg (hc.intervalIntegrable _ _)]
  exact hi.trans_eq (by norm_num; ring)

theorem panels_add {n m : ℕ} (hf : IntervalIntegrable F volume l u)
    (hg : IntervalIntegrable F volume u r)
    (hp : |(∫ x in l..u, F x) - v| ≤ (n:ℝ)*C)
    (hq : |(∫ x in u..r, F x) - w| ≤ (m:ℝ)*C) :
    |(∫ x in l..r, F x) - (v+w)| ≤ ((n+m:ℕ):ℝ)*C := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hf hg, add_sub_add_comm,
    Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hp hq)

end

namespace Check
open MidChord.Poly MidChord.Poly.Model
open Late77 (Q K)
open Mid77.Check (qv kv arg qv_fit kv_fit arg_fit)
set_option autoImplicit false

/-- A panel marker may be an exact dyadic coordinate or the value
    of a conic on the wall at such a coordinate. -/
inductive Pt where
  | dy : ℤ → Pt
  | q : ℤ → Pt
  | k : ℤ → Pt
  deriving DecidableEq

def Pt.model : Pt → Model
  | .dy v => literal v
  | .q v => qv (literal v)
  | .k v => kv (literal v)

def width (l r : Pt) : Model := (r.model-l.model)*half
def affine (l r : Pt) : Model :=
  (l.model+r.model)*half + (r.model-l.model)*arg*half


def integral (pr : P) : ℤ := atZ pr 1 - atZ pr (-1)
noncomputable section
variable {t : ℝ}
theorem val_add (v w : ℤ) : val (v+w) = val v + val w := by
  unfold val;rw [Int.cast_add,add_div]

def Pt.value : Pt → ℝ
  | .dy v => val v
  | .q v => Q (val v)
  | .k v => K (val v)

theorem Pt.fits (x : Pt) (ht : |t| ≤ 1) : Fits t x.model x.value := by
  cases x with
  | dy v => exact literal_fits v
  | q v => exact qv_fit ht (literal_fits v)
  | k v => exact kv_fit ht (literal_fits v)

theorem width_fits (l r : Pt) (ht : |t| ≤ 1) :
    Fits t (width l r) (d l.value r.value) := by
  unfold d
  rw [div_eq_mul_inv]
  have hh : Fits t half 2⁻¹ := by simpa only [one_div] using half_fits (t := t)
  exact ((r.fits ht).sub (l.fits ht)).mul hh ht

theorem affine_fits (l r : Pt) (ht : |t| ≤ 1) :
    Fits t (affine l r) (X l.value r.value t) := by
  have hl := l.fits ht
  have hr := r.fits ht
  unfold X
  simp only [div_eq_mul_inv]
  have hh : Fits t half 2⁻¹ := by simpa only [one_div] using half_fits (t := t)
  exact ((hl.add hr).mul hh ht).add (((hr.sub hl).mul arg_fit ht).mul hh ht)

theorem int_eq (pr : P) :
    (∫ t in (-1:ℝ)..1, eval (diff pr) t) = val (integral pr) := by
  have hi : (∫ t in (-1:ℝ)..1, eval (diff pr) t) = eval pr 1 - eval pr (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => eval_der pr t) ((Model.continuous _).intervalIntegrable _ _)
  have h₁ := atZ_ev pr 1
  have h₂ := atZ_ev pr (-1)
  simp only [Int.cast_neg,Int.cast_one] at h₁ h₂

  rw [hi,eval,eval,h₁,h₂,val,integral,Int.cast_sub,sub_div]
end
end Check
end Wide77
