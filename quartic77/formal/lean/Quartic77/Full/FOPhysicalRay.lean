import Quartic77.Full.FORays
import Quartic77.Flow.PhysicalPlane

/-! # The straight physical section of the full central chart -/
namespace Full77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
export Cap77.Physical (field_from form form_cont physical_deriv segment_neg)
noncomputable section
set_option autoImplicit false
variable {s h k : ℝ}

def location (s h : ℝ) := Aux.fromPlane (cart s h)
def radial (s h : ℝ) : Plane := (d2 x s h, d2 y s h)
def tangent (s h v : ℝ) : Plane := (d1 x s h+d2 x s h*v, d1 y s h+d2 y s h*v)
def speed (s h : ℝ) :=
  Aux.L (y s h)^2 * (d2 x s h*d1 y s h - d2 y s h*d1 x s h) / form (cart s h) (radial s h)
def param (h : ℝ) := ang.lam 0 h / (d-xi*ang.lam 0 h)
def line : Line := ⟨(0,1/d), (-d,xi/d), param⟩

private theorem dpos : 0 < d := by linarith only [d_sharp.1]

theorem x0 (h : ℝ) : x 0 h = -d*ang.lam 0 h := by rw [x,ang_x]; simp; ring
theorem y0 (h : ℝ) : y 0 h = -xi*ang.lam 0 h := by rw [y,ang_y]; simp; ring
theorem L0 (h : ℝ) : Aux.L (y 0 h) = d-xi*ang.lam 0 h := by
  rw [y0,Aux.L]; change -xi*ang.lam 0 h + d = _; ring

theorem mark_eq (hl : Aux.L (y 0 h) ≠ 0) : line.mark h = location 0 h := by
  have hx := x0 h
  have he := L0 h
  change (0+param h*(-d),1/d+param h*(xi/d)) = (x 0 h/Aux.L (y 0 h),1/Aux.L (y 0 h))
  rw [he] at hl
  rw [hx,he,param]
  congr 1
  · ring
  · have aux (L : ℝ) (hn : L ≠ 0) (eqn : L = d-xi*ang.lam 0 h) :
        1/d + (ang.lam 0 h/L)*(xi/d) = 1/L := by
      field_simp [dpos.ne']
      linarith only [eqn]
    exact aux _ hl rfl

theorem param_der (hl : Aux.L (y 0 h) ≠ 0) {v : ℝ} (hd : HasDerivAt (ang.lam 0) v h) :
    HasDerivAt param (v*d/(d-xi*ang.lam 0 h)^2) h := by
  rw [L0] at hl
  apply (hd.div ((hd.const_mul xi).const_sub d) hl).congr_deriv
  ring

theorem location_period (h : ℝ) : location (2*Real.pi) h = location 0 h := by
  simp [location,cart,Rays.cart,Rays.x,Rays.y,Rays.U,Rays.W,Rays.lam,Rays.C,Rays.L,Rays.J,ang]

/-- The initial direction and the direction at any later coincidence
have zero determinant. The only interior candidate is the opposite ray. -/
theorem avoids (hs : s ∈ Ioo 0 (2*Real.pi)) (hu : 0 < ang.lam s h) (hv : 0 < ang.lam 0 k)
    (hl : Aux.L (y s h) ≠ 0) (hm : Aux.L (y 0 k) ≠ 0) : location s h ≠ location 0 k := by
  intro he
  have hc := congrArg Aux.toPlane he
  rw [location,location,Aux.to_from (cart s h) hl,Aux.to_from (cart 0 k) hm] at hc
  have hx : x s h = x 0 k := congrArg Prod.fst hc
  have hy : y s h = y 0 k := congrArg Prod.snd hc
  rw [x0,x,ang_x] at hx
  rw [y0,y,ang_y] at hy
  have hz : ang.lam s h*J0*Real.sin s = 0 := by
    rw [norm_eq]
    linear_combination xi*hx-d*hy
  have hs' := (mul_eq_zero.mp hz).resolve_left (mul_pos hu J0_pos).ne'
  have hp : s = Real.pi := by
    rcases lt_trichotomy s Real.pi with q | q | q
    · exact ((Real.sin_pos_of_pos_of_lt_pi hs.1 q).ne' hs').elim
    · exact q
    · have u := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr q) (by linarith only [hs.2])
      rw [Real.sin_sub_pi,hs',neg_zero] at u
      exact (lt_irrefl _ u).elim
  subst s
  rw [Real.sin_pi,Real.cos_pi] at hx
  linarith only [hx,mul_pos hu dpos,mul_pos hv dpos]

theorem transverse (hl : Aux.L (y 0 h) ≠ 0) {v : ℝ} (hd : HasDerivAt (ang.lam 0) v h)
    (hf : 0 < form (cart 0 h) (radial 0 h)) : wedge (field (location 0 h)) line.dir ≠ 0 := by
  have hx : d2 x 0 h = -d*v := by
    rw [d2,show x 0 = fun z => -d*ang.lam 0 z from funext x0]
    exact (hd.const_mul _).deriv
  have hy : d2 y 0 h = -xi*v := by
    rw [d2,show y 0 = fun z => -xi*ang.lam 0 z from funext y0]
    exact (hd.const_mul _).deriv
  let b := Aux.alphaX (x 0 h) (y 0 h)
  let c := Aux.alphaY (x 0 h) (y 0 h)
  have hn : -d*b-xi*c ≠ 0 := by
    intro he
    rw [form,Aux.alpha_linear] at hf
    change 0 < d2 x 0 h*b + d2 y 0 h*c at hf
    rw [hx,hy,show (-d*v)*b+(-xi*v)*c = (-d*b-xi*c)*v by ring,he,zero_mul] at hf
    exact (lt_irrefl _ hf)
  rw [location,field_from (cart 0 h) hl]
  let L := Aux.L (y 0 h)
  change (1/L)^4*(-x 0 h*b-L*c)*(xi/d) - (1/L)^4*(-b)*(-d) ≠ 0
  have he : (-x 0 h*b-L*c)*(xi/d)-(-b)*(-d) = (L/d)*(-d*b-xi*c) := by
    rw [x0,show L = d-xi*ang.lam 0 h from L0 h]
    field_simp [dpos.ne']
    ring
  rw [mul_assoc,mul_assoc ((1/L)^4) (-b) (-d),← mul_sub,he]
  exact mul_ne_zero (pow_ne_zero _ (one_div_ne_zero hl)) (mul_ne_zero (div_ne_zero hl dpos.ne') hn)

#print axioms avoids
#print axioms transverse
end
end Full77.Physical
