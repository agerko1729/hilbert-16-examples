import Quartic77.Upper.TauField
import Quartic77.Upper.TauSigns
import Quartic77.Upper.ExactDifferential

/-! The curl and the velocity derivative on the small contact rectangle. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

def P (n : Term) (k : Bool) (x y : ℝ) := n.val k x y / den.val k x y
def diff (b : Bool) (n : Term) (k : Bool) (x y : ℝ) :=
  (numer b n).val k x y / (den.val k x y)^2

variable {x y : ℝ} (k : Bool)
theorem dy (h : Near x y) :
    HasDerivAt (P nx k x) (diff false nx k x y) y :=
  (nx.dy k x y).div (den.dy k x y) (h.den_bounds k).1.ne'
theorem dx (h : Near x y) :
    HasDerivAt (fun x => P ny k x y) (diff true ny k x y) x :=
  (ny.dx k x y).div (den.dx k x y) (h.den_bounds k).1.ne'

theorem neg_curl (h : Near x y) :
    diff true ny k x y - diff false nx k x y ≤ -Clear.dec 316 := by
  unfold diff
  rw [←sub_div,div_le_iff₀ (sq_pos_of_pos (h.den_bounds k).1)]
  refine (h.negative k).trans ?_
  have hh : den.val k x y^2 ≤ 1 := pow_le_one₀ (h.den_bounds k).1.le (h.den_bounds k).2
  linarith only [mul_le_mul_of_nonneg_left hh (Clear.dec_pos 316).le]

theorem transfer (h : Clear.Safe x y) (a b : ℝ) :
    (prod true x y*perturbation true x y a b - Fixed.Aux.T x*Ry true x y a b) /
      (prod true x y*bottom true x y) = Fixed.Aux.theta x y a b := by
  have hQ := h.posQ.ne'
  have hK := h.ks
  have hH := h.nzH
  have he : Ry true x y a b = Clear.Q x y*Clear.Ks x y * Fixed.Aux.dfstar x y a b := by
    change Clear.Ks x y*Clear.dq x y a b + (Data.nu:ℝ)*Clear.Q x y*Clear.dks x y a b =
      Clear.Q x y*Clear.Ks x y*(Clear.dq x y a b/Clear.Q x y + (Data.nu:ℝ)*(Clear.dks x y a b/Clear.Ks x y))
    field_simp
  rw [he]
  change (Clear.Q x y * Clear.Ks x y * rho x y a b - Fixed.Aux.T x*_) /
      (Clear.Q x y * Clear.Ks x y * Clear.H x y) =
    (rho x y a b - Fixed.Aux.T x*Fixed.Aux.dfstar x y a b)/Clear.H x y
  field_simp

theorem actual (h : Clear.Safe x y) (a b : ℝ) :
    P nx true x y*a + P ny true x y*b = Fixed.Aux.theta x y a b := by
  have he := Cap77.theta_linear x y 1 0 0 1 a b
  simp only [mul_one,mul_zero,add_zero,zero_add] at he
  rw [he]
  simp only [P,nx,ny,nume_eq,Term.val,Int.cast_one,Int.cast_zero,den_eq,transfer h]
  ring

variable {a b c d : ℝ}
theorem rule (hx : a<b) (hy : c<d) (hn : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, Near x y) :
    Null.Rule a b c d (-1) (P nx true) (P ny true) (diff false nx true)
      (fun x y => first.val true x y) := by
  have hz (p : Plane) (hp : p ∈ Null.Box a b c d) : den.val true p.1 p.2 ≠ 0 :=
    ((hn _ hp.1 _ hp.2).den_bounds true).1.ne'
  have hc (n : Term) : ContinuousOn (uncurry (P n true)) (Null.Box a b c d) :=
    (n.continuous true).continuousOn.div (den.continuous true).continuousOn hz
  have hD : ContinuousOn (uncurry (diff false nx true)) (Null.Box a b c d) :=
    ((numer false nx).continuous true).continuousOn.div ((den.continuous true).pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (hz p hp))
  refine ⟨hx,hy,hc _,hc _,hD,(first.continuous true).continuousOn,
    fun x hx y hy => dy true (hn x hx y hy),?_,?_⟩
  · intro x hx y hy
    have h := hn _ (Ioo_subset_Icc_self hx) _ hy
    exact ⟨_,dx true h,by linarith only [neg_curl true h,Clear.dec_pos 316]⟩
  · intro y hy
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (first.dx true x y).continuousAt.continuousWithinAt)
    intro x hx
    rw [(first.dx true x y).deriv]
    exact (hn _ (interior_subset hx) _ hy).anti true

theorem avoid_box {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
    (hx : ∀ t, |l.x t-(Input.xi:ℝ)| < Clear.dec 380)
    (hy : ∀ t, |l.y t+(Input.d:ℝ)| ≤ Clear.dec 380) : False := by
  let u : ℝ := Input.xi
  let v : ℝ := -(Input.d:ℝ)
  let r := Clear.dec 380
  have hr : 0 < r := Clear.dec_pos _
  have h := rule (a:=u-r) (b:=u+r) (c:=v-r) (d:=v+r) (by linarith) (by linarith) (by
    intro x hx y hy
    unfold Near
    change |x-u| ≤ r ∧ |y+(Input.d:ℝ)| ≤ r
    dsimp only [v] at hy
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])
  refine h.no_period l ?_ ?_ (fun _ => first_eq _ _) ?_
  · intro t;have he := abs_lt.mp (hx t)
    dsimp only [u,r];constructor <;> linarith only [he.1,he.2]
  · intro t;have he := abs_le.mp (hy t)
    dsimp only [v,r];constructor <;> linarith only [he.1,he.2]
  · have he : Null.form l (P nx true) (P ny true) = l.turn :=
      funext (fun t => actual (l.safe hp t) _ _)
    rw [he,l.turn_zero hp]

end Tau

end
end Quartic77.Upper
