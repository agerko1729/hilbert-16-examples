import Quartic77.Upper.Exterior.SlopeSpan

/-! # Enclosing the regularized wall integral -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff Set
open Low77.Fractions (sl sr)
set_option autoImplicit false

structure Wall where
  span : Span
  prim : Proposal

namespace Wall
variable {F u v : ℝ} {s : Shape} {w : Wall}

def grid (w : Wall) (s : Shape) : Grid := ⟨650+6*s.n+w.prim.n,6+w.prim.width⟩

def residual (w : Wall) (s : Shape) :=
  let g := w.grid s
  let h := s.finalM g
  let x := w.span.pathM h.L h.R
  let z := cQ x
  let e := cep g-x
  let d := w.span.sizeM h.L h.R
  w.prim.der g*(z*z*e)-d*(cN x*e+csd g*(z*z))

def Check (w : Wall) (s : Shape) := w.span.Check ∧ (w.residual s).Small (s.out+2*s.min)
  deriving Decidable

noncomputable section
def X (w : Wall) (F v : ℝ) := w.span.path (l F) (r F) v
def D₀ (w : Wall) (F : ℝ) := w.span.size (l F) (r F)
def part (F : ℝ) := Span.mass density (l F) (r F)

private theorem den_floor (hc : Correct F s u) {x : ℝ} (hx : x ∈ Icc (l F) (r F)) :
    dy (2*s.min) ≤ Q x^2*(Low77.epX true-x) := by
  have ht := hc.good
  have hz : Z F ≤ Q x := by
    rcases hx.1.eq_or_lt with rfl|hh
    · exact le_rfl
    · exact (q_order (hx.2.trans_lt ht.contacts.neg) hh).le
  have hq := hc.z_floor (ht.order.1.le.trans hz)
  have hp : 1 ≤ Low77.epX true-x := by linarith only [Low77.ep_right.1,Low77.ep_left.2,ht.right,hx.2]
  rw [show 2*s.min=s.min+s.min by omega,dy_add,←pow_two]
  exact (pow_le_pow_left₀ (dy_pos _).le hq 2).trans (le_mul_of_one_le_right (sq_nonneg _) hp)

theorem Check.point (h : w.Check s) (hc : Correct F s u) (hv : v ∈ Flow.unit) :
    |deriv (w.prim.fn u) v-w.D₀ F*density (w.X F v)| ≤ dy s.out := by
  let g := w.grid s
  have hu := hc.u_bound
  have ht : |v| ≤ 1 := abs_le.mpr hv
  have hm := hc.fits g v
  have hx := w.span.fitPath hm.L hm.R hu ht
  have hd := w.span.fitSize hm.L hm.R hu ht
  have he := fep.sub hx
  have hz := (fQ hu ht hx).sq hu ht
  have ha := ((w.prim.deriv_fit g u v).mul (hz.mul he hu ht) hu ht).sub
    (hd.mul (((fN hu ht hx).mul he hu ht).add (fsd.mul hz hu ht)) hu ht)
  let x := w.X F v
  have hi : x ∈ Icc (l F) (r F) := h.1.path_mem hc.good.contacts.order.le hv
  have hp := den_floor hc hi
  have hq := (hc.good.wall hi).1
  have hj := (hi.2.trans_lt hc.good.right).trans Low77.ep_order
  have hb := div_error hp (ha.small hu ht h.2)
  have hh : w.D₀ F*density x =
      w.D₀ F*(N x*(Low77.epX true-x)+(sl-sr)*Q x^2)/(Q x^2*(Low77.epX true-x)) := by
    rw [density_eq x hq hj]
    field_simp [hq.ne',(sub_pos.mpr hj).ne']
  rw [hh]; exact hb

theorem Check.area (h : w.Check s) (hc : Correct F s u) :
    |w.prim.area u-(part F w.span.r-part F w.span.l)| ≤ 2*dy s.out := by
  have hv : ContinuousOn density (Icc (l F) (r F)) := fun _ hh =>
    (wall_cont (hc.good.wall hh).1 (hh.2.trans_lt hc.good.right)).continuousWithinAt
  exact h.1.area hc.good.contacts.order.le hv (fun _ hx => h.point hc hx)

end
end Wall
end Lower77.Box
