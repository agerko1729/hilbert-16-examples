import Quartic77.Upper.Exterior.SlopeMatch

/-! # Polynomial proposals and their values at a panel edge -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff
set_option autoImplicit false

structure Proposal where
  n : ℕ
  coeff : Poly

namespace Proposal
variable (a : Proposal) (g : Grid)
def enc := fastP g a.n a.coeff
def der := fastP g a.n (diff a.coeff)
def edge (e : ℤ) := fastP g a.n (slice a.coeff e)
def width := Quartic77.Packed.width a.coeff
def Range (l r : ℤ) (d : ℕ) := Quartic77.Packed.Range a.n a.coeff l r d
  deriving Decidable
noncomputable def fn (u : ℝ) := val a.n a.coeff u
noncomputable def area (u : ℝ) := a.fn u 1-a.fn u (-1)
theorem fit (u v : ℝ) : Fits u v (a.enc g) (a.fn u v) := Fits.fastP _ _ _ _ _
theorem has (u v : ℝ) : HasDerivAt (a.fn u) (val a.n (diff a.coeff) u v) v := val_der _ _ _ _
theorem deriv_fit (u v : ℝ) : Fits u v (a.der g) (deriv (a.fn u) v) := by
  rw [(a.has u v).deriv]; exact Fits.fastP _ _ _ _ _
theorem endpoint (e : ℤ) (u v : ℝ) : Fits u v (a.edge g e) (a.fn u e) := by
  unfold edge
  rw [fastP_eq]; exact Fits.slice _ _ _ _ _ _
theorem first (u v : ℝ) : Fits u v (a.edge g (-1)) (a.fn u (-1)) := by
  simpa only [Int.cast_neg,Int.cast_one] using a.endpoint g (-1) u v
theorem last (u v : ℝ) : Fits u v (a.edge g 1) (a.fn u 1) := by
  simpa only [Int.cast_one] using a.endpoint g 1 u v
theorem bounds {u v : ℝ} {l r : ℤ} {d : ℕ} (h : a.Range l r d) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (l:ℝ)/d ≤ a.fn u v ∧ a.fn u v ≤ (r:ℝ)/d :=
  Quartic77.Packed.Range.bounds h hu hv
end Proposal

noncomputable def Shape.eps (s : Shape) := dy (s.d+59)

theorem Shape.eps_pos (s : Shape) : 0 < s.eps := dy_pos _
theorem Shape.eps_small (s : Shape) : s.eps ≤ 1/1000000000 :=
  (dy_anti (show 59 ≤ s.d+59 by omega)).trans (by norm_num [dy])
theorem Shape.eps_power (s : Shape) : 8388608*s.eps = dy (s.d+36) := by
  have h := dy_shift (s.d+36) 23
  rw [Nat.add_assoc] at h
  norm_num at h
  exact h
theorem ends_error {x y z : ℝ} {s : Shape}
    (h : |x-y| ≤ dy (s.d+36)) (hz : |y-z| ≤ dy (s.d+36)) :
    |x-z| ≤ dy (s.d+34) := by
  have hh := dy_shift (s.d+34) 2
  rw [Nat.add_assoc] at hh
  norm_num at hh
  linarith only [hh,abs_sub_le x y z,h,hz,dy_pos (s.d+36)]

def Shape.init (s : Shape) (p : Proposal) : Prop :=
  let g := s.grid
  (p.edge g (-1)+cK (s.code g s.L)).Small (s.d+59)
  deriving Decidable

theorem Shape.Valid.init {F u : ℝ} {s : Shape} (h : Shape.Valid F s u) {a : Proposal}
    (hc : s.init a) : |a.fn u (-1)-kAt F (s.prop u).lo| ≤ s.eps := by
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  rw [h.prep.start h.good,sub_neg_eq_add]
  exact ((a.first s.grid u 0).add (fK h.u_bound hv (h.trial _ _).L)).small h.u_bound hv hc

def Shape.link (s : Shape) (a b : Proposal) : Prop :=
  (b.edge s.grid (-1)-a.edge s.grid 1).Small (s.d+59)
  deriving Decidable

theorem Shape.link.sound {s : Shape} {a b : Proposal} (h : s.link a b) {u : ℝ} (hu : |u| ≤ 1) :
    |b.fn u (-1)-a.fn u 1| ≤ s.eps :=
  ((b.first s.grid u 0).sub (a.last s.grid u 0)).small hu (by norm_num) h

end Lower77.Box
