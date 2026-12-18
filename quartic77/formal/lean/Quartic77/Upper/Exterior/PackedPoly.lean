import Quartic75.Center.WCPackedBase
import Quartic77.Upper.Exterior.PackedDigits

/-!
# Bivariate integer polynomials for the residual check

The first index is the parameter and the second index is the arc
coordinate. The explicit convolution is used only in the proof.
The validator multiplies integer evaluations at two powers of the radix.
-/
namespace Quartic77.Packed
open MidChord.Poly (P ev wt atZ)
set_option autoImplicit false

abbrev Poly := List P

def width : Poly → ℕ
  | [] => 0
  | c::p => max (c.length-1) (width p)

def mass : Poly → ℤ
  | [] => 0
  | c::p => wt c+mass p

def pack : Poly → ℤ → ℤ → ℤ
  | [],_,_ => 0
  | c::p,u,v => atZ c v+u*pack p u v

def plus : Poly → Poly → Poly
  | p,[] => p
  | [],q => q
  | c::p,d::q => MidChord.Poly.plus c d :: plus p q

def scale (c : P) : Poly → Poly
  | [] => []
  | d::q => MidChord.Poly.times c d :: scale c q

def times : Poly → Poly → Poly
  | [],_ => []
  | c::p,q => plus (scale c q) ([] :: times p q)

def diff (p : Poly) := p.map MidChord.Poly.diff
def slice (p : Poly) (v : ℤ) := p.map (fun c => [atZ c v])

noncomputable def eval : Poly → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | c::p,u,v => ev c v+u*eval p u v

noncomputable def val (n : ℕ) (p : Poly) (u v : ℝ) := eval p u v / 2^n

variable (p q : Poly)

theorem mass_nn : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih => exact add_nonneg (MidChord.Poly.wt_nn c) ih

theorem bounded {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |eval p u v| ≤ mass p := by
  induction p with
  | nil => simp [eval,mass]
  | cons c p ih =>
    rw [eval,mass,Int.cast_add]
    refine (abs_add_le _ _).trans (add_le_add (MidChord.Poly.bound c hv) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ih

theorem eval_plus (u v : ℝ) : eval (plus p q) u v = eval p u v+eval q u v := by
  induction p generalizing q with
  | nil => cases q <;> simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => rw [plus,eval,eval,eval,MidChord.Poly.ev_plus,ih]; ring

theorem eval_scale (c : P) (u v : ℝ) : eval (scale c p) u v = ev c v*eval p u v := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih => rw [scale,eval,eval,MidChord.Poly.ev_times,ih]; ring

theorem eval_times (u v : ℝ) : eval (times p q) u v = eval p u v*eval q u v := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih => rw [times,eval_plus,eval_scale,eval,ih,eval,ev]; ring

theorem pack_eq (u v : ℤ) : (pack p u v : ℝ) = eval p u v := by
  induction p with
  | nil => simp [pack,eval]
  | cons c p ih => rw [pack,eval,Int.cast_add,Int.cast_mul,ih,MidChord.Poly.atZ_ev]

theorem pack_plus (u v : ℤ) : pack (plus p q) u v = pack p u v+pack q u v := by
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_add,pack_eq,pack_eq,pack_eq,eval_plus]

theorem pack_times (u v : ℤ) : pack (times p q) u v = pack p u v*pack q u v := by
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_mul,pack_eq,pack_eq,pack_eq,eval_times]

theorem len_plus : (plus p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => cases q <;> simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons b q => have := ih q; simp only [plus,List.length_cons]; omega

theorem len_scale (c : P) : (scale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [scale,List.length_cons,List.length_cons,ih]

theorem len_times : (times p q).length ≤ p.length+(q.length-1) := by
  induction p with
  | nil => simp [times]
  | cons a p ih =>
    unfold times
    refine (len_plus _ _).trans ?_
    rw [len_scale,List.length_cons,List.length_cons]
    omega

theorem width_plus : width (plus p q) ≤ max (width p) (width q) := by
  induction p generalizing q with
  | nil => cases q <;> simp [plus,width]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,width]
    | cons b q => have := ih q; simp only [plus,width,MidChord.Poly.len_plus]; omega

theorem width_scale (c : P) : width (scale c p) ≤ (c.length-1)+width p := by
  induction p with
  | nil => simp [scale,width]
  | cons a p ih =>
    simp only [scale,width,MidChord.Poly.len_times,MidChord.Poly.prodLen]
    split <;> omega

theorem width_times : width (times p q) ≤ width p+width q := by
  induction p with
  | nil => simp [times,width]
  | cons a p ih =>
    rw [times]
    refine (width_plus _ _).trans ?_
    have := width_scale q a
    simp only [width,List.length_nil]
    omega

theorem mass_plus : mass (plus p q) ≤ mass p+mass q := by
  induction p generalizing q with
  | nil => cases q <;> simp [plus,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,mass]
    | cons b q => simp only [plus,mass]; linarith only [ih q,MidChord.Poly.wt_plus a b]

theorem mass_scale (c : P) : mass (scale c p) ≤ wt c*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons a p ih =>
    rw [scale,mass,mass,mul_add]
    exact add_le_add (MidChord.Poly.wt_times _ _) ih

theorem mass_times : mass (times p q) ≤ mass p*mass q := by
  induction p with
  | nil => simp [times,mass]
  | cons a p ih =>
    rw [times]
    refine (mass_plus _ _).trans ?_
    rw [mass,wt,zero_add,mass,add_mul]
    exact add_le_add (mass_scale q a) ih

theorem eval_der (u v : ℝ) : HasDerivAt (eval p u) (eval (diff p) u v) v := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons c p ih => exact (MidChord.Poly.ev_der _ _).add (ih.const_mul u)

theorem val_der (n : ℕ) (p : Poly) (u v : ℝ) : HasDerivAt (val n p u) (val n (diff p) u v) v :=
  (eval_der p u v).div_const _

theorem eval_at (u v : ℝ) (z : ℤ) : eval (slice p z) u v = eval p u z := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change ev [atZ c z] v+u*eval (slice p z) u v=_
    rw [eval,ih,MidChord.Poly.atZ_ev,ev,ev,mul_zero,add_zero]

theorem val_at (n : ℕ) (p : Poly) (u v : ℝ) (z : ℤ) : val n (slice p z) u v = val n p u z := by
  rw [val,val,eval_at]

end Quartic77.Packed
