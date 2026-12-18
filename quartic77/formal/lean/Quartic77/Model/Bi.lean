import Quartic77.Model.Row

/-! # Integer arithmetic and verified arithmetic on bivariate polynomials -/

namespace Quartic77.Chord
open Tangency
abbrev Bi := List (List ℤ)

namespace Bi

def eval : Bi → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, x, y => IntPoly.eval a x + y*eval p x y

def add : Bi → Bi → Bi
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Row.plus a b :: add p q

theorem add_eval (p q : Bi) (x y : ℝ) :
    eval (add p q) x y = eval p x y + eval q x y := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => rw [add,eval,eval,eval,ih,Row.plus_eval]; ring

def scale (a : ℤ) (p : Bi) : Bi := p.map (Row.scale a)

theorem scale_eval (a : ℤ) (p : Bi) (x y : ℝ) :
    eval (scale a p) x y = (a:ℝ) * eval p x y := by
  unfold scale
  induction p with
  | nil => simp [eval]
  | cons b p ih => rw [List.map_cons,eval,eval,ih,Row.scale_eval]; ring

def mix (a : List ℤ) (p : Bi) : Bi := p.map (Row.prod a)

theorem mix_eval (a : List ℤ) (p : Bi) (x y : ℝ) :
    eval (mix a p) x y = IntPoly.eval a x * eval p x y := by
  unfold mix
  induction p with
  | nil => simp [eval]
  | cons b p ih => rw [List.map_cons,eval,eval,ih,Row.prod_eval]; ring

def mul : Bi → Bi → Bi
  | [], _ => []
  | a :: p, q => add (mix a q) ([] :: mul p q)

theorem mul_eval (p q : Bi) (x y : ℝ) :
    eval (mul p q) x y = eval p x y * eval q x y := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => rw [mul,add_eval,mix_eval,eval,eval,ih,IntPoly.eval]; ring

def dx (p : Bi) := p.map Row.diff
def dy : Bi → Bi
  | [] => []
  | _ :: p => add p ([] :: dy p)

/-- Derivative along any differentiable arc. -/
theorem deriv (p : Bi) {u v : ℝ → ℝ} {du dv t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => eval p (u s) (v s))
      (du * eval (dx p) (u t) (v t) + dv * eval (dy p) (u t) (v t)) t := by
  induction p with
  | nil => simpa [dx,dy,eval] using hasDerivAt_const t (0:ℝ)
  | cons a p ih =>
    have h1 := (IntPoly.derivative a (u t)).comp t hu
    have h2 := h1.add (hv.mul ih)
    have he :
        du * eval (dx (a :: p)) (u t) (v t) + dv * eval (dy (a :: p)) (u t) (v t) =
        IntPoly.slope a (u t)*du +
          (dv * eval p (u t) (v t) +
           v t * (du * eval (dx p) (u t) (v t) + dv * eval (dy p) (u t) (v t))) := by
      simp only [dx,dy,List.map_cons,add_eval,eval,Row.diff_eval,IntPoly.eval]
      ring
    rw [he]
    exact h2

def divide (d : ℤ) (p : Bi) := p.map (Row.divide d)
def count : Bi → ℤ
  | [] => 0
  | a :: p => a.length + count p

theorem divide_bound (d : ℤ) (hd : 0 < d) (p : Bi) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |eval (divide d p) x y - eval p x y / d| ≤ count p := by
  induction p with
  | nil => simp [divide,eval,count]
  | cons a p ih =>
    have he := Row.divide_bound d hd a hx
    rw [show divide d (a::p) = Row.divide d a :: divide d p from rfl,eval,eval]
    rw [show IntPoly.eval (Row.divide d a) x + y * eval (divide d p) x y -
        (IntPoly.eval a x + y*eval p x y)/d =
        (IntPoly.eval (Row.divide d a) x - IntPoly.eval a x/d) +
        y*(eval (divide d p) x y - eval p x y/d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,count,Int.cast_add,Int.cast_natCast]
    have hg := mul_le_mul hy ih (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
    linarith only [he,hg]

def weight (d : ℤ) : Bi → ℤ
  | [] => 0
  | c :: p => Row.weight d c + weight d p / (d*d) + 1

theorem weight_bound (p : Bi) (d : ℤ) {x y : ℝ} (hd : 0 < d)
    (hx : |x| ≤ 1/(d:ℝ)) (hy : |y| ≤ 1/((d*d:ℤ):ℝ)) :
    |eval p x y| ≤ weight d p := by
  induction p with
  | nil => simp [eval,weight]
  | cons a p ih =>
    rw [eval,weight]
    exact Row.step (mul_pos hd hd) hy (Row.weight_bound a d hd hx) ih

end Bi
end Quartic77.Chord
