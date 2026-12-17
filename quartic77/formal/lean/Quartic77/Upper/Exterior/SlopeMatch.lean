import Quartic77.Upper.Exterior.SlopeShape

/-! # Arithmetic enclosures for a trial frame and its corrected frame -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff
set_option autoImplicit false
variable {F u v : ℝ} {g : Grid} {s : Shape}

structure Models (g : Grid) where
  L : Code g
  R : Code g
  A : Code g
  B : Code g
  lo : Code g
  hi : Code g

def Shape.trial (s : Shape) (g : Grid) : Models g :=
  ⟨s.code g s.L,s.code g s.R,s.code g s.A,s.code g s.B,
    (s.code g s.Z).bump (s.d+78),(s.code g s.Y).bump (s.d+78)⟩
def Shape.finalM (s : Shape) (g : Grid) : Models g :=
  let a := s.trial g
  let b := s.d+25
  ⟨a.L,a.R.bump b,a.A.bump b,a.B.bump b,a.lo,a.hi.bump b⟩

structure Match (u v : ℝ) (c : Models g) (p : Frame) : Prop where
  L : Fits u v c.L p.L
  R : Fits u v c.R p.R
  A : Fits u v c.A p.A
  B : Fits u v c.B p.B
  lo : Fits u v c.lo p.lo
  hi : Fits u v c.hi p.hi

theorem Shape.Valid.trial (h : Shape.Valid F s u) (g : Grid) (v : ℝ) :
    Match u v (s.trial g) (s.prop u) := by
  have he := fun p => s.fitExact g p u v
  exact ⟨he _,he _,he _,he _,(he _).bump h.Zfit,(he _).bump h.Yfit⟩

structure Correct (F : ℝ) (s : Shape) (u : ℝ) extends Shape.Valid F s u where
  cl : Close F (s.prop u) (dy (s.d+25))
  floor : 1 ≤ 2^s.min*a F

theorem Shape.Valid.correct (h : Shape.Valid F s u)
    (he : Ends F (s.prop u) (dy (s.d+34))) : Correct F s u := by
  have hh := h.prep.close h.good he
  have hv : 500*dy (s.d+34) ≤ dy (s.d+25) := by
    have hd := dy_shift (s.d+25) 9
    rw [Nat.add_assoc] at hd
    norm_num at hd
    linarith only [hd,dy_pos (s.d+34)]
  have hc : Close F (s.prop u) (dy (s.d+25)) := ⟨hh.exact,(dy_pos _).le,hh.right.trans hv,
    hh.top.trans hv,hh.low.trans hv,hh.high.trans hv,hh.pos,hh.nominal⟩
  refine ⟨h,hc,?_⟩
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hc.low).2 (by positivity : 0 ≤ (2:ℝ)^s.min)
  have hu := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.min_le)
    (dy_anti (show 25 ≤ s.d+25 by omega)) (dy_pos _).le (by positivity)
  have hk : (2:ℝ)^7*dy 25 ≤ 1/10000 := by norm_num [dy]
  linarith only [hl,hu.trans hk,h.zlow]

theorem Correct.fits (h : Correct F s u) (g : Grid) (v : ℝ) : Match u v (s.finalM g) (frame F) := by
  have he := h.toValid.trial g v
  refine ⟨?_,he.R.bump h.cl.right,he.A.bump h.cl.low,he.B.bump h.cl.high,?_,he.hi.bump h.cl.top⟩
  · change Fits u v (s.trial g).L (l F)
    rw [←h.cl.exact]; exact he.L
  · change Fits u v (s.trial g).lo (Z F)
    rw [←h.prep.lo_eq]; exact he.lo

def Models.turn (c : Models g) (i : Bool) := if i then c.A else c.B
def Models.limit (c : Models g) (i : Bool) := if i then c.lo else c.hi
def Models.dist (c : Models g) (i : Bool) := c.limit i-c.turn i
def Models.curve (c : Models g) (i : Bool) := cBlend (c.turn i) (c.limit i) (cSigma g*cSigma g)

variable {p : Frame} {c : Models g} {i : Bool}

theorem Match.turn (h : Match u v c p) (i : Bool) : Fits u v (c.turn i) (p.turn i) := by
  cases i
  · exact h.B
  · exact h.A

theorem Match.limit (h : Match u v c p) (i : Bool) : Fits u v (c.limit i) (p.limit i) := by
  cases i
  · exact h.hi
  · exact h.lo

theorem Match.dist (h : Match u v c p) (i : Bool) : Fits u v (c.dist i) (p.dist i) :=
  (h.limit i).sub (h.turn i)

theorem Match.curve (h : Match u v c p) (i : Bool) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (c.curve i) (p.curve i v) :=
  fBlend hu hv (h.turn i) (h.limit i) (fSigma.sq hu hv)

theorem power_transfer {x y z : ℝ} (h₁ : |x-y| ≤ dy (s.d+36)) (h₂ : |y-z| ≤ 5000000*dy (s.d+25)) :
    |x-z| ≤ dy s.d := by
  have he := dy_shift s.d 25
  have hh := dy_anti (show s.d+25 ≤ s.d+36 by omega)
  linarith only [abs_sub_le x y z,h₁,h₂,he,hh,dy_pos (s.d+25)]

end Lower77.Box
