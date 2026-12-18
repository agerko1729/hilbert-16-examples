import Quartic77.Upper.Exterior.SlopeCoeff
import Quartic77.Upper.Exterior.PackedFast

/-! # Proposed end positions as functions of the left wall contact -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff
open MidChord.Poly (P)
set_option autoImplicit false

structure Shape where
  n : ℕ
  d : ℕ
  rad : ℕ
  out : ℕ
  min : ℕ
  L : P
  R : P
  A : P
  B : P
  Z : P
  Y : P

variable {F u v : ℝ} {g : Grid} {s : Shape} {p : P}

namespace Shape

def singles (p : P) : Poly := p.map (fun j => [j])
def minus (p q : P) := MidChord.Poly.plus p (MidChord.Poly.scale (-1) q)
def grid (s : Shape) : Grid := ⟨206+2*s.n,1⟩
def code (s : Shape) (g : Grid) (p : P) := codeX g s.n p
noncomputable def get (s : Shape) (p : P) (u : ℝ) := valX s.n p u
noncomputable def prop (s : Shape) (u : ℝ) : Frame :=
  ⟨s.get s.L u,s.get s.R u,s.get s.A u,s.get s.B u⟩

def Check (s : Shape) : Prop :=
  let g := s.grid
  s.min ≤ 7 ∧ 10 ≤ s.rad ∧
  Range s.n (singles s.L) (-10000) (-1248) 10000 ∧
  Range s.n (singles s.R) (-12455) (-12310) 100000 ∧
  Range s.n (singles s.A) 1 80 80 ∧
  Range s.n (singles s.A) 10001 (2^24) (10000*2^s.min) ∧
  Range s.n (singles (minus s.Z s.A)) 1 (10^10) (10^10) ∧
  Range s.n (singles (minus s.B s.Y)) 1 (10^10) (10^10) ∧
  (s.code g s.Z - cQ (s.code g s.L)).Small (s.d+78) ∧
  (s.code g s.Y - cQ (s.code g s.R)).Small (s.d+78)
  deriving Decidable

theorem fitExact (s : Shape) (g : Grid) (p : P) (u v : ℝ) :
    Fits u v (s.code g p) (s.get p u) := Fits.codeX _ _ _ _ _

theorem bounds {l r : ℤ} {d : ℕ} (h : Range s.n (singles p) l r d) (hu : |u| ≤ 1) :
    (l:ℝ)/d ≤ s.get p u ∧ s.get p u ≤ (r:ℝ)/d := by
  simpa only [singles,val_X,get] using h.bounds hu (by norm_num : |(0:ℝ)| ≤ 1)

theorem get_minus (s : Shape) (p q : P) (u : ℝ) :
    s.get (minus p q) u = s.get p u-s.get q u := by
  simp only [get,minus,valX,MidChord.Poly.ev_plus,MidChord.Poly.ev_scale,Int.cast_neg,Int.cast_one]
  ring

private theorem power_left {l : ℝ} (hl : l ≤ -1248/10000) : 1/1000 ≤ -K l := by
  have ha : 1 ≤ Quartic77.Fixed.Dyadic.Contact.a := by linarith only [Low77.a_range.1]
  have hr : 1 ≤ Low77.epX true-l := by linarith only [Low77.ep_right.1,hl]
  have hp : 1/1000 ≤ Low77.epX false-l := by linarith only [Low77.ep_left.1,hl]
  rw [Low77.K_split]
  have hh := mul_le_mul ha hp (by norm_num) (zero_le_one.trans ha)
  linarith only [mul_le_mul hh hr (by norm_num) (by linarith only [hh])]

structure Valid (F : ℝ) (s : Shape) (u : ℝ) : Prop where
  u_bound : |u| ≤ 1
  good : Good F
  prep : Prepared F (s.prop u)
  zlow : 1+1/10000 ≤ 2^s.min*(s.prop u).A
  min_le : s.min ≤ 7
  rad_ge : 10 ≤ s.rad
  Zfit : |s.get s.Z u-(s.prop u).lo| ≤ dy (s.d+78)
  Yfit : |s.get s.Y u-(s.prop u).hi| ≤ dy (s.d+78)

theorem Check.valid (h : s.Check) (ht : Good F) (hu : |u| ≤ 1) (heq : s.get s.L u = l F) :
    Valid F s u := by
  obtain ⟨mn,rd,hl,hr,ha,hm,hz,hy,h₁,h₂⟩ := h
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  have iff (p : P) := s.fitExact s.grid p u 0
  have hA := ((iff s.Z).sub (fQ hu hv (iff s.L))).small hu hv h₁
  have hB := ((iff s.Y).sub (fQ hu hv (iff s.R))).small hu hv h₂
  have eps : dy (s.d+78) ≤ 1/10^10 :=
    (dy_anti (show 78 ≤ s.d+78 by omega)).trans (by norm_num [dy])
  have hL := (bounds hl hu).2
  have hR := bounds hr hu
  have hP := (bounds ha hu).1
  have hZ := (bounds hz hu).1
  have hY := (bounds hy hu).1
  have hM := (bounds hm hu).1
  rw [get_minus] at hZ hY
  simp only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul] at hL hR hP hZ hY hM
  have pp : Prepared F (s.prop u) := by
    refine ⟨heq,hL,⟨hR.1,?_⟩,hP,?_,?_,power_left hL⟩
    · change s.get s.R u ≤ _; linarith only [hR.2]
    · change s.get s.A u ≤ Q (s.get s.L u)
      linarith only [hZ,(abs_le.mp (hA.trans eps)).2]
    · change Q (s.get s.R u) ≤ s.get s.B u
      linarith only [hY,(abs_le.mp (hB.trans eps)).1]
  refine ⟨hu,ht,pp,?_,mn,rd,hA,hB⟩
  change _ ≤ 2^s.min*s.get s.A u
  rw [div_le_iff₀ (by positivity)] at hM
  linarith only [hM]

end Shape
end Lower77.Box
