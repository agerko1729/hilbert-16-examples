import Quartic75.Medium.LNAngularCtrl

namespace Mid75
open Real
noncomputable section

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- The arguments are univariate functions of radius at a fixed angle.
Both sides of the wall use the same algebra in this chart. -/
structure Pieces where
  Y : FN₁
  J : FN₁
  Bx : FN₁
  Bt : FN₁
  P₀ : FN₁
  V₀ : FN₁

namespace Pieces
def C (f : Pieces) (b : Bool) (r : ℝ) :=
  (f.Bt b r + 1)*f.J b r - (3*(f.Y b r)^2+et b)
def ar (f : Pieces) (s : ℝ) (b : Bool) (r : ℝ) :=
  f.Bx b r * sin s + f.C b r * cos s
def az (f : Pieces) (s : ℝ) (b : Bool) (r : ℝ) :=
  f.Bx b r * (r*cos s) + f.C b r * (-r*sin s)
def pr (f : Pieces) (s : ℝ) (b : Bool) (r : ℝ) :=
  f.P₀ b r * sin s + f.V₀ b r * f.J b r * cos s
def wz (f : Pieces) (s : ℝ) (b : Bool) (r : ℝ) :=
  f.P₀ b r * r * cos s - f.V₀ b r * f.J b r * r * sin s

structure Good (f : Pieces) (x y : ℝ) : Prop where
  id : Twin fine (10^2) (fun _ r => r) x y
  Y : Twin fine (10^2) f.Y x y
  J : Twin fine (10^4) f.J x y
  Bx : Twin fine (10^125) f.Bx x y
  Bt : Twin fine (10^125) f.Bt x y
  P₀ : Twin fine (10^125) f.P₀ x y
  V₀ : Twin fine (10^125) f.V₀ x y

variable {f : Pieces} {x y s : ℝ}

theorem rate_bound {q : Bool → ℝ} (hq : Ctrl (fun b _ _ => q b) tiny) :
    Twin fine (10^0) (fun b _ => q b) x y := by
  have ht : tile 0 0 := by norm_num [tile]
  have h : PairBound tiny tiny (q true) (q false) := by
    simpa only [sub_self, abs_zero, add_zero] using hq.val.pair true false ht ht
  apply Twin.constant fine_nonneg
  exact (h.enlarge (show tiny ≤ fine by unfold fine; linarith only [tiny_pos])).mono
    fine_nonneg (tiny_small.trans (by norm_num))

private lemma hsin : Twin fine (10^0) (fun _ _ => sin s) x y :=
  Twin.const fine_nonneg (by rw [pow_zero]; exact abs_sin_le_one _)
private lemma hcos : Twin fine (10^0) (fun _ _ => cos s) x y :=
  Twin.const fine_nonneg (by rw [pow_zero]; exact abs_cos_le_one _)

theorem Good.C (h : Good f x y) : Twin fine (10^132) f.C x y := by
  have h1 : Twin fine (10^0) (fun _ _ => (1:ℝ)) x y := Twin.const fine_nonneg (by norm_num)
  have h3 : Twin fine (10^1) (fun _ _ => (3:ℝ)) x y := Twin.const fine_nonneg (by norm_num)
  have hY : Twin fine (10^5) (fun b r => (f.Y b r)^2) x y := by
    simp only [pow_two]
    exact h.Y.gmul h.Y
  have he : Twin fine (10^0) (fun b _ => et b) x y := rate_bound Ctrl.et
  exact ((h.Bt.gadd h1).gmul h.J).gsub ((h3.gmul hY).gadd he)

theorem Good.ar (h : Good f x y) (s : ℝ) : Twin fine (10^140) (f.ar s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact ((h.Bx.gmul S).gadd (h.C.gmul K)).mono fine_nonneg (by norm_num)

theorem Good.az (h : Good f x y) (s : ℝ) : Twin fine (10^140) (f.az s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact ((h.Bx.gmul (h.id.gmul K)).gadd (h.C.gmul (h.id.neg.gmul S))).mono fine_nonneg (by norm_num)

theorem Good.pr (h : Good f x y) (s : ℝ) : Twin fine (10^140) (f.pr s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact ((h.P₀.gmul S).gadd ((h.V₀.gmul h.J).gmul K)).mono fine_nonneg (by norm_num)

theorem Good.wz (h : Good f x y) (s : ℝ) : Twin fine (10^140) (f.wz s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact (((h.P₀.gmul h.id).gmul K).gsub (((h.V₀.gmul h.J).gmul h.id).gmul S)).mono fine_nonneg (by norm_num)

end Pieces
end
end Mid75
