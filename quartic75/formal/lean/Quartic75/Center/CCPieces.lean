import Quartic75.Center.CCAngular

namespace Center75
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
  id : Twin fine (G^1) (fun _ r => r) x y
  Y : Twin fine (G^1) f.Y x y
  J : Twin fine (G^1) f.J x y
  Bx : Twin fine (G^19) f.Bx x y
  Bt : Twin fine (G^19) f.Bt x y
  P₀ : Twin fine (G^19) f.P₀ x y
  V₀ : Twin fine (G^19) f.V₀ x y

variable {f : Pieces} {x y s : ℝ}

theorem rate_bound {q : Bool → ℝ} (hq : Ctrl false (fun b _ _ => q b) tiny) :
    Twin fine (G^0) (fun b _ => q b) x y := by
  have ht : tile false 0 0 := tile_zero false
  have h : PairBound tiny tiny (q true) (q false) := by
    simpa only [sub_self, abs_zero, add_zero] using hq.val.pair true false ht ht
  apply Cap75.Twin.constant fine_nonneg
  exact (h.enlarge tiny_fine).mono
    fine_nonneg (tiny_small.trans (by norm_num))

private lemma hsin : Twin fine (G^0) (fun _ _ => sin s) x y :=
  Cap75.Twin.const fine_nonneg (by rw [pow_zero]; exact abs_sin_le_one _)
private lemma hcos : Twin fine (G^0) (fun _ _ => cos s) x y :=
  Cap75.Twin.const fine_nonneg (by rw [pow_zero]; exact abs_cos_le_one _)

theorem Good.C (h : Good f x y) : Twin fine (G^23) f.C x y := by
  have h1 : Twin fine (G^0) (fun _ _ => (1:ℝ)) x y := Cap75.Twin.const fine_nonneg (by norm_num)
  have h3 : Twin fine (G^1) (fun _ _ => (3:ℝ)) x y := Cap75.Twin.const fine_nonneg (by
    rw [pow_one]; exact le_trans (by norm_num) G_ten)
  have hY : Twin fine (G^3) (fun b r => (f.Y b r)^2) x y := by
    simp only [pow_two]
    exact h.Y.bigmul h.Y
  have he : Twin fine (G^0) (fun b _ => et b) x y := rate_bound Ctrl.et
  exact ((h.Bt.bigadd h1).bigmul h.J).bigsub ((h3.bigmul hY).bigadd he)

theorem Good.ar (h : Good f x y) (s : ℝ) : Twin fine (G^27) (f.ar s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact ((h.Bx.bigmul S).bigadd (h.C.bigmul K)).mono fine_nonneg (G_mono (by decide))

theorem Good.az (h : Good f x y) (s : ℝ) : Twin fine (G^27) (f.az s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact ((h.Bx.bigmul (h.id.bigmul K)).bigadd (h.C.bigmul (h.id.neg.bigmul S))).mono fine_nonneg (G_mono (by decide))

theorem Good.pr (h : Good f x y) (s : ℝ) : Twin fine (G^27) (f.pr s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact ((h.P₀.bigmul S).bigadd ((h.V₀.bigmul h.J).bigmul K)).mono fine_nonneg (G_mono (by decide))

theorem Good.wz (h : Good f x y) (s : ℝ) : Twin fine (G^27) (f.wz s) x y := by
  have S := hsin (x := x) (y := y) (s := s)
  have K := hcos (x := x) (y := y) (s := s)
  exact (((h.P₀.bigmul h.id).bigmul K).bigsub (((h.V₀.bigmul h.J).bigmul h.id).bigmul S)).mono fine_nonneg (G_mono (by decide))

end Pieces
end
end Center75
