import Quartic77.Macro.PackIntegral
import Quartic77.Macro.PackInv

/-! # Subdividing an interval and enclosing its integral -/
namespace Low77.Packed
open Model MeasureTheory Set
set_option autoImplicit false

def half : Model := literal (S/2) 0
def mid (u v : Model) := ((u+v)*half).localize
def panel (f : Model → Model) (u v : Model) :=
  let h := mid v (-u)
  quad (h*f (mid u v + h*Model.var))

inductive Tree
  | leaf : Tree
  | split : Tree → Tree → Tree
  deriving Inhabited

def Tree.check (f : Model → Model) (u v : Model) : Tree → Box
  | .leaf => panel f u v
  | .split a b =>
    let w := mid u v
    (a.check f u w).add (b.check f w v)

noncomputable section
def Covers (x : Model) (z : ℝ) := ∀ t, |t| ≤ 1 → Fits t x z
def Valid (f : Model → Model) (g : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ s ∈ Icc l r, ContinuousAt g s ∧ ∀ t, |t| ≤ 1 → ∀ a, Fits t a s → Fits t (f a) (g s)

variable {t s x y l r : ℝ} {u v : Model} {f : Model → Model} {g : ℝ → ℝ}

theorem half_fit : Fits t half (1/2) := by
  apply Fits.literal
  have he : (S/2:ℤ)*2 = S := by decide +kernel
  have hd : ((S/2:ℤ):ℝ)*2 = S := by exact_mod_cast he
  rw [Int.cast_zero,abs_nonpos_iff]
  linarith only [hd]

theorem Covers.mid (hx : Covers u x) (hy : Covers v y) :
    Covers (mid u v) ((x+y)/2) := by
  intro t ht
  have h := (((hx t ht).add (hy t ht)).mul half_fit ht).localize
  rwa [mul_one_div] at h

theorem Valid.sub (h : Valid f g l r) (hx : l ≤ x) (hy : y ≤ r) :
    Valid f g x y := fun s hs => h s ⟨hx.trans hs.1,hs.2.trans hy⟩

theorem Valid.int (h : Valid f g l r) (hw : l ≤ r) : IntervalIntegrable g volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hw]
  exact fun s hs => (h s hs).1.continuousWithinAt

theorem panel_fit (h : Valid f g x y) (hw : x ≤ y) (hx : Covers u x) (hy : Covers v y) :
    (panel f u v).Fit (∫ t in x..y, g t) := by
  let a := (x+y)/2
  let b := (y-x)/2
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hw]
  have hu : a+b*(-1) = x := by dsimp [a,b]; ring
  have hv : a+b*1 = y := by dsimp [a,b]; ring
  have hp (t : ℝ) (ht : |t| ≤ 1) : a+b*t ∈ Icc x y := by
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    constructor <;> linarith only [hu,hv,mul_le_mul_of_nonneg_left hl hb,
      mul_le_mul_of_nonneg_left hr hb]
  let w := fun t => b*g (a+b*t)
  have hc : IntervalIntegrable w volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    have hr : ContinuousAt (fun s : ℝ => a+b*s) t := by fun_prop
    have hg := (h _ (hp t (abs_le.mpr ht))).1
    exact (continuousAt_const.mul (hg.comp (f:=fun s : ℝ => a+b*s) hr)).continuousWithinAt
  have he : (∫ t in (-1:ℝ)..1, w t) = ∫ t in x..y, g t := by
    rw [show w = fun t => b*g (a+b*t) from rfl,intervalIntegral.integral_const_mul,←smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul,hu,hv]
  rw [←he,panel]
  apply quad_fit hc
  intro t ht
  have h₁ : Fits t (mid u v) a := hx.mid hy t ht
  have h₂ : Fits t (mid v (-u)) b := hy.mid (fun _ ht => (hx _ ht).neg) t ht
  exact h₂.mul ((h _ (hp t ht)).2 t ht _ (h₁.add (h₂.mul Fits.var ht))) ht

theorem Tree.fit (p : Tree) (h : Valid f g x y) (hw : x ≤ y)
    (hx : Covers u x) (hy : Covers v y) :
    (p.check f u v).Fit (∫ t in x..y, g t) := by
  induction p generalizing x y u v with
  | leaf => exact panel_fit h hw hx hy
  | split a b ha hb =>
    have h₁ : x ≤ (x+y)/2 := by linarith only [hw]
    have h₂ : (x+y)/2 ≤ y := by linarith only [hw]
    have hl := h.sub le_rfl h₂
    have hr := h.sub h₁ le_rfl
    have ht := (ha hl h₁ hx (hx.mid hy)).add (hb hr h₂ (hx.mid hy) hy)
    rwa [intervalIntegral.integral_add_adjacent_intervals (hl.int h₁) (hr.int h₂)] at ht
end
end Low77.Packed
