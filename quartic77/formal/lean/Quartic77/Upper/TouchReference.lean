import Quartic77.Upper.TouchSmall
import Quartic77.Upper.Full.Invert

/-! One-sided sensitivity of the logarithm at a taller reference oval. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic77.Upper.Clear (dec dec_pos dec_le dec_add small)
open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
open Full77.Upper
def ref := dec 3900
theorem rp : 0 < ref := dec_pos _
theorem inBand {n : ℕ} {h : ℝ} (hn : 7 < n) (hh : |h| ≤ dec n) : h ∈ band := by
  have h₁ := abs_lt.mp (hh.trans_lt (dd hn))
  rw [dec,one_div_pow] at h₁
  exact h₁
theorem rb : ref ∈ band := inBand (n:=3900) (by decide) (abs_of_pos rp).le
theorem refL (t : ℝ) : ref ≤ L t ref := by
  have ha := (Full77.Upper.sides ang_good t rb rp).1
  exact (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans ha
theorem refZ (t : ℝ) : |Z t ref| ≤ 10^140 := by
  have hl := (Quartic77.Upper.Clear.logdec 3900).trans (Real.log_le_log rp (refL t))
  norm_num only [Nat.cast_ofNat] at hl
  have hu := Real.log_le_sub_one_of_pos (rp.trans_le (refL t))
  have hv : |Real.log (L t ref)| ≤ 10^6 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hu,(abs_le.mp (Bound.bL t rb rb).fst).2]
  rw [Z_eq]
  exact (hv ⊕ᵦ (Bound.smoothZ t rb rb).fst).trans (by norm_num)

theorem lg {u v : ℝ} (hu : dec 2401 ≤ u) (hv : dec 2401 ≤ v)
    (hd : |u-v| ≤ dec 3890) : |Real.log u-Real.log v| ≤ dec 1100 := by
  have ha (a b' : ℝ) (h₁ : dec 2401 ≤ a) (h₂ : dec 2401 ≤ b')
      (h₃ : a-b' ≤ dec 3890) : Real.log a-Real.log b' ≤ dec 1100 := by
    have p₁ := (dec_pos _).trans_le h₁
    have p₂ := (dec_pos _).trans_le h₂
    rw [←Real.log_div p₁.ne' p₂.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p₁ p₂)).trans ?_
    rw [←div_self p₂.ne',←sub_div,div_le_iff₀ p₂]
    refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (dec_pos _).le))
    rw [←dec_add];exact dec_le (by decide)
  have h₁ := ha u v hu hv (abs_le.mp hd).2
  have h₂ := ha v u hv hu (by linarith only [(abs_le.mp hd).1])
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

variable {h : ℝ} (hv : |h| ≤ dec 3999)
include hv
theorem taller : h < ref := (le_abs_self h).trans_lt (hv.trans_lt (dd (by decide)))
theorem shift_size : |h-ref| ≤ dec 3899 := by
  have hd := (abs_sub h ref).trans (add_le_add (hv.trans (dec_le (by decide : 3900 ≤ 3999))) (abs_of_pos rp).le)
  exact hd.trans (by unfold ref; linarith only [two_dec (by decide : 3899+1 ≤ 3900)])

theorem smooth_gap {n : ℕ} {u v' : ℝ} (hn : n ≤ 200) (hu : Duo |h-ref| n u v') :
    |u-v'| ≤ dec 3600 :=
  hu.sub.trans ((mul_le_mul_of_nonneg_left (shift_size hv) (by positivity)).trans (small (by omega)))

variable (t : ℝ) (hh : h ∈ band)
include hh

theorem closer (hl : L t h ≤ dec 2400) : L t h ≤ L t ref := by
  have a : y t h + d ≤ 1/100 := hl.trans (cent (by decide))
  have hn : ang.y t h < 0 := by
    change y t h < 0
    linarith only [a,d_bounds.1]
  rw [ang_y] at hn
  have hw := neg_of_mul_neg_right hn (ang_good.lam_pos t hh).le
  have hj : ang.lam t ref ≤ ang.lam t h := by
    by_contra! hp
    have hq : 0 < Chart.Q (ang.lam t ref*bx t) (ang.lam t ref*byRay t) := by
      rw [proj_Q,←ang.Q_eq];exact ang_good.Q_pos t rb
    have hk : 0 < Chart.K (ang.lam t ref*bx t) (ang.lam t ref*byRay t) := by
      rw [proj_K,←ang.K_eq];exact ang_good.K_pos t rb
    have hf := height_decreasing t (ang_good.lam_pos t hh).le hp hq hk
    rw [height_ray rb,height_ray hh] at hf
    exact hf.not_ge (taller hv).le
  change ang.y t h+d ≤ ang.y t ref+d
  rw [ang_y,ang_y]
  exact add_le_add_left (mul_le_mul_of_nonpos_right hj hw.le) d

theorem Zcloser (hl : 0 < L t h) (hu : L t h ≤ dec 2400) :
    Z t h-Z t ref ≤ dec 1000 := by
  have hl' := Real.log_le_log hl (closer hv t hh hu)
  have hs := smooth_gap hv (by decide : 133 ≤ 200) (Bound.smoothZ t hh rb)
  rw [Z_eq,Z_eq]
  linarith only [hl',(abs_le.mp hs).2,dec_le (by decide : 1000 ≤ 3600)]

theorem Zfar (hl : dec 2400 ≤ L t h) : |Z t h-Z t ref| ≤ dec 1000 := by
  have hd : |L t h-L t ref| ≤ dec 3890 := (Bound.bL t hh rb).sub.trans
    ((mul_le_mul_of_nonneg_left (shift_size hv) (by positivity)).trans (small (by decide)))
  have he : dec 2401 ≤ L t h := (dec_le (by decide)).trans hl
  have hf : dec 2401 ≤ L t ref := by
    linarith only [hl,(abs_le.mp hd).2,dec_le (by decide : 2401 ≤ 3890),two_dec (by decide : 2400+1 ≤ 2401)]
  have hg := lg he hf hd
  have hs := (smooth_gap hv (by decide : 133 ≤ 200) (Bound.smoothZ t hh rb)).trans (dec_le (by decide : 1100 ≤ 3600))
  rw [Z_eq,Z_eq,show ∀ a b' c' d' : ℝ, a+b'-(c'+d')=(a-c')+(b'-d') by intros;ring]
  exact (hg ⊕ᵦ hs).trans (by linarith only [two_dec (by decide : 1000+1 ≤ 1100)])

end
end Full77.Touch
