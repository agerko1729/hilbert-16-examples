import Quartic77.Full.FOInterp

/-! Value bounds from the twenty-four arithmetic probes on a longer
nonnegative level interval. -/
namespace Full77.Upper
open Level Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 1000
variable {f : ℝ → ℝ} {M E x z w : ℝ}

def bridge := Icc (1:ℝ) (10^10)
def slack (w : ℝ) := w^12/10^462

private theorem forward (j k : ℕ) (hjk : j < k) {f g : ℝ → ℝ}
    (hg : ∀ y, f y = f j+(y-j)*g y) (hj : |f j| ≤ E) (hk : |f k| ≤ E) :
    |g k| ≤ 2*E := by
  have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
  have hl := mul_le_mul_of_nonneg_right (show 1 ≤ (k:ℝ)-j by linarith only [hh]) (abs_nonneg (g k))
  rw [one_mul,←abs_of_nonneg (show 0 ≤ (k:ℝ)-j by linarith only [hh]),←abs_mul,
    show ((k:ℝ)-j)*g k = f k-f j by linarith only [hg k]] at hl
  linarith only [hl,abs_sub (f k) (f j),hj,hk]


private theorem extrap (h : Major f M) (hx : 0 ≤ x) (hxu : x ≤ z) (hz : 24 ≤ z)
    (hxR : x ≤ R) (he : 0 ≤ E)
    (i n : ℕ) (hn : i+n ≤ 24) (hv : ∀ k : ℕ, i ≤ k → k < i+n → |f k| ≤ E) :
    |f x| ≤ (3*z)^n*E+(2*z/R)^n*M := by
  induction n generalizing f M E i with
  | zero =>
    have h' := h.size (by rw [abs_of_nonneg hx]; exact hxR)
    simpa only [pow_zero,one_mul] using h'.trans (le_add_of_nonneg_left he)
  | succ n ih =>
    have hi : (i:ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
    have hp := Nat.cast_nonneg (α:=ℝ) i
    obtain ⟨g,hg,hd⟩ := h.diff (show |(i:ℝ)| ≤ 26 by rw [abs_of_nonneg hp]; linarith)
    have h0 := hv i le_rfl (by omega)
    have hk (k : ℕ) (hl : i+1 ≤ k) (hu : k < (i+1)+n) : |g k| ≤ 2*E :=
      forward i k (by omega) hd h0 (hv k (by omega) (by omega))
    have ht := ih hg (mul_nonneg (by norm_num) he) (i+1) (by omega) hk
    have harg : |x-(i:ℝ)| ≤ z := abs_le.mpr ⟨by linarith only [hz,hi,hx],by linarith only [hxu,hp]⟩
    have hz₁ : 1 ≤ z := by linarith only [hz]
    have hz₂ : 1 ≤ 3*z := by linarith only [hz]
    have hsmall : E ≤ z*(3*z)^n*E := le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le hz₁ (one_le_pow₀ hz₂))
    rw [hd x]
    calc
      _ ≤ |f i|+|x-(i:ℝ)| * |g x| := by rw [←abs_mul];exact abs_add_le _ _
      _ ≤ z*(3*z)^n*E+z*((3*z)^n*(2*E)+(2*z/R)^n*((2/R)*M)) :=
        add_le_add (h0.trans hsmall) (mul_le_mul harg ht (abs_nonneg _) (by linarith only [hz]))
      _ = _ := by rw [pow_succ,pow_succ];ring

theorem extend (h : Major f (10^50)) (hw : w∈bridge) (hx : x∈Icc (0:ℝ) w)
    (hv : ∀ k : ℕ, k < 24 → |f k| ≤ 1/10^610) :
    |f x| ≤ slack w/10^11 := by
  let z := 10^5*Real.sqrt w
  have hs : 1 ≤ Real.sqrt w := Real.one_le_sqrt.mpr hw.1
  have hp : 0 ≤ w := zero_le_one.trans hw.1
  have he := Real.sq_sqrt hp
  have h₁ : 24 ≤ z := by unfold z;linarith only [hs]
  have h₂ : w ≤ z := by
    have hu : Real.sqrt w ≤ 10^5 := by nlinarith only [hw.2,he]
    unfold z
    nlinarith only [he,mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg w)]
  have h₃ : x ≤ R := hx.2.trans (hw.2.trans (by norm_num [R]))
  have ht := extrap h hx.1 (hx.2.trans h₂) h₁ h₃ (E:=1/10^610) (by positivity) 0 24
    le_rfl (fun k _ hk => hv k hk)
  have hz : z^24 = (10^5)^24*w^12 := by
    rw [show z=10^5*Real.sqrt w from rfl,mul_pow,show (Real.sqrt w)^24=((Real.sqrt w)^2)^12 by ring,he]
  rw [mul_pow 3 z,div_pow,mul_pow 2 z,hz,R] at ht
  unfold slack
  linarith only [ht,pow_nonneg hp 12]

theorem slack_bounds (hw : w∈bridge) : 1/10^462 ≤ slack w ∧ slack w ≤ 1/10^342 := by
  have h₁ := one_le_pow₀ hw.1 (n:=12)
  have h₂ := pow_le_pow_left₀ (zero_le_one.trans hw.1) hw.2 12
  unfold slack
  constructor <;> linarith only [h₁,h₂]

end
end Full77.Upper
