import Quartic77.Full.FOMajor
import Quartic77.Full.FORealPanel

/-! # Bounds between integer sample levels from divided differences -/
namespace Full77.Level
open Set
noncomputable section
set_option autoImplicit false
variable {f : ℝ → ℝ} {M E x : ℝ}

private theorem forward (j k : ℕ) (hjk : j < k) {f g : ℝ → ℝ}
    (hg : ∀ y, f y = f j+(y-j)*g y) (hj : |f j| ≤ E) (hk : |f k| ≤ E) :
    |g k| ≤ 2*E := by
  have hh : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
  have hl := mul_le_mul_of_nonneg_right (show 1 ≤ (k:ℝ)-j by linarith only [hh]) (abs_nonneg (g k))
  rw [one_mul,←abs_of_nonneg (show 0 ≤ (k:ℝ)-j by linarith only [hh]),←abs_mul,
    show ((k:ℝ)-j)*g k = f k-f j by linarith only [hg k]] at hl
  linarith only [hl,abs_sub (f k) (f j),hj,hk]

private theorem backward {j : ℕ} {g : ℝ → ℝ} {v : ℝ}
    (hj : j ≤ 24) (hx : |x| ≤ 1) (hh : ∀ y, f y = f j+(y-j)*g y)
    (hv : HasDerivAt g v x) :
    ∃ y, HasDerivAt f y x ∧ |f x|+|y| ≤ |f j|+26*(|g x|+|v|) := by
  have ht : |x-(j:ℝ)| ≤ 25 := by
    have hi : (j:ℝ) ≤ 24 := by exact_mod_cast hj
    rw [abs_le]
    constructor <;> linarith only [hi,(abs_le.mp hx).1,(abs_le.mp hx).2,Nat.cast_nonneg (α:=ℝ) j]
  have hd := ((((hasDerivAt_id' x).sub_const (j:ℝ)).mul hv).const_add (f j))
  refine ⟨_,hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hh),?_⟩
  change |f x|+|1*g x+(x-j)*v| ≤ _
  rw [hh x,one_mul]
  have hl (w : ℝ) : |(x-j)*w| ≤ 25*|w| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  linarith only [hl (g x),hl v,abs_nonneg v,abs_add_le (f j) ((x-j)*g x),abs_add_le (g x) ((x-j)*v)]

/-- Each forward difference amplifies the node error by at most two.
Its weighted coefficient norm decreases by a factor of at least R/2. -/
theorem Major.interp (h : Major f M) (hx : |x| ≤ 1) (he : 0 ≤ E)
    (i n : ℕ) (hn : i+n ≤ 24) (hv : ∀ k : ℕ, i ≤ k → k < i+n → |f k| ≤ E) :
    ∃ y, HasDerivAt f y x ∧ |f x|+|y| ≤ 53^n*E+(52/R)^n*M := by
  induction n generalizing f M E i with
  | zero =>
    obtain ⟨v,hd,hs⟩ := h.has hx
    exact ⟨v,hd,by simpa only [pow_zero,one_mul] using hs.trans (le_add_of_nonneg_left he)⟩
  | succ n ih =>
    have hi : |(i:ℝ)| ≤ 26 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show i ≤ 26 by omega)
    obtain ⟨g,hg,hd⟩ := h.diff hi
    have h0 := hv i le_rfl (by omega)
    have hk (k : ℕ) (hl : i+1 ≤ k) (hu : k < (i+1)+n) : |g k| ≤ 2*E :=
      forward i k (by omega) hd h0 (hv k (by omega) (by omega))
    obtain ⟨y,hy,ht⟩ := ih hg (mul_nonneg (by norm_num) he) (i+1) (by omega) hk
    obtain ⟨v,hv',hs⟩ := backward (by omega : i ≤ 24) hx hd hy
    refine ⟨v,hv',?_⟩
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 53 by norm_num) (n:=n)) he
    rw [pow_succ,pow_succ]
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [hs,ht,h0,hh]

set_option exponentiation.threshold 1000 in
theorem Major.verify (h : Major f M) (hm : M ≤ 10^50)
    (hv : ∀ k : ℕ, k < 24 → |f k| ≤ 1/10^610) (hx : |x| ≤ 1) :
    CertReal.Size CertReal.tol f x := by
  obtain ⟨y,hd,hs⟩ := (h.mono hm).interp hx (by positivity : (0:ℝ) ≤ 1/10^610)
    0 24 le_rfl (fun k _ hk => hv k hk)
  have he : (53:ℝ)^24*(1/10^610)+(52/R)^24*10^50 ≤ CertReal.tol := by
    norm_num [R,CertReal.tol]
  rw [←hd.deriv] at hs
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hs.trans he),
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hs.trans he)⟩

#print axioms Major.verify
end
end Full77.Level
