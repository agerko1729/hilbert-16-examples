import Quartic77.Full.FOPackBound

/-! # Detecting the effective degree from the size of an integer encoding -/
namespace Full77.Pack
open MidChord.Poly
set_option autoImplicit false

private lemma map_zero (p : P) : rounded 0 p = p := by
  have he : digit 0 = id := by ext c; simp [digit,unit]
  simp [rounded,he]

private lemma ev_zero_wt (p : P) (hp : wt p = 0) (t : ℝ) : ev p t = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have h₁ := abs_nonneg c
    have h₂ := wt_nn p
    rw [wt_cons] at hp
    rw [ev,abs_eq_zero.mp (show |c| = 0 by omega),ih (by omega)]
    norm_num

/-- Peeling off a small signed digit retains the factor of two in the bound. -/
private theorem peel {a b c z : ℤ} (hb : 0 < b) (hc : 2*|c| < b)
    (hz : 2*|c + b*z| ≤ a*b) : 2*|z| ≤ a := by
  have hx : b*|z| ≤ |c+b*z| + |c| := by
    rw [← abs_of_pos hb,← abs_mul,abs_of_pos hb]
    simpa only [add_sub_cancel_left] using abs_sub (c+b*z) c
  by_contra! hh
  have hp := mul_le_mul_of_nonneg_left (show a+1 ≤ 2*|z| by omega) hb.le
  linarith only [hp,hx,hz,hc]

theorem trim (b k : ℕ) (p : P) (hp : 4*wt p < unit b)
    (hz : 2*|atZ p (unit b)| ≤ unit (b*k)) :
    (∀ t, ev (p.take k) t = ev p t) ∧ wt (p.take k) = wt p ∧
      atZ (p.take k) (unit b) = atZ p (unit b) := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.mul_zero,show unit 0 = 1 by decide] at hz
    have hc : atZ p (unit b) = 0 :=
      abs_eq_zero.mp (by have := abs_nonneg (atZ p (unit b)); omega)
    have ht := wt_nn p
    have he := code_zero_bound b 0 p (by omega) (by rw [map_zero,hc])
    have hw : wt p = 0 := by
      rw [show unit 0 / 2 = 0 by decide,mul_zero] at he
      omega
    rw [List.take_zero]
    exact ⟨fun t => (ev_zero_wt p hw t).symm,hw.symm,hc.symm⟩
  | succ k ih =>
    cases p with
    | nil => simp
    | cons c p =>
      rw [wt_cons] at hp
      rw [atZ, Nat.mul_succ,unit_add] at hz
      have ht := wt_nn p
      have hc := abs_nonneg c
      have hu := peel (unit_pos b) (by omega) hz
      obtain ⟨he,hw,ha⟩ := ih p (by omega) hu
      rw [List.take_succ_cons]
      refine ⟨fun t => ?_,?_,?_⟩
      · rw [ev,ev,he]
      · rw [wt_cons,wt_cons,hw]
      · rw [atZ,atZ,ha]

#print axioms trim
end Full77.Pack
