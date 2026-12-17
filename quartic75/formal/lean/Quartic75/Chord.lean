import Quartic75.ChordSigns
import Quartic75.LateSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.EquivFin

/-!
# Twenty-four interior zeros from the short chords

The upper test V takes the logarithmic energy as argument. The lower
test is its negative. T is the tangency level and t the scale a_*.
The larger five windows use MVT. The smaller seven use the scaled
Taylor polynomial and its differentiated series. The analytic estimates
on the two tests and the comparison with the returns are hypotheses.
-/

noncomputable section
namespace Quartic75.Chord
open Set Quartic75.ChordSigns

set_option exponentiation.threshold 512

abbrev Window := Fin 5 ⊕ Fin 7

def family (f : Fin 2) : Fin 6 := Fin.castLE (by decide) f

def side (f : Fin 2) : ℝ := if f.val = 0 then -1 else 1

def low (t : ℝ) : Window → ℝ
  | .inl i => left i
  | .inr i => t * lower i

def high (t : ℝ) : Window → ℝ
  | .inl i => right i
  | .inr i => t * upper i

def rising : Window → ℝ
  | .inl i => if i.val % 2 = 0 then -1 else 1
  | .inr i => sign (positive i)

def energy (T v : ℝ) : ℝ := T - v^2

def G (V : ℝ → ℝ) (T v : ℝ) : ℝ := V (energy T v)

def limit (V : ℝ → ℝ) (f : Fin 2) (F : ℝ) : ℝ := side f * V F

def band (T t : ℝ) : Set (Fin 6 × ℝ) :=
  {p | ∃ (f : Fin 2) (i : Window) (v : ℝ),
    v ∈ Ioo (low t i) (high t i) ∧ p = (family f, energy T v)}

theorem abs_side (f : Fin 2) : |side f| = 1 := by
  unfold side
  split <;> simp

theorem abs_rising (i : Window) : |rising i| = 1 := by
  cases i with
  | inl i => simp only [rising]; split <;> simp
  | inr i => simp only [rising,sign]; split <;> norm_num

theorem shape {t : ℝ} (ht : 0 < t) (ht' : t < 3/10^22) (i : Window) :
    0 < low t i ∧ low t i < high t i ∧ high t i < 95/1000 := by
  cases i with
  | inl i =>
    obtain ⟨hl,hr,hw⟩ := large_coordinates i
    simp only [low,high]
    exact ⟨by linarith, by linarith, hr⟩
  | inr i =>
    obtain ⟨hl,hw,hr⟩ := coordinates i
    simp only [low,high]
    exact ⟨mul_pos ht (by linarith), mul_lt_mul_of_pos_left hw ht,
      (mul_lt_mul_of_pos_left hr ht).trans (by linarith)⟩

theorem unique_window {t : ℝ} (ht : 0 < t) (ht' : t < 3/10^22)
    {i j : Window} {v : ℝ}
    (hi : v ∈ Ioo (low t i) (high t i)) (hj : v ∈ Ioo (low t j) (high t j)) :
    i = j := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [low,high] at hi hj
  · rcases lt_trichotomy i j with h | h | h
    · exact (not_lt_of_ge (hi.1.trans hj.2).le (large_separation h)).elim
    · rw [h]
    · exact (not_lt_of_ge (hj.1.trans hi.2).le (large_separation h)).elim
  · exact (not_lt_of_ge (hi.1.trans hj.2).le (mixed_separation ht ht' i j)).elim
  · exact (not_lt_of_ge (hj.1.trans hi.2).le (mixed_separation ht ht' j i)).elim
  · rcases lt_trichotomy i j with h | h | h
    · exact (not_lt_of_ge (hi.1.trans hj.2).le (small_separation ht h)).elim
    · rw [h]
    · exact (not_lt_of_ge (hj.1.trans hi.2).le (small_separation ht h)).elim

theorem energy_decreasing {T u v : ℝ} (hu : 0 < u) (huv : u < v) :
    energy T v < energy T u := by
  unfold energy
  nlinarith

theorem energy_deriv (T v : ℝ) : HasDerivAt (energy T) (-(2*v)) v := by
  simpa [energy] using (hasDerivAt_pow 2 v).const_sub T

theorem slope_formula {V : ℝ → ℝ} {T v : ℝ} (hv : 0 < v)
    (h : DifferentiableAt ℝ V (energy T v)) :
    |deriv (G V T) v| / (2*v) = |deriv V (energy T v)| := by
  have hd : deriv (G V T) v = deriv V (energy T v)*(-(2*v)) :=
    (h.hasDerivAt.comp v (energy_deriv T v)).deriv
  have hp : 0 < 2*v := by positivity
  rw [hd, abs_mul, abs_neg, abs_of_pos hp, mul_div_cancel_right₀ _ hp.ne']

/-- The finite return comparison is for the derivative in F.
The scaled Taylor tail is for the derivative in v. -/
structure Bounds (m C T t δ : ℝ) (D : Fin 6 → ℝ → ℝ)
    (V : ℝ → ℝ) (d : Fin 8 → ℝ) : Prop where
  mpos : 0 < m
  start : 3 < m * energy T (95/1000) + C
  tpos : 0 < t
  tsmall : t < 3/10^22
  small : δ < 1/10^394
  coefficients : encloses d
  tail : ∀ u ∈ Ioo (1/20) 6, |10^386*G V T (t*u)/u^3 - test d false u| ≤ 1/10^17
  slopeTail : ∀ u ∈ Ioo (1/20) 6,
    |10^386*t*deriv (G V T) (t*u)/u^2 - test d true u| ≤ 1/10^17
  leftValue : ∀ i, rising (.inl i) * G V T (left i) < -(1/10^165)
  rightValue : ∀ i, 1/10^165 < rising (.inl i) * G V T (right i)
  diff2 : ∀ i v, v ∈ Icc (left i) (right i) → DifferentiableAt ℝ (deriv (G V T)) v
  curvature : ∀ i v, v ∈ Icc (left i) (right i) → |deriv (deriv (G V T)) v| ≤ 2*10^22
  diffV : ∀ i v, v ∈ Icc (low t i) (high t i) → DifferentiableAt ℝ V (energy T v)
  diffD : ∀ f i v, v ∈ Icc (low t i) (high t i) →
    DifferentiableAt ℝ (D (family f)) (energy T v)
  valueError : ∀ f i v, v ∈ Icc (low t i) (high t i) →
    |Exterior.error (D (family f)) (limit V f) (energy T v)| ≤ δ
  slopeError : ∀ f i v, v ∈ Icc (low t i) (high t i) →
    |deriv (Exterior.error (D (family f)) (limit V f)) (energy T v)| ≤ δ

variable {m C T t δ : ℝ} {D : Fin 6 → ℝ → ℝ} {V : ℝ → ℝ} {d : Fin 8 → ℝ}

theorem margins (h : Bounds m C T t δ D V d) (i : Window) :
    rising i * G V T (low t i) < -(1/10^394) ∧
    1/10^394 < rising i * G V T (high t i) ∧
    ∀ v ∈ Icc (low t i) (high t i), 1/10^345 < |deriv V (energy T v)| := by
  have hi := shape h.tpos h.tsmall i
  cases i with
  | inl j =>
    simp only [low, high] at hi ⊢
    have hl := h.leftValue j
    have hr := h.rightValue j
    refine ⟨by linarith only [hl], by linarith only [hr], ?_⟩
    have diff (v : ℝ) (hv : v ∈ Icc (left j) (right j)) : DifferentiableAt ℝ (G V T) v :=
      (h.diffV (.inl j) v hv).comp v (energy_deriv T v).differentiableAt
    have gap : 2/10^165 < |G V T (right j) - G V T (left j)| := calc
      _ < rising (.inl j) * (G V T (right j) - G V T (left j)) := by
        rw [mul_sub]
        linarith only [hl,hr]
      _ ≤ _ := by
        simpa only [abs_mul,abs_rising,one_mul] using
          le_abs_self (rising (.inl j) * (G V T (right j) - G V T (left j)))
    intro v hv
    have hs := secant_slope hi.1 (by linarith only [hi.2.2]) (large_coordinates j).2.2 gap
      (fun w hw => (diff w hw).continuousAt.continuousWithinAt)
      (fun w hw => (diff w ⟨hw.1.le,hw.2.le⟩).differentiableWithinAt)
      (h.diff2 j) (h.curvature j) hv
    rw [slope_formula (hi.1.trans_le hv.1) (h.diffV (.inl j) v hv)] at hs
    exact lt_trans (by norm_num) hs
  | inr j =>
    obtain ⟨hl,hr,hs⟩ := small_margins h.tpos h.tsmall h.coefficients h.tail h.slopeTail j
    refine ⟨hl,hr,?_⟩
    intro v hv
    have hvp := hi.1.trans_le hv.1
    have hu : v/t ∈ Icc (lower j) (upper j) := by
      simp only [low,high] at hv
      constructor
      · exact (le_div_iff₀ h.tpos).2 (by rw [mul_comm]; exact hv.1)
      · exact (div_le_iff₀ h.tpos).2 (by rw [mul_comm]; exact hv.2)
    have hd := hs (v/t) hu
    have he : t*(v/t) = v := mul_div_cancel₀ _ h.tpos.ne'
    rw [he] at hd
    change 1/10^345 < rising (.inr j) * deriv (G V T) v / (2*v) at hd
    rw [← slope_formula hvp (h.diffV (.inr j) v hv)]
    apply hd.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [abs_mul,abs_rising,one_mul] using
      le_abs_self (rising (.inr j) * deriv (G V T) v)

theorem root (h : Bounds m C T t δ D V d) (f : Fin 2) (i : Window) :
    ∃ v ∈ Ioo (low t i) (high t i), D (family f) (energy T v) = 0 ∧
      deriv (D (family f)) (energy T v) ≠ 0 := by
  obtain ⟨hp,hw,hrange⟩ := shape h.tpos h.tsmall i
  obtain ⟨hl,hr,hm⟩ := margins h i
  let s := rising i * side f
  have hs : |s| = 1 := by rw [show s = rising i * side f from rfl, abs_mul,abs_side,abs_rising,one_mul]
  have he (v : ℝ) : rising i * G V T v = s * limit V f (energy T v) := by
    unfold s G limit side
    split <;> ring
  rw [he] at hl hr
  have hl' : 1/10^394 < -s*limit V f (energy T (low t i)) := by rw [neg_mul]; linarith only [hl]
  have hdl := Exterior.transfer_sign (by rw [abs_neg,hs]) hl'
    (h.valueError f i _ ⟨le_rfl,hw.le⟩)
  have hdr := Exterior.transfer_sign hs hr (h.valueError f i _ ⟨hw.le,le_rfl⟩)
  have hc : ContinuousOn (fun v => D (family f) (energy T v)) (Icc (low t i) (high t i)) :=
    fun v hv => ((h.diffD f i v hv).comp v (energy_deriv T v).differentiableAt).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hz⟩ := Exterior.exists_zero (s := s) hw hc
    (by linarith only [hdl,h.small]) (by linarith only [hdr,h.small])
  have hv' : v ∈ Icc (low t i) (high t i) := ⟨hv.1.le,hv.2.le⟩
  have hd : HasDerivAt (limit V f) (side f * deriv V (energy T v)) (energy T v) :=
    (h.diffV i v hv').hasDerivAt.const_mul (side f)
  have hlim : 1/10^345 < |deriv (limit V f) (energy T v)| := by
    rw [hd.deriv, abs_mul, abs_side, one_mul]
    exact hm v hv'
  have ha := Exterior.direct_bound (h.diffD f i v hv') hd.differentiableAt
    (h.slopeError f i v hv') hlim
  exact ⟨v,hv,hz,abs_pos.mp (by linarith only [ha,h.small])⟩

/-- Distinct simple return zeros, marked by central family and energy. -/
theorem simple_roots_24 (h : Bounds m C T t δ D V d) :
    ∃ f : Fin 24 → Fin 6 × ℝ, Function.Injective f ∧ ∀ i,
      f i ∈ band T t ∧ (f i).1.val < 2 ∧ 3 < m*(f i).2+C ∧
      D (f i).1 (f i).2 = 0 ∧ deriv (D (f i).1) (f i).2 ≠ 0 := by
  let e : Fin 24 ≃ Fin 2 × Window :=
    (Fintype.equivFinOfCardEq (show Fintype.card (Fin 2 × Window) = 24 by simp [Window])).symm
  have hex (j : Fin 24) := root h (e j).1 (e j).2
  choose v hv hzero hsimple using hex
  have vp (j : Fin 24) : 0 < v j := (shape h.tpos h.tsmall _).1.trans (hv j).1
  refine ⟨fun j => (family (e j).1, energy T (v j)), ?_, ?_⟩
  · intro j k hh
    obtain ⟨hf,hx⟩ := Prod.mk.inj hh
    have heq : v j = v k := by
      rcases lt_trichotomy (v j) (v k) with hj | hvk | hk
      · exact (ne_of_lt (energy_decreasing (vp j) hj) hx.symm).elim
      · exact hvk
      · exact (ne_of_lt (energy_decreasing (vp k) hk) hx).elim
    apply e.injective
    refine Prod.ext ?_ ?_
    · exact Fin.ext (congrArg (fun f : Fin 6 => f.val) hf)
    · exact unique_window h.tpos h.tsmall (heq ▸ hv j) (hv k)
  · intro j
    have hmax : v j < 95/1000 := (hv j).2.trans (shape h.tpos h.tsmall _).2.2
    have hstart := energy_decreasing (T := T) (vp j) hmax
    exact ⟨⟨(e j).1,(e j).2,v j,hv j,rfl⟩,(e j).1.isLt,
      h.start.trans (add_lt_add_left (mul_lt_mul_of_pos_left hstart h.mpos) C), hzero j, hsimple j⟩

end Quartic75.Chord
