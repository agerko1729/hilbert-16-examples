import Quartic75.LateSlope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Seventeen exterior brackets above t = 0.72

Arb checks values and signed-height derivatives in late_slope.py. The
estimates on the normalized return are hypotheses here. Lean checks the
exact brackets, their order, the transfer to the actual return and the
existence of distinct simple zeros marked by family and logarithmic energy.
-/

namespace Quartic75.Exterior.Late
open Set Quartic75.Exterior

/-- Family order is that of Exterior.i. The upper major test is a full oval. -/
def family (k : Fin 17) : Fin 6 :=
  if k.val < 5 then 0 else if k.val < 10 then 1 else if k.val < 16 then 2 else 3

/-- Midpoints in units of 10⁻¹⁷ in the coordinate j. Radius is one unit. -/
def center : Fin 17 → ℤ :=
  ![-7075121607108002293, -2685428891877860788, -1130374217221328449,
    -439018633382740870, 237358024111391233,
    -7075121607108002293, -2685428891877860788, -1130374217221328449,
    -439018633382740870, 237358024111391233,
    -7570627064038781675, -2993241527904676026, -1328538683087913432,
    -588916958413717102, -251829202018896993, -129645157246499150,
    -129522955479054395]

/-- The old probes in units of 10⁻³ in j. For the first lower endpoint
we use −85, an upper bound on j at t = 0.72. -/
def lower : Fin 17 → ℤ :=
  ![-85000, -32000, -22000, -9000, -3000,
    -85000, -32000, -22000, -9000, -3000,
    -85000, -32000, -22000, -9000, -4000, -2000, -2000]

def upper : Fin 17 → ℤ :=
  ![-32000, -22000, -9000, -3000, 3000,
    -32000, -22000, -9000, -3000, 3000,
    -32000, -22000, -9000, -4000, -2000, -1292, -1292]

theorem table : ∀ k : Fin 17,
    -85000 ≤ lower k ∧ lower k * 10^14 < center k - 1 ∧
    center k + 1 < upper k * 10^14 ∧
    upper k ≤ (if (family k).val < 2 then 3000 else -1292) := by
  decide +kernel

theorem separated : ∀ k l : Fin 17, k < l → family k = family l →
    center k + 1 < center l - 1 := by
  decide +kernel

noncomputable section

/-- The paper uses j = m F + C, with C = log(m/(q A^(m+1))). -/
def coord (m C j : ℝ) : ℝ := (j - C) / m
def left  (m C : ℝ) (k : Fin 17) : ℝ := coord m C (((center k : ℝ) - 1) / 10^17)
def right (m C : ℝ) (k : Fin 17) : ℝ := coord m C (((center k : ℝ) + 1) / 10^17)

/-- Sign of I/|h| at the right endpoint. -/
def rising (k : Fin 17) : ℝ := if k.val % 2 = 0 then 1 else -1

/-- Sign of the actual normalized displacement at the right endpoint. -/
def orient (k : Fin 17) : ℝ := rising k * i (family k)

theorem abs_orient (k : Fin 17) : |orient k| = 1 := by
  rw [orient, abs_mul, abs_i, mul_one]
  unfold rising
  split <;> simp

theorem coord_mono {m C : ℝ} (hm : 0 < m) : StrictMono (coord m C) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h C) hm

theorem bracket {m C : ℝ} (hm : 0 < m) (k : Fin 17) :
    coord m C ((lower k : ℝ) / 1000) < left m C k ∧
    left m C k < right m C k ∧
    right m C k < coord m C ((upper k : ℝ) / 1000) := by
  obtain ⟨_, hl, hr, _⟩ := table k
  have hl' : (lower k : ℝ) * 10^14 < (center k : ℝ) - 1 := by exact_mod_cast hl
  have hr' : (center k : ℝ) + 1 < (upper k : ℝ) * 10^14 := by exact_mod_cast hr
  refine ⟨coord_mono hm ?_, coord_mono hm ?_, coord_mono hm ?_⟩
  · linarith only [hl']
  · linarith
  · linarith only [hr']

theorem above {m C : ℝ} (hm : 0 < m) (h0 : m * Real.log (72/100) + C ≤ -85)
    (k : Fin 17) : Real.log (72/100) < left m C k := by
  have hl : (-85000 : ℝ) ≤ lower k := by exact_mod_cast (table k).1
  apply lt_of_le_of_lt _ (bracket hm k).1
  unfold coord
  apply (le_div_iff₀ hm).2
  linarith only [h0, hl]

theorem ordered {m C : ℝ} (hm : 0 < m) {k l : Fin 17} (hkl : k < l)
    (hf : family k = family l) : right m C k < left m C l := by
  have h : (center k : ℝ) + 1 < (center l : ℝ) - 1 := by
    exact_mod_cast separated k l hkl hf
  exact coord_mono hm (div_lt_div_of_pos_right h (by norm_num))

/-- Limit value compared with the computational sign table. -/
def signed (m : ℝ) (I : Fin 6 → ℝ → ℝ) (k : Fin 17) (F : ℝ) : ℝ :=
  let h := height m (i (family k)) F
  rising k * (I (family k) h / |h|)

theorem signed_eq (m : ℝ) (I : Fin 6 → ℝ → ℝ) (k : Fin 17) (F : ℝ) :
    signed m I k F = orient k * test (I (family k)) m (i (family k)) F := by
  rw [orient, mul_assoc, unsigned_test]
  rfl

def valueMargin : ℝ := 1 / 10^32
def slopeMargin : ℝ := 4 / 10^15

/-- Inputs supplied in the paper by the return comparison and the validated
quadratures. D acts on section coordinates F, and I on signed heights h. -/
structure Estimates (m C δ : ℝ) (D I : Fin 6 → ℝ → ℝ) : Prop where
  large : 735 < m
  small : δ < valueMargin
  start : m * Real.log (72/100) + C ≤ -85
  leftValue : ∀ k, signed m I k (left m C k) < -valueMargin
  rightValue : ∀ k, valueMargin < signed m I k (right m C k)
  slope : ∀ k F, F ∈ Ioo (left m C k) (right m C k) →
    slopeMargin < |deriv (I (family k)) (height m (i (family k)) F)|
  cont : ∀ k, ContinuousOn (D (family k)) (Icc (left m C k) (right m C k))
  diffD : ∀ k F, F ∈ Ioo (left m C k) (right m C k) →
    DifferentiableAt ℝ (D (family k)) F
  diffI : ∀ k F, F ∈ Ioo (left m C k) (right m C k) →
    DifferentiableAt ℝ (I (family k)) (height m (i (family k)) F)
  valueError : ∀ k F, F ∈ Icc (left m C k) (right m C k) →
    |error (D (family k)) (test (I (family k)) m (i (family k))) F| ≤ δ
  slopeError : ∀ k F, F ∈ Ioo (left m C k) (right m C k) →
    |deriv (error (D (family k)) (test (I (family k)) m (i (family k)))) F| ≤ δ

variable {m C δ : ℝ} {D I : Fin 6 → ℝ → ℝ}

theorem endpoint_signs (h : Estimates m C δ D I) (k : Fin 17) :
    orient k * D (family k) (left m C k) < 0 ∧
    0 < orient k * D (family k) (right m C k) := by
  have hm : 0 < m := by linarith only [h.large]
  have hab := (bracket (C := C) hm k).2.1.le
  have hl := h.leftValue k
  have hr := h.rightValue k
  rw [signed_eq] at hl hr
  have hl' : valueMargin < -orient k * test (I (family k)) m (i (family k)) (left m C k) :=
    by rw [neg_mul]; linarith only [hl]
  have h1 := transfer_sign (by rw [abs_neg, abs_orient]) hl'
    (h.valueError k _ ⟨le_rfl, hab⟩)
  have h2 := transfer_sign (abs_orient k) hr (h.valueError k _ ⟨hab, le_rfl⟩)
  constructor <;> linarith only [h1, h2, h.small]

theorem return_slope (h : Estimates m C δ D I) (k : Fin 17) {F : ℝ}
    (hF : F ∈ Ioo (left m C k) (right m C k)) (hz : D (family k) F = 0) :
    0 < m * slopeMargin - (m+1) * δ ∧
    m * slopeMargin - (m+1) * δ < |deriv (D (family k)) F| := by
  have hm : 0 < m := by linarith only [h.large]
  constructor
  · have he := mul_lt_mul_of_pos_left h.small (show 0 < m+1 by linarith only [hm])
    unfold valueMargin at he
    unfold slopeMargin
    linarith only [he, h.large]
  · exact slope_bound hm (i_ne_zero _) (h.diffD k F hF) (h.diffI k F hF)
      (h.valueError k F ⟨hF.1.le, hF.2.le⟩) (h.slopeError k F hF) (h.slope k F hF) hz

theorem simple (h : Estimates m C δ D I) (k : Fin 17) {F : ℝ}
    (hF : F ∈ Ioo (left m C k) (right m C k)) (hz : D (family k) F = 0) :
    deriv (D (family k)) F ≠ 0 := by
  obtain ⟨h1,h2⟩ := return_slope h k hF hz
  exact abs_pos.mp (h1.trans h2)

theorem simple_roots (h : Estimates m C δ D I) :
    ∃ x : Fin 17 → ℝ, Function.Injective (fun k => (family k, x k)) ∧
      ∀ k, x k ∈ Ioo (left m C k) (right m C k) ∧ Real.log (72/100) < x k ∧
        D (family k) (x k) = 0 ∧ deriv (D (family k)) (x k) ≠ 0 := by
  have hm : 0 < m := by linarith only [h.large]
  have hex (k : Fin 17) : ∃ F ∈ Ioo (left m C k) (right m C k), D (family k) F = 0 := by
    obtain ⟨hl,hr⟩ := endpoint_signs h k
    exact exists_zero (bracket hm k).2.1 (h.cont k) hl hr
  choose x hF hz using hex
  refine ⟨x, ?_, ?_⟩
  · intro k l hp
    obtain ⟨hf,hx⟩ := Prod.mk.inj hp
    rcases lt_trichotomy k l with hkl | he | hlk
    · exact False.elim (ne_of_lt ((hF k).2.trans ((ordered hm hkl hf).trans (hF l).1)) hx)
    · exact he
    · exact False.elim (ne_of_lt ((hF l).2.trans ((ordered hm hlk hf.symm).trans (hF k).1)) hx.symm)
  · intro k
    exact ⟨hF k, (above hm h.start k).trans (hF k).1, hz k, simple h k (hF k) (hz k)⟩

end
end Quartic75.Exterior.Late
