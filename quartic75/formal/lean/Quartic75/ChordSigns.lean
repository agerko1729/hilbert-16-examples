import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign and slope margins at the short chords

The interval table is verified in integer arithmetic. The real estimates
require the corresponding enclosures of the Taylor coefficients and tails.
The secant estimate for the first five pairs uses upper bounds for the
second derivative and opposite endpoint margins.
-/

namespace Quartic75.ChordSigns
open Set

/-- Floors of the eight normalized coefficients times ten billion. -/
def floorNumerator : Fin 8 → ℤ :=
  ![-51289435781, 21972394288281, -738392025742242, 4859503075397657,
    -8606777639420878, 4529882968116251, -661756816211766, 18536605496127]

def gridPoint : Fin 7 → ℤ := ![523276, 238370, 134627, 77963, 42142, 18883, 5048]

def positive : Fin 7 → Bool := ![true, false, true, false, true, false, true]

def sign (p : Bool) : ℤ := if p then 1 else -1

/-- Multiplier on the i-th coefficient in the value and derivative series. -/
def mult (slope : Bool) (i : Fin 8) : ℤ := if slope then 2*i.val + 3 else 1

def D : ℤ := 10^10 * 100000^14

def signedLower (p : Bool) (i : Fin 8) : ℤ :=
  if p then floorNumerator i else -(floorNumerator i + 1)

def termBound (a b : ℤ) (p slope : Bool) (i : Fin 8) : ℤ :=
  let l := signedLower p i
  mult slope i * 100000 ^ (14 - 2*i.val) *
    (l * (if 0 ≤ l then a else b) ^ (2*i.val))

/-- A lower bound scaled by D, with grid units of 10⁻⁵. -/
def intervalBound (a b : ℤ) (p slope : Bool) : ℤ :=
  ((List.finRange 8).map (termBound a b p slope)).sum

set_option maxRecDepth 100000 in
theorem endpointTable : ∀ j : Fin 7,
    let a := gridPoint j
    let b := a+1
    let p := positive j
    5000 < a ∧ b < 600000 ∧
    D < 5000 * intervalBound a a (!p) false ∧
    D < 5000 * intervalBound b b p false ∧
    2 * D < intervalBound a b p true := by
  decide +kernel

theorem separation : ∀ j k : Fin 7, j < k → gridPoint k + 1 < gridPoint j := by
  decide +kernel

theorem mult_nonneg (slope) i : 0 ≤ mult slope i := by
  cases slope <;> simp [mult]
  positivity


def encloses (d : Fin 8 → ℝ) : Prop :=
  ∀ i, (floorNumerator i : ℝ) ≤ 10^10 * d i ∧
    10^10 * d i ≤ (floorNumerator i : ℝ) + 1

def term (d : Fin 8 → ℝ) (slope : Bool) (u : ℝ) (i : Fin 8) : ℝ :=
  (mult slope i : ℝ) * d i * u ^ (2*i.val)

/-- Polynomial for the value or the derivative after normalization. -/
def test (d : Fin 8 → ℝ) (slope : Bool) (u : ℝ) : ℝ :=
  ((List.finRange 8).map (term d slope u)).sum

private theorem floor_bound {d : Fin 8 → ℝ} (hd : encloses d) (p) (i) :
    (signedLower p i : ℝ) ≤ (sign p : ℝ) * 10^10 * d i := by
  obtain ⟨hl,hh⟩ := hd i
  cases p <;> simp [signedLower, sign] <;> linarith

private theorem term_bound {a b : ℤ} {u : ℝ} (ha : 0 ≤ a)
    (hu : 100000*u ∈ Icc (a:ℝ) (b:ℝ))
    {d : Fin 8 → ℝ} (hd : encloses d) (p slope : Bool) (i : Fin 8) :
    (termBound a b p slope i : ℝ) ≤ (D : ℝ) * sign p * term d slope u i := by
  set k := 2*i.val
  have hk : k ≤ 14 := by dsimp [k]; omega
  set q := signedLower p i
  have hq := floor_bound hd p i
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hu' := ha'.trans hu.1
  have hc : (q:ℝ) * (↑(if 0 ≤ q then a else b):ℝ)^k ≤
      (q:ℝ) * (100000*u)^k := by
    split_ifs with e
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha' hu.1 k) (by exact_mod_cast e)
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hu' hu.2 k)
        (by exact_mod_cast le_of_not_ge e)
  have hm : 0 ≤ (mult slope i : ℝ) := by exact_mod_cast mult_nonneg slope i
  have hp : (100000:ℝ)^(14-k)*(100000:ℝ)^k = (100000:ℝ)^14 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  unfold termBound
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  change (mult slope i : ℝ) * 100000^(14-k) *
    ((q:ℝ) * (↑(if 0 ≤ q then a else b):ℝ)^k) ≤ _
  calc
    _ ≤ (mult slope i : ℝ) * 100000^(14-k) *
          ((sign p : ℝ)*10^10*d i * (100000*u)^k) :=
      mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_right hq (pow_nonneg hu' _))) (by positivity)
    _ = ((100000:ℝ)^(14-k)*100000^k) *
          (10^10*(sign p : ℝ) * term d slope u i) := by
      unfold term
      rw [mul_pow]
      ring
    _ = _ := by rw [hp]; simp only [D, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; ring

theorem interval_bound {a b : ℤ} {u : ℝ} (ha : 0 ≤ a)
    (hu : 100000*u ∈ Icc (a:ℝ) (b:ℝ))
    {d : Fin 8 → ℝ} (hd : encloses d) (p slope : Bool) :
    (intervalBound a b p slope : ℝ) ≤ (D : ℝ) * sign p * test d slope u := by
  have go (l : List (Fin 8)) :
      (↑(l.map (termBound a b p slope)).sum : ℝ) ≤
        (D:ℝ) * sign p * (l.map (term d slope u)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add]
      exact add_le_add (term_bound ha hu hd p slope i) ih
  exact go (List.finRange 8)

private theorem transfer {a b n m : ℤ} {u z : ℝ} (ha : 0 ≤ a)
    (hu : 100000*u ∈ Icc (a:ℝ) (b:ℝ)) (hm : 0 ≤ m)
    {d : Fin 8 → ℝ} (hd : encloses d) (p slope : Bool)
    (h : n * D < m * intervalBound a b p slope)
    (hz : |z - test d slope u| ≤ 1/10^17) :
    (n : ℝ) < (m:ℝ) * ((sign p : ℝ)*z + 1/10^17) := by
  have hr : (n:ℝ)*(D:ℝ) < (m:ℝ)*(intervalBound a b p slope:ℝ) := by exact_mod_cast h
  have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm
  have ht : (sign p : ℝ) * test d slope u ≤ (sign p : ℝ)*z + 1/10^17 := by
    obtain ⟨hl,hu'⟩ := abs_le.mp hz
    cases p <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one] <;>
      linarith
  have hD : (0:ℝ) < D := by norm_num [D]
  apply lt_of_mul_lt_mul_right _ hD.le
  calc
    (n:ℝ) * (D:ℝ) < (m:ℝ)*(intervalBound a b p slope:ℝ) := hr
    _ ≤ (m:ℝ)*((D:ℝ) * sign p * test d slope u) :=
      mul_le_mul_of_nonneg_left (interval_bound ha hu hd p slope) hm'
    _ = (m:ℝ)*((sign p:ℝ)*test d slope u)*(D:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm') hD.le

noncomputable def lower (j : Fin 7) : ℝ := (gridPoint j : ℝ) / 100000

noncomputable def upper (j : Fin 7) : ℝ := ((gridPoint j : ℝ)+1) / 100000

theorem coordinates (j : Fin 7) :
    1/20 < lower j ∧ lower j < upper j ∧ upper j < 6 := by
  obtain ⟨ha,hb,_⟩ := endpointTable j
  have ha' : (5000:ℝ) < gridPoint j := by exact_mod_cast ha
  have hb' : (gridPoint j:ℝ) + 1 < 600000 := by exact_mod_cast hb
  unfold lower upper
  constructor
  · linarith
  constructor <;> linarith

/-- Signed margins on all seven small pairs, assuming the Taylor enclosures. -/
theorem scaled_margins {d : Fin 8 → ℝ} (hd : encloses d)
    {A B : ℝ → ℝ}
    (hA : ∀ u ∈ Ioo (1/20) 6, |A u - test d false u| ≤ 1/10^17)
    (hB : ∀ u ∈ Ioo (1/20) 6, |B u - test d true u| ≤ 1/10^17)
    (j : Fin 7) :
    (sign (positive j):ℝ)*A (lower j) < -(1/10000) ∧
    1/10000 < (sign (positive j):ℝ)*A (upper j) ∧
    ∀ u ∈ Icc (lower j) (upper j), 1 < (sign (positive j):ℝ)*B u := by
  obtain ⟨ha,hb,h1,h2,h3⟩ := endpointTable j
  obtain ⟨hl,hlr,hr⟩ := coordinates j
  have hll : 100000*lower j = (gridPoint j:ℝ) := by unfold lower; ring
  have hrr : 100000*upper j = ((gridPoint j+1:ℤ):ℝ) := by unfold upper; push_cast; ring
  have hs : sign (!(positive j)) = -(sign (positive j)) := by
    cases positive j <;> rfl
  constructor
  · have ht := transfer (n := 1) (m := 5000) (a := gridPoint j) (b := gridPoint j)
        (u := lower j) (by omega) (by rw [hll]; exact ⟨le_rfl,le_rfl⟩) (by norm_num)
        hd (!(positive j)) false (by simpa only [one_mul] using h1) (hA _ ⟨hl,hlr.trans hr⟩)
    rw [hs,Int.cast_neg] at ht
    norm_num at ht
    linarith
  constructor
  · have ht := transfer (n := 1) (m := 5000) (a := gridPoint j+1) (b := gridPoint j+1)
        (u := upper j) (by omega) (by rw [hrr]; exact ⟨le_rfl,le_rfl⟩) (by norm_num)
        hd (positive j) false (by simpa only [one_mul] using h2) (hA _ ⟨hl.trans hlr,hr⟩)
    norm_num at ht
    linarith
  intro u hu
  have hu' : 100000*u ∈ Icc (gridPoint j:ℝ) ((gridPoint j+1:ℤ):ℝ) := by
    rw [← hll, ← hrr]
    exact ⟨mul_le_mul_of_nonneg_left hu.1 (by norm_num),
      mul_le_mul_of_nonneg_left hu.2 (by norm_num)⟩
  have ht := transfer (n := 2) (m := 1) (by omega) hu' (by norm_num)
      hd (positive j) true (by simpa only [one_mul] using h3)
      (hB u ⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩)
  norm_num at ht
  linarith

/-- Numerators of the five larger midpoints in units of 10⁻¹⁰⁰. -/
def center : Fin 5 → ℤ :=
  ![912258776110403104714467762117796592982950399527652649349275187445339487841844713065881373356438859,
    19966702271810546774287187423755460163884757056296433338323169566656680782538821457107902816476748,
    17342457816739098797745435791357410126182343957892136877209314550248731983621314604611962299190630,
    14140403952596494814524270526596984632911561081138646182517331004742133891402049863729491645788547,
    9999947503195471077601430076775428657445404178221672957584947354350241885139141986628247776917213]

theorem centerTable : ∀ j : Fin 5,
    10^96 < center j - 1 ∧ center j + 1 < 95 * 10^97 := by
  decide +kernel

theorem centerSeparation : ∀ j k : Fin 5, j < k → center k + 1 < center j - 1 := by
  decide +kernel

noncomputable def left (j : Fin 5) : ℝ := ((center j:ℝ)-1)/10^100

noncomputable def right (j : Fin 5) : ℝ := ((center j:ℝ)+1)/10^100

theorem large_coordinates (j : Fin 5) :
    1/10000 < left j ∧ right j < 95/1000 ∧ right j - left j = 2/10^100 := by
  obtain ⟨ha,hb⟩ := centerTable j
  have hl : (10:ℝ)^96 < (center j:ℝ) - 1 := by exact_mod_cast ha
  have hr : (center j:ℝ) + 1 < 95 * 10^97 := by exact_mod_cast hb
  unfold left right
  constructor
  · linarith
  constructor <;> linarith

/-- Multiply a slope estimate in v by the change of variable |dv/ds| = 1/(2v). -/
theorem secant_slope {G : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1/10)
    (hw : b-a = 2/10^100) (hg : 2/10^165 < |G b - G a|)
    (hcont : ContinuousOn G (Icc a b)) (hdiff : DifferentiableOn ℝ G (Ioo a b))
    (h2 : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv G) x)
    (hbound : ∀ x ∈ Icc a b, |deriv (deriv G) x| ≤ 2*10^22)
    {v : ℝ} (hv : v ∈ Icc a b) : 1/10^65 < |deriv G v| / (2*v) := by
  have hab : a < b := by linarith
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope G hab hcont hdiff
  have hm : 1/10^65 < |deriv G c| := by
    rw [he, abs_div, abs_of_pos (sub_pos.mpr hab), hw]
    linarith
  have hc' : c ∈ Icc a b := ⟨hc.1.le,hc.2.le⟩
  have hnorm : ∀ x ∈ Icc a b, ‖deriv (deriv G) x‖ ≤ 2*10^22 := by
    simpa only [Real.norm_eq_abs] using hbound
  have he' := Convex.norm_image_sub_le_of_norm_deriv_le h2 hnorm (convex_Icc a b) hv hc'
  simp only [Real.norm_eq_abs] at he'
  have hclose : |c-v| ≤ 2/10^100 := by
    apply abs_le.mpr
    constructor <;> linarith [hc.1,hc.2,hv.1,hv.2]
  have htri := abs_sub_abs_le_abs_sub (deriv G c) (deriv G v)
  apply (lt_div_iff₀ (by linarith [hv.1] : 0 < 2*v)).2
  linarith [hv.2]

set_option exponentiation.threshold 512

private theorem value_rescaling {u y : ℝ} (hu : 1/20 < u)
    (hy : 1/10000 < 10^386*y/u^3) : 1/10^394 < y := by
  have up : 0 < u := by linarith
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hu.le 3
  have ht := (lt_div_iff₀ (pow_pos up 3)).1 hy
  linarith

private theorem slope_rescaling {t u y : ℝ} (ht : 0 < t) (ht' : t < 3/10^22)
    (hu : 1/20 < u) (hy : 1 < 10^386*t*y/u^2) : 1/10^345 < y/(2*(t*u)) := by
  have up : 0 < u := by linarith
  have hc := pow_le_pow_left₀ ht.le ht'.le 2
  have hr : 2*10^41*t^2 < u := by linarith
  have hd := (lt_div_iff₀ (pow_pos up 2)).1 hy
  apply (lt_div_iff₀ (by positivity : 0 < 2*(t*u))).2
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 10^386*t)
  calc
    (10^386*t)*(1/10^345*(2*(t*u))) = 2*10^41*t^2*u := by ring
    _ < u*u := mul_lt_mul_of_pos_right hr up
    _ < _ := by rw [← pow_two]; simpa only [one_mul] using hd

/-- Endpoint and energy derivative bounds in the original units. -/
theorem small_margins {G : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 3/10^22)
    {d : Fin 8 → ℝ} (hd : encloses d)
    (hA : ∀ u ∈ Ioo (1/20) 6, |10^386*G (t*u)/u^3 - test d false u| ≤ 1/10^17)
    (hB : ∀ u ∈ Ioo (1/20) 6, |10^386*t*deriv G (t*u)/u^2 - test d true u| ≤ 1/10^17)
    (j : Fin 7) :
    (sign (positive j):ℝ)*G (t*lower j) < -(1/10^394) ∧
    1/10^394 < (sign (positive j):ℝ)*G (t*upper j) ∧
    ∀ u ∈ Icc (lower j) (upper j),
      1/10^345 < (sign (positive j):ℝ)*deriv G (t*u)/(2*(t*u)) := by
  obtain ⟨hl,hlr,hr⟩ := coordinates j
  obtain ⟨a,b,c⟩ := scaled_margins hd
    (A := fun u => 10^386*G (t*u)/u^3)
    (B := fun u => 10^386*t*deriv G (t*u)/u^2) hA hB j
  constructor
  · have hy : 1/10000 < 10^386*(-((sign (positive j):ℝ)*G (t*lower j)))/(lower j)^3 := by
      convert neg_lt_neg a using 1 <;> ring
    have := value_rescaling hl hy
    linarith
  constructor
  · apply value_rescaling (hl.trans hlr)
    convert b using 1; ring
  intro u hu
  apply slope_rescaling ht ht' (hl.trans_le hu.1)
  convert c u hu using 1; ring

theorem large_separation {j k : Fin 5} (h : j < k) : right k < left j := by
  have h' : (center k:ℝ) + 1 < (center j:ℝ) - 1 := by
    exact_mod_cast centerSeparation j k h
  exact div_lt_div_of_pos_right h' (by positivity)

theorem small_separation {t : ℝ} (ht : 0 < t) {j k : Fin 7} (h : j < k) :
    t*upper k < t*lower j := by
  have h' : (gridPoint k:ℝ) + 1 < (gridPoint j:ℝ) := by
    exact_mod_cast separation j k h
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h' (by positivity)) ht

theorem mixed_separation {t : ℝ} (ht : 0 < t) (ht' : t < 3/10^22)
    (j : Fin 5) (k : Fin 7) : t*upper k < left j := by
  have h := mul_lt_mul_of_pos_left (coordinates k).2.2 ht
  linarith [(large_coordinates j).1]

end Quartic75.ChordSigns
