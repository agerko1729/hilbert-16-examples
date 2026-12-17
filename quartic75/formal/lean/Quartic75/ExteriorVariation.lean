import Quartic75.VariationBounds
import Quartic75.VariationIntegral
import Quartic75.Combined
import Quartic75.ChebFull
import Quartic75.FieldEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Uniform exterior comparison for the fixed rational parameters

`Passage` specifies a local regular family of paths in the auxiliary
plane and a finite collection of moving comparison arcs. Its bounds
concern line integrals, integrals of exterior derivatives and the
marking section. They are inputs from the geometric estimates.
The conclusions concern the actual displacement and its derivative
in the energy label. Constructing the families and proving the geometric
estimates for the fixed field remain separate obligations.
-/

noncomputable section
namespace Quartic75.ExteriorVariation

open Filter Set Variation
open scoped Topology Interval

local notation "δ" => Cheb.tolerance
local notation "ε" => Cheb.step
local notation "σ" => Cheb.sigma

/-- Starred energy in auxiliary coordinates. -/
def energy (p : Plane) := Aux.fstar p.1 p.2 + ε * Real.log |Aux.L p.2|

lemma energy_physical (q : Plane) : energy (Aux.toPlane q) = Aux.energy q := rfl

/-- Extend the two coefficients of a one-form to a covector. -/
def coefficients (a b : ℝ) : Covector :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

def theta (p : Plane) : Covector :=
  coefficients (Aux.theta p.1 p.2 1 0) (Aux.theta p.1 p.2 0 1)

/-- Centered comparison form. -/
def psiValue (x y dx dy : ℝ) : ℝ :=
  let u := Aux.U x y
  let w := Aux.W x y
  let i := Aux.U dx dy
  let j := Aux.W dx dy
  let Q := Aux.Q u w
  let K := Aux.K u w
  let df := Aux.dQ u w i j / Q + (Data.nu : ℝ) * (Aux.dK u w i j / K)
  (Aux.omega u w i j - Aux.T x * df) / (Q*K)

def psi (p : Plane) : Covector :=
  coefficients (psiValue p.1 p.2 1 0) (psiValue p.1 p.2 0 1)

lemma theta_apply (p v : Plane) : theta p v = Aux.theta p.1 p.2 v.1 v.2 := by
  change Aux.theta p.1 p.2 1 0 * v.1 + Aux.theta p.1 p.2 0 1 * v.2 = _
  unfold Aux.theta Aux.dfstar
  generalize Aux.U p.1 p.2 = u, Aux.W p.1 p.2 = w
  simp only [Aux.U, Aux.W, Aux.dKstar, Aux.omegaStar, Aux.correction, Aux.omega,
    Aux.dQ, Aux.dK, Aux.shift, div_eq_mul_inv]
  ring

lemma psi_apply (p v : Plane) : psi p v = psiValue p.1 p.2 v.1 v.2 := by
  change psiValue p.1 p.2 1 0 * v.1 + psiValue p.1 p.2 0 1 * v.2 = _
  unfold psiValue
  generalize Aux.U p.1 p.2 = u, Aux.W p.1 p.2 = w
  simp only [Aux.U, Aux.W, Aux.omega, Aux.dQ, Aux.dK, div_eq_mul_inv]
  ring

lemma energy_smooth {p : Plane} (hl : Aux.L p.2 ≠ 0)
    (hq : Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hk : Aux.Kstar (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0) :
    ContDiffAt ℝ 2 energy p := by
  unfold energy Aux.fstar
  simp only [Real.log_abs]
  unfold Aux.L Aux.Q Aux.Kstar Aux.K Aux.shift Aux.U Aux.W
  fun_prop (disch := assumption)

private lemma theta_coeff {p : Plane}
    (hq : Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hk : Aux.Kstar (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hd : Aux.thetaDen p.1 p.2 ≠ 0) (a b : ℝ) :
    ContDiffAt ℝ 1 (fun q : Plane => Aux.theta q.1 q.2 a b) p := by
  simp only [Aux.theta, Aux.thetaDen, Aux.omegaStar, Aux.omega, Aux.A1, Aux.A2, Aux.correction,
    Aux.b, Aux.T, Aux.dfstar, Aux.dQ, Aux.dKstar, Aux.dK, Aux.Q, Aux.Kstar, Aux.K, Aux.shift,
    Aux.U, Aux.W]
  fun_prop (disch := assumption)

private lemma psi_coeff {p : Plane}
    (hq : Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hk : Aux.K (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0) (a b : ℝ) :
    ContDiffAt ℝ 1 (fun q : Plane => psiValue q.1 q.2 a b) p := by
  have hd := mul_ne_zero hq hk
  simp only [psiValue, Aux.omega, Aux.A1, Aux.A2, Aux.T, Aux.dQ, Aux.dK, Aux.Q, Aux.K, Aux.U, Aux.W]
  fun_prop (disch := assumption)

lemma theta_smooth {p : Plane}
    (hq : Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hk : Aux.Kstar (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hd : Aux.thetaDen p.1 p.2 ≠ 0) : ContDiffAt ℝ 1 theta p :=
  ((theta_coeff hq hk hd 1 0).smul contDiffAt_const).add
    ((theta_coeff hq hk hd 0 1).smul contDiffAt_const)

lemma psi_smooth {p : Plane}
    (hq : Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hk : Aux.K (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0) :
    ContDiffAt ℝ 1 psi p :=
  ((psi_coeff hq hk 1 0).smul contDiffAt_const).add
    ((psi_coeff hq hk 0 1).smul contDiffAt_const)

/-- A discontinuous choice of normalized transverse vectors on successive charts
still gives a continuous scalar rate. Locally use one fixed normal. -/
lemma continuous_rate {E : Plane → ℝ} {θ : Variation.Form} {s F : ℝ} {z : Plane → Plane} {N : ℝ → Plane}
    (hz : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 z (t,F))
    (he : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 E (z (t,F)))
    (ht : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 1 θ (z (t,F)))
    (hm : ∀ t ∈ Icc 0 1, pull (eqForm E θ s) z horizontal (t,F) = 0)
    (hn : ∀ t ∈ Icc 0 1, eqForm E θ s (z (t,F)) (N t) = 1) :
    ContinuousOn (rate θ z N F) (Icc 0 1) := by
  intro t hh
  let T := fun v => fderiv ℝ z (v,F) horizontal
  let g := fun v => eqForm E θ s (z (v,F)) (N t)
  let A := fun v => D θ (z (v,F)) (N t) (T v)
  have hv : ContinuousAt (fun v : ℝ => (v,F)) t := continuousAt_id.prodMk continuousAt_const
  have hp : ContinuousAt (fun v => z (v,F)) t := (hz t hh).continuousAt.comp_of_eq hv rfl
  have hT : ContinuousAt T t :=
    (((hz t hh).continuousAt_fderiv (by norm_num)).comp_of_eq hv rfl).clm_apply continuousAt_const
  have hg : ContinuousAt g t := by
    have hk : ContinuousAt (eqForm E θ s) (z (t,F)) :=
      ((he t hh).continuousAt_fderiv (by norm_num)).sub ((ht t hh).continuousAt.const_smul s)
    exact (hk.comp_of_eq hp rfl).clm_apply continuousAt_const
  have hA : ContinuousAt A t := by
    have hk := ((ht t hh).continuousAt_fderiv (by norm_num)).comp_of_eq hp rfl
    exact ((hk.clm_apply continuousAt_const).clm_apply hT).sub
      ((hk.clm_apply hT).clm_apply continuousAt_const)
  have hgt : g t ≠ 0 := by rw [show g t = 1 from hn t hh]; norm_num
  have h : ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] t, rate θ z N F v = A v / g v := by
    filter_upwards [self_mem_nhdsWithin, (hg.eventually_ne hgt).filter_mono nhdsWithin_le_nhds]
      with v hv' hgv
    apply (eq_div_iff hgv).mpr
    rw [mul_comm]
    exact (D_dual θ _ _ (N v) _ (N t) (hn v hv') (hm v hv')).symm
  exact (hA.div hg hgt).continuousWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin hh)

/-- The differential equation for the physical field becomes the
annihilation of this form in the auxiliary plane. -/
lemma annihilate {p v : Plane} (he : DifferentiableAt ℝ energy p)
    (hl : Aux.L p.2 ≠ 0) (hq : Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hk : Aux.Kstar (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0)
    (hd : Aux.thetaDen p.1 p.2 ≠ 0) (ha : Aux.alpha p.1 p.2 v.1 v.2 = 0) :
    eqForm energy theta σ p v = 0 := by
  let x := fun t : ℝ => p.1 + t*v.1
  let y := fun t : ℝ => p.2 + t*v.2
  have x₀ : x 0 = p.1 := by simp [x]
  have y₀ : y 0 = p.2 := by simp [y]
  have hx : HasDerivAt x v.1 0 := by
    simpa [x] using ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add p.1
  have hy : HasDerivAt y v.2 0 := by
    simpa [y] using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add p.2
  have he' : HasFDerivAt energy (fderiv ℝ energy p) (x 0,y 0) := by
    rw [x₀,y₀]
    exact he.hasFDerivAt
  have hv := he'.comp_hasDerivAt 0 (hx.prodMk hy)
  have hs := Aux.fstar_derivative hx hy (by rwa [x₀,y₀]) (by rwa [x₀,y₀])
  have ht := (((hy.add_const (Data.d : ℝ)).log (by rwa [y₀])).const_mul ε)
  have e : HasDerivAt (fun t => energy (x t,y t))
      (Aux.dfstar p.1 p.2 v.1 v.2 + ε * (v.2 / Aux.L p.2)) 0 := by
    simpa only [energy, Real.log_abs, x₀, y₀, Aux.L, Pi.add_def] using hs.add ht
  have ee : fderiv ℝ energy p v = σ * Aux.theta p.1 p.2 v.1 v.2 :=
    (hv.unique e).trans (Aux.energy_identity _ _ _ _ hq hk hd ha)
  change fderiv ℝ energy p v - σ * theta p v = 0
  rw [ee, theta_apply, sub_self]

lemma small_tolerance : δ ≤ 1/1000 := by
  have h : Data.tol ≤ 1/1000 := calc
    Data.tol ≤ (1/10 : ℚ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = _ := by norm_num
  have h' : (Data.tol : ℝ) ≤ ((1/1000 : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa only [Cheb.tolerance, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h'

lemma step_eq : ε = δ^1000 := by
  unfold Cheb.step Cheb.tolerance
  rw [Data.eps_eq, Rat.cast_pow]

/-- Integral budgets for the overlap, unmatched regular arcs, ends and middle. -/
def rateBudget (d e : ℝ) := 300*d^350 + 100*d^370/d^12 + 8*d^50/d^12 + 16*e/d^8

private lemma absorb {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1000)
    {k u n : ℕ} (hk : k+1+u ≤ n) : d^n / d^u ≤ d^k / 1000 := by
  apply (div_le_iff₀ (pow_pos hd u)).mpr
  calc
    d^n ≤ d^(k+1+u) := pow_le_pow_of_le_one hd.le (hu.trans (by norm_num)) hk
    _ = d^k * d * d^u := by rw [pow_add, pow_succ]
    _ ≤ d^k * (1/1000) * d^u := by gcongr
    _ = _ := by ring

private lemma absorb' {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1000)
    {k n : ℕ} (hk : k+1 ≤ n) : d^n ≤ d^k / 1000 := by
  simpa only [pow_zero, div_one] using absorb hd hu (u := 0) hk

private lemma length_budget {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1000)
    {k n : ℕ} (hk : k+1 ≤ n) : 300 / d^k ≤ 1 / d^n := by
  rw [div_le_div_iff₀ (pow_pos hd k) (pow_pos hd n)]
  linarith only [absorb' hd hu hk, pow_pos hd k]

private lemma value_budget {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1000) :
    300*d^1000/d^15 + d^40 < d^39 := by
  rw [mul_div_assoc]
  have h : d^1000 / d^15 ≤ d^39 / 1000 := absorb hd hu (by decide)
  have k : d^40 ≤ d^39 / 1000 := absorb' hd hu (by decide)
  linarith only [h, k, pow_pos hd 39]

private lemma rate_budget {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1000) :
    rateBudget d (d^1000) < d^35 := by
  simp only [rateBudget, mul_div_assoc]
  have h₁ : d^350 ≤ d^35 / 1000 := absorb' hd hu (by decide)
  have h₂ : d^370/d^12 ≤ d^35 / 1000 := absorb hd hu (by decide)
  have h₃ : d^50/d^12 ≤ d^35 / 1000 := absorb hd hu (by decide)
  have h₄ : d^1000/d^8 ≤ d^35 / 1000 := absorb hd hu (by decide)
  linarith only [h₁,h₂,h₃,h₄,pow_pos hd 35]

def contour {n : ℕ} (arcs : Fin n → Plane → Plane) (F : ℝ) :=
  ∑ j, lineIntegral psi (arcs j) F

def contourRate {n : ℕ} (arcs : Fin n → Plane → Plane) (F : ℝ) :=
  ∑ j, ∫ t in (0 : ℝ)..1, shape psi (arcs j) (t,F)

def pathRate (path : Plane → Plane) (N : ℝ → Plane) (F : ℝ) :=
  ∫ t in (0 : ℝ)..1, rate theta path N F t

/-- Euclidean speed of the auxiliary path in the first parameter. -/
def speed (z : Plane → Plane) (F t : ℝ) :=
  let v := fderiv ℝ z (t,F) horizontal
  Real.sqrt (v.1^2 + v.2^2)

lemma speed_continuous {z : Plane → Plane} {F : ℝ}
    (hz : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 z (t,F)) :
    ContinuousOn (speed z F) (Icc 0 1) := by
  intro t ht
  have hp : ContinuousAt (fun t : ℝ => (t,F)) t := continuousAt_id.prodMk continuousAt_const
  have hv : ContinuousAt (fun t => fderiv ℝ z (t,F) horizontal) t :=
    (((hz t ht).continuousAt_fderiv (by norm_num)).comp_of_eq hp rfl).clm_apply continuousAt_const
  exact ((hv.fst.pow 2).add (hv.snd.pow 2)).sqrt.continuousWithinAt

open MeasureTheory in
lemma path_integrable {θ : Variation.Form} {z : Plane → Plane} {F : ℝ}
    (hz : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 z (t,F))
    (ht : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 1 θ (z (t,F))) :
    IntervalIntegrable (fun t => pull θ z horizontal (t,F)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro t hh
  have h := (pull_smooth (hz t hh) (ht t hh) horizontal).continuousAt
  exact (h.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

open MeasureTheory in
/-- Bound an integral by a multiple of the total length. -/
lemma along_path {z : Plane → Plane} {F M : ℝ} {f : ℝ → ℝ}
    (hz : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 z (t,F))
    (hl : (∫ t in (0 : ℝ)..1, speed z F t) ≤ 300) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc 0 1, |f t| ≤ speed z F t * M) :
    |∫ t in (0 : ℝ)..1, f t| ≤ 300*M := by
  have hu : IntervalIntegrable (fun t => speed z F t * M) volume 0 1 :=
    ((speed_continuous hz).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, speed z F t * M := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hu
      exact Eventually.of_forall (fun t ht => hf t (Ioc_subset_Icc_self ht))
    _ = (∫ t in (0 : ℝ)..1, speed z F t)*M := intervalIntegral.integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hl hM

/-- Hypotheses on one exterior passage and its comparison contour.
`P` is the returned energy. `V` is the limiting normalized contour
test, given with both the sign and orientation of the designated path.
The first variable of `path` and `arc` runs from 0 to 1.
The second variable runs through nearby initial energy labels. -/
structure Passage (P V : ℝ → ℝ) (F : ℝ) where
  path : Plane → Plane
  N : ℝ → Plane
  smooth : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 path (t,F)
  tangent : ∀ t ∈ Icc 0 1, ∀ᶠ x in 𝓝 F,
    let p := path (t,x)
    let v := fderiv ℝ path (t,x) horizontal
    Aux.L p.2 ≠ 0 ∧
      Aux.Q (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0 ∧
      Aux.Kstar (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0 ∧
      Aux.thetaDen p.1 p.2 ≠ 0 ∧ Aux.alpha p.1 p.2 v.1 v.2 = 0
  normal : ∀ t ∈ Icc 0 1, eqForm energy theta σ (path (t,F)) (N t) = 1
  initial : ∀ᶠ x in 𝓝 F, energy (path (0,x)) = x
  terminal : ∀ᶠ x in 𝓝 F, P x = energy (path (1,x))
  /-- Endpoint ratios on the section, characterized on the variation vectors. -/
  b₀ : ℝ
  b₁ : ℝ
  ratio₀ : pull theta path vertical (0,F) = b₀ * pull (fderiv ℝ energy) path vertical (0,F)
  ratio₁ : pull theta path vertical (1,F) = b₁ * pull (fderiv ℝ energy) path vertical (1,F)
  initialBound : |b₀| ≤ 1/δ^24
  terminalBound : |b₁| ≤ 1/δ^24
  /-- Section length between the two marks. -/
  separation : ℝ
  sectionEnergy : separation ≤ 2*|P F-F|/δ^4
  sectionRatio : |b₁-b₀| ≤ separation/δ^24
  /-- Moving arcs for the limiting contour, including the wall segments. -/
  n : ℕ
  arc : Fin n → Plane → Plane
  next : Equiv.Perm (Fin n)
  a : ℝ
  b : ℝ
  interior : F ∈ Ioo a b
  smoothArc : ∀ j p, p ∈ cylinder a b → ContDiffAt ℝ 2 (arc j) p
  arcRegular : ∀ j p, p ∈ cylinder a b →
    let q := arc j p
    Aux.Q (Aux.U q.1 q.2) (Aux.W q.1 q.2) ≠ 0 ∧ Aux.K (Aux.U q.1 q.2) (Aux.W q.1 q.2) ≠ 0
  joined : ∀ j, ∀ᶠ x in 𝓝 F, arc (next j) (0,x) = arc j (1,x)
  test : ∀ᶠ x in 𝓝 F, V x = contour arc x
  /-- Pointwise bounds and Euclidean length of the complete passage. -/
  centeredRegular : ∀ t ∈ Icc 0 1, let p := path (t,F)
    Aux.K (Aux.U p.1 p.2) (Aux.W p.1 p.2) ≠ 0
  length : (∫ t in (0 : ℝ)..1, speed path F t) ≤ 300
  psiBound : ∀ t ∈ Icc 0 1, |pull psi path horizontal (t,F)| ≤ speed path F t * (1/δ^7)
  perturbation : ∀ t ∈ Icc 0 1,
    |pull theta path horizontal (t,F) - pull psi path horizontal (t,F)|
      ≤ speed path F t * (ε/δ^15)
  rateBound : ∀ t ∈ Icc 0 1, |rate theta path N F t| ≤ speed path F t * (1/δ^12)
  /-- Integrated geometric comparison on the regular arcs, ends and cut. -/
  pathChange : |lineIntegral psi path F - contour arc F| ≤ δ^40
  areaChange : |pathRate path N F - contourRate arc F| ≤ rateBudget δ ε

variable {P V : ℝ → ℝ} {F : ℝ}

lemma Passage.motion (H : Passage P V F) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∀ᶠ x in 𝓝 F, pull (eqForm energy theta σ) H.path horizontal (t,x) = 0 := by
  filter_upwards [H.tangent t ht] with x h
  rcases h with ⟨hl,hq,hk,hd,ha⟩
  exact annihilate ((energy_smooth hl hq hk).differentiableAt (by norm_num)) hl hq hk hd ha

lemma Passage.energySmooth (H : Passage P V F) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ 2 energy (H.path (t,F)) := by
  obtain ⟨hl,hq,hk,_⟩ := (H.tangent t ht).self_of_nhds
  exact energy_smooth hl hq hk

lemma Passage.thetaSmooth (H : Passage P V F) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ 1 theta (H.path (t,F)) := by
  obtain ⟨_,hq,hk,hd,_⟩ := (H.tangent t ht).self_of_nhds
  exact theta_smooth hq hk hd

lemma Passage.thetaDiff (H : Passage P V F) (t : ℝ) (ht : t ∈ Icc 0 1) :
    DifferentiableAt ℝ theta (H.path (t,F)) :=
  (H.thetaSmooth t ht).differentiableAt (by norm_num)

lemma Passage.continuousRate (H : Passage P V F) :
    ContinuousOn (rate theta H.path H.N F) (Icc 0 1) :=
  continuous_rate H.smooth H.energySmooth H.thetaSmooth
    (fun t ht => (H.motion t ht).self_of_nhds) H.normal

lemma Passage.smoothPsi (H : Passage P V F) (j : Fin H.n) (p : Plane)
    (hp : p ∈ cylinder H.a H.b) :
    ContDiffAt ℝ 1 psi (H.arc j p) :=
  psi_smooth (H.arcRegular j p hp).1 (H.arcRegular j p hp).2

lemma Passage.psiSize (H : Passage P V F) : |lineIntegral psi H.path F| ≤ 300/δ^7 := by
  have hd : 0 < δ := exterior_parameters.1
  have h := along_path H.smooth H.length (M := 1/δ^7) (by positivity) H.psiBound
  simpa only [lineIntegral, mul_one_div] using h

lemma Passage.rateSize (H : Passage P V F) : |pathRate H.path H.N F| ≤ 300/δ^12 := by
  have hd : 0 < δ := exterior_parameters.1
  have h := along_path H.smooth H.length (M := 1/δ^12) (by positivity) H.rateBound
  simpa only [pathRate, mul_one_div] using h

lemma Passage.formChange (H : Passage P V F) :
    |lineIntegral theta H.path F - lineIntegral psi H.path F| ≤ 300*ε/δ^15 := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 psi (H.path (t,F)) := by
    obtain ⟨_,hq,_⟩ := (H.tangent t ht).self_of_nhds
    exact psi_smooth hq (H.centeredRegular t ht)
  have hd : 0 < δ := exterior_parameters.1
  have he : 0 < ε := Cheb.step_bounds.1
  have h := along_path H.smooth H.length (M := ε/δ^15) (by positivity) H.perturbation
  rw [intervalIntegral.integral_sub (path_integrable H.smooth H.thetaSmooth)
    (path_integrable H.smooth hp), ← mul_div_assoc] at h
  exact h

lemma Passage.value (H : Passage P V F) :
    P F-F = σ * lineIntegral theta H.path F := by
  have he := passage_value H.smooth (fun t ht =>
    (H.energySmooth t ht).differentiableAt (by norm_num)) H.thetaDiff
    (fun t ht => (H.motion t ht).self_of_nhds)
  rw [← H.terminal.self_of_nhds, H.initial.self_of_nhds] at he
  exact he

lemma Passage.return_smooth (H : Passage P V F) : ContDiffAt ℝ 2 P F := by
  have h : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have he := (H.energySmooth 1 h).comp (1,F) (H.smooth 1 h)
  have h' : ContDiffAt ℝ 2 (fun x : ℝ => ((1 : ℝ),x)) F :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (he.comp F h').congr_of_eventuallyEq H.terminal

lemma Passage.derivative (H : Passage P V F) :
    HasDerivAt P (multiplier σ (pathRate H.path H.N F) H.b₀ H.b₁) F := by
  obtain ⟨hd,hd',_,hs⟩ := exterior_parameters
  have he : |σ*H.b₁| ≤ 1/2 := small_product hd hd' hs (n := 24) (by decide) H.terminalBound
  have hb : 1 - σ*H.b₁ ≠ 0 := ne_of_gt (by linarith [le_abs_self (σ*H.b₁)])
  exact passage_deriv H.smooth H.energySmooth H.thetaDiff H.motion H.normal H.continuousRate
    H.initial H.terminal H.ratio₀ H.ratio₁ hb

lemma Passage.nominal_derivative (H : Passage P V F) :
    HasDerivAt V (contourRate H.arc F) F :=
  (contour_deriv H.next H.smoothArc H.smoothPsi H.interior H.joined).congr_of_eventuallyEq H.test

lemma Passage.value_error (H : Passage P V F) :
    |Exterior.error (fun x => (P x - x)/σ) V F| < δ^39 := by
  have hd : 0 < δ := exterior_parameters.1
  have hs : σ ≠ 0 := Cheb.sigma_bounds.1.ne'
  unfold Exterior.error
  change |(P F-F)/σ - V F| < δ^39
  rw [H.value, mul_div_cancel_left₀ _ hs, H.test.self_of_nhds]
  calc
    _ ≤ |lineIntegral theta H.path F - lineIntegral psi H.path F| +
        |lineIntegral psi H.path F - contour H.arc F| := abs_sub_le _ _ _
    _ ≤ 300*ε/δ^15 + δ^40 := add_le_add H.formChange H.pathChange
    _ < δ^39 := by rw [step_eq]; exact value_budget hd small_tolerance

private lemma size_budget {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/1000) :
    300*d^1000/d^15 + 300/d^7 ≤ 1/d^9 := by
  have h₁ : d^1000 / d^15 ≤ 1 := by
    rw [div_le_one (pow_pos hd _)]
    exact pow_le_pow_of_le_one hd.le (hu.trans (by norm_num)) (by decide)
  have h₂ : 1 ≤ 1/d^7 := by
    rw [le_div_iff₀ (pow_pos hd _), one_mul]
    exact pow_le_one₀ hd.le (hu.trans (by norm_num))
  calc
    _ = 300*(d^1000/d^15) + 300*(1/d^7) := by ring
    _ ≤ 300*(1/d^7) + 300*(1/d^7) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)) _
    _ = 600 / d^7 := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (pow_pos hd _) (pow_pos hd _)]
      have h : d^9 ≤ d^7 / 1000 := absorb' hd hu (by decide)
      linarith only [h, pow_pos hd 7]

lemma Passage.ratio_bound (H : Passage P V F) : |H.b₁-H.b₀| ≤ 2*|σ|/δ^37 := by
  have hd : 0 < δ := exterior_parameters.1
  have hk : |lineIntegral theta H.path F| ≤ 1/δ^9 := calc
    _ ≤ |lineIntegral theta H.path F - lineIntegral psi H.path F| +
        |lineIntegral psi H.path F| := by simpa only [sub_zero] using
          (abs_sub_le (lineIntegral theta H.path F) (lineIntegral psi H.path F) 0)
    _ ≤ 300*ε/δ^15 + 300/δ^7 := add_le_add H.formChange H.psiSize
    _ ≤ _ := by rw [step_eq]; exact size_budget hd small_tolerance
  calc
    _ ≤ H.separation/δ^24 := H.sectionRatio
    _ ≤ (2*|P F-F|/δ^4)/δ^24 := div_le_div_of_nonneg_right H.sectionEnergy (pow_nonneg hd.le _)
    _ = (2*(|σ| * |lineIntegral theta H.path F|)/δ^4)/δ^24 := by rw [H.value, abs_mul]
    _ ≤ (2*(|σ| * (1/δ^9))/δ^4)/δ^24 := by gcongr
    _ = _ := by ring

/-- Positivity and the derivative estimate follow from the variational
identity for the passage and differentiation on the joined arcs. -/
theorem Passage.slope_error (H : Passage P V F) :
    0 < deriv P F ∧ |deriv (Exterior.error (fun x => (P x - x)/σ) V) F| < δ := by
  have hd : 0 < δ := exterior_parameters.1
  have hj : |pathRate H.path H.N F| ≤ 1/δ^13 :=
    H.rateSize.trans (length_budget hd small_tolerance (by decide))
  have he : |pathRate H.path H.N F - contourRate H.arc F| ≤ δ^35 := by
    refine H.areaChange.trans ?_
    rw [step_eq]
    exact (rate_budget hd small_tolerance).le
  exact displacement_deriv hd exterior_parameters.2.1 Cheb.sigma_bounds.1.ne'
    exterior_parameters.2.2.2 H.derivative H.nominal_derivative hj H.initialBound
    H.terminalBound H.ratio_bound he

/-- Local inversion of the signed height gives differentiability of the
unnormalized integral from differentiability of the normalized one. -/
lemma height_diff {I : ℝ → ℝ} {m i : ℝ} (hm : m ≠ 0) (hi : i ≠ 0)
    (hv : DifferentiableAt ℝ (Exterior.test I m i) F) :
    DifferentiableAt ℝ I (Exterior.height m i F) := by
  let h := Exterior.height m i F
  let inv := fun x : ℝ => Real.log (x/i) / m
  have hk : h/i = Real.exp (m*F) := mul_div_cancel_left₀ _ hi
  have hpos : 0 < h/i := by rw [hk]; exact Real.exp_pos _
  have eq : inv h = F := by
    unfold inv
    rw [hk, Real.log_exp, mul_div_cancel_left₀ _ hm]
  have h₁ : DifferentiableAt ℝ (fun x => x/i) h := differentiableAt_id.div_const i
  have hd : DifferentiableAt ℝ inv h := (h₁.log hpos.ne').div_const m
  have hcont : ContinuousAt (fun x : ℝ => x/i) h := continuousAt_id.div_const _
  have hlocal : ∀ᶠ x in 𝓝 h, I x = x * Exterior.test I m i (inv x) := by
    filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with x hx
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    have e : Exterior.height m i (inv x) = x := by
      unfold Exterior.height inv
      rw [mul_div_cancel₀ _ hm, Real.exp_log hx, mul_div_cancel₀ _ hi]
    rw [Exterior.test, e, mul_div_cancel₀ _ hx']
  rw [← eq] at hv
  exact (differentiableAt_id.mul (hv.comp h hd)).congr_of_eventuallyEq hlocal

open MeasureTheory in
/-- Continuity of the energy derivative on the compact cylinder
gives continuity of the derivative of the time integral. -/
lemma slice_smooth {A : Plane → ℝ} {a b F : ℝ}
    (ha : ∀ p ∈ cylinder a b, ContDiffAt ℝ 1 A p) (hf : F ∈ Ioo a b) :
    ContDiffAt ℝ 1 (fun x => ∫ t in (0 : ℝ)..1, A (t,x)) F := by
  let H := fun p => fderiv ℝ A p vertical
  have hc (p : Plane) (h : p ∈ cylinder a b) : ContinuousAt H p :=
    partial_continuous (ha p h) vertical
  have hs : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hu : IsCompact (cylinder a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hm⟩ := hu.exists_bound_of_continuousOn
    (fun p h => (hc p h).continuousWithinAt)
  have hd : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, H (t,x)) (Ioo a b) := by
    intro x hx
    have hn : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    apply ContinuousAt.continuousWithinAt
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hn] with y hy
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
      intro t ht
      exact ((hc _ ⟨hs ht,hy⟩).comp_of_eq
        (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
    · filter_upwards [hn] with y hy
      exact Eventually.of_forall (fun t ht => hm _ ⟨hs ht,hy⟩)
    · refine Eventually.of_forall (fun t ht => ?_)
      exact (hc _ ⟨hs ht,Ioo_subset_Icc_self hx⟩).comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl
  let W := fun x => ∫ t in (0 : ℝ)..1, A (t,x)
  have hi : ContDiffOn ℝ 1 W (Ioo a b) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    constructor
    · exact fun x hx => (slice_integral_deriv ha hx).differentiableAt.differentiableWithinAt
    · refine hd.congr ?_
      intro x hx
      exact (slice_integral_deriv ha hx).hasDerivWithinAt.derivWithin
        (isOpen_Ioo.uniqueDiffOn x hx)
  exact hi.contDiffAt (isOpen_Ioo.mem_nhds hf)

lemma Passage.nominal_smooth (H : Passage P V F) :
    ContDiffAt ℝ 1 V F := by
  have he (j : Fin H.n) : ContDiffAt ℝ 1 (lineIntegral psi (H.arc j)) F :=
    slice_smooth (fun p hp => pull_smooth (H.smoothArc j p hp) (H.smoothPsi j p hp)
      horizontal) H.interior
  have hh := ContDiffAt.sum (s := Finset.univ) (fun j _ => he j)
  exact hh.congr_of_eventuallyEq H.test

/-- The uniform comparison in the normalization of the counting theorem. -/
structure Comparison (R : Fin 7 → ℝ → ℝ) (k : Fin 6) (V : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 (R k.castSucc) x
  positive : 0 < deriv (R k.castSucc) x
  testSmooth : ContDiffAt ℝ 1 V x
  value : |Exterior.error (displacement σ R k) V x| < δ
  slope : |deriv (Exterior.error (displacement σ R k) V) x| < δ

variable {R : Fin 7 → ℝ → ℝ} {k : Fin 6} {x : ℝ}

lemma Comparison.displacement_smooth (h : Comparison R k V x) :
    ContDiffAt ℝ 1 (displacement σ R k) x :=
  (h.smooth.sub contDiffAt_id).div_const σ

lemma Comparison.error_smooth (h : Comparison R k V x) :
    ContDiffAt ℝ 1 (Exterior.error (displacement σ R k) V) x :=
  h.displacement_smooth.sub h.testSmooth

lemma Comparison.diffD (h : Comparison R k V x) :
    DifferentiableAt ℝ (displacement σ R k) x :=
  h.displacement_smooth.differentiableAt (by norm_num)

lemma Comparison.diffV (h : Comparison R k V x) : DifferentiableAt ℝ V x :=
  h.testSmooth.differentiableAt (by norm_num)

theorem compare_at (H : Nonempty (Passage (R k.castSucc) V x)) : Comparison R k V x := by
  obtain ⟨h⟩ := H
  have hu : δ^39 ≤ δ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (show 0 ≤ δ from exterior_parameters.1.le)
        (small_tolerance.trans (by norm_num)) (show 1 ≤ 39 by decide)
  exact ⟨h.return_smooth.of_le (by norm_num), h.slope_error.1,
    h.nominal_smooth, h.value_error.trans_le hu, h.slope_error.2⟩

/-- The band of energy labels need not be connected. -/
theorem compare_band {S : Set ℝ} (H : ∀ x ∈ S, Nonempty (Passage (R k.castSucc) V x)) :
    ∀ x ∈ S, Comparison R k V x :=
  fun x hx => compare_at (H x hx)

end Quartic75.ExteriorVariation
