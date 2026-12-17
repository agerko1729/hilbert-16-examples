import Quartic75.Flow.LMData
import Quartic75.Tangency.DYCertified

/-! # Stability of the seven signs and slopes in the deficit coordinate -/

noncomputable section
namespace Cap75.Nominal
open Quartic75 Set
open Quartic75.ChordSigns (lower upper)
set_option autoImplicit false
set_option exponentiation.threshold 512

def test (h : ℝ) := Dyadic.ChordForm.chord (a * Real.sqrt h)
def lo (j : Fin 7) := (lower j)^2
def hi (j : Fin 7) := (upper j)^2
def sign (j : Fin 7) : ℝ := ChordSigns.sign (ChordSigns.positive j)

theorem windows (j : Fin 7) : 2/1000 < lo j ∧ lo j < hi j ∧ hi j < 37 := by
  obtain ⟨hl,hm,hr⟩ := ChordSigns.coordinates j
  unfold lo hi
  have hp : 0 < lower j := lt_trans (by positivity) hl
  refine ⟨?_,pow_lt_pow_left₀ hm hp.le (by decide),?_⟩
  · nlinarith only [hl]
  · nlinarith only [hp.trans hm,hr]

theorem separated {j k : Fin 7} (h : j < k) : hi k < lo j := by
  have hm : upper k < lower j := by
    simpa only [one_mul] using ChordSigns.small_separation (show (0:ℝ)<1 by norm_num) h
  obtain ⟨hl,hr,_⟩ := ChordSigns.coordinates k
  exact pow_lt_pow_left₀ hm (by linarith only [hl,hr]) (by decide)

theorem launch {j : Fin 7} {h : ℝ} (hh : h ∈ Icc (lo j) (hi j)) :
    h ∈ Ioo (2/1000:ℝ) 37 :=
  ⟨(windows j).1.trans_le hh.1,hh.2.trans_lt (windows j).2.2⟩

private theorem abs_sign (j : Fin 7) : |sign j| = 1 := by
  unfold sign ChordSigns.sign
  cases ChordSigns.positive j <;> norm_num

/-- Multiplication by a² changes the logarithmic energy slope to the
    slope in the scaled deficit h. -/
theorem margins (j : Fin 7) :
    sign j * test (lo j) < -(1/10^394) ∧
    1/10^394 < sign j * test (hi j) ∧
    ∀ h ∈ Icc (lo j) (hi j), 1/10^389 < sign j * deriv test h := by
  have hu {u : ℝ} (hx : u ∈ Ioo (1/20:ℝ) 6) : u ∈ Ioo 0 6 :=
    ⟨lt_trans (by positivity) hx.1,hx.2⟩
  obtain ⟨hl,hr,hd⟩ := ChordSigns.small_margins a_pos a_bounds.2 Dyadic.Result.enclosed
    (fun _ hx => (Actual.expansion.bounds (hu hx)).1.le)
    (fun _ hx => (Actual.expansion.bounds (hu hx)).2.le) j
  obtain ⟨hlo,hab,hhi⟩ := ChordSigns.coordinates j
  have hp : 0 < lower j := lt_trans (by positivity) hlo
  have hp' := hp.trans hab
  refine ⟨?_,?_,?_⟩
  · simpa only [test,lo,Real.sqrt_sq hp.le,sign] using hl
  · simpa only [test,hi,Real.sqrt_sq hp'.le,sign] using hr
  intro h hh
  have hh' : 0 < h := lt_trans (by positivity) (launch hh).1
  have hs := Real.sqrt_pos.mpr hh'
  have hx : Real.sqrt h ∈ Icc (lower j) (upper j) := by
    have h₁ := Real.sqrt_le_sqrt hh.1
    have h₂ := Real.sqrt_le_sqrt hh.2
    rw [lo,Real.sqrt_sq hp.le] at h₁
    rw [hi,Real.sqrt_sq hp'.le] at h₂
    exact ⟨h₁,h₂⟩
  have hv : a * Real.sqrt h ∈ Ioo 0 (6*a) :=
    ⟨mul_pos a_pos hs,by rw [mul_comm 6]; exact mul_lt_mul_of_pos_left (hx.2.trans_lt hhi) a_pos⟩
  have H := (Actual.expansion.deriv_sum hv).1.hasDerivAt.comp h
    ((Real.hasDerivAt_sqrt hh'.ne').const_mul a)
  have he : sign j * deriv test h =
      sign j * deriv Dyadic.ChordForm.chord (a * Real.sqrt h) / (2*(a*Real.sqrt h)) * a^2 := by
    change HasDerivAt test _ h at H
    rw [H.deriv]
    field_simp [a_pos.ne',hs.ne']
  rw [he]
  have ha : 1/10^44 ≤ a^2 := by
    have ha' := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/10^22) a_bounds.1.le 2
    linarith only [ha']
  calc
    1/10^389 = (1/10^345:ℝ) * (1/10^44) := by norm_num
    _ ≤ (1/10^345) * a^2 := mul_le_mul_of_nonneg_left ha (by positivity)
    _ < _ := mul_lt_mul_of_pos_right (hd _ hx) (pow_pos a_pos _)

variable {D : ℝ → ℝ}

private theorem signed_error (j : Fin 7) {x y : ℝ} (h : |x-y| ≤ 1/10^400) :
    |sign j*x - sign j*y| ≤ 1/10^400 := by
  rw [← mul_sub,abs_mul,abs_sign,one_mul]
  exact h

/-- Comparing the displacement and its first derivative on the launch
    domain is enough to give a simple zero in every prescribed window. -/
theorem stable_window (hd : ∀ h ∈ Ioo (2/1000:ℝ) 37, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |D h - test h| ≤ 1/10^400)
    (h₁ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |deriv D h - deriv test h| ≤ 1/10^400)
    (j : Fin 7) :
    ∃ h ∈ Ioo (lo j) (hi j), D h = 0 ∧ deriv D h ≠ 0 ∧
      ∀ x ∈ Icc (lo j) (hi j), D x = 0 → x = h := by
  obtain ⟨hl,hr,hs⟩ := margins j
  have hm := (windows j).2.1
  have hleft := abs_le.mp (signed_error j (h₀ _ (launch ⟨le_rfl,hm.le⟩)))
  have hright := abs_le.mp (signed_error j (h₀ _ (launch ⟨hm.le,le_rfl⟩)))
  have hl' : sign j * D (lo j) < 0 := by linarith only [hl,hleft.2]
  have hr' : 0 < sign j * D (hi j) := by linarith only [hr,hright.1]
  have slopes (h) (hh : h ∈ Icc (lo j) (hi j)) : 0 < sign j * deriv D h := by
    have he := (abs_le.mp (signed_error j (h₁ h (launch hh)))).1
    linarith only [he,hs h hh]
  have hc : ContinuousOn D (Icc (lo j) (hi j)) :=
    fun h hh => (hd h (launch hh)).continuousAt.continuousWithinAt
  have mono : StrictMonoOn (fun h => sign j * D h) (Icc (lo j) (hi j)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul hc)
    intro h hh
    change 0 < deriv (fun y => sign j * D y) h
    rw [((hd h (launch (interior_subset hh))).hasDerivAt.const_mul (sign j)).deriv]
    exact slopes h (interior_subset hh)
  obtain ⟨h,hh,he⟩ := Exterior.exists_zero hm hc hl' hr'
  have hh' := Ioo_subset_Icc_self hh
  refine ⟨h,hh,he,?_,?_⟩
  · intro hz
    have hv := slopes h hh'
    rw [hz,mul_zero] at hv
    exact lt_irrefl _ hv
  · intro x hx hz
    apply mono.injOn hx hh'
    simp only [hz,he]

theorem stable_seven (hd : ∀ h ∈ Ioo (2/1000:ℝ) 37, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |D h - test h| ≤ 1/10^400)
    (h₁ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |deriv D h - deriv test h| ≤ 1/10^400) :
    ∃ q : Fin 7 → ℝ, Function.Injective q ∧ ∀ j,
      q j ∈ Ioo (2/1000:ℝ) 37 ∧ D (q j) = 0 ∧ deriv D (q j) ≠ 0 := by
  choose q hw hz hs _ using stable_window hd h₀ h₁
  have ha : StrictAnti q := fun j k hjk => (hw k).2.trans ((separated hjk).trans (hw j).1)
  exact ⟨q,ha.injective,fun j => ⟨launch (Ioo_subset_Icc_self (hw j)),hz j,hs j⟩⟩

#print axioms margins
#print axioms stable_seven
end Cap75.Nominal

