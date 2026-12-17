import Quartic77.Upper.Chord.ArcEnvelope
import Quartic77.Upper.Chord.ArcFlux

/-! # Verification of the two approximate wall contacts -/
namespace Low77.Arc
open Quartic77.Packed
variable {u : ℝ} {a : Knot} {p : Line} {n b : ℕ}

def Knot.grid (a : Knot) (n : ℕ) (p : Line) : Grid :=
  ⟨3*n+30,1+2*max p.length (max (max a.z.length a.p.length) (max a.U.length a.W.length))⟩

def Knot.close (a : Knot) (n b : ℕ) (p : Line) : Prop :=
  let g := a.grid n p
  let h := linear g n
  let s := h p
  Range n [a.z] 4 150 100 ∧ Range n [a.p] (-2) 2 1 ∧
    (h a.z-calcQ n s).Small b ∧ (h a.p-calcK n s).Small b ∧
    (h a.U-calcX n s true).Small b ∧ (h a.W-calcX n s false).Small b
  deriving Decidable

theorem Knot.tight (hc : a.close n b p) (hu : |u| ≤ 1) : Closeness a n u (lin n p u) (1/2^b) := by
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  let g := a.grid n p
  have h (t : Line) := linear_fit g n t u
  obtain ⟨hl,hr,h₁,h₂,h₃,h₄⟩ := hc
  refine ⟨((h a.z).sub (calcQ_fit n (h p) hu)).small hv hu h₁,
    ((h a.p).sub (calcK_fit n (h p) hu)).small hv hu h₂,?_,?_,?_⟩
  · intro i
    cases i
    · exact ((h a.W).sub (calcX_fit n (h p) hu false)).small hv hu h₄
    · exact ((h a.U).sub (calcX_fit n (h p) hu true)).small hv hu h₃
  · have ht := (hl.bounds hv hu).1
    rw [line_pack] at ht
    norm_num at ht
    exact ht
  · have ht := hr.bounds hv hu
    rw [line_pack] at ht
    norm_num at ht
    exact abs_le.mpr ht

def flux (n : ℕ) (p c : Line) :=
  let g : Grid := ⟨7*n+42,1+7*max p.length c.length⟩
  let s := linear g n p
  calcDen n s * exactP g n (Quartic77.Packed.diff [c]) -
    calcNum n s * exactP g n (Quartic77.Packed.diff [p])

theorem line_der (n : ℕ) (p : Line) (u : ℝ) :
    HasDerivAt (lin n p) (val n (Quartic77.Packed.diff [p]) 0 u) u := by
  rw [←funext (line_pack n p)]
  exact val_der n [p] 0 u

theorem flux_fit (hu : |u| ≤ 1) (n : ℕ) (p c : Line) :
    Fits 0 u (flux n p c)
    (denW (lin n p u)*deriv (lin n c) u-numW (lin n p u)*deriv (lin n p) u) := by
  let g : Grid := ⟨7*n+42,1+7*max p.length c.length⟩
  have hp := linear_fit g n p u
  have ha (f : Line) := Fits.exactP g n (Quartic77.Packed.diff [f]) 0 u
  rw [(line_der n c u).deriv,(line_der n p u).deriv]
  exact ((calcDen_fit n hp hu).mul (ha c) (by norm_num) hu).sub
    ((calcNum_fit n hp hu).mul (ha p) (by norm_num) hu)

def wallTest (n b : ℕ) (p c : Line) (l : Cert.Logs) : Prop :=
  pointOK n b p c l ∧ (flux n p c).Small b
  deriving Decidable

theorem wall_test {c : Line} {l : Cert.Logs} (ht : wallTest n b p c l)
    (hr : ∀ u ∈ unit, lin n p u ∈ wallBand) (hu : |u| ≤ 1) :
    |wall (lin n p u)-lin n c u| ≤ 2*10^8/2^b := by
  let f := fun y => wall (lin n p y)-lin n c y
  let s := fun y => numW (lin n p y)/denW (lin n p y)*deriv (lin n p) y - deriv (lin n c) y
  have hd (t : ℝ) (h : t ∈ unit) : HasDerivWithinAt f (s t) unit t := by
    have hh := wall_range (hr t h)
    exact (((wall_has hh.1 hh.2.1).comp t (line_der n p t).differentiableAt.hasDerivAt).sub
      (line_der n c t).differentiableAt.hasDerivAt).hasDerivWithinAt
  have he (t : ℝ) (h : t ∈ unit) : ‖s t‖ ≤ 10^8/2^b := by
    have hl := (wall_range (hr _ h)).2.2
    have hp : 0 < denW (lin n p t) := (by norm_num : (0:ℝ)<1/10^8) |>.trans_le hl
    have ha := (flux_fit (abs_le.mpr h) n p c).small (by norm_num) (abs_le.mpr h) ht.2
    unfold s
    rw [Real.norm_eq_abs,div_mul_eq_mul_div,div_sub' hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
    refine (div_le_div₀ (by positivity) ha (by norm_num) hl).trans_eq ?_
    ring
  have ha := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (show (0:ℝ) ∈ unit by norm_num [unit]) (abs_le.mp hu)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at ha
  have hb : |f u-f 0| ≤ 10^8/2^b := ha.trans (mul_le_of_le_one_right (by positivity) hu)
  have hc : |f 0| ≤ 10^8/2^b := point_sound ht.1
  change |f u| ≤ _
  rw [show (2:ℝ)*10^8/2^b = 10^8/2^b + 10^8/2^b by ring]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hb)).trans (add_le_add_right hc _)

end Low77.Arc
