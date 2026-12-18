import Quartic77.Upper.Exterior.SlopeAtlas
import Quartic77.Exterior.Fifteen
import Quartic77.Upper.Exterior.WholeWindow

/-! # Matching the derivative tests to the eight previously tested brackets -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open PK77.Cert (fi litF logOK logF slot)
open Low77.Bounds (Fit)
set_option autoImplicit false
set_option maxRecDepth 16384
variable {a b u v : ℤ} {x F : ℝ}

noncomputable abbrev windows := Quartic77.Exterior.certified.lower

theorem earlyFit (p : Early77.Cert.Probe a b u v) :
    Fit (fi u v) (Contact.height (MidChord.Poly.Model.val a)) := by
  have ht := (logF (Fine77.QF (litF a)) p.hz).add
    ((logF (PK77.Cert.kiF a).neg p.hk).div Fine77.mF (by decide +kernel))
  rw [Real.log_neg_eq_log] at ht
  exact ht

theorem lateFit (ht : 0 < PK77.Cert.tauR b)
    (hz : logOK (PK77.Cert.lit b) u) (hk : logOK (PK77.Cert.ti b) v) :
    Fit (fi u v) (PK77.F (PK77.Cert.ell b)) := by
  rw [PK77.F,PK77.Cert.b_ell ht]
  exact (logF (litF b) hz).add ((logF (PK77.Cert.tiF b) hk).div Fine77.mF (by decide +kernel))

theorem fit_lane {q : Lane} (hq : q.Points) {t : _root_.Dyadic.Box}
    (ht : Fit t x) (hs : slot t q.p.high q.a.low 2789000000000) :
    q.p.level ≤ x ∧ x ≤ q.a.level := by
  obtain ⟨hl,hr⟩ := hs.bounds ht
  exact ⟨hq.1.bounds.2.trans hl.le,hr.le.trans hq.2.1.bounds.1⟩

theorem F0fit : -10286378/10^8 ≤ Peak77.F0 ∧ Peak77.F0 ≤ -10286376/10^8 := by
  have ht := PK77.Cert.F0fit.range (-10286378) (-10286376) (10^8) (by decide +kernel)
  push_cast at ht
  constructor <;> linarith only [ht.1,ht.2]

structure Layout (a : Atlas) (ls : List Lane) : Prop where
  raw : a.Check
  checks : ∀ q ∈ ls, q.Check a
  fits : ∀ q ∈ ls, q.Matches windows
  cover : trace Lane.span ls a.first.t a.last.t
  nonempty : ls ≠ []
  first : a.first.high ≤ -304*27890000000
  last : -10286750*27890 ≤ a.last.low
  minor : a.CheckGate ⟨a.first.t,a.last.t,false,1⟩ false

variable {A : Atlas} {ls : List Lane}

theorem Layout.contains (C : Layout A ls) (hh : h F ∈ Peak77.Scalar.strip false) :
    l F ∈ Icc (Gate.place A.first.t) (Gate.place A.last.t) := by
  have ht := (nearby hh).1
  apply (in_height ht C.raw.1.left C.raw.2.1.left).mp
  change A.first.level ≤ F ∧ F ≤ A.last.level
  have hl := C.raw.1.bounds.2.trans (Mark.value_le C.first)
  have hr := (Mark.value_le C.last).trans C.raw.2.1.bounds.1
  change 4/10^6 < Peak77.F0-F ∧ Peak77.F0-F < 293/100 at hh
  unfold Mark.value at hl hr
  push_cast at hl hr
  constructor <;> linarith only [hl,hr,hh.1,hh.2,F0fit.1,F0fit.2]

theorem Layout.locate (C : Layout A ls) (ha : A.Sound) (hh : h F ∈ Peak77.Scalar.strip false)
    (he : |test F| ≤ Rise.dev) : ∃ i, h F ∈ Icc (windows.lo i) (windows.hi i) := by
  obtain ⟨q,hq,hu⟩ := trace_hit C.cover C.nonempty (C.contains hh)
  exact ⟨q.label,(C.checks _ hq).window ha (C.fits _ hq) hh he hu⟩

theorem Layout.exhaustive (C : Layout A ls) (ha : A.Sound) : windows.Exhaustive := by
  intro t hm he
  have hu : h (Peak77.F0-t) = t := sub_sub_cancel _ _
  rw [←hu] at hm he ⊢
  exact C.locate ha (Peak77.Scalar.launch_subset hm) he

theorem Layout.falling (C : Layout A ls) (ha : A.Sound) (hh : h F ∈ Peak77.Scalar.strip false) :
    Stack.target false F ≤ -Rise.dev := by
  obtain ⟨ht,hs⟩ := nearby hh
  have h₁ := Atlas.gate ha C.minor ht hs.self_of_nhds (C.contains hh)
  change Gate.place 1 ≤ -Stack.target false F at h₁
  linarith only [h₁,Rise.dev_small]

end Lower77.Box
