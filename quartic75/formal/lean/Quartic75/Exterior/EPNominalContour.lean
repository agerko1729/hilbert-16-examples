import Quartic75.Exterior.EPNominalAngles

/-! # Signed contour formulas for the two peak charts -/
namespace Peak75.Nominal
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {s t h : ℝ}

private theorem Curve.split (P : Curve) (x y z : ℝ) :
    (∫ s in x..z, -P.pull s) = (∫ s in x..y, -P.pull s) + (∫ s in y..z, -P.pull s) :=
  (intervalIntegral.integral_add_adjacent_intervals
    (P.pull_cont.neg.intervalIntegrable x y) (P.pull_cont.neg.intervalIntegrable y z)).symm

namespace Graph

private theorem end_pot {j : Bool} (D : Graph j h) (F a b : ℝ) :
    D.curve.pot F a b (2*π) = D.curve.pot F a b 0 := by
  unfold Curve.pot Curve.z
  change a*prim (uD F) (Aux.Q (D.u _) (D.w _)) -
    b*prim (wD F) (Aux.Q (D.u _) (D.w _)) - base (D.u _) (D.w _) = _
  rw [D.end_eq.1,D.end_eq.2]
  rfl

theorem upper_integral (D : Graph true h) :
    (∫ s in 0..2*π, -D.curve.pull s) = test true h := by
  have ha := D.curve.arc Real.pi_pos.le (fun t ht => D.first_up ht)
  have hb := D.curve.arc (show π ≤ 2*π by linarith only [Real.pi_pos]) (fun t ht => D.last_up ht)
  rw [D.curve.split 0 π (2*π),ha,hb,D.end_pot]
  change _ = upper (F0-h) (Nominal.turns (F0-h)).1 (Nominal.turns (F0-h)).2
  rw [D.turns.eq]
  change _ = -2*(∫ z in D.curve.z 0..D.curve.z π, uD (F0-h) z)
  rw [prim_diff (uD_cont _) (show 0 < D.curve.z 0 from (D.pos _).1)
    (show 0 < D.curve.z π from (D.pos _).1)]
  unfold Curve.pot
  ring

private theorem wall_pot (D : Graph false h) (F a b : ℝ) (hs : D.y s ≤ 0) :
    D.curve.pot F a b s =
      a*prim (uD F) (Q (D.x s)) - b*prim (wD F) (Q (D.x s)) - wallBase (D.x s) := by
  unfold Curve.pot Curve.z
  change a*prim (uD F) (Aux.Q (D.u s) (D.w s)) -
    b*prim (wD F) (Aux.Q (D.u s) (D.w s)) - base (D.u s) (D.w s) = _
  rw [(D.wall hs).1,(D.wall hs).2]
  rfl

theorem lower_integral (D : Graph false h) (hh : 0 < h) :
    (∫ i in 0..2*π, -D.curve.pull i) = test false h := by
  obtain ⟨s,t,m⟩ := D.slices hh
  have ha := D.curve.arc Real.pi_pos.le (fun i hi => D.first_down hi)
  have hb := D.curve.arc m.first.le (fun i hi => D.last_down
    ⟨hi.1,hi.2.trans (m.middle.trans m.last).le⟩ (m.first_arc i hi))
  have hc := D.curve.arc m.last.le (fun i hi => D.last_down
    ⟨(m.first.trans m.middle).le.trans hi.1,hi.2⟩ (m.last_arc i hi))
  have hd : (∫ i in s..t, -D.curve.pull i) =
      ∫ x in D.x t..D.x s, Dyadic.ChordForm.wallPsi x := by
    rw [intervalIntegral.integral_neg,D.curve.wall m.middle.le (fun i hi => D.wall (m.wall i hi)),
      intervalIntegral.integral_symm,neg_neg]
    rfl
  rw [D.curve.split 0 π (2*π),D.curve.split π s (2*π),D.curve.split s t (2*π),
    ha,hb,hc,hd,D.end_pot,D.wall_pot _ _ _ (m.wall s ⟨le_rfl,m.middle.le⟩),
    D.wall_pot _ _ _ (m.wall t ⟨m.middle.le,le_rfl⟩)]
  change _ = lower (F0-h) (Nominal.turns (F0-h)).1 (Nominal.turns (F0-h)).2
    (contacts (F0-h)).1 (contacts (F0-h)).2
  rw [D.turns.eq,m.contacts.eq]
  have h₁ : 0 < D.curve.z 0 := (D.pos _).1
  have h₂ : 0 < D.curve.z π := (D.pos _).1
  have h₃ := m.contacts.left.1
  have h₄ := m.contacts.right.1
  change _ = lower (F0-h) (D.curve.z 0) (D.curve.z π) (D.x t) (D.x s)
  rw [lower,prim_diff (uD_cont _) h₁ h₂,prim_diff (uD_cont _) h₄ h₂,
    prim_diff (uD_cont _) h₁ h₃,prim_diff (wD_cont _) h₃ h₄]
  unfold Curve.pot
  ring

theorem integral {j : Bool} (D : Graph j h) (hh : 0 < h) :
    (∫ s in 0..2*π, -D.curve.pull s) = test j h := by
  cases j
  · exact D.lower_integral hh
  · exact D.upper_integral

#print axioms integral
end Graph
end
end Peak75.Nominal

