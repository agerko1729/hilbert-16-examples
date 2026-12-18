import Quartic77

-- Hypothesis-free conclusions for one field.
-- These two type checks would fail if the bounds required extra inputs.
example : (77 : ℕ∞) ≤ (Quartic75.Dynamics.hyperbolicCycles Quartic77.Concrete.system).encard :=
  Quartic77.Concrete.at_least_77
example : Quartic77.HasQuarticWithCycles 77 := Quartic77.quartic_example_77
#check Quartic77.Concrete.at_least_77
#print axioms Quartic77.Concrete.at_least_77
#check Quartic77.Concrete.limit_cycles_77
#print axioms Quartic77.Concrete.limit_cycles_77
#check Quartic77.Concrete.disjoint_cycles_77
#print axioms Quartic77.Concrete.disjoint_cycles_77
#check Quartic77.quartic_example_77
#print axioms Quartic77.quartic_example_77
#check Quartic77.Concrete.clipped_42
#print axioms Quartic77.Concrete.clipped_42
#check Quartic77.Exterior.fifteen
#print axioms Quartic77.Exterior.fifteen
#check Full77.twenty
#print axioms Full77.twenty

-- These definitions depend only on Mathlib.
#print Quartic77.evaluatePair
#print Quartic77.PeriodicSolution
#print Quartic77.HasQuarticWithCycles

-- Field identities and intermediate lemmas, including conditional implications.
#check Quartic77.Concrete.degrees
#print axioms Quartic77.Concrete.degrees
#check Quartic77.Concrete.eps_eq
#print axioms Quartic77.Concrete.eps_eq
#check Quartic77.Concrete.system_projective
#print axioms Quartic77.Concrete.system_projective
#check Quartic77.Concrete.system_lipschitz
#print axioms Quartic77.Concrete.system_lipschitz
#check Quartic77.Concrete.tangency
#print axioms Quartic77.Concrete.tangency
#check Quartic77.Concrete.K_factor
#print axioms Quartic77.Concrete.K_factor
#check Quartic77.Concrete.moment_integral
#print axioms Quartic77.Concrete.moment_integral
#check Quartic77.Concrete.t0_eq_calibrated
#print axioms Quartic77.Concrete.t0_eq_calibrated
#check Quartic77.Concrete.reference_eq_target
#print axioms Quartic77.Concrete.reference_eq_target
#check Quartic77.Tangency.forty_models
#print axioms Quartic77.Tangency.forty_models
#check Quartic77.Tangency.forty_transfer
#print axioms Quartic77.Tangency.forty_transfer
#check Quartic77.Count.with_models
#print axioms Quartic77.Count.with_models
#check Quartic77.Concrete.count_of_returns
#print axioms Quartic77.Concrete.count_of_returns
#check Quartic77.Chord.signedTen
#print axioms Quartic77.Chord.signedTen
#check Center77.twenty_images
#print axioms Center77.twenty_images
#check Center77.twenty
#print axioms Center77.twenty
#check Quartic77.Concrete.at_least_28
#print axioms Quartic77.Concrete.at_least_28
#check Quartic77.Exterior.six
#print axioms Quartic77.Exterior.six
#check Full77.twenty_images_of_evidence
#print axioms Full77.twenty_images_of_evidence
#check Quartic77.Concrete.lower_of_remaining
#print axioms Quartic77.Concrete.lower_of_remaining
#check Quartic77.Concrete.at_least_34
#print axioms Quartic77.Concrete.at_least_34
#check Full77.period_checked
#print axioms Full77.period_checked
