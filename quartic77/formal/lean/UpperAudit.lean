import Quartic77.Exact

/-! Exact count in the polynomial plane for the rational m=2789 example. -/

-- Each right-hand side must already be an unconditional theorem about this field.
open Quartic77 Quartic75.Dynamics in
example : (cycles Concrete.system).encard = 77 :=
  Concrete.exactly_77

open Quartic77 Quartic75.Dynamics in
example : {Γ : Set Plane | PeriodicOrbit Concrete.system Γ}.encard = 77 :=
  Concrete.periodic_exactly_77

open Quartic77 Quartic75.Dynamics in
example : {Γ : Set Plane | PeriodicOrbit Concrete.system Γ} = hyperbolicCycles Concrete.system :=
  Concrete.periodic_eq_hyperbolic

open Quartic77 in
example : ExactlyCycles (polyX Concrete.raw) (polyZ Concrete.raw) 77 :=
  Concrete.exactly_77_solutions

#check Quartic77.Concrete.exactly_77
#print axioms Quartic77.Concrete.exactly_77
#check Quartic77.Concrete.exactly_77_solutions
#print axioms Quartic77.Concrete.exactly_77_solutions
#check Quartic77.Concrete.periodic_eq_hyperbolic
#print axioms Quartic77.Concrete.periodic_eq_hyperbolic
#check Quartic77.Concrete.hyperbolic_exactly_77
#print axioms Quartic77.Concrete.hyperbolic_exactly_77
#check Quartic77.Concrete.periodic_exactly_77
#print axioms Quartic77.Concrete.periodic_exactly_77
#check Quartic77.Concrete.degrees
#print axioms Quartic77.Concrete.degrees
#check Quartic77.Concrete.at_most_77
#print axioms Quartic77.Concrete.at_most_77
#check Quartic77.Concrete.at_least_77
#print axioms Quartic77.Concrete.at_least_77

#check Quartic77.Concrete.periodic_decomposition
#print axioms Quartic77.Concrete.periodic_decomposition

#check Quartic77.Concrete.region_counts
#print axioms Quartic77.Concrete.region_counts

#print Quartic77.PeriodicSolution
#print Quartic77.ExactlyCycles

#check Quartic77.Concrete.exterior_exactly_15
#print axioms Quartic77.Concrete.exterior_exactly_15
#check Quartic77.Concrete.exterior_eq_hyperbolic
#print axioms Quartic77.Concrete.exterior_eq_hyperbolic

#check Quartic77.Upper.cover
#print axioms Quartic77.Upper.cover
#check Center77.Upper.divided_count
#print axioms Center77.Upper.divided_count
#check Full77.Upper.found_exact
#print axioms Full77.Upper.found_exact
#check Whole77.High.complete
#print axioms Whole77.High.complete
#check Lower77.Box.Lower.checked
#print axioms Lower77.Box.Lower.checked
#check Lower77.Box.Lower.regular
#print axioms Lower77.Box.Lower.regular
#check Quartic77.Upper.Detect.exterior
#print axioms Quartic77.Upper.Detect.exterior
#check Quartic77.Upper.Detect.Trace.scalar
#print axioms Quartic77.Upper.Detect.Trace.scalar
#check Quartic77.Upper.Detect.Trace.middle
#print axioms Quartic77.Upper.Detect.Trace.middle
#check Quartic77.Upper.Detect.Trace.high_capture
#print axioms Quartic77.Upper.Detect.Trace.high_capture
#check Lower77.Low.margins
#print axioms Lower77.Low.margins
#check Annular77.Access.regular
#print axioms Annular77.Access.regular

#check Quartic77.Upper.confined
#print axioms Quartic77.Upper.confined
#check Quartic77.Upper.side
#print axioms Quartic77.Upper.side
#check Quartic77.Upper.chart_loop
#print axioms Quartic77.Upper.chart_loop
#check Quartic77.Upper.Loop.section_unique
#print axioms Quartic77.Upper.Loop.section_unique
#check Quartic77.Upper.ChartLoop.few_x
#print axioms Quartic77.Upper.ChartLoop.few_x
#check Quartic77.Upper.ChartLoop.few_y
#print axioms Quartic77.Upper.ChartLoop.few_y
#check Quartic77.Upper.ChartLoop.length
#print axioms Quartic77.Upper.ChartLoop.length
#check Quartic77.Upper.ChartLoop.box_rate
#print axioms Quartic77.Upper.ChartLoop.box_rate
#check Quartic77.Upper.ChartLoop.box_length
#print axioms Quartic77.Upper.ChartLoop.box_length
#check Quartic77.Upper.ChartLoop.vanishes
#print axioms Quartic77.Upper.ChartLoop.vanishes
#check Quartic77.Upper.ChartLoop.oscJ
#print axioms Quartic77.Upper.ChartLoop.oscJ
#check Quartic77.Upper.clearance
#print axioms Quartic77.Upper.clearance
#check Quartic77.Upper.ChartLoop.safe
#print axioms Quartic77.Upper.ChartLoop.safe
#check Quartic77.Upper.Clear.Safe.lowerQ
#print axioms Quartic77.Upper.Clear.Safe.lowerQ
#check Quartic77.Upper.Clear.Safe.lowerK
#print axioms Quartic77.Upper.Clear.Safe.lowerK
#check Quartic77.Upper.Clear.Safe.lowerKs
#print axioms Quartic77.Upper.Clear.Safe.lowerKs
#check Quartic77.Upper.Clear.Safe.lowerH
#print axioms Quartic77.Upper.Clear.Safe.lowerH
#check Quartic77.Upper.Clear.Safe.floor
#print axioms Quartic77.Upper.Clear.Safe.floor
#check Quartic77.Upper.Clear.Safe.ceiling
#print axioms Quartic77.Upper.Clear.Safe.ceiling
#check Quartic77.Upper.ChartLoop.energy_osc
#print axioms Quartic77.Upper.ChartLoop.energy_osc
#check Quartic77.Upper.ChartLoop.regions
#print axioms Quartic77.Upper.ChartLoop.regions
#check Quartic77.Upper.ChartLoop.turn_cont
#print axioms Quartic77.Upper.ChartLoop.turn_cont
#check Quartic77.Upper.ChartLoop.turn_zero
#print axioms Quartic77.Upper.ChartLoop.turn_zero
#check Quartic77.Upper.Null.Rule.avoid
#print axioms Quartic77.Upper.Null.Rule.avoid
#check Quartic77.Upper.Tau.above
#print axioms Quartic77.Upper.Tau.above
#check Full77.Touch.ka_negative
#print axioms Full77.Touch.ka_negative
#check Full77.Touch.speed_size
#print axioms Full77.Touch.speed_size
#check Full77.Touch.comparison
#print axioms Full77.Touch.comparison
#check Full77.Touch.mean_pos
#print axioms Full77.Touch.mean_pos
#check Full77.Touch.avoid
#print axioms Full77.Touch.avoid
