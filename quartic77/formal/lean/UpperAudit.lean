import Quartic77.Upper.Detect.Conclusion
import Quartic77.Upper.TouchExclusion

/-! Scope of the orbit exclusions for the rational second example. -/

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

open Quartic77.Concrete in
example : exteriorImages.encard = 15 := exterior_exactly_15
#check Quartic77.Concrete.exterior_exactly_15
#print axioms Quartic77.Concrete.exterior_exactly_15
#check Quartic77.Concrete.exterior_eq_hyperbolic
#print axioms Quartic77.Concrete.exterior_eq_hyperbolic
