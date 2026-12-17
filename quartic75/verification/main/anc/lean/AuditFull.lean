import Quartic75

#check Full75.seventy_five
#print axioms Full75.seventy_five
#check Full75.seventy_five_images
#print axioms Full75.seventy_five_images

example : (75 : ℕ∞) ≤ (Quartic75.Dynamics.hyperbolicCycles Quartic75.field).encard :=
  Full75.seventy_five

#check Full75.seventy_five_disjoint
#print axioms Full75.seventy_five_disjoint

#check Full75.seventy_five_cycles
#print axioms Full75.seventy_five_cycles

#check Quartic75.degrees
#print axioms Quartic75.degrees

#check Quartic75.field_projective
#print axioms Quartic75.field_projective

example : Quartic75.polyX.totalDegree = 4 ∧ Quartic75.polyZ.totalDegree = 4 :=
  Quartic75.degrees

example : ∃ v : Fin 75 → Set (ℝ × ℝ), Function.Injective v ∧
    (∀ i, v i ∈ Quartic75.Dynamics.hyperbolicCycles Quartic75.field) ∧
    ∀ i j, i ≠ j → Disjoint (v i) (v j) :=
  Full75.seventy_five_disjoint
