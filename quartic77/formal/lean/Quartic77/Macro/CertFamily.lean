import Quartic77.Macro.FirstFour
import Quartic77.Macro.CertNumbers

/-! # Ordering and separating the last seven macroscopic brackets -/
namespace Low77.Cert
open Turn Packed.Data Quartic77.Fixed
set_option autoImplicit false

def place : Fin 7 → Place := ![p5,p6,p7,p8,p9,p10,p11]
def sample : Fin 7 → Sample := ![j5,j6,j7,j8,j9,j10,j11]

theorem inside (i : Fin 7) : (place i).inside := by
  fin_cases i <;> decide +kernel

theorem spaced : ∀ i j : Fin 7, i < j → (place j).right + 10^77 ≤ (place i).right := by
  decide +kernel

noncomputable section
theorem order (i j : Fin 7) (h : i < j) :
    (place i).height + margin ≤ (place j).height - margin := by
  have hp : ((place j).right:ℝ)+(10:ℝ)^77 ≤ ((place i).right:ℝ) := by
    exact_mod_cast spaced i j h
  have hc : (place j).center + 1/1000 ≤ (place i).center := by
    simp only [Place.center,toR,base,Int.cast_pow,Int.cast_ofNat]
    linarith only [hp]
  have hr := rate (Place.mem (inside j)) (Place.mem (inside i)) (by linarith only [hc])
  unfold Place.height margin
  linarith only [hc,hr]

theorem g4_small : g4 ≤ -1 := by
  have h : Real.exp (g4/2) * Real.exp (g4/2) = 485/10000 := by
    rw [← Real.exp_add,show g4/2+g4/2=g4 by ring,exp_g4]
  have hp : Real.exp (g4/2) ≤ 1/2 := by nlinarith only [h]
  linarith only [hp,Real.add_one_le_exp (g4/2)]

theorem pairs (i : Fin 7) (hv : (sample i).done true) (hs : (sample i).done false) :
    HeightPair ((place i).height-margin) ((place i).height+margin) := by
  fin_cases i
  · exact (ready5.probe check5 hv hs).pair
  · exact (ready6.probe check6 hv hs).pair
  · exact (ready7.probe check7 hv hs).pair
  · exact (ready8.probe check8 hv hs).pair
  · exact (ready9.probe check9 hv hs).pair
  · exact (ready10.probe check10 hv hs).pair
  · exact (ready11.probe check11 hv hs).pair

theorem signed_seven (h : ∀ i, (sample i).done true ∧ (sample i).done false) :
    ∃ s : Center77.SignedWindows 7, ∀ i,
      1/10000 ≤ (s.window i).left ∧ (s.window i).right ≤ Chart.T-g4 := by
  let hp := fun i => pairs i (h i).1 (h i).2
  obtain ⟨s,hs⟩ := HeightPair.signed hp order
  refine ⟨s,fun i => ?_⟩
  rw [hs]
  have hh := height_range (Place.mem (inside i))
  change 1/10000 ≤ Chart.T-((place i).height+margin) ∧
    Chart.T-((place i).height-margin) ≤ Chart.T-g4
  unfold Place.height margin
  constructor <;> linarith only [T_strong,hh.1,hh.2,g4_small]

theorem signed_eleven (h : ∀ i, (sample i).done true ∧ (sample i).done false) :
    ∃ s : Center77.SignedWindows 11, ∀ i, 1/10000 ≤ (s.window i).left := by
  obtain ⟨s,hs⟩ := signed_seven h
  obtain ⟨u,hu⟩ := first_four
  have hd := s.apart u (fun i => (hs i).2) hu
  exact ⟨s.join u hd,s.all_join (P:=fun w => 1/10000 ≤ w.left) u hd
    (fun i => (hs i).1) (fun i => by linarith only [hu i,T_strong,g4_small])⟩

end
end Low77.Cert
