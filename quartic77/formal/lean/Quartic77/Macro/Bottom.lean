import Quartic77.Macro.SmallMass
import Quartic77.Macro.LOShift
import Quartic77.Macro.HeightWindows
import Quartic77.Exterior.WallApprox
import Quartic77.Flow.Twenty

/-! # The first two low brackets on each side of the cut -/
namespace Low77
open Quartic77.Fixed Set
noncomputable section
variable {F : ℝ}

theorem early (hl : -30 ≤ F) (hr : F ≤ -5) : Low F :=
  low_of (by linarith only [hl]) ((tiny_of_low hr).trans (by norm_num))

theorem Low.value_band (h : Low F) :
    |test F - (-534122 - 185764*F + ref F - total D false F)| ≤ 280 := by
  have hh := abs_le.mp (cut_approx h.good h.floor
    (by linarith only [Real.add_one_le_exp F,h.ceiling]) h.loc')
  have hu := abs_le.mp (Mid.smallU h).1
  have hs := shift_bounds h
  rw [abs_le,h.good.value']
  constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2,hs.1,hs.2]

theorem Low.slope_band (h : Low F) :
    -70 ≤ deriv test F / 2789 + ref F - (total D false F - total A false F) ∧
    deriv test F / 2789 + ref F - (total D false F - total A false F) ≤ -63 := by
  have hh : 64 ≤ correction F ∧ correction F ≤ 69 := slope_bounds h
  have hu := abs_le.mp (Mid.smallU h).2
  rw [h.good.slope']
  constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2]

theorem bottom (hl : -30 ≤ F) (hr : F ≤ -5) :
    (-1046000 - 185764*F + ref F ≤ test F ∧ test F ≤ -1045000 - 185764*F + ref F) ∧
    (-71 ≤ deriv test F / 2789 + ref F ∧ deriv test F / 2789 + ref F ≤ -62) := by
  have h := early hl hr
  have hv := abs_le.mp h.value_band
  have hp := h.slope_band
  obtain ⟨hm,hd⟩ := Mid.smallW h (tiny_of_low hr)
  obtain ⟨ha,hb⟩ := abs_le.mp hd
  constructor
  · constructor <;> linarith only [hv.1,hv.2,hm.1,hm.2]
  · constructor <;> linarith only [hp.1,hp.2,ha,hb]

theorem sign_ten : 1 ≤ test (-10) := by
  have h := (bottom (F:=-10) (by norm_num) (by norm_num)).1.1
  linarith only [h,ref_small (F:=-10) le_rfl]

theorem first : HeightPair (-30) (-10) := by
  refine HeightPair.up (by norm_num) (fun _ h => (early h.1 (by linarith only [h.2])).good)
    ?_ sign_ten ?_
  · have h := (bottom (F:=-30) le_rfl (by norm_num)).1.2
    linarith only [h,ref_large]
  · intro F h ht
    have hp := bottom h.1 (by linarith only [h.2])
    linarith only [hp.1.1,hp.2.1,(abs_le.mp ht).2,h.2]

theorem second : HeightPair (-10) (-5) := by
  refine HeightPair.down (by norm_num) (fun _ h => (early (by linarith only [h.1]) h.2).good)
    sign_ten ?_ ?_
  · have h := (bottom (F:=-5) (by norm_num) le_rfl).1.2
    linarith only [h,ref_neg (-5)]
  · intro F h _
    have hp := (bottom (by linarith only [h.1]) h.2).2.2
    linarith only [hp,ref_small h.1]

theorem first_two :
    ∃ s : Center77.SignedWindows 2, ∀ i, 1/10000 ≤ (s.window i).left := by
  let L : Fin 2 → ℝ := ![-30,-10]
  let R : Fin 2 → ℝ := ![-10,-5]
  have hp (i : Fin 2) : HeightPair (L i) (R i) := by
    fin_cases i
    · exact first
    · exact second
  obtain ⟨s,hs⟩ := HeightPair.signed hp (by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h; norm_num [L,R])
  refine ⟨s,fun i => ?_⟩
  rw [hs]
  change 1/10000 ≤ Chart.T - R i
  have h : R i ≤ -5 := by fin_cases i <;> norm_num [R]
  linarith only [h,Center77.Shape.T_floor]

open Quartic75.Dynamics in
theorem twenty_four_images :
    ∃ f : Bool × Fin 12 → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Center77.Region i.1 (f i) := by
  obtain ⟨s,h⟩ := first_two
  exact Center77.extendTen s h

end
end Low77
