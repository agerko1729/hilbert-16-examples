import Quartic77.Macro.EllipseMass
import Quartic77.Macro.Levels
import Quartic77.Macro.LOTest

/-! # Small-height reduction of the two integrals -/
namespace Low77
open Quartic77.Fixed Set MeasureTheory
noncomputable section
variable {F : ℝ}

def total (f : Bool → ℝ → ℝ → ℝ) (i : Bool) (F : ℝ) :=
  ∫ s in X i (x false F)..X i (x true F), f i F s

theorem diff_mass_eq {f : Bool → ℝ → ℝ → ℝ} (hc : ∀ i, Continuous (f i F)) :
    diff (mass f F) F = total f true F - total f false F := by
  have h (i : Bool) := intervalIntegral.integral_add_adjacent_intervals
    ((hc i).intervalIntegrable (μ:=volume) 0 (X i (x false F)))
    ((hc i).intervalIntegrable (X i (x false F)) (X i (x true F)))
  unfold total diff mass
  linarith only [h false,h true]

theorem Good.value' (hf : Good F) :
    test F = diff cut F + ref F + shift true F - shift false F + total D true F - total D false F := by
  rw [hf.value,diff_mass_eq (fun i => Ds_cont i F)]
  ring

def correction (F : ℝ) := shift true F - shift false F + diff (fun t => (Data.g:ℝ)/Q t) F

theorem Good.slope' (hf : Good F) :
    deriv test F / 2789 = -ref F - correction F +
      (total A true F - total D true F) + (total D false F - total A false F) := by
  rw [hf.slope_eq,hf.value',diff_mass_eq (fun i => As_cont i F),Chart.m_eq,correction]
  ring

namespace Mid

theorem int_diff {f g : ℝ → ℝ} {M u v : ℝ} (ho : u ≤ v)
    (hf : IntervalIntegrable f volume u v) (hg : IntervalIntegrable g volume u v)
    (hn : ∀ s ∈ Icc u v, |f s-g s| ≤ M) :
    |(∫ s in u..v, f s) - (∫ s in u..v, g s)| ≤ M*(v-u) := by
  rw [← intervalIntegral.integral_sub hf hg]
  exact integral_bound ho hn

theorem smallU (h : Low F) : |total D true F| ≤ 191 ∧ |total A true F-total D true F| ≤ 1 := by
  obtain ⟨ul,ur⟩ := u_minus (h.loc' false)
  obtain ⟨vl,vr⟩ := u_plus (h.loc' true)
  have ho : X true (x false F) ≤ X true (x true F) := by linarith only [ur,vl]
  have hb (s : ℝ) (hs : s ∈ Icc (X true (x false F)) (X true (x true F))) :
      1/100 ≤ B true s ∧ Real.exp F ≤ 985/1000 * B true s := by
    have hh := B_end.trans (B_down (u:=s) (abs_le.mpr
      ⟨by linarith only [ul,hs.1],hs.2.trans vr⟩))
    constructor <;> linarith only [hh,h.ceiling]
  have hd := int_diff ho ((Ds_cont true F).intervalIntegrable _ _) (U_int ul vr ho)
    (fun s hs => D_approx (hb s hs).1 (hb s hs).2)
  have ha := int_diff ho ((As_cont true F).intervalIntegrable _ _)
    ((Ds_cont true F).intervalIntegrable _ _) (fun s hs => AD_small (hb s hs).1 (hb s hs).2)
  have hm := u_mass (h.loc' false) (h.loc' true)
  unfold total
  constructor
  · have ht := Cap77.Geom.plus hd hm
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith only [ul,vr])
  · exact ha.trans (by linarith only [ul,vr])

theorem smallW (h : Low F) (ht : Real.exp F ≤ 1/100) :
    (511299 ≤ total D false F ∧ total D false F ≤ 511501) ∧
    |total D false F-total A false F| ≤ 1 := by
  obtain ⟨ul,ur⟩ := w_minus (h.loc' false)
  obtain ⟨vl,vr⟩ := w_plus (h.loc' true)
  have ho : X false (x false F) ≤ X false (x true F) := by linarith only [ul,vl]
  have hb (s : ℝ) : 1/100 ≤ B false s ∧ Real.exp F ≤ 985/1000 * B false s := by
    constructor <;> linarith only [B_low s,ht]
  have hd := int_diff ho ((Ds_cont false F).intervalIntegrable _ _) (Prim.cont.intervalIntegrable _ _)
    (fun s _ => D_approx (hb s).1 (hb s).2)
  have ha := int_diff ho ((As_cont false F).intervalIntegrable _ _)
    ((Ds_cont false F).intervalIntegrable _ _) (fun s _ => AD_small (hb s).1 (hb s).2)
  have hm := w_mass (h.loc' false) (h.loc' true)
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  unfold total
  constructor
  · constructor <;> linarith only [hd₁,hd₂,ur,vr,hm.1,hm.2]
  · rw [abs_sub_comm]
    exact ha.trans (by linarith only [ur,vr])

end Mid
end
end Low77
