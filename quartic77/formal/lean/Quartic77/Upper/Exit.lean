import Quartic77.Upper.Entry
import Quartic77.Upper.Endpoint

/-! Increasing distance from the cut preserves the band at an edge in the fast region. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

open Clear
namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)
abbrev k₀ (t : ℝ) := K (l.x t) (l.y t)
abbrev ell (t : ℝ) := |L (l.y t)|
theorem k₀_c : Continuous l.k₀ := k_cont.comp l.toLoop.continuous
theorem ell_c : Continuous l.ell := (l.toLoop.continuous.snd.add continuous_const).abs

theorem leaves_cut (hp : PeriodicOrbit Concrete.system Γ) (hl : l.small) :
    ∃ t, |l.k₀ t| ≤ band ∧ cut < l.ell t := by
  obtain ⟨s,hs,hside⟩ := l.sign
  obtain ⟨i,hi⟩ := l.enters hp hl
  have hc : Continuous (fun a : Plane => s*a.2) := continuous_const.mul continuous_snd
  obtain ⟨t,ht,hu⟩ := l.maximum hc.continuousOn (isClosed_le k_cont.abs continuous_const) ⟨i,hi⟩
  change |l.k₀ t| ≤ band at ht
  refine ⟨t,ht,?_⟩
  by_contra! hm
  obtain ⟨j,hj,_⟩ := select (l.inside t) ht hm
  have hk := hj.lin (hm.trans (by linarith only [cut_le] : cut ≤ 1/1000))
  have ho := transverse (l.inside t) ht (sl_sq j) hk
  let d := -s*sl j
  have hy := (l.step_y t d).const_mul s
  have hy' : 0 < s*(d*l.v t) := by
    have he : s*(d*l.v t)= -(sl j*l.v t) := by
      unfold d;linear_combination -sl j*l.v t*hs
    rw [he];exact neg_pos.mpr (lt_trans ho (by norm_num))
  have hy'' := rises hy hy'
  simp only [comp_apply,l.start] at hy''
  have lim (r : ℝ) (hr : r^2 = 1) : ∀ᶠ u in 𝓝[>] (0:ℝ), r*l.k₀ (l.clock t d u) ≤ band := by
    have hu : r*l.k₀ t ≤ band := by
      apply (le_abs_self _).trans
      rwa [unsign hr]
    have hd := (l.step_k t d).const_mul (-r)
    rcases hu.eq_or_lt with hu|hu
    · have h₁ := inward (l.inside t) (hl t) hs hr (sl_sq j) (hside t) hu hk
      have h₂ := rises hd h₁
      simp only [l.start] at h₂
      filter_upwards [h₂] with u h
      change -r*l.k₀ t < -r*l.k₀ (l.clock t d u) at h
      linarith only [h,hu]
    · have hg : ContinuousAt (fun u => r*l.k₀ (l.clock t d u)) 0 :=
        ((l.step_k t d).const_mul r).continuousAt
      have ht := hg.eventually_lt continuousAt_const (show r*l.k₀ (l.clock t d 0) < band by rwa [l.start])
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with u h
      exact h.le
  obtain ⟨u,h₁,h₂,h₃⟩ := (hy''.and ((lim 1 (by norm_num)).and (lim (-1) (by norm_num)))).exists
  apply h₁.not_ge
  apply hu
  change |l.k₀ (l.clock t d u)| ≤ band
  rw [abs_le]
  constructor <;> linarith only [h₂,h₃]
end ChartLoop

end
end Quartic77.Upper
