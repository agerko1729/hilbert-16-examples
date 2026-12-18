import Quartic77.Upper.Tilt
import Quartic77.Upper.Exit

/-! The regular ellipse arc cannot occupy an entire closed orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

open Clear
namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)
def gate (t : ℝ) := min (l.ell t-cut) (band-|l.k₀ t|)
theorem gate_c : Continuous l.gate :=
  (l.ell_c.sub continuous_const).min (continuous_const.sub l.k₀_c.abs)
theorem gate_ok {t : ℝ} (ht : 0 ≤ l.gate t) : cut ≤ l.ell t ∧ |l.k₀ t| ≤ band :=
  ⟨sub_nonneg.mp (le_min_iff.mp ht).1,sub_nonneg.mp (le_min_iff.mp ht).2⟩
theorem gate_thin (hl : l.small) {t : ℝ} (ht : 0 ≤ l.gate t) : |l.k₀ t| ≤ cut :=
  (hl t).flat (l.inside t) (cut_reg.trans (l.gate_ok ht).1) (bandQ (l.gate_ok ht).2)

theorem gate_yes (hp : PeriodicOrbit Concrete.system Γ) (hl : l.small) : ∃ t, 0 < l.gate t := by
  obtain ⟨t,hk,hh⟩ := l.leaves_cut hp hl
  have ht := (hl t).flat (l.inside t) (cut_reg.trans hh.le) (bandQ hk)
  refine ⟨t,lt_min (sub_pos.mpr hh) (sub_pos.mpr (ht.trans_lt ?_))⟩
  unfold band;linarith only [cut_le]

theorem gate_no : ∃ t, l.gate t < 0 := by
  by_contra! hn
  have hb (t : ℝ) := (l.gate_ok (hn t)).2
  have hny (t : ℝ) : l.y t ≠ 0 := by
    intro he
    obtain ⟨s,hs,hp⟩ := l.sign
    have hv := hp t
    change 0 < s*(l.y t+Fixed.Data.d) at hv
    rw [he,zero_add] at hv
    have hpos : 0 < s := pos_of_mul_pos_left hv (by linarith only [Fixed.Chart.d_bounds.1])
    have hd (u : ℝ) := pos_of_mul_pos_right (hp u) hpos.le
    obtain ⟨i,hi⟩ := l.max_all (f:=fun z => -z.2) continuous_snd.neg.continuousOn
    have ht : -l.y t ≤ -l.y i := hi t
    rw [he] at ht
    have hv' : 0 < l.y i + (Fixed.Data.d:ℝ) := hd i
    have hy : |l.y i| ≤ 3/10 := by rw [abs_le];constructor <;> linarith only [ht,hv',Fixed.Chart.d_bounds.2]
    have hr := l.stationary (f:=fun j => -l.y j) hi (l.step_y i 1).neg
    exact tangent_ne (l.inside i) (hb i) hy (by simpa using hr)
  have hu : ContinuousOn (fun a : Plane => a.1/a.2) (range l.z) :=
    continuous_fst.continuousOn.div continuous_snd.continuousOn (by rintro _ ⟨t,rfl⟩; exact hny t)
  obtain ⟨t,ht⟩ := l.max_all hu
  have hh : (l.y ∘ l.clock t 1) 0 ≠ 0 := by rw [comp_apply,l.start];exact hny t
  have he := l.stationary (f:=fun j => l.x j / l.y j) ht ((l.step_x t 1).div (l.step_y t 1) hh)
  simp only [comp_apply,l.start,one_mul] at he
  have eq := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ (hny t))
  have hL := (l.gate_ok (hn t)).1
  have hg := turning (l.inside t) hL (hb t)
  change l.x t*l.v t+l.y t*Fixed.Aux.alphaY (l.x t) (l.y t) < 0 at hg
  unfold u at eq
  linarith only [eq,hg]

theorem gate_zero (hl : l.small) {t : ℝ} (ht : l.gate t = 0) :
    l.ell t = cut ∧ ∃ i, close i (l.x t) ∧ |l.x t-root i| ≤ 51*cut := by
  have hk := l.gate_thin hl ht.ge
  have ha := l.gate_ok ht.ge
  have hv : l.ell t = cut := by
    apply le_antisymm _ ha.1
    by_contra! he
    have hb : |l.k₀ t| < band := lt_of_le_of_lt hk (by unfold band; linarith only [cut_le])
    exact (lt_min (sub_pos.mpr he) (sub_pos.mpr hb)).ne' ht
  obtain ⟨i,hi,hi'⟩ := select (l.inside t) ha.2 hv.le
  refine ⟨hv,i,hi,?_⟩
  change |l.x t-root i| ≤ |l.k₀ t|+50*cut at hi'
  linarith only [hi',hk]
end ChartLoop

end
end Quartic77.Upper
