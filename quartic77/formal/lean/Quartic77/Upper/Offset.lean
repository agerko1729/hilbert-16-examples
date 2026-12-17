import Quartic77.Upper.Index
import Mathlib.Topology.LocallyConstant.Basic

/-! An offset transverse to a simple regular loop misses the loop for small distances. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Loop
variable (l : Loop) {N : ℝ → Plane}
def det (a b : Plane) : ℝ := a.1*b.2-a.2*b.1
def move (N : ℝ → Plane) (r t : ℝ) := l.z t + r • N t

theorem det_der (y : Plane) (t : ℝ) :
    HasDerivAt (fun u => det (l.z u) y) (det (l.V t) y) t :=
  ((first_der (l.der t)).mul_const _).sub ((second_der (l.der t)).mul_const _)

theorem offset_at (hn : Continuous N) (t : ℝ) (ht : 0 < det (l.V t) (N t)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), p.1 ≠ 0 → l.move N p.1 p.2 ∉ range l.z := by
  have hV := l.cont
  have hz := l.continuous
  have hd : Continuous (fun p : ℝ × ℝ => det (l.V p.1) (N p.2)) := by
    unfold det; fun_prop
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), 0 < det (l.V p.1) (N p.2) :=
    hd.continuousAt.eventually (lt_mem_nhds ht)
  obtain ⟨a,ha,he⟩ := Metric.eventually_nhds_iff.mp he
  let J := Ioo (t-a) (t+a)
  have htJ : t ∈ J := ⟨by linarith only [ha],by linarith only [ha]⟩
  have near {s : ℝ} (hs : s ∈ J) : dist s t < a := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hs.1,hs.2]
  have good {s u : ℝ} (hs : s ∈ J) (hu : u ∈ J) : 0 < det (l.V s) (N u) := by
    apply he (y := (s,u))
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨near hs,near hu⟩
  have inj {u : ℝ} (hu : u ∈ J) : InjOn (fun s => det (l.z s) (N u)) J := by
    apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s _ => (l.det_der _ s).continuousAt.continuousWithinAt)
    intro s hs
    rw [(l.det_der _ s).deriv]
    exact good (interior_subset hs) hu
  have hm : Continuous (fun p : ℝ × ℝ => l.move N p.1 p.2) := by
    unfold move;fun_prop
  have hl : Tendsto (fun p : ℝ × ℝ => l.move N p.1 p.2) (𝓝 (0,t)) (𝓝 (l.z t)) := by
    simpa only [move,zero_smul,add_zero] using hm.tendsto (0,t)
  filter_upwards [hl.eventually (l.local_arc t ha),
    (continuous_snd.tendsto ((0:ℝ),t)).eventually (isOpen_Ioo.mem_nhds htJ)] with p hh hu
  intro hp hm
  obtain ⟨s,hs,he⟩ := hh hm
  have he' : det (l.z s) (N p.2) = det (l.z p.2) (N p.2) := by
    rw [he]
    dsimp [det,move]
    ring
  have ho := inj hu hs hu he'
  subst s
  have he'' : p.1 • N p.2 = 0 := add_eq_left.mp he.symm
  have hb := good hu hu
  rw [(smul_eq_zero.mp he'').resolve_left hp] at hb
  simp [det] at hb

theorem offset (hn : Continuous N) (ht : ∀ t, 0 < det (l.V t) (N t)) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 l.T, r ≠ 0 → l.move N r t ∉ range l.z :=
  isCompact_Icc.eventually_forall_of_forall_eventually (fun t _ => l.offset_at hn t (ht t))

theorem constant_index {P : ℝ → Plane} (hp : Continuous P)
    (hm : ∀ t ∈ Icc 0 l.T, P t ∉ range l.z) {a b : ℝ}
    (ha : a ∈ Icc 0 l.T) (hb : b ∈ Icc 0 l.T) : l.index (P a) = l.index (P b) := by
  let g := fun t : ℝ => max 0 (min l.T t)
  have cg : Continuous g := by unfold g;fun_prop
  have hg (u : ℝ) : g u ∈ Icc 0 l.T := ⟨le_max_left _ _,max_le l.pos.le (min_le_left _ _)⟩
  have hc : IsLocallyConstant (fun t => l.index (P (g t))) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (fun t => ((hp.comp cg).tendsto t).eventually (l.local_index (hm _ (hg t))))
  have he := hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ a) (mem_univ b)
  simpa only [g,min_eq_right ha.2,min_eq_right hb.2,max_eq_right ha.1,max_eq_right hb.1] using he
end Loop

end
end Quartic77.Upper
