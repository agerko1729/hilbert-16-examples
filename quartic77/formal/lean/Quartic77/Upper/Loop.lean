import Quartic77.Upper.Compact
import Quartic75.DynamicsNear

/-! A single regular traversal of a nonconstant periodic solution. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

structure Loop where
  z : ℝ → Plane
  V : ℝ → Plane
  T : ℝ
  pos : 0 < T
  repeatZ : Periodic z T
  der : ∀ t, HasDerivAt z (V t) t
  cont : Continuous V
  nonzero : ∀ t, V t ≠ 0
  simple : ∀ a b, a < b → b < a+T → z a ≠ z b

variable {v : Plane → Plane} {Γ : Set Plane} {z : ℝ → Plane} {s t : ℝ}

theorem solution_period (hv : LocallyLipschitz v) (hz : Solution v z) (h : z s = z t) :
    Periodic z (t-s) := by
  have ht : (fun a => z (a+(t-s))) s = z s := by
    dsimp;rw [show s+(t-s)=t by ring,h]
  have he := Solution.unique hv (hz.shift (t-s)) hz ht
  exact fun a => congrFun he a

theorem solution_nonzero (hv : LocallyLipschitz v) (hz : Solution v z)
    (hn : ∃ s t, z s ≠ z t) (a : ℝ) : v (z a) ≠ 0 := by
  intro he
  have hc : Solution v (fun _ => z a) := by
    intro b
    change HasDerivAt (fun _ => z a) (v (z a)) b
    rw [he]
    exact hasDerivAt_const b (z a)
  have hh := Solution.unique hv hz hc (show z a = (fun _ : ℝ => z a) a from rfl)
  obtain ⟨s,t,ht⟩ := hn
  exact ht ((congrFun hh s).trans (congrFun hh t).symm)

theorem first_period (hv : LocallyLipschitz v) (hz : Solution v z)
    (hn : ∃ s t, z s ≠ z t) {r : ℝ} (hr : 0 < r) (hp : Periodic z r) :
    ∃ a : ℝ, 0 < a ∧ Periodic z a ∧ ∀ b : ℝ, 0 < b → b < a → z b ≠ z 0 := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ≠ z 0 := by
    have he := (hz 0).tendsto_slope_zero_right.eventually (eventually_ne_nhds (solution_nonzero hv hz hn 0))
    filter_upwards [he] with t he
    intro hm
    simp [hm] at he
  obtain ⟨a,ha,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have rr : z r = z 0 := by simpa using hp 0
  have ar : a ≤ r := le_of_not_gt (fun hb => hg ⟨hr,hb⟩ rr)
  have c : IsCompact (Icc a r ∩ {t | z t = z 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hz.continuous continuous_const)
  obtain ⟨t,⟨⟨h₁,h₂⟩,h₃⟩,hm⟩ := c.exists_isMinOn ⟨r,⟨ar,le_rfl⟩,rr⟩ continuous_id.continuousOn
  have h₃' : z 0 = z t := h₃.symm
  refine ⟨t,lt_of_lt_of_le ha h₁,by simpa using solution_period hv hz h₃',?_⟩
  intro b hb hu he
  rcases lt_or_ge b a with hd|hd
  · exact hg ⟨hb,hd⟩ he
  · exact hu.not_ge (hm ⟨⟨hd,hu.le.trans h₂⟩,he⟩)

theorem loop_exists (hv : LocallyLipschitz v) (h : PeriodicOrbit v Γ) :
    ∃ l : Loop, range l.z = Γ ∧ l.V = v ∘ l.z := by
  obtain ⟨z,hz,hn,⟨r,hr,hp⟩,he⟩ := h
  obtain ⟨a,ha,hq,hm⟩ := first_period hv hz hn hr hp
  have hs : ∀ s t, s < t → t < s+a → z s ≠ z t := by
    intro s t h₁ h₂ e
    have hb := solution_period hv hz e 0
    exact hm (t-s) (sub_pos.mpr h₁) (by linarith) (by simpa using hb)
  exact ⟨⟨z,v ∘ z,a,ha,hq,hz,hv.continuous.comp hz.continuous,solution_nonzero hv hz hn,hs⟩,he,rfl⟩

namespace Loop
variable (l : Loop)
theorem continuous : Continuous l.z := continuous_iff_continuousAt.mpr (fun t => (l.der t).continuousAt)
theorem compact : IsCompact (range l.z) := l.repeatZ.compact_of_continuous l.pos.ne' l.continuous

theorem cover (a : ℝ) : l.z '' Icc a (a+l.T) = range l.z := by
  rw [←uIcc_of_le (le_add_of_nonneg_right l.pos.le)]
  exact l.repeatZ.image_uIcc l.pos.ne' a

theorem injective (a : ℝ) : InjOn l.z (Ico a (a+l.T)) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact (l.simple x y h (by linarith only [hx.1,hy.2]) he).elim
  · exact h
  · exact (l.simple y x h (by linarith only [hy.1,hx.2]) he.symm).elim

theorem local_arc (t : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ y in 𝓝 (l.z t), y ∈ range l.z → y ∈ l.z '' Ioo (t-a) (t+a) := by
  let s := t-l.T/2
  let K := Icc s (s+l.T) \ Ioo (t-a) (t+a)
  have hk : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have he : l.z t ∉ l.z '' K := by
    rintro ⟨b,⟨hb,hn⟩,eq⟩
    rcases lt_trichotomy b t with h|rfl|h
    · apply l.simple b t h _ eq
      dsimp [s] at hb
      linarith only [hb.1,l.pos]
    · exact hn ⟨by linarith,by linarith⟩
    · apply l.simple t b h _ eq.symm
      dsimp [s] at hb
      linarith only [hb.2,l.pos]
  filter_upwards [(hk.image l.continuous).isClosed.isOpen_compl.mem_nhds he] with y hy h
  rw [←l.cover s] at h
  obtain ⟨b,hb,rfl⟩ := h
  have hb' : b ∈ Ioo (t-a) (t+a) := by
    by_contra hn
    exact hy ⟨b,⟨hb,hn⟩,rfl⟩
  exact ⟨b,hb',rfl⟩
end Loop

end
end Quartic77.Upper
