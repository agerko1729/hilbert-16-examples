import Quartic77.Upper.Low.Stick
import Quartic77.Upper.Low.Lift

/-! # A periodic orbit missing the ray must use a cut of positive width -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Set Filter Fixed
noncomputable section
set_option autoImplicit false
variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i j k : Bool}

theorem Narrow.box (h : Track l F) (hu : ∀ t, 𝒰 l t ≠ 0) (hh : 130/10000 < Real.exp F)
    (hw : ∀ t, 0 < sign j*𝒲 l t) : ¬Narrow.pinned l j := by
  intro hp
  obtain ⟨u,ht,hq⟩ := Narrow.reference h hu hh hp
  obtain ⟨b,hb⟩ := signs (continuous_iff_continuousAt.mpr (fun t => (du l t).continuousAt)) hu
  have hf : clip ≤ 1/10^98 := Narrow.decade (by decide)
  have he (t : ℝ) : |l.x t-top j| ≤ 1/10^25 ∧ |L (l.y t)| ≤ 1/10^25 := by
    rcases le_total |L (l.y t)| clip with ha|ha
    · exact ⟨(hp t ha).trans (by norm_num), (ha.trans hf).trans (by norm_num)⟩
    obtain ⟨hl,hr⟩ := Narrow.lift (h.point t) (h.point u) ha ht.ge (hq t)
      (same (hb t) (hb u)).le (same (hw t) (hw u)).le
    have hy : |L (l.y t)-L (l.y u)| ≤ 1/10^30 := by
      rw [show L (l.y t)-L (l.y u)=l.y t-l.y u from add_sub_add_right_eq_sub _ _ _]
      exact hr
    exact ⟨(abs_sub_le (l.x t) (l.x u) (top j)).trans (by linarith only [hl,hp u ht.le]),
      by linarith only [abs_sub_abs_le_abs_sub (L (l.y t)) (L (l.y u)),hy,ht,hf]⟩
  exact h.wall_box j (fun t => (he t).1) (fun t => (he t).2)

theorem Trace.width (p : Trace l F i k) (hr : ¬p.ray.run) (hh : 130/10000 < Real.exp F)
    (hw : ∀ t, 0 < sign j*𝒲 l t) :
    (p.wall j).run ∧ ∀ {a b}, ContactsAt j F a b → Clear.dec 10000 ≤ b-a := by
  have hp := p.route.toTrack
  have hn := Narrow.box hp (p.avoidance hr) hh hw
  have hs (t : ℝ) (hg : |L (l.y t)| ≤ clip) := Narrow.match_gate (hp.point t) hg (hw t)
  have ha : active F j := by
    by_contra! he
    exact hn (fun t hg => ((hp.point t).quiet hg (hs t hg) he).trans (Narrow.decade (by decide)))
  constructor
  · by_contra! he
    exact hn (fun t hg => ((p.inert he ha (hs t hg)).not_ge hg).elim)
  · intro a b hab
    by_contra! he
    have hv : b-a ≤ 1/10^100 := he.le.trans (Narrow.decade (by decide))
    exact hn (fun t hg => Narrow.short (hp.point t) hg (hs t hg) hab hv)

end
end Quartic77.Upper.Detect
