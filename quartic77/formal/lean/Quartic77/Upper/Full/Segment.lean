import Quartic77.Upper.Full.Line

/-! A periodic orbit meeting a physical solution segment contains it.
For a transverse band this forces equality of the endpoint parameters. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Function
noncomputable section
set_option autoImplicit false
variable {v : Plane → Plane} {Γ : Set Plane} {U J : Set ℝ} {P : ℝ → ℝ} {x t : ℝ}

theorem segment_subset (hv : LocallyLipschitz v) (hΓ : PeriodicOrbit v Γ)
    {s : Segment v} (ht : t∈Icc 0 s.T) (hm : s.path t ∈ Γ) :
    ∀ u∈Icc 0 s.T, s.path u ∈ Γ := by
  obtain ⟨z,hz,_,_,he⟩ := hΓ
  rw [← he] at hm ⊢
  obtain ⟨a,ha⟩ := hm
  let g := fun y => z (y+(a-t))
  have h : Solution v g := hz.shift _
  have hi : s.path t = g t := by unfold g; rw [show t+(a-t)=a by ring,ha]
  intro u hu
  have eq : s.path u = g u := by
    rcases le_total u t with h₁|h₁
    · exact segment_unique_left hv (fun s' hs => s.ode s' ⟨hu.1.trans hs.1,hs.2.trans ht.2⟩)
        (fun s' _ => h s') hi ⟨le_rfl,h₁⟩
    · exact segment_unique hv (fun s' hs => s.ode s' ⟨ht.1.trans hs.1,hs.2.trans hu.2⟩)
        (fun s' _ => h s') hi ⟨h₁,le_rfl⟩
  exact ⟨u+(a-t),eq.symm⟩

theorem band_capture (hv : LocallyLipschitz v) (hΓ : PeriodicOrbit v Γ) (B : Band v U P)
    (hJ : J.OrdConnected) (hparam : ContinuousOn B.line.param J) (hinj : InjOn B.line.param J)
    (htrans : ∀ t∈J, wedge (v (B.line.mark t)) B.line.dir ≠ 0)
    (hx : x∈U) (hu : x∈J) (hk : P x∈J)
    (ht : t∈Icc 0 (B.segment x hx).T) (hm : (B.segment x hx).path t ∈ Γ) :
    P x = x ∧ B.line.mark x ∈ Γ := by
  have hc := segment_subset hv hΓ ht hm
  have hr := (B.segment x hx).time_pos.le
  have ha := hc 0 ⟨le_rfl,hr⟩
  have hb := hc _ ⟨hr,le_rfl⟩
  rw [B.initial] at ha
  rw [B.terminal] at hb
  have hp : B.line.mark (P x)∈Γ ∧ B.line.mark x∈Γ := by
    split_ifs at ha hb with hback
    · exact ⟨ha,hb⟩
    · exact ⟨hb,ha⟩
  exact ⟨line_unique hv hΓ hJ hparam hinj htrans hk hu hp.1 hp.2,hp.2⟩

theorem band_capture_self (hv : LocallyLipschitz v) (hΓ : PeriodicOrbit v Γ) (B : Band v U P)
    (hU : U.OrdConnected) (hx : x∈U) (hk : P x∈U)
    (ht : t∈Icc 0 (B.segment x hx).T) (hm : (B.segment x hx).path t ∈ Γ) :
    P x = x ∧ B.line.mark x ∈ Γ :=
  band_capture hv hΓ B hU B.regular.continuousOn B.injective
    (fun _ hu => (B.transverse _ hu).2) hx hx hk ht hm

end
end Quartic77.Upper
