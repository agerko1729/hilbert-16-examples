import Quartic77.Upper.Chord.Launch
import Quartic77.Upper.Chord.Meet
import Quartic77.Upper.Chord.BNominal
import Quartic77.Upper.Chord.BScalar
import Quartic77.Upper.Chord.Small

/-! # No additional fixed points below the lower edge of the divided launch band -/
namespace Center77.Wider
open Quartic77.Fixed Quartic77.Upper Quartic75.Dynamics Set
open Quartic77.Upper.Clear (dec)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {h s : ℝ} {Γ : Set Plane}
local notation "D" => 2*Real.pi

theorem mark_fixed (he : PeriodicOrbit Quartic77.Concrete.system Γ)
    (hh : h ∈ Scalar.launch) (hs : s ∈ Icc 0 D) (hp : Physical.path j h s ∈ Γ) :
    Scalar.ret (H j) h = h ∧ (Physical.line j).mark h ∈ Γ := by
  have C := bounds j
  have hr := both_ends he field_lipschitz (Physical.path_initial C hh) (Physical.path_terminal C hh)
    (Physical.first_segment C hh) hs hp
  refine ⟨line_unique field_lipschitz he (J:=Scalar.strip) ordConnected_Ioo
    (fun _ ht => (Physical.line_regular ht).1.continuousAt.continuousWithinAt)
    (Physical.line_injective j) ?_ (Scalar.mem C hh Scalar.end_time) (Scalar.launch_subset hh)
    hr.2 hr.1,hr.1⟩
  intro t ht
  rw [Physical.line,Center77.Physical.mark]
  exact Center77.Physical.transverse (Physical.radial_neg (Physical.R_valid j 0 ht))

theorem overlap (hh : h ∈ Center77.Scalar.launch) (hk : h ∈ Scalar.launch) :
    (Physical.line j).mark h = (Center77.Physical.line j).mark h := by
  have hu := Center77.Scalar.launch_subset hh
  have hm := Center77.R_mem (j:=j) (b:=true) (s:=0) hu
  have h₁ : (1:ℝ)/10^4042 ≤ 1/10^42 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hr := R_unique (j:=j) (b:=true) (s:=0) (Scalar.launch_subset hk)
    ⟨h₁.trans hm.1.le,hm.2.le⟩ (Center77.A_R hu)
  rw [Physical.line,Center77.Physical.line,Center77.Physical.mark,Center77.Physical.mark,hr]

theorem enters (hh : h ∈ Icc (dec 4000) 31) (hr : Scalar.ret (H j) h = h) :
    h ∈ Center77.Scalar.launch := by
  refine ⟨?_,hh.2.trans_lt (by norm_num)⟩
  by_contra! hn
  have hp := hh.1
  rw [dec,one_div_pow] at hp
  have hu := Quartic77.Chord.Exact.tiny_sign hp hn
  have hx := limits hh
  have he : |Scalar.disp (H j) h-Center77.Nominal.test h| ≤ 1/G := by
    rw [← Nominal.period j hx]
    exact Scalar.value_error_le (bounds j) hx
  rw [Scalar.disp,hr,sub_self,zero_div,zero_sub,abs_neg] at he
  have ht : 1/G < 1/10^8310 :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by decide))
  exact ht.not_ge (hu.trans ((le_abs_self _).trans he))

end
end Center77.Wider

namespace Center77.Upper
open Quartic77.Fixed Quartic77.Upper Quartic75.Dynamics Set
noncomputable section

theorem point_capture {Γ : Set Plane} {j : Bool} {q : Plane}
    (he : PeriodicOrbit Quartic77.Concrete.system Γ) (hp : Access.Data j q)
    (hg : Aux.fromPlane q ∈ Γ) :
    ∃ h ∈ Scalar.launch, ret j h = h ∧ (Physical.line j).mark h ∈ Γ := by
  obtain ⟨k,hk,s,hs,heq⟩ := Wider.catches hp
  have hu := Wider.limits hk
  obtain ⟨hr,hm⟩ := Wider.mark_fixed he hu hs (heq.symm ▸ hg)
  have hv := Wider.enters hk hr
  rw [Wider.overlap hv hu] at hm
  exact ⟨k,hv,fixed_mark he hv hm,hm⟩

theorem capture {Γ : Set Plane} (he : PeriodicOrbit Quartic77.Concrete.system Γ)
    (l : ChartLoop Γ) (u : ℝ) (hk : 0 < Chart.K (l.x u) (l.y u))
    (hv : Clear.energy (l.x u) (l.y u) < Chart.T - 2*Clear.dec 4000) :
    ∃ j : Bool, ∃ h ∈ Scalar.launch, ret j h = h ∧ (Physical.line j).mark h ∈ Γ := by
  rcases lt_or_gt_of_ne (l.off u) with hm|hm
  · exact ⟨false,point_capture he ⟨l.safe he u,hk,hm,hv⟩ (l.back u)⟩
  · exact ⟨true,point_capture he ⟨l.safe he u,hk,hm,hv⟩ (l.back u)⟩

end
end Center77.Upper
