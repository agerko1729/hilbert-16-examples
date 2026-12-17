import Quartic77.Upper.Full.Segment
import Quartic77.Upper.Exterior.SlopeLink

/-! # Identifying a periodic orbit that crosses the exterior launch section -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {v : Plane → Plane} {Γ : Set Plane} {U : Set ℝ} {P : ℝ → ℝ} {x : ℝ}

theorem band_trace (hv : LocallyLipschitz v) (hΓ : PeriodicOrbit v Γ) (B : Band v U P)
    (hx : x∈U) (hf : P x = x) (hp : B.line.mark x ∈ Γ) : Γ = (B.segment x hx).trace := by
  let s := B.segment x hx
  have ha : s.path 0 = B.line.mark x := by simpa [hf] using B.initial x hx
  have hb : s.path s.T = B.line.mark x := by simpa [hf] using B.terminal x hx
  have hn : v (s.path 0) ≠ 0 := by
    rw [ha]
    intro he
    exact (B.transverse x hx).2 (by simp [wedge,he])
  exact PeriodicOrbit.eq_of_mem hv hΓ (s.periodic (hb.trans ha.symm) hn) hp (B.mark_mem hx hf)

end
end Quartic77.Upper

namespace Peak77.Ray
open Quartic77.Upper Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {j : Bool} {h : ℝ} {Γ : Set Plane}

theorem capture (hp : PeriodicOrbit field Γ) (hh : h ∈ Scalar.launch j) (hm : (Physical.line j).mark h ∈ Γ) :
    Γ ∈ traces j := by
  let C := bounds j
  let B := Physical.band C
  let s := B.segment h hh
  have ha : s.path 0 = (Physical.line j).mark h := B.initial h hh
  have hf : Scalar.ret (H j) h = h ∧ B.line.mark h ∈ Γ := by
    refine band_capture field_lipschitz hp B (J:=Scalar.strip j) ordConnected_Ioo
      (fun _ ht => (Physical.line_regular ht).1.continuousAt.continuousWithinAt)
      (Physical.line_injective j) ?_ hh (Scalar.launch_subset hh) (Scalar.mem C hh Scalar.end_time)
      ⟨le_rfl,s.time_pos.le⟩ (ha.symm ▸ hm)
    intro t ht
    change wedge (field ((Physical.line j).mark t)) (Physical.line j).dir ≠ 0
    rw [Physical.line_mark ht]
    have hv := Physical.R_valid 0 ht
    exact Physical.transverse hv.inside (Physical.radial_pos hv)
  exact ⟨h,hh,hf.1,band_trace field_lipschitz hp B hh hf.1 hf.2⟩

def safe (j : Bool) := Icc (1/100000:ℝ) (hi j-1/100000)

theorem safe.pad {t : ℝ} (hh : h ∈ safe j) (ht : |t-h| ≤ 1/10^6) : t ∈ Scalar.launch j := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  constructor <;> linarith only [hh.1,hh.2,hl,hr]

open PK77.Cert (heightFit)
open Lower77.Box (windows)
private theorem low_lo : 1/100000 ≤ windows.lo 0 := by
  change 1/100000 ≤ PK77.h (PK77.Cert.ell PK77.Cert.P11.b0)
  have he := heightFit PK77.Cert.P11.ht (u:= -100227731) (v:= -7482699008)
    (by decide +kernel) (by decide +kernel)
  have hh := he.range 2 6 100000 (by decide +kernel)
  push_cast at hh
  linarith only [hh.1]

private theorem low_hi : windows.hi 7 ≤ 293/100-1/100000 := by
  change F0-Early77.Cert.P00.F0 ≤ 293/100-1/100000
  have hp : -30155/10000 < Early77.Cert.P00.F0 := Early77.Cert.P00.probe.range.1
  linarith only [hp,Lower77.Box.F0fit.2]

theorem lower {i : Fin 8} (hx : h ∈ Icc (windows.lo i) (windows.hi i)) : h ∈ safe false := by
  have hl : windows.lo 0 ≤ windows.lo i := by
    rcases (Fin.zero_le i).eq_or_lt with rfl|he
    · exact le_rfl
    · exact ((windows.windows 0).2.1.trans (windows.separated he)).le
  have hr : windows.hi i ≤ windows.hi 7 := by
    have ho : i ≤ 7 := Fin.le_last i
    rcases ho.eq_or_lt with rfl|he
    · exact le_rfl
    · exact ((windows.separated he).trans (windows.windows 7).2.1).le
  exact ⟨low_lo.trans (hl.trans hx.1),hx.2.trans (hr.trans low_hi)⟩

theorem upper {F : ℝ} (hx : F ∈ Ioo Whole.low Whole.high) : F0-F ∈ safe true := by
  have he := heightFit PK77.Cert.P01.ht (u:= -100232841) (v:= -7400035958)
    (by decide +kernel) (by decide +kernel)
  have hh := he.range 2 6 100000 (by decide +kernel)
  have hf := heightFit PK77.Cert.P00.ht (u:= -100232841) (v:= -7400035958)
    (by decide +kernel) (by decide +kernel)
  have hj := hf.range 2 6 100000 (by decide +kernel)
  push_cast at hh hj
  change F0-PK77.h (PK77.Cert.ell PK77.Cert.P00.b0) < F ∧
    F < F0-PK77.h (PK77.Cert.ell PK77.Cert.P01.b0) at hx
  change 1/100000 ≤ F0-F ∧ F0-F ≤ 1/1000-1/100000
  constructor <;> linarith only [hx.1,hx.2,hh.1,hj.2]

end
end Peak77.Ray
