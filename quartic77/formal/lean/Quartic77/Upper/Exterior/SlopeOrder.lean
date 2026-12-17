import Quartic77.Upper.Exterior.SlopeLink
import Quartic77.Upper.Exterior.SlopeRows

/-! # Order and coverage of the eight lower brackets -/
namespace Lower77.Box.Lower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem q0fit : q0.Matches windows := by
  change q0.p.level ≤ Peak77.F0-(Peak77.F0-Early77.Cert.P00.F0) ∧
    Peak77.F0-(Peak77.F0-Early77.Cert.P01.F0) ≤ q0.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q0OK.1 (earlyFit Early77.Cert.P00.probe) (by decide +kernel)
  have hr := fit_lane q0OK.1 (earlyFit Early77.Cert.P01.probe) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q1fit : q1.Matches windows := by
  change q1.p.level ≤ Peak77.F0-(Peak77.F0-Early77.Cert.P10.F0) ∧
    Peak77.F0-(Peak77.F0-Early77.Cert.P11.F0) ≤ q1.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q1OK.1 (earlyFit Early77.Cert.P10.probe) (by decide +kernel)
  have hr := fit_lane q1OK.1 (earlyFit Early77.Cert.P11.probe) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q2fit : q2.Matches windows := by
  change q2.p.level ≤ Peak77.F0-(Peak77.F0-Early77.Cert.P20.F0) ∧
    Peak77.F0-(Peak77.F0-Early77.Cert.P21.F0) ≤ q2.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q2OK.1 (earlyFit Early77.Cert.P20.probe) (by decide +kernel)
  have hr := fit_lane q2OK.1 (earlyFit Early77.Cert.P21.probe) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q3fit : q3.Matches windows := by
  change q3.p.level ≤ Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P50.b0)) ∧
    Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P51.b0)) ≤ q3.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q3OK.1 (lateFit PK77.Cert.P50.ht (u:=-100168441) (v:=-133092277906)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hr := fit_lane q3OK.1 (lateFit PK77.Cert.P51.ht (u:=-100168441) (v:=-133092277906)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q4fit : q4.Matches windows := by
  change q4.p.level ≤ Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P40.b0)) ∧
    Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P41.b0)) ≤ q4.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q4OK.1 (lateFit PK77.Cert.P40.ht (u:=-100168441) (v:=-56835054708)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hr := fit_lane q4OK.1 (lateFit PK77.Cert.P41.ht (u:=-100168441) (v:=-56835054708)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q5fit : q5.Matches windows := by
  change q5.p.level ≤ Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P30.b0)) ∧
    Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P31.b0)) ≤ q5.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q5OK.1 (lateFit PK77.Cert.P30.ht (u:=-100168441) (v:=-26223458564)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hr := fit_lane q5OK.1 (lateFit PK77.Cert.P31.ht (u:=-100168441) (v:=-26223458564)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q6fit : q6.Matches windows := by
  change q6.p.level ≤ Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P20.b0)) ∧
    Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P21.b0)) ≤ q6.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q6OK.1 (lateFit PK77.Cert.P20.ht (u:=-100168783) (v:=-12637365531)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hr := fit_lane q6OK.1 (lateFit PK77.Cert.P21.ht (u:=-100168783) (v:=-12637365531)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem q7fit : q7.Matches windows := by
  change q7.p.level ≤ Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P10.b0)) ∧
    Peak77.F0-(Peak77.F0-PK77.F (PK77.Cert.ell PK77.Cert.P11.b0)) ≤ q7.a.level
  simp only [sub_sub_cancel]
  have hl := fit_lane q7OK.1 (lateFit PK77.Cert.P10.ht (u:=-100227731) (v:=-7482699008)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hr := fit_lane q7OK.1 (lateFit PK77.Cert.P11.ht (u:=-100227731) (v:=-7482699008)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  exact ⟨hl.1,hr.2⟩

theorem layout : Layout atlas lanes where
  raw := localOK
  checks := by
    simp only [lanes,List.forall_mem_cons]
    exact ⟨q0OK,q1OK,q2OK,q3OK,q4OK,q5OK,q6OK,q7OK,by simp⟩
  fits := by
    simp only [lanes,List.forall_mem_cons]
    exact ⟨q0fit,q1fit,q2fit,q3fit,q4fit,q5fit,q6fit,q7fit,by simp⟩
  cover := by decide +kernel
  nonempty := by simp [lanes]
  first := by decide +kernel
  last := by decide +kernel
  minor := minorOK

end Lower77.Box.Lower
