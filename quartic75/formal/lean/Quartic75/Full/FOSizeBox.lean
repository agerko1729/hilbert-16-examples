import Quartic75.Full.FOSizeCenter

namespace Full75.Table.Box
open Level CertReal MidChord
noncomputable section
set_option autoImplicit false

/-- The six weighted estimates, interval ordering, and normalized radius at w=0. -/
structure Sized (T : Table.Box) : Prop where
  ends : -128 ≤ T.lo ∧ T.lo ≤ T.hi ∧ T.hi ≤ 128
  lam : wt T.L ≤ 2*S
  ld : wt (dx T.L) ≤ 5*S
  lw : 10^37*wt (dy T.L) ≤ S
  amp : wt T.A ≤ 1000000*S
  Ad : wt (dx T.A) ≤ 1000000*S
  Fd : wt (dx T.F) ≤ 1000000*S
  center : 50*Poly.wt T.radiusPoly ≤ 256^2*S

namespace Sized
variable {T : Table.Box} {k : CertReal.Label} {j : ℝ} (h : T.Sized)
include h

theorem ordered : T.real.Ordered := by
  have he : -128 ≤ (T.lo:ℝ) ∧ (T.lo:ℝ) ≤ T.hi ∧ (T.hi:ℝ) ≤ 128 := by exact_mod_cast h.ends
  change -1 ≤ (T.lo:ℝ)/128 ∧ (T.lo:ℝ)/128 ≤ (T.hi:ℝ)/128 ∧ (T.hi:ℝ)/128 ≤ 1
  refine ⟨?_,?_,?_⟩ <;> linarith only [he.1,he.2.1,he.2.2]

theorem speed (hj : j ∈ span) : Major (d2 T.real.lam j) (1/10^37) := by
  change Major (d2 (val T.L) j) _
  rw [d2_val]
  exact major_D h.lw (abs_le.mpr hj)

theorem bound (hj : j ∈ span) : BoxBound T.real j := by
  have hu : |j| ≤ 1 := abs_le.mpr hj
  refine ⟨wide_abs h.ordered.i_mem,abs_le.mpr (h.ordered.t_mem hj),
    major_N (N:=2) h.lam hu,?_,(h.speed hj).mono (by norm_num),major_N (N:=1000000) h.amp hu,?_,?_⟩
  · change Major (d1 (val T.L) j) _
    rw [d1_val]
    exact major_N (N:=5) h.ld hu
  · change Major (d1 (val T.A) j) _
    rw [d1_val]
    exact major_N (N:=1000000) h.Ad hu
  · change Major (d1 (val T.F) j) _
    rw [d1_val]
    exact major_N (N:=1000000) h.Fd hu

theorem valid
    (ht : ∀ j ∈ span, ∀ w ∈ dom, Size tol (T.real.turn j) w)
    (hg : ∀ j ∈ span, ∀ w ∈ dom, Size tol (T.real.gauge j) w)
    (hs : ∀ j ∈ span, ∀ w ∈ dom, Size tol (T.real.score k j) w) : T.real.Valid k := by
  refine ⟨h.ordered,smooth T.L,smooth T.A,smooth T.F,
    fun _ hj _ hw => radius_size h.ordered h.center h.lw hj hw,
    fun _ hj _ hw => ((h.speed hj).real_size hw).val,
    fun _ hj _ hw => (h.bound hj).ld.real_size (dom_wide hw),?_,?_,?_,ht,hg,hs⟩
  · rw [show (10:ℝ)^6=1000000 by norm_num]
    exact fun _ hj _ hw => (h.bound hj).A.real_size (dom_wide hw)
  · rw [show (10:ℝ)^6=1000000 by norm_num]
    exact fun _ hj _ hw => (h.bound hj).Ad.real_size (dom_wide hw)
  · rw [show (10:ℝ)^6=1000000 by norm_num]
    exact fun _ hj _ hw => (h.bound hj).Fd.real_size (dom_wide hw)

end Sized
#print axioms Sized.valid
end
end Full75.Table.Box
