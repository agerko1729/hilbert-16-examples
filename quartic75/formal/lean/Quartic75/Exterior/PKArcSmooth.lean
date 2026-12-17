import Quartic75.Exterior.PKGeometry
import Quartic75.Exterior.PKContact
import Quartic75.Late.LLLeibniz

/-! # Smoothness between the two turns of the peak oval -/
namespace PKChord.Arc
open Quartic75 Function Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}

private lemma a1 (ht : Good l) : ContDiffAt ℝ 1 a l :=
  LateChord.Leibniz.smooth_of_twice (ht.eventually.mono fun _ hx => ⟨hx.a_der,hx.a_der2⟩)

private lemma a1_der (ht : Good l) : ContDiffAt ℝ 1 (deriv a) l := by
  let v := fun u => a u * Move.gap (a u) * Move.speed u / Move.det (a u)
  have he : deriv a =ᶠ[𝓝 l] v := by
    filter_upwards [ht.eventually] with x hx
    exact (eq_div_iff (Move.a_branch hx).ne).mpr (Move.a_branch hx).eqn
  have ha := a1 ht
  have hq : q*b l ≠ 0 := mul_ne_zero Move.qpos.ne' (b_pos_of_scale ht.scale).ne'
  have hd : Move.det (a l) ≠ 0 := (Move.a_branch ht).ne
  have hb : ContDiffAt ℝ 1 b l := by unfold b tau LateChord.tau; fun_prop
  have hs : ContDiffAt ℝ 1 Move.speed l := by unfold Move.speed tau LateChord.tau; fun_prop
  have h0 : ContDiff ℝ 1 Move.gap := by unfold Move.gap; fun_prop
  have h1 : ContDiff ℝ 1 Move.det := by unfold Move.det Move.gap; fun_prop
  have hv : ContDiffAt ℝ 1 v l :=
    ((ha.mul (h0.contDiffAt.comp l ha)).mul hs).div (h1.contDiffAt.comp l ha) hd
  exact hv.congr_of_eventuallyEq he

theorem a_smooth (ht : Good l) : ContDiffAt ℝ 2 a l := by
  obtain ⟨L,R,hx,ho⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht.eventually
  have h : ContDiffOn ℝ (1+1) a (Ioo L R) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun _ ht => (ho ht).a_der.differentiableWithinAt,by simp,
      fun _ ht => (a1_der (ho ht)).contDiffWithinAt⟩
  exact h.contDiffAt (isOpen_Ioo.mem_nhds hx)

theorem U_pos (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < U l s :=
  (mul_pos (by norm_num) (t_pos hs)).trans_le (ht.U_lower (Ioo_subset_Icc_self hs))

theorem terms (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 2 (uncurry uTerm) (l,s) ∧ ContDiffAt ℝ 2 (uncurry wTerm) (l,s) := by
  have h := Ioo_subset_Icc_self hs
  have hn := (ht.z_pos h).ne'
  have hb := (b_pos_of_scale ht.scale).ne'
  have hj := (J_pos l s).ne'
  have hu := (Real.sqrt_pos.mp (U_pos ht hs)).ne'
  have hw := (Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) (ht.W_bounds h).1)).ne'
  have a0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => a p.1) (l,s) :=
    (a_smooth ht).comp (f:=Prod.fst) (l,s) contDiffAt_fst
  have b0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => b p.1) (l,s) := by unfold b tau LateChord.tau; fun_prop
  have z0 : ContDiffAt ℝ 2 (uncurry z) (l,s) := by unfold uncurry z zz H; fun_prop
  have j0 : ContDiffAt ℝ 2 (uncurry J) (l,s) :=
    (contDiffAt_const.mul ((z0.log hn).sub (b0.log hb))).exp
  have k0 : ContDiffAt ℝ 2 (uncurry k) (l,s) := contDiffAt_fst.exp.div j0 hj
  have d0 : ContDiffAt ℝ 2 (uncurry D) (l,s) :=
    ((contDiffAt_const.mul (contDiffAt_const.sub z0)).sub contDiffAt_const).sub k0
  have u0 : ContDiffAt ℝ 2 (uncurry U) (l,s) := (d0.div_const _).sqrt hu
  have w0 : ContDiffAt ℝ 2 (uncurry W) (l,s) :=
    (((contDiffAt_const.add (contDiffAt_const.mul z0)).add k0).div_const _).sqrt hw
  have t0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => t p.2) (l,s) := by unfold t; fun_prop
  have m0 : ContDiffAt ℝ 2 (uncurry weight) (l,s) :=
    (((contDiffAt_const.mul (b0.sub a0)).mul t0).mul j0).div (z0.pow 2) (pow_ne_zero _ hn)
  have h1 : ContDiff ℝ 2 Dyadic.ChordForm.H₁ := by unfold Dyadic.ChordForm.H₁ Dyadic.ChordForm.H; fun_prop
  have h2 : ContDiff ℝ 2 Dyadic.ChordForm.H₂ := by unfold Dyadic.ChordForm.H₂ Dyadic.ChordForm.H; fun_prop
  exact ⟨(m0.mul (h2.contDiffAt.comp _ z0)).mul u0,(m0.mul (h1.contDiffAt.comp _ z0)).mul w0⟩

end
end PKChord.Arc
