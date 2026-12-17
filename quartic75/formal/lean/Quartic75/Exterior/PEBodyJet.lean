import Quartic75.Exterior.PEBodyBasic
import Quartic75.Exterior.PEBodyRoot

/-! # Uniform height estimates along a moving integration coordinate -/
namespace PeakEarly.Body
open Quartic75 Set Filter LateChord.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ} {z : ℝ → ℝ}

structure Track (z : ℝ → ℝ) (F : ℝ) : Prop where
  jet : Jet z F 1 20 (10^9)
  lo : a F ≤ z F
  hi : z F ≤ 1

theorem inv_bound {x d : ℝ} (hd : 0 < d) (h : 1/d ≤ x) : |x⁻¹| ≤ d := by
  have hp := (one_div_pos.mpr hd).trans_le h
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
  linarith only [(div_le_iff₀ hd).mp h]

theorem Track.pos (h : Track z F) (hg : Good F) : 0 < z F := hg.turns.pos.trans_le h.lo
theorem Track.inv (h : Track z F) (hg : Good F) : Jet (fun x => (z x)⁻¹) F 10 2000 (10^12) := by
  have hp := inv_bound (d:=10) (by norm_num) (show 1/10 ≤ z F by linarith only [h.lo,hg.small])
  exact (h.jet.inv (h.pos hg).ne' hp).mono le_rfl (by norm_num) (by norm_num)

theorem Track.poly {x y w : ℝ} (h : Track z F) (hx : |x| ≤ 6) (hy : |y| ≤ 6) (hw : |w| ≤ 6) :
    Jet (fun t => Dyadic.ChordForm.H x y w (z t)) F (2*10^4) (10^6) (10^14) := by
  have hz := h.jet
  have h' := ((Jet.const (prod m1 hx)).add (hz.scale (prod m_size hy))).add (hz.sq.scale (prod m2 hw))
  exact h'.mono (by norm_num) (by norm_num) (by norm_num)

theorem kder {g : ℝ} (h : HasDerivAt z g F) (hz : 0 < z F) :
    HasDerivAt (fun x => kAt x (z x)) (kAt F (z F)*(Chart.m*(1-g/z F))) F :=
  (((hasDerivAt_id' F).sub (h.log hz.ne')).const_mul Chart.m).exp

theorem Track.kjet (h : Track z F) (hg : Good F) :
    Jet (fun x => kAt x (z x)) F 13 (3*10^6) (10^15) := by
  obtain ⟨g,hs,hd⟩ := h.jet.der
  let v := fun x => Chart.m*(1-g x/z x)
  have hu : Step v F 201000 (2*10^13) := by
    have hh := ((Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (hs.mul (h.inv hg).step)).scale m_size
    unfold v
    simp only [div_eq_mul_inv]
    exact hh.mono (by norm_num) (by norm_num)
  have he : ∀ᶠ x in 𝓝 F, HasDerivAt (fun u => kAt u (z u)) (kAt x (z x)*v x) x := by
    filter_upwards [hd,hd.self_of_nhds.continuousAt.eventually (lt_mem_nhds (h.pos hg))] with x hx hp
    exact kder hx hp
  have hk : |kAt F (z F)| ≤ 13 := by rw [abs_of_pos (Peak75.Nominal.kAt_pos ..)]; exact k_upper hg h.lo
  have hw : Step (fun x => kAt x (z x)) F 13 (3*10^6) :=
    ⟨hk,_,(prod hk hu.val).trans (by norm_num),he.self_of_nhds⟩
  exact ⟨hk,_,(hw.mul hu).mono (by norm_num) (by norm_num),he⟩

private lemma one : |(1:ℝ)| ≤ 1 := by norm_num

theorem Track.radjet (h : Track z F) (hg : Good F) :
    Jet (fun x => rad x (z x)) F 5 (10^6) (10^15) := by
  have hu := (((Jet.const one).sub h.jet).scale PKChord.Arc.q_size).sub (Jet.const one)
  unfold rad
  simp only [div_eq_mul_inv]
  exact ((hu.sub (h.kjet hg)).mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)

theorem Track.uejet (h : Track z F) (hg : Good F) (hl : 1/100 ≤ ue (z F)) :
    Jet (fun x => ue (z x)) F 2 (10^8) (10^19) := by
  have hu := (((Jet.const one).sub h.jet).scale PKChord.Arc.q_size).sub (Jet.const one)
  have hv : Jet (fun x => (q*(1-z x)-1)/delta) F 5 (10^6) (10^15) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  exact regular_root hv hl (ue_upper (h.pos hg).le)

theorem Track.wejet (h : Track z F) (hg : Good F) : Jet (fun x => we (z x)) F 2 (10^8) (10^19) := by
  have hu := (Jet.const (minus one PKChord.Arc.p_size)).add (h.jet.scale PKChord.Arc.p_size)
  have hv : Jet (fun x => (1-p+p*z x)/delta) F 5 (10^6) (10^15) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  exact regular_root hv (we_lower (by linarith only [h.lo,hg.small])) (we_upper h.hi)

theorem Track.wjet (h : Track z F) (hg : Good F) :
    Jet (fun x => wAbs x (z x)) F 2 (10^8) (10^19) := by
  have hu := (Jet.const (minus one PKChord.Arc.p_size)).add (h.jet.scale PKChord.Arc.p_size)
  have hv : Jet (fun x => (1-p+p*z x+kAt x (z x))/delta) F 5 (10^6) (10^15) := by
    simp only [div_eq_mul_inv]
    exact ((hu.add (h.kjet hg)).mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  exact regular_root hv ((we_lower (by linarith only [h.lo,hg.small])).trans (w_le_a _ _))
    (wAbs_upper hg h.lo h.hi)

theorem Track.ujet (h : Track z F) (hg : Good F) (hl : 1/100 ≤ uAbs F (z F)) :
    Jet (fun x => uAbs x (z x)) F 2 (10^8) (10^19) :=
  regular_root (h.radjet hg) hl ((u_le_e _ _).trans (ue_upper (h.pos hg).le))

end
end PeakEarly.Body
