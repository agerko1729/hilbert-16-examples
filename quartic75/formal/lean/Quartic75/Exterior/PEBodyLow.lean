import Quartic75.Exterior.PEBodyTurn

/-! # Quadratic substitution at the lower turning point -/
namespace PeakEarly.Body
open Function Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}

theorem low_ujet (ht : Good F) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun x => s*uAbs x (lowZ x s)) F 2 (2*10^10) (10^23) := by
  have hii : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have h := low_track ht hii
  have hl := ht.low_u hii
  have hr : uAbs F (lowZ F s) ≤ 2 := (u_le_e _ _).trans (ue_upper (h.pos ht).le)
  have hv : Jet (fun x => rad x (lowZ x s)) F 5 (10^10*s) (10^15) := by
    obtain ⟨ha,g,hg,hd⟩ := h.radjet ht
    have he := hd.self_of_nhds.unique (lr_der ht hii)
    exact ⟨ha,g,⟨he.symm ▸ lr_bound ht hii,hg.der⟩,hd⟩
  have hw := weighted_root (V:=2*10^10) hv hs.1 hs.2.le
    (show 1/100*s ≤ uAbs F (lowZ F s) by linarith only [hl,hs.1]) hr
    (show 10^10*s ≤ 2*10^10*(2*uAbs F (lowZ F s)) by linarith only [hl,hs.1])
  exact hw.mono le_rfl le_rfl (by norm_num)

theorem Track.kinv {z : ℝ → ℝ} (h : Track z F) (ht : Good F) (hl : z F ≤ Z F) :
    Jet (fun x => (kAt x (z x))⁻¹) F 1 (3*10^6) (2*10^15) := by
  have hn := (Peak75.Nominal.kAt_pos F (z F)).ne'
  have hb := inv_bound (d:=1) (by norm_num) (by simpa only [div_one] using k_lower ht (h.pos ht) hl)
  exact ((h.kjet ht).inv hn hb).mono le_rfl (by norm_num) (by norm_num)

theorem Dlo_jet (ht : Good F) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun x => Dlo x s) F (10^31) (10^31) (10^31) := by
  have hii : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have h := low_track ht hii
  have hp := h.poly a3_size a4_size a5_size
  have hi := (h.inv ht).sq
  have hk := h.kinv ht (low_mem ht hii).2
  have hz := ((axis_Z ht).jet.sub (axis_a ht).jet).scale (show |(4:ℝ)| ≤ 4 by norm_num)
  have hv := (((hz.mul (low_ujet ht hs)).mul hp).mul hi).mul hk
  rw [show (fun x => Dlo x s) = (fun x =>
    4*(Z x-a x)*(s*uAbs x (lowZ x s))*H₂ (lowZ x s)*((lowZ x s)⁻¹)^2*(kAt x (lowZ x s))⁻¹) by
      funext x; simp only [Dlo,uD,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring]
  exact hv.mono (by norm_num) (by norm_num) (by norm_num)

theorem Dlo_smooth (ht : Good F) (hs : s ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 2 (uncurry Dlo) (F,s) := by
  have hii : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hz : 0 < lowZ F s := (low_track ht hii).pos ht
  have hu : 0 < uAbs F (lowZ F s) := (mul_pos (by norm_num) hs.1).trans_le (ht.low_u hii)
  have ha := (axis_a ht).lift s
  have hd := ((axis_Z ht).lift s).sub ha
  have hh : ContDiffAt ℝ 2 (uncurry lowZ) (F,s) := ha.add (hd.mul (contDiffAt_snd.pow 2))
  have hp : ContDiffAt ℝ 2 (uncurry uD) (F,lowZ F s) :=
    ((h2_smooth.contDiffAt.comp (f:=Prod.snd) (F,lowZ F s) contDiffAt_snd).mul (u_smooth hz hu)).div
      ((contDiffAt_snd.pow 2).mul (k_smooth hz))
      (mul_pos (sq_pos_of_pos hz) (Peak75.Nominal.kAt_pos ..)).ne'
  exact ((contDiffAt_const.mul hd).mul contDiffAt_snd).mul
    (hp.comp (f:=fun p : ℝ×ℝ => (p.1,lowZ p.1 p.2)) (F,s) (contDiffAt_fst.prodMk hh))

theorem low_jet (ht : Good F) : Jet low F (10^31) (10^31) (10^31) :=
  fixed_jet ht (fun _ h _ hs => Dlo_smooth h hs) (fun _ h _ hs => Dlo_jet h hs)

end
end PeakEarly.Body
