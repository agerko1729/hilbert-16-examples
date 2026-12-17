import Quartic75.Exterior.PEBodyAxis

/-! # Estimates for the rationalized middle-interval corrections -/
namespace PeakEarly.Body
open Function Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F t : ℝ} {z : ℝ → ℝ}

private lemma quotJet (h : Track z F) (hg : Good F) {f g : ℝ → ℝ}
    (hf : Jet f F (2*10^4) (10^6) (10^14))
    (hd : Jet g F (2+2) (10^8+10^8) (10^19+10^19)) (hl : 1/100 ≤ g F) :
    Jet (fun x => f x/((z x)^2*delta*g x)) F (10^9) (10^20) (10^30) := by
  have hv := hd.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hl)) (inv_bound (by norm_num) hl)
  have hh := ((hf.mul (h.inv hg).sq).mul (Jet.const idelta)).mul hv
  rw [show (fun x => f x/((z x)^2*delta*g x)) =
      (fun x => f x*((z x)⁻¹)^2*delta⁻¹*(g x)⁻¹) by
        funext x; simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring]
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

theorem Track.EUjet (h : Track z F) (hg : Good F) (hl : z F ∈ Icc (Z F) Ym) :
    Jet (fun x => EU x (z x)) F (10^9) (10^20) (10^30) := by
  have hu := hg.patch_u hl
  have he := hu.trans (u_le_e F (z F))
  exact quotJet h hg (h.poly a3_size a4_size a5_size) ((h.uejet hg he).add (h.ujet hg hu))
    (show 1/100 ≤ ue (z F)+uAbs F (z F) by linarith only [hu,he])

theorem Track.EWjet (h : Track z F) (hg : Good F) :
    Jet (fun x => EW x (z x)) F (10^9) (10^20) (10^30) := by
  have he := we_lower (z:=z F) (by linarith only [h.lo,hg.small])
  exact quotJet h hg (h.poly a0_size a1_size a2_size) ((h.wejet hg).add (h.wjet hg))
    (show 1/100 ≤ we (z F)+wAbs F (z F) by linarith only [he,w_le_a F (z F)])

theorem EU_smooth (hg : Good F) (ht : t ∈ Icc (Z F) Ym) :
    ContDiffAt ℝ 2 (uncurry EU) (F,t) := by
  have hp := hg.Zp.trans_le ht.1
  have hu : 0 < uAbs F t := lt_of_lt_of_le (by norm_num) (hg.patch_u ht)
  have he := hu.trans_le (u_le_e F t)
  have hb : ContDiffAt ℝ 2 (fun x : ℝ×ℝ => x.2^2*delta) (F,t) := by fun_prop
  exact (h2_smooth.contDiffAt.comp (f:=Prod.snd) (F,t) contDiffAt_snd).div
    (hb.mul (((eu_smooth he).comp (f:=Prod.snd) (F,t) contDiffAt_snd).add (u_smooth hp hu)))
    (mul_pos (mul_pos (sq_pos_of_pos hp) Dyadic.ChordForm.delta_pos) (add_pos he hu)).ne'

theorem EW_smooth (hg : Good F) (ht : t ∈ Icc (Z F) Ym) :
    ContDiffAt ℝ 2 (uncurry EW) (F,t) := by
  have hp := hg.Zp.trans_le ht.1
  have he : 0 < we t :=
    lt_of_lt_of_le (by norm_num) (we_lower (by linarith only [ht.1,hg.small,hg.lower]))
  have hw := he.trans_le (w_le_a F t)
  have hb : ContDiffAt ℝ 2 (fun x : ℝ×ℝ => x.2^2*delta) (F,t) := by fun_prop
  exact (h1_smooth.contDiffAt.comp (f:=Prod.snd) (F,t) contDiffAt_snd).div
    (hb.mul (((ew_smooth he).comp (f:=Prod.snd) (F,t) contDiffAt_snd).add (wa_smooth hp hw)))
    (mul_pos (mul_pos (sq_pos_of_pos hp) Dyadic.ChordForm.delta_pos) (add_pos he hw)).ne'

end
end PeakEarly.Body
