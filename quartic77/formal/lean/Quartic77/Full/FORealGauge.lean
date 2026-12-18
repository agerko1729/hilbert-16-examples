import Quartic77.Full.FORealRate
import Quartic77.Full.FORealRooted

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter
open scoped Topology
variable {T : Tree} {k : Label} {P : Box} {w j : ℝ}

def gDen (P : Box) (j w : ℝ) :=
  let t := P.t j
  let v := trueLam P j w
  2*coeff.Q t v*coeff.K t v*coeff.den t v

lemma gauge_dot (P : Box) (j : ℝ) (hw : H w ∈ strip) :
    DifferentiableAt ℝ (trueAd P j) w :=
  (diffH (rat_good.cur_one (P.t j) (strip_band hw))).const_mul _

namespace Valid
variable (h : Valid T k) (hr : Rooted T) (hp : T.Has P) (hj : j∈span) (hw : w∈dom)
include h hr hp hj hw

lemma g_den : Den 30 3 (gDen P j) w := by
  have r := h.reach hr hp hj hw le_rfl (by norm_num)
  have hw' := h.lw hr hp hj hw
  have hh := H_band (dom_wide hw)
  have he : trueLam P j w = rat.lam (P.t j) (H w) := rfl
  have hc : Den 1 0 (fun _ => 2) w :=
    ⟨differentiableAt_const _,by norm_num,by norm_num,by simp⟩
  exact (((hc.mul (r.qDen hw' hh he)).mul (r.kDen hw' hh he)).mul
    (r.denDen hw' hh he)).mono (by norm_num) (by norm_num)

lemma ad_error : Size (1/10^513) (fun z => d1 P.A j z - trueAd P j z) w := by
  have hv := h.panel P hp
  have hD : DifferentiableAt ℝ (d1 P.A j) w := diffD hv.A_smooth
  have r := h.reach hr hp hj hw le_rfl (by norm_num)
  have ha := Match.equal r.radius.nonneg hD (hv.Ad_size j hj w hw)
  have hb := (r.gauge ha).close.size (hv.gauge j hj w hw)
  have he : (fun z => gDen P j z*(d1 P.A j z-trueAd P j z)) =ᶠ[𝓝 w]
      (fun z => coeff.gauge (P.t j) P.i (trueLam P j z) (d1 P.A j z)) := by
    filter_upwards [H_event (H_strip hw)] with z hz
    simp only [gDen,trueAd,trueLam,lam,Q_true,K_true,den_true]
    exact (gauge_true (P.t j) P.i _ (strip_band hz) _).symm
  exact ((h.g_den hr hp hj hw).bound (hD.sub (gauge_dot P j (H_strip hw))) (hb.congr he)).mono
    (by norm_num [tol])

lemma ad_close : Close (1/10^513) (d1 P.A j) (trueAd P j) w :=
  Close.of_size (diffD (h.panel P hp).A_smooth) (gauge_dot P j (H_strip hw)) (h.ad_error hr hp hj hw)

end Valid
end CertReal

end
end Full77
