import Quartic77.Upper.Full.Energy
import Quartic77.Upper.Full.Regular
import Quartic77.Full.FORealAmp
import Quartic77.Full.FORealNum

/-! Uniform comparison of angular derivatives and odd primitives. -/
namespace Full77.Upper
open Quartic77.Fixed CertReal Set Function ArcSize
noncomputable section
set_option autoImplicit false
variable {P Q : Box} {T : Tree} {k : Label} {j w x y δ κ C : ℝ}

abbrev Pair (κ C x y : ℝ) := Match κ C (fun _ => x) (fun _ => y) 0

theorem pair (hl : |x| ≤ C) (he : |x-y| ≤ κ) (hs : κ ≤ 1) : Pair κ (C+1) x y := by
  refine Match.of_close (differentiableAt_const x) (differentiableAt_const y) ?_ ?_ hs
  · exact ⟨hl,by simpa using (abs_nonneg x).trans hl⟩
  · exact ⟨he,by simpa using (abs_nonneg (x-y)).trans he⟩

abbrev Near (κ t i v u : ℝ) := Reach κ t i 0 (fun _ => v) (fun _ => u)

theorem Checked.near (h : Checked T k w δ) (hp : T.Has P) (hj : j∈span)
    (hd : 10^6*δ ≤ κ) (hu : κ ≤ 1) :
    Near κ (P.t j) P.i (P.lam j w) (trueLam P j w) := by
  have b := h.panel P hp
  have hx : |P.lam j w| ≤ 2 := by
    rw [abs_of_pos (b.safe j hj).v_pos]
    linarith only [(b.safe j hj).vhi]
  exact ⟨b.order.t_mem hj,b.order.i_mem,(pair hx ((h.radius hp hj).trans hd) hu).mono (by norm_num)⟩

private theorem den_bounds {t : ℝ} (ht : t∈span) (hw : H w∈band) :
    1 ≤ 2*coeff.den t (lam t w) ∧ 1/10 ≤ 2*rat.Q t (H w)*rat.K t (H w)*rat.den t (H w) := by
  have hs := true_safe ht hw
  have hr : 2 ≤ coeff.den t (lam t w) := by rw [den_eq,Q_eq,K_eq]; exact hs.den_lower
  have hq : 9/10 ≤ rat.Q t (H w) := by rw [Rays.Q_eq]; exact hs.Qlo
  have hk : 5/100 ≤ rat.K t (H w) := by rw [Rays.K_eq]; exact hs.Klo
  refine ⟨by linarith only [hr],?_⟩
  rw [lam,den_true] at hr
  have hm := mul_le_mul hq hk (by norm_num) (by linarith only [hq])
  have hh := mul_le_mul hm hr (by norm_num) (by linarith only [hm])
  linarith only [hh]

namespace Checked
variable (h : Checked T k w δ) (hp : T.Has P) (hj : j∈span)
include h hp hj

theorem slope : |d1 P.lam j w-trueLd P j w| ≤ 10^15*δ := by
  have b := h.panel P hp
  have r := h.near hp hj le_rfl (by linarith only [h.tiny])
  have hd := Match.const (w:=0) r.radius.nonneg (b.ld_size j hj)
  have hs := (r.denm.scale two_abs).mul hd
  have ht := (r.km.scale (prod m_abs (Jd_abs r.x r.y))).add (r.qm.scale (Ld_abs r.x r.y))
  have hm : Pair (10^6*δ) (10^8) (P.turn j w)
      (coeff.turn (P.t j) P.i (trueLam P j w) (d1 P.lam j w)) :=
    (hs.add (r.radius.mul ht)).mono (by norm_num)
  let a := 2*coeff.den (P.t j) (trueLam P j w)
  let z := d1 P.lam j w-trueLd P j w
  have ha : 1 ≤ a := (den_bounds r.x h.within).1
  have he : coeff.turn (P.t j) P.i (trueLam P j w) (d1 P.lam j w) = a*z := by
    have h₀ : coeff.turn (P.t j) P.i (trueLam P j w) (trueLd P j w) = 0 :=
      turn_true _ _ h.within
    unfold Coeff.turn at h₀ ⊢
    unfold a z
    linear_combination h₀
  rw [he] at hm
  have hv : |a*z-P.turn j w| ≤ 10^8*(10^6*δ) := by rw [abs_sub_comm];exact hm.val.close
  have hw := abs_sub_abs_le_abs_sub (a*z) (P.turn j w)
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans ha)] at hw
  change |z| ≤ _
  linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg z),hw,hv,b.turn j hj,h.nonneg]

theorem ad : |d1 P.A j w-trueAd P j w| ≤ 10^26*δ := by
  have b := h.panel P hp
  have r := h.near hp hj le_rfl (by linarith only [h.tiny])
  have hd := Match.const (w:=0) r.radius.nonneg (b.Ad_size j hj)
  let a := 2*rat.Q (P.t j) (H w)*rat.K (P.t j) (H w)*rat.den (P.t j) (H w)
  let z := d1 P.A j w-trueAd P j w
  have ha : 1/10 ≤ a := (den_bounds r.x h.within).2
  have he : coeff.gauge (P.t j) P.i (trueLam P j w) (d1 P.A j w) = a*z :=
    gauge_true _ _ _ h.within _
  have hm : |P.gauge j w-coeff.gauge (P.t j) P.i (trueLam P j w) (d1 P.A j w)| ≤
      10^18*(10^6*δ) := (r.gauge hd).val.close
  rw [he,abs_sub_comm] at hm
  have hw := abs_sub_abs_le_abs_sub (a*z) (P.gauge j w)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ a by linarith only [ha])] at hw
  change |z| ≤ _
  linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg z),hw,hm,b.gauge j hj,h.nonneg]

omit hj in
theorem a_osc (hx : x∈span) (hy : y∈span) :
    |defect P x w-defect P y w| ≤ 2*(10^26*δ) := by
  have hd (u : ℝ) : HasDerivAt (fun t => defect P t w) (defectD P u w) u := by
    have ha := (A_der (P.t u) h.within).comp u (P.t_der u)
    have hb := d1_has ((h.panel P hp).A_smooth.contDiffAt (x:=(u,w)) |>.differentiableAt (by norm_num))
    exact (hb.sub ha).congr_deriv (by unfold defectD trueAd;ring)
  exact span_osc (fun u _ => (hd u).differentiableAt)
    (fun u hu => by rw [(hd u).deriv]; exact h.ad hp hu) hx hy

theorem a_global (hq : T.Has Q) (hy : y∈span) : |defect P j w-defect Q y w| ≤ 10^30*δ := by
  have hg (R S : Box) (_hr : T.Has R) (_hs : T.Has S) (e : Edge w δ R S) :
      |defect R 1 w - defect S (-1) w| ≤ 2*(10^26*δ) := by
    have he : trueA R 1 w = trueA S (-1) w := by rw [trueA,trueA,Box.t_right,Box.t_left,e.meet]
    rw [defect,defect,he,sub_sub_sub_cancel_right]
    linarith only [e.A,h.nonneg]
  have hu := Tree.osc (f:=fun R t => defect R t w) h.join
    (show 0 ≤ 2*(10^26*δ) by linarith only [h.nonneg])
    (fun _ hr _ hx _ hy => h.a_osc hr hx hy) hg hp hq hj hy
  have ht : (T.size:ℝ) ≤ 1000 := by exact_mod_cast h.count
  linarith only [hu,h.nonneg,mul_le_mul_of_nonneg_right ht h.nonneg]

theorem amplitude : |P.A j w-trueA P j w| ≤ 10^31*δ := by
  have h₁ := h.a_global hp hj T.has_first (show -1∈span by norm_num [span])
  have h₂ := h.a_global hp hj T.has_last (show 1∈span by norm_num [span])
  have he : |defect T.first (-1) w+defect T.last 1 w| ≤ δ := by
    unfold defect trueA amp
    rw [Box.t_left,Box.t_right,h.first,h.last,A_end h.within]
    convert h.odd using 1
    congr 1
    ring
  change |defect P j w| ≤ _
  rw [abs_le] at h₁ h₂ he ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,he.1,he.2,h.nonneg]

end Checked
end
end Full77.Upper
