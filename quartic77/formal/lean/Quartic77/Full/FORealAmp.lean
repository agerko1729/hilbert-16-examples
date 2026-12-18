import Quartic77.Full.FORealGauge
import Quartic77.Full.FORealIntegral
import Quartic77.Full.FOProjective

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter MeasureTheory
open scoped Topology
variable {T : Tree} {k : Label} {P Q : Box} {w j x y κ : ℝ}

def defect (P : Box) (j w : ℝ) := P.A j w-trueA P j w
def defectD (P : Box) (j w : ℝ) := d1 P.A j w-trueAd P j w

lemma trueA_diff (P : Box) (j : ℝ) (hw : H w∈strip) : DifferentiableAt ℝ (trueA P j) w :=
  diffH (A_smooth (P.t j) hw)
lemma Box.Valid.defect_diff (v : P.Valid k) (j : ℝ) (hw : H w∈strip) :
    DifferentiableAt ℝ (defect P j) w := (diffW v.A_smooth).sub (trueA_diff _ _ hw)
lemma Box.Valid.dd (v : P.Valid k) (j : ℝ) (hw : H w∈strip) :
    HasDerivAt (fun t => defect P t w) (defectD P j w) j := by
  have ha := (A_der (P.t j) hw).comp j (P.t_der j)
  have hb := d1_has (v.A_smooth.contDiffAt (x:=(j,w)) |>.differentiableAt (by norm_num))
  exact (hb.sub ha).congr_deriv (by unfold defectD trueAd; ring)
lemma Box.Valid.d_smooth (v : P.Valid k) (hw : H w∈strip) : Smooth (defectD P) w := by
  have ha := Smooth.level (f:=rat.cur) (fun t _ hh => rat_good.cur_one t (strip_band hh)) hw
  exact (smooth_d v.A_smooth w).sub (ha.pull P)

lemma Box.Valid.defect_eq (v : P.Valid k) (hw : H w∈strip) :
    defect P x w - defect P y w = arc (defectD P) y x w :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => v.dd t hw)
    ((v.d_smooth hw).cont.intervalIntegrable y x)).symm

namespace Valid
variable (h : Valid T k) (hr : Rooted T) (hw : w∈dom)
include h hr hw

lemma a_osc (hp : T.Has P) (hx : x∈span) (hy : y∈span) :
    Close (2*(1/10^513)) (defect P x) (defect P y) w := by
  wlog ho : y ≤ x generalizing x y
  · have he := this hy hx (le_of_not_ge ho)
    exact ⟨by rw [abs_sub_comm];exact he.val,by rw [abs_sub_comm];exact he.der⟩
  have v := h.panel P hp
  have hw' := H_strip hw
  have hv := (v.d_smooth hw').arc_size hy hx ho (fun t ht => h.ad_error hr hp ht hw)
  have he : (fun z => defect P x z - defect P y z) =ᶠ[𝓝 w] arc (defectD P) y x :=
    (H_event hw').mono (fun z hz => v.defect_eq hz)
  exact Close.of_size (v.defect_diff x hw') (v.defect_diff y hw') (hv.congr he)

omit hr in
lemma a_join (hp : T.Has P) (hq : T.Has Q) (he : Join P Q) :
    Close (2*(1/10^513)) (defect P 1) (defect Q (-1)) w := by
  have ht : trueA P 1 = trueA Q (-1) := by
    funext z; rw [trueA,trueA,Box.t_right,Box.t_left,he.meet]
  have hd (B : Box) (hB : T.Has B) (j : ℝ) :
      deriv (defect B j) w = deriv (B.A j) w - deriv (trueA B j) w :=
    deriv_fun_sub (diffW (h.panel B hB).A_smooth) (trueA_diff B j (H_strip hw))
  have hi := (he.A w hw).mono (show tol ≤ 2*(1/10^513) by norm_num [tol])
  constructor
  · rw [defect,defect,ht,sub_sub_sub_cancel_right];exact hi.val
  · rw [hd P hp,hd Q hq,ht,sub_sub_sub_cancel_right];exact hi.der

omit hr in
lemma a_odd : Size tol (fun z => defect T.first (-1) z + defect T.last 1 z) w := by
  apply (h.odd w hw).congr
  filter_upwards [H_event (H_strip hw)] with z hz
  unfold defect trueA amp
  rw [Box.t_left,Box.t_right,h.first,h.last,A_end hz]
  ring

lemma a_global (hp : T.Has P) (hq : T.Has Q) (hx : x∈span) (hy : y∈span) :
    Close (1/10^509) (defect P x) (defect Q y) w := by
  have hv := Tree.osc (f:=fun P x => defect P x w) h.join (by positivity : (0:ℝ) ≤ 2*(1/10^513))
    (fun _ hz _ hx _ hy => (h.a_osc hr hw hz hx hy).val)
    (fun _ _ ha hb he => (h.a_join hw ha hb he).val) hp hq hx hy
  have hd := Tree.osc (f:=fun P x => deriv (defect P x) w) h.join (by positivity : (0:ℝ) ≤ 2*(1/10^513))
    (fun _ hz _ hx _ hy => (h.a_osc hr hw hz hx hy).der)
    (fun _ _ ha hb he => (h.a_join hw ha hb he).der) hp hq hx hy
  have hn : (T.size:ℝ) ≤ 1000 := by exact_mod_cast h.count
  have hu : 2*(T.size:ℝ)*(2*(1/10^513)) ≤ 1/10^509 := by linarith only [hn]
  exact ⟨hv.trans hu,hd.trans hu⟩

lemma a_close (hp : T.Has P) (hj : j∈span) : Close (1/10^508) (P.A j) (trueA P j) w := by
  have h₁ := h.a_global hr hw hp T.has_first hj (show -1∈span by norm_num [span])
  have h₂ := h.a_global hr hw hp T.has_last hj (show 1∈span by norm_num [span])
  have ht := h.a_odd hw
  have hd := ht.der
  rw [deriv_fun_add ((h.panel _ T.has_first).defect_diff _ (H_strip hw))
     ((h.panel _ T.has_last).defect_diff _ (H_strip hw))] at hd
  have aux {x y z : ℝ} (h₁ : |x-y| ≤ 1/10^509) (h₂ : |x-z| ≤ 1/10^509) (h₃ : |y+z| ≤ tol) :
      |x| ≤ 1/10^508 := by
    unfold tol at h₃
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have he : Size (1/10^508) (defect P j) w :=
    ⟨aux h₁.val h₂.val ht.val,aux h₁.der h₂.der hd⟩
  exact Close.of_size (diffW (h.panel P hp).A_smooth) (trueA_diff P j (H_strip hw)) he

end Valid
end CertReal

end
end Full77
