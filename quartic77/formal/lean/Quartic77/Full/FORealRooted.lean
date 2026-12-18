import Quartic77.Full.FORealReach
import Quartic77.Full.FORealScale
import Quartic77.Full.FOAxes

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter
open scoped Topology
variable {T : Tree} {k : Label} {P : Box} {w j t κ : ℝ}

def Rooted (T : Tree) : Prop := ∀ P, T.Has P → ∀ j ∈ span, ∀ w ∈ dom,
  Close (1/10^535) (P.lam j) (trueLam P j) w ∧ Close (1/10^535) (d1 P.lam j) (trueLd P j) w

lemma Size.congr {f g : ℝ → ℝ} (h : Size κ f w) (he : g =ᶠ[𝓝 w] f) : Size κ g w :=
  ⟨by rw [he.self_of_nhds];exact h.val,by rw [he.deriv_eq];exact h.der⟩

lemma H_der (w : ℝ) : HasDerivAt H (4*a^2) w := hasDerivAt_const_mul _
lemma H_event (hw : H w ∈ strip) : ∀ᶠ x in 𝓝 w, H x ∈ strip :=
  (H_der w).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hw)

lemma diffH {f : ℝ → ℝ → ℝ} (hf : ContDiffAt ℝ 1 (uncurry f) (t,H w)) :
    DifferentiableAt ℝ (fun z => f t (H z)) w :=
  ((d2_has hf.differentiableAt_one).comp w (H_der w)).differentiableAt

lemma diffW {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (uncurry f)) : DifferentiableAt ℝ (f j) w :=
  (d2_has (hf.contDiffAt.differentiableAt (by norm_num))).differentiableAt

lemma diffD {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (uncurry f)) : DifferentiableAt ℝ (d1 f j) w :=
  (d2_has (d1_smooth hf.contDiffAt).differentiableAt_one).differentiableAt

lemma Box.Valid.lam_bound (hp : P.Valid k) (hj : j∈span) (hw : w∈dom) : Size 2 (P.lam j) w := by
  have h := hp.lam_size j hj w (dom_wide hw)
  have he : 1 ≤ 1+(P.t j)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hx : |P.lam j w*(1+(P.t j)^2)| ≤ 2 := abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans he)] at hx
  exact ⟨(le_mul_of_one_le_right (abs_nonneg _) he).trans hx,(hp.lw_size j hj w (dom_wide hw)).trans (by norm_num)⟩

namespace Valid
variable (h : Valid T k) (hr : Rooted T) (hp : T.Has P) (hj : j∈span) (hw : w∈dom)
include h hr hp hj hw

theorem reach (hκ : 1/10^535 ≤ κ) (hu : κ ≤ 1) : Reach κ (P.t j) P.i w (P.lam j) (trueLam P j) := by
  have hv := h.panel P hp
  have hq := rat_good.lam_smooth (P.t j) (H_band (dom_wide hw))
  have hd : DifferentiableAt ℝ (trueLam P j) w := diffH (hq.of_le (by norm_num))
  refine ⟨hv.order.t_mem hj,hv.order.i_mem,?_⟩
  exact (Match.of_close (diffW hv.lam_smooth) hd (hv.lam_bound hj hw)
    ((hr P hp j hj w hw).1.mono hκ) hu).mono (by norm_num)

theorem slope (hκ : 1/10^535 ≤ κ) (hu : κ ≤ 1) : Match κ 6 (d1 P.lam j) (trueLd P j) w := by
  have hv := h.panel P hp
  have hq := rat_good.lam_smooth (P.t j) (H_band (dom_wide hw))
  have hd : DifferentiableAt ℝ (trueLd P j) w := (diffH (d1_smooth (hq.of_le (by norm_num)))).const_mul _
  exact (Match.of_close (diffD hv.lam_smooth) hd (hv.ld_size j hj w hw)
    ((hr P hp j hj w hw).2.mono hκ) hu).mono (by norm_num)

theorem lw : |deriv (trueLam P j) w| ≤ 1/10^26 := by
  have hh := (hr P hp j hj w hw).1.der
  have hi := (h.panel P hp).lw_size j hj w (dom_wide hw)
  change |deriv (P.lam j) w| ≤ _ at hi
  rw [abs_sub_comm] at hh
  linarith only [hi,hh,abs_sub_abs_le_abs_sub (deriv (trueLam P j) w) (deriv (P.lam j) w)]

end Valid
end CertReal

end
end Full77
