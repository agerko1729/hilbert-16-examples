import Quartic77.Exterior.PeakTile

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPVal, EPCtrl, EPCtrl2, EPCtrlInv2, EPCoordsCC, EPCoordsWC, EPCoordsCtrl. -/

/-! # Uniform estimates under arithmetic in the peak charts -/
namespace Peak77
noncomputable section

structure Val (j : Bool) (f : FN) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ b X t, tile j X t → |f b X t| ≤ C
  lip : ∀ b b' X t X' t', tile j X t → tile j X' t' →
    |f b X t - f b' X' t'| ≤ C*(tiny+|X-X'|+|t-t'|)

structure Ctrl (j : Bool) (f : FN) (C : ℝ) : Prop where
  smooth : ∀ b X t, tile j X t → ContDiffAt ℝ 1 (Function.uncurry (f b)) (X,t)
  val : Val j f C
  fst : Val j (fun b => d1 (f b)) C
  snd : Val j (fun b => d2 (f b)) C

variable {j : Bool} {f g : FN} {C D k : ℝ}
private lemma delta_nn (x t y u : ℝ) : 0 ≤ tiny+|x-y|+|t-u| := by
  have := tiny_pos
  positivity

namespace Val

theorem pair (h : Val j f C) (b c : Bool) {x t y u : ℝ}
    (ht : tile j x t) (hu : tile j y u) :
    PairBound (tiny+|x-y|+|t-u|) C (f b x t) (f c y u) :=
  ⟨h.size _ _ _ ht,h.size _ _ _ hu,h.lip _ _ _ _ _ _ ht hu⟩

theorem of_pair (h : ∀ b c x t y u, tile j x t → tile j y u →
    PairBound (tiny+|x-y|+|t-u|) C (f b x t) (f c y u)) : Val j f C := by
  have h₀ := tile_base j
  exact ⟨(h false false v0 0 v0 0 h₀ h₀).nonneg,
    fun b x t ht => (h b b x t x t ht ht).left,
    fun b c x t y u ht hu => (h b c x t y u ht hu).close⟩

theorem congr (h : Val j f C) (he : ∀ b X t, tile j X t → f b X t = g b X t) :
    Val j g C := by
  apply of_pair
  intro b c x t y u ht hu
  rw [← he _ _ _ ht, ← he _ _ _ hu]
  exact h.pair b c ht hu

theorem mono (h : Val j f C) (hd : C ≤ D) : Val j f D :=
  of_pair fun b c _ _ _ _ ht hu => (h.pair b c ht hu).mono (delta_nn _ _ _ _) hd

theorem add (h : Val j f C) (w : Val j g D) : Val j (fun b x t => f b x t + g b x t) (C+D) :=
  of_pair fun b c _ _ _ _ ht hu => (h.pair b c ht hu).add (w.pair b c ht hu)
theorem sub (h : Val j f C) (w : Val j g D) : Val j (fun b x t => f b x t - g b x t) (C+D) :=
  of_pair fun b c _ _ _ _ ht hu => (h.pair b c ht hu).sub (w.pair b c ht hu)
theorem mul (h : Val j f C) (w : Val j g D) : Val j (fun b x t => f b x t * g b x t) (2*C*D) :=
  of_pair fun b c _ _ _ _ ht hu => (h.pair b c ht hu).mul (w.pair b c ht hu)
theorem neg (h : Val j f C) : Val j (fun b x t => -f b x t) C :=
  of_pair fun b c _ _ _ _ ht hu => (h.pair b c ht hu).neg

theorem const {w : ℝ} (hw : |w| ≤ C) : Val j (fun _ _ _ => w) C :=
  of_pair fun _ _ _ _ _ _ _ _ => Cap75.PairBound.equal (delta_nn _ _ _ _) hw

theorem inv (h : Val j f C) (hk : 0 < k) (hl : ∀ b X t, tile j X t → 1/k ≤ f b X t) :
    Val j (fun b x t => (f b x t)⁻¹) (k+k^2*C) :=
  of_pair fun b c _ _ _ _ ht hu =>
    (h.pair b c ht hu).inv (delta_nn _ _ _ _) hk (hl _ _ _ ht) (hl _ _ _ hu)

theorem inverseDerivative (h : Val j f C) (w : Val j g C) (hk : 0 < k)
    (hl : ∀ b X t, tile j X t → 1/k ≤ f b X t) :
    Val j (fun b x t => -g b x t / (f b x t)^2) (4*(k+1)^3*(C+1)^2) :=
  of_pair fun b c _ _ _ _ ht hu =>
    (h.pair b c ht hu).inverseDerivative (w.pair b c ht hu)
      (delta_nn _ _ _ _) hk (hl _ _ _ ht) (hl _ _ _ hu)

end Val

namespace Ctrl

theorem mono (h : Ctrl j f C) (hd : C ≤ D) : Ctrl j f D :=
  ⟨h.smooth, h.val.mono hd, h.fst.mono hd, h.snd.mono hd⟩

theorem deriv1 (h : Ctrl j f C) (b : Bool) {x t : ℝ} (ht : tile j x t) :
    HasDerivAt (fun z => f b z t) (d1 (f b) x t) x := by
  have h' := (h.smooth b x t ht).differentiableAt (by norm_num)
  exact (h'.comp x (show DifferentiableAt ℝ (fun z => (z,t)) x by fun_prop)).hasDerivAt

theorem deriv2 (h : Ctrl j f C) (b : Bool) {x t : ℝ} (ht : tile j x t) :
    HasDerivAt (f b x) (d2 (f b) x t) t := by
  have h' := (h.smooth b x t ht).differentiableAt (by norm_num)
  exact (h'.comp t (show DifferentiableAt ℝ (fun z => (x,z)) t by fun_prop)).hasDerivAt

theorem of_scalar {q : Bool → ℝ} (h : Val j (fun b _ _ => q b) C) :
    Ctrl j (fun b _ _ => q b) C := by
  have hz : Val j (fun _ _ _ => (0:ℝ)) C := Val.const (by simpa using h.nonneg)
  exact ⟨fun _ _ _ _ => contDiffAt_const, h,
    hz.congr (by intros; simp [d1]), hz.congr (by intros; simp [d2])⟩

theorem const {z : ℝ} (hz : |z| ≤ C) : Ctrl j (fun _ _ _ => z) C :=
  of_scalar (Val.const hz)

theorem v : Ctrl j (fun _ X _ => X) 3 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,⟨by norm_num, fun _ _ _ h => (coords h).1,?_⟩,?_,?_⟩
  · intro b c x t y u _ _
    linarith only [tiny_pos,abs_nonneg (x-y),abs_nonneg (t-u)]
  · exact (Val.const (show |(1:ℝ)| ≤ 3 by norm_num)).congr (by intros; simp [d1])
  · exact (Val.const (show |(0:ℝ)| ≤ 3 by norm_num)).congr (by intros; simp [d2])

theorem u : Ctrl j (fun _ _ t => t) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_snd,⟨by norm_num, fun _ _ _ h => (coords h).2,?_⟩,?_,?_⟩
  · intro b c x t y u _ _
    linarith only [tiny_pos,abs_nonneg (x-y),abs_nonneg (t-u)]
  · exact (Val.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d1])
  · exact (Val.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d2])

theorem small {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ tiny^10) :
    Ctrl j (fun b _ _ => if b then z else 0) tiny := by
  have ha := tiny_pos
  have hb : tiny ≤ 1 := tiny_small.trans (by norm_num)
  have hc : z ≤ tiny^2 := hz'.trans (pow_le_pow_of_le_one ha.le hb (by decide))
  have hq (b : Bool) : 0 ≤ (if b then z else 0) ∧ (if b then z else 0) ≤ z := by
    cases b <;> simp [hz]
  apply of_scalar
  constructor
  · exact ha.le
  · intro b _ _ _
    rw [abs_of_nonneg (hq b).1]
    exact (hq b).2.trans (hc.trans (by nlinarith))
  · intro b c x t y u _ _
    calc
      _ ≤ z := abs_le.mpr ⟨by linarith [(hq b).1,(hq c).2],by linarith [(hq b).2,(hq c).1]⟩
      _ ≤ _ := hc.trans (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right (abs_nonneg (x-y))).trans (le_add_of_nonneg_right (abs_nonneg (t-u)))) ha.le)

theorem ep : Ctrl j (fun b _ _ => Peak77.ep b) tiny := small eps_pos.le eps_small.le
theorem rate : Ctrl j (fun b _ _ => Peak77.rate b) tiny := small Center77.rho_pos.le Center77.rho_small.le

end Ctrl
end
end Peak77

namespace Peak77.Ctrl
noncomputable section
open Filter
open scoped Topology
variable {j : Bool} {f g : FN} {C D k : ℝ}

theorem add (h : Ctrl j f C) (w : Ctrl j g D) :
    Ctrl j (fun b x t => f b x t + g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).add (w.smooth b x t ht),
    h.val.add w.val, ?_, ?_⟩
  · refine (h.fst.add w.fst).congr ?_
    intro b x t ht
    exact ((h.deriv1 b ht).add (w.deriv1 b ht)).deriv.symm
  · refine (h.snd.add w.snd).congr ?_
    intro b x t ht
    exact ((h.deriv2 b ht).add (w.deriv2 b ht)).deriv.symm

theorem sub (h : Ctrl j f C) (w : Ctrl j g D) :
    Ctrl j (fun b x t => f b x t - g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).sub (w.smooth b x t ht),
    h.val.sub w.val, ?_, ?_⟩
  · refine (h.fst.sub w.fst).congr ?_
    intro b x t ht
    exact ((h.deriv1 b ht).sub (w.deriv1 b ht)).deriv.symm
  · refine (h.snd.sub w.snd).congr ?_
    intro b x t ht
    exact ((h.deriv2 b ht).sub (w.deriv2 b ht)).deriv.symm

theorem mul (h : Ctrl j f C) (w : Ctrl j g D) :
    Ctrl j (fun b x t => f b x t * g b x t) (4*C*D) := by
  have hC := h.val.nonneg
  have hD := w.val.nonneg
  have h1 : 2*C*D ≤ 4*C*D := by gcongr; norm_num
  have h2 : 2*C*D + 2*C*D ≤ 4*C*D := le_of_eq (by ring)
  refine ⟨fun b x t ht => (h.smooth b x t ht).mul (w.smooth b x t ht),
    (h.val.mul w.val).mono h1, ?_, ?_⟩
  · refine (((h.fst.mul w.val).add (h.val.mul w.fst)).mono h2).congr ?_
    intro b x t ht
    exact ((h.deriv1 b ht).mul (w.deriv1 b ht)).deriv.symm
  · refine (((h.snd.mul w.val).add (h.val.mul w.snd)).mono h2).congr ?_
    intro b x t ht
    exact ((h.deriv2 b ht).mul (w.deriv2 b ht)).deriv.symm

theorem neg (h : Ctrl j f C) : Ctrl j (fun b x t => -f b x t) C :=
  ⟨fun b x t ht => (h.smooth b x t ht).neg, h.val.neg,
    h.fst.neg.congr (fun b _ _ ht => (h.deriv1 b ht).neg.deriv.symm),
    h.snd.neg.congr (fun b _ _ ht => (h.deriv2 b ht).neg.deriv.symm)⟩

theorem inv (h : Ctrl j f C) (hk : 0 < k) (hl : ∀ b X t, tile j X t → 1/k ≤ f b X t) :
    Ctrl j (fun b x t => (f b x t)⁻¹) (4*(k+1)^3*(C+1)^2) := by
  have hC := h.val.nonneg
  have h' : k + k^2*C ≤ 4*(k+1)^3*(C+1)^2 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hp (b x t) (ht : tile j x t) := ((one_div_pos.mpr hk).trans_le (hl b x t ht)).ne'
  refine ⟨fun b x t ht => (h.smooth b x t ht).inv (hp b x t ht),
    (h.val.inv hk hl).mono h',?_,?_⟩
  · exact (h.val.inverseDerivative h.fst hk hl).congr
      (fun b x t ht => ((h.deriv1 b ht).inv (hp b x t ht)).deriv.symm)
  · exact (h.val.inverseDerivative h.snd hk hl).congr
      (fun b x t ht => ((h.deriv2 b ht).inv (hp b x t ht)).deriv.symm)

theorem congr (h : Ctrl j f C)
    (he : ∀ b x t, tile j x t →
      Function.uncurry (f b) =ᶠ[𝓝 (x,t)] Function.uncurry (g b)) : Ctrl j g C := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).congr_of_eventuallyEq (he b x t ht).symm,
    h.val.congr (fun b x t ht => (he b x t ht).self_of_nhds), ?_, ?_⟩
  · apply h.fst.congr
    intro b x t ht
    have hc : ContinuousAt (fun z : ℝ => (z,t)) x := by fun_prop
    exact ((he b x t ht).comp_tendsto hc).deriv_eq
  · apply h.snd.congr
    intro b x t ht
    have hc : ContinuousAt (fun z : ℝ => (x,z)) t := by fun_prop
    exact ((he b x t ht).comp_tendsto hc).deriv_eq

end
end Peak77.Ctrl

/-! # Estimates on two derivatives of functions on the peak charts -/
namespace Peak77
open Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

structure Ctrl2 (j : Bool) (f : FN) (C : ℝ) : Prop where
  smooth : ∀ b v u, tile j v u → ContDiffAt ℝ 2 (uncurry (f b)) (v,u)
  ctrl0 : Ctrl j f C
  ctrl1 : Ctrl j (fun b => d1 (f b)) C
  ctrl2 : Ctrl j (fun b => d2 (f b)) C

namespace Ctrl2
variable {j : Bool} {f g : FN} {C D : ℝ}

theorem mono (h : Ctrl2 j f C) (hd : C ≤ D) : Ctrl2 j f D :=
  ⟨h.smooth,h.ctrl0.mono hd,h.ctrl1.mono hd,h.ctrl2.mono hd⟩

theorem of_scalar {m : Bool → ℝ} (h : Val j (fun b _ _ => m b) C) :
    Ctrl2 j (fun b _ _ => m b) C := by
  have hz : Ctrl j (fun _ _ _ => (0:ℝ)) C := Ctrl.const (by simpa using h.nonneg)
  refine ⟨fun _ _ _ _ => contDiffAt_const,Ctrl.of_scalar h,?_,?_⟩
  · exact hz.congr (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact hz.congr (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d2])

theorem const {z : ℝ} (hz : |z| ≤ C) : Ctrl2 j (fun _ _ _ => z) C :=
  of_scalar (Val.const hz)

theorem ep : Ctrl2 j (fun b _ _ => Peak77.ep b) tiny := of_scalar Ctrl.ep.val

theorem v : Ctrl2 j (fun _ v _ => v) 3 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,Ctrl.v,?_,?_⟩
  · exact (Ctrl.const (show |(1:ℝ)| ≤ 3 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact (Ctrl.const (show |(0:ℝ)| ≤ 3 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d2])

theorem u : Ctrl2 j (fun _ _ u => u) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_snd,Ctrl.u,?_,?_⟩
  · exact (Ctrl.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact (Ctrl.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d2])

theorem congr (h : Ctrl2 j f C)
    (he : ∀ b x t, tile j x t → uncurry (f b) =ᶠ[𝓝 (x,t)] uncurry (g b)) : Ctrl2 j g C := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).congr_of_eventuallyEq (he b x t ht).symm,
    h.ctrl0.congr he,?_,?_⟩
  · apply h.ctrl1.congr
    intro b x t ht
    filter_upwards [eventually_eventually_nhds.2 (he b x t ht)] with z hz
    have eqn : uncurry (f b) =ᶠ[𝓝 z] uncurry (g b) := hz
    have hc : ContinuousAt (fun q : ℝ => (q,z.2)) z.1 := by fun_prop
    exact (eqn.comp_tendsto hc).deriv_eq
  · apply h.ctrl2.congr
    intro b x t ht
    filter_upwards [eventually_eventually_nhds.2 (he b x t ht)] with z hz
    have eqn : uncurry (f b) =ᶠ[𝓝 z] uncurry (g b) := hz
    have hc : ContinuousAt (fun q : ℝ => (z.1,q)) z.2 := by fun_prop
    exact (eqn.comp_tendsto hc).deriv_eq

theorem nearby (h : Ctrl2 j f C) (b : Bool) {x t : ℝ} (ht : tile j x t) :
    ∀ᶠ z in 𝓝 (x,t), DifferentiableAt ℝ (uncurry (f b)) (z.1,z.2) :=
  ((h.smooth b x t ht).eventually (by simp)).mono (fun _ hs => hs.differentiableAt (by norm_num))

theorem add (h : Ctrl2 j f C) (w : Ctrl2 j g D) :
    Ctrl2 j (fun b x t => f b x t + g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).add (w.smooth b x t ht),
    h.ctrl0.add w.ctrl0,?_,?_⟩
  · apply (h.ctrl1.add w.ctrl1).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d1_has hf).add (d1_has hg)).deriv.symm
  · apply (h.ctrl2.add w.ctrl2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d2_has hf).add (d2_has hg)).deriv.symm

theorem sub (h : Ctrl2 j f C) (w : Ctrl2 j g D) :
    Ctrl2 j (fun b x t => f b x t - g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).sub (w.smooth b x t ht),
    h.ctrl0.sub w.ctrl0,?_,?_⟩
  · apply (h.ctrl1.sub w.ctrl1).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d1_has hf).sub (d1_has hg)).deriv.symm
  · apply (h.ctrl2.sub w.ctrl2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d2_has hf).sub (d2_has hg)).deriv.symm

theorem mul (h : Ctrl2 j f C) (w : Ctrl2 j g D) :
    Ctrl2 j (fun b x t => f b x t * g b x t) (8*C*D) := by
  have h1 : 4*C*D ≤ 8*C*D := by linarith only [mul_nonneg h.ctrl0.val.nonneg w.ctrl0.val.nonneg]
  have h2 : 4*C*D + 4*C*D ≤ 8*C*D := le_of_eq (by ring)
  refine ⟨fun b x t ht => (h.smooth b x t ht).mul (w.smooth b x t ht),
    (h.ctrl0.mul w.ctrl0).mono h1,?_,?_⟩
  · apply (((h.ctrl1.mul w.ctrl0).add (h.ctrl0.mul w.ctrl1)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d1_has hf).mul (d1_has hg)).deriv.symm
  · apply (((h.ctrl2.mul w.ctrl0).add (h.ctrl0.mul w.ctrl2)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d2_has hf).mul (d2_has hg)).deriv.symm

theorem sq (h : Ctrl2 j f C) : Ctrl2 j (fun b x t => (f b x t)^2) (8*C*C) := by
  simpa only [pow_two] using h.mul h

end Ctrl2
end
end Peak77

/-! # Inversion with a uniform denominator bound -/
namespace Peak77.Ctrl2
open Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {f : FN} {C k E : ℝ}

theorem inv (h : Ctrl2 j f C) (hk : 0 < k) (hl : ∀ b x t, tile j x t → 1/k ≤ f b x t)
    (hu : 4*(k+1)^3*(C+1)^2 ≤ E) :
    Ctrl2 j (fun b x t => (f b x t)⁻¹) (E+16*C*E^2) := by
  have hp (b x t) (ht : tile j x t) := (one_div_pos.mpr hk).trans_le (hl b x t ht)
  have hg := (h.ctrl0.inv hk hl).mono hu
  have hC := h.ctrl0.val.nonneg
  have hE := hg.val.nonneg
  have h1 : E ≤ E+16*C*E^2 := le_add_of_nonneg_right (by positivity)
  have h2 : 4*C*(4*E*E) ≤ E+16*C*E^2 := by linarith only [hE]
  have hpos (b x t) (ht : tile j x t) : ∀ᶠ z in 𝓝 (x,t), 0 < f b z.1 z.2 :=
    (h.smooth b x t ht).continuousAt.eventually (lt_mem_nhds (hp b x t ht))
  refine ⟨fun b x t ht => (h.smooth b x t ht).inv (hp b x t ht).ne',hg.mono h1,?_,?_⟩
  · apply ((h.ctrl1.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d1_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]
  · apply ((h.ctrl2.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d2_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]

end
end Peak77.Ctrl2

/-! # Polynomial bounds in the peak coordinates -/
namespace Peak77.Coords
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem one_ctrl (j : Bool) : Ctrl2 j (fun _ _ _ => 1) 1 := Ctrl2.const (by norm_num)
theorem invq_ctrl (j : Bool) : Ctrl2 j (fun _ _ _ => q⁻¹) 1 := by
  apply Ctrl2.const
  rw [abs_of_pos (inv_pos.mpr q_pos),← one_div,div_le_one q_pos]
  linarith only [q_bounds.1]

theorem k_ctrl (j : Bool) : Ctrl2 j (fun _ v _ => k v) (10^4) := by
  have h : |a| ≤ 3 := by rw [abs_of_pos a_pos]; linarith only [a_bounds.2]
  have h' : |k0| ≤ 1 := abs_le.mpr ⟨by linarith only [k0_bounds.1],by linarith only [k0_bounds.2]⟩
  exact (((Ctrl2.const h).mul Ctrl2.v.sq).sub (Ctrl2.const h')).mono (by norm_num)

theorem Z_ctrl' (j : Bool) : Ctrl2 j (fun _ => Z) (10^5) := by
  have hx : |1-p/q| ≤ 1 := abs_le.mpr ⟨by linarith only [pq_bounds.1],pq_bounds.2.le⟩
  have h := ((one_ctrl j).sub (((one_ctrl j).add (k_ctrl j)).mul (invq_ctrl j))).sub
    ((Ctrl2.const hx).mul Ctrl2.u.sq)
  unfold Z
  simp only [div_eq_mul_inv] at h ⊢
  exact h.mono (by norm_num)

theorem Z_ctrl (j : Bool) : Ctrl2 j (fun _ => Z) G :=
  (Z_ctrl' j).mono (G_ge 5 (by decide))

theorem wSq_ctrl (j : Bool) : Ctrl2 j (fun _ => wSq) (10^5) := by
  have hp : |p| ≤ 2 := by rw [abs_of_pos p_pos]; linarith only [p_bounds.2]
  have h := (((one_ctrl j).sub ((Ctrl2.const hp).mul Ctrl2.u.sq)).add (k_ctrl j)).mul (invq_ctrl j)
  unfold wSq
  simp only [div_eq_mul_inv]
  exact h.mono (by norm_num)

theorem w_val (j : Bool) : Val j (fun _ => w) (10^6) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro b x y ht
    rw [abs_of_pos (w_pos _ _)]
    exact (w_bounds ht).2.trans (by norm_num)
  · intro b b' x y u v hx hu
    have hh := (wSq_ctrl j).ctrl0.val.lip b b' x y u v hx hu
    have he : wSq x y - wSq u v = (w x y - w u v)*(w x y + w u v) := by
      rw [← w_sq hx,← w_sq hu]
      ring
    have hp : 1/10 ≤ w x y + w u v := by linarith only [(w_bounds hx).1,(w_bounds hu).1]
    change |wSq x y - wSq u v| ≤ _ at hh
    rw [he,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hp)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hp (abs_nonneg (w x y-w u v))]

end
end Peak77.Coords

/-! # Bounds for both square-root branches through two derivatives -/
namespace Peak77.Coords
open Quartic77.Fixed Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

private lemma w_l (j : Bool) : ∀ (_ : Bool) v u, tile j v u → 1/20 ≤ w v u :=
  fun _ _ _ ht => (show (1:ℝ)/20 ≤ 5/100 by norm_num).trans (w_bounds ht).1

private lemma Vnum (j : Bool) : Ctrl j (fun _ v _ => a/q*v) 12 := by
  have h : |a/q| ≤ 1 := by
    rw [abs_of_pos (div_pos a_pos q_pos),div_le_one q_pos]
    linarith only [a_bounds.2,q_bounds.1]
  exact ((Ctrl.const h).mul Ctrl.v).mono (by norm_num)

private lemma Unum (j : Bool) : Ctrl j (fun _ _ u => -p/q*u) 12 := by
  have h : |-p/q| ≤ 1 := by
    rw [neg_div,abs_neg,abs_of_pos (div_pos p_pos q_pos),div_le_one q_pos]
    linarith only [p_bounds.2,q_bounds.1]
  exact ((Ctrl.const h).mul Ctrl.u).mono (by norm_num)

theorem w_ctrl0 (j : Bool) : Ctrl j (fun _ => w) (10^12) := by
  have hf := w_val j
  have hg := hf.inv (k:=20) (by norm_num) (w_l j)
  refine ⟨fun _ _ _ ht => (w_smooth₀ (w_margin ht)).of_le (by norm_num),
    hf.mono (by norm_num),?_,?_⟩
  · exact (((Vnum j).val.mul hg).mono (by norm_num)).congr (fun _ _ _ ht => (wv (w_margin ht)).symm)
  · exact (((Unum j).val.mul hg).mono (by norm_num)).congr (fun _ _ _ ht => (wu (w_margin ht)).symm)

theorem w_ctrl (j : Bool) : Ctrl2 j (fun _ => w) (10^32) := by
  have hf := w_ctrl0 j
  have hg := hf.inv (k:=20) (by norm_num) (w_l j)
  refine ⟨fun _ _ _ ht => w_smooth₀ (w_margin ht),hf.mono (by norm_num),?_,?_⟩
  · refine (((Vnum j).mul hg).mono (by norm_num)).congr ?_
    intro b x y ht
    filter_upwards [w_open (w_margin ht)] with z hz
    exact (wv hz).symm
  · refine (((Unum j).mul hg).mono (by norm_num)).congr ?_
    intro b x y ht
    filter_upwards [w_open (w_margin ht)] with z hz
    exact (wu hz).symm

theorem W_ctrl (j : Bool) : Ctrl2 j (fun _ => W j) (10^60) := by
  have hs : |sgn j| ≤ 1 := by cases j <;> norm_num [sgn]
  exact ((Ctrl2.const hs).mul (w_ctrl j)).mono (by norm_num)

end
end Peak77.Coords

/-! # Uniform comparison of all logarithm arguments on the peak charts -/
namespace Peak77.Coords
open Quartic77.Fixed Function Filter
noncomputable section
set_option autoImplicit false

theorem shift_ctrl (j : Bool) : Ctrl2 j (fun _ v u => Aux.shift u (W j v u)) (10^64) := by
  have h := ((Ctrl2.const Cap77.Geom.uU).mul Ctrl2.u).add ((Ctrl2.const Cap77.Geom.uW).mul (W_ctrl j))
  exact h.mono (by norm_num)

theorem K_ctrl (j : Bool) : Ctrl2 j (K j) G := by
  have h := (k_ctrl j).sub ((Ctrl2.ep.mono (show tiny ≤ 1 from tiny_small.trans (by norm_num))).mul
    (shift_ctrl j))
  exact h.mono (le_trans (by norm_num) (G_ge 66 (by decide)))

private lemma gap (j : Bool) : Ctrl2 j (fun _ v _ => v-u0) 4 := by
  have hh : |u0| ≤ 1 := abs_le.mpr ⟨by linarith only [u0_bounds.1],by linarith only [u0_bounds.2]⟩
  exact (Ctrl2.v.sub (Ctrl2.const hh)).mono (by norm_num)

private lemma cs : |c| ≤ 1 := by rw [abs_of_pos c_pos]; linarith only [c_bounds.2]
private lemma es : |e| ≤ 1 := by rw [abs_of_pos e_pos]; linarith only [e_bounds.2]
private lemma ds : |d| ≤ 1 := abs_le.mpr ⟨by linarith only [d_bounds.1],by linarith only [d_bounds.2]⟩

theorem w0_ctrl (j : Bool) : Ctrl2 j (fun _ v _ => w0 v) (10^3) := by
  have hc : |c⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr c_pos),← one_div,div_le_iff₀ c_pos]
    linarith only [c_bounds.1]
  have h := ((Ctrl2.const ds).add ((Ctrl2.const es).mul (gap j))).mul (Ctrl2.const hc)
  unfold w0
  simp only [div_eq_mul_inv]
  exact h.mono (by norm_num)

theorem g_ctrl (j : Bool) : Ctrl2 j (fun _ => g) (10^180) := by
  have hd := ((w_ctrl j).add (w0_ctrl j)).mono (show 10^32+10^3 ≤ (10:ℝ)^33 by norm_num)
  have hl (_ : Bool) v u (ht : tile j v u) : 1/4 ≤ w v u + w0 v :=
    by linarith only [w_pos v u,w0_lower ht.1.le]
  have hf := hd.inv (k:=4) (E:=10^70) (by norm_num) hl (by norm_num)
  have hp : |c*p/q| ≤ 1 := by rw [abs_of_nonneg factor.1]; linarith only [factor.2]
  have h := (Ctrl2.const es).sub (((Ctrl2.const hp).mul (Ctrl2.u.sub (gap j))).mul hf)
  unfold g
  simp only [div_eq_mul_inv] at h ⊢
  exact h.mono (by norm_num)

theorem wall_ctrl (j : Bool) : Ctrl2 j (fun _ => wall j) (10^62) := by
  have h := (((Ctrl2.const (show |-e| ≤ 1 by rw [abs_neg]; exact es)).mul Ctrl2.u).add
    ((Ctrl2.const cs).mul (W_ctrl j))).add (Ctrl2.const ds)
  exact h.mono (by norm_num)

private lemma stretch_val (j : Bool) : Val j (fun b _ _ => stretch b 1) 2 := by
  have hc := Center77.stretch_close (Y:=1) (by norm_num)
  have he (b d : Bool) : |stretch b 1-stretch d 1| ≤ tiny := by
    cases b <;> cases d
    · simpa only [sub_self,abs_zero] using tiny_pos.le
    · rw [abs_sub_comm]; exact hc
    · exact hc
    · simpa only [sub_self,abs_zero] using tiny_pos.le
  refine ⟨by norm_num,fun b _ _ _ => ?_,fun b d x t y u _ _ => ?_⟩
  · rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (stretch_one b).1)]
    exact (stretch_one b).2
  · linarith only [he b d,tiny_pos,abs_nonneg (x-y),abs_nonneg (t-u)]

private lemma denom (j : Bool) : Ctrl2 j (fun b _ _ => (stretch b 1)⁻¹) 10 :=
  Ctrl2.of_scalar (((stretch_val j).inv (k:=2) (by norm_num)
    (fun b _ _ _ => (stretch_one b).1)).mono (by norm_num))

theorem J_ctrl (j : Bool) : Ctrl2 j (Jlog j) G := by
  cases j
  · have h := ((gap false).mul (g_ctrl false)).mul (denom false)
    change Ctrl2 false (fun b v u => (v-u0)*g v u/stretch b 1) G
    simp only [div_eq_mul_inv]
    exact h.mono (le_trans (by norm_num) (G_ge 184 (by decide)))
  · exact (wall_ctrl true).mono (G_ge 62 (by decide))

end
end Peak77.Coords
