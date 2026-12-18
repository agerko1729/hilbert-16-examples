import Quartic77.Exterior.AnnularTile

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAVal, EACtrl, EACtrl2, EACtrlInv2, EACtrlBound, EACtrlSqrt, EACoordsDir, EACoordsRC, EACoordsStep, EACoordsEst, EACoordsCtrl. -/

/-! # Uniform estimates under arithmetic in the annular charts -/
namespace Annular77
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
  exact ⟨(h false false (1/100) 0 (1/100) 0 h₀ h₀).nonneg,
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

theorem w : Ctrl j (fun _ X _ => X) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,⟨by norm_num, fun _ _ _ h => (coords h).1,?_⟩,?_,?_⟩
  · intro b c x t y u _ _
    linarith only [tiny_pos,abs_nonneg (x-y),abs_nonneg (t-u)]
  · exact (Val.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d1])
  · exact (Val.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d2])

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

theorem ep : Ctrl j (fun b _ _ => Annular77.ep b) tiny := small eps_pos.le eps_small.le
theorem rate : Ctrl j (fun b _ _ => Annular77.rate b) tiny := small Center77.rho_pos.le Center77.rho_small.le

end Ctrl
end
end Annular77

namespace Annular77.Ctrl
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
end Annular77.Ctrl

/-! # Estimates on two derivatives of functions on the annular charts -/
namespace Annular77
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

theorem ep : Ctrl2 j (fun b _ _ => Annular77.ep b) tiny := of_scalar Ctrl.ep.val

theorem w : Ctrl2 j (fun _ w _ => w) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,Ctrl.w,?_,?_⟩
  · exact (Ctrl.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact (Ctrl.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr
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
end Annular77

/-! # Inversion with a uniform denominator bound -/
namespace Annular77.Ctrl2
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
end Annular77.Ctrl2

/-! # Bounds for arithmetic at two derivative orders

The second derivatives may cost several additional powers of the first-order
bound. Keeping the two estimates separate avoids amplifying this cost whenever
a reciprocal is used.
-/
namespace Annular77
open Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

structure Bound (j : Bool) (f : FN) (n : ℕ) : Prop where
  first : Ctrl j f (10^n)
  both : Ctrl2 j f (10^(6*n))

namespace Bound
variable {j : Bool} {f g : FN} {m n l : ℕ}

theorem power (h : m ≤ n) : (10:ℝ)^m ≤ 10^n := pow_le_pow_right₀ (by norm_num) h

theorem mono (h : Bound j f m) (hd : m ≤ n) : Bound j f n :=
  ⟨h.first.mono (power hd),h.both.mono (power (by omega))⟩

theorem of_ctrl (h : Ctrl2 j f (10^n)) : Bound j f n :=
  ⟨h.ctrl0,h.mono (power (by omega))⟩

theorem finish (h : Bound j f n) (hn : n ≤ 3000) : Ctrl2 j f G :=
  h.both.mono (G_ge _ (by omega))

theorem const {z : ℝ} (h : |z| ≤ 10^n) : Bound j (fun _ _ _ => z) n :=
  of_ctrl (Ctrl2.const h)

theorem ep : Bound j (fun b _ _ => Annular77.ep b) 0 :=
  of_ctrl (Ctrl2.ep.mono (tiny_small.trans (by norm_num)))

theorem w : Bound j (fun _ x _ => x) 0 := of_ctrl (Ctrl2.w.mono (by norm_num))
theorem u : Bound j (fun _ _ t => t) 0 := of_ctrl (Ctrl2.u.mono (by norm_num))

theorem congr (h : Bound j f n) (he : ∀ b x t, f b x t = g b x t) : Bound j g n := by
  have hh : f = g := funext fun b => funext fun x => funext fun t => he b x t
  rwa [← hh]

private lemma addm (hl : m < l) (hr : n < l) : (10:ℝ)^m + 10^n ≤ 10^l := by
  have hm := power (show m+1 ≤ l by omega)
  have hn := power (show n+1 ≤ l by omega)
  rw [pow_succ] at hm hn
  linarith only [hm,hn,pow_nonneg (show 0 ≤ (10:ℝ) by norm_num) l]

theorem add (h : Bound j f m) (g' : Bound j g n) :
    Bound j (fun b x t => f b x t + g b x t) (max m n + 1) :=
  ⟨(h.first.add g'.first).mono (addm (by omega) (by omega)),
    (h.both.add g'.both).mono (addm (by omega) (by omega))⟩

theorem sub (h : Bound j f m) (g' : Bound j g n) :
    Bound j (fun b x t => f b x t - g b x t) (max m n + 1) :=
  ⟨(h.first.sub g'.first).mono (addm (by omega) (by omega)),
    (h.both.sub g'.both).mono (addm (by omega) (by omega))⟩

private lemma mulm {a : ℝ} (ha : a ≤ 10) (ht : m+n < l) :
    a*10^m*10^n ≤ 10^l := by
  rw [mul_assoc,← pow_add]
  calc
    _ ≤ 10*(10:ℝ)^(m+n) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (10:ℝ)^(m+n+1) := (pow_succ' _ _).symm
    _ ≤ _ := power (by omega)

theorem mul (h : Bound j f m) (g' : Bound j g n) :
    Bound j (fun b x t => f b x t * g b x t) (m+n+1) :=
  ⟨(h.first.mul g'.first).mono (mulm (by norm_num) (by omega)),
    (h.both.mul g'.both).mono (mulm (by norm_num) (by omega))⟩

theorem sq (h : Bound j f n) : Bound j (fun b x t => (f b x t)^2) (n+n+1) := by
  simpa only [pow_two] using h.mul h

theorem inv_size (n l : ℕ) {k : ℝ} (hk : 0 < k) (hl : 16*(k+1)^3 ≤ 10^l) :
    4*(k+1)^3*((10:ℝ)^n+1)^2 ≤ 10^(2*n+l) := by
  have h : 1 ≤ (10:ℝ)^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 4*(k+1)^3*(2*10^n)^2 := by gcongr; linarith only [h]
    _ = 16*(k+1)^3*((10:ℝ)^n)^2 := by ring
    _ ≤ (10:ℝ)^l*(10^n)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem inv (h : Bound j f n) (hl : ∀ b x t, tile j x t → 1 ≤ f b x t) :
    Bound j (fun b x t => (f b x t)⁻¹) (2*n+3) := by
  have hp (b x t) (ht : tile j x t) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hl b x t ht)
  have hg := (h.first.inv (k:=1) (by norm_num)
    (by simpa only [div_one] using hl)).mono (inv_size n 3 (by norm_num) (by norm_num))
  have h2 : 4*(10:ℝ)^(6*n)*(4*10^(2*n+3)*10^(2*n+3)) ≤ 10^(6*(2*n+3)) :=
    (mul_le_mul_of_nonneg_left (mulm (l:=4*n+7) (by norm_num) (by omega)) (by positivity)).trans
      (mulm (by norm_num) (by omega))
  have hpos (b x t) (ht : tile j x t) : ∀ᶠ z in 𝓝 (x,t), 0 < f b z.1 z.2 :=
    (h.both.smooth b x t ht).continuousAt.eventually (lt_mem_nhds (hp b x t ht))
  refine ⟨hg,fun b x t ht => (h.both.smooth b x t ht).inv (hp b x t ht).ne',
    hg.mono (power (by omega)),?_,?_⟩
  · apply ((h.both.ctrl1.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d1_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]
  · apply ((h.both.ctrl2.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d2_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]

theorem div (h : Bound j f m) (w : Bound j g n) (hl : ∀ b x t, tile j x t → 1 ≤ g b x t) :
    Bound j (fun b x t => f b x t / g b x t) (m + (2*n+3) + 1) := by
  simpa only [div_eq_mul_inv] using h.mul (w.inv hl)

end Bound
end
end Annular77

/-! # A square-root estimate independent of the smallest annular height -/
namespace Annular77.Bound
open Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {f : FN} {n : ℕ}

private lemma sqrt_lower {x : ℝ} (hx : 1/100 ≤ x) : 1/10 ≤ Real.sqrt x :=
  le_trans (by norm_num) (Real.sqrt_le_sqrt hx)

private lemma sqrt_val (h : Val j f (10^n)) (hl : ∀ b x t, tile j x t → 1/100 ≤ f b x t) :
    Val j (fun b x t => Real.sqrt (f b x t)) (10^(n+1)) := by
  have hp : 1 ≤ (10:ℝ)^n := one_le_pow₀ (by norm_num)
  have hn (b x t) (ht : tile j x t) : 0 ≤ f b x t := (by linarith only [hl b x t ht])
  refine ⟨by positivity,?_,?_⟩
  · intro b x t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _),pow_succ]
    nlinarith only [hp,le_of_abs_le (h.size b x t ht),Real.sq_sqrt (hn b x t ht)]
  · intro b b' x y u v hx hu
    have hh := h.lip b b' x y u v hx hu
    have he : f b x y - f b' u v =
        (Real.sqrt (f b x y) - Real.sqrt (f b' u v))*(Real.sqrt (f b x y) + Real.sqrt (f b' u v)) :=
      by linarith only [Real.sq_sqrt (hn b x y hx),Real.sq_sqrt (hn b' u v hu)]
    have hs : 1/10 ≤ Real.sqrt (f b x y) + Real.sqrt (f b' u v) :=
      le_trans (sqrt_lower (hl b x y hx)) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [he,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hs)] at hh
    rw [pow_succ]
    linarith only [hh,mul_le_mul_of_nonneg_left hs (abs_nonneg (Real.sqrt (f b x y)-Real.sqrt (f b' u v)))]

private lemma cost {a : ℝ} {m n l : ℕ} (ha : a ≤ 100) (ht : m+n+2 ≤ l) :
    a*10^m*10^n ≤ 10^l := by
  rw [mul_assoc,← pow_add]
  calc
    _ ≤ 100*(10:ℝ)^(m+n) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (10:ℝ)^(m+n+2) := by rw [pow_add _ (m+n)]; ring
    _ ≤ _ := power ht

private lemma sqrt_first (h : Ctrl j f (10^n)) (hl : ∀ b x t, tile j x t → 1/100 ≤ f b x t) :
    Ctrl j (fun b x t => Real.sqrt (f b x t)) (10^(2*n+7)) := by
  have hp (b x t) (ht : tile j x t) : f b x t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hl b x t ht))
  have hv := sqrt_val h.val hl
  have hc : (10:ℝ)+10^2*10^(n+1) ≤ 10^(n+5) := by
    rw [pow_add,pow_add]
    linarith only [show 1 ≤ (10:ℝ)^n from one_le_pow₀ (by norm_num)]
  have hg := (hv.inv (k:=10) (by norm_num) (fun b x t ht => sqrt_lower (hl b x t ht))).mono hc
  have hb : Val j (fun _ _ _ => (1:ℝ)/2) 1 := Val.const (by norm_num)
  have he : 2*(2*1*(10:ℝ)^n)*10^(n+5) ≤ 10^(2*n+7) := by
    rw [← mul_assoc 2]
    exact cost (by norm_num) (by omega)
  refine ⟨fun b x t ht => (h.smooth b x t ht).sqrt (hp b x t ht),hv.mono (power (by omega)),?_,?_⟩
  · apply (((hb.mul h.fst).mul hg).mono he).congr
    intro b x t ht
    refine Eq.trans ?_ ((h.deriv1 b ht).sqrt (hp b x t ht)).deriv.symm
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · apply (((hb.mul h.snd).mul hg).mono he).congr
    intro b x t ht
    refine Eq.trans ?_ ((h.deriv2 b ht).sqrt (hp b x t ht)).deriv.symm
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem sqrt (h : Bound j f n) (hl : ∀ b x t, tile j x t → 1/100 ≤ f b x t) :
    Bound j (fun b x t => Real.sqrt (f b x t)) (2*n+7) := by
  have hp (b x t) (ht : tile j x t) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/100) (hl b x t ht)
  have hpos (b x t) (ht : tile j x t) : ∀ᶠ z in 𝓝 (x,t), 0 < f b z.1 z.2 :=
    (h.both.smooth b x t ht).continuousAt.eventually (lt_mem_nhds (hp b x t ht))
  have hf := sqrt_first h.first hl
  have hg := (hf.inv (k:=10) (by norm_num) (fun b x t ht => sqrt_lower (hl b x t ht))).mono
    (inv_size (2*n+7) 5 (by norm_num) (by norm_num))
  have hb : Ctrl j (fun _ _ _ => (1:ℝ)/2) 1 := Ctrl.const (by norm_num)
  have he : 4*(4*1*(10:ℝ)^(6*n))*10^(2*(2*n+7)+5) ≤ 10^(6*(2*n+7)) := by
    rw [← mul_assoc 4]
    exact cost (by norm_num) (by omega)
  refine ⟨hf,fun b x t ht => (h.both.smooth b x t ht).sqrt (hp b x t ht).ne',
    hf.mono (power (by omega)),?_,?_⟩
  · apply (((hb.mul h.both.ctrl1).mul hg).mono he).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hd hk
    refine Eq.trans ?_ ((d1_has hd).sqrt hk.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,mul_inv_rev]
    ring
  · apply (((hb.mul h.both.ctrl2).mul hg).mono he).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hd hk
    refine Eq.trans ?_ ((d2_has hd).sqrt hk.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,mul_inv_rev]
    ring

end
end Annular77.Bound

/-! # Bounds on the direction and ellipse coefficients -/
namespace Annular77.Coords
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
variable {j : Bool}

lemma cst {z : ℝ} (hz : |z| ≤ 1) : Bound j (fun _ _ _ => z) 0 :=
  Bound.const (by simpa only [pow_zero] using hz)

lemma be : Bound j (fun _ _ _ => e) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [e_bounds.1,e_bounds.2]

lemma bc : Bound j (fun _ _ _ => c) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [c_bounds.1,c_bounds.2]

lemma bd : Bound j (fun _ _ _ => d) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [d_bounds.1,d_bounds.2]

lemma bp : Bound j (fun _ _ _ => p) 1 := by
  apply Bound.const
  rw [abs_le]
  constructor <;> linarith only [p_bounds.1,p_bounds.2]

lemma bq : Bound j (fun _ _ _ => q) 2 := by
  apply Bound.const
  rw [abs_le]
  constructor <;> linarith only [q_bounds.1,q_bounds.2]

lemma bk0 : Bound j (fun _ _ _ => k0) 0 := by
  apply cst
  rw [abs_le]
  constructor <;> linarith only [k0_bounds.1,k0_bounds.2]

lemma bOne : Bound j (fun _ _ _ => 1) 0 := cst (by norm_num)
lemma bTwo : Bound j (fun _ _ _ => 2) 1 := Bound.const (by norm_num)
lemma bSign : Bound j (fun _ _ _ => sgn j) 0 := cst (by cases j <;> norm_num [sgn])
lemma bDen : Bound j (fun _ _ u => 1+u^2) 2 := bOne.add Bound.u.sq

theorem nx_est (j : Bool) : Bound j (fun _ _ u => nx j u) 11 := by
  have h : Bound j (fun _ _ _ => -2) 1 := Bound.const (by norm_num)
  exact (bSign.mul (h.mul Bound.u)).div bDen (fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem ny_est (j : Bool) : Bound j (fun _ _ u => ny j u) 11 := by
  exact (bSign.mul (bOne.sub Bound.u.sq)).div bDen (fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem nu_est (j : Bool) : Bound j (fun _ _ u => nu j u) 13 :=
  (bc.mul (nx_est j)).sub (be.mul (ny_est j))

theorem nw_est (j : Bool) : Bound j (fun _ _ u => nw j u) 13 :=
  (be.mul (nx_est j)).add (bc.mul (ny_est j))

theorem a_est (j : Bool) : Bound j (fun _ _ u => a j u) 31 :=
  (bp.mul (nu_est j).sq).add (bq.mul (nw_est j).sq)

theorem t_est (j : Bool) : Bound j (fun _ _ u => t j u) 19 :=
  bd.mul (((bq.mul bc).mul (nw_est j)).sub ((bp.mul be).mul (nu_est j)))

end
end Annular77.Coords

/-! # Bounds for the ellipse crossing and its derivatives -/
namespace Annular77.Coords
noncomputable section
set_option autoImplicit false

theorem root_est (j : Bool) : Bound j (fun _ _ u => root j u) 87 := by
  have h := (t_est j).sq.add ((a_est j).mul bk0)
  apply h.sqrt
  intro b w u ht
  nlinarith only [root_sq j u,root_lower j u]

theorem lam0_est (j : Bool) : Bound j (fun _ _ u => lam0 j u) 154 :=
  ((root_est j).add (t_est j)).div (a_est j) (fun _ _ u _ => (a_bounds j u).1)

theorem lam1_est (j : Bool) : Bound j (fun _ _ u => lam1 j u) 154 :=
  ((root_est j).sub (t_est j)).div (a_est j) (fun _ _ u _ => (a_bounds j u).1)

theorem R0_est (j : Bool) : Bound j (fun _ _ u => R0 j u) 310 :=
  ((bOne.sub bd.sq).add (((bTwo.mul bd).mul (ny_est j)).mul (lam0_est j))).sub (lam0_est j).sq

end
end Annular77.Coords

/-! # Two derivatives of the radial transition at the cutoff -/
namespace Annular77.Coords
open Function
noncomputable section
set_option autoImplicit false
variable {j : Bool}

private def mstep (w : ℝ) := max (step w) 0
private def T (w : ℝ) := stretch false (step w)
private def T1 (w : ℝ) := 3*(mstep w)^2*(1/(M-cut))
private def T2 (w : ℝ) := 6*mstep w*((1/(M-cut))^2)

private lemma step_der (w : ℝ) : HasDerivAt step (1/(M-cut)) w :=
  ((hasDerivAt_id' w).sub_const cut).div_const (M-cut)

private lemma dT (w : ℝ) : HasDerivAt T (T1 w) w :=
  (Cap75.Wall.nominal_D (step w)).comp w (step_der w)

private lemma dT1 (w : ℝ) : HasDerivAt T1 (T2 w) w := by
  apply (((Cap75.Wall.nominal_DD (step w)).comp w (step_der w)).mul_const (1/(M-cut))).congr_deriv
  unfold T2 mstep
  ring

private lemma mstep_val : Val j (fun _ w _ => mstep w) 200 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro b w u ht
    rw [mstep,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((step_le (tile_strip ht).2).trans (by norm_num)) (by norm_num)
  · intro b b' x y u v hx hu
    have h := abs_max_sub_max_le_abs (step x) (step u) 0
    rw [show step x-step u = (500/3)*(x-u) by unfold step M cut; ring,
      abs_mul,abs_of_pos (by norm_num : 0 < (500:ℝ)/3)] at h
    exact h.trans (by linarith only [tiny_pos,abs_nonneg (x-u),abs_nonneg (y-v)])

private lemma T_val : Val j (fun _ w _ => T w) (10^10) := by
  have h := mstep_val (j:=j)
  apply (((h.mul h).mul h).mono (by norm_num)).congr
  intro b x t ht
  change mstep x * mstep x * mstep x = (mstep x)^3
  ring

private lemma T1_val : Val j (fun _ w _ => T1 w) (10^10) := by
  have h := mstep_val (j:=j)
  have h1 : Val j (fun _ _ _ => 3) 3 := Val.const (by norm_num)
  have h2 : Val j (fun _ _ _ => 1/(M-cut)) 200 := Val.const (by norm_num [M,cut])
  unfold T1
  simp only [pow_two]
  exact ((h1.mul (h.mul h)).mul h2).mono (by norm_num)

private lemma T2_val : Val j (fun _ w _ => T2 w) (10^10) := by
  have h := mstep_val (j:=j)
  have h1 : Val j (fun _ _ _ => 6) 6 := Val.const (by norm_num)
  have h2 : Val j (fun _ _ _ => (1/(M-cut))^2) (10^5) := Val.const (by norm_num [M,cut])
  exact ((h1.mul h).mul h2).mono (by norm_num)

theorem step_est (j : Bool) : Bound j (fun _ w _ => stretch false (step w)) 10 := by
  have hs : ContDiff ℝ 2 (fun v : ℝ × ℝ => T v.1) :=
    (stretch_smooth false).comp (show ContDiff ℝ 2 (fun v : ℝ × ℝ => step v.1) by unfold step; fun_prop)
  let f : FN := fun _ w _ => T w
  let f1 : FN := fun _ w _ => T1 w
  have he : (fun b => d1 (f b)) = f1 := by funext b x t; exact (dT x).deriv
  have he' : (fun b => d1 (f1 b)) = (fun _ w _ => T2 w) := by funext b x t; exact (dT1 x).deriv
  have hz : (fun b => d2 (f b)) = (fun _ _ _ => 0) := by funext b x t; simp [d2,f]
  have hz' : (fun b => d2 (f1 b)) = (fun _ _ _ => 0) := by funext b x t; simp [d2,f1]
  have h0 : Ctrl j (fun _ _ _ => 0) (10^10) := Ctrl.const (by norm_num)
  have hh : Ctrl j f (10^10) :=
    ⟨fun _ _ _ _ => hs.contDiffAt.of_le (by norm_num),T_val,by rw [he]; exact T1_val,by rw [hz]; exact h0.val⟩
  have hd : Ctrl j f1 (10^10) := by
    refine ⟨fun b w u _ => ?_,T1_val,by rw [he']; exact T2_val,by rw [hz']; exact h0.val⟩
    rw [← he]
    exact d1_smooth hs.contDiffAt
  have ht : Ctrl2 j f (10^10) :=
    ⟨fun _ _ _ _ => hs.contDiffAt,hh,by rw [he]; exact hd,by rw [hz]; exact h0⟩
  exact Bound.of_ctrl ht

end
end Annular77.Coords

/-! # Arithmetic estimates for both sheets of the annular chart -/
namespace Annular77.Coords
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem Z_est (j : Bool) : Bound j (fun _ => Z j) 323 :=
  Bound.w.add (((R0_est j).sub (cst (show |M| ≤ 1 by norm_num [M]))).mul (step_est j))

theorem D_est (j : Bool) : Bound j (fun _ => D j) 655 := by
  have h := ((bOne.sub bd.sq).add (bd.sq.mul (ny_est j).sq)).sub (Z_est j)
  apply h.sqrt
  intro b w u ht
  nlinarith only [D_sq (j:=j) (u:=u) (tile_strip ht),(D_bounds (j:=j) (u:=u) (tile_strip ht)).1]

theorem lam_est (j : Bool) : Bound j (fun _ => lam j) 656 :=
  (bd.mul (ny_est j)).add (D_est j)

theorem x_est (j : Bool) : Bound j (fun _ w u => (point j w u).1) 668 :=
  (lam_est j).mul (nx_est j)

theorem y_est (j : Bool) : Bound j (fun _ w u => (point j w u).2) 669 := by
  have h : |-d| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [d_bounds.1,d_bounds.2]
  exact (cst h).add ((lam_est j).mul (ny_est j))

theorem U_est (j : Bool) : Bound j (fun _ => U j) 671 :=
  (bd.mul be).add ((lam_est j).mul (nu_est j))

theorem W_est (j : Bool) : Bound j (fun _ => W j) 671 := by
  have hc : |-(d*c)| ≤ 1 := by
    rw [abs_neg,abs_mul]
    exact mul_le_one₀ (abs_le.mpr ⟨by linarith only [d_bounds.1],by linarith only [d_bounds.2]⟩)
      (abs_nonneg _) (abs_le.mpr ⟨by linarith only [c_bounds.1],by linarith only [c_bounds.2]⟩)
  exact (cst hc).add ((lam_est j).mul (nw_est j))

theorem J_est (j : Bool) : Bound j (fun _ => Jlog j) 666 := by
  have h : Bound j (fun _ _ _ => 4) 1 := Bound.const (by norm_num)
  exact (h.mul (lam_est j)).div bDen (fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem k_est (j : Bool) : Bound j (fun _ => k j) 1347 :=
  ((a_est j).mul ((lam_est j).sub (lam0_est j))).mul ((lam_est j).add (lam1_est j))

theorem shift_est (j : Bool) : Bound j (fun _ w u => Aux.shift (U j w u) (W j w u)) 675 := by
  have h : Bound j (fun _ _ _ => (Data.uU:ℝ)) 2 :=
    Bound.const (Cap77.Geom.uU.trans (by norm_num))
  have g : Bound j (fun _ _ _ => (Data.uW:ℝ)) 2 :=
    Bound.const (Cap77.Geom.uW.trans (by norm_num))
  exact (h.mul (U_est j)).add (g.mul (W_est j))

theorem K_est (j : Bool) : Bound j (K j) 1348 :=
  (k_est j).sub (Bound.ep.mul (shift_est j))

end
end Annular77.Coords

/-! # Estimates for pulling back the energy and the physical differential -/
namespace Annular77.Coords
noncomputable section
set_option autoImplicit false

theorem Z_ctrl (j : Bool) : Ctrl2 j (fun _ => Z j) G :=
  (Z_est j).finish (by decide)

theorem lam_ctrl (j : Bool) : Ctrl2 j (fun _ => lam j) G :=
  (lam_est j).finish (by decide)

theorem x_ctrl (j : Bool) : Ctrl2 j (fun _ w u => (point j w u).1) G :=
  (x_est j).finish (by decide)

theorem y_ctrl (j : Bool) : Ctrl2 j (fun _ w u => (point j w u).2) G :=
  (y_est j).finish (by decide)

theorem U_ctrl (j : Bool) : Ctrl2 j (fun _ => U j) G :=
  (U_est j).finish (by decide)

theorem W_ctrl (j : Bool) : Ctrl2 j (fun _ => W j) G :=
  (W_est j).finish (by decide)

theorem J_ctrl (j : Bool) : Ctrl2 j (fun _ => Jlog j) G :=
  (J_est j).finish (by decide)

theorem K_ctrl (j : Bool) : Ctrl2 j (K j) G :=
  (K_est j).finish (by decide)

theorem x_ctrl0 (j : Bool) : Ctrl j (fun _ w u => (point j w u).1) (10^1000) :=
  (x_est j).first.mono (Bound.power (by decide))

theorem y_ctrl0 (j : Bool) : Ctrl j (fun _ w u => (point j w u).2) (10^1000) :=
  (y_est j).first.mono (Bound.power (by decide))

theorem U_ctrl0 (j : Bool) : Ctrl j (fun _ => U j) (10^1000) :=
  (U_est j).first.mono (Bound.power (by decide))

theorem W_ctrl0 (j : Bool) : Ctrl j (fun _ => W j) (10^1000) :=
  (W_est j).first.mono (Bound.power (by decide))

end
end Annular77.Coords
