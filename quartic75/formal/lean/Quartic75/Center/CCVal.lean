import Quartic75.Center.CCTile
/-! # Uniform estimates under arithmetic in the central charts -/
namespace Center75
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
  have h₀ := tile_zero j
  exact ⟨(h false false 0 0 0 0 h₀ h₀).nonneg,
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

theorem X : Ctrl j (fun _ X _ => X) 2 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,⟨by norm_num, fun _ _ _ h => (coords h).1,?_⟩,?_,?_⟩
  · intro b c x t y u _ _
    linarith only [tiny_pos,abs_nonneg (x-y),abs_nonneg (t-u)]
  · exact (Val.const (show |(1:ℝ)| ≤ 2 by norm_num)).congr (by intros; simp [d1])
  · exact (Val.const (show |(0:ℝ)| ≤ 2 by norm_num)).congr (by intros; simp [d2])

theorem t : Ctrl j (fun _ _ t => t) 1 := by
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

theorem ep : Ctrl j (fun b _ _ => Center75.ep b) tiny := small eps_pos.le eps_small.le
theorem et : Ctrl j (fun b _ _ => Center75.et b) tiny := small eta_pos.le eta_small.le
theorem rate : Ctrl j (fun b _ _ => Center75.rate b) tiny := small rho_pos.le rho_small.le

end Ctrl
end
end Center75
