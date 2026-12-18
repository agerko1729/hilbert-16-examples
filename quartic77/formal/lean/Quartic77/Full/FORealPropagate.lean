import Quartic77.Full.FORealTransport

/-! # Propagation from the tangent ray through all panels -/
namespace Full77.CertReal
open Quartic77.Fixed Set Filter Function Full77.ArcSize
noncomputable section
set_option autoImplicit false
variable {T : Tree} {P Q : Box} {k : Label} {j w : ℝ}
private theorem nt : 0 ≤ tol := by unfold tol; positivity

theorem Box.Anchor.slope (h : P.Anchor j) (b : P.Valid k) (hw : w ∈ wide) :
    |d2 P.energyErr j w| ≤ tol := by
  have hd := b.factor_bound h.node hw
  calc
    _ ≤ P.factor j w * |d2 P.energyErr j w| :=
      le_mul_of_one_le_left (abs_nonneg _) (by simpa only [one_mul] using hd.val)
    _ = |P.anchor j w| := by
      rw [← abs_of_pos hd.pos, ← abs_mul,b.factor_w h.node hw,abs_neg]
    _ ≤ _ := h.eqn w hw

theorem Box.Anchor.energy (h : P.Anchor j) (b : P.Valid k) (hw : w ∈ wide) :
    Size (5*tol) (P.energyErr j) w := by
  have ho : (0:ℝ) ∈ wide := by norm_num [wide]
  have hv := b.safe h.node ho
  rw [h.ray] at hv
  have he : SafeAt 0 1 := proposed_safe (by norm_num [span]) (by norm_num)
  have hz : |P.energyErr j 0| ≤ 4*tol := by
    rw [Box.energyErr,h.ray,H,mul_zero,add_zero,← potential_zero]
    exact (hv.dist he).1.trans (mul_le_mul_of_nonneg_left h.zero (by norm_num))
  have hd (z : ℝ) (hu : z ∈ wide) : DifferentiableAt ℝ (P.energyErr j) z :=
    (d2_has ((b.energy_smooth h.node hu).differentiableAt (by norm_num))).differentiableAt
  have hr : |P.energyErr j w-P.energyErr j 0| ≤ tol*|w-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hd (fun _ hu => h.slope b hu) (convex_Icc _ _) ho hw
  rw [sub_zero,abs_of_nonneg hw.1] at hr
  constructor
  · have hl := abs_sub_abs_le_abs_sub (P.energyErr j w) (P.energyErr j 0)
    linarith only [hl,hr,hz,mul_le_of_le_one_right nt hw.2]
  · exact (h.slope b hw).trans (by linarith only [nt])

private theorem drift {x y u v : ℝ} (hu : |u| ≤ 1) (hy : |y| ≤ 4)
    (hd : |u-v| ≤ tol) (he : |x-y| ≤ 20*tol) : |-x*u-(-y*v)| ≤ 24*tol := by
  rw [show -x*u-(-y*v)=-((x-y)*u+y*(u-v)) by ring,abs_neg]
  have h := (abs_add_le _ _).trans (add_le_add (prod he hu) (prod hy hd))
  linarith only [h]

theorem Join.energy (a : Join P Q) (b : P.Valid k) (c : Q.Valid k) (hw : w ∈ dom) :
    Close (24*tol) (P.energyErr 1) (Q.energyErr (-1)) w := by
  have h₁ : (1:ℝ) ∈ span := by norm_num [span]
  have h₂ : (-1:ℝ) ∈ span := by norm_num [span]
  have he : Q.t (-1) = P.t 1 := by rw [Q.t_left,P.t_right,a.meet]
  have hv := b.safe h₁ (dom_wide hw)
  have hu := c.safe h₂ (dom_wide hw)
  rw [he] at hu
  have hr := a.lam w hw
  have hh := hv.dist hu
  constructor
  · rw [Box.energyErr,Box.energyErr,he,sub_sub_sub_cancel_right]
    exact (hh.1.trans (mul_le_mul_of_nonneg_left hr.val (by norm_num))).trans (by linarith only [nt])
  · change |d2 P.energyErr 1 w-d2 Q.energyErr (-1) w| ≤ _
    rw [b.energy_w h₁ (dom_wide hw),c.energy_w h₂ (dom_wide hw),he,sub_sub_sub_cancel_right]
    exact drift ((b.lw_size _ h₁ _ (dom_wide hw)).trans (by norm_num))
      (by rw [abs_of_pos hu.speed_pos]; exact hu.speed_bounds.2) hr.der
      (hh.2.1.trans (mul_le_mul_of_nonneg_left hr.val (by norm_num)))

theorem Valid.energy (h : Valid T k) (hp : T.Has P) (hj : j ∈ span) (hw : w ∈ dom) :
    Size (10^5*tol) (P.energyErr j) w := by
  obtain ⟨R,s,hr,ha⟩ := h.anchor
  have hu := ha.energy (h.panel R hr) (dom_wide hw)
  have hn : 0 ≤ 24*tol := by linarith only [nt]
  have hb : 16*tol ≤ 24*tol := by linarith only [nt]
  have ht : (T.size:ℝ) ≤ 1000 := by exact_mod_cast h.count
  have hh : 2*(T.size:ℝ)*(24*tol) ≤ 48000*tol := by
    linarith only [mul_le_mul_of_nonneg_right ht nt]
  have key (f : Box → ℝ → ℝ)
      (hf : ∀ P, T.Has P → ∀ x ∈ span, ∀ y ∈ span, |f P x-f P y| ≤ 16*tol)
      (hg : ∀ P Q, T.Has P → T.Has Q → Join P Q → |f P 1-f Q (-1)| ≤ 24*tol)
      (hz : |f R s| ≤ 5*tol) : |f P j| ≤ 10^5*tol := by
    have he := Tree.osc h.join hn (fun U hu x hx y hy => (hf U hu x hx y hy).trans hb) hg hp hr hj ha.node
    linarith only [he,hh,hz,nt,abs_sub_abs_le_abs_sub (f P j) (f R s)]
  exact ⟨key (fun S z => S.energyErr z w)
    (fun S hs _ hx _ hy => ((h.panel S hs).error_osc hw hx hy).1)
    (fun S U hs hv he => (he.energy (h.panel S hs) (h.panel U hv) hw).val) hu.val,
    key (fun S z => d2 S.energyErr z w)
    (fun S hs _ hx _ hy => ((h.panel S hs).error_osc hw hx hy).2)
    (fun S U hs hv he => (he.energy (h.panel S hs) (h.panel U hv) hw).der) hu.der⟩

#print axioms Valid.energy
end
end Full77.CertReal
