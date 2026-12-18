import Quartic77.Full.FORealRadius

/-! # Simultaneous comparison of the projective radius and local angular derivative -/
namespace Full77.CertReal
open Quartic77.Fixed Set Filter Function Full77.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 600
variable {T : Tree} {P : Box} {k : Label} {t i j w κ : ℝ} {v u f : ℝ → ℝ}

private theorem align (r : Reach κ t i w v u)
    (hf : DifferentiableAt ℝ f w) (hb : Size 5 f w) :
    Match κ (10^8) (fun z => coeff.turn t i (v z) (f z))
      (fun z => coeff.turn t i (u z) (f z)) w := by
  have hs := (r.denm.scale two_abs).mul (Match.equal r.radius.nonneg hf hb)
  have ht := (r.km.scale (prod m_abs (Jd_abs r.x r.y))).add (r.qm.scale (Ld_abs r.x r.y))
  exact (hs.add (r.radius.mul ht)).mono (by norm_num)

private theorem divider (r : Reach κ t i w v u) (hu : SafeAt t (u w)) :
    Den 1 (10^6) (fun z => 2*coeff.den t (u z)) w := by
  have he := r.denm.scale two_abs
  refine Den.of_bounds (by norm_num) (by norm_num) he.right ?_ (he.der.right.trans (by norm_num))
  rw [den_eq,Q_eq,K_eq]
  linarith only [hu.den_lower]

theorem Valid.lam_close (h : Valid T k) (hp : T.Has P) (hj : j∈span) (hw : w∈dom) :
    Close (1/10^535) (P.lam j) (trueLam P j) w ∧ Close (1/10^535) (d1 P.lam j) (trueLd P j) w := by
  refine ⟨(h.radius_close hp hj hw).mono (by norm_num),?_⟩
  have b := h.panel P hp
  have r := h.radius_match hp hj hw
  have hh := rat_good.lam_smooth (P.t j) (H_band (dom_wide hw))
  have hd : DifferentiableAt ℝ (trueLd P j) w := (diffH (d1_smooth (hh.of_le (by norm_num)))).const_mul _
  have haf : DifferentiableAt ℝ (d1 P.lam j) w := diffD b.lam_smooth
  have hy := align r haf (b.ld_size _ hj _ hw)
  have he := hy.close.size (b.turn j hj w hw)
  have hev : (fun z => (2*coeff.den (P.t j) (trueLam P j z))*(d1 P.lam j z-trueLd P j z))
      =ᶠ[𝓝 w] (fun z => coeff.turn (P.t j) P.i (trueLam P j z) (d1 P.lam j z)) := by
    filter_upwards [H_event (H_strip hw)] with z hz
    have h₀ : coeff.turn (P.t j) P.i (trueLam P j z) (trueLd P j z) = 0 :=
      turn_true _ _ (strip_band hz)
    unfold Coeff.turn at h₀ ⊢
    linear_combination -h₀
  have hu := divider r (true_safe (b.order.t_mem hj) (dom_wide hw))
  have hv := hu.bound (haf.sub hd) (he.congr hev)
  exact Close.of_size haf hd (hv.mono (by norm_num [tol]))

theorem Valid.rooted (h : Valid T k) : Rooted T :=
  fun _ hp _ hj _ hw => h.lam_close hp hj hw

#print axioms Valid.rooted
end
end Full77.CertReal
