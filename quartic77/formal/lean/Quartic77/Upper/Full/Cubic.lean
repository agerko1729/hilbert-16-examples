import Quartic77.Upper.Full.Cone

/-! Gain three orders of vanishing before division by the wall and pole. -/
namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 620
variable {j w r : ℝ}

def nTrue (j w : ℝ) := coeff.den (mid.t j) (trueLam mid j w)*exactScore mid shifted j w

private theorem unfold_fold (Q K D den N c o p q i w V ρ F r : ℝ) (hp : 0 < r) :
    folded Q K D den N c o p q i w V ρ F / r^3 =
     Q*(K*K)*(D/r)*den*((p/r^2)*q*F+i*(w/r^2)*V*ρ*(p+q)) -
       (2*(D/r)*den*c+K*(N/r)*o)*(p/r^2)*q := by
  unfold folded
  field_simp

theorem Cone.cubic (h : Cone j w r) (hr : 0 < r) :
    Pair (1/10^525) (10^53) (nModel j w/r^3) (nTrue j w/r^3) := by
  have hg := checked h.level
  have hi := hg.inputs three_mem h.j_mem
    (show 10^31*tol ≤ (1:ℝ)/10^525 by norm_num [tol]) (by norm_num)
  have v := h.loose
  have hv := coupled h.level
  obtain ⟨hl,hu⟩ := hv.sides v.x (show tol ≤ (1:ℝ)/10^525 by norm_num [tol]) (by norm_num)
  have a := v.cn hl.val.right
  have b := v.cn hu.val.right
  have p := v.cn (h.left hr)
  have l := v.cn (show |shifted.b w| ≤ 10^4 from hv.small)
  have hs : |w/r^2| ≤ 1 := by
    rw [abs_div,abs_of_nonneg h.level.1,abs_of_pos (sq_pos_of_pos hr),div_le_one (sq_pos_of_pos hr)]
    exact h.height
  have ht : |mid.i*(w/r^2)*shifted.V w*shifted.ρ w| ≤ 1 :=
    (ArcSize.prod (ArcSize.prod (ArcSize.prod (Level.wide_abs v.y) hs)
      (V_bounds h.level)) (rho_bounds h.level).2).trans (by norm_num)
  have c := v.common hi.vd hi.amp hi.ad
  have o := v.pole hi.amp l
  have d := h.D hr
  have y := h.Y hr
  have h₁ := (((p.mul b).mul hi.fd).add ((a.add b).scale ht))
  have h₂ := (((v.qm.mul v.km.sq).mul d).mul v.denm).mul h₁
  have h₃ := ((d.scale two_abs).mul v.denm).mul c
  have h₄ := (v.km.mul y).mul o
  unfold nTrue nModel
  rw [←numerator_true mid shifted _ _ hg.within]
  unfold numerator
  rw [unfold_fold _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr,
    unfold_fold _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr]
  exact (h₂.sub (((h₃.add h₄).mul p).mul b)).mono (by norm_num)

private theorem n_zero : nModel 0 0 = 0 := by
  unfold nModel numerator
  rw [mid_t,mul_zero,lift_origin,contact_D,contact_N]
  simp only [folded,mul_zero,zero_mul,add_zero,sub_zero]

theorem Cone.coarse (h : Cone j w r) : |nModel j w| ≤ 10^53*r^3 := by
  rcases h.range.1.eq_or_lt with hz|hr
  · subst r
    have h₁ : j=0 := abs_nonpos_iff.mp h.ray
    have h₂ : w=0 := by linarith only [h.level.1,h.height]
    rw [h₁,h₂,n_zero,abs_zero]
    positivity
  · have hd : |nModel j w/r^3| ≤ 10^53 := (h.cubic hr).val.left
    rwa [abs_div,abs_of_pos (pow_pos hr 3),div_le_iff₀ (pow_pos hr 3)] at hd

theorem Cone.error (h : Cone j w r) (hr : 0 < r) :
    |nModel j w-nTrue j w| ≤ (1/10^472)*r^3 := by
  have he : |nModel j w/r^3-nTrue j w/r^3| ≤ 10^53*(1/10^525) := (h.cubic hr).val.close
  rwa [←sub_div,abs_div,abs_of_pos (pow_pos hr 3),div_le_iff₀ (pow_pos hr 3),
    show (10:ℝ)^53*(1/10^525)=1/10^472 by norm_num] at he

theorem Cone.uniform (h : Cone j w r) : |nModel j w| ≤ 1/10^470 := by
  rcases h.range.1.eq_or_lt with hz|hr
  · have he := h.coarse
    rw [← hz] at he
    linarith only [he]
  · have he := (checked h.level).score (coupled h.level) three_mem h.j_mem
    have ht : |nTrue j w| ≤ 1/10^490 :=
      (ArcSize.prod h.loose.denm.val.right he).trans (by norm_num [tol])
    have hu : r^3 ≤ 1 := pow_le_one₀ hr.le h.range.2
    linarith only [ht,hu,h.error hr,abs_sub_abs_le_abs_sub (nModel j w) (nTrue j w)]

theorem Cone.vanishing (h : Cone j w r) (hr : 0 < r) :
    |exactScore mid shifted j w| ≤ (1/10^438)*r^3 := by
  obtain ⟨a,ha,b,hb,he,he'⟩ := h.param hr
  have hu := (Path.N a b).jet (B:=1/10^470) (C:=10^53)
    (fun x hx => (on_cone ha hb hx).uniform) (fun x hx => (on_cone ha hb hx).coarse)
    (Level.wide_abs h.range)
  rw [onPath,he,he',abs_of_pos hr] at hu
  have hh : |nTrue j w| ≤ (1/10^438)*r^3 := by
    have hv := abs_sub_abs_le_abs_sub (nTrue j w) (nModel j w)
    rw [abs_sub_comm] at hv
    linarith only [hu,hv,h.error hr,pow_pos hr 3]
  have hd : 1 ≤ coeff.den (mid.t j) (trueLam mid j w) := by
    rw [den_eq,Q_eq,K_eq]
    exact (by norm_num : (1:ℝ) ≤ 2).trans (true_safe h.loose.x (H_band h.level)).den_lower
  rw [nTrue,abs_mul,abs_of_nonneg (zero_le_one.trans hd)] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans hh

end
end Full77.Upper
