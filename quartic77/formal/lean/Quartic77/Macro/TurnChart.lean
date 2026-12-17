import Quartic77.Macro.TurnBase

/-! # Reparametrizing the coordinate functions along a central arc -/
namespace Low77.Turn
open Quartic77.Fixed Filter Set
open scoped Topology
noncomputable section
local notation "p" => C false
local notation "q" => C true
local notation "δ" => d false
variable {F s : ℝ}

theorem Interior.vsq (h : Interior F s) :
    δ*(mag true F s)^2 = q*R F + kap F s*geo 2789 (N s) := by
  change δ*(Real.sqrt (V2 F s))^2 = _
  rw [Real.sq_sqrt h.vpos.le,V2,mul_div_cancel₀ _ Mid.d_pos.ne']

theorem Interior.wsq (h : Interior F s) : δ*(mag false F s)^2 = 1-p+p*z F s-kap F s := by
  change δ*(Real.sqrt (D2 F s))^2 = _
  rw [Real.sq_sqrt h.wpos.le,D2,mul_div_cancel₀ _ Mid.d_pos.ne']

theorem Interior.conic (h : Interior F s) (i : Bool) :
    C i*z F s-kap F s = C i-1 + d i*(coord i F s)^2 := by
  cases i
  · change p*z F s-kap F s = p-1 + δ*(-mag false F s)^2
    rw [neg_sq,h.wsq]
    ring
  · change q*z F s-kap F s = q-1 + -δ*(s*mag true F s)^2
    have hg : geo 2789 (N s)*s^2 = 1-(N s)^2789 := by
      simpa only [N,sub_sub_cancel] using geo_id 2789 (N s)
    have he : δ*(s*mag true F s)^2 = q*R F*s^2 + kap F s - T F := by
      rw [mul_pow,mul_left_comm δ,h.vsq]
      linear_combination kap F s * hg - h.k_eq
    unfold z N
    linear_combination he + crest F

theorem Interior.height (h : Interior F s) :
    Real.log (z F s)+Real.log (kap F s)/Chart.m = F := by
  rw [kap,Real.log_div (weight_pos F).ne' (Real.rpow_pos_of_pos h.zpos _).ne',
    Real.log_rpow h.zpos,weight,Real.log_exp]
  field_simp [Chart.m_pos.ne']
  ring

theorem Interior.recover (h : Interior F s) (i : Bool) :
    Z i F (coord i F s) = z F s ∧ k i F (coord i F s) = kap F s :=
  Source.recover (C_pos i) h.zpos h.kpos h.height (h.conic i)

theorem zd (F s : ℝ) : HasDerivAt (z F) (-2*s*R F) s := by
  apply ((((hasDerivAt_id' s).pow 2).const_sub 1).const_mul (R F)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

theorem Interior.kd (h : Interior F s) : DifferentiableAt ℝ (kap F) s := by
  exact (differentiableAt_const _).div
    ((zd F s).rpow_const (Or.inl h.zpos.ne')).differentiableAt
    (Real.rpow_pos_of_pos h.zpos _).ne'

theorem Interior.d2d (h : Interior F s) : DifferentiableAt ℝ (D2 F) s := by
  have hd := (zd F s).differentiableAt
  have hk := h.kd
  unfold D2
  fun_prop

theorem Interior.md (h : Interior F s) (i : Bool) : DifferentiableAt ℝ (mag i F) s := by
  cases i
  · exact h.d2d.sqrt h.wpos.ne'
  · have hn : DifferentiableAt ℝ N s := by unfold N; fun_prop
    have hd : DifferentiableAt ℝ (V2 F) s := by
      have hk := h.kd
      unfold V2
      generalize 2789 = n
      have hg := (geo_diff n (N s)).comp s hn
      exact ((differentiableAt_const (q * R F)).add (hk.mul hg)).div_const δ
    exact hd.sqrt h.vpos.ne'

theorem Interior.eventually (h : Interior F s) : ∀ᶠ t in 𝓝 s, Interior F t := by
  have h₁ := (zd F s).continuousAt.eventually (eventually_gt_nhds h.zpos)
  have h₂ := h.d2d.continuousAt.eventually (eventually_gt_nhds h.wpos)
  exact (h₁.and h₂).mono (fun _ h => ⟨h.1,h.2⟩)

private theorem Interior.direct (h : Interior F s) {i : Bool} {v : ℝ}
    (hv : HasDerivAt (coord i F) v s) :
    d i*coord i F s*v = -s*R F*(C i+Chart.m*kap F s/z F s) := by
  have h' := (Zs_der i F (coord i F s)).comp s hv
  have hd := h'.congr_of_eventuallyEq (h.eventually.mono (fun _ he => (he.recover i).1.symm))
  have he := hd.unique (zd F s)
  rw [(h.recover i).1,(h.recover i).2] at he
  have hp := C_pos i
  have hk := h.kpos
  have hz := h.zpos
  have hm := Chart.m_pos
  field_simp at he ⊢
  linarith only [he]

theorem Interior.cd (h : Interior F s) (i : Bool) : HasDerivAt (coord i F) (jac i F s) s := by
  cases i
  · have hd : HasDerivAt (coord false F) _ s := (h.md false).hasDerivAt.neg
    have he := h.direct hd
    apply hd.congr_deriv
    rw [jac,eq_div_iff (mul_pos Mid.d_pos (h.pos false)).ne']
    change _ = R F * (p + Chart.m * kap F s / z F s)*s
    change δ*(-mag false F s)*_ = _ at he
    linear_combination -he
  · have hd : HasDerivAt (coord true F) _ s := (hasDerivAt_id' s).mul (h.md true).hasDerivAt
    have he := h.direct hd
    apply hd.congr_deriv
    rw [jac,eq_div_iff (mul_pos Mid.d_pos (h.pos true)).ne']
    change _ = R F * (q + Chart.m * kap F s / z F s)*1
    by_cases hs : s = 0
    · subst s
      have h₂ := h.vsq
      have hn : N 0 = 1 := by norm_num [N]
      rw [hn,geo_one] at h₂
      rw [z,hn,mul_one,Chart.m_eq]
      simp only [one_mul,zero_mul,add_zero,mul_one,Nat.cast_ofNat] at h₂ ⊢
      field_simp [(R_pos F).ne']
      linarith only [h₂]
    · change -δ*(s*mag true F s)*_ = _ at he
      apply mul_left_cancel₀ hs
      linear_combination -he

end
end Low77.Turn
