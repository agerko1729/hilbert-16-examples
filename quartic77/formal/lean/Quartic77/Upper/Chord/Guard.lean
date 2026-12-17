import Quartic77.Macro.TurnContact

/-! # A barrier for the invariant on an approximate arc -/
namespace Low77.Arc
open Set Turn Quartic77.Fixed
noncomputable section

def unit := Icc (-1:ℝ) 1

/-- Local bounds on the equation satisfied by the two conic values. -/
structure Transport (z p : ℝ → ℝ) (g : ℕ) (e : ℝ) : Prop where
  z_diff : ∀ t ∈ unit, DifferentiableAt ℝ z t
  p_diff : ∀ t ∈ unit, DifferentiableAt ℝ p t
  zlo : ∀ t ∈ unit, 1/25 ≤ z t
  gain : ∀ t ∈ unit, 0 ≤ g*z t + 4*2789*deriv z t
  res : ∀ t ∈ unit, |z t*deriv p t + 2789*p t*deriv z t| ≤ e

variable {z p : ℝ → ℝ} {g : ℕ} {a e t F : ℝ}

private theorem exp_bound (ht : t ∈ unit) (g : ℕ) :
    1 ≤ Real.exp ((t+1)*(g:ℝ)/4) ∧ Real.exp ((t+1)*(g:ℝ)/4) ≤ (2:ℝ)^g := by
  have h : (t+1)*(g:ℝ)/4 ≤ (g:ℝ)*(1/2) := by
    linarith only [mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (α:=ℝ) g)]
  have h0 : (0:ℝ) ≤ t+1 := by linarith only [ht.1]
  constructor
  · exact Real.one_le_exp_iff.mpr (by positivity)
  · have he : Real.exp (1/2:ℝ) ≤ 2 := by
      have he := Real.exp_add (1/2:ℝ) (1/2)
      rw [show (1/2:ℝ)+1/2 = 1 by norm_num] at he
      nlinarith only [he,Real.exp_one_lt_d9]
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he g

def radius (g : ℕ) (a e t : ℝ) := (a + 25*e*(t+1))*Real.exp ((t+1)*(g:ℝ)/4)

theorem radius_der (g : ℕ) (a e t : ℝ) : HasDerivAt (radius g a e)
    (25*e*Real.exp ((t+1)*(g:ℝ)/4) + (g:ℝ)/4*radius g a e t) t := by
  have hp := (hasDerivAt_id' t).add_const 1
  apply ((((hp.const_mul (25*e)).const_add a).mul (((hp.mul_const (g:ℝ)).div_const 4).exp))).congr_deriv
  unfold radius;ring

theorem radius_bounds (ha : 0 ≤ a) (he : 0 ≤ e) (ht : t ∈ unit) :
    0 ≤ radius g a e t ∧ radius g a e t ≤ (a+50*e)*(2:ℝ)^g := by
  have hl : (0:ℝ) ≤ t+1 := by linarith only [ht.1]
  unfold radius
  refine ⟨by positivity,mul_le_mul ?_ (exp_bound ht g).2 (Real.exp_pos _).le (by positivity)⟩
  linarith only [mul_le_mul_of_nonneg_left ht.2 he]

private theorem barrier (h : Transport z p g e) (ha : 0 ≤ a) (he : 0 ≤ e)
    (s : ℝ) (hs : |s| ≤ 1) :
    MonotoneOn (fun x => (z x)^Chart.m*(radius g a e x+s*p x)) unit := by
  let f := fun x => (z x)^Chart.m*(radius g a e x+s*p x)
  let q := fun x => 25*e*Real.exp ((x+1)*(g:ℝ)/4)*z x +
    (g*z x+4*2789*deriv z x)*radius g a e x/4 +
    s*(z x*deriv p x+2789*p x*deriv z x)
  have hd (x : ℝ) (hx : x ∈ unit) : HasDerivAt f ((z x)^(Chart.m-1:ℝ)*q x) x := by
    have hz : 0 < z x := lt_of_lt_of_le (by norm_num) (h.zlo x hx)
    have hp := (h.z_diff x hx).hasDerivAt.rpow_const (p:=Chart.m) (Or.inl hz.ne')
    apply (hp.mul ((radius_der g a e x).add ((h.p_diff x hx).hasDerivAt.const_mul s))).congr_deriv
    rw [show (z x)^Chart.m = (z x)^(Chart.m-1:ℝ)*z x by
      rw [← Real.rpow_add_one hz.ne',sub_add_cancel]]
    simp only [Pi.add_apply,q,Chart.m_eq];ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have ht := interior_subset hx
  have hr := (radius_bounds (g:=g) ha he ht).1
  have hl : 0 < z x := lt_of_lt_of_le (by norm_num) (h.zlo x ht)
  rw [(hd x ht).deriv]
  apply mul_nonneg (Real.rpow_nonneg hl.le _)
  have h₁ := mul_nonneg (h.gain x ht) hr
  have h₂ := mul_le_mul (exp_bound ht g).1 (h.zlo x ht) (by norm_num) (Real.exp_pos _).le
  have h₃ := mul_le_mul_of_nonneg_left h₂ he
  have h₄ := mul_le_mul hs (h.res x ht) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₄
  unfold q
  linarith only [h₁,h₃,(abs_le.mp h₄).1]

theorem Transport.propagate (h : Transport z p g e) (hf : Good F)
    (hi : |p (-1)-kAt F (z (-1))| ≤ a) (ht : t ∈ unit) :
    |p t-kAt F (z t)| ≤ (a+50*e)*(2:ℝ)^g := by
  have hu : (-1:ℝ) ∈ unit := ⟨le_rfl,by norm_num⟩
  have ha : 0 ≤ a := (abs_nonneg _).trans hi
  have he : 0 ≤ e := (abs_nonneg _).trans (h.res _ ht)
  have hp (x : ℝ) (hx : x ∈ unit) : 0 < (z x)^Chart.m :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (h.zlo _ hx)) _
  have hw (x : ℝ) (hx : x ∈ unit) : (z x)^Chart.m*kAt F (z x) = weight F := by
    rw [kAt_eq hf,mul_div_cancel₀ _ (hp _ hx).ne']
  have hb (s : ℝ) (hs : |s| ≤ 1) : 0 ≤ radius g a e t + s*(p t-kAt F (z t)) := by
    have h₁ := barrier h ha he s hs hu ht ht.1
    dsimp only at h₁
    rw [show radius g a e (-1) = a by simp [radius]] at h₁
    have h₂ := mul_le_mul hs hi (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 (hp _ hu).le
    have hl := congrArg (fun x => s*x) ((hw _ hu).trans (hw _ ht).symm)
    apply (mul_nonneg_iff_of_pos_left (hp _ ht)).mp
    linarith only [hl,h₁,h₃]
  apply le_trans _ (radius_bounds ha he ht).2
  rw [abs_le]
  constructor <;> linarith only [hb 1 (by norm_num),hb (-1) (by norm_num)]

end
end Low77.Arc
