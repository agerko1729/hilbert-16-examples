import Quartic75.Late.LLPanelBase
import Quartic75.Late.LLGeometry
import Quartic75.Flow.LMEnergyBase

/-! # Contractive error estimate for the auxiliary exponential -/
namespace LateChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

local notation "I" => Icc (-1:ℝ) 1
variable {l tol a b ji jf t : ℝ} {sym : Bool} {pj pv pw pr : ℝ → ℝ}

theorem jtol_nn (hl : 0 ≤ tol) : 0 ≤ jtol l tol :=
  div_nonneg (mul_nonneg (tau_pos _).le hl) (by norm_num)

/-- The integrating factor is normalized at the evaluation point.
    Its magnitude never exceeds one on the preceding interval. -/
theorem ArcPanel.j_error (p : ArcPanel l tol sym a b ji jf pj pv pw pr)
    (ha : 0 ≤ a) (hb : b < 32/100) (hl : 0 ≤ tol) (ht : t ∈ I) :
    |pj t-J (X a b t)| ≤ |ji-J a| + 6*jtol l tol := by
  let Z := X a b
  let M := fun s => J (Z t) / J (Z s)
  let E := fun s => (pj s-J (Z s))*M s
  let R := fun s => ((1-(Z s)^2)*deriv pj s + 2*Chart.m*d a b*Z s*pj s) / (1-(Z s)^2) * M s
  have hw := jtol_nn (l:=l) hl
  have hx (s : ℝ) (hs : s ∈ I) : 0 ≤ Z s ∧ Z s < 32/100 :=
    ⟨ha.trans (X_mem p.le hs).1,(X_mem p.le hs).2.trans_lt hb⟩
  have hz (s : ℝ) (hs : s ∈ I) : 1/2 ≤ 1-(Z s)^2 := by
    have h := hx s hs
    linarith only [pow_le_pow_left₀ h.1 h.2.le 2]
  have hm (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : |M s| ≤ 1 := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    have hu : |Z s| ≤ Z t := by
      rw [abs_of_nonneg (hx s hs').1]
      unfold Z X
      linarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr p.le)]
    unfold M
    rw [abs_of_pos (div_pos (J_pos _) (J_pos _))]
    exact (div_le_one (J_pos _)).mpr (J_anti hu ((hx t ht).2.trans (by norm_num)))
  have hd (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) :
      HasDerivWithinAt E (R s) (Icc (-1:ℝ) t) s := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    have hz' : |Z s| < 1 := by
      rw [abs_of_nonneg (hx s hs').1]
      exact (hx s hs').2.trans (by norm_num)
    have hJ : HasDerivAt (fun u => J (Z u))
        (-2*Chart.m*Z s*J (Z s)/(1-(Z s)^2)*d a b) s := (J_der hz').comp s (X_der a b s)
    have hM := (hasDerivAt_const s (J (Z t))).div hJ (J_pos _).ne'
    apply HasDerivAt.hasDerivWithinAt
    apply (((p.dj s).hasDerivAt.sub hJ).mul hM).congr_deriv
    have h₁ := (J_pos (Z s)).ne'
    have h₂ : 1-(Z s)^2 ≠ 0 := by linarith only [hz s hs']
    dsimp only [R,M,Pi.sub_apply,Pi.div_apply]
    field_simp
    ring
  have he (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : ‖R s‖ ≤ 2*jtol l tol := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    change |R s| ≤ _
    exact (Cap75.Geom.prod (Cap75.Geom.divide (p.ode s hs') (hz s hs') (by norm_num))
      (hm s hs)).trans_eq (by ring)
  have h0 : (-1:ℝ) ∈ Icc (-1:ℝ) t := ⟨le_rfl,ht.1⟩
  have h1 : t ∈ Icc (-1:ℝ) t := ⟨ht.1,le_rfl⟩
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he (convex_Icc _ _) h0 h1
  simp only [Real.norm_eq_abs] at hv
  have hu : |t-(-1)| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hF := hv.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) hw))
  have hl' : |E (-1)| ≤ |pj (-1) - J a| := by
    unfold E
    rw [show Z (-1) = a from X_left _ _,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hm (-1) h0)
  have hr' : E t = pj t-J (X a b t) := by
    unfold E M Z
    rw [div_self (J_pos _).ne',mul_one]
  rw [← hr']
  linarith only [abs_sub_abs_le_abs_sub (E t) (E (-1)),hF,hl',p.ini,
    abs_sub_le (pj (-1)) ji (J a)]

theorem ASum.j_error {n : ℕ} {v : ℝ} (p : ASum l tol sym n a b ji jf v)
    (ha : 0 ≤ a) (hb : b < 32/100) (hl : 0 ≤ tol) :
    |jf-J b| ≤ |ji-J a| + (n:ℝ)*8*jtol l tol := by
  induction p with
  | @one a b ji jf pj pv pw pr p =>
    have h := p.j_error ha hb hl (show (1:ℝ) ∈ I by norm_num)
    rw [X_right] at h
    have ht := p.term
    rw [abs_sub_comm] at ht
    simp only [Nat.cast_one]
    linarith only [h,ht,abs_sub_le jf (pj 1) (J b)]
  | add p q ih ih' =>
    rw [Nat.cast_add]
    linarith only [ih ha (q.le.trans_lt hb),ih' (ha.trans p.le) hb]

theorem panel_markers {n m : ℕ} {u v ja jb x y : ℝ}
    (p : ASum l tol true n 0 u 1 ja x) (q : ASum l tol false m u v ja jb y)
    (hc : n+m ≤ 1000) (ht : 0 ≤ tol) (hv : v < 32/100) :
    |ja-J u| ≤ tau l*tol/2 ∧ |jb-J v| ≤ tau l*tol/2 := by
  have hp := p.j_error le_rfl (q.le.trans_lt hv) ht
  have hq := q.j_error p.le hv ht
  have h₀ : J 0 = 1 := by simp [J]
  rw [h₀,sub_self,abs_zero] at hp
  have h₁ : (n:ℝ)+(m:ℝ) ≤ 1000 := by exact_mod_cast hc
  have h₂ := mul_le_mul_of_nonneg_right h₁ (jtol_nn (l:=l) ht)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (jtol_nn (l:=l) ht)
  unfold jtol at hp hq h₂ h₃
  constructor <;> linarith only [hp,hq,h₂,h₃,mul_nonneg (tau_pos l).le ht]

#print axioms panel_markers
end
end LateChord
