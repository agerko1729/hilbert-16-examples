import Quartic75.Exterior.PKPanelBase
import Quartic75.Exterior.PKGeomBase
import Quartic75.Flow.LMEnergyBase

/-! # Contractive error estimate for the auxiliary exponential -/
namespace PKChord.Panel
open LateChord (tau_pos)
open Quartic75 Set
noncomputable section
set_option autoImplicit false

local notation "I" => Icc (-1:ℝ) 1
variable {l A tol a b ji jf t : ℝ} {sym : Bool} {pj pv pw pr : ℝ → ℝ}

theorem jtol_nn (hl : 0 ≤ tol) : 0 ≤ jtol l tol :=
  div_nonneg (mul_nonneg (tau_pos _).le hl) (by norm_num)

/-- The integrating factor is normalized at the evaluation point.
    Its magnitude never exceeds one on the preceding interval. -/
theorem ArcPanel.j_error (p : ArcPanel l A tol sym a b ji jf pj pv pw pr)
    (hA : 1/2 ≤ A) (hab : A < PKChord.b l)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hl : 0 ≤ tol) (ht : t ∈ I) :
    |pj t-JJ (PKChord.b l) A (X a b t)| ≤ |ji-JJ (PKChord.b l) A a| + 6*jtol l tol := by
  let Z := X a b
  let M := fun s => JJ (PKChord.b l) A (Z t) / JJ (PKChord.b l) A (Z s)
  let E := fun s => (pj s-JJ (PKChord.b l) A (Z s))*M s
  let R := fun s => ((zz (PKChord.b l) A (Z s))*deriv pj s + 6*Chart.m*d a b*(PKChord.b l-A)*PKChord.t (Z s)*pj s) / (zz (PKChord.b l) A (Z s)) * M s
  have hw := jtol_nn (l:=l) hl
  have hx (s : ℝ) (hs : s ∈ I) : Z s ∈ Icc 0 1 :=
    ⟨ha.trans (X_mem p.le hs).1,(X_mem p.le hs).2.trans hb⟩
  have hz (s : ℝ) (hs : s ∈ I) : 1/2 ≤ zz (PKChord.b l) A (Z s) :=
    hA.trans (zz_mem hab.le (hx s hs)).1
  have hm (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : |M s| ≤ 1 := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    have hu : Z s ≤ Z t := by
      unfold Z X
      linarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr p.le)]
    unfold M
    rw [abs_of_pos (div_pos (JJ_pos _ _ _) (JJ_pos _ _ _))]
    exact (div_le_one (JJ_pos _ _ _)).mpr (JJ_anti (by linarith only [hA]) hab (hx s hs') (hx t ht) hu)
  have hd (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) :
      HasDerivWithinAt E (R s) (Icc (-1:ℝ) t) s := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    have hz' : 0 < zz (PKChord.b l) A (Z s) := (by norm_num : (0:ℝ)<1/2).trans_le (hz s hs')
    have hJ : HasDerivAt (fun u => JJ (PKChord.b l) A (Z u))
        (-6*Chart.m*(PKChord.b l-A)*PKChord.t (Z s)*JJ (PKChord.b l) A (Z s)/zz (PKChord.b l) A (Z s)*d a b) s :=
      (JJ_der hz').comp s (X_der a b s)
    have hM := (hasDerivAt_const s (JJ (PKChord.b l) A (Z t))).div hJ (JJ_pos _ _ _).ne'
    apply HasDerivAt.hasDerivWithinAt
    apply (((p.dj s).hasDerivAt.sub hJ).mul hM).congr_deriv
    have h₁ := (JJ_pos (PKChord.b l) A (Z s)).ne'
    have h₂ : zz (PKChord.b l) A (Z s) ≠ 0 := by linarith only [hz s hs']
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
  have hl' : |E (-1)| ≤ |pj (-1) - JJ (PKChord.b l) A a| := by
    unfold E
    rw [show Z (-1) = a from X_left _ _,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hm (-1) h0)
  have hr' : E t = pj t-JJ (PKChord.b l) A (X a b t) := by
    unfold E M Z
    rw [div_self (JJ_pos _ _ _).ne',mul_one]
  rw [← hr']
  linarith only [abs_sub_abs_le_abs_sub (E t) (E (-1)),hF,hl',p.ini,
    abs_sub_le (pj (-1)) ji (JJ (PKChord.b l) A a)]

theorem ASum.j_error {n : ℕ} {v : ℝ} (p : ASum l A tol sym n a b ji jf v)
    (hA : 1/2 ≤ A) (hab : A < PKChord.b l)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hl : 0 ≤ tol) :
    |jf-JJ (PKChord.b l) A b| ≤ |ji-JJ (PKChord.b l) A a| + (n:ℝ)*8*jtol l tol := by
  induction p with
  | @one a b ji jf pj pv pw pr p =>
    have h := p.j_error hA hab ha hb hl (show (1:ℝ) ∈ I by norm_num)
    rw [X_right] at h
    have ht := p.term
    rw [abs_sub_comm] at ht
    simp only [Nat.cast_one]
    linarith only [h,ht,abs_sub_le jf (pj 1) (JJ (PKChord.b l) A b)]
  | add p q ih ih' =>
    rw [Nat.cast_add]
    linarith only [ih ha (q.le.trans hb),ih' (ha.trans p.le) hb]

theorem markers {n m k : ℕ} {u v ju jv jw x y z : ℝ}
    (h : Cert.Initial l A u v tol)
    (p : ASum l A tol true n 0 u 1 ju x)
    (q : ASum l A tol sym m u v ju jv y)
    (r : ASum l A tol true k v 1 jv jw z)
    (hc : n+m+k ≤ 1000) :
    |ju-JJ (PKChord.b l) A u| ≤ tau l*tol/2 ∧
    |jv-JJ (PKChord.b l) A v| ≤ tau l*tol/2 ∧
    |jw-JJ (PKChord.b l) A 1| ≤ tau l*tol/2 := by
  have hA : 1/2 ≤ A := by linarith only [h.low.1]
  have hab : A < PKChord.b l := by linarith only [h.low.2,h.turn.1]
  have hp := p.j_error hA hab le_rfl (q.le.trans r.le) h.tol_pos.le
  have hq := q.j_error hA hab p.le r.le h.tol_pos.le
  have hr := r.j_error hA hab (p.le.trans q.le) le_rfl h.tol_pos.le
  rw [JJ_zero,sub_self,abs_zero] at hp
  have h₁ : (n:ℝ)+(m:ℝ)+(k:ℝ) ≤ 1000 := by exact_mod_cast hc
  have hj := jtol_nn (l:=l) h.tol_pos.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ hj
  have h₃ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj
  have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hj
  unfold jtol at hp hq hr h₂ h₃ h₄ hj
  refine ⟨?_,?_,?_⟩ <;> linarith only [hp,hq,hr,hj,h₂,h₃,h₄]

#print axioms markers
end
end PKChord.Panel
