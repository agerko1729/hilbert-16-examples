import Quartic75.Exterior.PKPanelJ
import Quartic75.Exterior.PKAnchor
import Quartic75.Exterior.PKPoint
import Quartic75.Exterior.PKChange
import Quartic75.Center.WCDensityRule

/-! # Accumulated integral error on the three exterior arcs -/
namespace PKChord.Panel
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {l A left right sr sl tol i j ji jf v : ℝ} {n : ℕ} {sym : Bool}
local notation "I" => Icc (0:ℝ) 1

private theorem integrable (ht : Good l) (sym : Bool) (hi : i ∈ I) (hj : j ∈ I) :
    IntervalIntegrable (density sym l) volume i j :=
  ContinuousOn.intervalIntegrable fun _ hs =>
    (ht.density_cont sym (uIcc_subset_Icc hi hj hs)).continuousWithinAt

/-- The error of the incoming marker and all increments up to the
last panel must fit within the tolerance of the pointwise estimate. -/
theorem ASum.error (p : ASum l A tol sym n i j ji jf v)
    (h : Anchor l A left right sr sl tol) (hi : 0 ≤ i) (hj : j ≤ 1)
    (hb : |ji-JJ (b l) A i|+(n:ℝ)*8*jtol l tol ≤ tol) :
    |(∫ s in i..j, density sym l s)-v| ≤ (n:ℝ)*(2*10^16*tol) := by
  have hA : 1/2 ≤ A := by linarith only [h.low.1]
  have hab : A < b l := by linarith only [h.low.2,h.turn.1]
  have he : |A-a l| ≤ 10^4*tol := by linarith only [h.a_close,h.tol_pos]
  have ht := jtol_nn (l:=l) h.tol_pos.le
  induction p with
  | @one i j ji jf pj pv pw pr p =>
    have hc : ContinuousOn (density sym l) (Icc i j) := fun _ hs =>
      (h.good.density_cont sym ⟨hi.trans hs.1,hs.2.trans hj⟩).continuousWithinAt
    have hd : |d i j| ≤ 1 := by
      unfold d
      rw [abs_le]
      constructor <;> linarith only [hi,hj,p.le]
    have point (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :
        |pr s - d i j*density sym l (X i j s)| ≤ 10^16*tol := by
      have hx := X_mem p.le hs
      have hJ := p.j_error hA hab hi hj h.tol_pos.le hs
      simp only [Nat.cast_one] at hb
      exact (p.res s hs).point h.good ⟨hi.trans hx.1,hx.2.trans hj⟩ hd h.tol_le he
        (by linarith only [hJ,hb,ht])
    exact (WideChord.panel_error p.le p.cr hc point).trans_eq (by push_cast; ring)
  | @add n m i j c ji jc jf w z p q ih ih' =>
    have hm : c ∈ I := ⟨hi.trans p.le,q.le.trans hj⟩
    rw [Nat.cast_add] at hb
    have hp := ih hi hm.2 (by linarith only [hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht])
    have hq := ih' hm.1 hj (by linarith only [hb,p.j_error hA hab hi hm.2 h.tol_pos.le])
    exact WideChord.panels_add (integrable h.good sym ⟨hi,p.le.trans hm.2⟩ hm)
      (integrable h.good sym hm ⟨hm.1.trans q.le,hj⟩) hp hq

/-- Moving the two contacts affects only the middle correction. -/
private theorem shift (h : Anchor l A left right sr sl tol) :
    |(∫ s in sr..sl, wTerm l s-uTerm l s) - patch l| ≤ 4*10^16*tol := by
  let g := fun s => wTerm l s-uTerm l s
  have hu : sr ∈ I := ⟨by linarith only [h.lower.1],by linarith only [h.lower.2]⟩
  have hv : sl ∈ I := ⟨by linarith only [h.upper.1],by linarith only [h.upper.2]⟩
  have hx := h.good.y_mem true
  have hy := h.good.y_mem false
  have hi {x z : ℝ} (hx : x ∈ I) (hz : z ∈ I) : IntervalIntegrable g volume x z := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hs := uIcc_subset_Icc hx hz ht
    exact ((h.good.wTerm_cont hs).sub (h.good.uTerm_cont hs)).continuousWithinAt
  have size {x z : ℝ} (hx : x ∈ I) (hz : z ∈ I) : |∫ s in x..z, g s| ≤ 2*10^6*|z-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=g)
    intro s hs
    have hs' := uIcc_subset_Icc hx hz (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs,show g s = density false l s-density true l s by
      simp only [g,density,Bool.false_eq_true,if_false,if_true]; ring]
    exact (Cap75.Geom.minus (h.good.density_size false hs') (h.good.density_size true hs')).trans_eq
      (by ring)
  have h₁ := size hu hx
  rw [abs_sub_comm (y true l)] at h₁
  change |(∫ s in sr..sl, g s)-(∫ s in y true l..y false l, g s)| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi hu hx) (hi hx hv),
    ← intervalIntegral.integral_add_adjacent_intervals (hi hx hy) (hi hy hv),
    show ∀ a b c : ℝ, a+(b+c)-b = a+c by intros; ring]
  exact (abs_add_le _ _).trans (by linarith only [h₁,size hy hv,h.sr_close,h.sl_close])

private theorem split (h : Good l) (hu : sr ∈ I) (hv : sl ∈ I) (full : Bool) :
    (∫ s in (0:ℝ)..sr, density true l s) + (∫ s in sr..sl, density full l s) +
      (∫ s in sl..(1:ℝ), density true l s) =
      whole l + (if full then 0 else ∫ s in sr..sl, wTerm l s-uTerm l s) := by
  have h0 : (0:ℝ) ∈ I := by norm_num
  have h1 : (1:ℝ) ∈ I := by norm_num
  unfold whole
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable h true h0 hv)
    (integrable h true hv h1),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable h true h0 hu)
    (integrable h true hu hv)]
  cases full
  · simp only [Bool.false_eq_true,if_false]
    have he : (fun s => wTerm l s-uTerm l s) = (fun s => density false l s-density true l s) := by
      funext s
      simp only [density,Bool.false_eq_true,if_false,if_true]
      ring
    rw [he, intervalIntegral.integral_sub (integrable h false hu hv) (integrable h true hu hv)]
    ring
  · simp only [if_true,add_zero]

theorem error {m k : ℕ} {jr jl jw x y z : ℝ} {full : Bool}
    (h : Anchor l A left right sr sl tol)
    (p : ASum l A tol true n 0 sr 1 jr x)
    (q : ASum l A tol full m sr sl jr jl y)
    (r : ASum l A tol true k sl 1 jl jw z)
    (hc : n+m+k ≤ 1000) :
    |(if full then -(x+y+z) else x+y+z) - arc full l| ≤ 3*10^19*tol := by
  have ht := h.tol_pos.le
  have hj := jtol_nn (l:=l) ht
  have hu : sr ∈ I := ⟨p.le,q.le.trans r.le⟩
  have hv : sl ∈ I := ⟨p.le.trans q.le,r.le⟩
  have hA : 1/2 ≤ A := by linarith only [h.low.1]
  have hab : A < b l := by linarith only [h.low.2,h.turn.1]
  have hw : jtol l tol ≤ tol/100000 := by
    unfold jtol
    linarith only [mul_le_mul_of_nonneg_right h.scale.2.le ht,ht]
  have hc' : (n:ℝ)+(m:ℝ)+(k:ℝ) ≤ 1000 := by exact_mod_cast hc
  have hb : |1-JJ (b l) A 0|+((n:ℝ)+(m:ℝ)+(k:ℝ))*8*jtol l tol ≤ tol := by
    rw [JJ_zero,sub_self,abs_zero]
    linarith only [mul_le_mul_of_nonneg_right hc' hj,hw,ht]
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj
  have hk := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hj
  have h₁ := p.j_error hA hab le_rfl hu.2 ht
  have h₂ := q.j_error hA hab hu.1 hv.2 ht
  have hp := p.error h le_rfl hu.2 (by linarith only [hb,hm,hk])
  have hq := q.error h hu.1 hv.2 (by linarith only [hb,h₁,hk])
  have hr := r.error h hv.1 le_rfl (by linarith only [hb,h₁,h₂])
  have e := Cap75.Geom.plus (Cap75.Geom.plus hp hq) hr
  rw [← add_sub_add_comm, ← add_sub_add_comm, split h.good hu hv] at e
  have hs := mul_le_mul_of_nonneg_right hc' ht
  cases full
  · simp only [arc,Bool.false_eq_true,if_false,abs_le] at e ⊢
    have hsh := abs_le.mp (shift h)
    constructor <;> linarith only [e.1,e.2,hsh.1,hsh.2,hs,ht]
  · simp only [arc,if_true,abs_le] at e ⊢
    constructor <;> linarith only [e.1,e.2,hs,ht]

#print axioms error
end
end PKChord.Panel
