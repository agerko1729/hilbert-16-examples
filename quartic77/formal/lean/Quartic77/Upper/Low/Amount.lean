import Quartic77.Upper.Low.Route

/-! # Uniform absolute estimates for the radical corrections -/
namespace Lower77.Low
open Quartic77.Fixed Set MeasureTheory
open Low77 (B C)
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
noncomputable section
set_option autoImplicit false
variable {F x y i o : ℝ} {j : Bool}

def upperGain (F i : ℝ) := ∫ z in Q i..B true 0, U F z
def lowerGain (F i o : ℝ) := ∫ z in Q o..Q i, W F z

theorem integrable {f : ℝ → ℝ} (h : ∀ z, 0 < z → ContinuousAt f z)
    (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable f volume x y :=
  ContinuousOn.intervalIntegrable (fun t ht => (h t ((lt_min hx hy).trans_le ht.1)).continuousWithinAt)

theorem nearby.upper (h : nearby j i) (F : ℝ) :
    |upperGain F i| ≤ if j then 3400 else 68 := by
  let t := radic true (Q i)
  have he : route true false t = Q i := (route_U _).trans (h.model true)
  have hp : 0 ≤ t := Real.sqrt_nonneg _
  have hh := change_axis (i:=true) (b:=false) (fun _ hu => U_cont F hu) hp
    (by rw [he];linarith only [h.Qrange.1])
  have hv : upperGain F i = ∫ s in 0..t, along true false (U F) s := by
    have hw := hh.2
    rw [he] at hw
    unfold upperGain
    rw [intervalIntegral.integral_symm,←hw]
    simp only [sg,Bool.false_eq_true,if_false,neg_one_mul,neg_neg]
  have ha : B true 0 ∈ Icc (49/1000:ℝ) 1 :=
    ⟨by linarith only [starts.1],by linarith only [starts.2.1]⟩
  have hb : route true false t ∈ Icc (49/1000:ℝ) 1 := by
    rw [he];exact ⟨h.Qrange.1,by linarith only [h.Qrange.2]⟩
  have hu := area hp hh.1 (h:=3400) (by
    intro v hv
    have e := route_mem ha hb hv
    rw [route_U] at e
    rw [along,route_U]
    exact Usmall F hv.1 e.1 e.2)
  rw [hv]
  refine hu.trans ?_
  have hsize : t ≤ (if j then 1 else 2/100) := h.span.2
  cases j <;> simp only [Bool.false_eq_true,if_true,if_false] at hsize ⊢ <;> linarith only [hsize]

theorem sweep (F : ℝ) (hx : x ∈ Icc (389/100000:ℝ) 1) :
    |∫ z in B false 0..x, W F z| ≤ 6*10^9 := by
  have hv : ∃ (b : Bool) (s : ℝ), s ∈ Icc 0 2 ∧ route false b s = x := by
    rcases le_total (B false 0) x with he|he
    · refine ⟨true,radic false x,⟨Real.sqrt_nonneg _,radic_le false ⟨by linarith only [hx.1],hx.2⟩⟩,?_⟩
      rw [route_W];apply reaches
      rw [rad_zero]
      exact div_nonneg (mul_nonneg (Low77.C_pos _).le (sub_nonneg.mpr he)) delta_pos.le
    · let z := 2*B false 0-x
      have ha : z ∈ Icc (B false 0) (B true 0) := by
        unfold z;constructor <;>linarith only [starts.1,starts.2.2.2,hx.1,he]
      have hu : z ∈ Icc (0:ℝ) 1 := ⟨(zero_pos _).le.trans ha.1,by linarith only [ha.2,starts.2.1]⟩
      refine ⟨false,radic false z,⟨Real.sqrt_nonneg _,radic_le false hu⟩,?_⟩
      rw [route_under,under,reaches false z (rad0_pos false ha)];unfold z;ring
  obtain ⟨b,s,hs,hv⟩ := hv
  have hh := change_axis (i:=false) (b:=b) (fun _ ha => W_cont F ha) hs.1
    (by rw [hv];linarith only [hx.1])
  have he : B false 0 ∈ Icc (389/100000:ℝ) 1 :=
    ⟨by linarith only [starts.2.2.1],by linarith only [starts.2.2.2]⟩
  rw [hv] at hh
  rw [←hh.2,abs_mul,sg_abs,one_mul]
  have hu := area hs.1 hh.1 (h:=3*10^9) (by
    intro v ha
    have hz := route_mem he (show route false b s ∈ Icc _ _ by rw [hv];exact hx) ha
    have hw := W_pos F (by linarith only [hz.1]) hz.2
    rw [along,abs_of_nonneg (mul_nonneg hw (rate_pos false ha.1))]
    apply Wlarge ha.1 hz.1 hz.2
    cases b
    · exact .inr (by rw [route_under,rad_under])
    · exact .inl (by rw [route_W,radB]))
  linarith only [hu,hs.2]

theorem Site.gain (h : Site j F i o) : 0 ≤ lowerGain F i o ∧ lowerGain F i o ≤ 12*10^9 := by
  have hi : Q i ∈ Icc (389/100000:ℝ) 1 :=
    ⟨by linarith only [h.high],by linarith only [h.near.Qrange.2]⟩
  have ho : Q o ∈ Icc (389/100000:ℝ) 1 := ⟨h.floor,h.order.trans hi.2⟩
  unfold lowerGain
  refine ⟨intervalIntegral.integral_nonneg h.order (fun z hz =>
    W_pos F (h.out.pos.trans_le hz.1) (hz.2.trans hi.2)),?_⟩
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (integrable (fun _ hx => W_cont F hx) (zero_pos false) h.out.pos)
    (integrable (fun _ hx => W_cont F hx) h.out.pos h.inn.pos)
  linarith only [ht,(abs_le.mp (sweep F hi)).2,(abs_le.mp (sweep F ho)).1]

end
end Lower77.Low
