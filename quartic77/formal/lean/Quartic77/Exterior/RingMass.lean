import Quartic77.Exterior.RingOuter
import Quartic77.Macro.EllipseMass

/-! # Integral bounds for the two annular level curves -/
namespace Ring77
open Quartic77.Fixed Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {F s : ℝ} {i : Bool}

namespace Mean
open Low77.Mid (density B_end B_down B_low u_plus u_minus)

theorem near (hf : F ∈ band) (i : Bool) : |x true i F-Low77.epX i| ≤ 1/10^12 :=
  (hit true i hf).inner_dist.trans (by norm_num)

theorem ref_low (hf : F ∈ band) (hs : s ∈ interval true i F) : 13/1000 ≤ B i s := by
  cases i
  · exact B_low s
  · have h₁ := u_minus (near hf false)
    have h₂ := u_plus (near hf true)
    have he : |s| ≤ 97305/10^5 := abs_le.mpr
      ⟨by linarith only [h₁.1,hs.1],by linarith only [h₂.2,hs.2]⟩
    exact le_trans (by norm_num) (B_end.trans (B_down he))

def nominal (i : Bool) (s : ℝ) := density i (B i s)

theorem cont (hf : F ∈ band) : ContinuousOn (nominal i) (interval true i F) := by
  have hb := Low77.B_cont i
  exact ((Low77.H_cont i).comp hb).continuousOn.div (continuous_const.mul (hb.pow 2)).continuousOn
    (fun _ hs => mul_ne_zero (Low77.C_pos i).ne'
      (pow_ne_zero _ (lt_of_lt_of_le (by norm_num) (ref_low hf hs)).ne'))

theorem width (hf : F ∈ band) (i : Bool) : X i (x true true F)-X i (x true false F) ≤ 2 := by
  cases i
  · linarith only [(window_w hf).1,(window_w hf).2.2.2]
  · linarith only [(window_u hf).1,(window_u hf).2.2.2]

theorem approx_both (hf : F ∈ band) (hs : s ∈ interval true i F) :
    |D i F s-nominal i s| ≤ 1/10000 ∧ |A true i F s-D i F s| ≤ 2/10000 := by
  obtain ⟨h,he⟩ := axis true i hf hs
  have hz : 1/100 ≤ Z true i F s := by linarith only [(bounds h he.2).2,ref_low hf hs]
  have ha := A_close h he.2 hz
  have hd := D_close h he.2 hz
  refine ⟨hd,?_⟩
  linarith only [ha,hd,abs_sub_comm (D i F s) (density i (B i s)),
    abs_sub_le (A true i F s) (density i (B i s)) (D i F s)]

theorem axis_approx (hf : F ∈ band) (i : Bool) :
    |axisMass true D i F-(∫ s in X i (x true false F)..X i (x true true F), nominal i s)| ≤ 1 := by
  have h := Estimates.difference (Estimates.d_cont (i:=i) hf) (cont hf)
    (interval_order true i hf).le (fun _ hs => (approx_both hf hs).1)
  exact h.trans (by linarith only [width hf i])

theorem value (hf : F ∈ band) : -511700 ≤ mass true D F ∧ mass true D F ≤ -511100 := by
  have hu := abs_le.mp (Low77.Mid.u_mass (near hf false) (near hf true))
  have hw := Low77.Mid.w_mass (near hf false) (near hf true)
  have a := abs_le.mp (axis_approx hf true)
  have b := abs_le.mp (axis_approx hf false)
  simp only [Low77.Mid.U₀,Low77.Mid.W₀,nominal] at hu hw a b
  unfold mass
  constructor <;> linarith only [hu.1,hu.2,hw.1,hw.2,a.1,a.2,b.1,b.2]

theorem slope (hf : F ∈ band) : |mass true (A true) F-mass true D F| ≤ 1/100 := by
  have h (i : Bool) : |axisMass true (A true) i F-axisMass true D i F| ≤ 4/10000 := by
    have he := Estimates.difference (Estimates.a_cont (b:=true) (i:=i) hf) (Estimates.d_cont (i:=i) hf)
      (interval_order true i hf).le (fun _ hs => (approx_both hf hs).2)
    exact he.trans (by linarith only [width hf i])
  have hu := abs_le.mp (h true)
  have hw := abs_le.mp (h false)
  unfold mass
  rw [abs_le]
  constructor <;> linarith only [hu.1,hu.2,hw.1,hw.2]
end Mean

namespace Outer

private theorem enclose {f g : ℝ → ℝ} {l r A B : ℝ} (hf : ContinuousOn f (Icc l r))
    (hg : ContinuousOn g (Icc l r)) (h : l ≤ r) (hp : ∀ s ∈ Icc l r, A*g s ≤ f s ∧ f s ≤ B*g s) :
    A*(∫ s in l..r, g s) ≤ (∫ s in l..r, f s) ∧ (∫ s in l..r, f s) ≤ B*(∫ s in l..r, g s) := by
  have hx : IntervalIntegrable f volume l r := hf.intervalIntegrable_of_Icc h
  have hy : IntervalIntegrable g volume l r := hg.intervalIntegrable_of_Icc h
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h (hy.const_mul _) hx (fun s hs => (hp s hs).1)
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h hx (hy.const_mul _) (fun s hs => (hp s hs).2)

theorem small (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 1/10^7) :
    -3416/1000 ≤ mass false (scaled t) F ∧ mass false (scaled t) F ≤ -3389/1000 := by
  obtain ⟨hl,hl',hr,hr'⟩ := OuterEnd.narrow_w hf ht
  have hw := enclose (Estimates.scaled_cont hf t false) base_cont.continuousOn
    (interval_order false false hf).le (fun _ hs => w_small t hf ht hs)
  have he := integral_small hl hl' hr hr'
  have h₁ := outer_u hf
  have h₂ := (interval_order false true hf).le
  have hk : interval false true F ⊆ Ioo (-1) 1 := by
    intro s hs
    constructor <;> linarith only [h₁.1,h₁.2.2.2,hs.1,hs.2]
  have hu := enclose (A:=0) (B:=1/750) (Estimates.scaled_cont hf t true) (kernel_cont.mono hk)
    h₂ (fun s hs => by rw [zero_mul]; exact u_small t hf ht hs)
  have hv := kernel_bound h₁.1 h₁.2.2.2 h₂
  unfold mass axisMass
  constructor <;> linarith only [hu.1,hu.2,hw.1,hw.2,he.1,he.2,hv]

theorem large (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 39/10^4) :
    |mass false (scaled t) F| ≤ (if t then 41 else 15) := by
  have hw := enclose (Estimates.scaled_cont hf t false) base_cont.continuousOn
    (interval_order false false hf).le (fun _ hs => w_large t hf ht hs)
  have he := integral_bound (X false (x false false F)) (X false (x false true F))
  have h := outer_u hf
  have hu := Estimates.enclosure (Estimates.scaled_cont hf t true) (interval_order false true hf).le
    (fun _ hs => abs_le.mp (u_large t hf ht hs))
  unfold mass axisMass
  rw [abs_le]
  cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at hu ⊢ <;>
    constructor <;> linarith only [h.1,h.2.2.2,hu.1,hu.2,hw.1,hw.2,he]

end Outer
end
end Ring77
