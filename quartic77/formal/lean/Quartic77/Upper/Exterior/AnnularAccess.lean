import Quartic77.Upper.Exterior.AnnularAngle
import Quartic77.Upper.Chord.AccessPolar

/-! # Every low exterior point lies on an annular solution segment -/
namespace Annular77.Access
open Quartic77.Fixed Quartic77.Upper Set
open Detect (Spot)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {F x y s r h : ℝ}
local notation "circle" => Icc (0:ℝ) (2*Real.pi)

private theorem polar (a b : ℝ) (ha : |a| ≤ 5) (hb : |b| ≤ 1) :
    ∃ s ∈ circle, ∃ r ∈ Icc (0:ℝ) 6, Y s r=a ∧ r*Real.cos s=b := by
  have h₁ : |a/3| ≤ 2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith only [ha]
  have h₂ : |b/3| ≤ 5 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith only [hb]
  obtain ⟨s,hs,r,hr,hu,hv⟩ := Center77.Access.polar (a/3) (b/3) h₁ h₂
  have h : r^2=(a/3)^2+(b/3)^2 := by
    rw [←hu,←hv,mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have ha' := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb' := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at ha' hb'
  refine ⟨s,hs,3*r,⟨by linarith only [hr.1],by nlinarith only [h,ha',hb']⟩,?_,?_⟩
  · unfold Y;linarith only [hu]
  · linarith only [hv]

private theorem bottom (hp : 0 ≤ r) (hl : r ≤ 1/10^6) : A j true s r < 552/100 := by
  have hv : V s r ∈ Icc (10/1000:ℝ) (115/10000) := by
    have h := abs_le.mp (Real.abs_cos_le_one s)
    unfold V w0
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 hp,mul_le_mul_of_nonneg_left h.2 hp,hl]
  have hy : |Y s r| ≤ 1 := by
    rw [Y,abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp (Real.abs_sin_le_one s)).trans (hl.trans (by norm_num))
  have hb := Shape.start_B (j:=j) (b:=true) (u:=X j true s r) hv (Fan.bound ..)
  have hd := le_of_abs_le (Shape.depth_error true (hy.trans (by norm_num)))
  unfold A
  linarith only [hb,hd,(Fan.middle hy).1]

theorem chart (hp : Spot F x y) (he : F ≤ -5541/1000) (hj : 0 < sgn j*Aux.L y) :
    ∃ s ∈ circle, ∃ r ∈ Icc (1/10^6:ℝ) 6, Physical.cart j s r = (x,y) ∧
      A j true s r = Physical.deficit j (x,y) := by
  obtain ⟨w,hw,u,hu,hr⟩ := represent hj hp.toSafe.posQ hp.negative
  obtain ⟨v,hv,hf⟩ := angle hp hw hu.le hr
  have hz : |w0-w| ≤ 1 := by
    unfold w0
    unfold M at hw
    rw [abs_le];constructor <;> linarith only [hw.1,hw.2]
  obtain ⟨s,hs,r,ht,hy,hx⟩ := polar v (w0-w) hv hz
  have hV : V s r = w := by unfold V;linarith only [hx]
  have hX : X j true s r = u := by rw [X,hy,hf]
  have hc : Physical.cart j s r = (x,y) := by rw [Physical.cart,hV,hX,hr]
  have ho : Physical.On j s r := by rw [Physical.On,hV,hX];exact inside hp hw hu.le hr
  have hH : A j true s r = Physical.deficit j (x,y) := by rw [←Physical.deficit_eq ho,hc]
  refine ⟨s,hs,r,⟨?_,ht.2⟩,hc,hH⟩
  by_contra! hn
  linarith only [bottom (j:=j) (s:=s) ht.1 hn.le,(deficit hp he j).1,hH]

theorem reaches (hh : h ∈ Icc (55405/10000:ℝ) (298/10)) (hs : s ∈ circle) (j : Bool) :
    ∃ k ∈ Scalar.launch j, Scalar.flow (H j) k s = h := by
  let a := h-1/10^4
  let b := h+1/10^4
  have hab : a ≤ b := by unfold a b; linarith
  have he : Icc a b ⊆ Scalar.launch j := by
    intro t ht
    unfold a b at ht
    change 554/100+1/10^6 < t ∧ t < 30-1/10^6
    constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2]
  let C := bounds j
  have ht := Physical.time_mem hs
  have hc : ContinuousOn (fun v => Scalar.flow (H j) v s) (Icc a b) :=
    fun _ hv => (Scalar.label_cont C (he hv) ht).continuousWithinAt
  have ha := (abs_le.mp (Scalar.drift C (he ⟨le_rfl,hab⟩) ht)).2
  have hb := (abs_le.mp (Scalar.drift C (he ⟨hab,le_rfl⟩) ht)).1
  have hp : tiny ≤ 1/10^4 := by
    have hv := suppressed (m:=0) (n:=1) (by decide)
    rw [pow_zero,one_mul,pow_one] at hv
    exact hv.trans (one_div_le_one_div_of_le (by positivity) (G_ge 4 (by decide)))
  have hl : Scalar.flow (H j) a s ≤ h := by unfold a at ha ⊢;linarith only [ha,hp]
  have hr : h ≤ Scalar.flow (H j) b s := by unfold b at hb ⊢;linarith only [hb,hp]
  obtain ⟨k,hk,hm⟩ := intermediate_value_Icc hab hc ⟨hl,hr⟩
  exact ⟨k,he hk,hm⟩

theorem catches (hp : Spot F x y) (he : F ≤ -5541/1000) (hj : 0 < sgn j*Aux.L y) :
    ∃ h ∈ Scalar.launch j, ∃ s ∈ circle, Physical.path j h s = Aux.fromPlane (x,y) := by
  obtain ⟨s,hs,r,hr,hc,hh⟩ := chart hp he hj
  obtain ⟨k,hk,hv⟩ := reaches (deficit hp he j) hs j
  have ha := Scalar.mem (bounds j) hk (Physical.time_mem hs)
  have hd := R_unique ha hr (hh.trans hv.symm)
  exact ⟨k,hk,s,hs,by rw [Physical.path,Physical.radius,hd,Physical.location,hc]⟩

end
end Annular77.Access
