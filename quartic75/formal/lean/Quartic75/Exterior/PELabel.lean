import Quartic75.Exterior.PEProbeData
import Quartic75.Exterior.EPNominalCount

/-! # Transfer of two earlier peak secants to the angular displacement -/
namespace PeakEarly
open Set
noncomputable section
set_option autoImplicit false

def Oscillation : Prop := ∀ {x y : ℝ}, Window x → Window y → |x-y| ≤ 1/10^38 →
  |deriv test x-deriv test y| ≤ 1/10^4

structure Bracket where
  lo : ℝ
  hi : ℝ
  sign : ℝ
  abs_sign : |sign| = 1
  order : lo < hi
  low : -217/100 < lo
  high : hi < -45/100
  width : hi-lo ≤ 1/10^38
  neg : sign*test lo < -(1/10^42)
  pos : 1/10^42 < sign*test hi

private theorem bound (n : ℕ) (hn : n ≤ 20000) : 1/Peak75.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Peak75.G_ge n hn)

namespace Bracket
variable (B : Bracket) {x : ℝ}

theorem range (hx : x ∈ Icc B.lo B.hi) : -217/100 < x ∧ x < -45/100 :=
  ⟨B.low.trans_le hx.1,hx.2.trans_lt B.high⟩

theorem rate (hx : x ∈ Icc B.lo B.hi) :
    HasDerivAt test (deriv (Peak75.Nominal.test false) (h x) * (-1)) x :=
  (Peak75.Nominal.smooth (Cert.launch (B.range hx)).1).differentiableAt_one.hasDerivAt.comp
    x ((hasDerivAt_id' x).const_sub Peak75.F0)

theorem slope (W : Oscillation) (hx : x ∈ Icc B.lo B.hi) : 1/10^4 < |deriv test x| := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope test B.order
    (fun x hx => (B.rate hx).continuousAt.continuousWithinAt)
    (fun x hx => (B.rate (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  have hd : 2/10^4 < |deriv test c| := by
    rw [he,abs_div,abs_of_pos (sub_pos.mpr B.order)]
    apply (lt_div_iff₀ (sub_pos.mpr B.order)).mpr
    have hh := le_abs_self (B.sign * (test B.hi-test B.lo))
    rw [abs_mul,B.abs_sign,one_mul,mul_sub] at hh
    linarith only [B.neg,B.pos,hh,B.width]
  have hr : |c-x| ≤ 1/10^38 := abs_le.mpr ⟨by linarith only [B.width,hc.1,hx.2],
    by linarith only [B.width,hc.2,hx.1]⟩
  have hv := W (Cert.interval_window (B.range (Ioo_subset_Icc_self hc))) (Cert.interval_window (B.range hx)) hr
  linarith only [hd,hv,abs_sub_abs_le_abs_sub (deriv test c) (deriv test x)]

theorem relabel (W : Oscillation) (hx : x ∈ Icc (h B.hi) (h B.lo)) :
    1/Peak75.G < |deriv (Peak75.Nominal.test false) x| := by
  have he : Peak75.F0-x ∈ Icc B.lo B.hi := by
    unfold h at hx
    constructor <;> linarith only [hx.1,hx.2]
  have hs := B.slope W he
  rw [(B.rate he).deriv,h,sub_sub_cancel,mul_neg_one,abs_neg] at hs
  exact (bound 4 (by decide)).trans_lt hs

end Bracket

def windows (W : Oscillation) {n : ℕ} (B : Fin n → Bracket)
    (sep : ∀ {i j}, i < j → (B j).hi < (B i).lo) : Peak75.WindowData false n where
  lo i := h (B i).hi
  hi i := h (B i).lo
  sign i := -(B i).sign
  abs_sign i := by rw [abs_neg,(B i).abs_sign]
  windows i := ⟨(Cert.launch ((B i).range ⟨(B i).order.le,le_rfl⟩)).1.1,
    sub_lt_sub_left (B i).order _,(Cert.launch ((B i).range ⟨le_rfl,(B i).order.le⟩)).1.2⟩
  separated := fun hij => sub_lt_sub_left (sep hij) _
  left i := by
    rw [neg_mul]
    exact neg_lt_neg ((bound 42 (by decide)).trans_lt (B i).pos)
  right i := by
    rw [neg_mul]
    exact (bound 42 (by decide)).trans_lt (lt_neg.mp (B i).neg)
  slope i _ hi := (B i).relabel W hi

#print axioms windows
end
end PeakEarly

