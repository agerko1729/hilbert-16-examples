import Quartic77.Early.Probes
import Quartic77.Early.Body
import Quartic77.Early.Wall
import Quartic77.Early.Crest
import Quartic77.Exterior.PKLabel

/- Adapted from Quartic75.Exterior PELabel, PEVariation. -/


/-! # Transfer of three earlier peak secants to the angular displacement -/
namespace Early77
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
  low : -30155/10000 < lo
  high : hi < -2370/10000
  width : hi-lo ≤ 1/10^38
  neg : sign*test lo < -(1/10^42)
  pos : 1/10^42 < sign*test hi

private theorem bound (n : ℕ) (hn : n ≤ 50000) : 1/Peak77.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Peak77.G_ge n hn)

namespace Bracket
variable (B : Bracket) {x : ℝ}

theorem range (hx : x ∈ Icc B.lo B.hi) : -30155/10000 < x ∧ x < -2370/10000 :=
  ⟨B.low.trans_le hx.1,hx.2.trans_lt B.high⟩

theorem rate (hx : x ∈ Icc B.lo B.hi) :
    HasDerivAt test (deriv (Peak77.Nominal.test false) (h x) * (-1)) x :=
  (Peak77.Nominal.smooth (Cert.launch (B.range hx)).1).differentiableAt_one.hasDerivAt.comp
    x ((hasDerivAt_id' x).const_sub Peak77.F0)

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
    1/Peak77.G < |deriv (Peak77.Nominal.test false) x| := by
  have he : Peak77.F0-x ∈ Icc B.lo B.hi := by
    unfold h at hx
    constructor <;> linarith only [hx.1,hx.2]
  have hs := B.slope W he
  rw [(B.rate he).deriv,h,sub_sub_cancel,mul_neg_one,abs_neg] at hs
  exact (bound 4 (by decide)).trans_lt hs

end Bracket

def windows (W : Oscillation) {n : ℕ} (B : Fin n → Bracket)
    (sep : ∀ {i j}, i < j → (B j).hi < (B i).lo) : Peak77.WindowData false n where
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

end
end Early77


/-! # Variation of the test derivative on each short interval -/
namespace Early77
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {x y : ℝ}

private theorem near (ht : Window x) :
    |deriv test x - (deriv body x + deriv approxWall x)| ≤ 1/10^7 := by
  have hh : test =ᶠ[𝓝 x] (fun t => body t + wall t + shift t + crest t + Low77.ref t) :=
    ht.good.eventually.mono (fun _ hu => hu.test_eq)
  have hd := ((((ht.body_diff.hasDerivAt.add ht.wall_diff.hasDerivAt).add ht.shift_diff.hasDerivAt).add
    ht.good.crest_der.hasDerivAt).add (ref_der x).differentiableAt.hasDerivAt).congr_of_eventuallyEq hh
  rw [hd.deriv,abs_le]
  have h1 := abs_le.mp ht.wall_der_err
  have h2 := abs_le.mp ht.good.crest_slope
  have h3 := abs_le.mp ht.ref_slope
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

private theorem variation {g : ℝ → ℝ}
    (hd : ∀ {x}, Window x → DifferentiableAt ℝ g x) (hc : ∀ {x}, Window x → |deriv g x| ≤ 10^32)
    (hx : Window x) (hy : Window y) (he : |x-y| ≤ 1/10^38) : |g x-g y| ≤ 1/10^6 := by
  have h {t} (ht : t ∈ uIcc x y) : Window t := by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h] at ht
      exact ⟨hx.1.trans (Real.exp_le_exp.mpr ht.1),(Real.exp_le_exp.mpr ht.2).trans hy.2⟩
    · rw [uIcc_of_ge h] at ht
      exact ⟨hy.1.trans (Real.exp_le_exp.mpr ht.1),(Real.exp_le_exp.mpr ht.2).trans hx.2⟩
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => hd (h ht))
    (show ∀ t ∈ uIcc x y, ‖deriv g t‖ ≤ 10^32 from fun t ht => hc (h ht))
    (convex_Icc _ _) right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  linarith only [he,hh]

theorem oscillation : Oscillation := by
  intro x y hx hy he
  have h1 := abs_le.mp (variation Window.body_der_diff Window.body_bound hx hy he)
  have h2 := abs_le.mp (variation Window.approxWall_der_diff Window.approxWall_bound hx hy he)
  have h3 := abs_le.mp (near hx)
  have h4 := abs_le.mp (near hy)
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

end
end Early77

/-! # Three disjoint lower peak windows -/
namespace Early77.Cert
noncomputable section
set_option autoImplicit false

structure Margins : Prop where
  a0 : test P00.F0 < -1 / 10^42
  a1 : 1 / 10^42 < test P01.F0
  b0 : 1 / 10^42 < test P10.F0
  b1 : test P11.F0 < -1 / 10^42
  c0 : test P20.F0 < -1 / 10^42
  c1 : 1 / 10^42 < test P21.F0

namespace Margins
variable (V : Margins)

def interval0 : Bracket where
  lo := P00.F0
  hi := P01.F0
  sign := 1
  abs_sign := by norm_num
  order := Pair0.order
  low := P00.probe.range.1
  high := P01.probe.range.2
  width := Pair0.width
  neg := by linarith only [V.a0]
  pos := by linarith only [V.a1]

def interval1 : Bracket where
  lo := P10.F0
  hi := P11.F0
  sign := -1
  abs_sign := by norm_num
  order := Pair1.order
  low := P10.probe.range.1
  high := P11.probe.range.2
  width := Pair1.width
  neg := by linarith only [V.b0]
  pos := by linarith only [V.b1]

def interval2 : Bracket where
  lo := P20.F0
  hi := P21.F0
  sign := 1
  abs_sign := by norm_num
  order := Pair2.order
  low := P20.probe.range.1
  high := P21.probe.range.2
  width := Pair2.width
  neg := by linarith only [V.c0]
  pos := by linarith only [V.c1]

/-- Angular deficit decreases with the logarithmic height. -/
def probes : Fin 3 → Bracket := ![V.interval2, V.interval1, V.interval0]

theorem separated {i j : Fin 3} (o : i < j) : (V.probes j).hi < (V.probes i).lo := by
  fin_cases i <;> fin_cases j <;> norm_num at o
  · exact separated12
  · exact (separated01.trans Pair1.order).trans separated12
  · exact separated01

def data : Peak77.WindowData false 3 := windows oscillation V.probes (fun o => V.separated o)

theorem lo (i : Fin 3) : 1/10 < V.data.lo i := by
  change 1/10 < h (V.probes i).hi
  have hx := Cert.launch ((V.probes i).range ⟨(V.probes i).order.le,le_rfl⟩)
  linarith only [hx.2]

end Margins
end
end Early77.Cert
