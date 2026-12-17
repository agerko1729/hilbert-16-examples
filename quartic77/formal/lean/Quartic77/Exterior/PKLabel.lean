import Quartic77.Exterior.PKArc
import Quartic77.Exterior.PKAnchor
import Quartic77.Exterior.PeakWindow
import Quartic75.LateSlope
/- Adapted from Quartic75.Exterior PKBracket, PKSecant, PKLabel, PKCurvature. -/

/-! # Sign and width certificate for one logarithmic turn interval -/

namespace Peak77
open Set Filter
open scoped Topology
theorem Nominal.smooth {j : Bool} {h : ℝ} (hh : h ∈ Scalar.launch j) :
    ContDiffAt ℝ 1 (Nominal.test j) h := by
  apply (Scalar.nominal_smooth (bounds j) hh).congr_of_eventuallyEq
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh)
    (fun _ hx => (Nominal.period (Scalar.launch_subset hx)).symm)

end Peak77

namespace PK77
noncomputable section
open Set Quartic77.Fixed
set_option autoImplicit false

def widthMax : Fin 4 → ℝ := ![4/10^67,4/10^68,4/10^72,4/10^104]
def margin : Fin 4 → ℝ := ![1/10^82,1/10^92,1/10^106,1/10^171]

structure Bracket (j : Bool) where
  lo : ℝ
  hi : ℝ
  sign : ℝ
  tier : Fin 4
  abs_sign : |sign| = 1
  ordered : lo < hi
  good : ∀ l ∈ Icc lo hi, Good l
  mem_lo : h lo ∈ Peak77.Scalar.launch j
  mem_hi : h hi ∈ Peak77.Scalar.launch j
  width : hi-lo ≤ widthMax tier
  neg : sign*N j lo < -margin tier
  pos : margin tier < sign*N j hi

theorem Bracket.good_lo {j : Bool} (B : Bracket j) : Good B.lo := B.good _ ⟨le_rfl,B.ordered.le⟩
theorem Bracket.good_hi {j : Bool} (B : Bracket j) : Good B.hi := B.good _ ⟨B.ordered.le,le_rfl⟩

theorem Bracket.mem {j : Bool} (B : Bracket j) {l : ℝ} (hl : l ∈ Icc B.lo B.hi) :
    h l ∈ Peak77.Scalar.launch j := by
  have he := (B.good l hl).scale
  exact ⟨B.mem_hi.1.trans_le (h_anti.antitoneOn he B.good_hi.scale hl.2),
    (h_anti.antitoneOn B.good_lo.scale he hl.1).trans_lt B.mem_lo.2⟩

end
end PK77

/-!
# Secant bounds for the rescaled test

An interior zero and a curvature bound control the size of the
test relative to its own derivative. This gives a lower bound for
the difference between the derivative and the value, the quantity
needed when removing the exponential normalization.
-/

namespace PK77.Bracket
noncomputable section
open Set
set_option autoImplicit false
variable {j : Bool} (B : Bracket j)

private def rate : Fin 4 → ℝ := ![1/(4*10^15),1/(4*10^24),1/(4*10^34),1/(4*10^67)]

private theorem numbers (i : Fin 4) :
    1/(4*10^67) ≤ rate i ∧ rate i * widthMax i ≤ margin i ∧
    10^35*widthMax i ≤ rate i ∧ widthMax i ≤ 1/4 ∧ 1/10^171 ≤ margin i := by
  fin_cases i <;> norm_num [rate,widthMax,margin]

theorem margin_min : 1/10^171 ≤ margin B.tier := (numbers B.tier).2.2.2.2

private theorem rate_pos : 0 < rate B.tier := lt_of_lt_of_le (by positivity) (numbers B.tier).1

private theorem distance {x y : ℝ} (hx : x ∈ Icc B.lo B.hi) (hy : y ∈ Icc B.lo B.hi) :
    |x-y| ≤ widthMax B.tier := by
  rw [abs_le]
  constructor <;> linarith only [B.width,hx.1,hx.2,hy.1,hy.2]

private theorem secant (hd : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (N j) x) :
    ∃ c ∈ Icc B.lo B.hi, 2*rate B.tier < |deriv (N j) c| := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope (N j) B.ordered
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
  rw [he,abs_div,abs_of_pos (sub_pos.mpr B.ordered)]
  apply (lt_div_iff₀ (sub_pos.mpr B.ordered)).mpr
  have hh := le_abs_self (B.sign * ((N j) B.hi - (N j) B.lo))
  rw [abs_mul,B.abs_sign,one_mul,mul_sub] at hh
  have hm := (mul_le_mul_of_nonneg_left B.width B.rate_pos.le).trans (numbers B.tier).2.1
  linarith only [hm,hh,B.pos,B.neg]

theorem net_slope (hd : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (N j) x)
    (hd₂ : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (deriv (N j)) x)
    (hc : ∀ x ∈ Icc B.lo B.hi, |deriv (deriv (N j)) x| ≤ 10^35)
    {x : ℝ} (hx : x ∈ Icc B.lo B.hi) : 1/10^68 < |deriv (N j) x - (N j) x| := by
  have hm : 0 < margin B.tier := lt_of_lt_of_le (by positivity) B.margin_min
  obtain ⟨y,hy,he⟩ := Quartic75.Exterior.exists_zero B.ordered
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (B.neg.trans (neg_neg_of_pos hm)) (hm.trans B.pos)
  have hy' := Ioo_subset_Icc_self hy
  have H (t : ℝ) (ht : t ∈ Icc B.lo B.hi) :
      |deriv (N j) t| ≤ |deriv (N j) x| + rate B.tier := by
    have hk := Convex.norm_image_sub_le_of_norm_deriv_le hd₂
      (show ∀ u ∈ Icc B.lo B.hi, ‖deriv (deriv (N j)) u‖ ≤ 10^35 from hc)
      (convex_Icc _ _) hx ht
    simp only [Real.norm_eq_abs] at hk
    have hh := B.distance ht hx
    linarith only [abs_sub_abs_le_abs_sub (deriv (N j) t) (deriv (N j) x),hk,hh,(numbers B.tier).2.2.1]
  obtain ⟨t,ht,hd'⟩ := B.secant hd
  have hsmall : rate B.tier < |deriv (N j) x| := by linarith only [H t ht,hd']
  have hN := Convex.norm_image_sub_le_of_norm_deriv_le hd
    (show ∀ t ∈ Icc B.lo B.hi, ‖deriv (N j) t‖ ≤ |deriv (N j) x| + rate B.tier from H)
    (convex_Icc _ _) hy' hx
  simp only [Real.norm_eq_abs,he,sub_zero] at hN
  have hb := mul_le_mul_of_nonneg_left ((B.distance hx hy').trans (numbers B.tier).2.2.2.1)
    (add_nonneg (abs_nonneg (deriv (N j) x)) B.rate_pos.le)
  linarith only [hN,hsmall,hb,(numbers B.tier).1,abs_sub_abs_le_abs_sub (deriv (N j) x) ((N j) x)]


end
end PK77.Bracket

/-! # Transport of peak brackets from logarithmic turn to deficit -/
namespace PK77
open Set Quartic77.Fixed
open Peak77.Nominal (test)
noncomputable section
set_option autoImplicit false

def Curvature : Prop := ∀ (j : Bool) (l : ℝ), Good l →
  DifferentiableAt ℝ (deriv (N j)) l ∧ |deriv (deriv (N j)) l| ≤ 10^35

variable {j : Bool} {l : ℝ}

theorem Good.n_der (hl : Good l) (hh : h l ∈ Peak77.Scalar.launch j) :
    HasDerivAt (N j) (N j l + tau l * (deriv (test j) (h l) * deriv h l)) l :=
  (Real.hasDerivAt_exp l).mul
    ((Peak77.Nominal.smooth hh).differentiableAt_one.hasDerivAt.comp l
      (h_der (b_pos_of_scale hl.scale)).differentiableAt.hasDerivAt)

theorem Good.net_le (hl : Good l) (hh : h l ∈ Peak77.Scalar.launch j) :
    |deriv (N j) l - N j l| ≤ |deriv (test j) (h l)| := by
  rw [(hl.n_der hh).deriv,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (tau_pos l)]
  have hs : tau l ≤ 1 := by linarith only [hl.scale]
  exact (mul_le_of_le_one_left (by positivity) hs).trans
    (mul_le_of_le_one_right (abs_nonneg _) hl.h_slope)

private theorem bound (n : ℕ) (hn : n ≤ 50000) : 1/Peak77.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Peak77.G_ge n hn)

namespace Bracket
variable (B : Bracket j)

private theorem unweight {s : ℝ} (hl : Good l) (hs : margin B.tier < s*N j l) :
    1/Peak77.G < s*test j (h l) := by
  have hr : tau l ≤ 1 := by linarith only [hl.scale]
  rw [N,mul_left_comm] at hs
  have he : 0 < tau l*(s*test j (h l)) :=
    (lt_of_lt_of_le (by positivity) B.margin_min).trans hs
  have hp : 0 ≤ s*test j (h l) := (pos_of_mul_pos_right he (tau_pos l).le).le
  exact ((bound 171 (by decide)).trans B.margin_min).trans_lt
    (hs.trans_le (mul_le_of_le_one_left hp hr))

theorem left : (-B.sign)*test j (h B.hi) < -(1/Peak77.G) := by
  rw [neg_mul]
  exact neg_lt_neg (B.unweight B.good_hi B.pos)

theorem right : 1/Peak77.G < (-B.sign)*test j (h B.lo) := by
  apply B.unweight B.good_lo
  rw [neg_mul]
  linarith only [B.neg]

theorem slope_h (W : Curvature) {t : ℝ} (ht : t ∈ Icc (h B.hi) (h B.lo)) :
    1/Peak77.G < |deriv (test j) t| := by
  have hc : ContinuousOn h (Icc B.lo B.hi) := fun s hs =>
    (h_der (b_pos_of_scale (B.good _ hs).scale)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc' B.ordered.le hc ht
  have hN := B.net_slope (fun l hl => ((B.good _ hl).n_der (B.mem hl)).differentiableAt)
    (fun l hl => (W j l (B.good l hl)).1) (fun l hl => (W j l (B.good l hl)).2) hs
  exact (bound 68 (by decide)).trans_lt (hN.trans_le ((B.good _ hs).net_le (B.mem hs)))

end Bracket

def windows (W : Curvature) {n : ℕ} (b : Fin n → Bracket j)
    (hs : ∀ {i k}, i < k → (b k).hi < (b i).lo) : Peak77.WindowData j n where
  lo i := h (b i).hi
  hi i := h (b i).lo
  sign i := -(b i).sign
  abs_sign i := by rw [abs_neg,(b i).abs_sign]
  windows i := ⟨(b i).mem_hi.1,h_anti (b i).good_lo.scale (b i).good_hi.scale (b i).ordered,(b i).mem_lo.2⟩
  separated := fun {i k} hik => h_anti (b k).good_hi.scale (b i).good_lo.scale (hs hik)
  left i := (b i).left
  right i := (b i).right
  slope i _ hi := (b i).slope_h W hi


end
end PK77

/-! # Curvature of the sum of the wall and two arc terms -/
namespace PK77
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

def Controlled (f : ℝ → ℝ) : Prop := ∀ l, Good l →
  DifferentiableAt ℝ f l ∧ DifferentiableAt ℝ (deriv f) l ∧ |deriv (deriv f) l| ≤ 10^34

private theorem add_bound {f g u : ℝ → ℝ} (hg : Controlled g) (hu : Controlled u)
    (he : ∀ l, Good l → f l = g l + u l) {l : ℝ} (ht : Good l) :
    DifferentiableAt ℝ (deriv f) l ∧ |deriv (deriv f) l| ≤ 10^35 := by
  have hp (x : ℝ) (hx : Good x) : deriv f x = deriv g x + deriv u x := by
    have hi : f =ᶠ[𝓝 x] (fun y => g y + u y) := hx.eventually.mono (fun y hy => he y hy)
    exact (((hg x hx).1.hasDerivAt.add (hu x hx).1.hasDerivAt).congr_of_eventuallyEq hi).deriv
  have hi : deriv f =ᶠ[𝓝 l] (fun y => deriv g y + deriv u y) :=
    ht.eventually.mono (fun y hy => hp y hy)
  have hd := (((hg l ht).2.1.hasDerivAt.add (hu l ht).2.1.hasDerivAt).congr_of_eventuallyEq hi)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact ((abs_add_le _ _).trans (add_le_add (hg l ht).2.2 (hu l ht).2.2)).trans (by norm_num)

private theorem zero_bound : Controlled (fun _ => 0) := by
  intro l _
  rw [show deriv (fun _ : ℝ => (0:ℝ)) = (fun _ => 0) by funext t; exact deriv_const _ _]
  exact ⟨differentiableAt_const _,differentiableAt_const _,by simp⟩

theorem curvature_of_control (wall_ok : Controlled wall) (arc_ok : ∀ j, Controlled (arc j)) :
    Curvature := by
  intro j l ht
  cases j
  · exact add_bound (arc_ok false) wall_ok (fun _ h => N_eq false h) ht
  · exact add_bound (arc_ok true) zero_bound (fun _ h => N_eq true h) ht


end
end PK77
namespace PK77
open Set
noncomputable section

theorem curvature : Curvature := curvature_of_control
    (fun _ ht => ⟨ht.wall_der,ht.wall_der2,ht.wall_bound⟩)
    (fun j _ ht => ⟨ht.arc_der j,ht.arc_der2 j,ht.arc_bound j⟩)

theorem span {l a r s t u d x : ℝ} {tier : Fin 4}
    (P : Anchor l a r s t u d) (hw : x-l ≤ widthMax tier) : ∀ k ∈ Icc l x, Good k := by
  intro k hk
  apply P.window
  have hb : widthMax tier ≤ 1/10^65 := by fin_cases tier <;> norm_num [widthMax]
  rw [abs_of_nonpos (sub_nonpos.mpr hk.1)]
  linarith only [hw,hk.2,hb]

end
end PK77
