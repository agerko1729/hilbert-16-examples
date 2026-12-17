import Quartic77.Exterior.PKWall
/- Adapted from Quartic75.Exterior PKAnchorHeight, PKAnchorBox, PKAnchorTurn, PKAnchorWall, PKAnchor. -/

/-!
# Height errors for a peak probe and nearby levels

The relative conic residual controls the logarithmic error even
at a contact extremely close to the ellipse. A common error bound
also allows the target level to vary around the probe.
-/
namespace PK77.Anchor
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol

structure Near (l v tol C : ℝ) : Prop where
  tol : tol ≤ C
  small : C ≤ 1/10^65
  dist : |l-v| ≤ C

theorem here (p : P) : Near l l tol tol :=
  ⟨le_rfl, by linarith only [p.tol_le],by simpa using p.tol_pos.le⟩

theorem near_pos (p : P) (n : Near l v tol C) : 0 < C := p.tol_pos.trans_le n.tol

private theorem log_lip {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2*|x-y| := by
  have aux {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
      Real.log x - Real.log y ≤ 2*|x-y| := by
    have hp : 0 < x := by linarith only [hx]
    have hq : 0 < y := by linarith only [hy]
    rw [← Real.log_div hp.ne' hq.ne']
    calc
      _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/(1/2) := div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hy
      _ = _ := by ring
  have ha := aux hy hx
  rw [abs_sub_comm y x] at ha
  exact abs_le.mpr ⟨by linarith only [ha], aux hx hy⟩

private theorem small_div (x : ℝ) : |x/Chart.m| ≤ |x|/100 := by
  rw [abs_div,abs_of_pos Chart.m_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith only [Chart.m_bounds.1])

theorem tau_dist (p : P) (n : Near l v tol C) : |tau v - tau l| ≤ C/10 := by
  have he : tau v - tau l = (Real.exp (v-l)-1)*tau l := by
    change Real.exp v - Real.exp l = _ * Real.exp l
    rw [Real.exp_sub]
    field_simp
  rw [he,abs_mul,abs_of_pos (tau_pos l)]
  have hv : |v-l| ≤ C := by rw [abs_sub_comm]; exact n.dist
  have hh := Real.abs_exp_sub_one_le (show |v-l| ≤ 1 by linarith only [hv,n.small])
  have hs : |Real.exp (v-l)-1| ≤ 2*C := by linarith only [hh,hv]
  linarith only [mul_le_mul hs p.scale.2.le (tau_pos l).le
    (mul_nonneg (by norm_num) (p.near_pos n).le),p.near_pos n]

theorem b_dist (p : P) (n : Near l v tol C) : |b l-b v| ≤ C/10 := by
  have hq : 1 ≤ q := by change 1 ≤ (Data.q:ℝ); linarith only [Chart.q_bounds.1]
  rw [show b l-b v = (tau v-tau l)/q by unfold b; ring,abs_div,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hq)]
  exact (div_le_self (abs_nonneg _) hq).trans (p.tau_dist n)

theorem scale_at (p : P) (n : Near l v tol C) : tau v < 7/10000 := by
  linarith only [p.scale.2,le_of_abs_le (p.tau_dist n),n.small]

theorem turn_at (p : P) (n : Near l v tol C) : 9046/10000 < b v ∧ b v < 905/1000 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (p.b_dist n)
  constructor <;> linarith only [hl,hu,p.turn.1,p.turn.2,n.small]

theorem F_dist (p : P) (n : Near l v tol C) : |F l-F v| ≤ C/2 := by
  have h := log_lip (show 1/2 ≤ b l by linarith only [p.turn.1])
    (show 1/2 ≤ b v by linarith only [(p.turn_at n).1])
  rw [show F l-F v = Real.log (b l)-Real.log (b v)+(l-v)/Chart.m by unfold F; ring]
  exact (abs_add_le _ _).trans (by linarith only [h,small_div (l-v),p.b_dist n,n.dist,p.near_pos n])

private theorem height_error (p : P) (n : Near l v tol C)
    {s z k : ℝ} (hs : s ∈ Icc 0 1) (hk : 0 < k)
    (hQ : |z - zz (b l) a0 s| ≤ tol) (hK : |k*JJ (b l) a0 s - tau l| ≤ tau l*tol) :
    |Real.log z + Real.log k / Chart.m - F v| ≤ 3*C := by
  have hz : 8/10 ≤ zz (b l) a0 s := le_trans (by linarith only [p.low.1])
    (zz_mem (by linarith only [p.low.2,p.turn.1]) hs).1
  have hq : 1/2 ≤ z := by linarith only [hz,(abs_le.mp hQ).1,p.tol_le]
  let c := k*JJ (b l) a0 s / tau l
  have hc : |c-1| ≤ tol := by
    have ht := tau_pos l
    rw [show c-1 = (k*JJ (b l) a0 s-tau l)/tau l by unfold c; field_simp,
      abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm tol]
    exact hK
  have hc' : 1/2 ≤ c := by linarith only [(abs_le.mp hc).1,p.tol_le]
  have h₁ := log_lip hq (show 1/2 ≤ zz (b l) a0 s by linarith only [hz])
  have h₂ := log_lip hc' (by norm_num : (1/2:ℝ) ≤ 1)
  rw [Real.log_one,sub_zero] at h₂
  have he : Real.log z + Real.log k / Chart.m - F l =
      Real.log z - Real.log (zz (b l) a0 s) + Real.log c / Chart.m := by
    rw [F,show c=k*JJ (b l) a0 s/tau l from rfl,
      Real.log_div (mul_ne_zero hk.ne' (JJ_pos _ _ _).ne') (tau_pos l).ne',
      Real.log_mul hk.ne' (JJ_pos _ _ _).ne',JJ,show tau l=Real.exp l from rfl,
      Real.log_exp,Real.log_exp]
    have hm := Chart.m_pos.ne'
    field_simp
    ring
  refine (abs_sub_le _ (F l) _).trans ?_
  rw [he]
  have hr := abs_add_le (Real.log z-Real.log (zz (b l) a0 s)) (Real.log c/Chart.m)
  linarith only [hr,h₁,h₂,small_div (Real.log c),hQ,hc,n.tol,p.F_dist n,p.near_pos n]

theorem low_height (p : P) (n : Near l v tol C) : |Move.base a0-F v| ≤ 3*C :=
  p.height_error n (s:=1) (by norm_num) (by unfold Move.gap; linarith only [p.kleft.1])
    (by rw [zz_one,sub_self,abs_zero]; exact p.tol_pos.le) p.aj

private theorem wall_height (p : P) (n : Near l v tol C) {s x : ℝ}
    (hs : s ∈ Icc 0 1) (hk : K x < 0) (hQ : |Q x-zz (b l) a0 s| ≤ tol)
    (hK : |K x*JJ (b l) a0 s + tau l| ≤ tau l*tol) :
    |Quartic77.Fixed.Dyadic.Contact.height x-F v| ≤ 3*C := by
  change |Real.log (Q x)+Real.log (K x)/Chart.m-F v| ≤ _
  rw [← Real.log_neg_eq_log (K x)]
  apply p.height_error n hs (neg_pos.mpr hk) hQ
  rw [show -K x*JJ (b l) a0 s - tau l = -(K x*JJ (b l) a0 s+tau l) by ring,abs_neg]
  exact hK

theorem left_height (p : P) (n : Near l v tol C) : |Quartic77.Fixed.Dyadic.Contact.height l0-F v| ≤ 3*C :=
  p.wall_height n ⟨by linarith only [p.upper.1],by linarith only [p.upper.2]⟩
    (by linarith only [p.lk.2]) p.lq p.lj

theorem right_height (p : P) (n : Near l v tol C) : |Quartic77.Fixed.Dyadic.Contact.height r0-F v| ≤ 3*C :=
  p.wall_height n ⟨by linarith only [p.lower.1],by linarith only [p.lower.2]⟩
    (by linarith only [p.rk.2]) p.rq p.rj

end
end PK77.Anchor

/-! # Local inverse estimates in a closed interval -/
namespace PK77.Anchor
open Quartic77.Fixed Set Quartic77.Fixed.Dyadic
open Late77 (Q' K')
open Late77.Wall (bm ba qd kd qd2 kd2)
noncomputable section
set_option autoImplicit false
variable {s t B : ℝ}

def box (t B : ℝ) := Icc (t-B) (t+B)

theorem box_dist (ht : s ∈ box t B) : |t-s| ≤ B :=
  abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩

theorem box_mem (h : 0 ≤ B) (t : ℝ) : t ∈ box t B :=
  ⟨by linarith only [h], by linarith only [h]⟩

theorem bracket {f : ℝ → ℝ} {y m : ℝ} (h : 0 ≤ B) (he : |f t-y| ≤ m*B)
    (hf : ∀ z ∈ box t B, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ box t B, m ≤ deriv f z) :
    ∃ z ∈ box t B, f z = y := by
  have hm := box_mem h t
  have hh : t-B ≤ t+B := hm.1.trans hm.2
  have hc : ContinuousOn f (box t B) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hi : DifferentiableOn ℝ f (interior (box t B)) :=
    fun z hz => (hf z (interior_subset hz)).differentiableWithinAt
  have hv := (convex_Icc (t-B) (t+B)).mul_sub_le_image_sub_of_le_deriv
    hc hi (fun z hz => hd z (interior_subset hz))
  have hl := hv _ (left_mem_Icc.mpr hh) _ hm hm.1
  have hr := hv _ hm _ (right_mem_Icc.mpr hh) hm.2
  have hH : y ∈ Icc (f (t-B)) (f (t+B)) :=
    ⟨by linarith only [hl,(abs_le.mp he).2], by linarith only [hr,(abs_le.mp he).1]⟩
  exact intermediate_value_Icc hh hc hH

theorem bracket_down {f : ℝ → ℝ} {y m : ℝ} (h : 0 ≤ B) (he : |f t-y| ≤ m*B)
    (hf : ∀ z ∈ box t B, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ box t B, deriv f z ≤ -m) :
    ∃ z ∈ box t B, f z = y := by
  have hh : |(-f) t - (-y)| ≤ m*B := by rw [Pi.neg_apply,neg_sub_neg,abs_sub_comm]; exact he
  have hs (z : ℝ) (hz : z ∈ box t B) : m ≤ deriv (-f) z := by
    rw [((hf z hz).hasDerivAt.neg).deriv]
    linarith only [hd z hz]
  obtain ⟨z,hz,he⟩ := bracket h hh (fun z hz => (hf z hz).neg) hs
  exact ⟨z,hz,neg_inj.mp he⟩

def wallBox := Icc (-25/100:ℝ) 0

theorem Q_bounds (ht : t ∈ wallBox) : 8/10 ≤ Q t ∧ Q t ≤ 1 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [ht.1,ht.2,Chart.d_bounds.1,Chart.d_bounds.2]

theorem Q_dist (hs : s ∈ wallBox) (ht : t ∈ wallBox) : |Q s-Q t| ≤ |s-t| := by
  have he : Q s-Q t = (s-t)*(-s-t) := by simp only [Q,Contact.Q,Chart.Q_formula]; ring
  rw [he,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [hs.2,ht.2],by linarith only [hs.1,ht.1]⟩

private theorem ka : |Contact.a| ≤ 3 := by
  rw [abs_of_pos Contact.a_pos]
  linarith only [Low77.a_range.2]

private theorem kp (ht : t ∈ wallBox) : |K' t| ≤ 6 := by
  unfold K'
  have hb : |Contact.b| ≤ 3/2 :=
    abs_le.mpr ⟨by linarith only [Low77.b_range.1],by linarith only [Low77.b_range.2]⟩
  have hx : |t| ≤ 1/2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  exact (bm (show |(2:ℝ)| ≤ 2 by norm_num) (Late77.Wall.bs hb (bm ka hx))).trans (by norm_num)

theorem K_dist (hs : s ∈ wallBox) (ht : t ∈ wallBox) : |K s-K t| ≤ 6*|s-t| := by
  have hh (z : ℝ) (hz : z ∈ wallBox) : ‖deriv K z‖ ≤ 6 := by
    change |deriv Late77.K z| ≤ _
    rw [(kd z).deriv]
    exact kp hz
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (kd z).differentiableAt)
    hh (convex_Icc _ _) ht hs

private theorem dd (u : ℝ) : HasDerivAt den
    (Q' u*K' u+Q u*(-2*Contact.a) + Chart.m*(K' u*Q' u+K u*(-2))) u := by
  apply (((qd u).mul (kd2 u)).add (((kd u).const_mul Chart.m).mul (qd2 u))).congr_deriv
  change Q' u*K' u+Q u*(-2*Contact.a)+(Chart.m*K' u*Q' u+Chart.m*K u*(-2)) = _
  ring

theorem den_dist (hs : s ∈ wallBox) (ht : t ∈ wallBox) : |den s-den t| ≤ 10^5*|s-t| := by
  have hh (u : ℝ) (hu : u ∈ wallBox) : ‖deriv den u‖ ≤ 10^5 := by
    have hq : |Q u| ≤ 1 := abs_le.mpr ⟨by linarith only [(Q_bounds hu).1],(Q_bounds hu).2⟩
    have hd := K_dist hu (by norm_num [wallBox] : (0:ℝ) ∈ wallBox)
    rw [sub_zero,abs_of_nonpos hu.2] at hd
    have h0 : 0 < K 0 := by
      have h := Low77.K_split 0
      change K 0 = _ at h
      rw [h]
      exact mul_pos (mul_pos Contact.a_pos (by linarith only [Low77.ep_left.2])) (by linarith only [Low77.ep_right.1])
    have hk : |K u| ≤ 4 :=
      abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1,hu.1,h0], by
        unfold K Contact.K Chart.K Aux.K
        have hp : 0 ≤ (Data.p:ℝ) := by linarith only [Chart.p_bounds.1]
        have hq' : 0 ≤ (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
        linarith only [mul_nonneg hp (sq_nonneg (Aux.U u (-(Data.d:ℝ)))),
          mul_nonneg hq' (sq_nonneg (Aux.W u (-(Data.d:ℝ))))]⟩
    have hQ : |Q' u| ≤ 1 := by unfold Q'; rw [abs_le]; constructor <;> linarith only [hu.1,hu.2]
    have hK := kp hu
    have hb : |(-2:ℝ)| ≤ 2 := by norm_num
    have hm : |Chart.m| ≤ 2790 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
    rw [Real.norm_eq_abs,(dd u).deriv]
    exact (ba (ba (bm hQ hK) (bm hq (bm hb ka)))
      (bm hm (ba (bm hK hQ) (bm hk hb)))).trans (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (dd u).differentiableAt)
    hh (convex_Icc _ _) ht hs

end
end PK77.Anchor

/-! # Recovering the two turns of the negative level -/
namespace PK77.Anchor
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C s : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol

theorem low_box (p : P) (n : Near l v tol C) (hs : s ∈ box a0 (10*C)) :
    (82/100 < s ∧ s < 90385/100000) ∧ (9/1000 < Move.gap s ∧ Move.gap s < 13/10) := by
  have hq : |q| ≤ 13 := by rw [abs_of_pos Peak77.Coords.q_pos]; change (Data.q:ℝ) ≤ 13; linarith only [Chart.q_bounds.2]
  have hd : |Move.gap s-Move.gap a0| ≤ 13*(10*C) := by
    rw [show Move.gap s-Move.gap a0 = q*(a0-s) by unfold Move.gap; ring]
    exact Late77.Wall.bm hq (box_dist hs)
  change |Move.gap s - (q*(1-a0)-1)| ≤ _ at hd
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor
  · constructor <;> linarith only [hs.1,hs.2,p.low.1,p.low.2,n.small]
  · constructor <;> linarith only [hl,hu,p.kleft.1,p.kleft.2,n.small]

private theorem low_slope (hs : 0 < s) (hu : s ≤ 1) (hk : 9/1000 < Move.gap s) :
    3/10 ≤ deriv Move.base s := by
  have ht : 0 < Move.gap s := by linarith only [hk]
  have hd := mul_pos Chart.m_pos ht
  have hb := mul_le_mul Chart.m_bounds.1.le hk.le (by norm_num) Chart.m_pos.le
  have hq := mul_le_of_le_one_right Peak77.Coords.q_pos.le hu
  have hh := mul_le_of_le_one_right hd.le hu
  rw [(Move.base_der hs ht).deriv,le_div_iff₀ (mul_pos hd hs),Move.det]
  have hhq : q ≤ 13 := by change (Data.q:ℝ) ≤ 13; linarith only [Chart.q_bounds.2]
  change q*s ≤ q at hq
  linarith only [hh,hb,hq,hhq]

private theorem gap_eq (hk : 0 < Move.gap s) (he : Move.base s = F v) :
    Move.gap s = Peak77.Nominal.kAt (F v) s := by
  rw [Peak77.Nominal.kAt,← he,Move.base,add_sub_cancel_left,
    mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log hk]

theorem turns_at (p : P) (n : Near l v tol C) :
    Peak77.Nominal.Turns (F v) (a v) (b v) ∧ a v ∈ box a0 (10*C) := by
  have hf (t : ℝ) (ht : t ∈ box a0 (10*C)) : DifferentiableAt ℝ Move.base t := by
    obtain ⟨ht,hk⟩ := p.low_box n ht
    exact (Move.base_der (by linarith only [ht.1]) (by linarith only [hk.1])).differentiableAt
  have hd (t : ℝ) (ht : t ∈ box a0 (10*C)) : 3/10 ≤ deriv Move.base t := by
    obtain ⟨ht,hk⟩ := p.low_box n ht
    exact low_slope (by linarith only [ht.1]) (by linarith only [ht.2]) hk.1
  have he : |Move.base a0-F v| ≤ 3/10*(10*C) := by linarith only [p.low_height n]
  obtain ⟨t,ht,ht'⟩ := bracket (by linarith only [p.near_pos n]) he hf hd
  obtain ⟨ha,hk⟩ := p.low_box n ht
  have hb : q*(1-b v)-1 = Peak77.Nominal.kAt (F v) (b v) := by
    rw [qb,Peak77.Nominal.kAt,F,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne']
  have hT : Peak77.Nominal.Turns (F v) t (b v) :=
    ⟨by linarith only [ha.1],by linarith only [ha.2,(p.turn_at n).1],
      gap_eq (by linarith only [hk.1]) ht',hb⟩
  have ht₀ : a v = t := congrArg Prod.fst hT.eq
  rw [ht₀]
  exact ⟨hT,ht⟩

theorem a_close (p : P) : |a0-a l| ≤ 10*tol := box_dist (p.turns_at p.here).2

end
end PK77.Anchor

/-! # Recovering the wall contacts without dividing the error by K -/
namespace PK77.Anchor
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C s : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol
local notation "f" => Quartic77.Fixed.Dyadic.Contact.height

theorem left_box (p : P) (n : Near l v tol C) (hs : s ∈ box l0 (10^4*C)) :
    (-25/100 < s ∧ s < -1248/10000) ∧ s ∈ wallBox ∧
    (-4/10 < K s ∧ K s < 0) ∧ den s < -49/100 := by
  have hb : -25/100 < s ∧ s < -1248/10000 := by
    constructor <;> linarith only [p.left.1,p.left.2,hs.1,hs.2,n.small]
  have ht : s ∈ wallBox := ⟨hb.1.le,by linarith only [hb.2]⟩
  have hu : l0 ∈ wallBox := ⟨by linarith only [p.left.1],by linarith only [p.left.2]⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (K_dist hu ht)
  have hd := (abs_le.mp (den_dist hu ht)).1
  refine ⟨hb,ht,⟨?_,?_⟩,?_⟩ <;>
    linarith only [hl,hr,hd,p.lk.1,p.lk.2,p.dl,box_dist hs,n.small]

theorem right_box (p : P) (n : Near l v tol C) (hs : s ∈ box r0 (10^4*C)) :
    (-1246/10000 < s ∧ s < -123/1000) ∧ s ∈ wallBox ∧
    (-4/10 < K s ∧ K s < 0) ∧ 49/100 < den s := by
  have hb : -1246/10000 < s ∧ s < -123/1000 := by
    constructor <;> linarith only [p.right.1,p.right.2,hs.1,hs.2,n.small]
  have ht : s ∈ wallBox := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hu : r0 ∈ wallBox := ⟨by linarith only [p.right.1],by linarith only [p.right.2]⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (K_dist hu ht)
  have hd := (abs_le.mp (den_dist hu ht)).2
  refine ⟨hb,ht,⟨?_,?_⟩,?_⟩ <;>
    linarith only [hl,hr,hd,p.rk.1,p.rk.2,p.dr,box_dist hs,n.small]

private theorem Q_pos (hs : s ∈ wallBox) : 0 < Q s :=
  lt_of_lt_of_le (by norm_num) (Q_bounds hs).1

private theorem den_bound (hs : s ∈ wallBox) (hk : -4/10 < K s ∧ K s < 0) :
    -1200 ≤ Chart.m*Q s*K s ∧ Chart.m*Q s*K s < 0 := by
  have h := mul_pos Chart.m_pos (Q_pos hs)
  have hb := mul_le_of_le_one_right Chart.m_pos.le (Q_bounds hs).2
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hk.1.le h.le,hb,Chart.m_bounds.2],
    mul_neg_of_pos_of_neg h hk.2⟩

theorem contacts_at (p : P) (n : Near l v tol C) :
    Peak77.Nominal.Contacts (F v) (x false v) (x true v) ∧
      x false v ∈ box l0 (10^4*C) ∧ x true v ∈ box r0 (10^4*C) := by
  have hp : 0 ≤ 10^4*C := mul_nonneg (by norm_num) (p.near_pos n).le
  have left (z : ℝ) (hz : z ∈ box l0 (10^4*C)) :
      DifferentiableAt ℝ f z ∧ 3/10000 ≤ deriv f z := by
    obtain ⟨_,h,hk,hd⟩ := p.left_box n hz
    have he := Move.wall_der (Q_pos h) hk.2
    have hb := den_bound h hk
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,le_div_iff_of_neg hb.2]
    linarith only [hb.1,hd]
  have right (z : ℝ) (hz : z ∈ box r0 (10^4*C)) :
      DifferentiableAt ℝ f z ∧ deriv f z ≤ -(3/10000) := by
    obtain ⟨_,h,hk,hd⟩ := p.right_box n hz
    have he := Move.wall_der (Q_pos h) hk.2
    have hb := den_bound h hk
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,div_le_iff_of_neg hb.2]
    linarith only [hb.1,hd]
  have hL : |f l0-F v| ≤ 3/10000*(10^4*C) := by linarith only [p.left_height n]
  have hR : |f r0-F v| ≤ 3/10000*(10^4*C) := by linarith only [p.right_height n]
  obtain ⟨i,hi,he⟩ := bracket hp hL (fun z hz => (left z hz).1) (fun z hz => (left z hz).2)
  obtain ⟨j,hj,hf⟩ := bracket_down hp hR (fun z hz => (right z hz).1) (fun z hz => (right z hz).2)
  obtain ⟨hl,hil,hik,_⟩ := p.left_box n hi
  obtain ⟨hr,hjl,hjk,_⟩ := p.right_box n hj
  have hc : Peak77.Nominal.Contacts (F v) i j :=
    ⟨by linarith only [hl.2,hr.1],by linarith only [hr.2],⟨Q_pos hil,hik.2⟩,
      ⟨Q_pos hjl,hjk.2⟩,he,hf⟩
  have hi' : x false v = i := congrArg Prod.fst hc.eq
  have hj' : x true v = j := congrArg Prod.snd hc.eq
  rw [hi',hj']
  exact ⟨hc,hi,hj⟩

theorem l_close (p : P) : |l0-x false l| ≤ 10^4*tol := box_dist (p.contacts_at p.here).2.1
theorem r_close (p : P) : |r0-x true l| ≤ 10^4*tol := box_dist (p.contacts_at p.here).2.2

end
end PK77.Anchor

/-! # Certified contacts and arc coordinates throughout a peak window -/
namespace PK77.Anchor
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol

private theorem z_dist (p : P) (n : Near l v tol C) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |zz (b l) a0 s-z v s| ≤ 11*C := by
  have hh := H_mem hs
  have hl : |H s| ≤ 1 := by rw [abs_of_nonneg hh.1]; exact hh.2
  have hr : |1-H s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]; linarith only [hh.1]
  rw [show zz (b l) a0 s-z v s = (b l-b v)*(1-H s) + (a0-a v)*H s by unfold z zz; ring]
  have h := Late77.Wall.ba (Late77.Wall.bm (p.b_dist n) hr)
    (Late77.Wall.bm (box_dist (p.turns_at n).2) hl)
  linarith only [h,p.near_pos n]

private theorem z_slope (p : P) (n : Near l v tol C) {s : ℝ}
    (hs : 2/100 ≤ s ∧ s ≤ 97/100) : deriv (z v) s ≤ -(2/10^6) := by
  have ha : 7/10000 ≤ b v-a v := by
    linarith only [(p.turn_at n).1,(p.low_box n (p.turns_at n).2).1.2]
  have ht : (2/100)*(3/100) ≤ t s :=
    mul_le_mul hs.1 (by linarith only [hs.2]) (by norm_num) (by linarith only [hs.1])
  rw [(z_der v s).deriv]
  linarith only [mul_le_mul ha ht (by norm_num) (by linarith only [ha])]

private theorem mark_at (p : P) (n : Near l v tol C) {i : Bool} {x0 s0 : ℝ}
    (hs : 41/1000 ≤ s0 ∧ s0 ≤ 969/1000) (hx0 : x0 ∈ wallBox) (hx : x i v ∈ wallBox)
    (he : x i v ∈ box x0 (10^4*C)) (hq : |Q x0-zz (b l) a0 s0| ≤ tol) :
    y i v ∈ box s0 (10^10*C) ∧ z v (y i v) = Q (x i v) := by
  have hi : s0 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hd (s : ℝ) (ht : s ∈ box s0 (10^10*C)) : 2/100 ≤ s ∧ s ≤ 97/100 := by
    constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2,n.small]
  have hp : |z v s0-Q (x i v)| ≤ 2/10^6*(10^10*C) := by
    rw [abs_sub_comm]
    have hh := Q_dist hx0 hx
    rw [abs_sub_comm (Q x0)] at hh
    linarith only [abs_sub_le (Q (x i v)) (Q x0) (z v s0),
      abs_sub_le (Q x0) (zz (b l) a0 s0) (z v s0),hh,box_dist he,hq,
      p.z_dist n hi,n.tol,p.near_pos n]
  obtain ⟨s,ht,hr⟩ := bracket_down (mul_nonneg (by norm_num) (p.near_pos n).le) hp
    (fun t _ => (z_der v t).differentiableAt) (fun t ht => p.z_slope n (hd t ht))
  have hmem : s ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [(hd s ht).1],by linarith only [(hd s ht).2]⟩
  have hy : y i v ∈ Icc (0:ℝ) 1 ∧ z v (y i v) = Q (x i v) :=
    Classical.epsilon_spec (p:=fun t => t ∈ Icc (0:ℝ) 1 ∧ z v t = Q (x i v)) ⟨s,hmem,hr⟩
  have he' := (zz_anti (p.turns_at n).1.order).injOn hy.1 hmem (hy.2.trans hr.symm)
  exact ⟨he'.symm ▸ ht,hy.2⟩

theorem left_at (p : P) (n : Near l v tol C) :
    y false v ∈ box sl (10^10*C) ∧ z v (y false v) = Q (x false v) := by
  have hs := (p.contacts_at n).2.1
  have h : l0 ∈ wallBox := ⟨by linarith only [p.left.1],by linarith only [p.left.2]⟩
  exact p.mark_at n ⟨by linarith only [p.upper.1],p.upper.2.le⟩ h (p.left_box n hs).2.1 hs p.lq

theorem right_at (p : P) (n : Near l v tol C) :
    y true v ∈ box sr (10^10*C) ∧ z v (y true v) = Q (x true v) := by
  have hs := (p.contacts_at n).2.2
  have h : r0 ∈ wallBox := ⟨by linarith only [p.right.1],by linarith only [p.right.2]⟩
  exact p.mark_at n ⟨p.lower.1.le,by linarith only [p.lower.2]⟩ h (p.right_box n hs).2.1 hs p.rq

theorem sr_close (p : P) : |sr-y true l| ≤ 10^10*tol := box_dist (p.right_at p.here).1
theorem sl_close (p : P) : |sl-y false l| ≤ 10^10*tol := box_dist (p.left_at p.here).1

theorem close (p : P) :
    |a0-a l| ≤ 10*tol ∧ |l0-x false l| ≤ 10^4*tol ∧ |r0-x true l| ≤ 10^4*tol ∧
      |sr-y true l| ≤ 10^10*tol ∧ |sl-y false l| ≤ 10^10*tol :=
  ⟨p.a_close,p.l_close,p.r_close,p.sr_close,p.sl_close⟩

theorem good_at (p : P) (n : Near l v tol C) : Good v := by
  obtain ⟨hT,ha⟩ := p.turns_at n
  obtain ⟨hC,hl,hr⟩ := p.contacts_at n
  obtain ⟨hlo,hk⟩ := p.low_box n ha
  obtain ⟨hs,_,_,hd⟩ := p.left_box n hl
  obtain ⟨ht,_,_,he⟩ := p.right_box n hr
  obtain ⟨hL,hL'⟩ := p.left_at n
  obtain ⟨hR,hR'⟩ := p.right_at n
  refine ⟨hT,hC,p.scale_at n,p.turn_at n,hlo,hk,hs,ht,by linarith only [hd],
    by linarith only [he],?_,?_,?_,?_⟩
  · linarith only [hR.1,p.lower.1,n.small]
  · linarith only [hR.2,p.lower.2,hL.1,p.upper.1,n.small]
  · linarith only [hL.2,p.upper.2,n.small]
  · intro i
    cases i
    · exact hL'
    · exact hR'

theorem good (p : P) : Good l := p.good_at p.here

theorem window (p : P) {x : ℝ} (hx : |l-x| ≤ 1/10^65) : Good x :=
  p.good_at ⟨p.here.small,le_rfl,hx⟩




end
end PK77.Anchor
