import Quartic75.Exterior.PKAnchorBase
import Quartic75.Exterior.PKContactBase

/-!
# Height errors for a peak probe and nearby levels

The relative conic residual controls the logarithmic error even
at a contact extremely close to the ellipse. A common error bound
also allows the target level to vary around the probe.
-/
namespace PKChord.Anchor
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol

structure Near (l v tol C : ℝ) : Prop where
  tol : tol ≤ C
  small : C ≤ 1/10^50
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
  have hq : 1 ≤ q := by linarith only [Chart.q_bounds.1]
  rw [show b l-b v = (tau v-tau l)/q by unfold b; ring,abs_div,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hq)]
  exact (div_le_self (abs_nonneg _) hq).trans (p.tau_dist n)

theorem scale_at (p : P) (n : Near l v tol C) : tau v < 7/1000 := by
  linarith only [p.scale.2,le_of_abs_le (p.tau_dist n),n.small]

theorem turn_at (p : P) (n : Near l v tol C) : 9196/10000 < b v ∧ b v < 921/1000 := by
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
    |Dyadic.Contact.height x-F v| ≤ 3*C := by
  change |Real.log (Q x)+Real.log (K x)/Chart.m-F v| ≤ _
  rw [← Real.log_neg_eq_log (K x)]
  apply p.height_error n hs (neg_pos.mpr hk) hQ
  rw [show -K x*JJ (b l) a0 s - tau l = -(K x*JJ (b l) a0 s+tau l) by ring,abs_neg]
  exact hK

theorem left_height (p : P) (n : Near l v tol C) : |Dyadic.Contact.height l0-F v| ≤ 3*C :=
  p.wall_height n ⟨by linarith only [p.upper.1],by linarith only [p.upper.2]⟩
    (by linarith only [p.lk.2]) p.lq p.lj

theorem right_height (p : P) (n : Near l v tol C) : |Dyadic.Contact.height r0-F v| ≤ 3*C :=
  p.wall_height n ⟨by linarith only [p.lower.1],by linarith only [p.lower.2]⟩
    (by linarith only [p.rk.2]) p.rq p.rj

end
end PKChord.Anchor
