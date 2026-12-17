import Quartic75.Exterior.PKContactX

/-! # Tangents in the cubic coordinate -/
namespace PKChord
noncomputable section
open Quartic75 Dyadic Filter
open scoped Topology
open LateChord (Q')
open LateChord.Wall (bm bs qd qd2)
set_option autoImplicit false
variable {l : ℝ}

namespace Move

def bp (l : ℝ) := -tau l/q
def hp (u : ℝ) := 6*t u
def dyDen (i : Bool) (l : ℝ) := (b l-a l)*hp (y i l)
def dyTop (i : Bool) (l : ℝ) :=
  bp l - (bp l-deriv a l)*H (y i l) - Q' (x i l)*deriv (x i) l

theorem bp_der (l : ℝ) : HasDerivAt bp (bp l) l := (Real.hasDerivAt_exp l).neg.div_const q

theorem hp_der (u : ℝ) : HasDerivAt hp (6*(1-2*u)) u := by
  apply (((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).const_mul 6).congr_deriv
  ring

theorem bp_size (ht : Good l) : |bp l| ≤ 1 := by
  have hh : 12 < q := by change 12 < (Data.q:ℝ); linarith only [Chart.q_bounds.1]
  rw [bp,abs_div,abs_neg,abs_of_pos (tau_pos l),abs_of_pos qpos,div_le_one qpos]
  linarith only [ht.scale,hh]

theorem h_size (ht : Good l) (i : Bool) : |H (y i l)| ≤ 1 := by
  have hh := H_mem (ht.y_mem i)
  rw [abs_of_nonneg hh.1]; exact hh.2

theorem hp_size (ht : Good l) (i : Bool) : |hp (y i l)| ≤ 2 := by
  unfold hp
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (t_nn (ht.y_mem i)))]
  linarith only [t_bound (y i l)]

theorem dy_pos (ht : Good l) (i : Bool) : 1/10000 ≤ dyDen i l := by
  have hs := ht.y_size i
  have hh : 9/100 ≤ hp (y i l) := by
    unfold hp t
    nlinarith only [hs.1,hs.2]
  have hl : 16/10000 ≤ b l-a l := by linarith only [ht.turn.1,ht.low.2]
  exact (show (1:ℝ)/10000 ≤ 16/10000*(9/100) by norm_num).trans
    (mul_le_mul hl hh (by norm_num) (sub_nonneg.mpr ht.turns.order.le))

theorem dy_eq (ht : Good l) (i : Bool) : deriv (y i) l * dyDen i l = dyTop i l := by
  have he : (fun u => b u-(b u-a u)*H (y i u)) =ᶠ[𝓝 l] (fun u => Q (x i u)) :=
    ht.eventually.mono fun _ hu => hu.marks i
  have hb := b_der l
  have hh := (H_der (y i l)).comp l (ht.y_der i).hasDerivAt
  have hq := (qd (x i l)).comp l (ht.x_der i).hasDerivAt
  have hv := (hb.sub ((hb.sub ht.a_der.hasDerivAt).mul hh)).unique (hq.congr_of_eventuallyEq he)
  dsimp only [Pi.sub_apply,Function.comp_apply] at hv
  unfold dyDen hp dyTop bp
  linarith only [hv]

theorem dy_ne (ht : Good l) (i : Bool) : dyDen i l ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) (dy_pos ht i)).ne'

theorem dy_small (ht : Good l) (i : Bool) : |deriv (y i) l| ≤ 2*10^6 := by
  have hb := bp_size ht
  have hh := bm (bs hb ht.a_bound) (h_size ht i)
  have hq := bm (qp_size ht i) (ht.x_bound i)
  have hv : |dyTop i l| ≤ 103 := (bs (bs hb hh) hq).trans (by norm_num)
  rw [← dy_eq ht i,abs_mul] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left ((dy_pos ht i).trans (le_abs_self _))
    (abs_nonneg (deriv (y i) l))]

end Move

theorem Good.y_bound (ht : Good l) (i : Bool) : |deriv (y i) l| ≤ 10^7 :=
  (Move.dy_small ht i).trans (by norm_num)

theorem Good.y_der2 (ht : Good l) (i : Bool) : DifferentiableAt ℝ (deriv (y i)) l := by
  have hb := (Move.bp_der l).differentiableAt
  have hp := (Move.hp_der (y i l)).differentiableAt.comp l (ht.y_der i)
  have hh := (H_der (y i l)).differentiableAt.comp l (ht.y_der i)
  have hq := (qd2 (x i l)).differentiableAt.comp l (ht.x_der i)
  have hd : DifferentiableAt ℝ (Move.dyDen i) l := ((b_der l).differentiableAt.sub ht.a_der).mul hp
  have hn : DifferentiableAt ℝ (Move.dyTop i) l := (hb.sub ((hb.sub ht.a_der2).mul hh)).sub (hq.mul (ht.x_der2 i))
  apply (hn.div hd (Move.dy_ne ht i)).congr_of_eventuallyEq
  exact ht.eventually.mono fun _ hs => (eq_div_iff (Move.dy_ne hs i)).mpr (Move.dy_eq hs i)

end
end PKChord
