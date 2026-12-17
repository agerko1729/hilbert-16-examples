import Quartic75.Exterior.PKContactY

/-! # Second derivatives of the moving integration limits -/
namespace PKChord
noncomputable section
open Quartic75 Dyadic Filter
open scoped Topology
open LateChord (Q')
open LateChord.Wall (ba bm bs qd2)
set_option autoImplicit false
variable {l : ℝ}

namespace Move

private theorem den_est (ht : Good l) (i : Bool) :
    DifferentiableAt ℝ (dyDen i) l ∧ |deriv (dyDen i) l| ≤ 13*10^6 := by
  have hd : HasDerivAt (dyDen i)
      ((bp l-deriv a l)*hp (y i l) + (b l-a l)*(6*(1-2*y i l)*deriv (y i) l)) l :=
    ((b_der l).sub ht.a_der.hasDerivAt).mul ((hp_der (y i l)).comp l (ht.y_der i).hasDerivAt)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  have ha : |b l-a l| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr ht.turns.order)]
    linarith only [ht.turn.2,ht.low.1]
  have hh := ht.y_mem i
  have hb : |6*(1-2*y i l)| ≤ 6 :=
    abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
  have h1 := bm (bs (bp_size ht) ht.a_bound) (hp_size ht i)
  have h2 := bm ha (bm hb (dy_small ht i))
  exact (ba h1 h2).trans (by norm_num)

private theorem top_est (ht : Good l) (i : Bool) :
    DifferentiableAt ℝ (dyTop i) l ∧ |deriv (dyTop i) l| ≤ 2*10^10 := by
  have hb := bp_der l
  have hz := (H_der (y i l)).comp l (ht.y_der i).hasDerivAt
  have hq := (qd2 (x i l)).comp l (ht.x_der i).hasDerivAt
  have hd : HasDerivAt (dyTop i)
      (bp l - ((bp l-deriv (deriv a) l)*H (y i l) +
        (bp l-deriv a l)*(hp (y i l)*deriv (y i) l)) -
        (-2*deriv (x i) l*deriv (x i) l + Q' (x i l)*deriv (deriv (x i)) l)) l :=
    (hb.sub ((hb.sub ht.a_der2.hasDerivAt).mul hz)).sub (hq.mul (ht.x_der2 i).hasDerivAt)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  have hh := bp_size ht
  have h1 := bm (bs hh ht.a2_bound) (h_size ht i)
  have h2 := bm (bs hh ht.a_bound) (bm (hp_size ht i) (dy_small ht i))
  have h3 := bm (bm (show |(-2:ℝ)| ≤ 2 by norm_num) (ht.x_bound i)) (ht.x_bound i)
  have h4 := bm (qp_size ht i) (ht.x2_bound i)
  exact (bs (bs hh (ba h1 h2)) (ba h3 h4)).trans (by norm_num)

end Move

theorem Good.y2_bound (ht : Good l) (i : Bool) : |deriv (deriv (y i)) l| ≤ 10^18 := by
  have he : (fun u => deriv (y i) u * Move.dyDen i u) =ᶠ[𝓝 l] Move.dyTop i :=
    ht.eventually.mono fun _ hu => Move.dy_eq hu i
  have ha := Move.den_est ht i
  have hb := Move.top_est ht i
  have hd := ((ht.y_der2 i).hasDerivAt.mul ha.1.hasDerivAt).unique
    (hb.1.hasDerivAt.congr_of_eventuallyEq he)
  have hc : deriv (deriv (y i)) l * Move.dyDen i l =
      deriv (Move.dyTop i) l - deriv (y i) l*deriv (Move.dyDen i) l := by linarith only [hd]
  have hh := bs hb.2 (bm (Move.dy_small ht i) ha.2)
  rw [← hc,abs_mul] at hh
  have hl := (Move.dy_pos ht i).trans (le_abs_self _)
  linarith only [hh,mul_le_mul_of_nonneg_left hl (abs_nonneg (deriv (deriv (y i)) l))]

#print axioms Good.eventually
#print axioms Good.a2_bound
#print axioms Good.x2K_bound
#print axioms Good.y2_bound

end
end PKChord
