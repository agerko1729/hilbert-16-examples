import Quartic75.Exterior.PKContactA

/-! # Estimates retaining the conic factor at each wall contact -/
namespace PKChord
noncomputable section
open Quartic75 Dyadic Filter
open scoped Topology
open LateChord (Q' K')
open LateChord.Wall (bm ba qd kd qd2 kd2)
set_option autoImplicit false
variable {l : ℝ}

namespace Move
local notation "m" => Chart.m

theorem x_size (ht : Good l) (i : Bool) : |x i l| ≤ 1/2 := by
  cases i
  · exact abs_le.mpr ⟨by linarith only [ht.left.1],by linarith only [ht.left.2]⟩
  · exact abs_le.mpr ⟨by linarith only [ht.right.1],by linarith only [ht.right.2]⟩

theorem q_size (ht : Good l) (i : Bool) : |Q (x i l)| ≤ 1 := by
  rw [abs_of_pos (ht.wall_data i).1,← ht.marks i]
  linarith only [(ht.z_bounds (ht.y_mem i)).2]

theorem k_size (ht : Good l) (i : Bool) : |K (x i l)| ≤ 2 := by
  rw [abs_of_neg (ht.wall_data i).2.1,← ht.k_end i]
  linarith only [ht.k_bound (ht.y_mem i)]

theorem qp_size (ht : Good l) (i : Bool) : |Q' (x i l)| ≤ 1 := by
  unfold Q'
  exact (bm (show |(-2:ℝ)| ≤ 2 by norm_num) (x_size ht i)).trans (by norm_num)

theorem kp_size (ht : Good l) (i : Bool) : |K' (x i l)| ≤ 6 := by
  unfold K'
  have ha : |Contact.a| ≤ 3 := by rw [abs_of_pos Contact.a_pos]; linarith only [MidChord.Wall.a_bound]
  have hb : |Contact.b| ≤ 3/2 :=
    abs_le.mpr ⟨by linarith only [MidChord.Wall.b_bound.1],by linarith only [MidChord.Wall.b_bound.2]⟩
  exact (bm (show |(2:ℝ)| ≤ 2 by norm_num)
    (LateChord.Wall.bs hb (bm ha (x_size ht i)))).trans (by norm_num)

private theorem dd (u : ℝ) : HasDerivAt den
    (Q' u*K' u+Q u*(-2*Contact.a) + m*(K' u*Q' u+K u*(-2))) u := by
  apply (((qd u).mul (kd2 u)).add (((kd u).const_mul m).mul (qd2 u))).congr_deriv
  change Q' u*K' u+Q u*(-2*Contact.a)+(m*K' u*Q' u+m*K u*(-2)) = _
  ring

theorem dp_size (ht : Good l) (i : Bool) : |deriv den (x i l)| ≤ 10000 := by
  have hk := kp_size ht i
  have hq := qp_size ht i
  have ha : |Contact.a| ≤ 3 := by rw [abs_of_pos Contact.a_pos]; linarith only [MidChord.Wall.a_bound]
  have hs : |(-2:ℝ)| ≤ 2 := by norm_num
  have hm : |m| ≤ 736 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
  rw [(dd _).deriv]
  exact (ba (ba (bm hq hk) (bm (q_size ht i) (bm hs ha)))
    (bm hm (ba (bm hk hq) (bm (k_size ht i) hs)))).trans (by norm_num)

theorem x_branch (ht : Good l) (i : Bool) : Branch (x i) Q K den l := by
  have hu := (ht.wall_data i).1
  have hv := (ht.wall_data i).2.1
  have hq : HasDerivAt Q (Q' (x i l)) (x i l) := qd _
  have hk : HasDerivAt K (K' (x i l)) (x i l) := kd _
  refine ⟨ht.x_der i,hq.differentiableAt,hk.differentiableAt,den_diff _,ht.den_ne i,
    q_size ht i,k_size ht i,?_,?_,dp_size ht i,?_⟩
  · rw [hq.deriv]; exact qp_size ht i
  · rw [hk.deriv]; exact (kp_size ht i).trans (by norm_num)
  · have he : (fun z => Contact.height (x i z)) =ᶠ[𝓝 l] F :=
      ht.eventually.mono fun _ hz => (hz.wall_data i).2.2
    have hc := ((wall_der hu hv).comp l (ht.x_der i).hasDerivAt).unique ((F_rate ht).congr_of_eventuallyEq he)
    field_simp [Chart.m_pos.ne',hv.ne,hu.ne'] at hc
    linarith only [hc]

end Move

theorem Good.x_der2 (ht : Good l) (i : Bool) : DifferentiableAt ℝ (deriv (x i)) l :=
  Move.Branch.diff (fun h => Move.x_branch h i) ht

private theorem xnorm (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 10*|K (x i l)| := by
  have hh := Move.Branch.first (fun h => Move.x_branch h i) ht
  linarith only [hh,mul_le_mul_of_nonneg_left (ht.den_size i) (abs_nonneg (deriv (x i) l))]

theorem Good.xK_bound (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 20*(-K (x i l)) := by
  have h := xnorm ht i
  rw [abs_of_neg (ht.wall_data i).2.1] at h
  linarith only [h,(ht.wall_data i).2.1]

theorem Good.x_bound (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 100 := by
  linarith only [xnorm ht i,Move.k_size ht i]

private theorem x2norm (ht : Good l) (i : Bool) :
    |deriv (deriv (x i)) l| ≤ 10^9*|K (x i l)| := by
  have hh := Move.Branch.second (fun h => Move.x_branch h i) ht
  have hu := mul_le_mul_of_nonneg_left (ht.den_size i) (abs_nonneg (deriv (deriv (x i)) l))
  have hv := mul_le_mul_of_nonneg_left (ht.x_bound i) (abs_nonneg (deriv (x i) l))
  linarith only [hh,hu,hv,xnorm ht i,abs_nonneg (K (x i l))]

theorem Good.x2K_bound (ht : Good l) (i : Bool) :
    |deriv (deriv (x i)) l| ≤ 10^10*(-K (x i l)) := by
  have h := x2norm ht i
  rw [abs_of_neg (ht.wall_data i).2.1] at h
  linarith only [h,(ht.wall_data i).2.1]

theorem Good.x2_bound (ht : Good l) (i : Bool) : |deriv (deriv (x i)) l| ≤ 10^10 := by
  linarith only [x2norm ht i,Move.k_size ht i]

end
end PKChord
