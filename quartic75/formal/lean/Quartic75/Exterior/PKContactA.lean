import Quartic75.Exterior.PKContactSpeed

/-! # The smaller turn remains regular -/
namespace PKChord
noncomputable section
open Quartic75 Filter
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}

namespace Move
local notation "m" => Chart.m

private theorem det_der (u : ℝ) : HasDerivAt det (-(m+1)*q) u := by
  apply (((gap_der u).const_mul m).sub ((hasDerivAt_id' u).const_mul q)).congr_deriv
  ring

theorem a_branch (ht : Good l) : Branch a id gap det l := by
  have hu := ht.turns.pos
  have hv := gap_pos ht
  have hd := det_pos ht
  refine ⟨ht.a_der,differentiableAt_id,(gap_der _).differentiableAt,(det_der _).differentiableAt,
    (lt_of_lt_of_le (by norm_num) hd).ne',?_,?_,?_,?_,?_,?_⟩
  · rw [id_eq,abs_of_pos hu]
    linarith only [ht.low.2]
  · rw [abs_of_pos hv]
    exact ht.kleft.2.le.trans (by norm_num)
  · simp
  · rw [(gap_der _).deriv,abs_neg,abs_of_pos qpos]; exact qmax
  · rw [(det_der _).deriv,abs_mul,abs_neg,abs_of_pos qpos,
      abs_of_pos (show 0 < m+1 by linarith only [Chart.m_pos])]
    nlinarith only [mul_le_mul (show m+1 ≤ 737 by linarith only [Chart.m_bounds.2])
      qmax qpos.le (by norm_num)]
  · have he : (fun z => base (a z)) =ᶠ[𝓝 l] F :=
      ht.eventually.mono fun _ hz => base_eq hz
    have hc := ((base_der hu hv).comp l ht.a_der.hasDerivAt).unique ((F_rate ht).congr_of_eventuallyEq he)
    field_simp [Chart.m_pos.ne',hv.ne',hu.ne'] at hc
    rw [id_eq]
    linarith only [hc]

end Move

theorem Good.a_der2 (ht : Good l) : DifferentiableAt ℝ (deriv a) l :=
  Move.Branch.diff (fun h => Move.a_branch h) ht

theorem Good.a_small (ht : Good l) : |deriv a l| ≤ 1/4 := by
  have hh := Move.Branch.first (fun h => Move.a_branch h) ht
  have hp := (Move.det_pos ht).trans (le_abs_self _)
  linarith only [hh,mul_le_mul_of_nonneg_left hp (abs_nonneg (deriv a l)),(Move.a_branch ht).gv]

theorem Good.a_bound (ht : Good l) : |deriv a l| ≤ 1 := ht.a_small.trans (by norm_num)

theorem Good.a2_bound (ht : Good l) : |deriv (deriv a) l| ≤ 1000 := by
  have hh := Move.Branch.second (fun h => Move.a_branch h) ht
  have hp := (Move.det_pos ht).trans (le_abs_self _)
  have hu := mul_le_mul_of_nonneg_left hp (abs_nonneg (deriv (deriv a) l))
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht.a_small 2
  linarith only [hh,hu,hv,(Move.a_branch ht).gv,ht.a_small]

end
end PKChord
