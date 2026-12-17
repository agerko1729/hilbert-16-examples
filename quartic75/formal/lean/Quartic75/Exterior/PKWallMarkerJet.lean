import Quartic75.Exterior.PKContactY
import Quartic75.Exterior.PKWallSize

/-! # Derivatives of the marker at each moving contact -/
namespace PKChord.Move
noncomputable section
open Quartic75 Filter WallSize LateChord.ArcSize
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}

theorem xvel (ht : Good l) (i : Bool) : Step (deriv (x i)) l 100 (10^10) :=
  ⟨ht.x_bound i,_,ht.x2_bound i,(ht.x_der2 i).hasDerivAt⟩

theorem xjet (ht : Good l) (i : Bool) : Jet (x i) l 1 100 (10^10) :=
  ⟨(idjet (ht.x_mem i)).val,deriv (x i),xvel ht i,
    ht.eventually.mono fun _ h => (h.x_der i).hasDerivAt⟩

def marker (i : Bool) (l : ℝ) := J l (y i l)

private def rate (i : Bool) (l : ℝ) :=
  Chart.m*(LateChord.Q' (x i l)*deriv (x i) l*(Q (x i l))⁻¹ - bp l*(b l)⁻¹)

private theorem marker_eq (ht : Good l) (i : Bool) :
    marker i l = Real.exp (Chart.m*(Real.log (Q (x i l))-Real.log (b l))) := by
  unfold marker J JJ
  rw [←ht.marks i]; rfl

private theorem marker_d (ht : Good l) (i : Bool) :
    HasDerivAt (marker i) (marker i l*rate i l) l := by
  have he : marker i =ᶠ[𝓝 l] (fun u => Real.exp (Chart.m*(Real.log (Q (x i u))-Real.log (b u)))) :=
    ht.eventually.mono fun _ hu => marker_eq hu i
  have ha := ((LateChord.Q_der (x i l)).comp l (ht.x_der i).hasDerivAt).log (ht.wall_data i).1.ne'
  have hb := (b_der l).log (b_pos_of_scale ht.scale).ne'
  apply ((((ha.sub hb).const_mul Chart.m).exp).congr_of_eventuallyEq he).congr_deriv
  rw [marker_eq ht i,rate]
  simp only [Pi.sub_apply,Function.comp_apply,div_eq_mul_inv,bp]

private theorem rate_step (ht : Good l) (i : Bool) : Step (rate i) l (10^6) (10^15) := by
  have hs := (xjet ht i).step
  have hq := (qstep (ht.x_mem i)).chain hs
  have hi := (iqjet (ht.x_mem i)).step.chain hs
  have hv := (hq.mul (xvel ht i)).mul hi
  have hh : Step bp l 1 1 := ⟨bp_size ht,_,bp_size ht,bp_der l⟩
  have hp := b_pos_of_scale ht.scale
  have hb : Step b l 1 1 :=
    ⟨by rw [abs_of_pos hp]; linarith only [ht.turn.2],_,bp_size ht,b_der l⟩
  have hr : |(b l)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp]
    linarith only [ht.turn.1]
  have hm : |Chart.m| ≤ 736 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
  exact ((hv.sub (hh.mul (hb.inv hp.ne' hr))).scale hm).mono (by norm_num) (by norm_num)

theorem markerjet (ht : Good l) (i : Bool) : Jet (marker i) l 1 (10^6) (10^16) := by
  have hv : |marker i l| ≤ 1 := (abs_of_pos (J_pos l (y i l))).le.trans (ht.J_le_one (ht.y_mem i))
  have hr := rate_step ht i
  have hs : Step (marker i) l 1 (10^6) :=
    ⟨hv,_,(prod hv hr.val).trans (by norm_num),marker_d ht i⟩
  exact ⟨hv,_,(hs.mul hr).mono (by norm_num) (by norm_num),
    ht.eventually.mono fun _ hu => marker_d hu i⟩

end
end PKChord.Move
