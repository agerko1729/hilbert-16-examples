import Quartic75.Deep.DPContact
import Quartic75.Deep.DPWallSize
import Quartic75.Deep.DPPanelJet

/-! # Recovering the small factor τ in the boundary derivatives -/
namespace DeepChord
open Quartic75 Set Filter WallSize LateChord.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false

def edge (i : Bool) (l : ℝ) := J (y i l)*radial (x i l)*deriv (x i) l

namespace Good
variable {l : ℝ} (ht : Good l) (i : Bool)
include ht
local notation "u" => K (x i l)
local notation "v" => J (y i l)

private theorem link : u*v = tau l := by
  rw [← ht.k_end i,k,div_mul_cancel₀ _ (J_pos _).ne']

private theorem link2 : u^2*v ≤ tau l := by
  rw [pow_two,mul_assoc,ht.link]
  exact mul_le_of_le_one_left (tau_pos _).le (Chart.K_upper _ _)

private theorem xvel : Step (deriv (x i)) l (5*u) (10^6*u) :=
  ⟨ht.xK_bound i,_,ht.x2K_bound i,(ht.x_der2 i).hasDerivAt⟩

private theorem xjet : Jet (x i) l 1 (5*u) (10^6*u) :=
  ⟨(idjet (ht.x_mem i)).val,deriv (x i),ht.xvel i,
    ht.eventually.mono fun _ h => (h.x_der i).hasDerivAt⟩

private theorem yjet : Jet (y i) l 1 (10^6*u) (10^14*u) := by
  have hp := ht.y_size i
  have he : |y i l| ≤ 1 := abs_le.mpr ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  exact ⟨he,deriv (y i),⟨ht.yK_bound i,_,ht.y2K_bound i,(ht.y_der2 i).hasDerivAt⟩,
    ht.eventually.mono fun _ h => (h.y_der i).hasDerivAt⟩

private theorem markerjet : Jet (fun t => J (y i t)) l v (10^10*tau l) (10^20*tau l) := by
  have he : y i l ∈ turns :=
    ⟨le_trans (by norm_num) (ht.y_size i).1.le,(ht.y_size i).2.le⟩
  refine ((Jjet_weighted he).chain (ht.yjet i)).mono le_rfl ?_ ?_
  all_goals linarith only [ht.link i, ht.link2 i, tau_pos l]

theorem boundjet :
    Jet (fun t => J (y i t)*B (x i t)) l (v*120) (10^13*tau l) (10^23*tau l) := by
  have hb := (Bjet (ht.x_mem i)).chain (ht.xjet i)
  have hu : u*tau l ≤ tau l := mul_le_of_le_one_left (tau_pos l).le (Chart.K_upper _ _)
  refine ((ht.markerjet i).mul hb).mono le_rfl ?_ ?_
  all_goals linarith only [ht.link i, ht.link2 i, tau_pos l, hu]

theorem edgestep : Step (edge i) l (10^7*tau l) (10^18*tau l) := by
  have hh := (radstep (ht.x_mem i) (ht.x_pos i).2).chain (ht.xjet i).step
  have hu : u*tau l ≤ tau l := mul_le_of_le_one_left (tau_pos l).le (Chart.K_upper _ _)
  refine (((ht.markerjet i).step.mul hh).mul (ht.xvel i)).mono ?_ ?_
  all_goals linarith only [ht.link i, ht.link2 i, tau_pos l, hu]

#print axioms edgestep
#print axioms boundjet
end Good
end
end DeepChord
