import Quartic77.Upper.Detect.AxisTrigger

/-! The three possible passages and the sign of U between them. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
structure Trace {Γ : Set Plane} (l : ChartLoop Γ) (F : ℝ) (i k : Bool) where
  route : Route l F
  face : Face l i
  ray : Pulse l.T (axisTrigger l k)
  wall : ∀ j, Pulse l.T (wallTrigger l F i j)

variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)

theorem choose (h : Route l F) :
    ∃ l' : ChartLoop Γ,∃ i k,Nonempty (Trace l' F i k) := by
  obtain ⟨l',h',hg,hu⟩ := h.origin
  obtain ⟨i,hi⟩ := face_exists l'
  obtain ⟨k,hk⟩ := split_sign hu
  exact ⟨l',i,k,⟨h',hi,Classical.choice (trigger_axis h'.toTrack hi hk).pulse,
    fun j => Classical.choice (trigger_wall (j:=j) h'.toTrack hi hg).pulse⟩⟩

theorem outer (h : p.ray.run) : ∃ t,Outer l i t := by
  rcases classify p.route.toTrack p.face p.ray h with ⟨_,h,_⟩|⟨_,_,h⟩
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
theorem avoidance (h : ¬p.ray.run) (t : ℝ) : 𝒰 l t ≠ 0 := by
  obtain ⟨u,hu,hv⟩ := l.in_period t
  have he : 𝒰 l u=𝒰 l t := by unfold 𝒰 ChartLoop.x ChartLoop.y;rw [hv]
  rw [←he]
  exact right_ne_zero_of_mul (p.ray.silent hu h).ne
theorem in_gate {j : Bool} (hr : (p.wall j).run) {t : ℝ} (h : t∈Icc (p.wall j).a (p.wall j).b) :
    active F j ∧ |L (l.y t)| ≤ clip ∧ 0 < sign j*l.x t :=
  wall_nonneg p.route.toTrack p.face ((p.wall j).contains hr h)
theorem open_gate {j : Bool} {t : ℝ} (h : (p.wall j).live t) :
    active F j ∧ |L (l.y t)| ≤ clip ∧ 0 < sign j*l.x t :=
  wall_nonneg p.route.toTrack p.face ((p.wall j).positive h)
theorem closed_gate {j : Bool} {t : ℝ} (ht : t ∈ Icc 0 l.T) (h : ¬ (p.wall j).live t)
    (ha : active F j) (hs : 0 < sign j*l.x t) : clip ≤ |L (l.y t)| := by
  have hg := (p.wall j).negative ht h
  rw [wallTrigger,if_pos ha,p.face.val] at hg
  by_contra! he
  exact (lt_min (sub_pos.mpr he) hs).not_ge hg
theorem inert {j : Bool} {t : ℝ} (h : ¬ (p.wall j).run) (ha : active F j)
    (hs : 0 < sign j*l.x t) : clip < |L (l.y t)| := by
  obtain ⟨u,hu,hv⟩ := l.in_period t
  have he : wallTrigger l F i j u=wallTrigger l F i j t := by
    unfold wallTrigger ChartLoop.x ChartLoop.y; rw [hv]
  have hg := (p.wall j).silent hu h
  rw [he,wallTrigger,if_pos ha,p.face.val] at hg
  by_contra! he'
  exact hg.not_ge (le_min (sub_nonneg.mpr he') hs.le)
theorem used {j : Bool} (h : (p.wall j).run) :
    active F j ∧ ∃ t,0 < sign j*𝒲 l t := by
  obtain ⟨ha,hb,hc⟩ := p.in_gate h (left_mem_Icc.mpr (p.wall j).ab)
  exact ⟨ha,_,(by norm_num : (0:ℝ)<1/1000).trans_le ((p.route.point _).full hb hc).2⟩

open Classical in
def side (t : ℝ) := if p.ray.live t then -sign k else sign k
theorem side_sq (t : ℝ) : p.side t ^2=1 := by unfold side;split_ifs <;> simp only [neg_sq,sign_sq]
theorem side_abs (t : ℝ) : |p.side t|=1 := Clear.unit_abs (p.side_sq t)
theorem side_sign {t : ℝ} (ht : t∈Icc 0 l.T) : 0 ≤ p.side t*𝒰 l t := by
  unfold side;split_ifs with he
  · exact p.ray.positive he
  have h := p.ray.negative ht he
  unfold axisTrigger at h
  linarith only [h]
theorem side_value {t : ℝ} (ht : t∈Icc 0 l.T) : p.side t*|𝒰 l t|=𝒰 l t := by
  rw [←Clear.signed (p.side_sq t) _ (p.side_sign ht),←mul_assoc,←pow_two,p.side_sq,one_mul]
theorem on_side {j : Bool} {t : ℝ} (ht : t∈Icc 0 l.T) (hs : 0 < sign j*𝒰 l t) : p.side t=sign j := by
  refine mul_right_cancel₀ (right_ne_zero_of_mul hs.ne') ?_
  exact (Clear.signed (p.side_sq t) _ (p.side_sign ht)).trans (Clear.signed (sign_sq j) _ hs.le).symm
theorem match_side {j : Bool} {t : ℝ} (ht : t∈Icc 0 l.T) (h : (p.wall j).live t) : p.side t=sign j := by
  obtain ⟨_,ha,hb⟩ := p.open_gate h
  exact p.on_side ht ((by norm_num : (0:ℝ)<1/1000).trans_le ((p.route.point t).full ha hb).1)
end Trace
end Detect

end
end Quartic77.Upper
