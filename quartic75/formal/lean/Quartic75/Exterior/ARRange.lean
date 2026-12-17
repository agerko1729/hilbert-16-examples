import Quartic75.Exterior.EANominalAngles
import Quartic75.Exterior.ARRoot
import Quartic75.Exterior.ARAxis

/-! # Existence and branch selection on both annular levels -/
namespace RingChord
open Quartic75 Set Annular75.Nominal
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j b : Bool} {F h s t u : ℝ}

def coord (p : Curve) (i : Bool) (s : ℝ) := if i then p.u s else p.w s

theorem coord_smooth (p : Curve) (i : Bool) (s : ℝ) : ContDiffAt ℝ 1 (coord p i) s := by
  cases i
  · exact p.w_smooth s
  · exact p.u_smooth s

theorem coord_wall (G : Graph j h) (i : Bool) (hs : G.t s = -Annular75.d) :
    coord G.curve i s = X i (G.x s) := by
  cases i
  · exact (G.wall_axes hs).2
  · exact (G.wall_axes hs).1

theorem coord_root (G : Graph j h) (i : Bool) (hs : G.Part b s) :
    Root b i (-h) (coord G.curve i s) (G.curve.z s) :=
  point_root i (G.curve.pos s).1 (G.curve.pos s).2 hs.level hs.edge

private theorem cover (G : Graph j h) (i : Bool) (ho : s ≤ t)
    (he : ∀ v ∈ Icc s t, G.Part b v) (hu : u ∈ uIcc (coord G.curve i s) (coord G.curve i t)) :
    Root b i (-h) u (Z b i (-h) u) ∧ Edge b (Z b i (-h) u) (k b i (-h) u) := by
  obtain ⟨v,hv,rfl⟩ := intermediate_value_uIcc
    (fun a _ => (coord_smooth G.curve i a).continuousAt.continuousWithinAt) hu
  rw [uIcc_of_le ho] at hv
  have hp := he v hv
  have hr := coord_root G i hp
  have hk : kAt (-h) (G.curve.z v) = -Aux.K (G.curve.u v) (G.curve.w v) :=
    kAt_eq (G.curve.pos v).2 hp.level
  rw [k,hr.eq,hk]
  exact ⟨hr,hp.edge⟩

private theorem from_graph (G : Graph true h) (b : Bool) :
    Hit b false (-h) (x b false (-h)) ∧ Hit b true (-h) (x b true (-h)) ∧
    ∀ i s, s ∈ interval b i (-h) → Root b i (-h) s (Z b i (-h) s) ∧
      Edge b (Z b i (-h) s) (k b i (-h) s) := by
  obtain ⟨s,t,u,v,H⟩ := G.slices
  have h₁ : Hit false false (-h) (G.x s) := H.start
  have h₂ : Hit true false (-h) (G.x t) := H.enter
  have h₃ := H.exit
  have h₄ := H.stop
  cases b
  · refine ⟨h₁.eq.symm ▸ h₁,h₄.eq.symm ▸ h₄,?_⟩
    intro i a ha
    refine cover G i (by linarith only [H.top,H.pos]) H.outer ?_
    have hs : G.t (s+2*π) = -Annular75.d := (G.t_period s).trans (H.left s ⟨le_rfl,H.st.le⟩)
    rw [coord_wall G i (H.right v ⟨H.uv.le,le_rfl⟩),coord_wall G i hs,G.x_period,
      ← h₁.eq,← h₄.eq,uIcc_comm]
    exact Icc_subset_uIcc ha
  · refine ⟨h₂.eq.symm ▸ h₂,h₃.eq.symm ▸ h₃,?_⟩
    intro i a ha
    refine cover G i H.tu.le H.inner ?_
    rw [coord_wall G i (H.left t ⟨H.st.le,le_rfl⟩),coord_wall G i (H.right u ⟨le_rfl,H.uv.le⟩),
      ← h₂.eq,← h₃.eq]
    exact Icc_subset_uIcc ha

private theorem system (b : Bool) (hf : F ∈ band) :
    Hit b false F (x b false F) ∧ Hit b true F (x b true F) ∧
    ∀ i s, s ∈ interval b i F → Root b i F s (Z b i F s) ∧ Edge b (Z b i F s) (k b i F s) := by
  have hh : -F ∈ Annular75.Scalar.strip true := by
    change 57/10 < -F ∧ -F < 52
    constructor <;> linarith only [hf.1,hf.2]
  simpa only [neg_neg] using from_graph (graph hh) b

theorem hit (b j : Bool) (hf : F ∈ band) : Hit b j F (x b j F) := by
  cases j
  · exact (system b hf).1
  · exact (system b hf).2.1

theorem axis (b i : Bool) (hf : F ∈ band) (hs : s ∈ interval b i F) :
    Root b i F s (Z b i F s) ∧ Edge b (Z b i F s) (k b i F s) :=
  (system b hf).2.2 i s hs

theorem interval_order (b i : Bool) (hf : F ∈ band) : X i (x b false F) < X i (x b true F) := by
  have ha : x b false F < 0 := (hit b false hf).side
  have hb : 0 < x b true F := (hit b true hf).side
  cases i
  · exact add_lt_add_left (mul_lt_mul_of_pos_left (ha.trans hb) Peak75.Coords.e_pos) _
  · exact sub_lt_sub_right (mul_lt_mul_of_pos_left (ha.trans hb) Peak75.Coords.c_pos) _

#print axioms hit
#print axioms axis
end
end RingChord

