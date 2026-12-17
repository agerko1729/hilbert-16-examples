import Quartic77.Upper.Crossing

/-! Off the two contacts the boundary of a low regular passage is empty. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

open Clear
namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)

def shift (u : ℝ) : ChartLoop Γ where
  z t := l.z (t+u)
  V t := l.V (t+u)
  T := l.T
  pos := l.pos
  repeatZ t := by dsimp only;rw [add_right_comm,l.repeatZ]
  der t := by
    simpa only [one_smul] using (l.der (t+u)).scomp t ((hasDerivAt_id t).add_const u)
  cont := l.cont.comp (continuous_id.add continuous_const)
  nonzero t := l.nonzero (t+u)
  simple a b h h' := l.simple (a+u) (b+u) (by linarith only [h]) (by linarith only [h'])
  back t := l.back (t+u)
  image_eq := by
    rw [←l.image_eq]
    ext v
    constructor
    · rintro ⟨t,rfl⟩;exact mem_range_self _
    · rintro ⟨t,rfl⟩;exact ⟨t-u,by simp⟩
  speed t := l.speed (t+u)
  inside t := l.inside (t+u)
  off t := l.off (t+u)

theorem shifted (hl : l.small) : ∃ h : ChartLoop Γ, h.small ∧ h.gate 0 < 0 := by
  obtain ⟨t,ht⟩ := l.gate_no
  refine ⟨l.shift t,fun u => hl (u+t),?_⟩
  change l.gate (0+t) < 0
  rwa [zero_add]

theorem end_equal (hl : l.small) {t u : ℝ} {b : Bool}
    (ht : l.gate t = 0) (hu : l.gate u = 0) (h₁ : close b (l.x t)) (h₂ : close b (l.x u)) :
    l.z t = l.z u := by
  have ha := (l.gate_zero hl ht).1
  have hb := (l.gate_zero hl hu).1
  have he : l.y t = l.y u := by
    obtain ⟨s,hs,hs'⟩ := l.sign
    have h : s*L (l.y t) = s*L (l.y u) :=
      (signed hs _ (hs' t).le).trans (ha.trans (hb.symm.trans (signed hs _ (hs' u).le).symm))
    exact add_right_cancel (mul_left_cancel₀ (left_ne_zero_of_mul (hs' t).ne') h)
  let J := Icc (root b-1/10^6) (root b+1/10^6)
  have hj (x : ℝ) : x ∈ J ↔ close b x := by
    unfold J close
    rw [mem_Icc,abs_le]
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith only [hx,hy]
  have hz (i : ℝ) (hi : l.y i = l.y t) (hx : l.x i ∈ J) :
      0 < -sl b * (l.V i).2 := by
    have hw := (hj _).mp hx
    have hg : |L (l.y i)| = cut := hi ▸ ha
    have hi' : |L (l.y i)| ≤ 1/1000 := hg.le.trans (by linarith only [cut_le])
    have hk := (hl i).flat (l.inside i) (cut_reg.trans hg.ge) (hw.gap hi')
    have hb' : |K (l.x i) (l.y i)| ≤ band := hk.trans (by unfold band;linarith only [cut_le])
    have hh := transverse (l.inside i) hb' (sl_sq b) (hw.lin hi')
    rw [l.speed i]
    change 0 < -sl b * (1/L (l.y i)^2*l.v i)
    rw [mul_left_comm]
    exact mul_pos (one_div_pos.mpr (sq_pos_of_ne_zero (l.off i)))
      (by change sl b*l.v i < _ at hh; linarith only [hh])
  have h₃ : (l.y t,l.x t) ∈ range l.toLoop.swap.z := ⟨t,rfl⟩
  have h₄ : (l.y t,l.x u) ∈ range l.toLoop.swap.z := ⟨u,by rw [he];rfl⟩
  exact Prod.ext (l.toLoop.swap.section_unique ordConnected_Icc
    ((hj _).mpr h₁) ((hj _).mpr h₂) h₃ h₄ hz) he

end ChartLoop

end
end Quartic77.Upper
