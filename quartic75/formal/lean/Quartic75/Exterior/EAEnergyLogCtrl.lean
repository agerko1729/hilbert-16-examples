import Quartic75.Exterior.EPEnergyLog
import Quartic75.Exterior.EACtrl

/-! # Uniform control of the logarithm and its first two derivatives -/
namespace Annular75.Energy
open Peak75.Energy (log_size log_lip log_first log_second log_cost inv_cost)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {f : FN}

def logf (f : FN) (b : Bool) (x y : ℝ) := Real.log (f b x y)

theorem log_val (h : Val j f (G^3)) (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) :
    Val j (logf f) (G^14) := by
  apply Val.mono (C:=G^5) _ (G_mono (by decide))
  refine ⟨pow_nonneg G_pos.le _,?_,?_⟩
  · intro b x y ht
    exact (log_size (hp b x y ht) (h.size b x y ht)).trans (G_mono (by decide))
  · intro b c x y u v ht hu
    exact log_lip (hp b x y ht) (hp c u v hu) (by have := tiny_pos; positivity)
      (h.lip b c x y u v ht hu)

theorem log_ctrl
    (hs : ∀ b x y, tile j x y → ContDiffAt ℝ 2 (Function.uncurry (f b)) (x,y))
    (h : Ctrl j f (G^3)) (h1 : Ctrl j (fun b => d1 (f b)) (G^3))
    (h2 : Ctrl j (fun b => d2 (f b)) (G^3))
    (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) :
    (∀ b x y, tile j x y → ContDiffAt ℝ 2 (Function.uncurry (logf f b)) (x,y)) ∧
    Ctrl j (logf f) (G^14) ∧
    Ctrl j (fun b => d1 (logf f b)) (G^14) ∧
    Ctrl j (fun b => d2 (logf f b)) (G^14) := by
  have hG : 0 < 2*G := mul_pos (by norm_num) G_pos
  have hN (b x y) (ht : tile j x y) : f b x y ≠ 0 :=
    ((one_div_pos.mpr hG).trans_le (hp b x y ht)).ne'
  have hl (b x y) (ht : tile j x y) : ContDiffAt ℝ 2 (Function.uncurry (logf f b)) (x,y) :=
    (hs b x y ht).log (hN b x y ht)
  have hh := (h.inv hG hp).mono inv_cost
  have hF : Ctrl j (fun b => d1 (logf f b)) (G^14) :=
    ((h1.mul hh).mono log_cost).congr fun b x y ht => log_first (hs b x y ht) (hN b x y ht)
  have hS : Ctrl j (fun b => d2 (logf f b)) (G^14) :=
    ((h2.mul hh).mono log_cost).congr fun b x y ht => log_second (hs b x y ht) (hN b x y ht)
  exact ⟨hl,⟨fun b x y ht => (hl b x y ht).of_le (by norm_num),
    log_val h.val hp,hF.val,hS.val⟩,hF,hS⟩

#print axioms log_ctrl
end
end Annular75.Energy
