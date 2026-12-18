import Quartic77.Upper.TouchBound

/-! Uniform estimates for both coordinate derivatives. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Bound
open Const
local infixl:65 " ⊕ᵈ " => Duo.plus
local infixl:65 " ⊖ᵈ " => Duo.minus
local infixl:70 " ⊗ᵈ " => Duo.prod
variable (t : ℝ) {h k : ℝ} (hh : h ∈ band) (hk : k ∈ band)
include hh hk

theorem den : Duo |h-k| 19 (ang.den t h) (ang.den t k) := by
  have H : Duo |h-k| 0 (ang.J t) (ang.J t) := small (by
    rw [abs_of_pos (ang_safe t hh).J_pos]
    linarith only [(ang_safe t hh).Jhi])
  have G : Duo |h-k| 0 (ang.L t) (ang.L t) := small (by simpa using Gauge.L_size t)
  exact bm ⊗ᵈ H ⊗ᵈ bK t hh hk ⊕ᵈ G ⊗ᵈ bQ t hh hk

theorem deni : Duo |h-k| 19 ((ang.den t h)⁻¹) ((ang.den t k)⁻¹) :=
  (den t hh hk).inv (i:=0) (by simpa using (ranges t hh).2.2.1) (by simpa using (ranges t hk).2.2.1)

theorem bjac : Duo |h-k| 49 (jac t h) (jac t k) := by
  have H : Duo |h-k| 0 (ang.J t) (ang.J t) := small (by
    rw [abs_of_pos (ang_safe t hh).J_pos]
    linarith only [(ang_safe t hh).Jhi])
  have B : Duo |h-k| 0 (2:ℝ)⁻¹ (2:ℝ)⁻¹ := small (by norm_num)
  simp only [jac,div_eq_mul_inv,mul_inv_rev]
  exact bm ⊗ᵈ H ⊗ᵈ ab t hh hk ⊗ᵈ (deni t hh hk ⊗ᵈ B)

theorem brad : Duo |h-k| 56 (rad t h) (rad t k) := by
  have ht (z : ℝ) (hz : z ∈ band) : 1/10^1 ≤ (ang.lam t z)^2 := by
    nlinarith only [(ang_safe t hz).vlo]
  have G := (lam t hh hk).sq.inv (i:=1) (ht h hh) (ht k hk)
  have B : Duo |h-k| 0 (2:ℝ)⁻¹ (2:ℝ)⁻¹ := small (by norm_num)
  simp only [rad,div_eq_mul_inv,mul_inv_rev]
  exact bm ⊗ᵈ ab t hh hk ⊗ᵈ (deni t hh hk ⊗ᵈ (G ⊗ᵈ B))

theorem bfu : Duo |h-k| 27 (fu t h) (fu t k) := by
  simp only [fu,div_eq_mul_inv,mul_inv_rev,one_mul]
  exact two.flip ⊗ᵈ bU t hh hk ⊗ᵈ (qi t hh hk ⊕ᵈ bp ⊗ᵈ (ki t hh hk ⊗ᵈ mi))

theorem bfw : Duo |h-k| 27 (fw t h) (fw t k) := by
  simp only [fw,div_eq_mul_inv,mul_inv_rev,one_mul]
  exact two.flip ⊗ᵈ bW t hh hk ⊗ᵈ (qi t hh hk ⊕ᵈ bq ⊗ᵈ (ki t hh hk ⊗ᵈ mi))

theorem du (i : Bool) : Duo |h-k| 77 (ang.du i t h) (ang.du i t k) := by
  cases i
  · rw [(horizontal t hh).1,(horizontal t hk).1]
    exact bfw t hh hk ⊗ᵈ bjac t hh hk
  · rw [(vertical t hh).1,(vertical t hk).1]
    exact ((brad t hh hk).flip ⊗ᵈ bU t hh hk).grow (by decide)

theorem dw (i : Bool) : Duo |h-k| 77 (ang.dw i t h) (ang.dw i t k) := by
  cases i
  · rw [(horizontal t hh).2,(horizontal t hk).2]
    exact (bfu t hh hk).flip ⊗ᵈ bjac t hh hk
  · rw [(vertical t hh).2,(vertical t hk).2]
    exact ((brad t hh hk).flip ⊗ᵈ bW t hh hk).grow (by decide)

theorem dx (i : Bool) : Duo |h-k| 79 (ang.dx i t h) (ang.dx i t k) :=
  bc ⊗ᵈ du t hh hk i ⊕ᵈ be ⊗ᵈ dw t hh hk i

theorem dy (i : Bool) : Duo |h-k| 79 (ang.dy i t h) (ang.dy i t k) :=
  be.flip ⊗ᵈ du t hh hk i ⊕ᵈ bc ⊗ᵈ dw t hh hk i

theorem dq (i : Bool) : Duo |h-k| 84 (ang.dq i t h) (ang.dq i t k) :=
  two.flip ⊗ᵈ (bU t hh hk ⊗ᵈ du t hh hk i ⊕ᵈ bW t hh hk ⊗ᵈ dw t hh hk i)

theorem dk (i : Bool) : Duo |h-k| 87 (ang.dk i t h) (ang.dk i t k) :=
  two.flip ⊗ᵈ (bp ⊗ᵈ bU t hh hk ⊗ᵈ du t hh hk i ⊕ᵈ bq ⊗ᵈ bW t hh hk ⊗ᵈ dw t hh hk i)

end Bound

end
end Full77.Touch
