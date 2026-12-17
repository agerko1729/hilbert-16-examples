import Quartic75.Medium.MCIntegrandJet
import Quartic75.Medium.MCIntegrandBase

/-! # Differentiating the exponent, radicals and reciprocals -/
namespace MidChord.Dens
noncomputable section
set_option autoImplicit false

def Low (f : FN) (n : ℝ) := ∀ p, Valid p → 1/n ≤ f p

variable {a b c n : ℝ} {f : FN}

theorem Low.pos (hl : Low f n) (hn : 0 < n) (p : Pt) (hp : Valid p) : 0 < f p :=
  (one_div_pos.mpr hn).trans_le (hl p hp)

theorem Low.inv (hl : Low f n) (hn : 0 < n) : Size (fun p => (f p)⁻¹) n := by
  intro p hp
  have h := hl.pos hn p hp
  rw [abs_of_pos (inv_pos.mpr h), ← one_div, div_le_iff₀ h, mul_comm]
  exact (div_le_iff₀ hn).mp (hl p hp)

private theorem inv_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y⁻¹) (-(x⁻¹*x⁻¹)) x := by
  rw [← pow_two, inv_pow]
  exact hasDerivAt_inv hx.ne'

theorem One.inv (h : One f a b) (hn : 0 < n) (hl : Low f n) :
    One (fun p => (f p)⁻¹) n (n*n*b) := by
  have hv := hl.inv hn
  refine h.comp (u := fun y => y⁻¹) hv (fun p hp => inv_der (hl.pos hn p hp)) ?_
  intro p hp
  rw [abs_neg]
  exact prod (hv p hp) (hv p hp)

namespace Two

theorem inv (h : Two f a b c) (hn : 0 < n) (hl : Low f n) :
    Two (fun p => (f p)⁻¹) n (n*n*b) (2*n^3*b^2+n^2*c) := by
  have hp := h.one.inv hn hl
  have h' := h.comp (u := fun y => y⁻¹) (hl.inv hn)
    (fun p hv => inv_der (hl.pos hn p hv)) (hp.mul hp).neg
  exact h'.mono le_rfl le_rfl (le_of_eq (by ring))

theorem exp (h : Two f a b c) (hs : Size (fun p => Real.exp (f p)) 1) :
    Two (fun p => Real.exp (f p)) 1 b (b^2+c) := by
  have hp := h.one.comp (u := Real.exp) hs (fun p _ => Real.hasDerivAt_exp (f p)) hs
  have hh := h.comp (u := Real.exp) hs (fun p _ => Real.hasDerivAt_exp (f p)) hp
  exact hh.mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

theorem log (h : Two f a b c) (hl : Low f 10) (hu : Size f 1) :
    Two (fun p => Real.log (f p)) 10 (10*b) (100*b^2+10*c) := by
  have hv : Size (fun p => Real.log (f p)) 10 := by
    intro p hp
    have hf := hl.pos (by norm_num) p hp
    have hh := le_of_abs_le (hl.inv (by norm_num) p hp)
    rw [abs_le]
    constructor
    · linarith only [hh,Real.one_sub_inv_le_log_of_pos hf]
    · linarith only [le_of_abs_le (hu p hp),Real.log_le_sub_one_of_pos hf]
  have hd := h.comp (u := Real.log) hv
    (fun p hp => Real.hasDerivAt_log (hl.pos (by norm_num) p hp).ne') (h.one.inv (by norm_num) hl)
  exact hd.mono le_rfl le_rfl (le_of_eq (by ring))

theorem sqrt (h : Two f a b c) (hl : Low f 10000) (hu : Size f 1) :
    Two (fun p => Real.sqrt (f p)) 1 (100*b) (10^6*b^2+100*c) := by
  let g := fun p => Real.sqrt (f p)
  have h₀ (p : Pt) (hp : Valid p) : 1/100 ≤ g p ∧ g p ≤ 1 :=
    rad ⟨hl p hp,le_of_abs_le (hu p hp)⟩
  have hg : Low g 100 := fun p hp => (h₀ p hp).1
  have h₁ : Size g 1 := fun p hp => by
    rw [abs_of_pos (hg.pos (by norm_num) p hp)]
    exact (h₀ p hp).2
  have hd (p : Pt) (hp : Valid p) : HasDerivAt Real.sqrt ((1/2)*(g p)⁻¹) (f p) := by
    apply (Real.hasDerivAt_sqrt (hl.pos (by norm_num) p hp).ne').congr_deriv
    dsimp only [g]
    rw [one_div,mul_inv_rev]
    ring
  have hhalf := One.const (show |(1/2:ℝ)| ≤ 1 by norm_num)
  have hi := hg.inv (by norm_num)
  have hv : Size (fun p => (1/2)*(g p)⁻¹) 100 := by
    intro p hp
    simpa only [one_mul] using prod (hhalf.val p hp) (hi p hp)
  have hp := h.one.comp (u := Real.sqrt) h₁ hd hv
  have hh := h.comp (u := Real.sqrt) h₁ hd (hhalf.mul (hp.inv (by norm_num) hg))
  exact hh.mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

end Two
end
end MidChord.Dens
