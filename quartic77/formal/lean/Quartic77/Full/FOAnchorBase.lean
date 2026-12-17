import Quartic77.Full.FOSamples
import Quartic77.Full.FOSizeBox
import Quartic77.Full.FOModelResidual

/-! # Validating the radial anchor at the tangency direction -/
namespace Full77.Table.Box
open MidChord.Poly (atZ atZ_ev)
open Level (S Sp atT)
set_option autoImplicit false

def Centered (P : Table.Box) : Prop :=
  P.lo+P.hi = 0 ∧ |atZ (atT P.L 0) 0 - S| * 10^560 ≤ S
  deriving Decidable

noncomputable section
variable {P : Table.Box}

theorem Centered.exact (h : P.Centered) : P.real.t 0 = 0 := by
  have he : (P.lo:ℝ)+P.hi = 0 := by exact_mod_cast h.1
  change ((P.lo:ℝ)/128+(P.hi:ℝ)/128)/2+P.real.i*0 = 0
  linarith only [he]

theorem Centered.initial (h : P.Centered) : |P.real.lam 0 0-1| ≤ CertReal.tol := by
  have he : |(atZ (atT P.L 0) 0:ℝ)-(S:ℝ)| * 10^560 ≤ S := by
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_abs,Int.cast_pow,Int.cast_ofNat] using
      (Int.cast_le (R:=ℝ)).mpr h.2
  have hl : P.real.lam 0 0 = (atZ (atT P.L 0) 0:ℝ)/(S:ℝ) := by
    have ha := Level.val_at P.L 0 (0:ℤ)
    rw [atZ_ev] at ha
    simpa only [Int.cast_zero,real] using ha
  rw [hl,← div_self Sp.ne',← sub_div,abs_div,abs_of_pos Sp,CertReal.tol,
    div_le_div_iff₀ Sp (by positivity),one_mul]
  exact he

theorem Centered.anchor (h : P.Centered) (sz : P.Sized) (ok : Anchors P) : P.real.Anchor 0 := by
  have hz : (0:ℝ) ∈ CertReal.span := by norm_num [CertReal.span]
  refine ⟨hz,h.exact,h.initial,?_⟩
  have hb := (sz.bound hz).anchor
  have he (k : ℕ) (hk : k < 24) : |P.real.anchor 0 k| ≤ 1/10^610 := by
    simpa only [Int.cast_natCast] using P.anchor_node (k:ℤ) (ok k hk)
  intro w hw
  exact (hb.verify le_rfl he (by rw [abs_of_nonneg hw.1]; exact hw.2)).val

#print axioms Centered.anchor
end
end Full77.Table.Box
