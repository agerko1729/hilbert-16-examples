import Quartic77.Full.FOModelNode
import Quartic77.Full.FOPackedMul

/-! # Jacobian, affine angle and samples of the height polynomials -/
namespace Full77.Table
open Packed MidChord
open Packed.Model (Fits)
noncomputable section
set_option autoImplicit false
variable {s : ℝ}

theorem mark_fits (k : ℤ) : Fits s (mark k) ((k:ℝ)/256) := by
  have he : (S:ℝ) = (Pack.unit 2232:ℝ)*256 := by
    have h : S = Pack.unit 2232*256 := by
      change Pack.unit 2240 = _
      rw [show 2240 = 2232+8 by decide,Pack.unit_add,show Pack.unit 8=256 by decide]
    exact_mod_cast h
  unfold mark
  apply Fits.literal
  rw [Int.cast_zero,he,Int.cast_mul,show
    (Pack.unit 2232:ℝ)*256*((k:ℝ)/256)-(Pack.unit 2232:ℝ)*(k:ℝ) = 0 by ring,abs_zero]

private lemma exact_code (k : ℤ) : Fits s (Model.literal k 0) ((k:ℝ)/Level.S) := by
  apply Fits.literal
  change |(Level.S:ℝ)*((k:ℝ)/Level.S)-k| ≤ ((0:ℤ):ℝ)
  rw [mul_div_cancel₀ _ Level.Sp.ne',sub_self,abs_zero,Int.cast_zero]

private lemma at0 (p : Level.Rows) : Level.val p 0 = fun w => Poly.ev (Level.atT p 0) w/Level.S :=
  funext fun w => by simpa only [Int.cast_zero] using Level.val_at p 0 w

theorem atZero_fits (p : Level.Rows) (k : ℤ) : Fits s (atZero p k) (Level.val p 0 k) := by
  rw [at0]
  dsimp only
  rw [Poly.atZ_ev]
  exact exact_code _

theorem atZero_dy (p : Level.Rows) (k : ℤ) :
    Fits s (Model.literal (Poly.atZ (Poly.diff (Level.atT p 0)) k) 0) (d2 (Level.val p) 0 k) := by
  have he := ((Poly.ev_der (Level.atT p 0) (k:ℝ)).div_const (Level.S:ℝ)).deriv
  rw [d2,at0,he,Poly.atZ_ev]
  exact exact_code _

theorem dx_fits (p : Level.Rows) (k : ℤ) : Fits s (fastNode (Level.dx p) k) (d1 (Level.val p) s k) := by
  rw [Level.d1_val]
  exact fastNode_fits _ _ _

theorem Box.i_fits (P : Box) : Fits s P.i P.real.i := by
  rw [show P.real.i = ((P.hi-P.lo:ℤ):ℝ)/256 by
    simp only [Box.real,CertReal.Box.i,Int.cast_sub]; ring]
  exact mark_fits _

theorem Box.center_fits (P : Box) : Fits s (mark (P.lo+P.hi)) (P.real.t 0) := by
  rw [show P.real.t 0 = ((P.lo+P.hi:ℤ):ℝ)/256 by
    simp only [Box.real,CertReal.Box.t,Int.cast_add,mul_zero,add_zero]; ring]
  exact mark_fits _

theorem Box.t_fits (P : Box) (hs : |s| ≤ 1) : Fits s P.t (P.real.t s) := by
  rw [show P.real.t s = P.real.t 0 + P.real.i*s by unfold CertReal.Box.t; ring]
  exact P.center_fits.add (P.i_fits.mul Fits.var hs)

end
end Full77.Table
