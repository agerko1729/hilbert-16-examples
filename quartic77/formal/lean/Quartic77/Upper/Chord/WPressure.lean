import Quartic77.Upper.Chord.WGeometry
import Quartic77.Model.Pressure

/-! # Smoothness and decomposition of the period form on the extended rectangle -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "a₁" => (Data.a1:ℝ)
local notation "a₄" => (Data.a4:ℝ)
local notation "a₅" => (Data.a5:ℝ)
local notation "g" => (Data.g:ℝ)
local notation "U" => Fixed.Aux.U
local notation "W" => Fixed.Aux.W

variable {x y : ℝ}

theorem Near.Dn (h : Near x y) : D x y ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.chart.2.2.1)
theorem Near.Rn (h : Near x y) : Ry x y ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.chart.2.2.2.2)
theorem Near.Fn (h : Near x y) : Fy x y ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.fy)

theorem Near.psi (h : Near x y) (a b : ℝ) :
    ChordForm.psi x (U x y) (W x y) (U a b) (W a b) =
      a*B x y + A x y*(Fx x y*a + Fy x y*b) := by
  rw [ChordForm.psi,df_eq _ _ h.chart.1.ne' h.chart.2.1.ne',omega_eq]
  change (_-_) / D x y = _
  unfold A B Fx Fy
  field_simp [h.Dn,h.Rn]
  ring

theorem Near.wall_psi (h : Near x wall) :
    ChordForm.wallPsi x = B x wall + A x wall*Fx x wall := by
  have hu : U 1 0 = c := by unfold Fixed.Aux.U;ring
  have hw : W 1 0 = e := by unfold Fixed.Aux.W;ring
  have hs := h.psi 1 0
  rw [hu,hw,one_mul,mul_one,mul_zero,add_zero] at hs
  exact hs

theorem Near.smooth (h : Near x y) : ContDiffAt ℝ 1 (uncurry A) (x,y) ∧
    ContDiffAt ℝ 1 (uncurry B) (x,y) ∧ ContDiffAt ℝ 1 (uncurry Fx) (x,y) := by
  have hu : ContDiffAt ℝ 1 (uncurry U) (x,y) := by unfold Fixed.Aux.U uncurry;fun_prop
  have hw : ContDiffAt ℝ 1 (uncurry W) (x,y) := by unfold Fixed.Aux.W uncurry;fun_prop
  have hz : ContDiffAt ℝ 1 (uncurry Q) (x,y) := (contDiffAt_const.sub (hu.pow 2)).sub (hw.pow 2)
  have hk : ContDiffAt ℝ 1 (uncurry K) (x,y) :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hu.pow 2))).sub (contDiffAt_const.mul (hw.pow 2))
  have hd : ContDiffAt ℝ 1 (uncurry D) (x,y) := hz.mul hk
  have hrx : ContDiffAt ℝ 1 (uncurry Rx) (x,y) := by
    change ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Rx z.1 z.2) (x,y)
    simp only [rx_eq]; fun_prop
  have hry : ContDiffAt ℝ 1 (uncurry Ry) (x,y) := by
    change ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Ry z.1 z.2) (x,y)
    simp only [ry_eq]; fun_prop
  have hv : ContDiffAt ℝ 1 (uncurry V) (x,y) := hz.mul (hw.sub (contDiffAt_const.mul hu))
  have hmu : ContDiffAt ℝ 1 (uncurry mu) (x,y) := by
    unfold uncurry mu Fixed.Aux.A2; fun_prop
  have hmw : ContDiffAt ℝ 1 (uncurry mw) (x,y) := by
    unfold uncurry mw Fixed.Aux.A1; fun_prop
  have hx : ContDiffAt ℝ 1 (uncurry mx) (x,y) :=
    (contDiffAt_const.mul hmu).add (contDiffAt_const.mul hmw)
  have hy : ContDiffAt ℝ 1 (uncurry my) (x,y) :=
    (contDiffAt_const.mul hmu).add (contDiffAt_const.mul hmw)
  have ht : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Fixed.Aux.T z.1) (x,y) := by unfold Fixed.Aux.T; fun_prop
  exact ⟨((contDiffAt_const.mul hy).div hry h.Rn).sub (ht.div hd h.Dn),
    (hx.sub ((hy.mul hrx).div hry h.Rn)).div hd h.Dn,
    hrx.div (contDiffAt_const.mul hd) (mul_ne_zero (by norm_num) h.Dn)⟩


end
end Quartic77.Chord.Wide
