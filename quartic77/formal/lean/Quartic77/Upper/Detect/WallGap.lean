import Quartic77.Upper.Detect.WallSpot
import Quartic77.Upper.Detect.Kernels
import Quartic77.Exterior.RingBase

/-! Extend the wall primitive transversely to match both components of the period form. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
open Tau (P nx ny diff den)
open Quartic77.Fixed.Dyadic.ChordForm (wallPsi)
variable {x y F : ℝ}

def potW (x y : ℝ) := Ring77.wallPot x+L y*P ny false x (-d)
def pullW (x y a b : ℝ) := Ψ x (-d) a b+L y*diff true ny false x (-d)*a

theorem Area.wallXid (h : Area x (-d)) : P nx false x (-d)=wallPsi x := by
  rw [h.xval]
  unfold Ψ wallPsi
  rw [show U 1 0=c by simp [U,Fixed.Aux.U],show W 1 0=e by simp [W,Fixed.Aux.W]]
  rfl

theorem wall_der {x y : ℝ → ℝ} {t a b : ℝ} (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (h : Area (x t) (-d)) :
    HasDerivAt (fun i => potW (x i) (y i)) (pullW (x t) (y t) a b) t := by
  have hw := (Ring77.wallPot_der h.qp h.kn).comp t hx
  have hd : HasDerivAt (fun u => P ny false u (-d)) (diff true ny false (x t) (-d)) (x t) :=
    (ny.dx false (x t) (-d)).div (den.dx false (x t) (-d)) ((dec_pos _).trans_le (h.denB false)).ne'
  apply (hw.add ((hy.add_const d).mul (hd.comp t hx))).congr_deriv
  rw [pullW,←h.pull,←h.wallXid]
  simp only [comp_apply,L,Clear.L,Fixed.Aux.L];ring

theorem Area.nyB (h : Area x y) : |P ny false x y| ≤ 10^160000 :=
  (h.self.comp h h Pair.keys.2.2.2.2.2 false false).fst
theorem Area.nxB (h : Area x y) : |P nx false x y| ≤ 10^160000 :=
  (h.self.comp h h Pair.keys.2.2.2.2.1 false false).fst

theorem Area.derB (h : Area x y) : |diff true ny false x y| ≤ 10^160000 := by
  have hb : fits (Tau.numer true ny) ∧ cost (Tau.numer true ny) ≤ 1000 := by decide +kernel
  have hn := ((h.self.duo (Tau.numer true ny) hb.1 false false).grow hb.2).fst
  have hd : dec 150000 ≤ |den.val false x y^2| := by
    rw [abs_of_nonneg (sq_nonneg _),show dec 150000=(dec 75000)^2 from dec_mul 75000 2]
    exact pow_le_pow_left₀ (dec_pos _).le (h.denB false) _
  exact (quotient hn hd).trans (order (by decide))

theorem wall_match (h : Spot F x y) (hg : |L y| ≤ clip) (a b : ℝ) :
    |pullW x y a b-Fixed.Aux.theta x y a b| ≤ dec 1000000*(|a|+|b|) := by
  have ht := h.matching (n:=39840000) (h.wall hg) (h.wallpair hg) a b
  rw [abs_sub_comm] at ht
  have hd : |L y*diff true ny false x (-d)| ≤ dec 39840000 := (hg ⊗ᵦ (h.wall hg).derB).trans
    (by rw [mul_comm];exact small (by decide))
  have he : |a| ≤ |a|+|b| := le_add_of_nonneg_right (abs_nonneg b)
  rw [pullW,add_sub_right_comm]
  refine (ht ⊕ᵦ hd ⊗ᵦ he).trans ?_
  rw [←add_mul,←two_mul]
  exact mul_le_mul_of_nonneg_right (two_dec (by decide)) (by positivity)
end Detect

end
end Quartic77.Upper
