import Quartic77.Upper.TouchFlow
import Quartic77.Upper.Clearing

/-! Uniform estimates for regular components of the pulled-back form. -/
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

theorem bou : Duo |h-k| 23 (ou (U t h) (W t h)) (ou (U t k) (W t k)) :=
  bQ t hh hk ⊗ᵈ (ba2 ⊗ᵈ bW t hh hk ⊖ᵈ ba5 ⊗ᵈ bU t hh hk) ⊗ᵈ bU t hh hk ⊖ᵈ (ba3 ⊕ᵈ ba4 ⊗ᵈ bQ t hh hk ⊕ᵈ ba5 ⊗ᵈ (bQ t hh hk).sq)

theorem bow : Duo |h-k| 23 (ow (U t h) (W t h)) (ow (U t k) (W t k)) :=
  bQ t hh hk ⊗ᵈ (ba2 ⊗ᵈ bW t hh hk ⊖ᵈ ba5 ⊗ᵈ bU t hh hk) ⊗ᵈ bW t hh hk ⊕ᵈ (ba0 ⊕ᵈ ba1 ⊗ᵈ bQ t hh hk ⊕ᵈ ba2 ⊗ᵈ (bQ t hh hk).sq)

theorem curlB : Duo |h-k| 45 (curl (U t h) (W t h)) (curl (U t k) (W t k)) :=
  two ⊗ᵈ bU t hh hk ⊗ᵈ (bK t hh hk ⊕ᵈ bp ⊗ᵈ bQ t hh hk) ⊗ᵈ bow t hh hk ⊖ᵈ two ⊗ᵈ bW t hh hk ⊗ᵈ (bK t hh hk ⊕ᵈ bq ⊗ᵈ bQ t hh hk) ⊗ᵈ bou t hh hk ⊖ᵈ bQ t hh hk
    ⊗ᵈ bK t hh hk ⊗ᵈ (bU t hh hk ⊗ᵈ (two ⊗ᵈ ba1 ⊕ᵈ five ⊗ᵈ ba2 ⊗ᵈ bQ t hh hk) ⊕ᵈ bW t hh hk ⊗ᵈ (two ⊗ᵈ ba4 ⊕ᵈ five
    ⊗ᵈ ba5 ⊗ᵈ bQ t hh hk))

theorem cur : Duo |h-k| 149 (ang.cur t h) (ang.cur t k) := by
  rw [ang_good.cur_eq t hh,ang_good.cur_eq t hk, turn t hh,turn t hk]
  simp only [div_eq_mul_inv,←inv_pow]
  exact bjac t hh hk ⊗ᵈ curlB t hh hk ⊗ᵈ (abi t hh hk).sq

theorem bn (i : Bool) : Duo |h-k| 129 (ang.n i t h) (ang.n i t k) := by
  simp only [Rays.n,div_eq_mul_inv]
  exact (bou t hh hk ⊗ᵈ du t hh hk i ⊕ᵈ bow t hh hk ⊗ᵈ dw t hh hk i) ⊗ᵈ abi t hh hk

theorem mu (i : Bool) : Duo |h-k| 130 (ang.mu i t h) (ang.mu i t k) := by
  simp only [Rays.mu,div_eq_mul_inv]
  exact bn t hh hk i ⊖ᵈ bg ⊗ᵈ dk t hh hk i ⊗ᵈ abi t hh hk

theorem shift : Duo |h-k| 24 (ang.shift t h) (ang.shift t k) := by
  simp only [Rays.shift,div_eq_mul_inv]
  exact (buU ⊗ᵈ bU t hh hk ⊕ᵈ buW ⊗ᵈ bW t hh hk) ⊗ᵈ ki t hh hk

theorem ds (i : Bool) : Duo |h-k| 130 (ang.ds i t h) (ang.ds i t k) := by
  simp only [Rays.ds,div_eq_mul_inv]
  exact (buU ⊗ᵈ du t hh hk i ⊕ᵈ buW ⊗ᵈ dw t hh hk i ⊖ᵈ shift t hh hk ⊗ᵈ dk t hh hk i) ⊗ᵈ ki t hh hk

theorem corr (i : Bool) : Duo |h-k| 129 (ang.corr i t h) (ang.corr i t k) := by
  simp only [Rays.corr,div_eq_mul_inv]
  exact (bW t hh hk ⊗ᵈ (br0 ⊕ᵈ br1 ⊗ᵈ bQ t hh hk ⊕ᵈ br2 ⊗ᵈ bK t hh hk) ⊗ᵈ du t hh hk i ⊕ᵈ bU t hh hk ⊗ᵈ (bs0 ⊕ᵈ bs1 ⊗ᵈ bQ t hh hk ⊕ᵈ bs2 ⊗ᵈ bK t hh hk) ⊗ᵈ dw t hh hk i) ⊗ᵈ abi t hh hk

theorem ev : Duo |h-k| 18 (ang.ev t h) (ang.ev t k) := by
  simp only [Rays.ev,div_eq_mul_inv]
  exact (bg).flip ⊗ᵈ bm ⊗ᵈ qi t hh hk

theorem x3 : Duo |h-k| 17 (x t h^3) (x t k^3) := by
  simp only [show (3:ℕ)=2+1 from rfl,pow_add,pow_one]
  exact (bx t hh hk).sq ⊗ᵈ bx t hh hk

theorem x4 : Duo |h-k| 23 (x t h^4) (x t k^4) := by
  simp only [show (4:ℕ)=3+1 from rfl,pow_add,pow_one]
  exact x3 t hh hk ⊗ᵈ bx t hh hk

theorem x5 : Duo |h-k| 29 (x t h^5) (x t k^5) := by
  simp only [show (5:ℕ)=4+1 from rfl,pow_add,pow_one]
  exact x4 t hh hk ⊗ᵈ bx t hh hk

theorem bt : Duo |h-k| 32 (Aux.T (x t h)) (Aux.T (x t k)) :=
  bt0 ⊕ᵈ bt1 ⊗ᵈ bx t hh hk ⊕ᵈ bt3 ⊗ᵈ x3 t hh hk ⊕ᵈ bt5 ⊗ᵈ x5 t hh hk

theorem bb : Duo |h-k| 25 (Aux.b (x t h)) (Aux.b (x t k)) :=
  (bt5).flip ⊗ᵈ x4 t hh hk

theorem tp : Duo |h-k| 28 (Quartic77.Upper.Clear.tp (x t h)) (Quartic77.Upper.Clear.tp (x t k)) :=
  bt1 ⊕ᵈ bt3 ⊗ᵈ three ⊗ᵈ (bx t hh hk).sq ⊕ᵈ bt5 ⊗ᵈ five ⊗ᵈ x4 t hh hk

end Bound

end
end Full77.Touch
