import Quartic77.Upper.Jet

/-! Bounding the change of primitive when a contact point moves. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

namespace Ell
open Clear
open EllipseRef77 (zu zw A)
open Set MeasureTheory
local notation "a₀" => (Data.a0:ℝ)
local notation "a₁" => (Data.a1:ℝ)
local notation "a₂" => (Data.a2:ℝ)
local notation "a₃" => (Data.a3:ℝ)
local notation "a₄" => (Data.a4:ℝ)
local notation "a₅" => (Data.a5:ℝ)

theorem close_band {j : Bool} (hx : close j x) (hy : |L y| ≤ cut) :
    Disk x y ∧ |K x y| ≤ 1/10000 := by
  have he := hx.gap (hy.trans (by linarith only [cut_le]))
  unfold Q at he
  rw [Chart.Q_formula] at he
  have hd : Disk x y := by unfold Disk;linarith only [he]
  have ha : |xx| ≤ 3 := by rw [abs_le];constructor <;> linarith only [xx_b.1,xx_b.2]
  have hm (i : Bool) : |x-root i| ≤ 4 := by
    cases i <;> rw [abs_le] <;> constructor <;>
      linarith only [(abs_le.mp hd.left).1,(abs_le.mp hd.left).2,r₀.1,r₀.2,r₁.1,r₁.2]
  have hK : |K x (-d)| ≤ 12/10^6 := by
    rw [factor]
    have hb := hm true
    rw [abs_sub_comm] at hb
    unfold close at hx
    cases j
    · exact (ha ⊗ᵦ hx ⊗ᵦ hb).trans (by norm_num)
    · rw [abs_sub_comm] at hx
      exact (ha ⊗ᵦ hm false ⊗ᵦ hx).trans (by norm_num)
  have hs := shift_cut hd
  rw [abs_sub_comm] at hs
  exact ⟨hd,by linarith only [hs,hK,hy,cut_le,abs_sub_abs_le_abs_sub (K x y) (K x (-d))]⟩

theorem contact_error {k : Bool} (hx : |x-root k| ≤ 51*cut) (hy : |L y| ≤ cut) :
    |prim x y-prim (root k) (-d)| ≤ 10^10*cut := by
  let X := fun t : ℝ => root k+(x-root k)*t
  let Y := fun t : ℝ => -d+L y*t
  let F := fun t => prim (X t) (Y t)
  let G := fun t => grad (X t) (Y t) (x-root k) (L y)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    apply differential
    · simpa only [mul_one] using ((hasDerivAt_id t).const_mul (x-root k)).const_add (root k)
    · simpa only [mul_one] using ((hasDerivAt_id t).const_mul (L y)).const_add (-d)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G (show (0:ℝ) < 1 by norm_num)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hu : F 1 = prim x y := by unfold F X Y L Fixed.Aux.L;congr 1 <;> ring
  have hv : F 0 = prim (root k) (-d) := by simp only [F,X,Y,mul_zero,add_zero]
  rw [hu,hv,sub_zero,div_one] at he
  have hb : |t| ≤ 1 := by rw [abs_of_pos ht.1];exact ht.2.le
  have hx' : close k (X t) := by
    unfold close X
    rw [add_sub_cancel_left]
    exact (hx ⊗ᵦ hb).trans (by linarith only [cut_le])
  have hy' : |L (Y t)| ≤ cut := by
    rw [show L (Y t) = L y*t by unfold Y L Fixed.Aux.L;ring]
    exact (hy ⊗ᵦ hb).trans_eq (mul_one _)
  obtain ⟨hj,hk⟩ := close_band hx' hy'
  rw [←he]
  have hh := extend_bound (grad_linear (X t) (Y t) (x-root k) (L y)) (fun h => grad_size hj h hk)
  exact hh.trans (by linarith only [hx,hy,cut_pos])

end Ell

end
end Quartic77.Upper
