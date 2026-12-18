import Quartic77.Upper.Low.Right
import Quartic77.Upper.Exterior.LowWhole

/-! # Relative sizes of the right minor and the whole period -/
namespace Lower77.Low
open Set Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
open Low77 (weight X)
open Peak77.Nominal (minor upper wD_cont flux_int)
noncomputable section
set_option autoImplicit false
variable {F z a b i o : ℝ}

theorem Site.outerKmax (h : Site true F i o) (hz : Q o ≤ z) : kAt F z ≤ 5 := by
  have hp := h.out.pos.trans_le hz
  have hv := div_le_div_of_nonneg_left (Real.exp_pos F).le h.out.pos hz
  have hu := pow_le_pow_left₀ (by positivity) hv 2789
  rw [←ratio F hp,h.out.rat] at hu
  exact hu.trans h.far.Kbounds.2

theorem Site.minorW (h : Site true F i o) :
    weight F * (∫ z in Q o..Q i,wD F z) ≤ 2*Q i^2788 := by
  have he : Q i ∈ edgeBand := ⟨h.inn.pos.le,h.near.right⟩
  have hh := primitive_bound (j:=false) h.out.pos h.order he
    ((integrable (fun _ hv => wD_cont F hv) h.out.pos h.inn.pos).const_mul (weight F))
    (fun z hz => by
      have hs : z ∈ edgeBand := ⟨h.out.pos.le.trans hz.1,hz.2.trans he.2⟩
      have hl := low_flux false hs
      have hw : wAbs F z ≤ 2 := by
        unfold wAbs
        apply Real.sqrt_le_iff.mpr
        refine ⟨by norm_num,(div_le_iff₀ delta_pos).mpr ?_⟩
        linarith only [gap.1,h.outerKmax hz.1,
          mul_le_of_le_one_right (by linarith only [pq.1] : 0 ≤ p) (small_unit hs).2]
      rw [w_eq (h.out.pos.trans_le hz.1)]
      exact ⟨mul_nonneg (Real.sqrt_nonneg _) hl,mul_le_mul_of_nonneg_right hw hl⟩)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.2

theorem nearby.rightAtom (h : nearby true i) : -2 ≤ Low.atom i := by
  have hz : Q i ∈ edgeBand := ⟨by linarith only [h.Qrange.1],h.right⟩
  have hu := h.coord true
  have hw := h.coord false
  simp only [sg,if_true,one_mul] at hu hw
  have he := (low_pol true hz).2
  simp only [if_true] at he
  rw [atom_eq]
  linarith only [mul_nonneg (show 0 ≤ X false i by linarith only [hw.1]) (low_pol false hz).1,
    mul_le_mul hu.2 he (low_pol true hz).1 (by norm_num),h.core.2]

theorem Site.raw (h : Site true F i o) : -(5*Q i^2788) ≤ weight F*minor F i o := by
  have hm := (minorU F h.out.pos h.order ⟨h.inn.pos.le,h.near.right⟩).1
  have hp := Low77.weight_pos F
  rw [h.wall_eq,flux_int F h.out.pos h.inn.pos,boundary]
  linarith only [mul_nonneg hp.le hm,h.minorW,
    mul_le_mul_of_nonneg_left h.near.rightAtom (pow_nonneg h.inn.pos.le 2788),
    mul_le_mul_of_nonneg_right (abs_le.mp h.cut_gap).1 hp.le,h.innerPow,hp]

theorem Site.right_small (h : Site true F i o) : -2*(weight F*minor F i o) ≤ (1/10:ℝ)^3090 := by
  have he : 10*(1/20:ℝ)^2788 ≤ (1/10:ℝ)^3090 := by
    rw [div_pow,div_pow,one_pow,one_pow,←mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show 10*(10:ℤ)^3090 ≤ 20^2788 by decide +kernel)
  refine le_trans ?_ he
  have hm := pow_le_pow_left₀ h.inn.pos.le h.near.right 2788
  calc
    _ ≤ 10*Q i^2788 := by linarith only [h.raw]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

open Peak77.Whole (scale scale_pos period_eq below_large low_bound)
theorem scale_le (F : ℝ) : scale F ≤ weight F := by
  have hv : 1 ≤ q/delta := (le_div_iff₀ delta_pos).mpr (by linarith only [pq.2.2.1,gap.2])
  have hu := Real.sqrt_le_sqrt hv
  rw [Real.sqrt_one] at hu
  exact div_le_self (Real.exp_pos _).le (by linarith only [hu])

theorem whole (hf : Domain F) (ht : Turns F a b) : (1/10:ℝ)^3090 ≤ -weight F*upper F a b := by
  have hp := below_large (hf.upper.trans low_bound)
  rw [period_eq ht,neg_mul,←mul_neg] at hp
  have hn : 0 ≤ -upper F a b :=
    nonneg_of_mul_nonneg_right ((pow_nonneg (by norm_num) _).trans hp) (scale_pos F)
  rw [neg_mul,←mul_neg]
  exact hp.trans (mul_le_mul_of_nonneg_right (scale_le F) hn)

theorem Site.compare (h : Site true F i o) (ht : Turns F a b) : upper F a b ≤ 2*minor F i o := by
  have he := h.right_small.trans (whole h.band ht)
  exact le_of_mul_le_mul_left (by linarith only [he]) (Low77.weight_pos F)

end
end Lower77.Low
