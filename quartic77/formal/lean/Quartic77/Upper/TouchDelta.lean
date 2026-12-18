import Quartic77.Upper.TouchRate
import Quartic77.Upper.TouchBend
import Quartic77.Upper.TouchReference

/-! Compare the transformed rates including the one-sided singular term. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic77.Upper.Clear (dec dec_pos dec_le dec_add small)
open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
local notation "δ" => dec 1000
theorem unit.recip {u : ℝ} (hu : unit u) : Duo δ 3 u⁻¹ 1 := by
  have hm : Duo δ 1 u 1 := ⟨hu.size.trans (by norm_num),by norm_num,
    hu.trans (le_mul_of_one_le_left (dec_pos _).le (by norm_num))⟩
  have ht := hm.inv (i:=1) ((by norm_num : (1:ℝ)/10^1 ≤ 9/10).trans hu.range.1) (by norm_num)
  rw [inv_one] at ht
  exact ht

variable (t : ℝ) {h : ℝ} (hh : h ∈ band) (hl : 0 < L t h) (hv : |h| ≤ dec 3999)
include hv
theorem retag {n : ℕ} {u v : ℝ} (h' : Duo |h-ref| n u v) : Duo δ n u v :=
  ⟨h'.fst,h'.snd,h'.sub.trans
    (mul_le_mul_of_nonneg_left ((shift_size hv).trans (dec_le (by decide))) (by positivity))⟩

include hh hl
theorem vel : Duo δ 0 (speed t h) 0 := by
  have hd := speed_size t hh hl hv
  constructor
  · exact hd.trans ((cent (by decide)).trans (by norm_num))
  · norm_num
  · simpa only [sub_zero,pow_zero,one_mul] using hd

theorem smooth_gap' : Duo δ 210 (smooth t h) (χ false t ref) := by
  have a := retag hv (Bound.chi t hh rb false)
  have c := retag hv (Bound.chi t hh rb true)
  have s := (a.plus (c.prod (vel t hh hl hv))).prod ((bu t hh).recip.prod (ru t hh).recip)
  simp only [mul_zero,add_zero,mul_one] at s
  simp only [smooth,div_eq_mul_inv,mul_inv_rev]
  exact s.grow (by decide)

theorem kappa_gap : Duo δ 210 (coeffZ t h) (ka t ref) := by
  have a := retag hv (Bound.bka t hh rb)
  have c := Duo.const (dec_pos 1000).le (vertK t hh)
  have s := (a.plus (c.prod (vel t hh hl hv))).prod ((bu t hh).recip.sq)
  simp only [mul_zero,add_zero,one_pow,mul_one] at s
  simp only [coeffZ,div_eq_mul_inv,←inv_pow]
  exact s.grow (by decide)

theorem coeffZ_neg (hc : L t h ≤ dec 2400) : coeffZ t h ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hi := ka_negative t hh (box t hh hl hc hv)
  have hj : |d2 κ t h*speed t h| ≤ dec 324 :=
    ((vertK t hh) ⊗ᵦ speed_size t hh hl hv).trans (small (by decide))
  linarith only [hi,(abs_le.mp hj).2]

theorem singular_gap : -dec 500 ≤ (Z t h-Z t ref)*coeffZ t h := by
  have hi := (kappa_gap t hh hl hv).fst
  have hg : δ*10^210 ≤ dec 500 := by rw [mul_comm];exact small (by decide)
  rcases le_total (dec 2400) (L t h) with hb|hb
  · exact (abs_le.mp (((Zfar hv t hh hb) ⊗ᵦ hi).trans hg)).1
  have ha := coeffZ_neg t hh hl hv hb
  have hu := mul_le_mul_of_nonpos_right (Zcloser hv t hh hl hb) ha
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (dec_pos 1000).le
  linarith only [hu,ht,hg]

theorem comparison : ideal t ref-dec 400 ≤ rate t h := by
  have hu : |smooth t h-χ false t ref| ≤ dec 500 :=
    (smooth_gap' t hh hl hv).sub.trans (small (by decide))
  have a := (kappa_gap t hh hl hv).sub
  have hb : |Z t ref*(coeffZ t h-ka t ref)| ≤ dec 500 := by
    refine (refZ t ⊗ᵦ a).trans ?_
    rw [←mul_assoc,←pow_add];exact small (by decide)
  have hx : 10^1*dec 500 ≤ dec 400 := small (by decide)
  unfold rate ideal
  linarith only [(abs_le.mp hu).1,(abs_le.mp hb).1,singular_gap t hh hl hv,hx,dec_pos 500]

end
end Full77.Touch
