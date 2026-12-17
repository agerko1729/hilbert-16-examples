import Quartic77.Upper.Exterior.AnnularFan

/-! # Effective lower bounds in the annular coordinates -/
namespace Annular77.Access
open Quartic77.Fixed Quartic77.Upper Set
open Detect (Spot)
open Clear (dec dec_le)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {F x y u w : ℝ}

theorem gap_bound (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    k j w u ≤ 110000*(M-w) := by
  have hg := sub_nonneg.mpr hw.2
  have ht := Coords.coeff_bounds (j:=j) (u:=u) hw hs
  have hk := Coords.J_bounds (j:=j) (u:=u) hw
  rw [Coords.k_factored hw hs]
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hg) hk.2
    (by linarith only [hk.1]) (mul_nonneg hg (by norm_num))]

theorem enough : 110000*(100/G) ≤ dec 36002 := by
  have he : 1/G=dec 50000 := by rw [G,dec,one_div_pow]
  have h := Clear.small (n:=36002) (m:=50000) (k:=8) (by decide)
  rw [show 100/G=100*(1/G) by ring,he]
  linarith only [h,Clear.dec_pos 50000]

theorem inside (h : Spot F x y) (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1)
    (hp : point j w u=(x,y)) : tile j w u := by
  have hk : Chart.K x y= -k j w u := by
    have ht := Coords.Kid (j:=j) (u:=u) hw
    rw [← Coords.Uid,←Coords.Wid,hp] at ht
    exact ht
  have hq : Chart.Q x y=Z j w u := by
    have ht := Coords.Qid (j:=j) (u:=u) hw
    rw [←Coords.Uid,←Coords.Wid,hp] at ht
    exact ht
  have hx : 100/G ≤ 1/1000 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 5 (by decide)])
  rcases le_total w cut with hl|hl
  · rw [Coords.Z_small hl] at hq
    have he : dec 13 < Chart.Q x y := h.toSafe.lowerQ
    have hh : dec 36002 ≤ dec 13 := dec_le (by decide)
    unfold cut at hl
    refine ⟨?_,?_,hu⟩
    · linarith only [enough,hh,he,hq,div_pos (by norm_num : (0:ℝ)<100) G_pos]
    · unfold M; linarith only [hx,hl]
  have he : dec 36002 < |Chart.K x y| := h.toSafe.lowerK
  rw [abs_of_neg (show Chart.K x y < 0 from h.negative),hk,neg_neg] at he
  exact ⟨hx.trans ((by norm_num [cut] : (1:ℝ)/1000 ≤ cut).trans hl),
    by linarith only [he,gap_bound (j:=j) (u:=u) hw hl,enough],hu⟩

theorem lower_wall (h : Spot F x y) : -31 ≤ eps*Real.log |Aux.L y| := by
  have hr := h.toSafe.floor
  change _ < Real.log (Chart.Q x y)+Real.log (Chart.K x y)/2789+eps*Real.log (Aux.L y) at hr
  have hp := Real.log_nonpos h.toSafe.posQ.le (show Chart.Q x y ≤ 1 by
    rw [Chart.Q_formula];linarith only [sq_nonneg x,sq_nonneg y])
  have hk := Real.log_le_sub_one_of_pos (abs_pos.mpr h.negative.ne)
  have hu : |Chart.K x y| ≤ 60 := h.disk.rot.Kb
  change Real.log (Chart.Q x y) ≤ 0 at hp
  change Real.log |Chart.K x y| ≤ |Chart.K x y|-1 at hk
  rw [Real.log_abs] at hk ⊢
  linarith only [hp,hk,hu,hr]

theorem deficit (h : Spot F x y) (he : F ≤ -5541/1000) (j : Bool) :
    Physical.deficit j (x,y) ∈ Icc (55405/10000:ℝ) (298/10) := by
  have hp := abs_le.mp (Detect.Ray.energy_near h.toSafe)
  have hk := abs_le.mp Detect.Ray.wall_offset
  have hu := (abs_le.mp h.near).2
  have hv := h.toSafe.floor
  change _ < Detect.E x y at hv
  rw [Detect.E_eq] at hu hv
  change 55405/10000 ≤ 2*eps*Real.log eps-(Aux.fstar x y+eps*Real.log (Aux.L y)) ∧
    2*eps*Real.log eps-(Aux.fstar x y+eps*Real.log (Aux.L y)) ≤ 298/10
  change Detect.f x y+eps*Real.log (Aux.L y)-F ≤ _ at hu
  change _ < Detect.f x y+eps*Real.log (Aux.L y) at hv
  constructor <;> linarith only [hp.1,hp.2,hk.1,hk.2,hu,hv,he,Detect.Ray.drift_le]

end
end Annular77.Access
