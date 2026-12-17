import Quartic77.Upper.Full.Invert
import Quartic77.Upper.Threshold

/-! At any high positive-ellipse point, the wall and elliptic log
coordinates are regular on the entire periodic orbit. -/
namespace Full77.Upper
open Quartic77.Fixed
open Quartic77.Upper.Clear (dec dec_pos dec_le dec_add logdec)
noncomputable section
set_option autoImplicit false

def logHeight (x y : ℝ) := Real.log (Chart.Q x y) + Real.log (Chart.K x y) / Chart.m +
  eps*Real.log (Aux.L y)

variable {x y u v : ℝ}

lemma height_wall (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y) (hp : 0 < height x y) :
    height x y ≤ Aux.L y :=
  (le_add_of_nonneg_right (by positivity)).trans (Clearance.bound _ _ hq hk hp (by unfold height;ring))

lemma log_wall_hi (hq : 0 < Chart.Q x y) (hl : Aux.L y ≠ 0) : Real.log (Aux.L y) ≤ 1 := by
  rw [Chart.Q_formula] at hq
  have h : |Aux.L y| ≤ 2 := by
    change |y+d| ≤ _
    rw [abs_le]
    constructor <;> nlinarith only [hq,d_bounds.1,d_bounds.2,sq_nonneg x]
  rw [←Real.log_abs]
  exact (Real.log_le_sub_one_of_pos (abs_pos.mpr hl)).trans (by linarith only [h])

lemma log_wall_lo (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y)
    (hp : dec 4001 ≤ height x y) : -50000 ≤ Real.log (Aux.L y) := by
  have h := Real.log_le_log (dec_pos 4001) (hp.trans (height_wall hq hk ((dec_pos _).trans_le hp)))
  have g := logdec 4001
  norm_num only [Nat.cast_ofNat] at g
  linarith only [g,h]

lemma height_from_global (hq : 0 < Chart.Q x y) (hk : 0 < Chart.K x y)
    (hq' : 0 < Chart.Q u v) (hk' : 0 < Chart.K u v) (hl' : Aux.L v ≠ 0)
    (hp : dec 4000 ≤ height x y) (hd : |logHeight x y-logHeight u v| ≤ G*eps) :
    dec 4001 ≤ height u v ∧ |height u v-height x y| ≤ G^2*eps := by
  have hh := (dec_le (by decide : 4000 ≤ 4001)).trans hp
  have hp' := ((dec_pos _).trans_le hp)
  have hl : Aux.L y ≠ 0 := (hp'.trans_le (height_wall hq hk hp')).ne'
  have ha := log_wall_lo hq hk hh
  have hb := log_wall_hi hq hl
  have hc := log_wall_hi hq' hl'
  have ht : logHeight x y-logHeight u v =
      height x y-height u v+eps*(Real.log (Aux.L y)-Real.log (Aux.L v)) := by
    unfold logHeight height;ring
  rw [ht,abs_le] at hd
  have hm : 100000 ≤ G := by simpa only [show (10:ℝ)^5=100000 by norm_num] using G_ge 5 (by decide)
  have hn : G*eps ≤ dec 4001 := Quartic77.Upper.Clear.esmall _ _ (by decide)
  have hu : dec 4000 = 10*dec 4001 := by
    rw [show dec 4001=dec 4000*dec 1 from dec_add 4000 1]
    rw [show dec 1=1/10 by norm_num [dec]]
    ring
  have hg : 2*G ≤ G^2 := by nlinarith only [hm]
  have low : height x y-height u v ≤ 2*G*eps := by
    have e := mul_le_mul_of_nonneg_left (show Real.log (Aux.L v)-Real.log (Aux.L y) ≤ G by
      linarith only [ha,hc,hm]) eps_pos.le
    linarith only [hd.2,e]
  have hi : dec 4001 ≤ height u v := by linarith only [low,hn,hp,hu,dec_pos 4001]
  have hb' := log_wall_lo hq' hk' hi
  have e := mul_le_mul_of_nonneg_left (show Real.log (Aux.L y)-Real.log (Aux.L v) ≤ G by
    linarith only [hb,hb',hm]) eps_pos.le
  have g := mul_le_mul_of_nonneg_right hg eps_pos.le
  exact ⟨hi,abs_le.mpr ⟨by linarith only [low,g],by linarith only [hd.1,e,g]⟩⟩

end
end Full77.Upper
