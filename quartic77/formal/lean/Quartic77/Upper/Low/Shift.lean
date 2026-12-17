import Quartic77.Upper.Low.Reference

/-! # Effect of moving the two near-ellipse endpoints -/
namespace Lower77.Low
open Set Quartic77.Fixed Low77.Fine
open Low77 (X H core core' epX weight)
open Quartic77.Fixed.Dyadic.ChordForm (wallU_deriv wallW_deriv)
noncomputable section
set_option autoImplicit false
variable {x y F i o : ℝ} {j : Bool}

def drive (x : ℝ) :=
  Q x*((Data.e:ℝ)*pol false (Q x)-(Data.c:ℝ)*pol true (Q x)-core' x)-2788*Q' x*core x
def corr (j i : Bool) (x : ℝ) := (radic i (Q x)-sg j*X i x)*H i (Q x)
def load (j : Bool) (x : ℝ) := sg j*drive x+Q' x*(corr j true x-corr j false x)

theorem baseline_has (hp : 0 < Q x) (j : Bool) :
    HasDerivAt (baseline j) ((Q x)^2787 * load j x) x := by
  have ht := Late77.Q_der x
  have ha := (wallW_deriv x).mul ((P_has false hp).comp x ht)
  have hb := (wallU_deriv x).mul ((P_has true hp).comp x ht)
  have he := Low77.core_weighted_der hp
  rw [Chart.m_eq,show (2789:ℝ)-1=(2788:ℕ) by norm_num,
    show (2789:ℝ)-2=(2787:ℕ) by norm_num] at he
  simp only [Real.rpow_natCast] at he
  simp only [Nat.cast_ofNat] at he
  have hw := ((((ha.sub hb).sub he).const_mul (sg j)).add ((int0_has true (Q x)).comp x ht)).sub
    ((int0_has false (Q x)).comp x ht)
  rw [show baseline j = (fun x => sg j*(wallW x*Low77.P false (Q x)-wallU x*Low77.P true (Q x)-
    (Q x)^2788*core x)+int0 true (Q x)-int0 false (Q x)) from funext (fun u => by
      rw [baseline,boundary_eq];rfl)]
  apply hw.congr_deriv
  simp only [Function.comp_apply,load,drive,corr,mean,flux,P_eq,X,Bool.false_eq_true,if_false,if_true]
  rw [show Q x ^ 2788 = Q x ^ 2787 * Q x by rw [←pow_succ]]
  ring

theorem nearby.drive (h : nearby j x) : |Low.drive x| ≤ if j then 1 else 10 := by
  have t := h.fit
  have z := QF t
  have u := ((a3F.add (a4F.mul z)).add (a5F.mul z.sq)).add (betat.mul z.sq)
  have v := ((a0F.add (a1F.mul z)).add (a2F.mul z.sq)).add (betaf.mul z.sq)
  have rd := (z.mul (((eF.mul v).sub (cF.mul u)).sub (coredF t))).sub
    (((numF 2788).mul (QdF t)).mul (coreF t))
  cases j
  · have e := rd.range (-10) 10 1 (by decide +kernel)
    push_cast at e
    change -10/1 ≤ Low.drive x ∧ Low.drive x ≤ 10/1 at e
    exact abs_le.mpr (by simpa only [div_one] using e)
  · have e := rd.range (-1) 1 1 (by decide +kernel)
    push_cast at e
    change -1/1 ≤ Low.drive x ∧ Low.drive x ≤ 1/1 at e
    exact abs_le.mpr (by simpa only [div_one] using e)

theorem nearby.corr (h : nearby j x) (i : Bool) : |Low.corr j i x| ≤ 1/1000 := by
  have hp : Q x ∈ Icc (0:ℝ) 1 := by constructor <;>linarith only [h.Qrange.1,h.Qrange.2]
  have he : |H i (Q x)| ≤ 20000 := by
    cases i
    · rw [abs_of_nonneg (HW hp).1];linarith only [(HW hp).2]
    · rw [abs_le];constructor <;>linarith only [(HU hp).1,(HU hp).2,hp.2]
  rw [Low.corr,abs_mul]
  exact (mul_le_mul (h.error i) he (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem nearby.load (h : nearby j x) : |Low.load j x| ≤ 500*(Q x)^2 := by
  have ht : |Q' x| ≤ 2 := by
    have he := (QdF h.fit).range (-2) 2 1 (by cases j <;>decide +kernel)
    push_cast at he;rw [abs_le];constructor <;>linarith only [he.1,he.2]
  have hc : |Low.corr j true x-Low.corr j false x| ≤ 2/1000 :=
    (abs_sub _ _).trans (by linarith only [h.corr true,h.corr false])
  unfold Low.load
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,sg_abs,one_mul]
  have he := mul_le_mul ht hc (abs_nonneg _) (by norm_num)
  have hd := h.drive
  cases j
  · simp only [Bool.false_eq_true,if_false] at hd
    nlinarith only [he,hd,h.left]
  · simp only [if_true] at hd
    nlinarith only [he,hd,h.Qrange.1]

theorem nearby.power (h : nearby j x) (g : nearby j y) : (Q x)^2789 ≤ 2*(Q y)^2789 := by
  have hp : 0 < Q x := by linarith only [h.Qrange.1]
  have hq : 0 < Q y := by linarith only [g.Qrange.1]
  have hr : Q x ≤ (10001/10000)*Q y := by
    have hm := ((QF h.fit).sub (QF g.fit)).range (-1) 1 (10^6) (by cases j <;>decide +kernel)
    push_cast at hm
    linarith only [hm.2,g.Qrange.1]
  have ht := pow_le_pow_left₀ hp.le hr 2789
  rw [mul_pow] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq.le _))
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast (show (10001:ℤ)^2789 ≤ 2*10000^2789 by decide +kernel)

theorem Site.shift (h : Site j F i o) : |(baseline j i-baseline j (epX j))/weight F| ≤ 500 := by
  let I := Icc (epX j-1/10^20) (epX j+1/10^20)
  have hi : i ∈ I := by
    have he := abs_le.mp h.near
    constructor <;> linarith only [he.1,he.2]
  have hp : epX j ∈ I := by constructor <;>linarith
  have hn (x : ℝ) (hx : x ∈ I) : nearby j x := by
    rw [nearby,abs_le];constructor <;> linarith only [hx.1,hx.2]
  have hq (x : ℝ) (hx : x ∈ I) : 0 < Q x := by linarith only [(hn x hx).Qrange.1]
  have hd (x : ℝ) (hx : x ∈ I) := baseline_has (hq x hx) j
  have hb (x : ℝ) (hx : x ∈ I) : ‖deriv (baseline j) x‖ ≤ 1000*Q i^2789 := by
    rw [(hd x hx).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (hq x hx) _)]
    refine (mul_le_mul_of_nonneg_left (hn x hx).load (pow_nonneg (hq x hx).le _)).trans ?_
    have he := (hn x hx).power h.near
    rw [show Q x^2789 = Q x^2787 * Q x^2 by rw [←pow_add]] at he
    linarith only [he]
  have ha := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx => (hd x hx).differentiableAt)
    hb (convex_Icc _ _) hp hi
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at ha
  rw [abs_div,abs_of_pos (Low77.weight_pos F),div_le_iff₀ (Low77.weight_pos F),←h.inn.pow]
  linarith only [ha,mul_le_mul_of_nonneg_left (dist_le h.inn.neg h.left) (pow_nonneg h.inn.pos.le 2789)]

end
end Lower77.Low
