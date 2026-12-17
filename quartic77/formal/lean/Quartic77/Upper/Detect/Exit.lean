import Quartic77.Upper.Detect.WallSpot
import Quartic77.Upper.Detect.Axis

/-! An entire periodic orbit cannot stay confined to the cut. -/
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

variable {Γ : Set Plane} {l : ChartLoop Γ} {x y F : ℝ}
theorem maximum (l : ChartLoop Γ) {g : Plane → ℝ} (hc : Continuous g) :
    ∃ t,∀ u,g (l.z u) ≤ g (l.z t) := by
  obtain ⟨_,⟨t,rfl⟩,h⟩ := l.toLoop.compact.exists_isMaxOn ⟨_,mem_range_self 0⟩ hc.continuousOn
  exact ⟨t,fun u => h (mem_range_self u)⟩
theorem minimum (l : ChartLoop Γ) {g : Plane → ℝ} (hc : Continuous g) :
    ∃ t,∀ u,g (l.z t) ≤ g (l.z u) := by
  obtain ⟨_,⟨t,rfl⟩,h⟩ := l.toLoop.compact.exists_isMinOn ⟨_,mem_range_self 0⟩ hc.continuousOn
  exact ⟨t,fun u => h (mem_range_self u)⟩

theorem xyspd (l : ChartLoop Γ) (t : ℝ) : (l.V t).1 = -Fixed.Aux.alphaY (l.x t) (l.y t)/L (l.y t)^2 ∧
    (l.V t).2 = Fixed.Aux.alphaX (l.x t) (l.y t)/L (l.y t)^2 := by
  rw [l.speed]
  let A := Fixed.Aux.alphaX (l.x t) (l.y t)
  let B := Fixed.Aux.alphaY (l.x t) (l.y t)
  let E := L (l.y t)^2
  change 1/E*(-B)= -B/E ∧ 1/E*A=A/E
  constructor <;> ring

theorem Spot.ultra (h : Spot F x y) (hl : |L y| ≤ eps^2) : Fixed.Aux.alphaY x y ≠ 0 := by
  intro hz
  rw [Clear.CY] at hz
  have ha : Clear.H x y * eps = -(regular x y 0 1 * L y) := by
    have hn : L y ≠ 0 := h.off
    change regular x y 0 1+eps*Clear.H x y/L y=0 at hz
    field_simp at hz
    linarith only [hz]
  have hb := Cap77.Geom.prod (h.disk.reg diskY) hl
  have ht : dec 38000*eps ≤ 1000*eps^2 := by
    linarith only [ha,(abs_le.mp hb).2,mul_le_mul_of_nonneg_right h.area.hneg eps_pos.le]
  have he : 1000*eps < dec 38000 := by linarith only [esmall 38000 4 (by decide),eps_pos]
  linarith only [ht,mul_lt_mul_of_pos_right he eps_pos]

theorem Track.not_ultra (h : Track l F) : ∃ t,eps^2 ≤ |L (l.y t)| := by
  obtain ⟨t,ht⟩ := maximum l continuous_fst
  have hm : IsLocalMax l.x t := Eventually.of_forall ht
  have he := hm.hasDerivAt_eq_zero (first_der (l.der t))
  rw [(xyspd l t).1] at he
  refine ⟨t,not_lt.mp (fun ha => ?_)⟩
  exact (h.point t).ultra ha.le (neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ (l.off t))))

theorem Track.wall_box (h : Track l F) (j : Bool) (hx : ∀ t,|l.x t-top j| ≤ 1/10^25)
    (hy : ∀ t, |L (l.y t)| ≤ 1/10^25) : False := by
  apply (Place.wall j).excludes l h.periodic
  · intro t
    rw [wallX,Place.radius,dec_inv,abs_lt]
    have hp := (summit j).fit
    unfold Lower77.Marks.hi at hp
    constructor <;> linarith only [(abs_le.mp (hx t)).1,(abs_le.mp (hx t)).2,hp.1,hp.2]
  · intro t
    have he : |l.y t - -d| ≤ 1/10^25 := by rw [sub_neg_eq_add];exact hy t
    exact (abs_sub_le _ _ _).trans ((add_le_add he (wallY j)).trans (by norm_num [Place.radius,dec]))

theorem Track.exits (h : Track l F) : ∃ t,clip < |L (l.y t)| := by
  by_contra! hg
  have he (t : ℝ) : l.x t ≠ 0 :=
    abs_pos.mp ((by norm_num : (0:ℝ)<1/100).trans_le ((h.point t).away (hg t)))
  obtain ⟨j,hj⟩ := signs (w:=l.x) l.toLoop.continuous.fst he
  by_cases hs : active F j
  · obtain ⟨t,ht⟩ := maximum l (g:=fun P => |L P.2|) (continuous_snd.add continuous_const).abs
    obtain ⟨u,hu⟩ := h.not_ultra
    have hf := (h.point t).through (hg t) (hj t) hs (hu.trans (ht u))
    have hd : HasDerivAt (fun i => L (l.y i)^2) (2*L (l.y t)*(l.V t).2) t := by
      apply (((second_der (l.der t)).add_const d).pow 2).congr_deriv
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];rfl
    have hh : IsLocalMax (fun i => L (l.y i)^2) t := Eventually.of_forall (fun i =>
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht i) 2)
    have hv : (l.V t).2 ≠ 0 := by
      rw [(xyspd l t).2]
      exact div_ne_zero (right_ne_zero_of_mul hf.ne') (pow_ne_zero _ (l.off t))
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (l.off t)) hv) (hh.hasDerivAt_eq_zero hd)
  apply h.wall_box j
  · intro t
    rw [←dec_inv]
    exact ((h.point t).quiet (hg t) (hj t) hs).trans (dec_le (by decide))
  · intro t;rw [←dec_inv];exact (hg t).trans (dec_le (by decide))
end Detect

end
end Quartic77.Upper
