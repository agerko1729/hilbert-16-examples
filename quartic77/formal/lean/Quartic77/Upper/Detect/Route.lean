import Quartic77.Upper.Detect.Directions

/-! Use a reference level strictly below the raw height everywhere on the orbit. -/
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

open Peak77.Nominal (kAt kAt_pos wAbs uAbs)
open Quartic77.Fixed.Dyadic.ChordForm (delta delta_pos)
variable {Γ : Set Plane} {l : ChartLoop Γ} {F x y : ℝ}
structure Route (l : ChartLoop Γ) (F : ℝ) : Prop extends Track l F where
  below : ∀ t,F < f (l.x t) (l.y t)

theorem route (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
    (hk : ∀ t,K (l.x t) (l.y t) < 0) : ∃ F,Route l F := by
  let u := E (l.x 0) (l.y 0)
  let F := u-dec 50000001
  have he (t : ℝ) : |E (l.x t) (l.y t)-u| ≤ dec 50000002 :=
    (l.energy_osc hp t 0).trans (esmall _ _ (by decide))
  have ht (t : ℝ) : dec 50000002 ≤ E (l.x t) (l.y t)-F ∧ E (l.x t) (l.y t)-F ≤ drift := by
    unfold F drift
    obtain ⟨ha,hb⟩ := abs_le.mp (he t)
    constructor <;> linarith only [ha,hb,two_dec (by decide : 50000000+1 ≤ 50000001),
      two_dec (by decide : 50000001+1 ≤ 50000002),dec_pos 50000002]
  have hu : -(119/4) < u := (l.safe hp 0).floor
  have hv : u < 0 := (l.safe hp 0).ceiling
  have hl : -30 < F := by unfold F;linarith only [hu,cent (by decide : 2 ≤ 50000001)]
  have hr : F ≤ 0 := by unfold F;linarith only [hv,dec_pos 50000001]
  refine ⟨F,⟨hp,fun t => ⟨l.safe hp t,hk t,hl,hr,?_⟩⟩,?_⟩
  · rw [abs_of_nonneg ((dec_pos _).le.trans (ht t).1)]
    exact (ht t).2
  intro t
  have ha := Real.log_le_sub_one_of_pos (abs_pos.mpr (l.off t))
  rw [Real.log_abs] at ha
  have hb : Real.log (L (l.y t)) ≤ 3 := by
    change Real.log (L (l.y t)) ≤ |L (l.y t)|-1 at ha
    linarith only [ha,(l.inside t).Lsmall]
  linarith only [E_eq (l.x t) (l.y t),(ht t).1,esmall 50000002 1 (by decide),eps_pos,
    mul_le_mul_of_nonneg_left hb eps_pos.le]

namespace Area
variable (h : Area x y)
include h
theorem k_at : kAt (f x y) (Q x y) = -K x y := Peak77.Nominal.kAt_eq h.kn rfl
theorem k_low (ha : F < f x y) : kAt F (Q x y) < -K x y := by
  rw [←h.k_at]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right ha _) Chart.m_pos)
theorem k_error {ε : ℝ} (ha : F < f x y) (hb : f x y-F ≤ ε) :
    |-K x y-kAt F (Q x y)| ≤ 10^6*ε := by
  have hg := log_line (kAt_pos F (Q x y)) (neg_pos.mpr h.kn)
  have ht : Real.log (kAt F (Q x y))-Real.log (-K x y)=m*(F-f x y) := by
    rw [←h.k_at,kAt,kAt,Real.log_exp,Real.log_exp];ring
  rw [ht,Chart.m_eq] at hg
  have hv : -K x y ≤ 60 := (neg_le_abs _).trans h.disk.rot.Kb
  have he := mul_le_mul hv hb (sub_pos.mpr ha).le (by norm_num)
  rw [abs_of_pos (sub_pos.mpr (h.k_low ha))]
  linarith only [he,hg,hb,ha]
end Area
theorem k_error (h : Spot F x y) (ha : F < f x y) (hb : clip ≤ |L y|) :
    |-K x y-kAt F (Q x y)| ≤ dec 49000000 := by
  have ht := (abs_le.mp (h.reg (tiny.trans hb))).2
  refine (h.area.k_error ha ht).trans ?_
  have hv : 10^7*drift ≤ dec 49000000 := small (by decide)
  linarith only [hv,dp]

def urad (F z : ℝ) := (q*(1-z)-1-kAt F z)/delta
def wrad (F z : ℝ) := (1-p+p*z+kAt F z)/delta
theorem radicals (x y F : ℝ) :
    urad F (Q x y) = (U x y)^2+(-K x y-kAt F (Q x y))/delta ∧
    wrad F (Q x y) = (W x y)^2-(-K x y-kAt F (Q x y))/delta := by
  unfold urad wrad
  have ha := decomp true x y
  have hb := decomp false x y
  change -K x y = q*(1-Q x y)-1-(q-p)*(U x y)^2 at ha
  change -K x y = p*(1-Q x y)-1-(p-q)*(W x y)^2 at hb
  have he : delta=q-p := rfl
  constructor <;> field_simp [delta_pos.ne'] <;> rw [he]
  · linarith only [ha]
  · linarith only [hb]

theorem sqrt_error {z y u : ℝ} (hp : 0 ≤ u) (h : |z-y^2| ≤ u^2) :
    |Real.sqrt z - (|y|)| ≤ u := by
  have hb := abs_le.mp h
  by_cases hz : 0 ≤ z
  · have hg := Real.sq_sqrt hz
    have ha := Real.sqrt_nonneg z
    have hv := abs_nonneg y
    rw [abs_le]
    constructor
    · by_contra! ht
      nlinarith only [hb.1,sq_abs y,hg,mul_nonneg ha hp,
        mul_pos (show 0 < |y|-(Real.sqrt z+u) by linarith) (show 0 < |y|+(Real.sqrt z+u) by linarith)]
    · by_contra! ht
      nlinarith only [hb.2,sq_abs y,hg,mul_nonneg hv hp,
        mul_pos (show 0 < Real.sqrt z-(|y|+u) by linarith) (show 0 < Real.sqrt z+(|y|+u) by linarith)]
  rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz),zero_sub,abs_neg,abs_abs]
  nlinarith only [sq_abs y,hp,hb.1,not_le.mp hz]

theorem roots_close (h : Spot F x y) (ha : F < f x y) (hb : clip ≤ |L y|) :
    |uAbs F (Q x y)-(|U x y|)| ≤ dec 24000000 ∧ |wAbs F (Q x y)-(|W x y|)| ≤ dec 24000000 := by
  have hv : |(-K x y-kAt F (Q x y))/delta| ≤ (dec 24000000)^2 := by
    rw [abs_div,abs_of_pos delta_pos,←dec_mul]
    exact (div_le_self (abs_nonneg _) gp.1).trans ((k_error h ha hb).trans (dec_le (by decide)))
  obtain ⟨hu,hw⟩ := radicals x y F
  constructor
  · apply sqrt_error (z:=urad F (Q x y)) (dec_pos _).le
    rwa [hu,add_sub_cancel_left]
  · apply sqrt_error (z:=wrad F (Q x y)) (dec_pos _).le
    rwa [hw,sub_sub_cancel_left,abs_neg]
end Detect

end
end Quartic77.Upper
