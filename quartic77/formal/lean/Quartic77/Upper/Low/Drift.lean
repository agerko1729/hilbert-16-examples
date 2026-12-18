import Quartic77.Upper.Detect.Critical
import Quartic77.Upper.Detect.Exit

/-! # A signed differential off the cut near either saddle -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Set Filter Fixed
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "m" => Chart.m
namespace Saddle

variable {Γ : Set Plane} {l : ChartLoop Γ} {F x y t η : ℝ}
abbrev g := force false
def theta (η : ℝ) (v : Plane) := W v.1 v.2*(g v.1 v.2+η)
def thetaU (x y : ℝ) := 2*(p+p/m)*U x y*W x y
def thetaW (η x y : ℝ) := g x y+η-2*(q+p/m)*(W x y)^2
def rate (η x y : ℝ) := thetaW η x y*au x y + thetaU x y*aw x y
def coeff (x y : ℝ) := 2*(q-p)*(-K x y+p/m^2*Q x y)
def mag (η x y : ℝ) := (g x y)^2+η*g x y+coeff x y*(W x y)^2

theorem g_eq (x y : ℝ) : g x y = K x y+p/m*Q x y := rfl

theorem cont (η : ℝ) : Continuous (theta η) := by
  change Continuous (fun v : Plane => W v.1 v.2*
    (1-p*(U v.1 v.2)^2-q*(W v.1 v.2)^2+p/m*(1-(U v.1 v.2)^2-(W v.1 v.2)^2)+η))
  unfold W U Fixed.Aux.U Fixed.Aux.W
  fun_prop

theorem theta_has (l : ChartLoop Γ) (η t : ℝ) : HasDerivAt (fun u => theta η (l.z u))
    (rate η (l.x t) (l.y t)/L (l.y t)^2) t := by
  have hu := du l t
  have hw := dw l t
  rw [(velocities l t).1] at hu
  rw [(velocities l t).2] at hw
  have h1 := hasDerivAt_const t (1:ℝ)
  have hk := (h1.sub ((hu.pow 2).const_mul p)).sub ((hw.pow 2).const_mul q)
  have hq := (h1.sub (hu.pow 2)).sub (hw.pow 2)
  have ht := hw.mul ((hk.add (hq.const_mul (p/m))).add_const η)
  apply ht.congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,rate,thetaW,thetaU,g_eq,
    Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [show K (l.x t) (l.y t)=1-p*(𝒰 l t)^2-q*(𝒲 l t)^2 from rfl,
    show Q (l.x t) (l.y t)=1-(𝒰 l t)^2-(𝒲 l t)^2 from rfl]
  unfold 𝒰 𝒲
  ring

theorem identity (η x y : ℝ) :
    thetaW η x y*gu x y+thetaU x y*gw x y = -2*U x y*mag η x y := by
  simp only [thetaW,thetaU,gu,gw,mag,g_eq,coeff,Chart.m_eq]
  ring

theorem coercive (h : Spot F x y) : 1/10^10 ≤ coeff x y := by
  have hd : 1 ≤ q-p := gp.1
  have he := decomp false x y
  change -K x y=p*(1-Q x y)-1-(p-q)*(W x y)^2 at he
  have ha : 1/10^10 ≤ -K x y + p/m^2*Q x y := by
    rw [Chart.m_eq]
    linarith only [he,h.negative,Chart.p_bounds.1,
      mul_nonneg (by linarith only [hd] : 0 ≤ q-p) (sq_nonneg (W x y))]
  exact ha.trans (le_mul_of_one_le_left (by linarith only [ha]) (by linarith only [hd]))

open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

theorem size (h : Spot F x y) (ht : |η| ≤ 1) :
    |thetaW η x y| ≤ 1000 ∧ |thetaU x y| ≤ 1000 := by
  have hm : |p/m| ≤ 1 := by
    rw [Chart.m_eq,abs_le];constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]
  have hp : |p| ≤ 11 := by rw [abs_le];constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]
  have hq : |q| ≤ 11 := by rw [abs_le];constructor <;> linarith only [Chart.q_bounds.1,Chart.q_bounds.2]
  have h2 : |(2:ℝ)| ≤ 2 := by norm_num
  have hg : |g x y| ≤ 62 := (h.disk.rot.Kb ⊕ᵦ hm ⊗ᵦ h.disk.rot.Qb).trans (by norm_num)
  exact ⟨(hg ⊕ᵦ ht ⊖ᵦ h2 ⊗ᵦ (hq ⊕ᵦ hm) ⊗ᵦ powB h.disk.rot.right 2).trans (by norm_num),
    (h2 ⊗ᵦ (hp ⊕ᵦ hm) ⊗ᵦ h.disk.rot.left ⊗ᵦ h.disk.rot.right).trans (by norm_num)⟩

theorem approximation (h : Spot F x y) (hg : clip ≤ |L y|) (ht : |η| ≤ 1) :
    |rate η x y + 2*U x y*mag η x y| ≤ 1/10^120*(1/10^239) := by
  have he : rate η x y + 2*U x y*mag η x y =
      thetaW η x y*(au x y-gu x y) + thetaU x y*(aw x y-gw x y) := by
    unfold rate;linear_combination identity η x y
  rw [he]
  obtain ⟨ha,hb⟩ := size h ht
  have hv : Clear.dec 79000000 ≤ 1/10^120*(1/10^243) := by
    rw [←one_div_pow,←one_div_pow]
    change _ ≤ Clear.dec 120 * Clear.dec 243
    rw [←Clear.dec_add]; exact Clear.dec_le (by decide)
  exact (ha ⊗ᵦ (h.auB hg).trans hv ⊕ᵦ hb ⊗ᵦ (h.awB hg).trans hv).trans (by norm_num)

end Saddle
end
end Quartic77.Upper.Detect
