import Quartic75.Exterior.EAPath

/-! # Growth near the unit circle -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Path
open Coords Filter
open scoped Topology
variable {f g : ℝ → ℝ} {j : Bool} {x v : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀
local notation "dw" => (ω-w0)
local notation "slope" => thrust j ω u₀ v

lemma distance_outer (h : Path j f g x v) (hs : ω ≤ cut) : 9/10 ≤ b := by
  have he := D_sq (j:=j) (u:=u₀) h.strip
  rw [Z_small hs] at he
  have hh := mul_nonneg (sq_nonneg d) (sq_nonneg ν)
  unfold cut at hs
  nlinarith only [he,h.dp,hh,d_bounds.1,d_bounds.2,hs]

lemma W_speed (h : Path j f g x v) (hs : ω ≤ cut) : Speed (fun y => W j (f y) (g y)) x 20 := by
  have hz : Speed (fun y => Z j (f y) (g y)) x (2/100) :=
    ⟨_,Speed.low_Z h.hf h.gs hs,h.drift⟩
  have hd := Speed.qD h.gs hz (by norm_num) (h.distance_outer hs)
  exact (Speed.qW h.gs (Speed.qlam h.gs hd) h.strip).le (by norm_num)

lemma force_outer (h : Path j f g x v) (hs : ω ≤ cut) :
    18/1000 ≤ κ ∧ |2*(q-p)*W j ω u₀| ≤ 30*κ := by
  have hd : 0 ≤ q-p := by linarith only [q_bounds.1,p_bounds.2]
  have hk := k_small (j:=j) (u:=u₀) h.strip hs
  refine ⟨by linarith only [mul_nonneg hd (sq_nonneg (W j ω u₀)),hk],?_⟩
  have he : 2*|W j ω u₀| ≤ 30*(W j ω u₀)^2+1/30 := by
    nlinarith only [sq_nonneg (30*|W j ω u₀|-1),sq_abs (W j ω u₀)]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(q-p))]
  linarith only [mul_le_mul_of_nonneg_left he hd,hk,q_bounds.2,p_bounds.1]

theorem outer (h : Path j f g x v) (hs : ω ≤ cut) : 1 ≤ slope := by
  have hz := Speed.low_Z (j:=j) h.hf h.gs hs
  obtain ⟨t,hw,hb⟩ := h.W_speed hs
  have hk : HasDerivAt (fun y => k j (f y) (g y)) (2*(q-p)*W j ω u₀*t-p*dw) x := by
    have ha := ((hz.const_mul p).const_sub (p-1)).add ((hw.pow 2).const_mul (q-p))
    have he : (fun y => k j (f y) (g y)) =ᶠ[𝓝 x]
        (fun y => p-1-p*Z j (f y) (g y)+(q-p)*(W j (f y) (g y))^2) :=
      h.near.mono fun _ ht => k_eq ht
    apply (ha.congr_of_eventuallyEq he).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  rw [h.score hz hk]
  have hu : dw/z ≤ -2 := by
    rw [div_le_iff₀ h.zp,Z_small hs,w0]
    unfold cut at hs
    linarith only [hs]
  have hv : (2*(q-p)*W j ω u₀*t-p*dw)/κ ≤ 700 := by
    rw [div_le_iff₀ h.kp]
    obtain ⟨hl,hq⟩ := h.force_outer hs
    have ha := le_of_abs_le (Speed.prod hq hb)
    have hb := (abs_le.mp (Speed.prod Speed.pb h.drift)).1
    linarith only [hl,ha,hb]
  have hr : (2*(q-p)*W j ω u₀*t-p*dw)/κ/Chart.m ≤ 1 :=
    (div_le_one Chart.m_pos).mpr (hv.trans (by linarith only [Chart.m_bounds.1]))
  linarith only [hu,hr]

end Path
end
end Annular75
