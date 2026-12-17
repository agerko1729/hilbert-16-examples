import Quartic75.Exterior.EAPath

/-! # Growth near the ellipse by factorization -/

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

lemma short (h : Path j f g x v) (hs : cut ≤ ω) (hk : κ ≤ 1/10^30) : M-ω ≤ 1/10^28 := by
  rw [k_factored h.strip hs] at hk
  have he := sub_nonneg.mpr h.strip.2
  have hc := le_mul_of_one_le_right he (coeff_bounds (j:=j) (u:=u₀) h.strip hs).1
  have hu := mul_le_mul hc (J_bounds (j:=j) (u:=u₀) h.strip).1 (by norm_num) (he.trans hc)
  linarith only [hu,hk]

lemma hard (h : Path j f g x v) (hs : cut < ω) (hk : κ ≤ 1/10^30) :
    ∃ n, HasDerivAt (fun y => k j (f y) (g y)) n x ∧ n ≤ -(1/10^6) := by
  have pr := coeff_bounds (j:=j) (u:=u₀) h.strip hs.le
  have qr := J_bounds (j:=j) (u:=u₀) h.strip
  have hw := (Speed.qcoeff j h.fs h.gs h.strip hs.le).mul (Speed.qJ j h.fs h.gs h.strip)
    (Speed.small (by norm_num) pr) (Speed.small (by norm_num) qr)
  obtain ⟨i,hi,hb⟩ := hw.le (show (10:ℝ)^7*200+220*10^10 ≤ 10^13 by norm_num)
  have hder := (h.hf.const_sub M).mul hi
  have he : (fun y => k j (f y) (g y)) =ᶠ[𝓝 x]
      (fun y => (M-f y)*(coeff j (f y) (g y)*J j (f y) (g y))) := by
    filter_upwards [h.near,h.hf.continuousAt.eventually (Ioi_mem_nhds hs)] with y hy hh
    rw [k_factored hy hh.le,mul_assoc]
  refine ⟨_,hder.congr_of_eventuallyEq he,?_⟩
  change -dw*(coeff j ω u₀*J j ω u₀)+(M-ω)*i ≤ _
  have hl := h.short hs.le hk
  have hl' : 1/1000 ≤ dw := by
    unfold M at hl
    unfold w0
    linarith only [hl]
  have hr : 1/100 ≤ coeff j ω u₀*J j ω u₀ :=
    qr.1.trans (le_mul_of_one_le_left (by linarith only [qr.1]) pr.1)
  have hp := mul_le_mul hl' hr (by norm_num) (by linarith only [hl'])
  have hq := le_of_abs_le (Speed.prod (Speed.small le_rfl ⟨sub_nonneg.mpr h.strip.2,hl⟩) hb)
  linarith only [hp,hq]

theorem inner (h : Path j f g x v) (hs : cut < ω) (hk : κ ≤ 1/10^30) : 1 ≤ slope := by
  obtain ⟨n,hn,hc⟩ := h.hard hs hk
  obtain ⟨i,hi,hd⟩ := Speed.qZ j h.fs h.gs h.strip
  rw [h.score hi hn]
  have hl : i/z ≤ 10^8 := by
    rw [div_le_iff₀ h.zp]
    unfold cut at hs
    linarith only [le_of_abs_le hd,hs,(Z_strip (j:=j) (u:=u₀) h.strip).1]
  have hu : n/κ ≤ -(10^15) := (div_le_iff₀ h.kp).mpr (by linarith only [hc,hk])
  have he : n/κ/Chart.m ≤ -(10^9) := (div_le_iff₀ Chart.m_pos).mpr (by linarith only [hu,Chart.m_bounds.2])
  linarith only [hl,he]

end Path

end
end Annular75
