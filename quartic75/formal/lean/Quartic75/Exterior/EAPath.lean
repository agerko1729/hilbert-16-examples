import Quartic75.Exterior.EASpeedBand
import Quartic75.Exterior.EAEnergyDiff

/-! # Height variation along a radial tangent in the annular chart -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

def thrust (j : Bool) (w u v : ℝ) := d1 (B j false) w u*(w-w0)+d2 (B j false) w u*v

structure Path (j : Bool) (f g : ℝ → ℝ) (x v : ℝ) : Prop where
  ht : tile j (f x) (g x)
  hf : HasDerivAt f (f x-w0) x
  hg : HasDerivAt g v x
  speed : |v| ≤ 3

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

lemma strip (h : Path j f g x v) : ω ∈ Icc 0 M := tile_strip h.ht
lemma interior (h : Path j f g x v) : ω ∈ Ioo 0 M := tile_open h.ht
lemma zp (h : Path j f g x v) : 0 < z := (one_div_pos.mpr G_pos).trans_le (Z_lower h.ht)
lemma kp (h : Path j f g x v) : 0 < κ := (one_div_pos.mpr G_pos).trans_le (k_lower h.ht)
lemma dp (h : Path j f g x v) : 0 < b := lt_of_lt_of_le (by norm_num) (D_bounds h.strip).1

lemma drift (h : Path j f g x v) : |dw| ≤ 2/100 := by
  have hh := h.strip
  rw [M] at hh
  rw [abs_le,w0]
  constructor <;> linarith only [hh.1,hh.2]

lemma gs (h : Path j f g x v) : Speed g x 3 := ⟨_,h.hg,h.speed⟩
lemma fs (h : Path j f g x v) : Speed f x 1 := ⟨_,h.hf,h.drift.trans (by norm_num)⟩

lemma near (h : Path j f g x v) : ∀ᶠ y in 𝓝 x, f y ∈ Icc 0 M :=
  (h.hf.continuousAt.eventually (Ioo_mem_nhds h.interior.1 h.interior.2)).mono
    (fun _ hy => Ioo_subset_Icc_self hy)

lemma score (h : Path j f g x v) {i n : ℝ} (hz : HasDerivAt (fun y => Z j (f y) (g y)) i x)
    (hk : HasDerivAt (fun y => k j (f y) (g y)) n x) : slope = -(i/z) - (n/κ)/Chart.m := by
  have hb := along ((Energy.smooth («b»:=false) h.ht).differentiableAt (by norm_num)) h.hf h.hg
  have he := (Energy.B_near h.ht).comp_tendsto (h.hf.continuousAt.prodMk h.hg.continuousAt)
  have ha := ((hz.log h.zp.ne').neg).sub ((hk.log h.kp.ne').div_const Chart.m)
  exact hb.unique (ha.congr_of_eventuallyEq he)

end Path
end
end Annular75
