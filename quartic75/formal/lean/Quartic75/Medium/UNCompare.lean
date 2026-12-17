import Quartic75.Medium.LNPieces
import Quartic75.Medium.LNFraction
import Quartic75.Medium.LNCurveStretch
import Quartic75.Medium.UNCurveStretch
import Quartic75.Medium.UNAngularCtrl
import Quartic75.Medium.UNDenom

/-! # The actual scalar equation and its nominal approximation -/
namespace Mid75.Upper
noncomputable section
open Set Real Filter
open scoped Topology
set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1800000

def pieces (s : ℝ) : Pieces where
  Y _ r := 63/100+r*cos s
  J b r := deriv (stretch b) (63/100+r*cos s)
  Bx b r := d1 (B b) (r*sin s) (stretch b (63/100+r*cos s))
  Bt b r := d2 (B b) (r*sin s) (stretch b (63/100+r*cos s))
  P₀ b r := P b (r*sin s) (stretch b (63/100+r*cos s))
  V₀ b r := V b (r*sin s) (stretch b (63/100+r*cos s))

variable {s h k : ℝ}

private theorem good (hh : h ∈ Scalar.strip) (hk : k ∈ Scalar.strip) (he : |h-k| ≤ tiny) :
    (pieces s).Good (R true s h) (R false s k) := by
  have h₁ := R_mem (b:=true) (s:=s) hh
  have h₂ := R_mem (b:=false) (s:=s) hk
  have hx : |R true s h| ≤ 6 := abs_le.mpr ⟨by linarith only [h₁.1],h₁.2.le⟩
  have hy : |R false s k| ≤ 6 := abs_le.mpr ⟨by linarith only [h₂.1],h₂.2.le⟩
  have hxy := R_close (s:=s) hh hk he
  have hx' : |R true s h| ≤ 19 := hx.trans (by norm_num)
  have hy' : |R false s k| ≤ 19 := hy.trans (by norm_num)
  have hX := coord_twin (abs_sin_le_one s) hx' hy' hxy
  have hT := stretch_shift_twin (abs_cos_le_one s) hx hy hxy
  have ht := R_tile (b:=true) (s:=s) hh
  have ht' := R_tile (b:=false) (s:=s) hk
  refine ⟨?_,(coord_shift_twin (abs_cos_le_one s) hx hy hxy).enlarge fine_large,
    (stretchD_shift_twin (abs_cos_le_one s) hx hy hxy).enlarge fine_large,?_,?_,?_,?_⟩
  · simpa only [mul_one] using (coord_twin (u:=1) (by norm_num) hx' hy' hxy).enlarge fine_large
  · exact (Energy.ctrl1.angular hX hT ht ht').mono fine_nonneg (by norm_num)
  · exact (Energy.ctrl2.angular hX hT ht ht').mono fine_nonneg (by norm_num)
  · exact (P_ctrl.angular hX hT ht ht').mono fine_nonneg (by norm_num)
  · exact (V_ctrl.angular hX hT ht ht').mono fine_nonneg (by norm_num)

private lemma local_tile {b : Bool} (hh : h ∈ Scalar.strip) :
    ∀ᶠ z in 𝓝 (R b s h), tile (z*sin s) (stretch b (63/100+z*cos s)) := by
  have hlt : A b s (R b s h) < 41 := by
    rw [A_R hh]
    linarith only [hh.2]
  filter_upwards [isOpen_Ioo.mem_nhds (R_mem (b:=b) (s:=s) hh),
    (Polar.radial_cont b s).continuousAt.eventually_lt continuousAt_const hlt] with z hz ha
  exact A_tile (Ioo_subset_Icc_self hz) ha.le

private lemma ar_eq {b : Bool} (hh : h ∈ Scalar.strip) :
    d2 (A b) s =ᶠ[𝓝 (R b s h)] (pieces s).ar s b := by
  filter_upwards [local_tile (b:=b) (s:=s) hh] with z hz
  exact A_r_of_tile hz

private lemma az_eq {b : Bool} (hh : h ∈ Scalar.strip) :
    d1 (A b) s =ᶠ[𝓝 (R b s h)] (pieces s).az s b := by
  filter_upwards [local_tile (b:=b) (s:=s) hh] with z hz
  exact A_s_of_tile hz

theorem compare (hh : h ∈ Scalar.strip) (hk : k ∈ Scalar.strip) (he : |h-k| ≤ tiny) :
    Twin broad (10^500) (fun b => H b s) h k := by
  let x := R true s h
  let y := R false s k
  have g := good (s:=s) hh hk he
  have ar : Twin fine (10^140) (fun b => d2 (A b) s) x y :=
    (g.ar s).congr (ar_eq hh) (ar_eq hk)
  have az : Twin fine (10^140) (fun b => d1 (A b) s) x y :=
    (g.az s).congr (az_eq hh) (az_eq hk)
  have hp : Twin fine (10^140) (fun b => p b s) x y := g.pr s
  have hw : Twin fine (10^140) (fun b => w b s) x y := g.wz s
  have hr : Twin fine (10^0) (fun b _ => rate b) x y := Pieces.rate_bound Mid75.Ctrl.rate
  have hn : Twin fine (10^300) (fun b => Num b s) x y :=
    ((hp.gmul az).gsub (hw.gmul ar)).mono fine_nonneg (by norm_num)
  have hd : Twin fine (10^150) (fun b => Denom b s) x y :=
    (ar.gadd (hr.gmul hp)).mono fine_nonneg (by norm_num)
  have a₁ := R_lower (b:=true) (s:=s) hh
  have a₂ := R_lower (b:=false) (s:=s) hk
  have large : (1:ℝ)/10^7 ≤ 1/10^6 := by norm_num
  have hu := inverse_pair (ar.val.mono fine_nonneg (by norm_num : (10:ℝ)^140 ≤ 10^150))
    (large.trans a₁) (large.trans a₂)
  exact estimate_fraction (r:=fun b => R b s) hn hd
    (R_denom_lower hh) (R_denom_lower hk) (R_h hh) (R_h hk) hu

theorem bounds : Scalar.Bounds H :=
  scalar_bounds (fun _ _ _ h => H_smooth h) (fun _ _ _ hx hy he => compare hx hy he)

#print axioms bounds
end
end Mid75.Upper
