import Quartic75.Center.CCPieces
import Quartic75.Center.CCFraction
import Quartic75.Center.CCLines
import Quartic75.Center.CCDenom

/-! # The actual scalar equation and its nominal approximation -/
namespace Center75
noncomputable section
open Set Real Filter
open scoped Topology
set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1800000

def pieces (j : Bool) (s : ℝ) : Pieces where
  Y _ r := offset j+r*cos s
  J b r := deriv (stretch b) (offset j+r*cos s)
  Bx b r := d1 (B j b) (r*sin s) (stretch b (offset j+r*cos s))
  Bt b r := d2 (B j b) (r*sin s) (stretch b (offset j+r*cos s))
  P₀ b r := P j b (r*sin s) (stretch b (offset j+r*cos s))
  V₀ b r := V j b (r*sin s) (stretch b (offset j+r*cos s))

variable {j : Bool} {s h k : ℝ}

private theorem good (hh : h ∈ Scalar.strip) (hk : k ∈ Scalar.strip) (he : |h-k| ≤ tiny) :
    (pieces j s).Good (R j true s h) (R j false s k) := by
  have h₁ := R_mem (j:=j) (b:=true) (s:=s) hh
  have h₂ := R_mem (j:=j) (b:=false) (s:=s) hk
  have hx : |R j true s h| ≤ 6 := abs_le.mpr ⟨by linarith only [h₁.1],h₁.2.le⟩
  have hy : |R j false s k| ≤ 6 := abs_le.mpr ⟨by linarith only [h₂.1],h₂.2.le⟩
  have hxy := R_close (j:=j) (s:=s) hh hk he
  have hx' : |R j true s h| ≤ 19 := hx.trans (by norm_num)
  have hy' : |R j false s k| ≤ 19 := hy.trans (by norm_num)
  have hs : |offset j| ≤ 1 := by cases j <;> norm_num [offset]
  have hz : |(0:ℝ)| ≤ 1 := by norm_num
  have hX := coord_twin (abs_sin_le_one s) hz hx' hy' hxy
  have hi := coord_twin (u:=1) (by norm_num) hz hx' hy' hxy
  simp only [zero_add,mul_one] at hX hi
  have hY := coord_twin (abs_cos_le_one s) hs hx' hy' hxy
  have hT := stretch_twin (abs_cos_le_one s) hs hx' hy' hxy
  have hJ := stretchD_twin (abs_cos_le_one s) hs hx' hy' hxy
  have ht := R_tile (j:=j) (b:=true) (s:=s) hh
  have ht' := R_tile (j:=j) (b:=false) (s:=s) hk
  have g2 : 10^2 ≤ G^1 := by rw [pow_one]; exact G_ge 2 (by decide)
  have g4 : 10^4 ≤ G^1 := by rw [pow_one]; exact G_ge 4 (by decide)
  have ge : G^12 ≤ G^18 := G_mono (by decide)
  have gp : G^16 ≤ G^18 := G_mono (by decide)
  exact ⟨(hi.enlarge fine_large).mono fine_nonneg g2,
    (hY.enlarge fine_large).mono fine_nonneg g2,
    (hJ.enlarge fine_large).mono fine_nonneg g4,
    ((Energy.ctrl1 j).mono ge).angular hX hT ht ht',
    ((Energy.ctrl2 j).mono ge).angular hX hT ht ht',
    ((P_ctrl j).mono gp).angular hX hT ht ht',
    ((V_ctrl j).mono gp).angular hX hT ht ht'⟩

private lemma local_tile {b : Bool} (hh : h ∈ Scalar.strip) :
    ∀ᶠ z in 𝓝 (R j b s h), tile j (z*sin s) (stretch b (offset j+z*cos s)) := by
  have hlt : A j b s (R j b s h) < 53 := by
    rw [A_R hh]
    linarith only [hh.2]
  filter_upwards [isOpen_Ioo.mem_nhds (R_mem (j:=j) (b:=b) (s:=s) hh),
    (Polar.radial_cont j b s).continuousAt.eventually_lt continuousAt_const hlt] with z hz ha
  exact A_tile (Ioo_subset_Icc_self hz) ha.le

private lemma ar_eq {b : Bool} (hh : h ∈ Scalar.strip) :
    d2 (A j b) s =ᶠ[𝓝 (R j b s h)] (pieces j s).ar s b := by
  filter_upwards [local_tile (j:=j) (b:=b) (s:=s) hh] with z hz
  exact A_r_of_tile hz

private lemma az_eq {b : Bool} (hh : h ∈ Scalar.strip) :
    d1 (A j b) s =ᶠ[𝓝 (R j b s h)] (pieces j s).az s b := by
  filter_upwards [local_tile (j:=j) (b:=b) (s:=s) hh] with z hz
  exact A_s_of_tile hz

theorem compare (hh : h ∈ Scalar.strip) (hk : k ∈ Scalar.strip) (he : |h-k| ≤ tiny) :
    Twin broad (G^90) (fun b => H j b s) h k := by
  let x := R j true s h
  let y := R j false s k
  have g := good (j:=j) (s:=s) hh hk he
  have ar : Twin fine (G^27) (fun b => d2 (A j b) s) x y :=
    (g.ar s).congr (ar_eq hh) (ar_eq hk)
  have az : Twin fine (G^27) (fun b => d1 (A j b) s) x y :=
    (g.az s).congr (az_eq hh) (az_eq hk)
  have hp : Twin fine (G^27) (fun b => p j b s) x y := g.pr s
  have hw : Twin fine (G^27) (fun b => w j b s) x y := g.wz s
  have hr : Twin fine (G^0) (fun b _ => rate b) x y := Pieces.rate_bound Ctrl.rate
  have hn : Twin fine (G^56) (fun b => Num j b s) x y :=
    ((hp.bigmul az).bigsub (hw.bigmul ar)).mono fine_nonneg (G_mono (by decide))
  have hd : Twin fine (G^29) (fun b => Denom j b s) x y :=
    (ar.bigadd (hr.bigmul hp)).mono fine_nonneg (G_mono (by decide))
  have a₁ := R_lower (j:=j) (b:=true) (s:=s) hh
  have a₂ := R_lower (j:=j) (b:=false) (s:=s) hk
  have large : (1:ℝ)/10^7 ≤ 1/10^6 := by norm_num
  have hu := inverse_pair (ar.val.mono fine_nonneg (G_mono (by decide : 27 ≤ 29)))
    (large.trans a₁) (large.trans a₂)
  exact estimate_fraction (r:=fun b => R j b s) hn hd
    (R_denom_lower hh) (R_denom_lower hk) (R_h hh) (R_h hk) hu

theorem bounds (j : Bool) : Scalar.Bounds (H j) :=
  scalar_bounds (fun _ _ _ h => H_smooth h) (fun _ _ _ hx hy he => compare hx hy he)

#print axioms bounds
end
end Center75
