import Quartic75.Exterior.EACurve
import Quartic75.Exterior.EAFraction
import Quartic75.Exterior.EADenom

/-! # Comparing the annular return and its limiting contour test -/
namespace Annular75
noncomputable section
open Set Real Filter
open scoped Topology
set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1800000

variable {j : Bool} {s h k : ℝ}

private theorem good (hh : h ∈ Scalar.strip j) (hk : k ∈ Scalar.strip j) (he : |h-k| ≤ tiny) :
    Components j s (R j true s h) (R j false s k) := by
  have h₁ := R_mem (j:=j) (b:=true) (s:=s) hh
  have h₂ := R_mem (j:=j) (b:=false) (s:=s) hk
  have hx : |R j true s h| ≤ 19 := abs_le.mpr ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩
  have hy : |R j false s k| ≤ 19 := abs_le.mpr ⟨by linarith only [h₂.1],by linarith only [h₂.2]⟩
  exact components (Radial.pieces hx hy (R_close (j:=j) (s:=s) hh hk he)) (R_tile (j:=j) (s:=s) (b:=true) hh) (R_tile (j:=j) (s:=s) (b:=false) hk)

private lemma is_inside {a c r d : ℝ} {f : ℝ → ℝ → ℝ} {T : ℝ → Prop}
    (hf : Continuous (Function.uncurry f))
    (ht : ∀ z ∈ Icc a c, f s z ≤ d → T z)
    (hx : r ∈ Ioo a c) (hr : f s r < d) : ∀ᶠ z in 𝓝 r, T z := by
  have ha : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  filter_upwards [isOpen_Ioo.mem_nhds hx,ha.continuousAt.eventually (gt_mem_nhds hr)] with z hz h
  exact ht z (Ioo_subset_Icc_self hz) h.le

private theorem local_tile {b : Bool} (hh : h ∈ Scalar.strip j) :
    ∀ᶠ z in 𝓝 (R j b s h), tile j (V s z) (X j b s z) :=
  is_inside (s:=s) (f:=A j b) (T:=fun z => tile j (V s z) (X j b s z)) (shape_est.continuous j b)
    (fun z => shape_est.A_tile (j:=j) (b:=b) (s:=s) (r:=z))
    (R_mem (j:=j) (b:=b) (s:=s) hh) ((A_R (j:=j) (b:=b) (s:=s) hh).trans_lt hh.2)

private lemma ar_eq {b : Bool} (hh : h ∈ Scalar.strip j) :
    d2 (A j b) s =ᶠ[𝓝 (R j b s h)] ar j b s := by
  filter_upwards [local_tile (j:=j) (b:=b) (s:=s) hh] with z hz
  exact A_r_of_tile hz

private lemma az_eq {b : Bool} (hh : h ∈ Scalar.strip j) :
    d1 (A j b) s =ᶠ[𝓝 (R j b s h)] az j b s := by
  filter_upwards [local_tile (j:=j) (b:=b) (s:=s) hh] with z hz
  exact A_s_of_tile hz

theorem compare (hh : h ∈ Scalar.strip j) (hk : k ∈ Scalar.strip j) (he : |h-k| ≤ tiny) :
    Twin broad (G^90) (fun b => H j b s) h k := by
  let x := R j true s h
  let y := R j false s k
  have g := good (j:=j) (s:=s) hh hk he
  have ar : Twin fine (G^27) (fun b => d2 (A j b) s) x y :=
    g.ar'.congr (ar_eq hh) (ar_eq hk)
  have az : Twin fine (G^27) (fun b => d1 (A j b) s) x y :=
    g.az'.congr (az_eq hh) (az_eq hk)
  have hp : Twin fine (G^27) (fun b => rad j b s) x y := g.pr
  have hw : Twin fine (G^27) (fun b => ang j b s) x y := g.wz
  have hr : Twin fine (G^0) (fun b _ => rate b) x y := rate_bound
  have hn : Twin fine (G^56) (fun b => Num j b s) x y :=
    ((hp.annul_mul az).annul_sub (hw.annul_mul ar)).mono fine_nonneg (G_mono (by decide))
  have hd : Twin fine (G^29) (fun b => Denom j b s) x y :=
    (ar.annul_add (hr.annul_mul hp)).mono fine_nonneg (G_mono (by decide))
  have a₁ := R_lower (j:=j) (b:=true) (s:=s) hh
  have a₂ := R_lower (j:=j) (b:=false) (s:=s) hk
  have large : (1:ℝ)/10^8 ≤ 1/10^7 := by norm_num
  have hu := inverse_pair (ar.val.mono fine_nonneg (G_mono (by decide : 27 ≤ 29)))
    (large.trans a₁) (large.trans a₂)
  exact estimate_fraction (r:=fun b => R j b s) hn hd
    (R_denom_lower hh) (R_denom_lower hk) (R_h hh) (R_h hk) hu

theorem bounds (j : Bool) : Scalar.Bounds j (H j) :=
  scalar_bounds (fun _ _ _ h => H_smooth h) (fun _ _ _ hx hy he => compare hx hy he)

#print axioms bounds
end
end Annular75
