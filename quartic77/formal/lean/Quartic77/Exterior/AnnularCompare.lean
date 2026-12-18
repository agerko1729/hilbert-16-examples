import Quartic77.Exterior.AnnularForm
import Quartic77.Exterior.AnnularScalar
import Quartic77.Exterior.AnnularShape
import Quartic77.Exterior.AnnularBasis

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAFraction, EADenom, EACompare. -/

namespace Annular77
open Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 520

/-- C¹ estimates for the quotient defining the scalar ODE after
substitution of the actual and nominal inverse radii. -/
theorem estimate_fraction {N D r : FN₁} {x y u v : ℝ}
    (hn : Twin fine (G^56) N (r true x) (r false y))
    (hd : Twin fine (G^29) D (r true x) (r false y))
    (hp : 1/10^8 ≤ D true (r true x)) (hp' : 1/10^8 ≤ D false (r false y))
    (hr : HasDerivAt (r true) u x) (hr' : HasDerivAt (r false) v y)
    (hu : PairBound broad (10^8) u v) :
    Twin broad (G^90) (fun b z => N b (r b z) / D b (r b z)) x y := by
  have hh : 0 < (1/10^8:ℝ) := by norm_num
  have h₁ := ((hn.left.hasDerivAt.div hd.left.hasDerivAt (hh.trans_le hp).ne').comp x hr)
  have h₂ := ((hn.right.hasDerivAt.div hd.right.hasDerivAt (hh.trans_le hp').ne').comp y hr')
  have hi := inverse_pair hd.val hp hp'
  have n₀ := hn.val.enlarge fine_le_broad
  have n₁ := hn.der.enlarge fine_le_broad
  have d₀ := hd.val.enlarge fine_le_broad
  have d₁ := hd.der.enlarge fine_le_broad
  refine Cap75.Twin.of_der h₁ h₂ ?_ ?_
  · refine (n₀.mul hi).mono broad_nonneg ?_
    calc
      _ = (2*10^8)*G^56 := by ring
      _ ≤ G^57 := G_step (le_trans (by norm_num) (G_ge 9 (by decide))) _
      _ ≤ _ := G_mono (by decide)
  · rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, pow_two, pow_two]
    refine ((((n₁.mul d₀).sub (n₀.mul d₁)).mul (hi.mul hi)).mul hu).mono broad_nonneg ?_
    calc
      _ = (32*10^24)*G^85 := by ring
      _ ≤ G^86 := G_step (le_trans (by norm_num) (G_ge 26 (by decide))) _
      _ ≤ _ := G_mono (by decide)

private lemma broad_small : G^90 * broad ≤ 1/G^50 := by
  unfold broad
  rw [← mul_assoc,← pow_add]
  exact suppressed (by decide)

theorem scalar_bounds {j : Bool} {f : FN}
    (hs : ∀ b s h, h ∈ Scalar.strip j → ContDiffAt ℝ 1 (Function.uncurry (f b)) (s,h))
    (ht : ∀ s x y, x ∈ Scalar.strip j → y ∈ Scalar.strip j → |x-y| ≤ tiny →
      Twin broad (G^90) (fun b => f b s) x y) : Scalar.Bounds j f := by
  have hd (s h : ℝ) (hh : h ∈ Scalar.strip j) := ht s h h hh hh (by simpa using tiny_pos.le)
  refine ⟨hs,?_,?_,?_,?_⟩
  · intro b s h hh
    cases b
    · exact (hd s h hh).val.right
    · exact (hd s h hh).val.left
  · intro b s h hh
    cases b
    · exact (hd s h hh).der.right
    · exact (hd s h hh).der.left
  · exact fun s x y hx hy hxy => (ht s x y hx hy hxy).val.close.trans broad_small
  · exact fun s x y hx hy hxy => (ht s x y hx hy hxy).der.close.trans broad_small

end
end Annular77

/-! # Nonvanishing and local smoothness of the angular return equation -/
namespace Annular77
open Set Function Real
noncomputable section
set_option autoImplicit false

variable {j b : Bool} {s r h : ℝ}
local notation "J" => Icc (1/10^6:ℝ) 6
local notation "E" => Ioo (554/100:ℝ) (hi j)
local notation "D" => Icc (552/100:ℝ) (hi j)

theorem rad_size (hr : r ∈ J) (ht : tile j (V s r) (X j b s r)) : |rad j b s r| ≤ G^22 := by
  have hp := (P_ctrl j).val.size b _ _ ht
  have hu := (T_ctrl j).val.size b _ _ ht
  have hv : |Xr j b s r| ≤ 2*G := by
    cases b
    · exact (Shape.Xrpair j s hr).right
    · exact (Shape.Xrpair j s hr).left
  refine (Cap77.Geom.plus (Cap77.Geom.prod hp (show |-cos s| ≤ 1 by rw [abs_neg]; exact abs_cos_le_one s))
    (Cap77.Geom.prod hu hv)).trans ?_
  calc
    _ ≤ 3*G^21 := by
      have h := mul_le_mul_of_nonneg_left G_one (pow_nonneg G_pos.le 20)
      linarith only [h]
    _ ≤ _ := G_step (by linarith only [G_ten]) 21

private theorem pullback_smooth (ht : tile j (V s r) (X j b s r)) :
    ContDiffAt ℝ 1 (uncurry (rad j b)) (s,r) ∧ ContDiffAt ℝ 1 (uncurry (ang j b)) (s,r) := by
  have hv := (Polar.V_smooth.prodMk (Polar.X_smooth j b)).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  let a := fun t : ℝ × ℝ => (V t.1 t.2,X j b t.1 t.2)
  have hP := ((P_ctrl j).smooth b _ _ ht).comp (f:=a) (s,r) hv.contDiffAt
  have hT := ((T_ctrl j).smooth b _ _ ht).comp (f:=a) (s,r) hv.contDiffAt
  have hd : Xr j b = d2 (X j b) := by
    funext x y
    exact (Polar.Xr_der j b x y).deriv.symm
  have he : Xs j b = d1 (X j b) := by
    funext x y
    exact (Polar.Xs_der j b x y).deriv.symm
  have hr : ContDiffAt ℝ 1 (uncurry (Xr j b)) (s,r) := by
    rw [hd]
    exact d2_smooth (Polar.X_smooth j b).contDiffAt
  have hs : ContDiffAt ℝ 1 (uncurry (Xs j b)) (s,r) := by
    rw [he]
    exact d1_smooth (Polar.X_smooth j b).contDiffAt
  have hc : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => -cos z.1) (s,r) := by fun_prop
  have hq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.2*sin z.1) (s,r) := by fun_prop
  exact ⟨(hP.mul hc).add (hT.mul hr),(hP.mul hq).add (hT.mul hs)⟩

theorem denom_lower (hr : r ∈ J) (ha : A j b s r ∈ D) : 1/10^8 ≤ Denom j b s r := by
  have ht := shape_est.A_tile hr ha.2
  have he := (Ctrl.rate (j:=j)).val.size b _ _ ht
  have hp := Cap77.Geom.prod he (rad_size hr ht)
  have hs : tiny * G^22 ≤ 1/10^9 := by
    have hu := suppressed (m:=22) (n:=1) (by decide)
    rw [pow_one,mul_comm] at hu
    exact hu.trans (one_div_le_one_div_of_le (by positivity) (G_ge 9 (by decide)))
  unfold Denom
  linarith only [(abs_le.mp (hp.trans hs)).1, shape_est.A_lower hr ha]

theorem denom_pos (hr : r ∈ J) (ha : A j b s r ∈ D) : 0 < Denom j b s r :=
  lt_of_lt_of_le (by norm_num) (denom_lower hr ha)

private theorem R_height_mem (hh : h ∈ E) : A j b s (R j b s h) ∈ D := by
  rw [shape_est.A_R hh]
  exact ⟨by linarith only [hh.1],hh.2.le⟩

theorem R_denom_lower (hh : h ∈ E) : 1/10^8 ≤ Denom j b s (R j b s h) :=
  denom_lower (Ioo_subset_Icc_self (shape_est.R_mem hh)) (R_height_mem hh)

theorem R_denom_pos (hh : h ∈ E) : 0 < Denom j b s (R j b s h) :=
  lt_of_lt_of_le (by norm_num) (R_denom_lower hh)

theorem Num_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 1 (uncurry (Num j b)) (s,r) := by
  have ht := shape_est.A_tile hr ha
  have hA := shape_est.smooth ht
  obtain ⟨hr',hs'⟩ := pullback_smooth ht
  exact (hr'.mul (d1_smooth hA)).sub (hs'.mul (d2_smooth hA))

theorem Denom_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 1 (uncurry (Denom j b)) (s,r) := by
  have ht := shape_est.A_tile hr ha
  exact (d2_smooth (shape_est.smooth ht)).add (contDiffAt_const.mul (pullback_smooth ht).1)

theorem H_smooth (hh : h ∈ E) : ContDiffAt ℝ 1 (uncurry (H j b)) (s,h) := by
  have hr := Ioo_subset_Icc_self (shape_est.R_mem (b:=b) (s:=s) hh)
  have ha := (R_height_mem (b:=b) (s:=s) hh).2
  have hd := (R_denom_pos (b:=b) (s:=s) hh).ne'
  have hu := (Num_smooth hr ha).div (Denom_smooth hr ha) hd
  exact hu.comp (f:=fun z : ℝ × ℝ => (z.1,R j b z.1 z.2)) (s,h)
    (contDiffAt_fst.prodMk (shape_est.R_smooth hh))

end
end Annular77

/-! # Comparing the annular return and its limiting contour test -/
namespace Annular77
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

end
end Annular77
