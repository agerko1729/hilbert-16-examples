import Quartic77.Upper.Chord.WInverse

/-! # The extended chord graph -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

def Rect (h x : ℝ) := |h| < rad^2 ∧ |x-ξ| < rad
def Y (h x : ℝ) := Classical.epsilon
  (fun y => |y-wall| < Yrad ∧ F x y = Chart.T-h)

variable {x y z h : ℝ}

theorem Yrad_pos  : 0 < Yrad := by rw [rad2]; exact mul_pos (by norm_num) (sq_pos_of_pos rad_pos)

theorem Rect.eventually (e : Rect h x) : ∀ᶠ p in 𝓝 (h,x), Rect p.1 p.2 :=
  ((continuousAt_fst.abs.eventually_lt continuousAt_const e.1).and
    ((continuousAt_snd.sub continuousAt_const).abs.eventually_lt continuousAt_const e.2))

theorem rect_chord (hh : h ∈ band) (hx : x ∈ Icc (L h) (R h)) : Rect h x :=
  ⟨by rw [abs_of_pos hh.1]; exact hh.2, (endpoints hh).small hx⟩

theorem wall_bound (hx : |x-ξ| ≤ rad) : |F x wall - Chart.T| ≤ 2*rad^2 := by
  have e := wall_model hx
  let g := F x wall - Chart.T
  have hd : (x-ξ)^2 ≤ rad^2 := by
    rw [←sq_abs (x-ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have ha : |κ^2*g| ≤ |κ^2*g+(x-ξ)^2| + (x-ξ)^2 := by
    have hz := abs_sub (κ^2*g+(x-ξ)^2) ((x-ξ)^2)
    rwa [add_sub_cancel_right,abs_of_nonneg (sq_nonneg (x-ξ))] at hz
  rw [abs_mul,abs_of_nonneg (sq_nonneg κ)] at ha
  have hb := mul_le_mul_of_nonneg_left (hx.trans rad_small) (sq_nonneg rad)
  have hg := mul_le_mul_of_nonneg_right
    (show 4/5 ≤ κ^2 by nlinarith only [κ_range.1]) (abs_nonneg g)
  change |κ^2*g+(x-ξ)^2| ≤ _ at e
  change |g| ≤ _
  linarith only [ha,e,hb,hd,hg,sq_nonneg rad]

theorem Patch.growth (a : Patch x y) (b : Patch x z) (hle : y ≤ z) :
    (z-y)/2 ≤ F x z - F x y := by
  have he (t : ℝ) (ht : t ∈ Icc y z) : Patch x t := by
    refine ⟨a.1,abs_le.mpr ?_⟩
    constructor <;> linarith only [ht.1,ht.2,(abs_le.mp a.2).1,(abs_le.mp b.2).2]
  have hg := Cap77.Polar.growth (C := 1/2) hle
    (fun t ht => (he t ht).vert.differentiableAt)
    (fun t ht => by rw [(he t ht).vert.deriv]; exact (he t ht).near.fy.le)
  linarith only [hg]

theorem Patch.unique (a : Patch x y) (b : Patch x z) (he : F x y = F x z) : y = z := by
  rcases le_total y z with e|e
  · linarith only [he,e,a.growth b e]
  · linarith only [he,e,b.growth a e]

theorem Rect.solution (e : Rect h x) : |Y h x-wall| < Yrad ∧ F x (Y h x) = Chart.T-h := by
  let a := wall-Yrad
  let b := wall+Yrad
  have hp := Yrad_pos
  have hl : a ≤ wall := sub_le_self _ hp.le
  have hr : wall ≤ b := le_add_of_nonneg_right hp.le
  have he (t : ℝ) (ht : t ∈ Icc a b) : Patch x t := by
    refine ⟨e.2.le,abs_le.mpr ?_⟩
    change wall-Yrad ≤ t ∧ t ≤ wall+Yrad at ht
    constructor <;> linarith only [ht.1,ht.2]
  have hw := patch_wall e.2.le
  have h₁ := (he a ⟨le_rfl,hl.trans hr⟩).growth hw hl
  have h₂ := hw.growth (he b ⟨hl.trans hr,le_rfl⟩) hr
  have ha : wall-a = 10*rad^2 := by unfold a; rw [rad2];ring
  have hb : b-wall = 10*rad^2 := by unfold b; rw [rad2];ring
  rw [ha] at h₁
  rw [hb] at h₂
  obtain ⟨hu,hv⟩ := abs_le.mp (wall_bound e.2.le)
  obtain ⟨hs,ht⟩ := abs_lt.mp e.1
  have hroot : Chart.T-h ∈ Ioo (F x a) (F x b) := by
    constructor <;> linarith only [h₁,h₂,hu,hv,hs,ht]
  obtain ⟨t,hm,hf⟩ := intermediate_value_Ioo (hl.trans hr)
    (fun t ht' => (he t ht').vert.continuousAt.continuousWithinAt) hroot
  refine Classical.epsilon_spec (p := fun y => |y-wall| < Yrad ∧ F x y = Chart.T-h)
    ⟨t,abs_lt.mpr ?_,hf⟩
  change wall-Yrad < t ∧ t < wall+Yrad at hm
  constructor <;> linarith only [hm.1,hm.2]

theorem Rect.patch (e : Rect h x) : Patch x (Y h x) := ⟨e.2.le,e.solution.1.le⟩

theorem Rect.wall (e : Rect h x) (ht : Contact.height x = Chart.T-h) :
    Y h x = wall := e.patch.unique (patch_wall e.2.le) (e.solution.2.trans ht.symm)

theorem Rect.smooth (e : Rect h x) : ContDiffAt ℝ 1 (uncurry Y) (h,x) := by
  let t := Y h x
  let g := fun p : (ℝ × ℝ) × ℝ => F p.1.2 p.2 + p.1.1
  have hp := e.patch
  have hg : ContDiffAt ℝ 1 g ((h,x),t) :=
   (hp.f_smooth.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2,p.2)) ((h,x),t) (by fun_prop)).add
      (by fun_prop)
  have hj : {u : ℝ | |u-Quartic77.Chord.wall| < Yrad} ∈ 𝓝 t :=
    (continuousAt_id.sub continuousAt_const).abs.eventually_lt continuousAt_const e.solution.1
  apply solution_smooth (U := uncurry Y) hg (hp.vert.add_const h)
    (ne_of_gt (lt_trans (by norm_num) hp.near.fy)) hj
  filter_upwards [e.eventually] with a ha z hz he
  apply ha.patch.unique ⟨ha.2.le,hz.le⟩
  change F a.2 z + a.1 = F x (Y h x)+h at he
  linarith only [ha.solution.2,e.solution.2,he]

theorem Rect.direction {H X : ℝ → ℝ} {t a b : ℝ} (e : Rect (H t) (X t))
   (hh : HasDerivAt H a t) (hx : HasDerivAt X b t) :
    HasDerivAt (fun z => Y (H z) (X z))
      ((-a - Fx (X t) (Y (H t) (X t))*b)/Fy (X t) (Y (H t) (X t))) t := by
  have hy := Cap77.along e.smooth.differentiableAt_one hh hx
  obtain ⟨hq,hk,_⟩ := e.patch.near.chart
  have ht := F_deriv hx hy hq.ne' hk.ne'
  have he : (fun z => F (X z) (Y (H z) (X z))) =ᶠ[𝓝 t] fun z => Chart.T-H z := by
    filter_upwards [(hh.continuousAt.prodMk hx.continuousAt).eventually e.eventually] with z hz
    exact hz.solution.2
  have ha := ht.unique ((hh.const_sub Chart.T).congr_of_eventuallyEq he)
  apply hy.congr_deriv
  rw [eq_div_iff (ne_of_gt (lt_trans (by norm_num) e.patch.near.fy))]
  linarith only [ha]

theorem Rect.horizontal (e : Rect h x) :
    HasDerivAt (Y h) (-Fx x (Y h x)/Fy x (Y h x)) x := by
  simpa using e.direction (hasDerivAt_const x h) (hasDerivAt_id' x)

theorem Rect.vertical (e : Rect h x) :
    HasDerivAt (fun z => Y z x) (-1/Fy x (Y h x)) h := by
  simpa using e.direction (hasDerivAt_id' h) (hasDerivAt_const h x)


end
end Quartic77.Chord.Wide
