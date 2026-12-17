import Quartic75.Medium.UNEnergyHeight

/-!
# A supporting plane for the upper deficit

The negative logarithm of either positive concave conic lies above
its tangent plane. The radial conic also supplies a quadratic
remainder. Two points on the vertical center line suffice for
the comparison at any intervening height.
-/
namespace Mid75.Upper.Energy
noncomputable section
open Quartic75 Mid75.Upper.Geom
variable {b : Bool} {X t Y s : ℝ}

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y-Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

private theorem deltaZ (X t Y s : ℝ) :
    Z Y s-Z X t = -(X-Y)*Zi true X t - (t-s)*Zi false X t - ((X-Y)^2+(t-s)^2) := by
  simp only [Qid,Zi,u,w,Mid75.Geom.zi_true,Mid75.Geom.zi_false,point]
  ring

private theorem deltaL (b : Bool) (X t Y s : ℝ) :
    L b Y s-L b X t ≤ -(X-Y)*Li b true X t - (t-s)*Li b false X t := by
  have eq : L b Y s-L b X t =
      -(X-Y)*Li b true X t - (t-s)*Li b false X t -
      ((Data.p:ℝ)*(u Y s-u X t)^2 + (Data.q:ℝ)*(w Y s-w X t)^2) := by
    simp only [L,Li,u,w,point,Aux.U,Aux.W,Mid75.Geom.sl,Mid75.Geom.li,Mid75.Geom.vi,
      Mid75.Geom.vj,Aux.K,Aux.dK,Aux.shift,if_true,Bool.false_eq_true,if_false]
    ring
  have hp : (0:ℝ) ≤ Data.p := by linarith only [Chart.p_bounds.1]
  have hq : (0:ℝ) ≤ Data.q := by linarith only [Chart.q_bounds.1]
  rw [eq]
  exact sub_le_self _ (by positivity)

/-- The quadratic remainder is uniform in the perturbation. -/
theorem support (h : tile X t) (h' : tile Y s) :
    B b X t - B b Y s + ((X-Y)^2+(t-s)^2)/a^2 ≤
      (X-Y)*d1 (B b) X t + (t-s)*d2 (B b) X t := by
  let v := (X-Y)^2+(t-s)^2
  have hz := tangent (Zpos h) (Zpos h')
  rw [deltaZ] at hz
  have hz' : Real.log (Z Y s)-Real.log (Z X t) + v ≤
      (-(X-Y)*Zi true X t - (t-s)*Zi false X t)/Z X t := by
    have hv : v ≤ v/Z X t := (le_div_iff₀ (Zpos h)).mpr
      (mul_le_of_le_one_right (by unfold v; positivity) (range (b:=b) h).2.1)
    change _ ≤ (_-v)/_ at hz
    rw [sub_div] at hz
    linarith only [hz,hv]
  have hl := tangent (Lpos (b:=b) h) (Lpos (b:=b) h')
  have hl' := div_le_div_of_nonneg_right
    (hl.trans (div_le_div_of_nonneg_right (deltaL b X t Y s) (Lpos (b:=b) h).le))
    Chart.m_pos.le
  have hd := div_le_div_of_nonneg_right (add_le_add hz' hl') (sq_nonneg a)
  change _ ≤ (X-Y)*D true (B b) X t + (t-s)*D false (B b) X t
  rw [D_B_tile h,D_B_tile h,grad,grad,Mid75.Geom.nu_eq,B,B,F_eq h,F_eq h']
  unfold v at hd
  convert hd using 1 <;> ring

theorem B_support {u : ℝ} (h : tile X t) (hu : 0 ≤ u) (hv : u ≤ 26/100) :
    B false X t ≤ X*d1 (B false) X t + (t-u)*d2 (B false) X t := by
  have base {v : ℝ} (ht : tile 0 v) (hneg : B false 0 v ≤ 0) :
      B false X t ≤ X*d1 (B false) X t + (t-v)*d2 (B false) X t := by
    have gap := support (b:=false) h ht
    rw [sub_zero] at gap
    have pos : 0 ≤ (X^2+(t-v)^2)/a^2 := by positivity
    linarith only [gap,hneg,pos]
  rcases le_total (d2 (B false) X t) 0 with hl|hr
  · exact (base tile_zero B0.le).trans
      (add_le_add_right (mul_le_mul_of_nonpos_right (by linarith only [hu]) hl) _)
  · have hc : B false 0 (26/100) ≤ -1 := B_center (by norm_num) (by norm_num) (by norm_num)
    have ht : tile 0 (26/100) := (B_tile (hc.trans (by norm_num))).trans (by norm_num)
    exact (base ht (hc.trans (by norm_num))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hv]) hr) _)

open Filter Function MeasureTheory Set
open scoped Topology

private theorem partialContinuous {g : ℝ → ℝ → ℝ} (j : Bool)
    (h : ContDiffAt ℝ 1 (uncurry g) (X,t)) : ContinuousAt (uncurry (D j g)) (X,t) := by
  let v : ℝ × ℝ := if j then (1,0) else (0,1)
  have hc : ContinuousAt (fun p => fderiv ℝ (uncurry g) p v) (X,t) :=
    (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.eventually (by norm_num)] with p hp
  rcases p with ⟨x,y⟩
  have hd := (hp.differentiableAt (by norm_num)).hasFDerivAt
  cases j
  · exact (hd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).deriv
  · exact (hd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).deriv

theorem DD_continuous (i j : Bool) (h : tile X t) :
    ContinuousAt (uncurry (D j (D i (B b)))) (X,t) :=
  partialContinuous j ((ctrl i).smooth b X t h)

/-- All partials through order two can be integrated along a continuous
    curve in the tile. Both orientations are allowed. -/
theorem integrable (b i j : Bool) {p : ℝ → ℝ × ℝ} {l r : ℝ}
    (hp : ContinuousOn p (uIcc l r)) (ht : ∀ u ∈ uIcc l r, tile (p u).1 (p u).2) :
    IntervalIntegrable (uncurry (B b) ∘ p) volume l r ∧
    IntervalIntegrable (uncurry (D i (B b)) ∘ p) volume l r ∧
    IntervalIntegrable (uncurry (D j (D i (B b))) ∘ p) volume l r := by
  have aux (g : ℝ → ℝ → ℝ) (h : ∀ X t, tile X t → ContinuousAt (uncurry g) (X,t)) :
      IntervalIntegrable (uncurry g ∘ p) volume l r := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hg : ContinuousAt (uncurry g) (p u) := h _ _ (ht u hu)
    exact hg.comp_continuousWithinAt (hp u hu)
  exact ⟨aux _ (fun _ _ h => (smooth h).continuousAt),
    aux _ (fun _ _ h => ((ctrl i).smooth b _ _ h).continuousAt),
    aux _ (fun _ _ h => DD_continuous i j h)⟩

#print axioms integrable
#print axioms B_support
end
end Mid75.Upper.Energy
