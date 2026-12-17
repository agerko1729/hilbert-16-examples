import Quartic77.Macro.TurnChart
import Quartic77.Macro.TurnDensity
import Quartic77.Macro.LOBase

/-! # The two one-dimensional tests on a common oriented arc -/
namespace Low77.Turn
open Quartic77.Fixed Set MeasureTheory
noncomputable section
variable {F s : ℝ}

def mark (F : ℝ) (j : Bool) := if j then y F true else -y F false

theorem mark_sq (F : ℝ) (j : Bool) : (mark F j)^2 = (y F j)^2 := by
  cases j <;> simp [mark]
theorem mark_order (F : ℝ) : mark F false ≤ mark F true :=
  (neg_nonpos.mpr (y_nn F false)).trans (y_nn F true)

theorem Span.inside (h : Span F) (hs : s ∈ uIcc (mark F false) (mark F true)) : Interior F s := by
  rw [uIcc_of_le (mark_order F)] at hs
  exact h.interior (abs_le.mpr ⟨(neg_le_neg h.ys).trans hs.1,hs.2⟩)

theorem Span.z_mark (h : Span F) (j : Bool) : z F (mark F j) = Qj F j := by
  rw [z,N,mark_sq,←N,←z,z_y h.good]

theorem Span.k_mark (h : Span F) (j : Bool) : kap F (mark F j) = Kj F j := by
  rw [kap,h.z_mark,←z_y h.good,←kap,kap_y h.good]

theorem Span.coord_mark (h : Span F) (i j : Bool) :
    coord i F (mark F j) = Xj F i j := by
  have hm : Interior F (mark F j) := by
    apply h.inside
    cases j
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have he := hm.conic i
  rw [h.z_mark,h.k_mark] at he
  have hp : C i*Qj F j-Kj F j = C i-1 + d i*(Xj F i j)^2 := wall_conic i (x j F)
  have hd : d i ≠ 0 := by
    cases i
    · exact Mid.d_pos.ne'
    · exact neg_ne_zero.mpr Mid.d_pos.ne'
  have heq := mul_left_cancel₀ hd (add_left_cancel (he.symm.trans hp))
  have ha : |coord i F (mark F j)| = |Xj F i j| := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq_eq_abs,heq]
  cases i
  · rw [abs_of_neg (h.west j),abs_of_neg (show coord false F (mark F j) < 0
       from neg_neg_of_pos (hm.pos false))] at ha
    exact neg_injective ha
  · cases j
    · have hu : coord true F (mark F false) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (y_nn ..)) (hm.pos true).le
      rw [abs_of_nonpos h.lower,abs_of_nonpos hu] at ha
      exact neg_injective ha
    · have hu : 0 ≤ coord true F (mark F true) :=
        mul_nonneg (y_nn ..) (hm.pos true).le
      rwa [abs_of_nonneg h.upper,abs_of_nonneg hu] at ha

theorem Interior.jac_cont (h : Interior F s) (i : Bool) : ContinuousAt (jac i F) s := by
  have hs : Continuous (sec i) := by cases i <;> unfold sec <;> simp <;> fun_prop
  have he : ContinuousAt (fun t => Chart.m*kap F t/z F t) s :=
    (continuousAt_const.mul h.kd.continuousAt).div (zd ..).continuousAt h.zpos.ne'
  exact ((continuousAt_const.mul (continuousAt_const.add he)).mul hs.continuousAt).div
    (continuousAt_const.mul (h.md i).continuousAt) (mul_pos Mid.d_pos (h.pos i)).ne'

theorem Span.integrate (h : Span F) (i : Bool) (f : Bool → ℝ → ℝ → ℝ)
    (hc : Continuous (f i F)) :
    total f i F = ∫ s in mark F false..mark F true, f i F (coord i F s) * jac i F s := by
  have hd (s : ℝ) (hs : s ∈ uIcc (mark F false) (mark F true)) :=
    (integral_der hc (coord i F s)).comp s ((h.inside hs).cd i)
  have hv : IntervalIntegrable (fun s => f i F (coord i F s) * jac i F s)
      volume (mark F false) (mark F true) := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have hb := h.inside hs
    exact ((hc.continuousAt.comp (hb.cd i).continuousAt).mul (hb.jac_cont i)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hv]
  dsimp only [Function.comp_apply]
  rw [h.coord_mark,h.coord_mark]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 (Xj F i false))
    (hc.intervalIntegrable (Xj F i false) (Xj F i true))
  change (∫ s in Xj F i false..Xj F i true, f i F s) = _
  linarith only [he]

/-- The common Jacobian factor. The true branch gives the value test. -/
def kernel (i : Bool) (v : Bool) (F s : ℝ) :=
  let r := rho i (z F s) (kap F s)
  R F * sec i s / (d false * mag i F s * (z F s)^2) *
    (if v then M i (z F s) r * (1 + Chart.m * (1-r)) else H i (z F s))

def integrand (v : Bool) (F s : ℝ) := kernel true v F s - kernel false v F s
def arc (v : Bool) (F : ℝ) := ∫ s in mark F false..mark F true, integrand v F s

theorem Interior.arc_value (h : Interior F s) (i : Bool) :
    D i F (coord i F s) * jac i F s = kernel i true F s := by
  rw [D_eq,(h.recover i).1,(h.recover i).2,jac,kernel,if_pos rfl]
  have hc := C_pos i
  have hz := h.zpos
  have hd := Mid.d_pos
  have hm := h.pos i
  rw [show 1-rho i (z F s) (kap F s) = kap F s/(C i*z F s) by rw [rho,sub_sub_cancel]]
  field_simp

theorem Interior.arc_slope (h : Interior F s) (i : Bool) :
    A i F (coord i F s) * jac i F s = kernel i false F s := by
  rw [A,(h.recover i).1,(h.recover i).2,jac,kernel,if_neg Bool.false_ne_true]
  have hc := C_pos i
  have hz := h.zpos
  have hd := Mid.d_pos
  have hm := h.pos i
  have hk := h.kpos
  have hp := Chart.m_pos
  field_simp

def density (v : Bool) := if v then D else A
theorem density_cont (i v : Bool) (F : ℝ) : Continuous (density v i F) := by
  cases v
  · exact As_cont i F
  · exact Ds_cont i F

theorem Interior.formula (h : Interior F s) (i v : Bool) :
    density v i F (coord i F s) * jac i F s = kernel i v F s := by
  cases v
  · exact h.arc_slope i
  · exact h.arc_value i

theorem Interior.kernel_cont (h : Interior F s) (i v : Bool) :
    ContinuousAt (kernel i v F) s := by
  have hc := ((density_cont i v F).continuousAt.comp (h.cd i).continuousAt).mul (h.jac_cont i)
  exact hc.congr_of_eventuallyEq (h.eventually.mono (fun _ h => (h.formula i v).symm))

theorem Span.arc_eq (h : Span F) (v : Bool) :
    diff (mass (density v) F) F = arc v F := by
  have hc (i : Bool) := density_cont i v F
  have hv (i : Bool) : IntervalIntegrable (kernel i v F) volume (mark F false) (mark F true) :=
    ContinuousOn.intervalIntegrable
      (fun _ hs => ((h.inside hs).kernel_cont i v).continuousWithinAt)
  have he (i : Bool) : total (density v) i F =
      ∫ s in mark F false..mark F true, kernel i v F s := by
    rw [h.integrate i _ (hc i)]
    exact intervalIntegral.integral_congr (fun _ hs => (h.inside hs).formula i v)
  rw [diff_mass_eq hc,he,he]
  unfold arc integrand
  rw [intervalIntegral.integral_sub (hv true) (hv false)]

theorem Span.value (h : Span F) :
    test F = diff cut F + ref F + shift true F - shift false F + arc true F :=
  h.good.value.trans (congrArg _ (h.arc_eq true))

theorem Span.slope (h : Span F) :
    deriv test F = Chart.m * (diff cut F - diff (fun t => (Data.g:ℝ)/Q t) F +
      arc false F - test F) := by
  rw [h.good.slope_eq,← h.arc_eq]
  rfl

end
end Low77.Turn
