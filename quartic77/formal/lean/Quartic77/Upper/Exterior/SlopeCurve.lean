import Quartic77.Upper.Exterior.SlopeFrame

/-!
# Trial and exact parameterizations of the three inward pieces

On both end pieces v increases toward the axis. On the middle
piece it increases with Q. Only the first piece uses relative
power error.
-/
namespace Lower77.Flow
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {F x y z ε t : ℝ}
local notation "m" => Chart.m

def sigma (v : ℝ) := (1-v)/2

theorem sigma_mem (h : x ∈ unit) : sigma x ∈ I := by
  unfold sigma
  constructor <;> linarith only [h.1,h.2]

theorem sigma_sq (h : x ∈ unit) : (sigma x)^2 ∈ I := by
  have h₁ := sigma_mem h
  exact ⟨sq_nonneg _, by nlinarith only [h₁.1,h₁.2]⟩

theorem sigma_der (v : ℝ) : HasDerivAt sigma (-1/2) v :=
  ((hasDerivAt_id' v).const_sub 1).div_const 2

def Frame.turn (p : Frame) (i : Bool) := if i then p.A else p.B
def Frame.limit (p : Frame) (i : Bool) := if i then p.lo else p.hi
def Frame.curve (p : Frame) (i : Bool) (v : ℝ) := Arc.Z (p.turn i) (p.limit i) (sigma v)
def Frame.center (p : Frame) := blend p.lo p.hi
def Frame.wall (p : Frame) := blend p.L p.R
def Frame.dist (p : Frame) (i : Bool) := p.limit i-p.turn i

variable {p : Frame} {i : Bool}

theorem Frame.endL (p : Frame) (i : Bool) : p.curve i (-1) = p.limit i := by
  norm_num [Frame.curve,sigma,Arc.Z_one]
theorem Frame.endR (p : Frame) (i : Bool) : p.curve i 1 = p.turn i := by
  norm_num [Frame.curve,sigma,Arc.Z_zero]
theorem Frame.curve_der (p : Frame) (i : Bool) (v : ℝ) :
    HasDerivAt (p.curve i) (-p.dist i*sigma v) v := by
  apply ((Arc.Z_der _ _ _).comp v (sigma_der v)).congr_deriv
  unfold Frame.dist
  ring

theorem Frame.lower (h : p.A ≤ p.lo) (hv : t ∈ unit) : p.curve true t ∈ Icc p.A p.lo :=
  between h (sigma_sq hv)

theorem Frame.upper (h : p.hi ≤ p.B) (hv : t ∈ unit) : p.curve false t ∈ Icc p.hi p.B := by
  have he := sigma_sq hv
  have hi : 1-(sigma t)^2 ∈ I := ⟨sub_nonneg.mpr he.2,sub_le_self _ he.1⟩
  rw [show p.curve false t = blend p.hi p.B (1-(sigma t)^2) by
    unfold Frame.curve Frame.turn Frame.limit Arc.Z blend
    simp only [Bool.false_eq_true,if_false]
    ring]
  exact between h hi

theorem Prepared.rest (hp : Prepared F p) (hv : t ∈ unit) (i : Bool) : p.A ≤ p.curve i t := by
  cases i
  · exact (hp.low.trans hp.ord).trans (Frame.upper hp.high hv).1
  · exact (Frame.lower hp.low hv).1

theorem Prepared.guard (hp : Prepared F p) (ht : Good F) (hu : x ∈ unit) (hv : y ∈ unit)
    (h : x ≤ y) (i : Bool) : guard i F (p.curve i x) (p.curve i y) := by
  cases i
  · have hl : sigma y ≤ sigma x := by unfold sigma; linarith only [h]
    have hh := pow_le_pow_left₀ (sigma_mem hv).1 hl 2
    change p.B+(p.hi-p.B)*sigma x^2 ≤ p.B+(p.hi-p.B)*sigma y^2
    exact add_le_add_right (mul_le_mul_of_nonpos_left hh (sub_nonpos.mpr hp.high)) _
  · have hx := Frame.lower hp.low hu
    change 1/1000 ≤ kAt F (p.curve true x)
    have hk := k_anti F (by linarith only [hp.pos,hx.1] : 0 < p.curve true x) hx.2
    rw [hp.start ht] at hk
    exact hp.power.trans hk

theorem turn_eq (F : ℝ) (i : Bool) : (frame F).turn i = Arc.endpt i F := rfl
theorem mark_mem (ht : Good F) (i : Bool) : (frame F).limit i ∈ Ioo (a F) (b F) := by
  cases i
  · exact ht.markY.inside
  · exact ht.markZ.inside

theorem curve_low (ht : Good F) (i : Bool) (hv : t ∈ unit) : a F ≤ (frame F).curve i t := by
  cases i
  · exact (ht.markY.inside.1.le.trans (Frame.upper (p:=frame F) ht.order.2.2.le hv).1)
  · exact (Frame.lower (p:=frame F) ht.order.1.le hv).1

theorem Close.left (h : Close F p ε) : |p.lo-(frame F).lo| ≤ ε := by
  simp only [Frame.lo,frame,h.exact,sub_self,abs_zero]; exact h.error

theorem Close.turn (h : Close F p ε) (i : Bool) : |p.turn i-(frame F).turn i| ≤ ε := by
  cases i
  · exact h.high
  · exact h.low

theorem Close.limit (h : Close F p ε) (i : Bool) : |p.limit i-(frame F).limit i| ≤ ε := by
  cases i
  · exact h.top
  · exact h.left

theorem Close.curve (h : Close F p ε) (i : Bool) (hv : t ∈ unit) :
    |p.curve i t-(frame F).curve i t| ≤ ε :=
  close_blend (h.turn i) (h.limit i) (sigma_sq hv)

theorem Close.center (h : Close F p ε) (hv : t ∈ I) :
    |p.center t-(frame F).center t| ≤ ε :=
  close_blend h.left h.top hv

theorem Close.curve_drift (h : Close F p ε) (hp : Prepared F p) (ht : Good F) (i : Bool) (hv : t ∈ unit) :
    |kAt F (p.curve i t)-kAt F ((frame F).curve i t)| ≤ 5000000*ε :=
  h.drift hp ht (hp.rest hv i) (curve_low ht i hv) (h.curve i hv)

theorem Close.center_drift (h : Close F p ε) (hp : Prepared F p) (ht : Good F) (hv : t ∈ I) :
    |kAt F (p.center t)-kAt F ((frame F).center t)| ≤ 5000000*ε :=
  h.drift hp ht (hp.low.trans (between hp.ord hv).1)
    (ht.order.1.le.trans (between ht.order.2.1.le hv).1) (h.center hv)

end
end Lower77.Flow
