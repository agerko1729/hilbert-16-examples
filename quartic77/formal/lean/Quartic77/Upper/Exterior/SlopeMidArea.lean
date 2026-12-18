import Quartic77.Upper.Exterior.SlopeMiddle

/-! # Uniform integrated bounds on a middle panel -/
namespace Lower77.Box.Middle
open Quartic77.Fixed Quartic77.Packed Flow Coeff Set
set_option autoImplicit false
variable {F u v : ℝ} {s : Shape} {i : Bool} {w : Middle}

def rgrid (w : Middle) (s : Shape) (i : Bool) : Grid :=
  ⟨240+max s.n (2*(w.rootP i).n),2+max w.k.width (2*(w.rootP i).width)⟩
def igrid (w : Middle) (s : Shape) (i : Bool) : Grid :=
  ⟨314+2*s.n+max s.n ((w.rootP i).n+(w.prim i).n),3+(w.rootP i).width+(w.prim i).width⟩

def residual (w : Middle) (s : Shape) (i : Bool) :=
  let g := w.rgrid s i
  let z := w.codeZ (s.finalM g)
  let k := (w.k.enc g).bump s.d
  let r := (w.rootP i).enc g
  cDelta g*(r*r) - (if i then cGap z-k else cOne g-cp g+cp g*z+k)

def output (w : Middle) (s : Shape) (i : Bool) :=
  let g := w.igrid s i
  let z := w.codeZ (s.finalM g)
  let d := w.codeD (s.finalM g)
  let r := ((w.rootP i).enc g).bump s.rad
  (w.prim i).der g*(cTwo g*cDelta g*(z*z)*r)-d*cE i z

def Axis (w : Middle) (s : Shape) (i : Bool) : Prop :=
  (w.rootP i).Range 1 1024 128 ∧ (w.residual s i).Small (s.rad+4) ∧
    (w.output s i).Small (s.out+s.den)
  deriving Decidable
def Check (w : Middle) (s : Shape) : Prop := w.Power s ∧ w.Axis s true ∧ w.Axis s false
  deriving Decidable

theorem Check.axis (hc : w.Check s) (i : Bool) : w.Axis s i := by
  cases i
  · exact hc.2.2
  · exact hc.2.1

noncomputable section
local notation "z" => Middle.Zc w (frame F) v

theorem Check.interior (h : w.Check s) (ht : Good F) (hv : v ∈ Flow.unit) : z ∈ Icc (Z F) (Y F) :=
  h.1.1.path_mem ht.order.2.1.le hv

theorem Check.rad (h : w.Check s) (ht : Good F) (hs : Safe F) (hv : v ∈ Flow.unit) (i : Bool) :
    0 < rad i F z := by
  cases i
  · exact hs _ (h.interior ht hv)
  · exact (ht.span (h.interior ht hv)).2

private theorem sq_eq (i : Bool) {x : ℝ} (hp : 0 < rad i F x) :
    delta*(root i F x)^2 = if i then PK77.Move.gap x-kAt F x else 1-p+p*x+kAt F x := by
  rw [root,Real.sq_sqrt hp.le]
  cases i <;> simp only [rad,Bool.false_eq_true,if_false,if_true,PK77.Move.gap]
    <;> exact mul_div_cancel₀ _ (by linarith only [delta_big])

theorem Check.root (h : w.Check s) (hc : Correct F s u) (hs : Safe F) (he : Bound F s u w)
    (hv : v ∈ Flow.unit) (i : Bool) :
    |(w.rootP i).fn u v-Lower77.root i F z| ≤ dy s.rad ∧ 1/256 ≤ Lower77.root i F z := by
  let g := w.rgrid s i
  have hu := hc.u_bound
  have hx : |v| ≤ 1 := abs_le.mpr hv
  have hz := w.fitZ (hc.fits g v) hu hx
  have hk := (w.k.fit g u v).bump (he.correct hc h.1.1 hv)
  have hr := (w.rootP i).fit g u v
  have hj : Fits u v (w.residual s i)
      (delta*((w.rootP i).fn u v^2-Lower77.root i F z^2)) := by
    rw [mul_sub,sq_eq i (h.rad hc.good hs hv i)]
    have hm := fDelta.mul (hr.sq hu hx) hu hx
    cases i
    · exact hm.sub (((fOne.sub fp).add (fp.mul hz hu hx)).add hk)
    · exact hm.sub ((fGap hu hx hz).sub hk)
  have hl := ((w.rootP i).bounds (h.axis i).1 hu hx).1
  simp only [Int.cast_one,Nat.cast_ofNat] at hl
  have hb := sq_error (hj.small hu hx (h.axis i).2.1) hl
    (show 0 ≤ Lower77.root i F z from Real.sqrt_nonneg _)
  have hd : 16*dy (s.rad+4) = dy s.rad := by
    convert dy_shift s.rad 4 using 1; norm_num
  have ha := hb.trans_eq hd
  exact ⟨ha,root_floor hc.toValid hl ha⟩

theorem Check.point (h : w.Check s) (hc : Correct F s u) (hs : Safe F) (he : Bound F s u w)
    (hv : v ∈ Flow.unit) (i : Bool) :
    |deriv ((w.prim i).fn u) v-w.Dc (frame F)*D i F z| ≤ dy s.out := by
  let g := w.igrid s i
  have hu := hc.u_bound
  have hx : |v| ≤ 1 := abs_le.mpr hv
  obtain ⟨hj,hl⟩ := h.root hc hs he hv i
  have hr := ((w.rootP i).fit g u v).bump hj
  have hd := w.fitD (hc.fits g v) hu hx
  have hz := w.fitZ (hc.fits g v) hu hx
  have hb := ((fTwo.mul fDelta hu hx).mul (hz.sq hu hx) hu hx).mul hr hu hx
  have ha := (((w.prim i).deriv_fit g u v).mul hb hu hx).sub (hd.mul (fE hu hx i hz) hu hx)
  have hp := hc.den_floor (hc.good.order.1.le.trans (h.interior hc.good hv).1) hl
  have hh : dy s.den ≤ 2*delta*z^2*Lower77.root i F z := by linarith only [hp,dy_pos s.den]
  rw [D,←mul_div_assoc]
  exact div_error hh (ha.small hu hx (h.axis i).2.2)

def part (F : ℝ) (i : Bool) := Span.mass (D i F) (Z F) (Y F)

theorem Check.area (h : w.Check s) (hc : Correct F s u) (hs : Safe F) (he : Bound F s u w) (i : Bool) :
    |(w.prim i).area u-(part F i w.span.r-part F i w.span.l)| ≤ 2*dy s.out := by
  have hv : ContinuousOn (D i F) (Icc (Z F) (Y F)) := by
    cases i
    · exact hc.good.w_cont hs
    · exact hc.good.u_cont
  exact h.1.1.area hc.good.order.2.1.le hv (fun _ hx => h.point hc hs he hx i)

end
end Lower77.Box.Middle
