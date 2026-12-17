import Quartic77.Upper.Exterior.SlopeArm
import Quartic77.Upper.Exterior.SlopeArea

/-! # Kernel-checkable end-piece integrals -/
namespace Lower77.Box.Arm
open Quartic77.Fixed Quartic77.Packed Flow Coeff
set_option autoImplicit false
variable {F u v : ℝ} {s : Shape} {i : Bool} {w : Arm}

def rgrid (w : Arm) (s : Shape) : Grid :=
  ⟨230+s.n+max s.n (2*w.root.n),4+max w.k.width (2*w.root.width)⟩

def igrid (w : Arm) (s : Shape) : Grid :=
  ⟨230+2*s.n+max s.n (w.root.n+w.prim.n),5+w.root.width+w.prim.width⟩

def residual (w : Arm) (s : Shape) (i : Bool) :=
  let g := w.rgrid s
  let h := s.finalM g
  let z := h.curve i
  let d := h.dist i
  let r := w.root.enc g
  let k := (w.k.enc g).bump s.d
  cDelta g*z*r*(cTwo g*cSigma g*w.root.der g-r)+d*(cM g*k-cq g*z)

def output (w : Arm) (s : Shape) (i : Bool) :=
  let g := w.igrid s
  let h := s.finalM g
  let z := h.curve i
  let d := h.dist i
  let r := (w.root.enc g).bump s.rad
  w.prim.der g*(cDelta g*(z*z)*r)-d*cE true z

def Check (w : Arm) (s : Shape) (i : Bool) : Prop :=
  w.Power s i ∧ w.root.Range 1 1024 128 ∧ (w.residual s i).Small (s.rad+(5+s.min)) ∧
    (w.output s i).Small (s.out+s.den)
  deriving Decidable

noncomputable section
local notation "Zc" => Frame.curve (frame F) i
local notation "D₀" => Frame.dist (frame F) i

theorem Check.residual (h : w.Check s i) (hc : Correct F s u) (he : Bound F s u w i)
    (hv : v ∈ Flow.unit) :
    |res D₀ (Zc v) (kAt F (Zc v)) (sigma v) (w.root.fn u v) (deriv (w.root.fn u) v)| ≤
      dy (s.rad+(5+s.min)) := by
  let g := w.rgrid s
  have hu := hc.u_bound
  have hx : |v| ≤ 1 := abs_le.mpr hv
  have hd := (hc.fits g v).dist i
  have hz := (hc.fits g v).curve i hu hx
  have hk := (w.k.fit g u v).bump (he.correct hc hv)
  have hr := w.root.fit g u v
  have hj := w.root.deriv_fit g u v
  have hf := ((fTwo.mul fSigma hu hx).mul hj hu hx).sub hr
  have h₁ := (((fDelta.mul hz hu hx).mul hr hu hx).mul hf hu hx)
  have h₂ := hd.mul ((fM.mul hk hu hx).sub (fq.mul hz hu hx)) hu hx
  exact (h₁.add h₂).small hu hx h.2.2.1

theorem Check.root (h : w.Check s i) (hc : Correct F s u) (he : Bound F s u w i)
    (hv : v ∈ Flow.unit) :
    |w.root.fn u v-U F i v| ≤ dy s.rad ∧ 1/256 ≤ U F i v := by
  have hp := (w.root.bounds h.2.1 hc.u_bound (abs_le.mpr hv)).1
  simp only [Int.cast_one,Nat.cast_ofNat] at hp
  have hh := root_bound hc.good (by positivity) hc.floor
    (fun t _ => (w.root.has u t).differentiableAt) (fun _ hv => h.residual hc he hv) hv hp
  have hm := dy_shift s.rad (5+s.min)
  rw [pow_add,show (2:ℝ)^5=32 by norm_num] at hm
  rw [hm] at hh
  exact ⟨hh,root_floor hc.toValid hp hh⟩

theorem Check.point (h : w.Check s i) (hc : Correct F s u) (he : Bound F s u w i)
    (hv : v ∈ Flow.unit) :
    |deriv (w.prim.fn u) v-Arc.A ((frame F).turn i) ((frame F).limit i) (sigma v)| ≤ dy s.out := by
  let g := w.igrid s
  have hu := hc.u_bound
  have hx : |v| ≤ 1 := abs_le.mpr hv
  obtain ⟨hj,hl⟩ := h.root hc he hv
  have hr := (w.root.fit g u v).bump hj
  have hd := (hc.fits g v).dist i
  have hz := (hc.fits g v).curve i hu hx
  have hb := (fDelta.mul (hz.sq hu hx) hu hx).mul hr hu hx
  have ha := ((w.prim.deriv_fit g u v).mul hb hu hx).sub (hd.mul (fE hu hx true hz) hu hx)
  exact div_error (hc.den_floor (curve_low hc.good i hv) hl) (ha.small hu hx h.2.2.2)

theorem Check.area (h : w.Check s i) (hc : Correct F s u) (he : Bound F s u w i) :
    |w.prim.area u-2*Arc.J ((frame F).turn i) ((frame F).limit i)| ≤ 2*dy s.out := by
  have hh := Proposal.area_error (curve_cont hc.good i) (fun _ hv => h.point hc he hv)
  rwa [reverse] at hh

end
end Lower77.Box.Arm
