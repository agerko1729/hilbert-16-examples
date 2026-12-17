import Quartic77.Upper.Exterior.SlopeSpan

/-! # Power transport on the increasing middle pieces -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff
set_option autoImplicit false
variable {F u v ε : ℝ} {g : Grid} {s : Shape}

structure Middle where
  span : Span
  k : Proposal
  ru : Proposal
  rw : Proposal
  iu : Proposal
  iw : Proposal

namespace Middle
variable {w : Middle}

def rootP (w : Middle) (i : Bool) := if i then w.ru else w.rw
def prim (w : Middle) (i : Bool) := if i then w.iu else w.iw
def grid (w : Middle) (s : Shape) : Grid := ⟨s.n+w.k.n+57,w.k.width+2⟩
def codeZ (w : Middle) (p : Models g) := w.span.pathM p.lo p.hi
def codeD (w : Middle) (p : Models g) := w.span.sizeM p.lo p.hi
noncomputable def Zc (w : Middle) (p : Frame) := w.span.path p.lo p.hi
noncomputable def Dc (w : Middle) (p : Frame) := w.span.size p.lo p.hi
def trans (w : Middle) (s : Shape) :=
  let g := w.grid s
  let h := s.trial g
  w.codeZ h*w.k.der g+cM g*w.codeD h*w.k.enc g

def Power (w : Middle) (s : Shape) : Prop :=
  w.span.Check ∧ (w.trans s).Small (s.d+59)
  deriving Decidable

theorem fitZ (w : Middle) {p : Frame} {c : Models g} (hm : Match u v c p) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (w.codeZ c) (w.Zc p v) := w.span.fitPath hm.lo hm.hi hu hv

theorem fitD (w : Middle) {p : Frame} {c : Models g} (hm : Match u v c p) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (w.codeD c) (w.Dc p) := w.span.fitSize hm.lo hm.hi hu hv

theorem left (w : Middle) (p : Frame) : w.Zc p (-1) = p.center (Span.time w.span.l) := by
  unfold Zc Span.path; rw [Span.left]; rfl
theorem right (w : Middle) (p : Frame) : w.Zc p 1 = p.center (Span.time w.span.r) := by
  unfold Zc Span.path; rw [Span.right]; rfl

theorem Power.transport (h : w.Power s) (hs : Shape.Valid F s u) :
    Transport false F (w.Zc (s.prop u)) (w.k.fn u) s.eps := by
  let p := s.prop u
  have hd (v : ℝ) : HasDerivAt (w.Zc p) (w.Dc p) v := w.span.path_der _ _ v
  have he {v : ℝ} (hv : v ∈ Flow.unit) : p.A ≤ w.Zc p v :=
    hs.prep.low.trans (h.1.path_mem hs.prep.ord hv).1
  refine ⟨fun v hv => (by linarith only [hs.prep.pos] : 1/100 ≤ p.A).trans (he hv),
    fun x _ y _ ho => h.1.path_inc hs.prep.ord ho,
    fun v _ => (hd v).differentiableAt,fun v _ => (w.k.has u v).differentiableAt,?_⟩
  intro v hv
  have hu := hs.u_bound
  have hx : |v| ≤ 1 := abs_le.mpr hv
  let g := w.grid s
  have ht := hs.trial g v
  have hz := w.fitZ ht hu hx
  have hm := w.fitD ht hu hx
  have hb := (hz.mul (w.k.deriv_fit g u v) hu hx).add
    ((fM.mul hm hu hx).mul (w.k.fit g u v) hu hx)
  rw [(hd v).deriv]
  exact hb.small hu hx h.2

def Bound (F : ℝ) (s : Shape) (u : ℝ) (w : Middle) : Prop :=
  ∀ v ∈ Flow.unit, |w.k.fn u v-kAt F (w.Zc (s.prop u) v)| ≤ dy (s.d+36)

theorem Power.step (h : w.Power s) (hs : Shape.Valid F s u)
    (he : |w.k.fn u (-1)-kAt F (w.Zc (s.prop u) (-1))| ≤ ε) (hv : v ∈ Flow.unit) :
    |w.k.fn u v-kAt F (w.Zc (s.prop u) v)| ≤ ε+200*s.eps := by
  have ht := h.transport hs
  have h₀ : State false F (w.Zc (s.prop u) (-1)) (w.k.fn u (-1)) ε :=
    by simpa only [State,factor,Bool.false_eq_true,if_false,mul_one] using he
  simpa only [State,factor,rate,Bool.false_eq_true,if_false,mul_one] using ht.step h₀ hv

theorem Power.bound (h : w.Power s) (hs : Shape.Valid F s u)
    (he : |w.k.fn u (-1)-kAt F (w.Zc (s.prop u) (-1))| ≤ ε) (hp : ε ≤ 2000000*s.eps) :
    Bound F s u w := by
  intro v hv
  rw [←s.eps_power]
  linarith only [h.step hs he hv,hp,s.eps_pos]

theorem Bound.correct (h : Bound F s u w) (hs : Correct F s u) (hc : w.span.Check) (hv : v ∈ Flow.unit) :
    |w.k.fn u v-kAt F (w.Zc (frame F) v)| ≤ dy s.d :=
  power_transfer (h v hv) (hs.cl.center_drift hs.prep hs.good (hc.mem hv))

end Middle
end Lower77.Box
