import Quartic77.Upper.Exterior.SlopeChain

/-! # Correctness of the divided-oval calculation on one contact interval -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff Set
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure Stack where
  s : Shape
  a : Arm
  b : Arm
  M : List Middle
  W : List Wall

namespace Stack
def Border (w : Stack) : Prop :=
  w.M.length ≤ 1000 ∧ trace Middle.span w.M 0 (2^24) ∧ trace Wall.span w.W 0 (2^24) ∧
    w.s.init w.a.k ∧ w.s.init (next w.b.k w.M) ∧ links w.s w.b.k w.M = true ∧
    (w.b.k.edge w.s.grid (-1)+cK (w.s.code w.s.grid w.s.R)).Small (w.s.d+36)
  deriving Decidable

structure Pass (w : Stack) : Prop where
  shape : w.s.Check
  aa : w.a.Check w.s true
  bb : w.b.Check w.s false
  mid : ∀ t ∈ w.M, t.Check w.s
  wall : ∀ t ∈ w.W, t.Check w.s
  border : w.Border

noncomputable section
variable {F u : ℝ} {w : Stack}

structure Corrected (F : ℝ) (w : Stack) (u : ℝ) : Prop where
  correct : Correct F w.s u
  aa : Arm.Bound F w.s u w.a true
  bb : Arm.Bound F w.s u w.b false
  mid : ∀ x ∈ w.M, Middle.Bound F w.s u x

theorem Pass.correct (h : w.Pass) (hv : Shape.Valid F w.s u) : Corrected F w u := by
  let p := w.s.prop u
  obtain ⟨hlen,hpath,_,h₁,h₂,hL,hK⟩ := h.border
  have eq₀ : p.center (Span.time 0) = p.lo := by simp [Span.time,real,Frame.center,blend]
  have eq₁ : p.center (Span.time (2^24)) = p.hi := by norm_num [Span.time,real,Frame.center,blend]
  have hm : w.s.eps+w.M.length*201*w.s.eps ≤ 2000000*w.s.eps := by
    have hp : (w.M.length:ℝ) ≤ 1000 := by exact_mod_cast hlen
    linarith only [mul_le_mul_of_nonneg_right hp w.s.eps_pos.le,w.s.eps_pos]
  have hi : |(next w.b.k w.M).fn u (-1) - kAt F (p.center (Span.time 0))| ≤ w.s.eps := by
    rw [eq₀]; exact hv.init h₂
  obtain ⟨hh,hj⟩ := propagate hv _ _ (fun t ht => (h.mid t ht).1) hL hpath hi hm
  rw [eq₁] at hj
  have ha := h.aa.1.bound hv (show |w.a.k.fn u (-1)-kAt F p.lo| ≤ 1*w.s.eps by rw [one_mul];exact hv.init h₁)
  have hb := h.bb.1.bound hv hj
  have hd : |G F p.R| ≤ dy (w.s.d+34) := by
    have hl := hb.all (-1) ⟨le_rfl,by norm_num⟩
    rw [Frame.endL,abs_sub_comm] at hl
    have ht : |(0:ℝ)| ≤ 1 := by norm_num
    have hr := ((w.b.k.first w.s.grid u 0).add
      (fK hv.u_bound ht (hv.trial w.s.grid 0).R)).small hv.u_bound ht hK
    rw [←sub_neg_eq_add] at hr
    have hx := ends_error hl hr
    rw [sub_neg_eq_add,add_comm] at hx
    exact hx
  have hk : dy (w.s.d+34) ≤ 1/10^8 :=
    (dy_anti (show 34 ≤ w.s.d+34 by omega)).trans (by norm_num [dy])
  exact ⟨hv.correct ⟨ha.end_err,hb.end_err,hd,hk⟩,ha,hb,hh⟩

def massW (w : Stack) (u : ℝ) := (w.W.map (fun t => t.prim.area u)).sum
def massM (w : Stack) (u : ℝ) (i : Bool) := (w.M.map (fun t => (t.prim i).area u)).sum
def guess (w : Stack) (i : Bool) (u : ℝ) :=
  if i then w.massW u+w.massM u false-w.massM u true-w.a.prim.area u+w.b.prim.area u
  else -w.massW u-w.massM u false-w.massM u true

def target (i : Bool) (F : ℝ) :=
  if i then S F (Z F)
  else -(edge (r F)-edge (l F)) - Wrate F - (∫ z in Z F..Y F, D true F z)

def error (w : Stack) : ℝ := (4+2*w.W.length+4*w.M.length)*dy w.s.out

theorem Pass.areaW (h : w.Pass) (hc : Corrected F w u) :
    |w.massW u - (edge (r F)-edge (l F))| ≤ w.W.length*(2*dy w.s.out) := by
  have he := area_sum h.border.2.2.1 (Wall.part F) (fun t hh => (h.wall t hh).area hc.correct)
  rw [Wall.part,Span.full,←hc.correct.good.edge_integral] at he
  exact he

theorem Pass.areaM (h : w.Pass) (hc : Corrected F w u) (hs : Safe F) (i : Bool) :
    |w.massM u i - (∫ z in Z F..Y F, D i F z)| ≤ w.M.length*(2*dy w.s.out) := by
  have he := area_sum (g:=fun t : Middle => t.prim i) h.border.2.1 (Middle.part F i)
    (fun t hh => (h.mid t hh).area hc.correct hs (hc.mid t hh) i)
  rw [Middle.part,Span.full] at he
  exact he

theorem Pass.sound (h : w.Pass) (ht : Good F) (hs : Safe F) (hu : |u| ≤ 1)
    (heq : w.s.get w.s.L u=l F) (i : Bool) : |w.guess i u-target i F| ≤ w.error := by
  have hc := h.correct (h.shape.valid ht hu heq)
  have hw := abs_le.mp (h.areaW hc)
  have hp := abs_le.mp (h.areaM hc hs true)
  have hq := abs_le.mp (h.areaM hc hs false)
  unfold guess target error
  cases i
  · simp only [Bool.false_eq_true,if_false,Wrate,abs_le]
    constructor <;> linarith only [hw.1,hw.2,hp.1,hp.2,hq.1,hq.2,dy_pos w.s.out]
  simp only [if_true,abs_le]
  have ha := abs_le.mp (h.aa.area hc.correct hc.aa)
  have hb := abs_le.mp (h.bb.area hc.correct hc.bb)
  change -(2*dy w.s.out) ≤ w.a.prim.area u-2*Arc.J (Lower77.a F) (Z F) ∧
    w.a.prim.area u-2*Arc.J (Lower77.a F) (Z F) ≤ 2*dy w.s.out at ha
  change -(2*dy w.s.out) ≤ w.b.prim.area u-2*Arc.J (Lower77.b F) (Y F) ∧
    w.b.prim.area u-2*Arc.J (Lower77.b F) (Y F) ≤ 2*dy w.s.out at hb
  unfold S Urate Wrate
  constructor <;> linarith only [hw.1,hw.2,hp.1,hp.2,hq.1,hq.2,ha.1,ha.2,hb.1,hb.2,ht.middle]

end
end Stack
end Lower77.Box
