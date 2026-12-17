import Quartic77.Upper.Exterior.SlopeProposals

/-! # Power transport and axis residual on either end piece -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff
set_option autoImplicit false
variable {F u v : ℝ} {g : Grid} {s : Shape} {i : Bool}

structure Arm where
  k : Proposal
  root : Proposal
  prim : Proposal

namespace Arm
variable {w : Arm}
def grid (w : Arm) (s : Shape) : Grid := ⟨s.n+w.k.n+32,w.k.width+3⟩
def trans (w : Arm) (s : Shape) (i : Bool) :=
  let g := w.grid s
  let h := s.trial g
  h.curve i*w.k.der g+cM g*(-h.dist i*cSigma g)*w.k.enc g

def Power (w : Arm) (s : Shape) (i : Bool) : Prop :=
  w.k.Range (-16) 16 1 ∧ (w.trans s i).Small (s.d+59) ∧
    (cGap ((s.trial s.grid).turn i)-w.k.edge s.grid 1).Small (s.d+36)
  deriving Decidable

def initial (i : Bool) : ℝ := if i then 1 else 2000000

structure Bound (F : ℝ) (s : Shape) (u : ℝ) (w : Arm) (i : Bool) : Prop where
  end_err : |T F ((s.prop u).turn i)| ≤ dy (s.d+34)
  all : ∀ v ∈ Flow.unit, |w.k.fn u v-kAt F ((s.prop u).curve i v)| ≤ dy (s.d+36)

theorem Power.transport (h : w.Power s i) (hs : Shape.Valid F s u) :
    Transport i F ((s.prop u).curve i) (w.k.fn u) s.eps := by
  let p := s.prop u
  refine ⟨fun v hv => by linarith only [hs.prep.pos,hs.prep.rest hv i],
    fun x hx y hy he => hs.prep.guard hs.good hx hy he i,
    fun v _ => (p.curve_der i v).differentiableAt,fun v _ => (w.k.has u v).differentiableAt,?_⟩
  intro v hv
  have hu := hs.u_bound
  have ht : |v| ≤ 1 := abs_le.mpr hv
  let g := w.grid s
  have x := hs.trial g v
  have hz := x.curve i hu ht
  have hd := (x.dist i).neg.mul fSigma hu ht
  have he := (hz.mul (w.k.deriv_fit g u v) hu ht).add
    ((fM.mul hd hu ht).mul (w.k.fit g u v) hu ht)
  rw [(p.curve_der i v).deriv]
  exact he.small hu ht h.2.1

theorem Power.bound (h : w.Power s i) (hs : Shape.Valid F s u)
    (hk : |w.k.fn u (-1)-kAt F ((s.prop u).limit i)| ≤ initial i*s.eps) :
    Bound F s u w i := by
  let p := s.prop u
  have hu := hs.u_bound
  have kp := s.eps_pos
  have kl := s.eps_small
  have hm : (1:ℝ) ∈ Flow.unit := ⟨by norm_num,le_rfl⟩
  have hb : ∀ v ∈ Flow.unit, |w.k.fn u v-kAt F (p.curve i v)| ≤ dy (s.d+36) := by
    intro v hv
    have H := h.transport hs
    have hh := (w.k.bounds h.1 hu (abs_le.mpr hv)).2
    norm_num at hh
    rw [←s.eps_power]
    cases i
    · have h₀ : State false F (p.curve false (-1)) (w.k.fn u (-1)) (2000000*s.eps) := by
        rw [p.endL]
        simpa only [initial,State,factor,Bool.false_eq_true,if_false,mul_one] using hk
      have ha := H.step h₀ hv
      simp only [State,factor,rate,Bool.false_eq_true,if_false,mul_one] at ha
      linarith only [ha,kp]
    · have h₀ : State true F (p.curve true (-1)) (w.k.fn u (-1)) (1000*s.eps) := by
        rw [p.endL]
        change |w.k.fn u (-1)-kAt F p.lo| ≤ (1000*s.eps)*kAt F p.lo
        change |w.k.fn u (-1)-kAt F p.lo| ≤ 1*s.eps at hk
        have hl := hs.prep.power.trans_eq (hs.prep.start hs.good).symm
        linarith only [hk,mul_le_mul_of_nonneg_left hl kp.le]
      have ha := H.step h₀ hv
      simp only [rate,if_true] at ha
      linarith only [ha.abs (by linarith only [kl]) hh,kp]
  refine ⟨?_,hb⟩
  have he := hb 1 hm
  rw [Frame.endR] at he
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  have hg := ((fGap hu hv ((hs.trial s.grid 0).turn i)).sub (w.k.last s.grid u 0)).small hu hv h.2.2
  exact ends_error hg he

theorem Bound.correct (h : Bound F s u w i) (hs : Correct F s u) (hv : v ∈ Flow.unit) :
    |w.k.fn u v-kAt F ((frame F).curve i v)| ≤ dy s.d :=
  power_transfer (h.all v hv) (hs.cl.curve_drift hs.prep hs.good i hv)

end Arm
end Lower77.Box
