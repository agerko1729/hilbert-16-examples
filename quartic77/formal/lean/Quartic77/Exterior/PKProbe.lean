import Quartic77.Exterior.PKProbeHeight
/- Adapted from Quartic75.Exterior PKProbe. -/

/-! # Deriving peak anchors from integer residuals and three marker errors -/
namespace PK77.Cert
open Quartic77.Fixed
open Low77.Bounds (intI intF numI numF oneF twoF threeF sqI subI divI Fit)
open Fine77
open MidChord.Poly.Model (val)
set_option autoImplicit false

def resQ (b0 a0 t0 s0 : ℤ) := subI (QI (lit t0)) (zi (lit b0) (lit a0) (lit s0))
def resK (b0 t0 j0 : ℤ) := ((ki (lit t0)).mul (lit j0)).add (ti b0)
def resA (b0 a0 j0 : ℤ) := subI ((ti a0).mul (lit j0)) (ti b0)

structure Probe (b0 a0 l0 r0 sr0 sl0 jr0 jl0 j10 : ℤ) (digits : ℕ) : Prop where
  enough : 80 ≤ digits
  scale : slot (ti b0) 1 (66*10^55) (10^60)
  turn : slot (lit b0) 90461 90470 100000
  low : slot (lit a0) 8250 9038 10000
  kleft : slot (ti a0) 95 12000 10000
  left : slot (lit l0) (-24000) (-12485) 100000
  right : slot (lit r0) (-12455) (-12310) 100000
  dl : slot (di (lit l0)) (-5000) (-5) 10
  dr : slot (di (lit r0)) 5 50 10
  lk : slot (ki (lit l0)) (-340) (-3) 1000
  rk : slot (ki (lit r0)) (-13*10^57) (-1) (10^60)
  lower : slot (lit sr0) 41 490 1000
  upper : slot (lit sl0) 510 969 1000
  lq : relative (resQ b0 a0 l0 sl0) (numI 1) (10^digits)
  rq : relative (resQ b0 a0 r0 sr0) (numI 1) (10^digits)
  lj : relative (resK b0 l0 jl0) (ti b0) (4*10^digits)
  rj : relative (resK b0 r0 jr0) (ti b0) (4*10^digits)
  aj : relative (resA b0 a0 j10) (ti b0) (4*10^digits)

noncomputable section
variable {b0 a0 l0 r0 sr0 sl0 jr0 jl0 j10 : ℤ} {d : ℕ}

private theorem qerr {t s : ℤ} (ht : 0 < tauR b0)
    (h : relative (resQ b0 a0 t s) (numI 1) (10^d)) :
    |Q (val t)-zz (b (ell b0)) (val a0) (val s)| ≤ 1/10^d := by
  have he := h.bound ((QF (litF t)).sub (ziF b0 a0 s)) oneF
  rw [b_ell ht]
  push_cast at he
  exact he

private theorem mark {x j y t h : ℝ} (hx : |x| ≤ 3/2)
    (hm : |j-y| ≤ h/2) (he : |x*j+t| ≤ h/4) : |x*y+t| ≤ h := by
  rw [show x*y+t = (x*j+t) - x*(j-y) by ring]
  exact (Cap77.Geom.minus he (Cap77.Geom.prod hx hm)).trans_eq (by ring)

private theorem kerr {t s : ℤ} {y : ℝ} (ht : 0 < tauR b0) (hk : |K (val t)| ≤ 3/2)
    (hm : |val s-y| ≤ tau (ell b0)*(1/10^d)/2)
    (h : relative (resK b0 t s) (ti b0) (4*10^d)) :
    |K (val t)*y+tau (ell b0)| ≤ tau (ell b0)*(1/10^d) := by
  apply mark hk hm
  rw [tau_ell ht]
  have he := h.bound (((kiF t).mul (litF s)).add (tiF b0)) (tiF b0)
  push_cast at he
  exact he.trans_eq (by ring)

namespace Probe
variable (P : Probe b0 a0 l0 r0 sr0 sl0 jr0 jl0 j10 d)
include P

theorem ht : 0 < tauR b0 :=
  lt_trans (by positivity) (P.scale.bounds (tiF b0)).1

theorem initial : Initial (ell b0) (val a0) (val sr0) (val sl0) (1/10^d) := by
  refine ⟨by positivity,one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) P.enough),?_,?_,?_,?_,?_⟩
  · rw [tau_ell P.ht]
    have h := P.scale.bounds (tiF b0)
    norm_num at h ⊢
    exact h
  · rw [b_ell P.ht]
    have h := P.turn.bounds (litF b0)
    norm_num at h ⊢
    exact h
  · have h := P.low.bounds (litF a0)
    norm_num at h ⊢
    exact h
  · have h := P.lower.bounds (litF sr0)
    norm_num at h ⊢
    exact h
  · have h := P.upper.bounds (litF sl0)
    norm_num at h ⊢
    exact h

theorem anchor
    (hr : |val jr0-JJ (b (ell b0)) (val a0) (val sr0)| ≤ tau (ell b0)*(1/10^d)/2)
    (hl : |val jl0-JJ (b (ell b0)) (val a0) (val sl0)| ≤ tau (ell b0)*(1/10^d)/2)
    (ha : |val j10-JJ (b (ell b0)) (val a0) 1| ≤ tau (ell b0)*(1/10^d)/2) :
    Anchor (ell b0) (val a0) (val l0) (val r0) (val sr0) (val sl0) (1/10^d) := by
  have T := P.initial
  have L := P.lk.bounds (kiF l0)
  have R := P.rk.bounds (kiF r0)
  have A := P.kleft.bounds (tiF a0)
  norm_num at L R A
  have hL : |K (val l0)| ≤ 3/2 := abs_le.mpr ⟨by linarith only [L.1],by linarith only [L.2]⟩
  have hR : |K (val r0)| ≤ 3/2 := abs_le.mpr ⟨by linarith only [R.1],by linarith only [R.2]⟩
  have hA : |tauR a0| ≤ 3/2 := abs_le.mpr ⟨by linarith only [A.1],by linarith only [A.2]⟩
  refine ⟨T.tol_pos,T.tol_le,T.scale,T.turn,T.low,?_,?_,?_,?_,?_,?_,?_,T.lower,T.upper,
    qerr P.ht P.lq,qerr P.ht P.rq,kerr P.ht hL hl P.lj,kerr P.ht hR hr P.rj,?_⟩
  · norm_num
    exact A
  · have h := P.left.bounds (litF l0)
    norm_num at h ⊢
    exact h
  · have h := P.right.bounds (litF r0)
    norm_num at h ⊢
    exact h
  · have h := (P.dl.bounds (diF l0)).2
    norm_num at h ⊢
    exact h
  · have h := (P.dr.bounds (diF r0)).1
    norm_num at h ⊢
    exact h
  · norm_num
    exact L
  · norm_num
    exact R
  · change |tauR a0*JJ _ _ _-tau (ell b0)| ≤ _
    rw [sub_eq_add_neg]
    apply mark hA ha
    rw [← sub_eq_add_neg,tau_ell P.ht]
    have he := P.aj.bound (((tiF a0).mul (litF j10)).sub (tiF b0)) (tiF b0)
    push_cast at he
    exact he.trans_eq (by ring)

end Probe
end
end PK77.Cert
