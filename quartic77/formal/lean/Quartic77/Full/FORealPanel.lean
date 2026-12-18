import Quartic77.Full.FOTree

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal

def Box.turn (P : Box) (j w : ℝ) :=
  coeff.turn (P.t j) P.i (P.lam j w) (d1 P.lam j w)
def Box.anchor (P : Box) (j w : ℝ) := coeff.anchor (P.t j) (P.lam j w) (d2 P.lam j w)
def Box.gauge (P : Box) (j w : ℝ) := coeff.gauge (P.t j) P.i (P.lam j w) (d1 P.A j w)
def Box.score (P : Box) (k : Label) (j w : ℝ) :=
  coeff.score (P.t j) P.i (P.lam j w) (d1 P.lam j w) (P.A j w) (d1 P.A j w)
    (k.b w) w (k.V w) (k.ρ w) (k.β w) (d1 P.F j w)

structure Size (C : ℝ) (f : ℝ → ℝ) (w : ℝ) : Prop where
  val : |f w| ≤ C
  der : |deriv f w| ≤ C

structure Close (C : ℝ) (f g : ℝ → ℝ) (w : ℝ) : Prop where
  val : |f w-g w| ≤ C
  der : |deriv f w-deriv g w| ≤ C

structure Label.Valid (k : Label) : Prop where
  b_smooth : ContDiff ℝ 2 k.b
  V_smooth : ContDiff ℝ 2 k.V
  ρ_smooth : ContDiff ℝ 2 k.ρ
  β_smooth : ContDiff ℝ 2 k.β
  b_size : ∀ w ∈ dom, Size (10^4) k.b w
  V_size : ∀ w ∈ dom, Size (1/10^300) k.V w
  ρ_size : ∀ w ∈ dom, Size (1/10^15) k.ρ w
  ρ_pos : ∀ w ∈ dom, 1/10^17 ≤ k.ρ w
  β_size : ∀ w ∈ dom, Size (1/10^31) k.β w

structure Box.Valid (P : Box) (k : Label) : Prop where
  order : P.Ordered
  lam_smooth : ContDiff ℝ 2 (uncurry P.lam)
  A_smooth : ContDiff ℝ 2 (uncurry P.A)
  F_smooth : ContDiff ℝ 2 (uncurry P.F)
  lam_size : ∀ j ∈ span, ∀ w ∈ wide, P.lam j w*(1+(P.t j)^2) ∈ Icc (97/100:ℝ) (103/100)
  lw_size : ∀ j ∈ span, ∀ w ∈ wide, |d2 P.lam j w| ≤ 1/10^27
  ld_size : ∀ j ∈ span, ∀ w ∈ dom, Size 5 (d1 P.lam j) w
  A_size : ∀ j ∈ span, ∀ w ∈ dom, Size (10^6) (P.A j) w
  Ad_size : ∀ j ∈ span, ∀ w ∈ dom, Size (10^6) (d1 P.A j) w
  Fd_size : ∀ j ∈ span, ∀ w ∈ dom, Size (10^6) (d1 P.F j) w
  turn : ∀ j ∈ span, ∀ w ∈ dom, Size tol (P.turn j) w
  gauge : ∀ j ∈ span, ∀ w ∈ dom, Size tol (P.gauge j) w
  score : ∀ j ∈ span, ∀ w ∈ dom, Size tol (P.score k j) w

structure Join (P Q : Box) : Prop where
  meet : P.hi=Q.lo
  lam : ∀ w ∈ dom, Close tol (P.lam 1) (Q.lam (-1)) w
  A : ∀ w ∈ dom, Close tol (P.A 1) (Q.A (-1)) w

structure Box.Anchor (P : Box) (j : ℝ) : Prop where
  node : j ∈ span
  ray : P.t j = 0
  zero : |P.lam j 0-1| ≤ tol
  eqn : ∀ w ∈ wide, |P.anchor j w| ≤ tol

structure Valid (T : Tree) (k : Label) : Prop where
  label : k.Valid
  count : T.size ≤ 1000
  first : T.first.lo = -1
  last : T.last.hi = 1
  panel : ∀ P, T.Has P → P.Valid k
  join : T.Rel Join
  anchor : ∃ P j, T.Has P ∧ P.Anchor j
  odd : ∀ w ∈ dom, Size tol (fun v => T.first.A (-1) v + T.last.A 1 v) w

def value (T : Tree) (k : Label) (w : ℝ) :=
  T.score w + Real.pi*(Real.sqrt w*k.V w)

def trueLam (P : Box) (j w : ℝ) := lam (P.t j) w
def trueLd (P : Box) (j w : ℝ) := P.i*d1 rat.lam (P.t j) (H w)
def trueA (P : Box) (j w : ℝ) := amp (P.t j) w
def trueAd (P : Box) (j w : ℝ) := P.i*rat.cur (P.t j) (H w)

lemma dom_wide {w : ℝ} (hw : w ∈ dom) : w ∈ wide := ⟨by linarith only [hw.1],hw.2⟩

end CertReal

end
end Full77
