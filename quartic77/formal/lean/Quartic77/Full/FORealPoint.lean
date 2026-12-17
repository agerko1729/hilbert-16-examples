import Quartic77.Full.FORealScore
import Quartic77.Full.FORealRegular
import Quartic77.Full.FORealPair

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter
open scoped Topology
variable {k : Label} {T : Tree} {P : Box} {j w : ℝ}

def scoreDiff (P : Box) (k : Label) (j w : ℝ) := d1 P.F j w - P.i*regular k (P.t j) w

lemma Inside.score_eq (hw : Inside k w) (P : Box) (j : ℝ) :
    scoreDen P k j w * scoreDiff P k j w = exactScore P k j w := by
  have hp := (hw.pos (P.t j)).1.ne'
  have hq := (hw.pos (P.t j)).2.ne'
  let t := P.t j
  let i := P.i
  let v := rat.lam t (H w)
  let vd := i*d1 rat.lam t (H w)
  let Q := coeff.Q t v
  let K := coeff.K t v
  let D := coeff.D t v
  let A := Full77.A t (H w)
  let Ad := i*rat.cur t (H w)
  let x := k.left t w
  let y := k.right t w
  let s := w*k.V w*k.ρ w
  let f := d1 P.F j w
  let g := density t (H w)-k.b w*logTerm t (H w)
  let B := 2*D*coeff.common t i v vd A Ad + 2*K*coeff.Yd t i v vd*coeff.pole t v A (k.b w)
  have he : B = Q*K^2*D*i*g := by
    unfold Q K v
    rw [Q_true,K_true]
    exact pair_eq t i (k.b w) hw.1
  change x ≠ 0 at hp
  change y ≠ 0 at hq
  change Q*(K*K)*D*x*y*(f-i*(g-s*(1/x+1/y))) =
    Q*(K*K)*D*(x*y*f+i*w*k.V w*k.ρ w*(x+y))-B*x*y
  rw [he,show i*w*k.V w*k.ρ w = i*s by unfold s;ring]
  field_simp
  ring

lemma Valid.smooth (h : Valid T k) (hw : Inside k w) (hp : T.Has P) : Smooth (scoreDiff P k) w :=
  (smooth_d (h.panel P hp).F_smooth w).sub ((h.label.smooth hw).pull P)

lemma Valid.point (h : Valid T k) (hr : Rooted T) (hp : T.Has P) (hj : j∈span) (hw : w∈dom) :
    Size (1/10^355) (scoreDiff P k j) w := by
  have hs := h.label.inside hw
  have he : (fun z => scoreDen P k j z * scoreDiff P k j z) =ᶠ[𝓝 w] exactScore P k j :=
    (h.label.event hs).mono (fun z hz => hz.score_eq _ _)
  have hd := h.den hr hp hj hw
  have hv := (h.score_size hr hp hj hw).congr he
  exact (hd.bound ((h.smooth hs hp).diff j) hv).mono (by norm_num)
end CertReal

end
end Full77
