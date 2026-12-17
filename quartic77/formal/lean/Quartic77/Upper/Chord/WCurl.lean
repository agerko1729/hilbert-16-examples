import Quartic77.Upper.Chord.WPressure

/-! # The derivative of the period form on the extended rectangle -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

open Cap77
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "a₁" => (Data.a1:ℝ)
local notation "a₄" => (Data.a4:ℝ)
local notation "a₅" => (Data.a5:ℝ)
local notation "g" => (Data.g:ℝ)
local notation "U" => Fixed.Aux.U
local notation "W" => Fixed.Aux.W

private def dQ (x y a b : ℝ) := Fixed.Aux.dQ (U x y) (W x y) (U a b) (W a b)
private def dK (x y a b : ℝ) := Fixed.Aux.dK (U x y) (W x y) (U a b) (W a b)
private def dD (x y a b : ℝ) := dQ x y a b*K x y+Q x y*dK x y a b
private def dV (x y a b : ℝ) := dQ x y a b*(W x y-a₅*U x y)+Q x y*(W a b-a₅*U a b)
private def dmu (x y a b : ℝ) := U a b*(V x y+2*g*p)+U x y*dV x y a b -
  (a₄+2*a₅*Q x y)*dQ x y a b
private def dmw (x y a b : ℝ) := W a b*(V x y+2*g*q)+W x y*dV x y a b +
  (a₁+2*Q x y)*dQ x y a b
private def dmx (x y a b : ℝ) := c*dmu x y a b + e*dmw x y a b
private def dmy (x y a b : ℝ) := -e*dmu x y a b + c*dmw x y a b
private def dp (x y a b : ℝ) := U a b*(2789*K x y+p*Q x y)+U x y*(2789*dK x y a b+p*dQ x y a b)
private def dq (x y a b : ℝ) := W a b*(2789*K x y+q*Q x y)+W x y*(2789*dK x y a b+q*dQ x y a b)
private def drx (x y a b : ℝ) := -2*(c*dp x y a b+e*dq x y a b)
private def dry (x y a b : ℝ) := 2*(e*dp x y a b-c*dq x y a b)
private def dA (x y a b : ℝ) := 2789*(dmy x y a b*Ry x y-my x y*dry x y a b)/(Ry x y)^2 -
  (Tp x*a*D x y-Fixed.Aux.T x*dD x y a b)/(D x y)^2
private def dB (x y a b : ℝ) :=
  ((dmx x y a b-((dmy x y a b*Rx x y+my x y*drx x y a b)*Ry x y-
    my x y*Rx x y*dry x y a b)/(Ry x y)^2)*D x y -
    (mx x y-my x y*Rx x y/Ry x y)*dD x y a b)/(D x y)^2

variable {x y : ℝ}

private theorem derivatives {X Y : ℝ → ℝ} {t a b : ℝ}
    (hx : HasDerivAt X a t) (hy : HasDerivAt Y b t) (hn : Near (X t) (Y t)) :
    HasDerivAt (fun z => A (X z) (Y z)) (dA (X t) (Y t) a b) t ∧
    HasDerivAt (fun z => B (X z) (Y z)) (dB (X t) (Y t) a b) t := by
  let x := X t
  let y := Y t
  have hu : HasDerivAt (fun z => U (X z) (Y z)) (U a b) t := (hx.const_mul c).sub (hy.const_mul e)
  have hw : HasDerivAt (fun z => W (X z) (Y z)) (W a b) t := (hx.const_mul e).add (hy.const_mul c)
  have hz : HasDerivAt (fun z => Q (X z) (Y z)) (dQ x y a b) t := ChordForm.Q_deriv hu hw
  have hk : HasDerivAt (fun z => K (X z) (Y z)) (dK x y a b) t := ChordForm.K_deriv hu hw
  have hd : HasDerivAt (fun z => D (X z) (Y z)) (dD x y a b) t := hz.mul hk
  have hv : HasDerivAt (fun z => V (X z) (Y z)) (dV x y a b) t := hz.mul (hw.sub (hu.const_mul a₅))
  have hm₁ : HasDerivAt (fun z => Fixed.Aux.A1 (Q (X z) (Y z)))
      ((a₁+2*Q x y)*dQ x y a b) t := by
    apply (((hasDerivAt_const t (Data.a0:ℝ)).add (hz.const_mul a₁)).add
      ((hz.pow 2).const_mul (Data.a2:ℝ))).congr_deriv
    rw [a₂_one]; unfold x y; ring
  have hm₂ : HasDerivAt (fun z => Fixed.Aux.A2 (Q (X z) (Y z)))
      ((a₄+2*a₅*Q x y)*dQ x y a b) t := by
    apply (((hasDerivAt_const t (Data.a3:ℝ)).add (hz.const_mul a₄)).add
      ((hz.pow 2).const_mul a₅)).congr_deriv
    unfold x y; ring
  have hmu : HasDerivAt (fun z => mu (X z) (Y z)) (dmu x y a b) t :=
    (hu.mul (hv.add_const _)).sub hm₂
  have hmw : HasDerivAt (fun z => mw (X z) (Y z)) (dmw x y a b) t :=
    (hw.mul (hv.add_const _)).add hm₁
  have hmx : HasDerivAt (fun z => mx (X z) (Y z)) (dmx x y a b) t :=
    (hmu.const_mul c).add (hmw.const_mul e)
  have hmy : HasDerivAt (fun z => my (X z) (Y z)) (dmy x y a b) t :=
    (hmu.const_mul (-e)).add (hmw.const_mul c)
  have hdp := hu.mul ((hk.const_mul 2789).add (hz.const_mul p))
  have hdq := hw.mul ((hk.const_mul 2789).add (hz.const_mul q))
  have hrx : HasDerivAt (fun z => Rx (X z) (Y z)) (drx x y a b) t := by
    simp only [rx_eq,mul_assoc]
    exact ((hdp.const_mul c).add (hdq.const_mul e)).const_mul (-2)
  have hry : HasDerivAt (fun z => Ry (X z) (Y z)) (dry x y a b) t := by
    simp only [ry_eq,mul_assoc]
    exact ((hdp.const_mul e).sub (hdq.const_mul c)).const_mul 2
  have ht := (t_deriv (X t)).comp t hx
  constructor
  · apply (((hmy.const_mul 2789).div hry hn.Rn).sub (ht.div hd hn.Dn)).congr_deriv
    unfold dA x y; simp only [Function.comp_apply]; ring
  · exact (hmx.sub ((hmy.mul hrx).div hry hn.Rn)).div hd hn.Dn

private def H (x y : ℝ) := 11152*(q-p)*U x y*W x y

private theorem curl_r (x y : ℝ) : drx x y 0 1 - dry x y 1 0 = H x y := by
  unfold H drx dry dp dq dK dQ Fixed.Aux.dK Fixed.Aux.dQ
  generalize U x y = u, W x y = w
  unfold Fixed.Aux.U Fixed.Aux.W
  linear_combination 11152*(q-p)*u*w * Chart.unit_rotation

private theorem curl_m (x y : ℝ) : dmy x y 1 0 - dmx x y 0 1 = -real Word.R x y := by
  rw [word_r]
  unfold dmy dmx dmu dmw dV dQ Fixed.Aux.dQ
  generalize U x y = u, W x y = w
  unfold Fixed.Aux.U Fixed.Aux.W
  linear_combination -(u*(2*a₁+5*Q x y)+w*(2*a₄+5*a₅*Q x y)) * Chart.unit_rotation

private theorem wedge_r (x y : ℝ) :
    Rx x y * dD x y 0 1 - Ry x y * dD x y 1 0 = H x y * D x y := by
  rw [rx_eq,ry_eq]
  unfold dD D H dK dQ Fixed.Aux.dK Fixed.Aux.dQ
  generalize U x y = u, W x y = w
  unfold Fixed.Aux.U Fixed.Aux.W
  linear_combination 11152*(q-p)*u*w * Q x y * K x y * Chart.unit_rotation

private theorem wedge_m (x y : ℝ) :
    mx x y * dD x y 0 1 - my x y * dD x y 1 0 =
      2*(U x y*(K x y+p*Q x y)*mw x y-W x y*(K x y+q*Q x y)*mu x y) := by
  unfold mx my dD dK dQ Fixed.Aux.dK Fixed.Aux.dQ
  generalize U x y = u, W x y = w
  unfold Fixed.Aux.U Fixed.Aux.W
  linear_combination 2*(u*(K x y+p*Q x y)*mw x y-w*(K x y+q*Q x y)*mu x y) *
    Chart.unit_rotation

private theorem formula (hn : Near x y) :
    dA x y 1 0-dA x y 0 1*(Fx x y/Fy x y)-dB x y 0 1/Fy x y =
      real Word.F x y / real Word.X x y := by
  rw [wordX,word_f,←wedge_m]
  rw [show 11152*(Fixed.Aux.T x*(q-p)*U x y*W x y) = Fixed.Aux.T x * H x y by unfold H; ring]
  have hmr : dmy x y 1 0 = dmx x y 0 1 - real Word.R x y := by linarith only [curl_m x y]
  have hrr : drx x y 0 1 = dry x y 1 0 + H x y := by linarith only [curl_r x y]
  have hr : dD x y 1 0 = (Rx x y*dD x y 0 1 - H x y*D x y)/Ry x y := by
    rw [eq_div_iff hn.Rn]; linarith only [wedge_r x y]
  unfold dA dB Fx Fy
  rw [hmr,hrr,hr]
  field_simp [hn.Dn,hn.Rn]
  ring

theorem Near.curl (hn : Near x y) :
    d1 A x y - d2 A x y*(Fx x y/Fy x y)-d2 B x y/Fy x y =
      real Word.F x y / real Word.X x y := by
  have h₁ := derivatives (hasDerivAt_id' x) (hasDerivAt_const x y) hn
  have h₂ := derivatives (hasDerivAt_const y x) (hasDerivAt_id' y) hn
  unfold d1 d2
  rw [h₁.1.deriv,h₂.1.deriv,h₂.2.deriv]
  exact formula hn


end
end Quartic77.Chord.Wide
