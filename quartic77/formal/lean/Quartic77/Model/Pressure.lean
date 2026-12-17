import Quartic77.Model.Geometry

/-! # Horizontal and vertical components of the nominal pressure -/
namespace Quartic77.Chord
open Fixed Fixed.Dyadic Function
noncomputable section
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

def V (x y : ℝ) := Q x y*(W x y-a₅*U x y)
def mu (x y : ℝ) := U x y*(V x y+2*g*p) - Fixed.Aux.A2 (Q x y)
def mw (x y : ℝ) := W x y*(V x y+2*g*q) + Fixed.Aux.A1 (Q x y)
def mx (x y : ℝ) := c*mu x y+e*mw x y
def my (x y : ℝ) := -e*mu x y+c*mw x y

theorem a₂_one : (Data.a2:ℝ) = 1 := by change (↑(1:ℚ):ℝ) = 1; norm_num

theorem omega_eq (x y a b : ℝ) : Fixed.Aux.omega (U x y) (W x y) (U a b) (W a b) =
    mx x y * a + my x y * b := by
  unfold mx my mu mw V Fixed.Aux.omega Fixed.Aux.dQ Fixed.Aux.dK
  change Fixed.Aux.A1 (Q x y)*W a b-Fixed.Aux.A2 (Q x y)*U a b-
    (1/2)*Q x y*((Data.a2:ℝ)*W x y-a₅*U x y)*_ - _ = _
  rw [a₂_one]
  generalize U x y = u,W x y = w
  unfold Fixed.Aux.U Fixed.Aux.W
  ring

theorem word_mu (x y : ℝ) : real Word.mu x y = mu x y := by
  change U x y*(real Word.Q x y*(W x y-a₅*U x y)+(↑(2:ℤ):ℝ)*g*p)-
    ((Data.a3:ℝ)+real Word.Q x y*(a₄+a₅*real Word.Q x y)) = _
  rw [wordQ]
  unfold mu V Fixed.Aux.A2
  push_cast; ring

theorem word_mw (x y : ℝ) : real Word.mw x y = mw x y := by
  change W x y*(real Word.Q x y*(W x y-a₅*U x y)+(↑(2:ℤ):ℝ)*g*q)+
    ((Data.a0:ℝ)+real Word.Q x y*(a₁+real Word.Q x y)) = _
  rw [wordQ]
  unfold mw V Fixed.Aux.A1
  rw [a₂_one]
  push_cast; ring

def Tp (x : ℝ) := (Data.t1:ℝ)+3*Data.t3*x^2+5*Data.t5*x^4

theorem t_deriv (x : ℝ) : HasDerivAt Fixed.Aux.T (Tp x) x := by
  have hi := hasDerivAt_id' x
  have ht := (((hasDerivAt_const x (Data.t0:ℝ)).add (hi.const_mul (Data.t1:ℝ))).add
    ((hi.pow 3).const_mul (Data.t3:ℝ))).add ((hi.pow 5).const_mul (Data.t5:ℝ))
  apply ht.congr_deriv
  unfold Tp
  ring

theorem word_t (x y : ℝ) : real Word.T x y = Fixed.Aux.T x := by
  change (Data.t0:ℝ)+x*((Data.t1:ℝ)+x*x*((Data.t3:ℝ)+(Data.t5:ℝ)*x*x)) = _
  unfold Fixed.Aux.T; ring

theorem word_tp (x y : ℝ) : real Word.Tp x y = Tp x := by
  change (Data.t1:ℝ)+x*x*((↑(3:ℤ):ℝ)*(Data.t3:ℝ)+(↑(5:ℤ):ℝ)*(Data.t5:ℝ)*x*x) = _
  unfold Tp; push_cast; ring

theorem word_r (x y : ℝ) : real Word.R x y =
    U x y*(2*a₁+5*Q x y)+W x y*(2*a₄+5*a₅*Q x y) := by
  change U x y*((↑(2:ℤ):ℝ)*a₁+(↑(5:ℤ):ℝ)*real Word.Q x y)+
    W x y*((↑(2:ℤ):ℝ)*a₄+(↑(5:ℤ):ℝ)*a₅*real Word.Q x y) = _
  rw [wordQ]; push_cast; rfl

theorem word_f (x y : ℝ) : real Word.F x y =
    2789*(2*(U x y*(K x y+p*Q x y)*mw x y-W x y*(K x y+q*Q x y)*mu x y)-
      D x y*real Word.R x y) - Tp x*Ry x y - 11152*(Fixed.Aux.T x*(q-p)*U x y*W x y) := by
  change (↑(2789:ℤ):ℝ)*((↑(2:ℤ):ℝ)*
    (U x y*(real Word.K x y+p*real Word.Q x y)*real Word.mw x y-
    W x y*(real Word.K x y+q*real Word.Q x y)*real Word.mu x y)-
    real Word.D x y*real Word.R x y)-real Word.Tp x y*Ry x y-
    (↑(11152:ℤ):ℝ)*(real Word.T x y*(q-p)*U x y*W x y) = _
  rw [wordQ,wordK,wordD,word_mu,word_mw,word_t,word_tp]
  push_cast; rfl

def A (x y : ℝ) := 2789*my x y/Ry x y - Fixed.Aux.T x/D x y
def B (x y : ℝ) := (mx x y - my x y*Rx x y/Ry x y)/D x y

variable {x y : ℝ}

theorem Near.Dn (h : Near x y) : D x y ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.chart.2.2.1)
theorem Near.Rn (h : Near x y) : Ry x y ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.chart.2.2.2.2)
theorem Near.Fn (h : Near x y) : Fy x y ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.fy)

theorem Near.psi (h : Near x y) (a b : ℝ) :
    ChordForm.psi x (U x y) (W x y) (U a b) (W a b) =
      a*B x y + A x y*(Fx x y*a + Fy x y*b) := by
  rw [ChordForm.psi,df_eq _ _ h.chart.1.ne' h.chart.2.1.ne',omega_eq]
  change (_-_) / D x y = _
  unfold A B Fx Fy
  field_simp [h.Dn,h.Rn]
  ring

theorem Near.wall_psi (h : Near x wall) :
    ChordForm.wallPsi x = B x wall + A x wall*Fx x wall := by
  have hu : U 1 0 = c := by unfold Fixed.Aux.U;ring
  have hw : W 1 0 = e := by unfold Fixed.Aux.W;ring
  have hs := h.psi 1 0
  rw [hu,hw,one_mul,mul_one,mul_zero,add_zero] at hs
  exact hs

theorem Near.smooth (h : Near x y) : ContDiffAt ℝ 1 (uncurry A) (x,y) ∧
    ContDiffAt ℝ 1 (uncurry B) (x,y) ∧ ContDiffAt ℝ 1 (uncurry Fx) (x,y) := by
  have hu : ContDiffAt ℝ 1 (uncurry U) (x,y) := by unfold Fixed.Aux.U uncurry;fun_prop
  have hw : ContDiffAt ℝ 1 (uncurry W) (x,y) := by unfold Fixed.Aux.W uncurry;fun_prop
  have hz : ContDiffAt ℝ 1 (uncurry Q) (x,y) := (contDiffAt_const.sub (hu.pow 2)).sub (hw.pow 2)
  have hk : ContDiffAt ℝ 1 (uncurry K) (x,y) :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hu.pow 2))).sub (contDiffAt_const.mul (hw.pow 2))
  have hd : ContDiffAt ℝ 1 (uncurry D) (x,y) := hz.mul hk
  have hrx : ContDiffAt ℝ 1 (uncurry Rx) (x,y) := by
    change ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Rx z.1 z.2) (x,y)
    simp only [rx_eq]; fun_prop
  have hry : ContDiffAt ℝ 1 (uncurry Ry) (x,y) := by
    change ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Ry z.1 z.2) (x,y)
    simp only [ry_eq]; fun_prop
  have hv : ContDiffAt ℝ 1 (uncurry V) (x,y) := hz.mul (hw.sub (contDiffAt_const.mul hu))
  have hmu : ContDiffAt ℝ 1 (uncurry mu) (x,y) := by
    unfold uncurry mu Fixed.Aux.A2; fun_prop
  have hmw : ContDiffAt ℝ 1 (uncurry mw) (x,y) := by
    unfold uncurry mw Fixed.Aux.A1; fun_prop
  have hx : ContDiffAt ℝ 1 (uncurry mx) (x,y) :=
    (contDiffAt_const.mul hmu).add (contDiffAt_const.mul hmw)
  have hy : ContDiffAt ℝ 1 (uncurry my) (x,y) :=
    (contDiffAt_const.mul hmu).add (contDiffAt_const.mul hmw)
  have ht : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => Fixed.Aux.T z.1) (x,y) := by unfold Fixed.Aux.T; fun_prop
  exact ⟨((contDiffAt_const.mul hy).div hry h.Rn).sub (ht.div hd h.Dn),
    (hx.sub ((hy.mul hrx).div hry h.Rn)).div hd h.Dn,
    hrx.div (contDiffAt_const.mul hd) (mul_ne_zero (by norm_num) h.Dn)⟩

end
end Quartic77.Chord
