import Quartic77.Macro.PackStatic

/-! # Polynomial operations on the short left leg of the wall -/
namespace Low77.Packed
open Turn Model
set_option autoImplicit false
local notation "aK" => Quartic77.Fixed.Dyadic.Contact.a
local notation "gC" => (Quartic77.Fixed.Data.c:ℝ)
local notation "gD" => (Quartic77.Fixed.Data.d:ℝ)
local notation "gE" => (Quartic77.Fixed.Data.e:ℝ)
local notation "m" => Quartic77.Fixed.Chart.m

structure WallData where
  xm : Model
  xp : Model
  a : Model
  v : Model
  c : Model
  e : Model
  cd : Model
  ed : Model
  bu : Model
  bw : Model
  bd : Model
  im : Model
  t0 : Model
  t1 : Model
  t3 : Model
  t5 : Model
structure WallData.Fit (w : WallData) (t : ℝ) : Prop where
  xm : Fits t w.xm (epX false)
  xp : Fits t w.xp (epX true)
  a : Fits t w.a aK
  v : Fits t w.v (1-gD^2)
  c : Fits t w.c gC
  e : Fits t w.e gE
  cd : Fits t w.cd (gC*gD)
  ed : Fits t w.ed (gE*gD)
  bu : Fits t w.bu (beta true)
  bw : Fits t w.bw (beta false)
  bd : Fits t w.bd (gE*beta false-gC*beta true)
  im : Fits t w.im (1/m)
  t0 : Fits t w.t0 (Quartic77.Fixed.Data.t0:ℝ)
  t1 : Fits t w.t1 (Quartic77.Fixed.Data.t1:ℝ)
  t3 : Fits t w.t3 (Quartic77.Fixed.Data.t3:ℝ)
  t5 : Fits t w.t5 (Quartic77.Fixed.Data.t5:ℝ)

def WallData.pQ (w : WallData) (x : Model) := w.v-x*x
def WallData.pK (w : WallData) (x : Model) := w.a*(x-w.xm)*(w.xp-x)
def WallData.pB (w : WallData) (x : Model) :=
  w.bw*(w.e*x-w.cd)-w.bu*(w.c*x+w.ed)
def WallData.pT (w : WallData) (x : Model) := w.t0+x*(w.t1+x*x*(w.t3+x*x*w.t5))
def WallData.pTd (w : WallData) (x : Model) := w.t1+x*x*(3*w.t3+x*x*5*w.t5)
def WallData.pCore (w : WallData) (x : Model) := w.pT x*w.im + w.pB x*w.pQ x*w.pQ x
def WallData.pDiff (w : WallData) (x : Model) :=
  w.pTd x*w.im + w.bd*w.pQ x*w.pQ x + w.pB x*2*w.pQ x*(-2*x)

noncomputable section
namespace WallData.Fit
variable {t x : ℝ} {u : Model} {w : WallData}
theorem two : Fits t 2 2 := by simpa only [Nat.cast_ofNat] using Fits.num (t:=t) 2
theorem three : Fits t 3 3 := by simpa only [Nat.cast_ofNat] using Fits.num (t:=t) 3
theorem five : Fits t 5 5 := by simpa only [Nat.cast_ofNat] using Fits.num (t:=t) 5
variable (h : w.Fit t) (hu : Fits t u x) (ht : |t| ≤ 1)
include h hu ht

theorem qx : Fits t (w.pQ u) (Q x) := by
  rw [Q_eq,pow_two x]
  exact h.v.sub (hu.mul hu ht)
theorem kx : Fits t (w.pK u) (K x) := by
  rw [K_split]
  exact (h.a.mul (hu.sub h.xm) ht).mul (h.xp.sub hu) ht
theorem bx : Fits t (w.pB u) (X false x*beta false-X true x*beta true) := by
  have he : X false x*beta false-X true x*beta true =
      beta false*(gE*x-gC*gD)-beta true*(gC*x+gE*gD) := by
    change (gE*x+gC*(-gD))*beta false - (gC*x-gE*(-gD))*beta true = _
    ring
  rw [he]
  exact (h.bw.mul ((h.e.mul hu ht).sub h.cd) ht).sub (h.bu.mul ((h.c.mul hu ht).add h.ed) ht)

theorem tx : Fits t (w.pT u) (Quartic77.Fixed.Aux.T x) := by
  have he : Quartic77.Fixed.Aux.T x = (Quartic77.Fixed.Data.t0:ℝ)+x*((Quartic77.Fixed.Data.t1:ℝ)+x*x*
      ((Quartic77.Fixed.Data.t3:ℝ)+x*x*(Quartic77.Fixed.Data.t5:ℝ))) := by
    unfold Quartic77.Fixed.Aux.T; ring
  rw [he]
  have hh := hu.mul hu ht
  exact h.t0.add (hu.mul (h.t1.add (hh.mul (h.t3.add (hh.mul h.t5 ht)) ht)) ht)

theorem tdx : Fits t (w.pTd u) (T' x) := by
  have he : T' x = (Quartic77.Fixed.Data.t1:ℝ)+x*x*
      (3*(Quartic77.Fixed.Data.t3:ℝ)+x*x*5*(Quartic77.Fixed.Data.t5:ℝ)) := by
    unfold Late77.T'; ring
  rw [he]
  have hh := hu.mul hu ht
  exact h.t1.add (hh.mul ((three.mul h.t3 ht).add ((hh.mul five ht).mul h.t5 ht)) ht)

theorem coreX : Fits t (w.pCore u) (core x) := by
  have he : core x = Quartic77.Fixed.Aux.T x*(1/m)+(X false x*beta false-X true x*beta true)*Q x*Q x := by
    unfold core X; simp only [Bool.false_eq_true,if_false,if_true]; ring
  rw [he]
  have hh := h.qx hu ht
  exact ((h.tx hu ht).mul h.im ht).add (((h.bx hu ht).mul hh ht).mul hh ht)

theorem diffX : Fits t (w.pDiff u) (core' x) := by
  have he : core' x = T' x*(1/m)+(gE*beta false-gC*beta true)*Q x*Q x +
      (X false x*beta false-X true x*beta true)*2*Q x*(-2*x) := by
    unfold core' X Late77.Q'; simp only [Bool.false_eq_true,if_false,if_true]; ring
  rw [he]
  have hh := h.qx hu ht
  exact (((h.tdx hu ht).mul h.im ht).add ((h.bd.mul hh ht).mul hh ht)).add
    ((((h.bx hu ht).mul two ht).mul hh ht).mul (two.neg.mul hu ht) ht)
end WallData.Fit
end
end Low77.Packed
