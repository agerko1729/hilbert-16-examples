import Quartic77.Macro.PackWall

namespace Low77.Packed
open Turn Model
set_option autoImplicit false

structure LegData where
  len : ℤ
  q : ℤ
  iq : ℤ
  scale : ℤ
  answer : ℤ

def sample (u : ℤ) := Model.literal u (Data.width true)
structure LegData.Fit (w : LegData) (t F : ℝ) : Prop where
  len : Fits t (sample w.len) (Turn.length F)
  q : Fits t (sample w.q) (Qj F false)
  iq : Fits t (sample w.iq) (1/Qj F false)
  scale : Fits t (sample w.scale) (1/(den F*(Qj F false)^2))

def axisModel (w : WallData) (c : Coeff) (a : LegData) (u : Model) (i : Bool) :=
  let z := w.pQ u - w.pK u*c.invC i
  power (z*sample a.iq).localize n2788 * polyN c i z

def leg (w : WallData) (c : Coeff) (a : LegData) (v : Model) :=
  let u := w.xm+sample a.len*v
  let z := w.pQ u
  (power (z*sample a.iq).localize n2787 * (2788*(-2*u)*w.pCore u + z*w.pDiff u) +
    sample a.q*(axisModel w c a u true*w.c-axisModel w c a u false*w.e)) * sample a.scale

def legOut (w : WallData) (a : LegData) := panel (leg w Data.w a) 0 1
def legOK (w : WallData) (a : LegData) :=
  score (legOut w a) a.answer (Data.tol true) deriving Decidable

noncomputable section
variable {w : WallData} {c : Coeff} {a : LegData} {t F s : ℝ} {u : Model}

theorem axisFit (hw : w.Fit t) (hc : c.Fit t) (ha : a.Fit t F)
    (ht : |t| ≤ 1) (hu : Fits t u s) (i : Bool) :
    Fits t (axisModel w c a u i) ((z0 i s/Qj F false)^2788*num i (z0 i s)) := by
  have hz : Fits t (w.pQ u-w.pK u*c.invC i) (z0 i s) := by
    rw [z0,←mul_one_div (K s)]
    exact (hw.qx hu ht).sub ((hw.kx hu ht).mul (hc.invC i) ht)
  have hx := (hz.mul ha.iq ht).localize.power ht n2788
  rw [e2788,mul_one_div] at hx
  exact hx.mul (hc.polyN ht i hz) ht

theorem legFit (hw : w.Fit t) (hc : c.Fit t) (ha : a.Fit t F)
    (ht : |t| ≤ 1) (hu : Fits t u s) :
    Fits t (leg w c a u) (Turn.leg F s) := by
  have hx : Fits t (w.xm+sample a.len*u) (path F s) := hw.xm.add (ha.len.mul hu ht)
  have hz := hw.qx hx ht
  have hh := (hz.mul ha.iq ht).localize.power ht n2787
  rw [e2787,mul_one_div] at hh
  have hd := (num2788.mul (WallData.Fit.two.neg.mul hx ht) ht).mul (hw.coreX hx ht) ht
  have hv := hd.add (hz.mul (hw.diffX hx ht) ht)
  have h₁ := (axisFit hw hc ha ht hx true).mul hw.c ht
  have h₂ := (axisFit hw hc ha ht hx false).mul hw.e ht
  have hs := ((hh.mul hv ht).add (ha.q.mul (h₁.sub h₂) ht)).mul ha.scale ht
  rw [mul_one_div] at hs
  unfold Turn.leg scaled
  rw [show Quartic77.Fixed.Chart.m-1 = 2788 by rw [Quartic77.Fixed.Chart.m_eq]; norm_num]
  exact hs

theorem legOut_fit (hw : ∀ t, w.Fit t) (ha : ∀ t, a.Fit t F) :
    (legOut w a).Fit (∫ s in (0:ℝ)..1, Turn.leg F s) := by
  have h₀ : Covers 0 0 := by intro t _; simpa only [Nat.cast_zero] using Fits.num (t:=t) 0
  apply panel_fit _ zero_le_one h₀ (fun _ _ => Fits.one)
  exact fun _ _ => ⟨(leg_cont F).continuousAt,fun t ht _ hx =>
    legFit (hw t) (Data.w_fit t) (ha t) ht hx⟩
end
end Low77.Packed
