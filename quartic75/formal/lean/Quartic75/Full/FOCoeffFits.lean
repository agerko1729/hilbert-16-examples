import Quartic75.Full.FOFieldData
import Quartic75.Full.FOPackedMul

/-! # Preservation of the angular residuals by packed arithmetic -/
namespace Full75.Packed.CoeffFits
open CertReal (Coeff)
open Model (Fits)
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : ℝ} {k : Coeff Model} {data : Coeff ℝ}

private lemma fit0 : Fits s 0 0 := by
  simpa only [Nat.cast_zero] using Fits.num (t:=s) 0

private lemma fit1 : Fits s 1 1 := by
  simpa only [Nat.cast_one] using Fits.num (t:=s) 1

private lemma fit2 : Fits s 2 2 := by
  simpa only [Nat.cast_ofNat] using Fits.num (t:=s) 2

private lemma fit5 : Fits s 5 5 := by
  simpa only [Nat.cast_ofNat] using Fits.num (t:=s) 5

private lemma fsq (hs : |s| ≤ 1) {v : Model} {x : ℝ} (h : Fits s v x) :
    Fits s (Coeff.sq v) (Coeff.sq x) := h.mul h hs

theorem B1 (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t : Model} {t' : ℝ}
    (ht : Fits s t t') :
    Fits s (k.B1 t) (data.B1 t') := by
  exact ((h.U0.mul (fit1.sub (fsq hs ht)) hs).sub ((fit2.mul h.W0 hs).mul ht hs))

theorem B2 (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t : Model} {t' : ℝ}
    (ht : Fits s t t') :
    Fits s (k.B2 t) (data.B2 t') := by
  exact ((h.W0.mul (fit1.sub (fsq hs ht)) hs).add ((fit2.mul h.U0 hs).mul ht hs))

theorem B1d (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i : Model} {t' i' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') :
    Fits s (k.B1d t i) (data.B1d t' i') := by
  exact (((h.U0.mul ht hs).add h.W0).mul (fit0.sub (fit2.mul hi hs)) hs)

theorem B2d (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i : Model} {t' i' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') :
    Fits s (k.B2d t i) (data.B2d t' i') := by
  exact ((h.U0.sub (h.W0.mul ht hs)).mul (fit2.mul hi hs) hs)

theorem J (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t : Model} {t' : ℝ}
    (ht : Fits s t t') :
    Fits s (k.J t) (data.J t') := by
  exact ((fsq hs (h.B1 hs ht)).add (fsq hs (h.B2 hs ht)))

theorem L (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t : Model} {t' : ℝ}
    (ht : Fits s t t') :
    Fits s (k.L t) (data.L t') := by
  exact ((h.p.mul (fsq hs (h.B1 hs ht)) hs).add (h.q.mul (fsq hs (h.B2 hs ht)) hs))

theorem Jd (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i : Model} {t' i' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') :
    Fits s (k.Jd t i) (data.Jd t' i') := by
  exact (fit2.mul (((h.B1 hs ht).mul (h.B1d hs ht hi) hs).add ((h.B2 hs ht).mul (h.B2d hs ht hi) hs))
    hs)

theorem Ld (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i : Model} {t' i' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') :
    Fits s (k.Ld t i) (data.Ld t' i') := by
  exact (fit2.mul (((h.p.mul (h.B1 hs ht) hs).mul (h.B1d hs ht hi) hs).add ((h.q.mul (h.B2 hs ht)
    hs).mul (h.B2d hs ht hi) hs)) hs)

theorem Q (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.Q t v) (data.Q t' v') := by
  exact (fit1.sub ((fsq hs hv).mul (h.J hs ht) hs))

theorem K (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.K t v) (data.K t' v') := by
  exact (fit1.sub ((fsq hs hv).mul (h.L hs ht) hs))

theorem den (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.den t v) (data.den t' v') := by
  exact (((h.m.mul (h.J hs ht) hs).mul (h.K hs ht hv) hs).add ((h.L hs ht).mul (h.Q hs ht hv) hs))

theorem U (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.U t v) (data.U t' v') := by
  exact (hv.mul (h.B1 hs ht) hs)

theorem W (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.W t v) (data.W t' v') := by
  exact (hv.mul (h.B2 hs ht) hs)

theorem X (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.X t v) (data.X t' v') := by
  exact ((h.c.mul (h.U hs ht hv) hs).add (h.e.mul (h.W hs ht hv) hs))

theorem Y (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.Y t v) (data.Y t' v') := by
  exact ((h.c.mul (h.W hs ht hv) hs).sub (h.e.mul (h.U hs ht hv) hs))

theorem Ud (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd : Model} {t' i' v' vd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') :
    Fits s (k.Ud t i v vd) (data.Ud t' i' v' vd') := by
  exact ((hvd.mul (h.B1 hs ht) hs).add (hv.mul (h.B1d hs ht hi) hs))

theorem Wd (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd : Model} {t' i' v' vd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') :
    Fits s (k.Wd t i v vd) (data.Wd t' i' v' vd') := by
  exact ((hvd.mul (h.B2 hs ht) hs).add (hv.mul (h.B2d hs ht hi) hs))

theorem Yd (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd : Model} {t' i' v' vd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') :
    Fits s (k.Yd t i v vd) (data.Yd t' i' v' vd') := by
  exact ((h.c.mul (h.Wd hs ht hi hv hvd) hs).sub (h.e.mul (h.Ud hs ht hi hv hvd) hs))

theorem shift (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.shift t v) (data.shift t' v') := by
  exact ((h.uU.mul (h.U hs ht hv) hs).add (h.uW.mul (h.W hs ht hv) hs))

theorem os (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.os t v) (data.os t' v') := by
  exact ((h.Q hs ht hv).mul ((h.a2.mul (h.W hs ht hv) hs).sub (h.a5.mul (h.U hs ht hv) hs)) hs)

theorem ou (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.ou t v) (data.ou t' v') := by
  exact (((h.os hs ht hv).mul (h.U hs ht hv) hs).sub ((h.a3.add (h.a4.mul (h.Q hs ht hv) hs)).add
    (h.a5.mul (fsq hs (h.Q hs ht hv)) hs)))

theorem ow (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.ow t v) (data.ow t' v') := by
  exact (((h.os hs ht hv).mul (h.W hs ht hv) hs).add ((h.a0.add (h.a1.mul (h.Q hs ht hv) hs)).add
    (h.a2.mul (fsq hs (h.Q hs ht hv)) hs)))

theorem curl (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.curl t v) (data.curl t' v') := by
  have hQ := (h.Q hs ht hv)
  have hK := (h.K hs ht hv)
  have hU := (h.U hs ht hv)
  have hW := (h.W hs ht hv)
  exact (((((fit2.mul hU hs).mul (hK.add (h.p.mul hQ hs)) hs).mul (h.ow hs ht hv) hs).sub (((fit2.mul
    hW hs).mul (hK.add (h.q.mul hQ hs)) hs).mul (h.ou hs ht hv) hs)).sub ((hQ.mul hK hs).mul ((hU.mul
    ((fit2.mul h.a1 hs).add ((fit5.mul h.a2 hs).mul hQ hs)) hs).add (hW.mul ((fit2.mul h.a4 hs).add
    ((fit5.mul h.a5 hs).mul hQ hs)) hs)) hs))

theorem n0 (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd : Model} {t' i' v' vd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') :
    Fits s (k.n0 t i v vd) (data.n0 t' i' v' vd') := by
  exact (((h.ou hs ht hv).mul (h.Ud hs ht hi hv hvd) hs).add ((h.ow hs ht hv).mul (h.Wd hs ht hi hv
    hvd) hs))

theorem omega (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd : Model} {t' i' v' vd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') :
    Fits s (k.omega t i v vd) (data.omega t' i' v' vd') := by
  exact ((((h.W hs ht hv).mul ((h.r0.add (h.r1.mul (h.Q hs ht hv) hs)).add (h.r2.mul (h.K hs ht hv)
    hs)) hs).mul (h.Ud hs ht hi hv hvd) hs).add (((h.U hs ht hv).mul ((h.s0.add (h.s1.mul (h.Q hs ht
    hv) hs)).add (h.s2.mul (h.K hs ht hv) hs)) hs).mul (h.Wd hs ht hi hv hvd) hs))

theorem todd (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.todd t v) (data.todd t' v') := by
  have hx := (h.X hs ht hv)
  exact (hx.mul (h.t1.add ((fsq hs hx).mul (h.t3.add (h.t5.mul (fsq hs hx) hs)) hs)) hs)

theorem D (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v : Model} {t' v' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') :
    Fits s (k.D t v) (data.D t' v') := by
  exact ((fsq hs h.d).sub (fsq hs (h.Y hs ht hv)))

theorem D1 (hs : |s| ≤ 1)
    {t w β ρ : Model} {t' w' β' ρ' : ℝ}
    (ht : Fits s t t') (hw : Fits s w w') (hβ : Fits s β β') (hρ : Fits s ρ ρ') :
    Fits s (Coeff.D1 t w β ρ) (Coeff.D1 t' w' β' ρ') := by
  exact ((fsq hs (ht.sub hβ)).add (hw.mul (fsq hs hρ) hs))

theorem D2 (hs : |s| ≤ 1)
    {t w β ρ : Model} {t' w' β' ρ' : ℝ}
    (ht : Fits s t t') (hw : Fits s w w') (hβ : Fits s β β') (hρ : Fits s ρ ρ') :
    Fits s (Coeff.D2 t w β ρ) (Coeff.D2 t' w' β' ρ') := by
  exact ((fsq hs (fit1.add (hβ.mul ht hs))).add ((hw.mul (fsq hs hρ) hs).mul (fsq hs ht) hs))

theorem turn (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd : Model} {t' i' v' vd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') :
    Fits s (k.turn t i v vd) (data.turn t' i' v' vd') := by
  exact (((fit2.mul (h.den hs ht hv) hs).mul hvd hs).add (hv.mul (((h.m.mul (h.Jd hs ht hi) hs).mul
    (h.K hs ht hv) hs).add ((h.Ld hs ht hi).mul (h.Q hs ht hv) hs)) hs))

theorem anchor (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v vw : Model} {t' v' vw' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') (hvw : Fits s vw vw') :
    Fits s (k.anchor t v vw) (data.anchor t' v' vw') := by
  exact ((((fit2.mul hv hs).mul (h.den hs ht hv) hs).mul hvw hs).add (((h.scale.mul h.m hs).mul (h.Q hs
    ht hv) hs).mul (h.K hs ht hv) hs))

theorem gauge (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v Ad : Model} {t' i' v' Ad' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hAd : Fits s Ad Ad') :
    Fits s (k.gauge t i v Ad) (data.gauge t' i' v' Ad') := by
  exact (((((fit2.mul (h.Q hs ht hv) hs).mul (h.K hs ht hv) hs).mul (h.den hs ht hv) hs).mul hAd
    hs).sub ((h.m.mul (((h.B1 hs ht).mul (h.B2d hs ht hi) hs).sub ((h.B2 hs ht).mul (h.B1d hs ht hi)
    hs)) hs).mul (h.curl hs ht hv) hs))

theorem pole (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t v A b : Model} {t' v' A' b' : ℝ}
    (ht : Fits s t t') (hv : Fits s v v') (hA : Fits s A A') (hb : Fits s b b') :
    Fits s (k.pole t v A b) (data.pole t' v' A' b') := by
  exact ((h.d.mul ((h.todd hs ht hv).sub (((h.Q hs ht hv).mul (h.K hs ht hv) hs).mul hA hs)) hs).sub
    ((h.Y hs ht hv).mul ((h.t0.add ((h.g.mul h.m hs).mul (h.K hs ht hv) hs)).sub (((h.Q hs ht hv).mul
    (h.K hs ht hv) hs).mul hb hs)) hs))

theorem common (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd A Ad : Model} {t' i' v' vd' A' Ad' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') (hA : Fits s A A')
    (hAd : Fits s Ad Ad') :
    Fits s (k.common t i v vd A Ad) (data.common t' i' v' vd' A' Ad') := by
  exact ((((h.K hs ht hv).mul (h.omega hs ht hi hv hvd) hs).add ((((h.gamma.mul hA hs).mul (h.K hs ht
    hv) hs).sub (h.shift hs ht hv)).mul (h.n0 hs ht hi hv hvd) hs)).add (((((h.Q hs ht hv).mul (h.K hs
    ht hv) hs).mul (h.shift hs ht hv) hs).mul hAd hs).mul h.nu hs))

theorem score (h : CoeffFits s k data) (hs : |s| ≤ 1)
    {t i v vd A Ad b w V ρ β Fd : Model} {t' i' v' vd' A' Ad' b' w' V' ρ' β' Fd' : ℝ}
    (ht : Fits s t t') (hi : Fits s i i') (hv : Fits s v v') (hvd : Fits s vd vd') (hA : Fits s A A')
    (hAd : Fits s Ad Ad') (hb : Fits s b b') (hw : Fits s w w') (hV : Fits s V V') (hρ : Fits s ρ ρ')
    (hβ : Fits s β β') (hFd : Fits s Fd Fd') :
    Fits s (k.score t i v vd A Ad b w V ρ β Fd) (data.score t' i' v' vd' A' Ad' b' w' V' ρ' β' Fd') :=
    by
  have hQ := (h.Q hs ht hv)
  have hK := (h.K hs ht hv)
  have hd := (h.D hs ht hv)
  have hp := (D1 hs ht hw hβ hρ)
  have hq := (D2 hs ht hw hβ hρ)
  exact ((((hQ.mul (fsq hs hK) hs).mul hd hs).mul (((hp.mul hq hs).mul hFd hs).add ((((hi.mul hw
    hs).mul hV hs).mul hρ hs).mul (hp.add hq) hs)) hs).sub (((((fit2.mul hd hs).mul (h.common hs ht hi
    hv hvd hA hAd) hs).add (((fit2.mul hK hs).mul (h.Yd hs ht hi hv hvd) hs).mul (h.pole hs ht hv hA
    hb) hs)).mul hp hs).mul hq hs))

end Full75.Packed.CoeffFits
