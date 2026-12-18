import Quartic77.Early.Patches
import Quartic77.Early.Probes

/- Adapted from Quartic75.Exterior PEScoreCheck, PEScoreTerm, PEScore. -/


/-!
# From integer moment sums to a signed early peak score

Every moment is in units of 2⁻¹²⁰⁰. In the near case the phase
marker of the ratio curve is inverted. In the far case it is unused.
-/
namespace Early77.Cert
open Quartic77.Fixed Fine77
open _root_.Dyadic (S_pos Box)
open MidChord.Poly.Model (val)
open PK77.Cert (lit litF ki kiF relative)
set_option autoImplicit false
set_option maxRecDepth 8192

def turnOK (l0 jf : ℤ) : Prop :=
  relative (subI (lit jf) (ki (lit l0)).neg) (numI 1) (10^105)
  deriving Decidable

def centerI (m : MidChord.Poly.Model) : Box := ⟨m.p.headD 0 - m.err, m.p.headD 0 + m.err⟩

private theorem ev_zero (p : MidChord.Poly.P) : MidChord.Poly.ev p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp [MidChord.Poly.ev]

private theorem input_fit {x : ℝ} {m : MidChord.Poly.Model}
    (h : MidChord.Poly.Model.Fits 0 m x) : Fit (centerI m) x := by
  unfold MidChord.Poly.Model.Fits at h
  rw [ev_zero,abs_le] at h
  change _ ≤ (Dyadic.S:ℝ)*x-(m.p.headD 0:ℤ) ∧ (Dyadic.S:ℝ)*x-(m.p.headD 0:ℤ) ≤ _ at h
  simp only [Low77.Bounds.Fit,Dyadic.Within,centerI,Int.cast_sub,Int.cast_add]
  constructor <;> linarith only [h.1,h.2]

def ratioOK (near : Bool) (l0 jf : ℤ) : Prop :=
  if near then (QI (lit l0)).hi ≤ (centerI ypM).lo ∧ Dyadic.S ≤ jf*10^10
  else (centerI ypM).hi*4 ≤ (QI (lit l0)).lo
  deriving Decidable

def ratioBox (near : Bool) (jf : ℤ) :=
  if near then divI (numI 1) (lit jf) else numI 0

def TI (t : Box) := ((t0I.add (t1I.mul t)).add (t3I.mul (powI t 3))).add (t5I.mul (powI t 5))
theorem TF {v : Box} {t : ℝ} (h : Fit v t) : Fit (TI v) (Aux.T t) :=
  ((t0F.add (t1F.mul h)).add (t3F.mul (h.pow 3))).add (t5F.mul (h.pow 5))

def bDen (v : Box) := mI.mul (QI v)
def bBox (v : Box) :=
  let z := QI v
  let a := (a0I.add (a1I.mul z)).add (a2I.mul (sqI z))
  let b := (a3I.add (a4I.mul z)).add (a5I.mul (sqI z))
  let e := subI (a.mul (XI false v)) (b.mul (XI true v))
  divI (subI (mI.mul e) (TI v)) (bDen v)

def scoreBox (near : Bool) (l0 jf j u b p t c : ℤ) :=
  let k := (ki (lit l0)).neg
  let head := divI (((bBox (centerI xpM)).add (lit j)).mul (ratioBox near jf)) k
  let body := (subI (head.add (lit u)) (divI (lit b) k)).add (lit p)
  let wall := subI (subI (subI (lit c) (divI (bBox (lit l0)) k)) (centerI slM)) (divI gI (centerI ymM))
  (body.add wall).add (lit t)

def signOK (pos near : Bool) (l0 jf j u b p t c : ℤ) : Prop :=
  let z := scoreBox near l0 jf j u b p t c
  ratioOK near l0 jf ∧ 0 < (ki (lit l0)).neg.lo ∧ 0 < (bDen (lit l0)).lo ∧
  15*Dyadic.S < (if pos then z else z.neg).lo*10^43
  deriving Decidable

noncomputable section
variable {F x : ℝ} {v : Box} {pos near : Bool} {l0 jf j u b p t c : ℤ}

theorem check_turn (hl : l F = val l0) (ok : turnOK l0 jf) :
    |val jf - (-K (l F))| ≤ Verify.tol := by
  rw [hl,Verify.tol]
  have h := relative.bound ok ((litF jf).sub (kiF l0).neg) oneF
  simpa only [Int.cast_pow,Int.cast_ofNat] using h

theorem score_near (hl : l F = val l0) (ok : signOK pos true l0 jf j u b p t c) :
    Z F ≤ Yp ∧ 1/10^10 ≤ val jf := by
  rw [Z,hl]
  have hs := QF (litF l0)
  have he := input_fit yp_fit
  have hu : ((QI (lit l0)).hi:ℝ) ≤ (centerI ypM).lo := Int.cast_le.mpr ok.1.1
  have hv : (Dyadic.S:ℝ) ≤ (jf:ℝ)*10^10 := by exact_mod_cast ok.1.2
  constructor
  · exact le_of_mul_le_mul_left ((hs.2.trans hu).trans he.1) S_pos
  · change 1/10^10 ≤ (jf:ℝ)/Dyadic.S
    apply (le_div_iff₀ S_pos).mpr
    linarith only [hv]

theorem score_far (hl : l F = val l0) (ok : signOK pos false l0 jf j u b p t c) :
    Yp ≤ Z F/4 := by
  rw [Z,hl]
  have hs := QF (litF l0)
  have he := input_fit yp_fit
  have hi : (centerI ypM).hi*4 ≤ (QI (lit l0)).lo := ok.1
  have hu : ((centerI ypM).hi:ℝ)*4 ≤ (QI (lit l0)).lo := by exact_mod_cast hi
  apply le_of_mul_le_mul_left _ S_pos
  linarith only [hs.1,he.2,hu]

private theorem ratio_fit (ok : ratioOK near l0 jf) :
    Fit (ratioBox near jf) (if near then (val jf)⁻¹ else 0) := by
  cases near
  · change Fit (numI 0) 0
    simpa only [Int.cast_zero] using numF 0
  · have hp : 0 < (lit jf).lo := by
      change 0 < jf
      have he : (0:ℤ) < Dyadic.S := Int.cast_pos.mp S_pos
      have hh : Dyadic.S ≤ jf*10^10 := ok.2
      linarith only [he,hh]
    change Fit (divI (numI 1) (lit jf)) (val jf)⁻¹
    rw [← one_div]
    exact oneF.div (litF jf) hp

private theorem b_fit (h : Fit v x) (hp : 0 < (bDen v).lo) : Fit (bBox v) (B x) := by
  have hz := QF h
  have ha := (a0F.add (a1F.mul hz)).add (a2F.mul hz.sq)
  have hb := (a3F.add (a4F.mul hz)).add (a5F.mul hz.sq)
  have he := (ha.mul (XF false h)).sub (hb.mul (XF true h))
  exact ((mF.mul he).sub (TF h)).div (mF.mul hz) hp

local notation "σ" => Verify.score F (ite (near=true) (val jf)⁻¹ 0)
  (val j) (val u) (val b) (val p) (val t) (val c)

theorem score_fit (hl : l F = val l0) (ok : signOK pos near l0 jf j u b p t c) :
    Fit (scoreBox near l0 jf j u b p t c) σ := by
  have hk := (kiF l0).neg
  have hp := b_fit (input_fit xp_fit) (by decide +kernel)
  have he := b_fit (litF l0) ok.2.2.1
  have h₁ := ((hp.add (litF j)).mul (ratio_fit ok.1)).div hk ok.2.1
  have h₂ := ((h₁.add (litF u)).sub ((litF b).div hk ok.2.1)).add (litF p)
  have h₃ := (((litF c).sub (he.div hk ok.2.1)).sub (input_fit sl_fit)).sub
    (gF.div (input_fit ym_fit) (by decide +kernel))
  unfold Verify.score
  rw [hl,show val c+B (val l0)/K (val l0) = val c-B (val l0)/(-K (val l0)) by rw [div_neg,sub_neg_eq_add]]
  exact (h₂.add h₃).add (litF t)

private theorem positive (h : Fit v x) (hh : 15*Dyadic.S < v.lo*10^43) : 15/10^43 < x := by
  have hu : (15:ℝ)*Dyadic.S < (v.lo:ℝ)*10^43 := by exact_mod_cast hh
  apply lt_of_mul_lt_mul_left _ S_pos.le
  linarith only [h.1,hu]

theorem score_sign (hl : l F = val l0) (ok : signOK pos near l0 jf j u b p t c) :
    if pos then 15/10^43 < σ else σ < -15/10^43 := by
  have h := score_fit hl ok
  cases pos
  · change σ < -15/10^43
    linarith only [positive h.neg ok.2.2.2]
  · exact positive h ok.2.2.2

end
end Early77.Cert

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Verify
variable {F x R j u b p t c lu lt lc : ℝ}

theorem score_combine (ht : Window F) (hx : x ∈ Icc (1/25:ℝ) (Z F))
    (hj : |(B (epX true)+j)*R/(-K (l F))-jump F| ≤ 1/10^49)
    (hu : Sum (lowC F x) lu u) (hb : |b/(-K (l F))-base F| ≤ 1/10^49)
    (hp : |p-patch F| ≤ 1/10^49)
    (hv : Sum topC lt t) (hc : Sum (wallC F) lc c)
    (hm : |lu-(-K (l F))| ≤ tol) :
    |score F R j u b p t c - test F| ≤ 1/10^43 := by
  have hg := ht.good
  have h₁ := abs_le.mp hj
  have h₂ := abs_le.mp (hu.low_error hg hx hm)
  have h₃ := abs_le.mp hb
  have h₄ := abs_le.mp hp
  have h₅ := abs_le.mp hv.top
  have h₆ := abs_le.mp (hc.wall hg)
  have h₇ := abs_le.mp hg.crest_error
  have h₈ := abs_le.mp ht.wall_err
  have h₉ := abs_le.mp ht.ref_error
  rw [score,hg.test_eq,body,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,
    h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2,h₈.1,h₈.2,h₉.1,h₉.2]

end Verify

end
end Early77

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Verify
variable {F x R j u b p t c lj lu lb lp lt lc : ℝ}

/-- The endpoint score encloses the exact early peak test. -/
theorem score_error (ht : Window F) (hx : x ∈ Icc (1/25:ℝ) (Z F)) (hr : Ratio F R)
    (hj : Sum jumpC lj j) (hu : Sum (lowC F x) lu u) (hb : Sum (baseC F) lb b)
    (hp : Sum (patchC F) lp p) (hv : Sum topC lt t) (hc : Sum (wallC F) lc c)
    (hm : |lu-(-K (l F))| ≤ tol) :
    |score F R j u b p t c - test F| ≤ 1/10^43 :=
  score_combine ht hx (jump_error ht.good hr hj) hu (base_error ht.good hb)
    (hp.patch_error ht.good) hv hc hm

theorem score_pos (he : |score F R j u b p t c - test F| ≤ 1/10^43)
    (hv : 15/10^43 ≤ score F R j u b p t c) : 1/10^42 < test F := by
  linarith only [(abs_le.mp he).2,hv]

theorem score_neg (he : |score F R j u b p t c - test F| ≤ 1/10^43)
    (hv : score F R j u b p t c ≤ -(15/10^43)) : test F < -(1/10^42) := by
  linarith only [(abs_le.mp he).1,hv]

theorem score_margin {pos : Bool} (he : |score F R j u b p t c - test F| ≤ 1/10^43)
    (hs : if pos then 15/10^43 < score F R j u b p t c else score F R j u b p t c < -15/10^43) :
    if pos then 1/10^42 < test F else test F < -1/10^42 := by
  cases pos
  · change score F R j u b p t c < -15/10^43 at hs
    change test F < -1/10^42
    linarith only [(abs_le.mp he).1,hs]
  · exact score_pos he (le_of_lt hs)


end Verify

end
end Early77
