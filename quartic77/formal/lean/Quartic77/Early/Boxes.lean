import Quartic77.Early.Arithmetic
import Quartic77.Early.Endpoints
import Quartic77.Early.Mass
import Quartic77.Exterior.WallApprox

/- Adapted from Quartic75.Exterior PEBoxes and PENumerator. -/

/-! # Residuals for the regularized wall density -/
namespace Early77
noncomputable section
open Quartic77.Fixed
open Low77.Fractions (sl sr)
set_option autoImplicit false
variable {x v e : ℝ}

def Nreg (x : ℝ) :=
  (Low77.Fractions.S x - (Data.g:ℝ)*Chart.m*Q' x - sl*Chart.m*Q' x*Q x)*
    (epX true-x) + (sl-sr)*Q x^2

def Dreg (x : ℝ) := Q x^2*(epX true-x)


end
end Early77

/-!
# Constant enclosures for the three early peak tests

Recompute the residues to high precision before
compressing each enclosure to a single constant model. All centers and
radii are independent of the parameter. The common absolute radius is
less than 10⁻¹⁷⁹ in real units.
-/
namespace Early77.Cert
open Quartic77.Fixed Fine77
open MidChord.Poly (Model)
open Low77.Fractions (sl sr y0 y1 y2 y3 y4)
open _root_.Dyadic (Box)
open MidChord.Poly.Model (Fits)
set_option autoImplicit false
set_option maxRecDepth 16384
variable {t x : ℝ} {v : Box}

def constI (n : ℤ) : Box := ⟨n*2^600-2^605,n*2^600+2^605⟩
def constM (n : ℤ) : Model := ⟨[n*2^600],2^605⟩

theorem const_fit {n : ℤ} (h : Fit (constI n) x) : Fits t (constM n) x := by
  change (↑(n*2^600-2^605:ℤ):ℝ) ≤ (MidChord.Poly.S:ℝ)*x ∧
    (MidChord.Poly.S:ℝ)*x ≤ (↑(n*2^600+2^605:ℤ):ℝ) at h
  simp only [Int.cast_sub,Int.cast_add] at h
  simp only [Fits,constM,MidChord.Poly.ev,mul_zero,add_zero,abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem const_precision (n : ℤ) : (constM n).err * 10^179 < MidChord.Poly.S := by
  change (2:ℤ)^605 * 10^179 < 2^1200
  decide +kernel

namespace Fine
open Low77.Fractions (cl cr Z0 v0 v1 v2 v4 b0 b1 bn n0 n1 n2 n3 n4 n5 n6 N)
def Z0I := QI (numI 0)
theorem Z0F : Fit Z0I Z0 := QF (by simpa only [Int.cast_zero] using numF 0)

def v0I := (subI (subI (subI (eI.mul a0I) (cI.mul a3I)) (((numI 2).mul gI).mul bI)) (divI t1I mI))
theorem v0F : Fit v0I v0 :=
  ((((eF.mul a0F).sub (cF.mul a3F)).sub ((twoF.mul gF).mul bF)).sub (t1F.div mF (by decide +kernel)))

def v1I := (((numI 2).mul gI).mul aI)
theorem v1F : Fit v1I v1 :=
  ((twoF.mul gF).mul aF)

def v2I := (divI (((numI 3)).neg.mul t3I) mI)
theorem v2F : Fit v2I v2 :=
  (((threeF).neg.mul t3F).div mF (by decide +kernel))

def v4I := (divI (((numI 5)).neg.mul t5I) mI)
theorem v4F : Fit v4I v4 :=
  (((fiveF).neg.mul t5F).div mF (by decide +kernel))

def b0I := ((subI (eI.mul a1I) (cI.mul a4I)).add ((subI (eI.mul a2I) (cI.mul a5I)).mul Z0I))
theorem b0F : Fit b0I b0 :=
  (((eF.mul a1F).sub (cF.mul a4F)).add (((eF.mul a2F).sub (cF.mul a5F)).mul Z0F))

def b1I := ((dI).neg.mul ((cI.mul a2I).add (eI.mul a5I)))
theorem b1F : Fit b1I b1 :=
  ((dF).neg.mul ((cF.mul a2F).add (eF.mul a5F)))

def bnI := ((numI 2).mul (subI (numI 1) (divI (numI 1) mI)))
theorem bnF : Fit bnI bn :=
  (twoF.mul (oneF.sub (oneF.div mF (by decide +kernel))))

def n0I := ((v0I.mul Z0I).add (b0I.mul (sqI Z0I)))
theorem n0F : Fit n0I n0 :=
  ((v0F.mul Z0F).add (b0F.mul Z0F.sq))

def n1I := (((v1I.mul Z0I).add (b1I.mul (sqI Z0I))).add (bnI.mul t0I))
theorem n1F : Fit n1I n1 :=
  (((v1F.mul Z0F).add (b1F.mul Z0F.sq)).add (bnF.mul t0F))

def n2I := ((subI (subI (v2I.mul Z0I) v0I) (((numI 2).mul b0I).mul Z0I)).add (bnI.mul t1I))
theorem n2F : Fit n2I n2 :=
  ((((v2F.mul Z0F).sub v0F).sub ((twoF.mul b0F).mul Z0F)).add (bnF.mul t1F))

def n3I := (subI (v1I).neg (((numI 2).mul b1I).mul Z0I))
theorem n3F : Fit n3I n3 :=
  ((v1F).neg.sub ((twoF.mul b1F).mul Z0F))

def n4I := (((subI (v4I.mul Z0I) v2I).add b0I).add (bnI.mul t3I))
theorem n4F : Fit n4I n4 :=
  ((((v4F.mul Z0F).sub v2F).add b0F).add (bnF.mul t3F))

def n5I := b1I
theorem n5F : Fit n5I n5 :=
  b1F

def n6I := ((v4I).neg.add (bnI.mul t5I))
theorem n6F : Fit n6I n6 :=
  ((v4F).neg.add (bnF.mul t5F))

def NI (v : Box) := (n0I.add (v.mul (n1I.add (v.mul (n2I.add (v.mul (n3I.add (v.mul (n4I.add (v.mul (n5I.add (v.mul n6I))))))))))))
theorem NF {v : Box} {t : ℝ} (h : Fit v t) : Fit (NI v) (N t) :=
  (n0F.add (h.mul (n1F.add (h.mul (n2F.add (h.mul (n3F.add (h.mul (n4F.add (h.mul (n5F.add (h.mul n6F))))))))))))


def endI := Fine77.EI
theorem endF (i : Bool) : Fit (endI i) (epX i) := Fine77.EF i

def resDen (i : Bool) := (aI.mul (subI (endI true) (endI false))).mul (sqI (QI (endI i)))
def slI := divI (NI (endI false)) (resDen false)
def srI := divI (NI (endI true)).neg (resDen true)

theorem slF : Fit slI sl :=
  (NF (endF false)).div ((aF.mul ((endF true).sub (endF false))).mul (QF (endF false)).sq)
    (by decide +kernel)
theorem srF : Fit srI sr :=
  (NF (endF true)).neg.div ((aF.mul ((endF true).sub (endF false))).mul (QF (endF true)).sq)
    (by decide +kernel)

def clI := (aI.mul ((slI.mul (endI true)).add (srI.mul (endI false))))
theorem clF : Fit clI cl :=
  (aF.mul ((slF.mul (endF true)).add (srF.mul (endF false))))

def crI := ((aI).neg.mul (slI.add srI))
theorem crF : Fit crI cr :=
  ((aF).neg.mul (slF.add srF))

def y4I := (divI (n6I).neg aI)
theorem y4F : Fit y4I y4 :=
  ((n6F).neg.div aF (by decide +kernel))

def y3I := (divI (subI ((((numI 2).mul bI).mul y4I).add crI) n5I) aI)
theorem y3F : Fit y3I y3 :=
  (((((twoF.mul bF).mul y4F).add crF).sub n5F).div aF (by decide +kernel))

def y2I := (divI (subI (((((numI 2).mul bI).mul y3I).add (k0I.mul y4I)).add clI) n4I) aI)
theorem y2F : Fit y2I y2 :=
  ((((((twoF.mul bF).mul y3F).add (k0F.mul y4F)).add clF).sub n4F).div aF (by decide +kernel))

def y1I := (divI (subI (subI ((((numI 2).mul bI).mul y2I).add (k0I.mul y3I)) (((numI 2).mul Z0I).mul crI)) n3I) aI)
theorem y1F : Fit y1I y1 :=
  ((((((twoF.mul bF).mul y2F).add (k0F.mul y3F)).sub ((twoF.mul Z0F).mul crF)).sub n3F).div aF (by decide +kernel))

def y0I := (divI (subI (subI ((((numI 2).mul bI).mul y1I).add (k0I.mul y2I)) (((numI 2).mul Z0I).mul clI)) n2I) aI)
theorem y0F : Fit y0I y0 :=
  ((((((twoF.mul bF).mul y1F).add (k0F.mul y2F)).sub ((twoF.mul Z0F).mul clF)).sub n2F).div aF (by decide +kernel))

end Fine
open Fine

private def xpCenter : ℤ := 3871252135085554877342531579843193019541912288572876615412750062643761949574610748005109872041293772952117420756359375974489635402118690351184592108491328854158946250714119555690443
def xpM := constM xpCenter
theorem xp_fit : Fits t xpM (epX true) := by
  exact const_fit ((endF true).mono (constI xpCenter) (by decide +kernel))

private def xmCenter : ℤ := -511997563214645966663237853770442414884479353806850757415288763104931502363800839827501195211699074125526186446428444383105966065963916109098571320656339361776131873733449916041445
def xmM := constM xmCenter
theorem xm_fit : Fits t xmM (epX false) := by
  exact const_fit ((endF false).mono (constI xmCenter) (by decide +kernel))

private def ypCenter : ℤ := 204569449450556185684719805420652160965720668008629112421880574370237774704671447259206407980539580932354773255537128973593815184901403386037399485758609698138496800916986333355993
def ypM := constM ypCenter
theorem yp_fit : Fits t ypM (Yp) := by
  exact const_fit ((QF (endF true)).mono (constI ypCenter) (by decide +kernel))

private def ymCenter : ℤ := 3753044288077923998258557549740721592311963813861318179643123611488818065645888971261342091274567034265364778466457736972212606086815582062158548016306500912119365909489718197738785
def ymM := constM ymCenter
theorem ym_fit : Fits t ymM (Ym) := by
  exact const_fit ((QF (endF false)).mono (constI ymCenter) (by decide +kernel))

private def htopCenter : ℤ := 66413016186355647727886277837587522181639212492210847457200739150572331098585697396066054815198531883312690475165786001923655578228808090121975581584369837814896846989332010265024
def htopM := constM htopCenter
theorem htop_fit : Fits t htopM (-wallU (epX false)) := by
  exact const_fit (((XF true (endF false)).neg).mono (constI htopCenter) (by decide +kernel))

private def qInvCenter : ℤ := 395510993381496376772416659346372300516617203920542976448756186073254485800727717900177399773326456760294650906936503285051939117721945978246915970772420150354438159546680418920739
def qInvM := constM qInvCenter
theorem qInv_fit : Fits t qInvM (q⁻¹) := by
  rw [← one_div]
  exact const_fit ((oneF.div qF (by decide +kernel)).mono (constI qInvCenter) (by decide +kernel))

private def bigACenter : ℤ := 3754004575499496581739991204344788850495829028321893923546901143617398325612180428499529649173777337527903235704364285897343211957689829329639958863341543536706743643854829104764636
def bigAM := constM bigACenter
theorem bigA_fit : Fits t bigAM (A) := by
  exact const_fit ((oneF.sub (oneF.div qF (by decide +kernel))).mono (constI bigACenter) (by decide +kernel))

private def slCenter : ℤ := 2278731409117676170916850748835906727824749892090464920300374433575815102513109271109501973324504481508808832362032230621256908460713378007995703488635071066399295384770970493803782
def slM := constM slCenter
theorem sl_fit : Fits t slM (sl) := by
  exact const_fit ((slF).mono (constI slCenter) (by decide +kernel))

private def srCenter : ℤ := -274103266465446356433872286525473770765097528274866347158153901484988594658148518462377609780241025752615696650321120145799632956001019172440498621880539976768172523024924538360213607
def srM := constM srCenter
theorem sr_fit : Fits t srM (sr) := by
  exact const_fit ((srF).mono (constI srCenter) (by decide +kernel))

private def y0Center : ℤ := -246418150859166268044203123726453745119951878617221172001197812163210565291485301600533805132973951385440508489363703080223900173141084972106330807448334426382911453390730334339401300
def y0M := constM y0Center
theorem y0_fit : Fits t y0M (y0) := by
  exact const_fit ((y0F).mono (constI y0Center) (by decide +kernel))

private def y1Center : ℤ := -256461040597210575299919556549555352380734569664002467024666702942804943527577814767569070747926795268743133835478234536739261350789618125400270178703543489274627884878423322931441279
def y1M := constM y1Center
theorem y1_fit : Fits t y1M (y1) := by
  exact const_fit ((y1F).mono (constI y1Center) (by decide +kernel))

private def y2Center : ℤ := 259134936369500303375337544742506058216931531471303718365335300175129289628667815843530707660765559317227847865232064219155550924699063735551187957758822629376947479365146303192697021
def y2M := constM y2Center
theorem y2_fit : Fits t y2M (y2) := by
  exact const_fit ((y2F).mono (constI y2Center) (by decide +kernel))

private def y3Center : ℤ := 273206535975433399984521374781209705014345065286212604919521024742113724111573529300368202886376145509095017244140932519917743391487067392917317390516787630050702093807442118366020003
def y3M := constM y3Center
theorem y3_fit : Fits t y3M (y3) := by
  exact const_fit ((y3F).mono (constI y3Center) (by decide +kernel))

private def y4Center : ℤ := 1080560370683381717663820499556690412077009155326474152275097678168830261060943289670676362330511543230772915375647496131326617764773994987267036767909704991657410488836428794163267
def y4M := constM y4Center
theorem y4_fit : Fits t y4M (y4) := by
  exact const_fit ((y4F).mono (constI y4Center) (by decide +kernel))

open Mid77.Check (qv qv_fit sq sq_fit two two_fit)
open Mid77.Input (g m g_fits m_fits)

def SM (v : Model) := y0M+v*(y1M+v*(y2M+v*(y3M+v*y4M)))
def NregM (v : Model) :=
  (SM v-g*m*(-two*v)-slM*m*(-two*v)*qv v)*(xpM-v)+(slM-srM)*sq (qv v)
def DregM (v : Model) := sq (qv v)*(xpM-v)

theorem S_fit {u : Model} (ht : |t| ≤ 1) (h : Fits t u x) : Fits t (SM u) (Low77.Fractions.S x) := by
  have ha := y3_fit.add (h.mul y4_fit ht)
  have hb := y2_fit.add (h.mul ha ht)
  exact y0_fit.add (h.mul (y1_fit.add (h.mul hb ht)) ht)

theorem Nreg_fit {u : Model} (ht : |t| ≤ 1) (h : Fits t u x) : Fits t (NregM u) (Nreg x) := by
  have hq := qv_fit ht h
  have hp := two_fit.neg.mul h ht
  have hg := (g_fits.mul m_fits ht).mul hp ht
  have hl := ((sl_fit.mul m_fits ht).mul hp ht).mul hq ht
  exact ((((S_fit ht h).sub hg).sub hl).mul (xp_fit.sub h) ht).add
    ((sl_fit.sub sr_fit).mul (sq_fit hq ht) ht)

theorem Dreg_fit {u : Model} (ht : |t| ≤ 1) (h : Fits t u x) : Fits t (DregM u) (Dreg x) :=
  (sq_fit (qv_fit ht h) ht).mul (xp_fit.sub h) ht

end Early77.Cert
