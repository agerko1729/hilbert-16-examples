import Quartic75.Exterior.PENumerator
import Quartic75.Low.LOWallBox
import Quartic75.Medium.MCResidual

/-!
# Constant enclosures for the two early peak tests

Recompute the discriminant and the residues to high precision before
compressing each enclosure to a single constant model. All centers and
radii are independent of the parameter. The common absolute radius is
less than 10⁻¹⁷⁹ in real units.
-/
namespace PeakEarly.Cert
open Quartic75 LowChord.Bounds
open MidChord.Poly (Model)
open LowChord.Fractions (sl sr y0 y1 y2 y3 y4)
open Dyadic (Box)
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
open LowChord.Fractions (cl cr)
open LowChord.Fractions.Bound (NI NF n2I n3I n4I n5I n6I n2F n3F n4F n5F n6F Z0I Z0F)

private def disc : ℤ := 8703651441949906240025766082848895473934526054409961949358263198680005420377328169417213008680763534834740637473532118268014113187766671530428313841268862135176342651503488420843758593751219297049912427434453230072980974993717868703245678602
private def rootI : Box := ⟨(disc-1)*2^400,(disc+2)*2^400⟩
def endI (i : Bool) := divI (bI.add (if i then rootI else rootI.neg)) aI

theorem endF (i : Bool) : Fit (endI i) (epX i) := by
  have hd := (bF.sq.add (aF.mul k0F)).sqrt rootI (by decide +kernel)
  have hp : 0 < aI.lo := by decide +kernel
  cases i <;> simp only [epX,Bool.false_eq_true,if_false,if_true,neg_one_mul,_root_.one_mul]
  · exact (bF.add hd.neg).div aF hp
  · exact (bF.add hd).div aF hp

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

private def xpCenter : ℤ := 3752212183046870741176778294833499557781964348562452278119768592629469804567854097043252624282249346327049228346590994952946690425441535612526087915705214784393747477729560563392648
def xpM := constM xpCenter
theorem xp_fit : Fits t xpM (epX true) := by
  exact const_fit ((endF true).mono (constI xpCenter) (by decide +kernel))

private def xmCenter : ℤ := -484408509879236869384387077767307929644492961112213360293532735284452646318268713376619291640320181547332900794958071274128169619280448122407368472190832845565211837332933345000556
def xmM := constM xmCenter
theorem xm_fit : Fits t xmM (epX false) := by
  exact const_fit ((endF false).mono (constI xmCenter) (by decide +kernel))

private def ypCenter : ℤ := 481171342762293168912001722612201550322050433908482828128702556389227618857923207618610997847386416606004389571412477940285837175855230353777521270816233148890331217442967175615172
def ypM := constM ypCenter
theorem yp_fit : Fits t ypM (Yp) := by
  exact const_fit ((QF (endF true)).mono (constI ypCenter) (by decide +kernel))

private def ymCenter : ℤ := 3817571564028457989754834573975590186700086471120338264786438184018403822715631512131671608954181778407829220153598816233489345640902450277831252183347540543721316912619660414994638
def ymM := constM ymCenter
theorem ym_fit : Fits t ymM (Ym) := by
  exact const_fit ((QF (endF false)).mono (constI ymCenter) (by decide +kernel))

private def htopCenter : ℤ := 61066498801523500613896000963248167639671335944574550482557064961691981775666516733957402875652365322544628627495880458449623228889869948206211735473944433937383321288527286615483
def htopM := constM htopCenter
theorem htop_fit : Fits t htopM (-wallU (epX false)) := by
  exact const_fit (((XF true (endF false)).neg).mono (constI htopCenter) (by decide +kernel))

private def qInvCenter : ℤ := 331118876792104891279050756213612194750773080622551984879725964859925084378248517029250848617891741127436332641047604779324731734801787983066733977699212899593810977463365796913688
def qInvM := constM qInvCenter
theorem qInv_fit : Fits t qInvM (q⁻¹) := by
  rw [← one_div]
  exact const_fit ((oneF.div qF (by decide +kernel)).mono (constI qInvCenter) (by decide +kernel))

private def bigACenter : ℤ := 3818396692088888067233357107477548956261673151619884915115931364830727727034659629370456200329212053160761553970253184403070419340609987324820140856414750787467370825938143726771687
def bigAM := constM bigACenter
theorem bigA_fit : Fits t bigAM (A) := by
  exact const_fit ((oneF.sub (oneF.div qF (by decide +kernel))).mono (constI bigACenter) (by decide +kernel))

private def slCenter : ℤ := 2126384318069830807347071006049620624494907451080041065732389514525349421019082046706680294345114212955056770899505939444911952414835266110658227175070292963932855961326121383520877
def slM := constM slCenter
theorem sl_fit : Fits t slM (sl) := by
  exact const_fit ((slF).mono (constI slCenter) (by decide +kernel))

private def srCenter : ℤ := -76778161916027907158020639773224692952957660096760138834290339235499188688553142092481672317293276427237261163902295673992136885275323291045456533045304512750575343258930899969727456
def srM := constM srCenter
theorem sr_fit : Fits t srM (sr) := by
  exact const_fit ((srF).mono (constI srCenter) (by decide +kernel))

private def y0Center : ℤ := -71415007883383921382714868026538080798329677153871022884576143207132487472718004911511742661847433679828562077335051499204242116244104897521397880416989976523531934120731044676291817
def y0M := constM y0Center
theorem y0_fit : Fits t y0M (y0) := by
  exact const_fit ((y0F).mono (constI y0Center) (by decide +kernel))

private def y1Center : ℤ := -71417213383596459579217189696975015984599706788123130089179155782161882434902537685168574829080679834482750125695205183470445531412571309281186043831494012428277235944694801110659778
def y1M := constM y1Center
theorem y1_fit : Fits t y1M (y1) := by
  exact const_fit ((y1F).mono (constI y1Center) (by decide +kernel))

private def y2Center : ℤ := 73027153746486440645781372558171279940968244848134484542023352805522862766130628027777260570459614459552717785569883023458254581570120278684711736936637626146241029893179711425151827
def y2M := constM y2Center
theorem y2_fit : Fits t y2M (y2) := by
  exact const_fit ((y2F).mono (constI y2Center) (by decide +kernel))

private def y3Center : ℤ := 75891448405256484582650065571317054772981363746467505928890364247918055321720744976613726957745716283982366141861196433537852356009837896656014659164457271103527178611089798091702009
def y3M := constM y3Center
theorem y3_fit : Fits t y3M (y3) := by
  exact const_fit ((y3F).mono (constI y3Center) (by decide +kernel))

private def y4Center : ℤ := 1078078600810278009965770934057035357300079237200266033801827964765595770541708613174642436685144631480497293189918365496733433287212606831971285644971961598852684702670789042747571
def y4M := constM y4Center
theorem y4_fit : Fits t y4M (y4) := by
  exact const_fit ((y4F).mono (constI y4Center) (by decide +kernel))

open MidChord.Check (qv qv_fit sq sq_fit two two_fit)
open MidChord.Input (g m g_fits m_fits)

def SM (v : Model) := y0M+v*(y1M+v*(y2M+v*(y3M+v*y4M)))
def NregM (v : Model) :=
  (SM v-g*m*(-two*v)-slM*m*(-two*v)*qv v)*(xpM-v)+(slM-srM)*sq (qv v)
def DregM (v : Model) := sq (qv v)*(xpM-v)

theorem S_fit {u : Model} (ht : |t| ≤ 1) (h : Fits t u x) : Fits t (SM u) (LowChord.Fractions.S x) := by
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

#print axioms const_precision
#print axioms htop_fit
#print axioms Nreg_fit
#print axioms Dreg_fit
end PeakEarly.Cert
