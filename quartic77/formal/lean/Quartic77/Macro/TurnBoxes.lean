import Quartic77.Exterior.WallBoxes
import Quartic77.Macro.TurnRange

/-! # Higher precision boxes for the small regular integrals -/
namespace Low77.Fine
open Quartic77.Fixed
open _root_.Dyadic (Box)
export Low77.Bounds (Fit intI intF numI numF subI divI sqI powI oneF twoF threeF fiveF mI mF)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def pI := intI (101321680158978307199320136273500949525491189336609333171463067024282503799290998010889) (101321680158978307199320136273500949525491189336609333171463067024282503799290998010891) (10^86)
theorem pF : Fit pI (Data.p:ℝ) := by
  have hl : (101321680158978307199320136273500949525491189336609333171463067024282503799290998010889)/(10^86) ≤ Data.p := by decide +kernel
  have hr : Data.p ≤ (101321680158978307199320136273500949525491189336609333171463067024282503799290998010891)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def qI := intI (1049153029452840559693817592035991228568759983383016307286427044178921145301177002916418) (1049153029452840559693817592035991228568759983383016307286427044178921145301177002916420) (10^86)
theorem qF : Fit qI (Data.q:ℝ) := by
  have hl : (1049153029452840559693817592035991228568759983383016307286427044178921145301177002916418)/(10^86) ≤ Data.q := by decide +kernel
  have hr : Data.q ≤ (1049153029452840559693817592035991228568759983383016307286427044178921145301177002916420)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def cI := intI (93631350535718594139502375114531261553013741461695407564244601379980198609025992494431) (93631350535718594139502375114531261553013741461695407564244601379980198609025992494433) (10^86)
theorem cF : Fit cI (Data.c:ℝ) := by
  have hl : (93631350535718594139502375114531261553013741461695407564244601379980198609025992494431)/(10^86) ≤ Data.c := by decide +kernel
  have hr : Data.c ≤ (93631350535718594139502375114531261553013741461695407564244601379980198609025992494433)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def eI := intI (35116523131673917672603518827641747436780986303155255651838889746327343962287995151645) (35116523131673917672603518827641747436780986303155255651838889746327343962287995151647) (10^86)
theorem eF : Fit eI (Data.e:ℝ) := by
  have hl : (35116523131673917672603518827641747436780986303155255651838889746327343962287995151645)/(10^86) ≤ Data.e := by decide +kernel
  have hr : Data.e ≤ (35116523131673917672603518827641747436780986303155255651838889746327343962287995151647)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def dI := intI (28341131474166825786605723471540758563007088876640643852693888060125962009274003923045) (28341131474166825786605723471540758563007088876640643852693888060125962009274003923047) (10^86)
theorem dF : Fit dI (Data.d:ℝ) := by
  have hl : (28341131474166825786605723471540758563007088876640643852693888060125962009274003923045)/(10^86) ≤ Data.d := by decide +kernel
  have hr : Data.d ≤ (28341131474166825786605723471540758563007088876640643852693888060125962009274003923047)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def gI := intI (38809647770959672743174701439045152417316672239267141263666544539850254595295171404846) (38809647770959672743174701439045152417316672239267141263666544539850254595295171404848) (10^86)
theorem gF : Fit gI (Data.g:ℝ) := by
  have hl : (38809647770959672743174701439045152417316672239267141263666544539850254595295171404846)/(10^86) ≤ Data.g := by decide +kernel
  have hr : Data.g ≤ (38809647770959672743174701439045152417316672239267141263666544539850254595295171404848)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a0I := intI (46406286931053942198209301103554033707967540971218532340110241971892428192082662043095) (46406286931053942198209301103554033707967540971218532340110241971892428192082662043097) (10^86)
theorem a0F : Fit a0I (Data.a0:ℝ) := by
  have hl : (46406286931053942198209301103554033707967540971218532340110241971892428192082662043095)/(10^86) ≤ Data.a0 := by decide +kernel
  have hr : Data.a0 ≤ (46406286931053942198209301103554033707967540971218532340110241971892428192082662043097)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a1I := intI (430923011761358520081232901793204645749730189649845815621850550732734029997892464569844) (430923011761358520081232901793204645749730189649845815621850550732734029997892464569846) (10^86)
theorem a1F : Fit a1I (Data.a1:ℝ) := by
  have hl : (430923011761358520081232901793204645749730189649845815621850550732734029997892464569844)/(10^86) ≤ Data.a1 := by decide +kernel
  have hr : Data.a1 ≤ (430923011761358520081232901793204645749730189649845815621850550732734029997892464569846)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a2I := intI (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (100000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (10^86)
theorem a2F : Fit a2I (Data.a2:ℝ) := by
  have hl : (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999)/(10^86) ≤ Data.a2 := by decide +kernel
  have hr : Data.a2 ≤ (100000000000000000000000000000000000000000000000000000000000000000000000000000000000001)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a3I := intI (1132276415430662800077752050904206073996583808852023135743892497763448493409442030574) (1132276415430662800077752050904206073996583808852023135743892497763448493409442030576) (10^86)
theorem a3F : Fit a3I (Data.a3:ℝ) := by
  have hl : (1132276415430662800077752050904206073996583808852023135743892497763448493409442030574)/(10^86) ≤ Data.a3 := by decide +kernel
  have hr : Data.a3 ≤ (1132276415430662800077752050904206073996583808852023135743892497763448493409442030576)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a4I := intI (-2495921868828362220502639234999819962894408784483149363775398953645684458225773456408) (-2495921868828362220502639234999819962894408784483149363775398953645684458225773456406) (10^86)
theorem a4F : Fit a4I (Data.a4:ℝ) := by
  have hl : (-2495921868828362220502639234999819962894408784483149363775398953645684458225773456408)/(10^86) ≤ Data.a4 := by decide +kernel
  have hr : Data.a4 ≤ (-2495921868828362220502639234999819962894408784483149363775398953645684458225773456406)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a5I := intI (1375206524266625788326326710628774295376257750540404022857269344819335447995936968477) (1375206524266625788326326710628774295376257750540404022857269344819335447995936968479) (10^86)
theorem a5F : Fit a5I (Data.a5:ℝ) := by
  have hl : (1375206524266625788326326710628774295376257750540404022857269344819335447995936968477)/(10^86) ≤ Data.a5 := by decide +kernel
  have hr : Data.a5 ≤ (1375206524266625788326326710628774295376257750540404022857269344819335447995936968479)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t0I := intI (-42938460504819700316664028273312419509719900642450500044032790167569250957503593152249) (-42938460504819700316664028273312419509719900642450500044032790167569250957503593152247) (10^86)
theorem t0F : Fit t0I (Data.t0:ℝ) := by
  have hl : (-42938460504819700316664028273312419509719900642450500044032790167569250957503593152249)/(10^86) ≤ Data.t0 := le_trans (by decide +kernel) Quartic77.Concrete.t0_lower
  have hr : Data.t0 ≤ (-42938460504819700316664028273312419509719900642450500044032790167569250957503593152247)/(10^86) := le_trans Quartic77.Concrete.t0_upper (by decide +kernel)
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t1I := intI (209237327036777126034833077825110829862824548042787709669497480234837657512648244923564) (209237327036777126034833077825110829862824548042787709669497480234837657512648244923566) (10^86)
theorem t1F : Fit t1I (Data.t1:ℝ) := by
  have hl : (209237327036777126034833077825110829862824548042787709669497480234837657512648244923564)/(10^86) ≤ Data.t1 := by decide +kernel
  have hr : Data.t1 ≤ (209237327036777126034833077825110829862824548042787709669497480234837657512648244923566)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t3I := intI (-142038301837597372398921924064446149973876798687806963312572433390434366098966752596627) (-142038301837597372398921924064446149973876798687806963312572433390434366098966752596625) (10^86)
theorem t3F : Fit t3I (Data.t3:ℝ) := by
  have hl : (-142038301837597372398921924064446149973876798687806963312572433390434366098966752596627)/(10^86) ≤ Data.t3 := by decide +kernel
  have hr : Data.t3 ≤ (-142038301837597372398921924064446149973876798687806963312572433390434366098966752596625)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t5I := intI (-28395770514096930239734172239433714909475324754981483328784540253321873623070912657012) (-28395770514096930239734172239433714909475324754981483328784540253321873623070912657010) (10^86)
theorem t5F : Fit t5I (Data.t5:ℝ) := by
  have hl : (-28395770514096930239734172239433714909475324754981483328784540253321873623070912657012)/(10^86) ≤ Data.t5 := by decide +kernel
  have hr : Data.t5 ≤ (-28395770514096930239734172239433714909475324754981483328784540253321873623070912657010)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def xmI := intI (-12338730984752449915806174134930819767399154939731947452853487199114310283781360631297) (-12338730984752449915806174134930819767399154939731947452853487199114310283781360631295) (10^86)
theorem xmF : Fit xmI (Quartic77.Input.xm:ℝ) := by
  have hl : (-12338730984752449915806174134930819767399154939731947452853487199114310283781360631297)/(10^86) ≤ Quartic77.Input.xm := by decide +kernel
  have hr : Quartic77.Input.xm ≤ (-12338730984752449915806174134930819767399154939731947452853487199114310283781360631295)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def xpI := intI (93294074231646325339256774501098732206865814590142728514704642168711773391300569434817) (93294074231646325339256774501098732206865814590142728514704642168711773391300569434819) (10^86)
theorem xpF : Fit xpI (Quartic77.Concrete.xp:ℝ) := by
  have hl : (93294074231646325339256774501098732206865814590142728514704642168711773391300569434817)/(10^86) ≤ Quartic77.Concrete.xp := by decide +kernel
  have hr : Quartic77.Concrete.xp ≤ (93294074231646325339256774501098732206865814590142728514704642168711773391300569434819)/(10^86) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def aI := (pI.mul (sqI cI)).add (qI.mul (sqI eI))
def bI := (((subI qI pI).mul cI).mul eI).mul dI
def k0I := subI (subI (numI 1) (pI.mul (sqI (eI.mul dI)))) (qI.mul (sqI (cI.mul dI)))
def QI (t : Box) := subI (subI (numI 1) (sqI dI)) (sqI t)
def KdI (t : Box) := (numI 2).mul (subI bI (aI.mul t))
def QdI (t : Box) := (numI 2).neg.mul t
def XI (i : Bool) (t : Box) := if i then (cI.mul t).add (eI.mul dI) else subI (eI.mul t) (cI.mul dI)
def EI (j : Bool) := if j then xpI else xmI
theorem EF (j : Bool) : Fit (EI j) (epX j) := by
  cases j
  · exact xmF
  · exact xpF

theorem aF : Fit aI Quartic77.Fixed.Dyadic.Contact.a := (pF.mul cF.sq).add (qF.mul eF.sq)
theorem bF : Fit bI Quartic77.Fixed.Dyadic.Contact.b := (((qF.sub pF).mul cF).mul eF).mul dF
theorem k0F : Fit k0I (K 0) := by
  rw [show K 0 = 1-(Data.p:ℝ)*((Data.e:ℝ)*Data.d)^2-(Data.q:ℝ)*((Data.c:ℝ)*Data.d)^2 by
    unfold K Quartic77.Fixed.Dyadic.Contact.K Chart.K Aux.K Aux.U Aux.W; ring]
  exact (oneF.sub (pF.mul (eF.mul dF).sq)).sub (qF.mul (cF.mul dF).sq)

variable {z : Box} {s : ℝ}
theorem QF (h : Fit z s) : Fit (QI z) (Q s) := by
  rw [Q_eq]
  exact (oneF.sub dF.sq).sub h.sq
theorem KdF (h : Fit z s) : Fit (KdI z) (K' s) := twoF.mul (bF.sub (aF.mul h))
theorem QdF (h : Fit z s) : Fit (QdI z) (Q' s) := twoF.neg.mul h
theorem XF (i : Bool) (h : Fit z s) : Fit (XI i z) (X i s) := by
  cases i
  · rw [show X false s = (Data.e:ℝ)*s-(Data.c:ℝ)*Data.d by
      change _ * s + _ * _ = _; ring]
    exact (eF.mul h).sub (cF.mul dF)
  · rw [show X true s = (Data.c:ℝ)*s+(Data.e:ℝ)*Data.d by
      change _ * s - _ * _ = _; ring]
    exact (cF.mul h).add (eF.mul dF)

def STI (t : Box) := ((t0I.add (t1I.mul t)).add (t3I.mul (powI t 3))).add (t5I.mul (powI t 5))
def STdI (t : Box) := (t1I.add (((numI 3).mul t3I).mul (sqI t))).add
  (((numI 5).mul t5I).mul (powI t 4))
def betaI (v : Box) := divI v ((numI 2).mul (mI.add (numI 1)))
def BI (t : Box) := subI ((XI false t).mul (betaI a2I)) ((XI true t).mul (betaI a5I))
def coreI (t : Box) := (divI (STI t) mI).add ((BI t).mul (sqI (QI t)))
def coredI (t : Box) :=
  ((divI (STdI t) mI).add
    ((subI (eI.mul (betaI a2I)) (cI.mul (betaI a5I))).mul (sqI (QI t)))).add
    ((BI t).mul (((numI 2).mul (QI t)).mul (QdI t)))
variable {t : ℝ}
variable {v : Box}
theorem STF (h : Fit v t) : Fit (STI v) (Aux.T t) :=
  ((t0F.add (t1F.mul h)).add (t3F.mul (h.pow 3))).add (t5F.mul (h.pow 5))
theorem STdF (h : Fit v t) : Fit (STdI v) (T' t) :=
  (t1F.add ((threeF.mul t3F).mul h.sq)).add ((fiveF.mul t5F).mul (h.pow 4))

theorem mb : 0 < mI.lo := by decide +kernel
theorem betaf : Fit (betaI a2I) (beta false) :=
  a2F.div (twoF.mul (mF.add oneF)) (by decide +kernel)
theorem betat : Fit (betaI a5I) (beta true) :=
  a5F.div (twoF.mul (mF.add oneF)) (by decide +kernel)

theorem coreF (h : Fit v t) : Fit (coreI v) (core t) :=
  ((STF h).div mF mb).add ((((XF false h).mul betaf).sub ((XF true h).mul betat)).mul (QF h).sq)
theorem coredF (h : Fit v t) : Fit (coredI v) (core' t) :=
  (((STdF h).div mF mb).add (((eF.mul betaf).sub (cF.mul betat)).mul (QF h).sq)).add
    ((((XF false h).mul betaf).sub ((XF true h).mul betat)).mul ((twoF.mul (QF h)).mul (QdF h)))

def KI (v : Box) := (aI.mul (subI v xmI)).mul (subI xpI v)
theorem KF (h : Fit v t) : Fit (KI v) (K t) := by
  rw [K_split]
  exact (aF.mul (h.sub xmF)).mul (xpF.sub h)
end Low77.Fine
