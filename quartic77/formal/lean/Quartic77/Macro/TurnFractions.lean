import Quartic77.Macro.TurnBoxes

/- Adapted from Quartic75.Low.LOWallBox and LOWall. -/

/-! # Dyadic enclosures for the coefficients of the wall primitive -/
namespace Low77.Fractions.High
open Low77.Fine
open Dyadic (Box)
set_option autoImplicit false
set_option maxRecDepth 8192

def Z0I := QI (numI 0)
theorem Z0F : Fit Z0I Z0 := QF (by simpa only [Int.cast_zero] using numF 0)
def rootI := intI (95899844977789148270926598892888678904500900924314570480063790030963764372015231234) (95899844977789148270926598892888678904500900924314570480063790030963764372015231240) (10^83)
theorem rootF : Fit rootI root := Z0F.sqrt rootI (by decide +kernel)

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

def slI := intI (549156009006657519752486211520090154471679172322470907497999226325611394007189) (549156009006657519752486211520090154471679172322470907497999226325611394007195) (10^78)
theorem slF : Fit slI sl := by
  have h := ((NF (EF false)).div ((aF.mul ((EF true).sub (EF false))).mul (QF (EF false)).sq) (by decide +kernel))
  exact h.mono slI (by decide +kernel)

def srI := intI (-66056690694466838320201454571236876300833569404095874773141029825915444368706706) (-66056690694466838320201454571236876300833569404095874773141029825915444368706700) (10^78)
theorem srF : Fit srI sr := by
  have h := (((NF (EF true))).neg.div ((aF.mul ((EF true).sub (EF false))).mul (QF (EF true)).sq) (by decide +kernel))
  exact h.mono srI (by decide +kernel)

def clI := (aI.mul ((slI.mul (EI true)).add (srI.mul (EI false))))
theorem clF : Fit clI cl :=
  (aF.mul ((slF.mul (EF true)).add (srF.mul (EF false))))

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

def d0I := (subI (divI y0I Z0I) (Z0I.mul y4I))
theorem d0F : Fit d0I d0 :=
  ((y0F.div Z0F (by decide +kernel)).sub (Z0F.mul y4F))

def d2I := (y2I.add (((numI 2).mul Z0I).mul y4I))
theorem d2F : Fit d2I d2 :=
  (y2F.add ((twoF.mul Z0F).mul y4F))

def l0I := intI (-94118013404547952731030875676779699398148343055850525177233798688299234783) (-94118013404547952731030875676779699398148343055850525177233798688299234777) (10^74)
theorem l0F : Fit l0I l0 := by
  have h := ((d0F.add d2F).div twoF (by decide +kernel))
  exact h.mono l0I (by decide +kernel)

def l1I := intI (108177461854079695605545653557652712989776834081432006444882549811840000492537) (108177461854079695605545653557652712989776834081432006444882549811840000492543) (10^74)
theorem l1F : Fit l1I l1 := by
  have h := (((y1F.add (Z0F.mul y3F)).div twoF (by decide +kernel)).add (mF.mul gF))
  exact h.mono l1I (by decide +kernel)

def l2I := intI (3292029291615713580110138518297746023669880319524185403122002150905497105203) (3292029291615713580110138518297746023669880319524185403122002150905497105209) (10^74)
theorem l2F : Fit l2I l2 := by
  have h := (y3F.div twoF (by decide +kernel))
  exact h.mono l2I (by decide +kernel)

def l3I := intI (-3330015982248231557300403758232541155175728932577144268102475586787199426891) (-3330015982248231557300403758232541155175728932577144268102475586787199426885) (10^74)
theorem l3F : Fit l3I l3 := by
  have h := ((d0F.sub d2F).div ((twoF.mul twoF).mul rootF) (by decide +kernel))
  exact h.mono l3I (by decide +kernel)

end Low77.Fractions.High
