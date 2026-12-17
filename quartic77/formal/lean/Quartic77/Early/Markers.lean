import Quartic77.Early.Score
import Quartic77.Early.Totals

/-! # Endpoint signs from the totals of the six panel calculations -/
namespace Early77.Cert
open MidChord.Poly.Model (val)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false

namespace P00

private theorem signCheck : signOK false true l0 ratioFinal
    P00.jumpTotal lowTotal baseTotal patchTotal P00.topTotal wallTotal := by decide +kernel

theorem endpoint
    (hj : Verify.Sum Verify.jumpC (val P00.jumpFinal) (val P00.jumpTotal))
    (ht : Verify.Sum Verify.topC (val P00.topFinal) (val P00.topTotal))
    (hu : Verify.Sum (Verify.lowC F0 (val a0)) (val lowFinal) (val lowTotal))
    (hb : Verify.Sum (Verify.baseC F0) (val baseFinal) (val baseTotal))
    (hp : Verify.Sum (Verify.patchC F0) (val patchFinal) (val patchTotal))
    (hc : Verify.Sum (Verify.wallC F0) (val wallFinal) (val wallTotal))
    (hr : Verify.Sum (Verify.ratioC F0) (val ratioFinal) (val ratioTotal)) :
    test F0 < -1/10^42 := by
  have hm := check_turn left (show turnOK l0 lowFinal by decide +kernel)
  have he := score_near left signCheck
  have hv : Verify.Ratio F0 (val ratioFinal)⁻¹ :=
    Or.inl ⟨he.1,_,_,hr,he.2,rfl⟩
  exact Verify.score_margin (pos:=false) (Verify.score_error win turn hv hj hu hb hp ht hc hm)
    (score_sign left signCheck)

end P00

namespace P01

private theorem signCheck : signOK true true l0 ratioFinal
    P00.jumpTotal lowTotal baseTotal patchTotal P00.topTotal wallTotal := by decide +kernel

theorem endpoint
    (hj : Verify.Sum Verify.jumpC (val P00.jumpFinal) (val P00.jumpTotal))
    (ht : Verify.Sum Verify.topC (val P00.topFinal) (val P00.topTotal))
    (hu : Verify.Sum (Verify.lowC F0 (val a0)) (val lowFinal) (val lowTotal))
    (hb : Verify.Sum (Verify.baseC F0) (val baseFinal) (val baseTotal))
    (hp : Verify.Sum (Verify.patchC F0) (val patchFinal) (val patchTotal))
    (hc : Verify.Sum (Verify.wallC F0) (val wallFinal) (val wallTotal))
    (hr : Verify.Sum (Verify.ratioC F0) (val ratioFinal) (val ratioTotal)) :
    1/10^42 < test F0 := by
  have hm := check_turn left (show turnOK l0 lowFinal by decide +kernel)
  have he := score_near left signCheck
  have hv : Verify.Ratio F0 (val ratioFinal)⁻¹ :=
    Or.inl ⟨he.1,_,_,hr,he.2,rfl⟩
  exact Verify.score_margin (pos:=true) (Verify.score_error win turn hv hj hu hb hp ht hc hm)
    (score_sign left signCheck)

end P01

namespace P10

private theorem signCheck : signOK true false l0 0
    P00.jumpTotal lowTotal baseTotal patchTotal P00.topTotal wallTotal := by decide +kernel

theorem endpoint
    (hj : Verify.Sum Verify.jumpC (val P00.jumpFinal) (val P00.jumpTotal))
    (ht : Verify.Sum Verify.topC (val P00.topFinal) (val P00.topTotal))
    (hu : Verify.Sum (Verify.lowC F0 (val a0)) (val lowFinal) (val lowTotal))
    (hb : Verify.Sum (Verify.baseC F0) (val baseFinal) (val baseTotal))
    (hp : Verify.Sum (Verify.patchC F0) (val patchFinal) (val patchTotal))
    (hc : Verify.Sum (Verify.wallC F0) (val wallFinal) (val wallTotal)) :
    1/10^42 < test F0 := by
  have hm := check_turn left (show turnOK l0 lowFinal by decide +kernel)
  have hv : Verify.Ratio F0 0 := Or.inr ⟨score_far left signCheck,rfl⟩
  exact Verify.score_margin (pos:=true) (Verify.score_error win turn hv hj hu hb hp ht hc hm)
    (score_sign left signCheck)

end P10

namespace P11

private theorem signCheck : signOK false false l0 0
    P00.jumpTotal lowTotal baseTotal patchTotal P00.topTotal wallTotal := by decide +kernel

theorem endpoint
    (hj : Verify.Sum Verify.jumpC (val P00.jumpFinal) (val P00.jumpTotal))
    (ht : Verify.Sum Verify.topC (val P00.topFinal) (val P00.topTotal))
    (hu : Verify.Sum (Verify.lowC F0 (val a0)) (val lowFinal) (val lowTotal))
    (hb : Verify.Sum (Verify.baseC F0) (val baseFinal) (val baseTotal))
    (hp : Verify.Sum (Verify.patchC F0) (val patchFinal) (val patchTotal))
    (hc : Verify.Sum (Verify.wallC F0) (val wallFinal) (val wallTotal)) :
    test F0 < -1/10^42 := by
  have hm := check_turn left (show turnOK l0 lowFinal by decide +kernel)
  have hv : Verify.Ratio F0 0 := Or.inr ⟨score_far left signCheck,rfl⟩
  exact Verify.score_margin (pos:=false) (Verify.score_error win turn hv hj hu hb hp ht hc hm)
    (score_sign left signCheck)

end P11

namespace P20

private theorem signCheck : signOK false false l0 0
    P00.jumpTotal lowTotal baseTotal patchTotal P00.topTotal wallTotal := by decide +kernel

theorem endpoint
    (hj : Verify.Sum Verify.jumpC (val P00.jumpFinal) (val P00.jumpTotal))
    (ht : Verify.Sum Verify.topC (val P00.topFinal) (val P00.topTotal))
    (hu : Verify.Sum (Verify.lowC F0 (val a0)) (val lowFinal) (val lowTotal))
    (hb : Verify.Sum (Verify.baseC F0) (val baseFinal) (val baseTotal))
    (hp : Verify.Sum (Verify.patchC F0) (val patchFinal) (val patchTotal))
    (hc : Verify.Sum (Verify.wallC F0) (val wallFinal) (val wallTotal)) :
    test F0 < -1/10^42 := by
  have hm := check_turn left (show turnOK l0 lowFinal by decide +kernel)
  have hv : Verify.Ratio F0 0 := Or.inr ⟨score_far left signCheck,rfl⟩
  exact Verify.score_margin (pos:=false) (Verify.score_error win turn hv hj hu hb hp ht hc hm)
    (score_sign left signCheck)

end P20

namespace P21

private theorem signCheck : signOK true false l0 0
    P00.jumpTotal lowTotal baseTotal patchTotal P00.topTotal wallTotal := by decide +kernel

theorem endpoint
    (hj : Verify.Sum Verify.jumpC (val P00.jumpFinal) (val P00.jumpTotal))
    (ht : Verify.Sum Verify.topC (val P00.topFinal) (val P00.topTotal))
    (hu : Verify.Sum (Verify.lowC F0 (val a0)) (val lowFinal) (val lowTotal))
    (hb : Verify.Sum (Verify.baseC F0) (val baseFinal) (val baseTotal))
    (hp : Verify.Sum (Verify.patchC F0) (val patchFinal) (val patchTotal))
    (hc : Verify.Sum (Verify.wallC F0) (val wallFinal) (val wallTotal)) :
    1/10^42 < test F0 := by
  have hm := check_turn left (show turnOK l0 lowFinal by decide +kernel)
  have hv : Verify.Ratio F0 0 := Or.inr ⟨score_far left signCheck,rfl⟩
  exact Verify.score_margin (pos:=true) (Verify.score_error win turn hv hj hu hb hp ht hc hm)
    (score_sign left signCheck)

end P21

end Early77.Cert
