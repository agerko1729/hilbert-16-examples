import Quartic75.Exterior.PEBatch01Ratio0

/-! # Ratio integral at probe 01 -/

namespace PeakEarly.Cert.P01
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def ratioEnd : ℤ := (134661461807706385148850418115577935796596271722698069108967898348738614294779410005626669096887061911482608762882075621939*2^777)
def ratioSum : ℤ := 0

theorem ratioBound : Verify.Sum (curve .ratio F0 (val a0)) (val ratioEnd) (val ratioSum) := by
  have ht := checkratio0
  have h : Sum (curve .ratio F0 (val a0)) 1 0 Dyadic.S
      (21661481985318866090456360813617841433097164651373566993519371723551728967231450179999800047688590453885868835635965404913860611*2^777) ratioEnd ratioSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P01
