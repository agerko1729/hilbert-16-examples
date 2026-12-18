import Quartic77.Early.Variation
import Quartic77.Early.Markers
import Quartic77.Early.Results00
import Quartic77.Early.Results01
import Quartic77.Early.Results10
import Quartic77.Early.Results11
import Quartic77.Early.Results20
import Quartic77.Early.Results21

/-! # Three certified lower peak windows for the rational field -/
namespace Early77.Cert
set_option autoImplicit false

theorem margins : Margins := by
  have hj := P00.jumpOK P00.left
  have ht := P00.topOK P00.left
  constructor
  · exact P00.endpoint hj ht (P00.lowOK P00.left) (P00.baseOK P00.left)
      (P00.patchOK P00.left) (P00.wallOK P00.left) (P00.ratioOK P00.left)
  · exact P01.endpoint hj ht (P01.lowOK P01.left) (P01.baseOK P01.left)
      (P01.patchOK P01.left) (P01.wallOK P01.left) (P01.ratioOK P01.left)
  · exact P10.endpoint hj ht (P10.lowOK P10.left) (P10.baseOK P10.left)
      (P10.patchOK P10.left) (P10.wallOK P10.left)
  · exact P11.endpoint hj ht (P11.lowOK P11.left) (P11.baseOK P11.left)
      (P11.patchOK P11.left) (P11.wallOK P11.left)
  · exact P20.endpoint hj ht (P20.lowOK P20.left) (P20.baseOK P20.left)
      (P20.patchOK P20.left) (P20.wallOK P20.left)
  · exact P21.endpoint hj ht (P21.lowOK P21.left) (P21.baseOK P21.left)
      (P21.patchOK P21.left) (P21.wallOK P21.left)

end Early77.Cert

namespace Peak77

noncomputable def early : WindowData false 3 := Early77.Cert.margins.data

theorem early_lo (i : Fin 3) : 1/10 < early.lo i := Early77.Cert.margins.lo i

end Peak77
