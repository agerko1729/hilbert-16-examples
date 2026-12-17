import Quartic77.Upper.Chord.Bridge
import Quartic77.Upper.Chord.Errors

namespace Quartic77.Chord.Exact
open Center77.Nominal Set
set_option maxRecDepth 65536
set_option exponentiation.threshold 512
set_option maxHeartbeats 0

theorem segment0 : Segment true true 330 600 310 10000000 (10^89) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact Proposal.inner_residual.trans (by norm_num)

theorem segment1 : Segment true false 600 10000 456 1000000 (10^92) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual1000000

theorem segment2 : Segment true false 10000 100000 9200 100000 (10^117) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual100000

theorem segment3 : Segment true false 100000 1000000 92000 10000 (10^135) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual10000

theorem segment4 : Segment true false 1000000 10000000 920000 1000 (10^153) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual1000

theorem segment5 : Segment true false 10000000 100000000 9200000 100 (10^171) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual100

theorem segment6 : Segment true false 100000000 1000000000 92000000 10 (10^190) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual10

theorem segment7 : Segment true false 1000000000 5000000000 930000000 2 (10^208) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact residual2

theorem segment8 : Segment true false 5000000000 8000000000 4650000000 1 (10^216) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact Proposal.outer_residual.trans (by norm_num)

theorem segment9 : Segment false false 9100000000 9900000000 8554000000 1 (10^216) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide +kernel,?_⟩
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [rad,threshold]
  · norm_num [threshold]
  · exact Proposal.outer_residual.trans (by norm_num)

theorem gap_sign {t : ℝ} (hl : threshold 330 ≤ t) (hr : t ≤ threshold 8000000000) :
    deriv test (t^2) ≤ 0 := by
  rcases le_total t (threshold 600) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment0.cert hl hu
  rcases le_total t (threshold 10000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment1.cert hl hu
  rcases le_total t (threshold 100000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment2.cert hl hu
  rcases le_total t (threshold 1000000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment3.cert hl hu
  rcases le_total t (threshold 10000000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment4.cert hl hu
  rcases le_total t (threshold 100000000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment5.cert hl hu
  rcases le_total t (threshold 1000000000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment6.cert hl hu
  rcases le_total t (threshold 5000000000) with hu|hl
  · simpa [Tangency.IntPoly.direction] using segment7.cert hl hu
  simpa [Tangency.IntPoly.direction] using segment8.cert hl hr

theorem after_sign {t : ℝ} (hl : threshold 9100000000 ≤ t) (hr : t ≤ threshold 9900000000) :
    0 ≤ deriv test (t^2) := by
  simpa [Tangency.IntPoly.direction] using segment9.cert hl hr

end Quartic77.Chord.Exact
