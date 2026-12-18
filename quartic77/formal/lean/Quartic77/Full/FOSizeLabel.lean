import Quartic77.Full.FOSizeLabelBase
import Quartic77.Full.FOTabLabel

namespace Full77.Tab
set_option maxRecDepth 8192

theorem sized : label.Sized := by constructor <;> decide +kernel

theorem bound : Level.LabelBound label.real := sized.bound
theorem valid : label.real.Valid := sized.valid
#print axioms valid
end Full77.Tab
