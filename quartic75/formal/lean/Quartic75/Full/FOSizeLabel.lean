import Quartic75.Full.FOSizeLabelBase
import Quartic75.Full.FOTabLabel

namespace Full75.Tab
set_option maxRecDepth 8192

theorem sized : label.Sized := by constructor <;> decide +kernel

theorem bound : Level.LabelBound label.real := sized.bound
theorem valid : label.real.Valid := sized.valid
#print axioms valid
end Full75.Tab

