import Quartic75.Deep.DPData
import Quartic75.Late.LLPanelPoint
import Quartic75.Late.LLWallPanel

/-! # Common polynomial residuals and ordered panel sums for both chord lengths -/
namespace DeepChord
export MidChord (X X_left X_right X_der)
export WideChord (d X_mem)
export LateChord (jtol jtol_nn parts both both_eq ArcPanel ASum wr wr_eq WallPanel)
end DeepChord
