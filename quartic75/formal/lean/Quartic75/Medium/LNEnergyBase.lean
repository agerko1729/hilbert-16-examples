import Quartic75.Flow.LMEnergyBase

namespace Mid75.Geom
export Cap75.Geom (vi vj sl zi li zij lij pc qc cc ec uU uW nu_eq npos nc vi_size vj_size plus minus prod sq divide n2 shift_size conics zi_true zi_false z11 l11 zi_size li_size l1_size zij_size lij_size)
end Mid75.Geom

namespace Mid75.Geom
open Quartic75

theorem rotate {x y : ℝ} (hx : |x| ≤ 12/1000) (hy : |y| ≤ 26/100) :
    |Aux.U x y| ≤ 11/100 ∧ |Aux.W x y| ≤ 25/100 :=
  ⟨(minus (prod cc hx) (prod ec hy)).trans (by norm_num),
    (plus (prod ec hx) (prod cc hy)).trans (by norm_num)⟩
end Mid75.Geom
