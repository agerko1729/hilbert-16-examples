import Quartic75.Exterior.PKProbeHeight
import Quartic75.Exterior.PKProbeData

/-! # Launch heights and widths of all seven peak windows -/
namespace PKChord.Cert
open MidChord.Poly.Model (val)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace P00
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch true ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83725106)) (v:=(-5035400820)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P00

namespace P01
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch true ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83725106)) (v:=(-5035400820)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P01

namespace Pair0
theorem order : ell P00.b0 < ell P01.b0 := ell_order P00.ht (by decide +kernel)
theorem width : ell P01.b0 - ell P00.b0 ≤ 4/10^52 :=
  ell_narrow P00.ht P01.ht (by decide +kernel) (by decide +kernel)
end Pair0

namespace P10
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83723930)) (v:=(-5037487423)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P10

namespace P11
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83723930)) (v:=(-5037487423)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P11

namespace Pair1
theorem order : ell P10.b0 < ell P11.b0 := ell_order P10.ht (by decide +kernel)
theorem width : ell P11.b0 - ell P10.b0 ≤ 4/10^52 :=
  ell_narrow P10.ht P11.ht (by decide +kernel) (by decide +kernel)
end Pair1

namespace P20
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83280720)) (v:=(-6585111588)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P20

namespace P21
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83280720)) (v:=(-6585111588)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P21

namespace Pair2
theorem order : ell P20.b0 < ell P21.b0 := ell_order P20.ht (by decide +kernel)
theorem width : ell P21.b0 - ell P20.b0 ≤ 4/10^52 :=
  ell_narrow P20.ht P21.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P21.b0 < ell P10.b0 := ell_order P21.ht (by decide +kernel)
end Pair2

namespace P30
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83164755)) (v:=(-10041230151)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P30

namespace P31
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83164755)) (v:=(-10041230151)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P31

namespace Pair3
theorem order : ell P30.b0 < ell P31.b0 := ell_order P30.ht (by decide +kernel)
theorem width : ell P31.b0 - ell P30.b0 ≤ 4/10^52 :=
  ell_narrow P30.ht P31.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P31.b0 < ell P20.b0 := ell_order P31.ht (by decide +kernel)
end Pair3

namespace P40
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83160979)) (v:=(-17440222680)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P40

namespace P41
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83160979)) (v:=(-17440222680)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P41

namespace Pair4
theorem order : ell P40.b0 < ell P41.b0 := ell_order P40.ht (by decide +kernel)
theorem width : ell P41.b0 - ell P40.b0 ≤ 4/10^58 :=
  ell_narrow P40.ht P41.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P41.b0 < ell P30.b0 := ell_order P41.ht (by decide +kernel)
end Pair4

namespace P50
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83160977)) (v:=(-34087252827)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P50

namespace P51
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83160977)) (v:=(-34087252827)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P51

namespace Pair5
theorem order : ell P50.b0 < ell P51.b0 := ell_order P50.ht (by decide +kernel)
theorem width : ell P51.b0 - ell P50.b0 ≤ 4/10^65 :=
  ell_narrow P50.ht P51.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P51.b0 < ell P40.b0 := ell_order P51.ht (by decide +kernel)
end Pair5

namespace P60
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83160977)) (v:=(-79861108188)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P60

namespace P61
theorem mem : h (ell b0) ∈ Peak75.Scalar.launch false ∧ h (ell b0) < 15/100 :=
  mem_of_fit (heightFit (u:=(-83160977)) (v:=(-79861108188)) ht (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
end P61

namespace Pair6
theorem order : ell P60.b0 < ell P61.b0 := ell_order P60.ht (by decide +kernel)
theorem width : ell P61.b0 - ell P60.b0 ≤ 4/10^84 :=
  ell_narrow P60.ht P61.ht (by decide +kernel) (by decide +kernel)
theorem prev : ell P61.b0 < ell P50.b0 := ell_order P61.ht (by decide +kernel)
end Pair6

#print axioms P61.mem
end PKChord.Cert
