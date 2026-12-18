import Quartic77.Macro.PackBatch
namespace Low77.Packed.Data
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

namespace Case10s

def partition : Tree := (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
  (.split .leaf (.split .leaf .leaf)))))

def x1 := j10.task false partition

def x2 := x1.next false

theorem ok2 : score (x2.run j10 false) (-1511247296271062223313511759073019549923474807122587739556076164071722) 6943494011353870142712253422752702172641843407898237568 := by decide +kernel

def x3 := x1.next true

def x6 := x3.next false

theorem ok6 : score (x6.run j10 false) (-6410340595666552377516518108972513748330047166355280926310421627468018) 3864370316866180223840126171299548742121977365054452556 := by decide +kernel

def x7 := x3.next true

theorem ok7 : score (x7.run j10 false) (-10741400563691458671884712748870452722691602777436549249120973350042458) 26804362667918068883139903251050789661775226642275612592 := by decide +kernel

theorem ok3 : score (x3.run j10 false) (-17151741159358011049401230857842966471021649943791830175431394977510476) 30668732984784249106980029422350338403897204007330065148 :=
  Job.fit (a:=j10) (b:=x3) (v:=false) (by decide +kernel) ok6 ok7 (by decide +kernel)

theorem ok1 : score (x1.run j10 false) (j10.value false) (tol false) :=
  Job.fit (a:=j10) (b:=x1) (v:=false) (by decide +kernel) ok2 ok3 (by decide +kernel)

end Case10s

theorem mid10s : j10.done false := ⟨Case10s.partition, Case10s.ok1⟩

end Low77.Packed.Data
