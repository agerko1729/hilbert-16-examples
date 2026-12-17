import Quartic77.Macro.PackBatch
namespace Low77.Packed.Data
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

namespace Case9s

def partition : Tree := (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf
  .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf (.split .leaf (.split .leaf
  .leaf))))))

def x1 := j9.task false partition

def x2 := x1.next false

def x4 := x2.next false

theorem ok4 : score (x4.run j9 false) (601932104612525924722877970619161770913719906017098095512684831211016) 3451764768752219827556366395884087446044843035411242692 := by decide +kernel

def x5 := x2.next true

theorem ok5 : score (x5.run j9 false) (-6429449466004675184291806368819966139388804060313741390798344535435430) 5178207091915565504746816830797877908058608706534251986 := by decide +kernel

theorem ok2 : score (x2.run j9 false) (-5827517361392149259568928398200804368475084154296643295285659704224414) 8629971860667785332303183226681965354103451741945494678 :=
  Job.fit (a:=j9) (b:=x2) (v:=false) (by decide +kernel) ok4 ok5 (by decide +kernel)

def x3 := x1.next true

def x6 := x3.next false

theorem ok6 : score (x6.run j9 false) (-13502388307566297132382722030266529532717226882190728256630037832805524) 6905709409630580271475275218330671358389416360831045704 := by decide +kernel

def x7 := x3.next true

def x14 := x7.next false

theorem ok14 : score (x14.run j9 false) (-9429717064862909662044347462124649096328723184164045547500669830244480) 3503232290380829057635665571026138081245313792129659372 := by decide +kernel

def x15 := x7.next true

theorem ok15 : score (x15.run j9 false) (-11802844435377434471994071565581346186136159757476991823615277845921914) 22166296056375829002263988593890689107828030637964873056 := by decide +kernel

theorem ok7 : score (x7.run j9 false) (-21232561500240344134038419027705995282464882941641037371115947676166394) 25669528346756658059899654164916827189073344430094532428 :=
  Job.fit (a:=j9) (b:=x7) (v:=false) (by decide +kernel) ok14 ok15 (by decide +kernel)

theorem ok3 : score (x3.run j9 false) (-34734949807806641266421141057972524815182109823831765627745985508971918) 32575237756387238331374929383247498547462760790925578132 :=
  Job.fit (a:=j9) (b:=x3) (v:=false) (by decide +kernel) ok6 ok7 (by decide +kernel)

theorem ok1 : score (x1.run j9 false) (j9.value false) (tol false) :=
  Job.fit (a:=j9) (b:=x1) (v:=false) (by decide +kernel) ok2 ok3 (by decide +kernel)

end Case9s

theorem mid9s : j9.done false := ⟨Case9s.partition, Case9s.ok1⟩

end Low77.Packed.Data
