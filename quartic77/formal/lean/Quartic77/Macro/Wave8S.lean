import Quartic77.Macro.PackBatch
namespace Low77.Packed.Data
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

namespace Case8s

def partition : Tree := (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split
  (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf
  .leaf) (.split .leaf (.split .leaf (.split .leaf .leaf)))))))

def x1 := j8.task false partition

def x2 := x1.next false

def x4 := x2.next false

theorem ok4 : score (x4.run j8 false) (-1209500982348133710332999337202410397652971522660807801830420721916518) 3452339392620100135639608605783870604513029983348337492 := by decide +kernel

def x5 := x2.next true

theorem ok5 : score (x5.run j8 false) (-15312357188479426072679072186425529881205463439029159007310044339442240) 6905578670850323384549011582399203901362195617240507072 := by decide +kernel

theorem ok2 : score (x2.run j8 false) (-16521858170827559783012071523627940278858434961689966809140465061358758) 10357918063470423520188620188183074505875225600588844564 :=
  Job.fit (a:=j8) (b:=x2) (v:=false) (by decide +kernel) ok4 ok5 (by decide +kernel)

def x3 := x1.next true

def x6 := x3.next false

theorem ok6 : score (x6.run j8 false) (-29614371785727138036745274157560109696853289419385247218675386621904442) 6908778408161637987345724309297896427998500612555107312 := by decide +kernel

def x7 := x3.next true

def x14 := x7.next false

theorem ok14 : score (x14.run j8 false) (-20284644207045887554934489156996236381284963016094683645352051243973052) 5182039945448264402981573854885624954874519526752198762 := by decide +kernel

def x15 := x7.next true

def x30 := x15.next false

theorem ok30 : score (x30.run j8 false) (-11539503885401999433285602196821269089453547097775879967798714953353624) 3470610196379180028905230549523059703396704719282544500 := by decide +kernel

def x31 := x15.next true

theorem ok31 : score (x31.run j8 false) (-13114269225527779062703889133134472242497283162303309225785819796724898) 23487540726433713413304901343645536001225779537194100680 := by decide +kernel

theorem ok15 : score (x15.run j8 false) (-24653773110929778495989491329955741331950830260079189193584534750078522) 26958150922812893442210131893168595704622484256476645180 :=
  Job.fit (a:=j8) (b:=x15) (v:=false) (by decide +kernel) ok30 ok31 (by decide +kernel)

theorem ok7 : score (x7.run j8 false) (-44938417317975666050923980486951977713235793276173872838936585994051574) 32140190868261157845191705748054220659497003783228843942 :=
  Job.fit (a:=j8) (b:=x7) (v:=false) (by decide +kernel) ok14 ok15 (by decide +kernel)

theorem ok3 : score (x3.run j8 false) (-74552789103702804087669254644512087410089082695559120057611972615956016) 39048969276422795832537430057352117087495504395783951254 :=
  Job.fit (a:=j8) (b:=x3) (v:=false) (by decide +kernel) ok6 ok7 (by decide +kernel)

theorem ok1 : score (x1.run j8 false) (j8.value false) (tol false) :=
  Job.fit (a:=j8) (b:=x1) (v:=false) (by decide +kernel) ok2 ok3 (by decide +kernel)

end Case8s

theorem mid8s : j8.done false := ⟨Case8s.partition, Case8s.ok1⟩

end Low77.Packed.Data
