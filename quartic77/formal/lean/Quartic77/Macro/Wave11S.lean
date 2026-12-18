import Quartic77.Macro.PackBatch
namespace Low77.Packed.Data
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

namespace Case11s

def partition : Tree := (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf
  (.split .leaf .leaf))))

def x1 := j11.task false partition

def x2 := x1.next false

theorem ok2 : score (x2.run j11 false) (-612644770821492099260338091801759209465368178402656190711403453732986) 10981033449102118848289516619332749905978589100131681528 := by decide +kernel

def x3 := x1.next true

def x6 := x3.next false

theorem ok6 : score (x6.run j11 false) (-3146198378128032950121544427747171194488529428891220032584264772328298) 9645234754233903486901941166122716030083817507963676980 := by decide +kernel

def x7 := x3.next true

theorem ok7 : score (x7.run j11 false) (-5516568593869472113304374293800692603947788336655491993970306997368910) 24737795466552948580363860856413829410362007892501448362 := by decide +kernel

theorem ok3 : score (x3.run j11 false) (-8662766971997505063425918721547863798436317765546712026554571769697208) 34383030220786852067265802022536545440445825400465125342 :=
  Job.fit (a:=j11) (b:=x3) (v:=false) (by decide +kernel) ok6 ok7 (by decide +kernel)

theorem ok1 : score (x1.run j11 false) (j11.value false) (tol false) :=
  Job.fit (a:=j11) (b:=x1) (v:=false) (by decide +kernel) ok2 ok3 (by decide +kernel)

end Case11s

theorem mid11s : j11.done false := ⟨Case11s.partition, Case11s.ok1⟩

end Low77.Packed.Data
