import Quartic77.Upper.Chord.SplitCount

/-! # The subdivision of the wall and the seven reference brackets -/
namespace Low77.Arc
noncomputable section

theorem grid0 : Grid 276390 276420 276444 276456 := Grid.checked
  (m:=⟨-884644214,-10269062650⟩) (n:=⟨-884654513,-10268767276⟩) (o:=⟨-884662753,-10268530988⟩) (a:=⟨-884666874,-10268412848⟩) (by decide +kernel)
def block0 := Pocket false 117436 276390 276420 276444 276456 1900000000000

theorem grid1 : Grid 549245 549275 549299 549311 := Grid.checked
  (m:=⟨-1025532724,-8094848310⟩) (n:=⟨-1025553480,-8094656276⟩) (o:=⟨-1025570086,-8094502655⟩) (a:=⟨-1025578389,-8094425847⟩) (by decide +kernel)
def block1 := Pocket true 276456 549245 549275 549299 549311 1100000000000000000000000

theorem grid2 : Grid 578442 578472 578496 578508 := Grid.checked
  (m:=⟨-1046291226,-7912007922⟩) (n:=⟨-1046313131,-7911824160⟩) (o:=⟨-1046330655,-7911677158⟩) (a:=⟨-1046339418,-7911603658⟩) (by decide +kernel)
def block2 := Pocket false 549311 578442 578472 578496 578508 3000000000000000000000000

theorem grid3 : Grid 638571 638666 638742 638780 := Grid.checked
  (m:=⟨-1092583025,-7559854360⟩) (n:=⟨-1092659961,-7559322790⟩) (o:=⟨-1092721518,-7558897588⟩) (a:=⟨-1092752300,-7558685006⟩) (by decide +kernel)
def block3 := Pocket true 578508 638571 638666 638742 638780 12500000000000000000000000

theorem grid4 : Grid 757788 758048 758256 758360 := Grid.checked
  (m:=⟨-1198695861,-6949299053⟩) (n:=⟨-1198948424,-6948084601⟩) (o:=⟨-1199150541,-6947113388⟩) (a:=⟨-1199251622,-6946627897⟩) (by decide +kernel)
def block4 := Pocket false 638780 757788 758048 758256 758360 95000000000000000000000000

theorem grid5 : Grid 994343 994373 994397 994409 := Grid.checked
  (m:=⟨-1467892739,-6027065921⟩) (n:=⟨-1467932015,-6026970279⟩) (o:=⟨-1467963436,-6026893769⟩) (a:=⟨-1467979147,-6026855515⟩) (by decide +kernel)
def block5 := Pocket true 758360 994343 994373 994397 994409 90000000000000000000000000

theorem grid6 : Grid 1514940 1514970 1514994 1515006 := Grid.checked
  (m:=⟨-2367102586,-5032637771⟩) (n:=⟨-2367168055,-5032615268⟩) (o:=⟨-2367220431,-5032597268⟩) (a:=⟨-2367246620,-5032588269⟩) (by decide +kernel)
def block6 := Pocket false 994409 1514940 1514970 1514994 1515006 3550000000000000000000000000

theorem grid7 : Grid 2805327 2805357 2805381 2805393 := Grid.checked
  (m:=⟨-7500809793,-7840700989⟩) (n:=⟨-7501012364,-7840881538⟩) (o:=⟨-7501174426,-7841025983⟩) (a:=⟨-7501255458,-7841098208⟩) (by decide +kernel)
def block7 := Pocket true 1515006 2805327 2805357 2805381 2805393 3850000000000000000000000000000

def block8 := test false 2 2805393 4194304

theorem eight (j : Bool)
    (b₀ : block0) (b₁ : block1) (b₂ : block2) (b₃ : block3) (b₄ : block4)
    (b₅ : block5) (b₆ : block6) (b₇ : block7) (b₈ : block8) :
    (Center77.Upper.zeros (Center77.Upper.actual j) Exact.middle).encard ≤ 7 := by
  have a := Pocket.initial b₀ j
  have b := Pocket.step b₁ j (i:=6) (by decide +kernel)
  have c := Pocket.step b₂ j (i:=5) (by decide +kernel)
  have d := Pocket.step b₃ j (i:=4) (by decide +kernel)
  have e := Pocket.step b₄ j (i:=3) (by decide +kernel)
  have f := Pocket.step b₅ j (i:=2) (by decide +kernel)
  have g := Pocket.step b₆ j (i:=1) (by decide +kernel)
  have h := Pocket.step b₇ j (i:=0) (by decide +kernel)
  have k := finish grid7.D' b₈ j
  exact count_middle ((((((((a.add b).add c).add d).add e).add f).add g).add h).add k)

end
end Low77.Arc
