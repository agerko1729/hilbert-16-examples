import Quartic77.Full.FOCache1
import Quartic77.Full.FOTabLabel
import Quartic77.Full.FOCached

/-! # Three residual checks at each sampled height on panel 1 -/
namespace Full77.Tab1
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option Elab.async false

noncomputable def enc : Table.Encoded := ⟨pL,pLd,pA,pAd,pFd⟩
theorem matched : enc.Agrees box := ⟨hL,hLd,hA,hAd,hFd⟩

private theorem t0 : (enc.turn box 0).check := by decide +kernel
private theorem g0 : (enc.gauge box 0).check := by decide +kernel
private theorem x0 : (enc.score box Tab.label 0).check := by decide +kernel
private theorem s0 : enc.ok box Tab.label 0 := ⟨t0,g0,x0⟩

private theorem t1 : (enc.turn box 1).check := by decide +kernel
private theorem g1 : (enc.gauge box 1).check := by decide +kernel
private theorem x1 : (enc.score box Tab.label 1).check := by decide +kernel
private theorem s1 : enc.ok box Tab.label 1 := ⟨t1,g1,x1⟩

private theorem t2 : (enc.turn box 2).check := by decide +kernel
private theorem g2 : (enc.gauge box 2).check := by decide +kernel
private theorem x2 : (enc.score box Tab.label 2).check := by decide +kernel
private theorem s2 : enc.ok box Tab.label 2 := ⟨t2,g2,x2⟩

private theorem t3 : (enc.turn box 3).check := by decide +kernel
private theorem g3 : (enc.gauge box 3).check := by decide +kernel
private theorem x3 : (enc.score box Tab.label 3).check := by decide +kernel
private theorem s3 : enc.ok box Tab.label 3 := ⟨t3,g3,x3⟩

private theorem t4 : (enc.turn box 4).check := by decide +kernel
private theorem g4 : (enc.gauge box 4).check := by decide +kernel
private theorem x4 : (enc.score box Tab.label 4).check := by decide +kernel
private theorem s4 : enc.ok box Tab.label 4 := ⟨t4,g4,x4⟩

private theorem t5 : (enc.turn box 5).check := by decide +kernel
private theorem g5 : (enc.gauge box 5).check := by decide +kernel
private theorem x5 : (enc.score box Tab.label 5).check := by decide +kernel
private theorem s5 : enc.ok box Tab.label 5 := ⟨t5,g5,x5⟩

private theorem t6 : (enc.turn box 6).check := by decide +kernel
private theorem g6 : (enc.gauge box 6).check := by decide +kernel
private theorem x6 : (enc.score box Tab.label 6).check := by decide +kernel
private theorem s6 : enc.ok box Tab.label 6 := ⟨t6,g6,x6⟩

private theorem t7 : (enc.turn box 7).check := by decide +kernel
private theorem g7 : (enc.gauge box 7).check := by decide +kernel
private theorem x7 : (enc.score box Tab.label 7).check := by decide +kernel
private theorem s7 : enc.ok box Tab.label 7 := ⟨t7,g7,x7⟩

private theorem t8 : (enc.turn box 8).check := by decide +kernel
private theorem g8 : (enc.gauge box 8).check := by decide +kernel
private theorem x8 : (enc.score box Tab.label 8).check := by decide +kernel
private theorem s8 : enc.ok box Tab.label 8 := ⟨t8,g8,x8⟩

private theorem t9 : (enc.turn box 9).check := by decide +kernel
private theorem g9 : (enc.gauge box 9).check := by decide +kernel
private theorem x9 : (enc.score box Tab.label 9).check := by decide +kernel
private theorem s9 : enc.ok box Tab.label 9 := ⟨t9,g9,x9⟩

private theorem t10 : (enc.turn box 10).check := by decide +kernel
private theorem g10 : (enc.gauge box 10).check := by decide +kernel
private theorem x10 : (enc.score box Tab.label 10).check := by decide +kernel
private theorem s10 : enc.ok box Tab.label 10 := ⟨t10,g10,x10⟩

private theorem t11 : (enc.turn box 11).check := by decide +kernel
private theorem g11 : (enc.gauge box 11).check := by decide +kernel
private theorem x11 : (enc.score box Tab.label 11).check := by decide +kernel
private theorem s11 : enc.ok box Tab.label 11 := ⟨t11,g11,x11⟩

private theorem t12 : (enc.turn box 12).check := by decide +kernel
private theorem g12 : (enc.gauge box 12).check := by decide +kernel
private theorem x12 : (enc.score box Tab.label 12).check := by decide +kernel
private theorem s12 : enc.ok box Tab.label 12 := ⟨t12,g12,x12⟩

private theorem t13 : (enc.turn box 13).check := by decide +kernel
private theorem g13 : (enc.gauge box 13).check := by decide +kernel
private theorem x13 : (enc.score box Tab.label 13).check := by decide +kernel
private theorem s13 : enc.ok box Tab.label 13 := ⟨t13,g13,x13⟩

private theorem t14 : (enc.turn box 14).check := by decide +kernel
private theorem g14 : (enc.gauge box 14).check := by decide +kernel
private theorem x14 : (enc.score box Tab.label 14).check := by decide +kernel
private theorem s14 : enc.ok box Tab.label 14 := ⟨t14,g14,x14⟩

private theorem t15 : (enc.turn box 15).check := by decide +kernel
private theorem g15 : (enc.gauge box 15).check := by decide +kernel
private theorem x15 : (enc.score box Tab.label 15).check := by decide +kernel
private theorem s15 : enc.ok box Tab.label 15 := ⟨t15,g15,x15⟩

private theorem t16 : (enc.turn box 16).check := by decide +kernel
private theorem g16 : (enc.gauge box 16).check := by decide +kernel
private theorem x16 : (enc.score box Tab.label 16).check := by decide +kernel
private theorem s16 : enc.ok box Tab.label 16 := ⟨t16,g16,x16⟩

private theorem t17 : (enc.turn box 17).check := by decide +kernel
private theorem g17 : (enc.gauge box 17).check := by decide +kernel
private theorem x17 : (enc.score box Tab.label 17).check := by decide +kernel
private theorem s17 : enc.ok box Tab.label 17 := ⟨t17,g17,x17⟩

private theorem t18 : (enc.turn box 18).check := by decide +kernel
private theorem g18 : (enc.gauge box 18).check := by decide +kernel
private theorem x18 : (enc.score box Tab.label 18).check := by decide +kernel
private theorem s18 : enc.ok box Tab.label 18 := ⟨t18,g18,x18⟩

private theorem t19 : (enc.turn box 19).check := by decide +kernel
private theorem g19 : (enc.gauge box 19).check := by decide +kernel
private theorem x19 : (enc.score box Tab.label 19).check := by decide +kernel
private theorem s19 : enc.ok box Tab.label 19 := ⟨t19,g19,x19⟩

private theorem t20 : (enc.turn box 20).check := by decide +kernel
private theorem g20 : (enc.gauge box 20).check := by decide +kernel
private theorem x20 : (enc.score box Tab.label 20).check := by decide +kernel
private theorem s20 : enc.ok box Tab.label 20 := ⟨t20,g20,x20⟩

private theorem t21 : (enc.turn box 21).check := by decide +kernel
private theorem g21 : (enc.gauge box 21).check := by decide +kernel
private theorem x21 : (enc.score box Tab.label 21).check := by decide +kernel
private theorem s21 : enc.ok box Tab.label 21 := ⟨t21,g21,x21⟩

private theorem t22 : (enc.turn box 22).check := by decide +kernel
private theorem g22 : (enc.gauge box 22).check := by decide +kernel
private theorem x22 : (enc.score box Tab.label 22).check := by decide +kernel
private theorem s22 : enc.ok box Tab.label 22 := ⟨t22,g22,x22⟩

private theorem t23 : (enc.turn box 23).check := by decide +kernel
private theorem g23 : (enc.gauge box 23).check := by decide +kernel
private theorem x23 : (enc.score box Tab.label 23).check := by decide +kernel
private theorem s23 : enc.ok box Tab.label 23 := ⟨t23,g23,x23⟩

theorem tests : Table.Samples box Tab.label :=
  enc.verify box Tab.label matched
    (Table.collect s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23)

end Full77.Tab1
