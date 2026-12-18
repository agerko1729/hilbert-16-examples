import Quartic77.Model.Ten
import Quartic77.Upper.Chord.Gap

/-! # No further crossing on the inner chord scale -/
namespace Quartic77.Chord.Exact
open Tangency Set Center77.Nominal
noncomputable section
variable {x h : ℝ}
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem gap0 (hl : 105/4200 ≤ x) (hr : x ≤ 240/4200) : 1/10^7 ≤ scaled true x := by
  have h := Step.read (i:=.one) (sg:=true) (a:=105) (b:=240) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap1 (hl : 264/4200 ≤ x) (hr : x ≤ 502/4200) : 1/10^7 ≤ -scaled true x := by
  have h := Step.read (i:=.one) (sg:=false) (a:=264) (b:=502) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap2 (hl : 526/4200 ≤ x) (hr : x ≤ 840/4200) : 1/10^7 ≤ scaled true x := by
  have h := Step.read (i:=.one) (sg:=true) (a:=526) (b:=840) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap3 (hl : 864/4200 ≤ x) (hr : x ≤ 1286/4200) : 1/10^7 ≤ -scaled true x := by
  have h := Step.read (i:=.one) (sg:=false) (a:=864) (b:=1286) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap4 (hl : 1310/4200 ≤ x) (hr : x ≤ 1884/4200) : 1/10^7 ≤ scaled true x := by
  have h := Step.read (i:=.one) (sg:=true) (a:=1310) (b:=1884) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap5 (hl : 1908/4200 ≤ x) (hr : x ≤ 2734/4200) : 1/10^7 ≤ -scaled true x := by
  have h := Step.read (i:=.two) (sg:=false) (a:=1908) (b:=2734) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap6 (hl : 2758/4200 ≤ x) (hr : x ≤ 4070/4200) : 1/10^7 ≤ scaled true x := by
  have h := Step.read (i:=.two) (sg:=true) (a:=2758) (b:=4070) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap7 (hl : 4094/4200 ≤ x) (hr : x ≤ 4410/4200) : 1/10^7 ≤ -scaled true x := by
  have h := Step.read (i:=.bridge) (sg:=false) (a:=4094) (b:=4410) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap8 (hl : 4410/4200 ≤ x) (hr : x ≤ 6590/4200) : 1/10^7 ≤ -scaled true x := by
  have h := Step.read (i:=.three) (sg:=false) (a:=4410) (b:=6590) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap9 (hl : 6614/4200 ≤ x) (hr : x ≤ 13790/4200) : 1/10^7 ≤ scaled true x := by
  have h := Step.read (i:=.three) (sg:=true) (a:=6614) (b:=13790) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem gap10 (hl : 13814/4200 ≤ x) (hr : x ≤ 13860/4200) : 1/10^7 ≤ -scaled true x := by
  have h := Step.read (i:=.three) (sg:=false) (a:=13814) (b:=13860) (x:=x)
    (by decide +kernel) (by push_cast; exact hl) (by push_cast; exact hr)
  simpa [IntPoly.direction] using h

theorem inner_cover (hl : 105/4200 ≤ x) (hr : x ≤ 13860/4200)
    (hs : |test (energy true x)| ≤ 1/10^410) :
    ∃ i : Fin 9, x ∈ Icc (innerWindow i).left (innerWindow i).right := by
  have hx : 0 < x := by linarith only [hl]
  have ht : |scaled true x| < 1/10^7 := lt_of_not_ge (fun h => (scaled_bound hx h).not_ge hs)
  have h₁ := (abs_lt.mp ht).1
  have h₂ := (abs_lt.mp ht).2
  rcases le_total x (240/4200) with hu|hn
  · linarith only [h₁,h₂,gap0 hl hu]
  rcases le_total x (264/4200) with hu|hl
  · refine ⟨0,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 0 = 126 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (502/4200) with hu|hn
  · linarith only [h₁,h₂,gap1 hl hu]
  rcases le_total x (526/4200) with hu|hl
  · refine ⟨1,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 1 = 257 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (840/4200) with hu|hn
  · linarith only [h₁,h₂,gap2 hl hu]
  rcases le_total x (864/4200) with hu|hl
  · refine ⟨2,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 2 = 426 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (1286/4200) with hu|hn
  · linarith only [h₁,h₂,gap3 hl hu]
  rcases le_total x (1310/4200) with hu|hl
  · refine ⟨3,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 3 = 649 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (1884/4200) with hu|hn
  · linarith only [h₁,h₂,gap4 hl hu]
  rcases le_total x (1908/4200) with hu|hl
  · refine ⟨4,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 4 = 948 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (2734/4200) with hu|hn
  · linarith only [h₁,h₂,gap5 hl hu]
  rcases le_total x (2758/4200) with hu|hl
  · refine ⟨5,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 5 = 1373 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (4070/4200) with hu|hn
  · linarith only [h₁,h₂,gap6 hl hu]
  rcases le_total x (4094/4200) with hu|hl
  · refine ⟨6,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 6 = 2041 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (4410/4200) with hu|hn
  · linarith only [h₁,h₂,gap7 hl hu]
  have hl := hn
  rcases le_total x (6590/4200) with hu|hn
  · linarith only [h₁,h₂,gap8 hl hu]
  rcases le_total x (6614/4200) with hu|hl
  · refine ⟨7,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 7 = 3301 from rfl]
    constructor <;> linarith only [hn,hu]
  rcases le_total x (13790/4200) with hu|hn
  · linarith only [h₁,h₂,gap9 hl hu]
  rcases le_total x (13814/4200) with hu|hl
  · refine ⟨8,?_⟩
    norm_num [Window.left,Window.right,Window.atUnit,innerWindow,
      show innerCenters 8 = 6901 from rfl]
    constructor <;> linarith only [hn,hu]
  linarith only [h₁,h₂,gap10 hl hr]

def ninthHeight := energy true (33/10)

theorem inner_locate (hl : firstHeight ≤ h) (hr : h ≤ ninthHeight)
    (hs : |test h| ≤ 1/10^410) :
    ∃ i : Fin 9, h ∈ (firstNine i).window.closed := by
  have hd : Continuous (energy true) :=
    continuous_iff_continuousAt.mpr (fun x => (energy_deriv true x).continuousAt)
  have ha : energy true (105/4200) = firstHeight := by norm_num [energy,speed,firstHeight]
  have hb : energy true (13860/4200) = ninthHeight := by norm_num [ninthHeight]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (105:ℝ)/4200 ≤ 13860/4200 by norm_num)
    hd.continuousOn (show h ∈ Icc _ _ from ⟨ha.trans_le hl,hr.trans_eq hb.symm⟩)
  rw [←he] at hs ⊢
  obtain ⟨i,hr⟩ := inner_cover hx.1 hx.2 hs
  have hu := (firstNine i).positive
  have hp : 0 < x := by linarith only [hx.1]
  refine ⟨i,?_,?_⟩
  · rcases eq_or_lt_of_le hr.1 with h|h
    · rw [←h]; exact le_rfl
    · exact (energy_lt true hu h).le
  · rcases eq_or_lt_of_le hr.2 with h|h
    · rw [h]; exact le_rfl
    · exact (energy_lt true hp h).le

theorem ninth_negative : test ninthHeight < -(1/10^410) := by
  have h := gap10 (x:=33/10) (by norm_num) (by norm_num)
  unfold scaled at h
  rw [test_pos (by unfold energy;exact sq_pos_of_pos (mul_pos (speed_pos _) (by norm_num)))] at h
  change 1/10^7 ≤ -(10^352 * test ninthHeight) at h
  set_option exponentiation.threshold 512 in linarith only [h]

end
end Quartic77.Chord.Exact
