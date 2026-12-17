import Quartic75.Exterior.ARMassBase
import Quartic75.Low.LOWBounds

/-! # Value and slope of the moment near the ellipse -/
namespace RingChord.Mean
open Quartic75 Set
open LowChord.Mid (density)
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}

private theorem width (i : Bool) (hf : F ∈ band) :
    X i (x true true F) - X i (x true false F) ≤ 1 := by
  cases i
  · obtain ⟨h,_,_,k⟩ := window_w hf
    linarith only [h,k]
  · obtain ⟨h,_,_,k⟩ := window_u hf
    linarith only [h,k]

private theorem Bu (hf : F ∈ band) (hs : s ∈ interval true true F) : 11/100 ≤ B true s := by
  obtain ⟨h,_,_,k⟩ := window_u hf
  have hv : |s| ≤ 936/1000 := abs_le.mpr ⟨by linarith only [h,hs.1],by linarith only [k,hs.2]⟩
  have hq := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hq
  linarith only [hq,(LowChord.Mid.b_range_u s).1]

private theorem Bw (s : ℝ) : 21/1000 ≤ B false s := by
  have hp : 0 < (Data.p:ℝ) := LowChord.C_pos false
  have hu : (1:ℝ)/(Data.p:ℝ) ≤ 979/1000 := (div_le_iff₀ hp).mpr (by linarith only [LowChord.Mid.p_range.1])
  change _ ≤ EllipseRef.zw s
  unfold EllipseRef.zw EllipseRef.L
  linarith only [hu,div_nonneg (mul_nonneg Dyadic.ChordForm.delta_pos.le (sq_nonneg s)) hp.le]

private theorem both (i : Bool) (hf : F ∈ band) (hs : s ∈ interval true i F) :
    |D i F s-density i (B i s)| ≤ 1/10000 ∧ |A true i F s-D i F s| ≤ 2/10000 := by
  obtain ⟨h,he⟩ := axis true i hf hs
  have hk : k true i F s < 1/10^30 := he.2
  have hu : 21/1000 ≤ B i s := by
    cases i
    · exact Bw s
    · exact le_trans (by norm_num) (Bu hf hs)
  have hz : 2/100 ≤ Z true i F s := by linarith only [hu,(bounds h hk).2]
  have hd := D_close h hk hz
  have ha := A_close h hk hz
  have he' := abs_sub_le (A true i F s) (density i (B i s)) (D i F s)
  rw [abs_sub_comm (density i (B i s))] at he'
  exact ⟨hd,by linarith only [hd,ha,he']⟩

private theorem Umass (hf : F ∈ band) : -1 ≤ axisMass true D true F ∧ axisMass true D true F ≤ 40 := by
  have h := Estimates.enclosure (lo:= -1) (hi:=40) (Estimates.d_cont (i:=true) hf)
    (interval_order true true hf).le (by
      intro s hs
      have hz := Bu hf hs
      have hr := LowChord.Mid.density_upper (by norm_num) (by norm_num) hz
      have hl := LowChord.Mid.density_lower (lt_of_lt_of_le (by norm_num) hz)
      have hd := abs_le.mp (both true hf hs).1
      constructor <;> linarith only [hd.1,hd.2,hr,hl])
  unfold axisMass
  constructor <;> linarith only [h.1,h.2,width true hf]

private theorem Wmass (hf : F ∈ band) : 55899 ≤ axisMass true D false F ∧ axisMass true D false F ≤ 56201 := by
  let L := X false (x true false F)
  let R := X false (x true true F)
  have ends : LowChord.West.Ends L R := window_w hf
  obtain ⟨hl,hl',hr,hr'⟩ := ends
  open LowChord LowChord.West in
  have hlo : Mid.jL 0 ≤ ∫ s in L..R, Mid.W₀ s := by
    rw [split w_cont w_even,Mid.jL,Mid.J]
    exact add_le_add (w_order le_rfl hr) (w_order le_rfl (by linarith only [hl']))
  open LowChord LowChord.West in
  have hhi : (∫ s in L..R, Mid.W₀ s) ≤ Mid.jU 0 := by
    rw [split w_cont w_even,Mid.jU,Mid.J]
    exact add_le_add (w_order le_rfl (by linarith only [hr'])) (w_order le_rfl (by linarith only [hl]))
  have h := Estimates.difference (Estimates.d_cont (i:=false) hf) LowChord.Mid.W₀_cont.continuousOn
    (interval_order true false hf).le (fun s hs => (both false hf hs).1)
  have hh : |axisMass true D false F - (∫ s in L..R, LowChord.Mid.W₀ s)| ≤ 1 :=
    h.trans (by linarith only [width false hf])
  constructor <;> linarith only [hlo,hhi,LowChord.Mid.jL₀,LowChord.Mid.jU₀,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem value (hf : F ∈ band) : -56202 ≤ mass true D F ∧ mass true D F ≤ -55859 := by
  obtain ⟨u,v⟩ := Umass hf
  obtain ⟨w,z⟩ := Wmass hf
  unfold mass
  constructor <;> linarith only [u,v,w,z]

theorem slope (hf : F ∈ band) : |mass true (A true) F-mass true D F| ≤ 1/100 := by
  have h (i : Bool) : |axisMass true (A true) i F-axisMass true D i F| ≤ 2/10000 := by
    have he := Estimates.difference (Estimates.a_cont (b:=true) (i:=i) hf) (Estimates.d_cont (i:=i) hf)
      (interval_order true i hf).le (fun s hs => (both i hf hs).2)
    exact he.trans (by linarith only [width i hf])
  have hu := abs_le.mp (h true)
  have hw := abs_le.mp (h false)
  unfold mass
  rw [abs_le]
  constructor <;> linarith only [hu.1,hu.2,hw.1,hw.2]
#print axioms value
end
end RingChord.Mean
