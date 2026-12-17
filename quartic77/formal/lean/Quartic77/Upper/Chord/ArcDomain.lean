import Quartic77.Upper.Chord.WSign
import Quartic77.Upper.Chord.LowCount

/-! # The remaining divided levels admit a common wall coordinate -/
namespace Low77.Exact
open Set Quartic77.Fixed Center77.Upper
noncomputable section

def top : ℝ := Chart.T-9/10000
def middle := Icc g4 top
variable {F : ℝ}

theorem middle_subset : middle ⊆ domain := by
  rintro f ⟨ha,hb⟩
  have he := (fourth.good g4 ⟨fourth_width.le,le_rfl⟩).range
  change 2/10^37 < Chart.T-f ∧ Chart.T-f < 32
  unfold top at hb
  constructor <;> linarith only [ha,hb,he.2]

theorem middle_span (hf : F ∈ middle) : x false F ≤ -2/100 ∧ 28/1000 ≤ x true F := by
  have hm := middle_subset hf
  have hc : Center77.Nominal.Contacts (Chart.T-F) (x false F) (x true F) :=
    Center77.Nominal.contacts (Center77.Scalar.launch_subset hm)
  have h : Quartic77.Chord.Wide.Radius (3/100) :=
    ⟨by norm_num,by norm_num [Quartic77.Chord.Wide.rad]⟩
  let a := Quartic77.Chord.L (((3:ℝ)/100)^(2:ℕ))
  let b := Quartic77.Chord.R (((3:ℝ)/100)^(2:ℕ))
  have he : Center77.Nominal.Contacts ((3/100)^2) a b :=
    (Quartic77.Chord.Wide.endpoints h.mem).contacts
  have ha := h.lower (x:=a) ⟨le_rfl,he.ab.le⟩ he.left
  have hb := h.lower (x:=b) ⟨he.ab.le,le_rfl⟩ he.right
  unfold Quartic77.Chord.ξ at ha hb
  rw [abs_of_nonpos (sub_nonpos.mpr he.a_lt.le)] at ha
  rw [abs_of_nonneg (sub_nonneg.mpr he.b_gt.le)] at hb
  have hx : F ≤ Chart.T-9/10000 := hf.2
  have hl := (hc.inside he.apos (by linarith only [hx,he.left])).1
  have hr := (hc.inside he.bpos (by linarith only [hx,he.right])).2
  have hz : 1/1000 < Cap77.xi ∧ Cap77.xi < 1/200 := Quartic77.Fixed.Dyadic.ChordForm.xi_range
  constructor <;> linarith only [hl,hr,ha,hb,hz.1,hz.2]

theorem middle_good (hf : F ∈ middle) : Good F := by
  have hm := middle_subset hf
  have hs := middle_span hf
  exact ⟨Center77.Nominal.contacts (Center77.Scalar.launch_subset hm),
    by linarith only [hs.1],by linarith only [hs.2],hm⟩

theorem abscissa : AntitoneOn (x true) middle := by
  intro u hu v hv hl
  have ha := middle_good hu
  have hb := middle_good hv
  exact (ha.contacts.inside (hb.pos true) (by linarith only [hb.height true,hl])).2

end
end Low77.Exact
