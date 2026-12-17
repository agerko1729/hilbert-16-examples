import Quartic77.Upper.Chord.Reserve

/-! # Reference signs at the two ends and inside each of the seven monotone regions -/
namespace Low77.Arc
open Set Exact Center77.Upper Quartic77.Fixed
open Low77.Arc.Data (edge)
open Center77 (G G_ge)
local notation "D" => _root_.Dyadic.S

def station (i : Fin 7) (a t : ℤ) : Prop :=
  let b := Cert.place i
  let e := b.Rbox false
  b.inside ∧ a*D ≤ e.lo*2^22 ∧ e.hi*2^22 ≤ t*D
  deriving Decidable

noncomputable section
variable {p j : Bool} {a l t : ℤ} {F v w : ℝ} {i : Fin 7}

theorem station_strip (h : station i a t) (hf : F ∈ Turn.within (Cert.place i).height) :
    F ∈ strip a t := by
  obtain ⟨he,hx,hr⟩ := Cert.near_contact h.1 hf
  have hs := hx.range a t (2^22) ⟨by norm_num,h.2⟩
  have hb := Turn.height_range hr
  rw [he.height true] at hb
  have hl : g4 ≤ -95/100 := by linarith only [Real.add_one_le_exp g4,exp_g4]
  refine ⟨⟨hl.trans hb.1,by unfold top; linarith only [hb.2,T_lower]⟩,?_⟩
  unfold edge;rw [Int.cast_pow,Int.cast_ofNat] at hs
  exact hs

theorem opposite (h : HeightPair v w) (j : Bool) : actual j v * actual j w < 0 := by
  have a := ((at_height j).value v (h.good _ ⟨le_rfl,h.width.le⟩).range).trans_lt h.left
  have b := ((at_height j).value w (h.good _ ⟨h.width.le,le_rfl⟩).range).trans_lt h.right
  rcases mul_neg_iff.mp h.signs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [abs_of_pos ha] at a
    rw [abs_of_neg hb] at b
    exact mul_neg_of_pos_of_neg (by linarith only [(abs_lt.mp a).1]) (by linarith only [(abs_lt.mp b).2])
  · rw [abs_of_neg ha] at a
    rw [abs_of_pos hb] at b
    exact mul_neg_of_neg_of_pos (by linarith only [(abs_lt.mp a).2]) (by linarith only [(abs_lt.mp b).1])

theorem available (j p : Bool) (h : station i a t) : anchor p j a t := by
  let f := (Cert.place i).height
  have he := Cert.pairs i (arc_checks i).1 (arc_checks i).2
  have hl : (f-Turn.margin) ∈ strip a t := station_strip h ⟨le_rfl,he.width.le⟩
  have hr : (f+Turn.margin) ∈ strip a t := station_strip h ⟨he.width.le,le_rfl⟩
  have hp : (sign p : ℝ) ≠ 0 := by cases p <;> norm_num [sign]
  have hm : H p j (f-Turn.margin) * H p j (f+Turn.margin) < 0 := by
    rw [show H p j (f-Turn.margin) * H p j (f+Turn.margin) =
      ((sign p:ℝ)^2*Real.exp (2789*(f-Turn.margin))*Real.exp (2789*(f+Turn.margin))) *
      (actual j (f-Turn.margin)*actual j (f+Turn.margin)) by unfold H;ring]
    exact mul_neg_of_pos_of_neg (by positivity) (opposite he j)
  rcases mul_neg_iff.mp hm with h|h
  · exact ⟨_,hr,h.2.le⟩
  · exact ⟨_,hl,h.1.le⟩

theorem full_span (hf : F ∈ middle) : F ∈ strip 117436 4194304 := by
  have ht := (interior_of_positive ((middle_good hf).pos true).2).2
  refine ⟨hf,?_⟩
  norm_num [edge]
  constructor <;> linarith only [ht,ep_right.2,(middle_span hf).2]

theorem top_strip (h : Reached t) : top ∈ strip 117436 t :=
  ⟨foot.2,(full_span foot.2).2.1,by rw [← h.point];exact abscissa h.mem foot.2 h.mem.2⟩

theorem bottom_strip (h : Reached a) : g4 ∈ strip a 4194304 :=
  ⟨foot.1,by rw [←h.point];exact abscissa foot.1 h.mem h.mem.1,(full_span foot.1).2.2⟩

set_option exponentiation.threshold 512 in
theorem top_value (j : Bool) : H false j top < 0 := by
  have hn := Quartic77.Chord.Wide.positive (h:=9/10000)
    (by rw [Quartic77.Chord.Wide.start];norm_num) le_rfl
  have hh : Low77.test top = Center77.Nominal.test (9/10000) := by
    rw [Low77.test,top,sub_sub_cancel]
  have hu := ((at_height j).value top (middle_subset foot.2)).trans
    (show 1/G ≤ 1/10^410 from one_div_le_one_div_of_le (by positivity) (G_ge _ (by decide)))
  rw [hh] at hu
  have hz : 0 < actual j top := by linarith only [(abs_le.mp hu).1,hn]
  unfold H
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num [sign]) (Real.exp_pos _)) hz

theorem bottom_value (j : Bool) : 0 < H false j g4 := by
  have hr : -(3027/1000:ℝ) ≤ g4 := log485
  have hg := low_of (F:=g4) (by linarith only [hr]) exp_g4.le
  have hz : Low77.test g4 ≤ -1 := by
    linarith only [(abs_le.mp hg.value_band).2,West.at485 hg exp_g4,ref_neg g4,hr]
  have he := (at_height j).value g4 (middle_subset foot.1)
  have ht : actual j g4 < 0 := by linarith only [hz,(abs_le.mp he).2,inverse_tiny]
  unfold H
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num [sign]) (Real.exp_pos _)) ht

end
end Low77.Arc
