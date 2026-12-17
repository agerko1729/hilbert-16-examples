import Quartic77.Upper.Chord.Outer
import Quartic77.Upper.Chord.Unique

/-! # At most ten genuine returns closest to the wall tangency -/
namespace Center77.Upper
open Set Quartic77.Fixed Quartic77.Chord Quartic77.Chord.Exact
noncomputable section
set_option exponentiation.threshold 512

theorem count_cover {I : Set ℝ} {n : ℕ} (X : Fin n → Set ℝ)
    (hc : ∀ t ∈ I, ∃ i, t ∈ X i) (hs : ∀ i, (X i).Subsingleton) :
    I.encard ≤ n := by
  classical
  let f := fun i => Classical.epsilon (· ∈ X i)
  have h : I ⊆ range f := by
    intro t ht
    obtain ⟨i,hi⟩ := hc t ht
    exact ⟨i,hs i (Classical.epsilon_spec (show ∃ x, x ∈ X i from ⟨t,hi⟩)) hi⟩
  exact (encard_le_encard h).trans (by simpa using encard_image_le f univ)

theorem contact_locate (j : Bool) {h : ℝ} (he : h ∈ Scalar.launch) (hu : h ≤ outerHeight)
    (hz : disp j h = 0) : ∃ i, h ∈ (ten i).window.closed := by
  have hv : 1/G ≤ 1/10^410 := one_div_le_one_div_of_le (by positivity) (G_ge _ (by decide))
  have hs := ((genuine j).small he hz).trans hv
  rcases le_total h firstHeight with ha|ha
  · have h0 : 0 < h := (by positivity : (0:ℝ) < 2/10^37) |>.trans he.1
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 2/10^37 by positivity) he.1.le 2
    linarith only [hh,first_value h0 ha,(abs_le.mp hs).2]
  rcases le_total h ninthHeight with hb|hb
  · obtain ⟨i,hi⟩ := inner_locate ha hb hs
    refine ⟨i.castSucc,?_⟩
    simpa [ten,i.isLt] using hi
  exact ⟨9,outer_locate hb hu hs⟩

theorem contact_count (j : Bool) :
    (zeros (disp j) (Scalar.launch ∩ Iic outerHeight)).encard ≤ 10 := by
  apply count_cover (fun i => zeros (disp j) (ten i).window.closed)
  · rintro t ⟨⟨he,hu⟩,hz⟩
    obtain ⟨i,hi⟩ := contact_locate j he hu hz
    exact ⟨i,hi,hz⟩
  · exact fun i => contact_unique j (ten i)

end
end Center77.Upper
