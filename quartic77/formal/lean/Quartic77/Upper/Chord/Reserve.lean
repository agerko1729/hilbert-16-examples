import Quartic77.Upper.Chord.Barrier
import Quartic77.Upper.Chord.HMarks

/-! # The return cannot reach zero in the eight intervals where the slope switches -/
namespace Low77.Arc
open Set Exact Center77.Upper
open Low77.Arc.Data (edge)
noncomputable section
variable {j p : Bool} {a t u l r q : ℤ} {F : ℝ}

theorem Reached.at (h : Reached t) (hl : l ≤ t) (hr : t ≤ r) : ht t ∈ strip l r := by
  refine ⟨h.mem,?_⟩
  rw [h.point]
  exact ⟨edge_le hl,edge_le hr⟩

theorem Reached.anti (h : Reached t) (g : Reached u) (hl : t ≤ u) : ht u ≤ ht t :=
  ordered g.mem h.mem (by rw [h.point,g.point];exact edge_le hl)

theorem Reached.lt (h : Reached t) (g : Reached u) (hl : t < u) : ht u < ht t := by
  apply lt_of_le_of_ne (h.anti g hl.le)
  intro he
  have hm : edge u = edge t := by rw [←g.point,he,h.point]
  unfold edge at hm
  have ha : (t:ℝ) < u := by exact_mod_cast hl
  linarith only [ha,hm]

theorem widen (hl : a ≤ l) (hr : r ≤ t) : strip l r ⊆ strip a t :=
  fun _ h => ⟨h.1,(edge_le hl).trans h.2.1,h.2.2.trans (edge_le hr)⟩

def anchor (p j : Bool) (a t : ℤ) := ∃ z ∈ strip a t, H p j z ≤ 0

structure Pocket (p : Bool) (a t u l r q : ℤ) : Prop where
  starts : a ≤ t
  size : 3 ≤ q
  grid : Grid t u l r
  head : test p 2 a l
  reserve : test p (2*q) t u
  body : test p (-q) l r

theorem Pocket.exclude (h : Pocket p a t u l r q) (he : anchor p j a t)
    (hf : F ∈ strip l r) : actual j F ≠ 0 := by
  obtain ⟨z,hz,hv⟩ := he
  obtain ⟨hw,hg,he,A,B,C,E,hs⟩ := h.grid
  have hz' : ht t ≤ z := ordered A.mem hz.1 (by rw [A.point];exact hz.2.2)
  have hstart := climbs h.head j (A.at h.starts (hw.le.trans hg))
    (widen le_rfl (hw.le.trans hg) hz) hz'
  have hc := climbs h.head j (C.at (h.starts.trans (hw.le.trans hg)) le_rfl)
    (B.at (h.starts.trans hw.le) hg) (B.anti C hg)
  have hq : (3:ℝ) ≤ q := by exact_mod_cast h.size
  let c : ℝ := (2*(q:ℝ)-1)*gauge (ht l)
  let d : ℝ := ((q:ℝ)+1)*gauge (ht l)
  have hdc : d < c := mul_lt_mul_of_pos_right (by linarith only [hq]) (gauge_pos _)
  have hd : 0 ≤ d := mul_nonneg (by linarith only [hq]) (gauge_pos _).le
  have hab := A.lt B hw
  have ha := growth h.reserve j (B.at hw.le le_rfl) (A.at le_rfl hw.le) hab.le (z:=c) (by
    intro v hv
    unfold c
    push_cast
    exact mul_le_mul_of_nonneg_left (gauge_mono ((B.anti C hg).trans hv.1)) (by linarith only [hq]))
  have hg₁ : ht r ≤ F := ordered E.mem hf.1 (by rw [E.point];exact hf.2.2)
  have hg₂ : F ≤ ht l := ordered hf.1 C.mem (by rw [C.point];exact hf.2.1)
  have hb := growth h.body j hf (C.at le_rfl he.le) hg₂ (z:= -d) (by
    intro v hv
    have hx := mul_le_mul_of_nonneg_left (gauge_mono hv.2) (show (0:ℝ) ≤ q+1 by linarith only [hq])
    unfold d;push_cast;linarith only [hx])
  have hu := mul_le_mul_of_nonneg_left ((sub_le_sub_left hg₁ _).trans hs) hd
  have hx := mul_lt_mul_of_pos_right hdc (sub_pos.mpr hab)
  intro h₀
  linarith only [H_zero h₀ p,hstart,hv,hc,ha,hb,hu,hx]

end
end Low77.Arc
