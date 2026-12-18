import Quartic77.Upper.Chord.ArcChain
import Quartic77.Upper.Chord.ArcWall
import Quartic77.Upper.Chord.Far

/-! # Combining the wall and conic estimates -/
namespace Low77.Arc
open Set Turn Quartic77.Fixed
noncomputable section
variable {r : Bool} {n b : ℕ} {u F t e c : ℝ} {w : Knot}

theorem S_as_mass (h : Good F) : Exact.S F = diff wall F + diff (mass A F) F := by
  rw [Exact.S,h.slope_eq,Cert.cut_smooth h,Chart.m_eq]
  unfold diff wall
  ring

structure Closeness (w : Knot) (n : ℕ) (u t e : ℝ) : Prop where
  z : |lin n w.z u - Q t| ≤ e
  p : |lin n w.p u - K t| ≤ e
  coord : ∀ i, |lin n (w.coord i) u - X i t| ≤ e
  low : 1/25 ≤ lin n w.z u
  size : |lin n w.p u| ≤ 2

theorem Closeness.beginError (h : Closeness w n u (x true F) e) (hf : Good F)
    (hs : e ≤ 1/10^6) : |w.pressure n u F| ≤ 300002*e := by
  have hr := h.p
  rw [←pressure_at hf] at hr
  have hn : 1/25 ≤ Q (x true F) := (le_trans (by norm_num) (q_range (walls hf true)).1)
  have ha := transfer hf hn h.low h.size hr h.z hs
  unfold Knot.pressure
  linarith only [ha]

theorem Closeness.endError (h : Closeness w n u t e) (hf : Good F)
    (ht : t ∈ leftBand) (hs : e ≤ 1/10^6) (hc : |w.pressure n u F| ≤ c) :
    |t-x false F| ≤ 2*c+300001*e := by
  have hp := wall_energy (left_subset ht)
  have ha := transfer hf h.low hp h.size hc (by rw [abs_sub_comm];exact h.z) hs
  apply left_error hf ht.2 (by linarith only [hp])
  rw [abs_le]
  constructor <;>linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp h.p).1,(abs_le.mp h.p).2]

theorem Closeness.massError (h : Closeness w n u t e) (hf : Good F) (j : Bool)
    (ht : |t-x j F| ≤ c) (hs : c+e ≤ 1/10000) :
    |w.value n u F - mass A F (x j F)| ≤ 2*atSize j*(c+e) := by
  have hh (i : Bool) : |lin n (w.coord i) u-X i (x j F)| ≤ c+e :=
    (abs_sub_le _ (X i t) _).trans ((add_le_add (h.coord i) ((coord_lip i).trans ht)).trans_eq (add_comm _ _))
  have ep (i : Bool) := endpoint hf i j (hh i) hs
  have hl := abs_le.mp (ep true)
  have hr := abs_le.mp (ep false)
  simp only [Knot.coord,Bool.false_eq_true,↓reduceIte] at hl hr
  change |primitive true F (lin n w.U u)-primitive false F (lin n w.W u)-
    (primitive true F (X true (x j F))-primitive false F (X false (x j F)))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

def rate (r : Bool) : ℕ := if r then 10^7 else 10^13
def bill (l : List Packet) (r : Bool) :=
  4*rate r * budget l 1 * l.length + 3*10^6*(300002+2*budget l 1)+10^10

theorem rate_eq (r : Bool) : (rate r:ℝ)=slopeFac r := by cases r <;>norm_num [rate,slopeFac]

theorem limited (l : List Packet) (r : Bool) (hb : bill l r ≤ 100*2^b) :
    (300002+2*(budget l 1:ℝ))/2^b ≤ 1/10000 := by
  have h : 3*10^6*(300002+2*budget l 1) ≤ bill l r := by unfold bill;omega
  have hh : (3:ℝ)*10^6*(300002+2*(budget l 1:ℝ)) ≤ 100*2^b := by exact_mod_cast h.trans hb
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hh,pow_pos (by norm_num : (0:ℝ)<2) b]

theorem envelope (l : List Packet) (hw : ∀ w ∈ l, w.ok r n b) (hn : (2:ℤ)^n ≤ Quartic77.Chord.M)
    (hu : |u| ≤ 1) (hf : Good F) {a v : Knot} (hj : join l a v = true)
    (ha : Closeness a n u (x true F) (1/2^(b+20))) (hv : Closeness v n u t (1/2^b))
    (ht : t ∈ leftBand) (hc : |wall (x true F)-wall t-c| ≤ 10^9/2^b)
    (hb : bill l r ≤ 100*2^b) : |Exact.S F-(c+lin n (amount l) u)| ≤ (bill l r:ℝ)/2^b := by
  have h0 := limited l r hb
  have hes : 0 < (1:ℝ)/2^b := by positivity
  have b0 : (0:ℝ) ≤ budget l 1/2^b := by positivity
  rw [show (300002+2*(budget l 1:ℝ))/2^b = 300002*(1/2^b)+2*(budget l 1/2^b) by ring] at h0
  have he : (1:ℝ)/2^b ≤ 1/10^6 := by linarith only [b0,h0]
  have h1 : (1:ℝ)/2^(b+20) = (1/2^b)/1048576 := by rw [pow_add];ring
  have h₂ := ha.beginError hf (by rw [h1];linarith only [he])
  rw [h1] at h₂
  obtain ⟨hp,hm⟩ := chain l hw hn hu hf hj (c:=1) (by rw [Nat.cast_one];linarith only [h₂,hes])
    (by linarith only [h0,hes])
  have hx := hv.endError hf ht he hp
  have hl := hv.massError hf false hx (by linarith only [h0])
  have hr := ha.massError hf true (c:=0) (by simp) (by rw [h1];linarith only [he])
  have hs := (wall_diff ht ⟨(walls hf false).1,hf.left.le⟩).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num))
  rw [h1] at hr
  simp only [atSize,Bool.false_eq_true,↓reduceIte,zero_add] at hl hr
  rw [S_as_mass hf,bill]
  push_cast
  rw [rate_eq]
  unfold diff
  rw [abs_le] at hl hr hc hs hm ⊢
  simp only [div_eq_mul_inv,one_mul] at hl hr hc hs hm hes b0 ⊢
  constructor <;>linarith only [hl.1,hl.2,hr.1,hr.2,hc.1,hc.2,hs.1,hs.2,hm.1,hm.2,hes,b0]

end
end Low77.Arc
