import Quartic75.Exterior.PKArcRad

/-! # Bounds on the two terms of the peak density -/
namespace PKChord.Arc
open Quartic75 LateChord.ArcSize Set Function
open Dyadic.ChordForm (H₁ H₂)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}

def part (l s : ℝ) := wTerm l s - uTerm l s
private def common (l s : ℝ) := 6*(b l-a l)*J l s/(z l s)^2

private lemma Hjet {a b c : ℝ} (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Jet (fun u => Dyadic.ChordForm.H a b c (z u s)) l (2*10^4) (10^5) (10^8) := by
  have hz := zjet ht hs
  have h := ((Jet.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add (hz.sq.scale (prod m2 hc))
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

private lemma common_jet (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1) :
    Jet (fun v => common v s) l 50 (10^6) (10^11) := by
  have h := (((bjet ht).sub (ajet ht)).scale (show |(6:ℝ)| ≤ 6 by norm_num)).mul (Jjet ht hs)
  have hk := ((zjet ht hs).inv (ht.z_pos hs).ne' (iz_abs ht hs)).sq
  unfold common
  simp only [div_eq_mul_inv,← inv_pow]
  exact (h.mul hk).mono (by norm_num) (by norm_num) (by norm_num)

theorem uj (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => uTerm v s) l (10^6) (10^17) (10^30) := by
  have he : (fun v => uTerm v s) = (fun v => common v s*H₂ (z v s)*(t s*U v s)) := by
    funext v
    unfold uTerm weight common
    ring
  have h := Ioo_subset_Icc_self hs
  rw [he]
  exact (((common_jet ht h).mul (Hjet ht h a3_size a4_size a5_size)).mul (Ujet ht hs)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem wj (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => wTerm v s) l (10^6) (10^17) (10^30) := by
  have he : (fun v => wTerm v s) = (fun v => common v s*H₁ (z v s)*(t s*W v s)) := by
    funext v
    unfold wTerm weight common
    ring
  have h := Ioo_subset_Icc_self hs
  rw [he]
  have hw := (Wjet ht h).scale (t_abs h)
  exact (((common_jet ht h).mul (Hjet ht h a0_size a1_size a2_size)).mul hw).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem sym_jet (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => density true v s) l (10^7) (10^18) (10^31) :=
  ((uj ht hs).scale (show |(2:ℝ)| ≤ 2 by norm_num)).mono (by norm_num) (by norm_num) (by norm_num)

theorem part_jet (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => part v s) l (10^7) (10^18) (10^31) :=
  ((wj ht hs).sub (uj ht hs)).mono (by norm_num) (by norm_num) (by norm_num)

private lemma Hstep {a b c : ℝ} (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Step (fun v => Dyadic.ChordForm.H a b c (z l v)) s (2*10^4) (2*10^4) := by
  have hz := z_s ht hs
  have h := ((Step.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add (hz.sq.scale (prod m2 hc))
  exact h.mono (by norm_num) (by norm_num)

private lemma weight_s (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1) : Step (weight l) s 50 (10^6) := by
  have h := ((t_s hs).scale (prod (show |(6:ℝ)| ≤ 6 by norm_num) (span_size ht))).mul (J_s ht hs)
  have hk := ((z_s ht hs).inv (ht.z_pos hs).ne' (iz_abs ht hs)).sq
  unfold weight
  simp only [div_eq_mul_inv,← inv_pow]
  exact (h.mul hk).mono (by norm_num) (by norm_num)

theorem part_tip (ht : Good l) (i : Bool) : |Cap75.d2 part l (y i l)| ≤ 10^17 := by
  have hs := ht.y_mem i
  have h := weight_s ht hs
  have hw := (h.mul (Hstep ht hs a0_size a1_size a2_size)).mul (W_s ht hs)
  have hu := (h.mul (Hstep ht hs a3_size a4_size a5_size)).mul (U_s ht i)
  exact (hw.sub hu).first.trans (by norm_num)

end
end PKChord.Arc
