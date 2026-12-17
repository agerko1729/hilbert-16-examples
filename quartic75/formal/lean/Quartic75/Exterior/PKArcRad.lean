import Quartic75.Exterior.PKArcRoot
import Quartic75.Exterior.PKArcEnds
import Quartic75.Exterior.PKArcSmooth

/-! # Radical estimates uniform up to both turns -/
namespace PKChord.Arc
open Quartic75 LateChord.ArcSize Set Filter
open Dyadic.ChordForm (delta)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "I" => Icc (0:ℝ) 1

private lemma idelta : |delta⁻¹| ≤ 1 := by
  have h := delta_range.1
  have hp : 0 < delta := by linarith only [h]
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_one hp]
  linarith only [h]

private lemma wrad : |1-p| ≤ 3 :=
  (minus (show |(1:ℝ)| ≤ 1 by norm_num) p_size).trans (by norm_num)

private lemma djet (ht : Good l) (hs : s ∈ I) :
    Jet (fun v => D v s) l 30 (10^8*t s) (10^10) := by
  have hd := Dl_step ht hs
  have hu : Step (fun v => Dl v s) l (10^8*t s) (10^10) := ⟨Dl_bound ht hs,hd.der⟩
  exact ⟨(D_s ht hs).val,_,hu,ht.eventually.mono fun _ h => D_l h hs⟩

theorem Ujet (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => t s * U v s) l 1 (10^10) (10^23) := by
  have h := Ioo_subset_Icc_self hs
  have hw : Jet (fun v => D v s / delta) l 30 (10^8*t s) (10^10) := by
    simp only [div_eq_mul_inv]
    exact ((djet ht h).mul (Jet.const idelta)).mono (by norm_num) (by simp) (by simp)
  exact weighted_root hw (t_pos hs) ((t_bound s).trans (by norm_num)) (ht.U_lower h) (ht.U_upper h)

theorem U_ll (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    |t s*Cap75.d1 (Cap75.d1 U) l s| ≤ 10^23 := by
  have h := (Ujet ht hs).second
  have he : deriv (fun v => t s*U v s) = fun v => t s*deriv (fun z => U z s) v := by
    funext v
    exact deriv_const_mul_field _
  rw [he,deriv_const_mul_field] at h
  exact h

theorem Wjet (ht : Good l) (hs : s ∈ I) :
    Jet (fun v => W v s) l 1 (10^10) (10^23) := by
  have hu := ((Jet.const wrad).add ((zjet ht hs).scale p_size)).add (kjet ht hs)
  have hv : Jet (fun v => (1-p+p*z v s+k v s)/delta) l 7 (10^8*1) (10^10) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  have h := weighted_root hv (by norm_num) le_rfl
    (le_trans (by norm_num) (ht.W_bounds hs).1) (ht.W_bounds hs).2
  simpa only [one_mul,W] using h

theorem U_s (ht : Good l) (i : Bool) : Step (U l) (y i l) 1 (10^10) := by
  have h := ht.y_mem i
  have hs := ht.y_size i
  have hy : 1/10^6 ≤ U l (y i l) := by
    have hp := ht.U_lower h
    unfold t at hp
    nlinarith only [hp,hs.1,hs.2]
  have hh : Step (fun v => D l v/delta) (y i l) 30 (10^4) := by
    simp only [div_eq_mul_inv]
    exact ((D_s ht h).mul (Step.const idelta)).mono (by norm_num) (by norm_num)
  exact root_step hh hy (ht.U_upper h)

theorem W_s (ht : Good l) (hs : s ∈ I) : Step (W l) s 1 (10^10) := by
  have hu := ((Step.const wrad).add ((z_s ht hs).scale p_size)).add (k_s ht hs)
  have hv : Step (fun v => (1-p+p*z l v+k l v)/delta) s 7 (10^4) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Step.const idelta)).mono (by norm_num) (by norm_num)
  exact root_step hv ((show (1:ℝ)/10^6 ≤ 1/10 by norm_num).trans (ht.W_bounds hs).1) (ht.W_bounds hs).2

end
end PKChord.Arc
