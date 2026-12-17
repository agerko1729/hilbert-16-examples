import Quartic75.Exterior.PKGeometry
import Quartic75.Exterior.PKContact
import Quartic75.Late.LLArcJet

/-! # Height derivatives at a fixed cubic coordinate -/
namespace PKChord.Arc
open Quartic75 LateChord.ArcSize Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1

def zl (l s : ℝ) := Move.bp l - (Move.bp l-deriv a l)*H s
def rate (l s : ℝ) := m*(zl l s/z l s-Move.bp l/b l)
def Dl (l s : ℝ) := -(q*zl l s)-k l s*(1-rate l s)

theorem z_l (ht : Good l) (s : ℝ) : HasDerivAt (fun u => z u s) (zl l s) l :=
  (b_der l).sub (((b_der l).sub ht.a_der.hasDerivAt).mul_const (H s))

theorem J_l (ht : Good l) (hs : s ∈ I) : HasDerivAt (fun u => J u s) (J l s * rate l s) l :=
  (((((z_l ht s).log (ht.z_pos hs).ne').sub ((b_der l).log (b_pos_of_scale ht.scale).ne')).const_mul m).exp)

theorem k_l (ht : Good l) (hs : s ∈ I) : HasDerivAt (fun u => k u s) (k l s*(1-rate l s)) l := by
  have h : HasDerivAt tau (tau l) l := Real.hasDerivAt_exp l
  apply (h.div (J_l ht hs) (J_pos l s).ne').congr_deriv
  unfold k
  field_simp [(J_pos l s).ne']

theorem D_l (ht : Good l) (hs : s ∈ I) : HasDerivAt (fun u => D u s) (Dl l s) l := by
  apply (((((z_l ht s).const_sub 1).const_mul q).sub_const 1).sub (k_l ht hs)).congr_deriv
  unfold Dl
  ring

theorem inv_two {x : ℝ} (h : 1/2 ≤ x) : |x⁻¹| ≤ 2 := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) h
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
  linarith only [h]

theorem q_size : |q| ≤ 13 := by rw [abs_of_pos Move.qpos]; exact Move.qmax
theorem p_size : |p| ≤ 2 := by
  change |(Data.p:ℝ)| ≤ _
  rw [abs_le]; constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]

theorem b_step (ht : Good l) : Step Move.bp l 1 1 :=
  ⟨Move.bp_size ht,_,Move.bp_size ht,Move.bp_der l⟩

theorem bjet (ht : Good l) : Jet b l 1 1 1 :=
  ⟨(abs_of_pos (b_pos_of_scale ht.scale)).le.trans (by linarith only [ht.turn.2]),
    Move.bp,b_step ht,Eventually.of_forall b_der⟩

theorem a_step (ht : Good l) : Step (deriv a) l 1 1000 :=
  ⟨ht.a_bound,_,ht.a2_bound,ht.a_der2.hasDerivAt⟩

theorem ajet (ht : Good l) : Jet a l 1 1 1000 :=
  ⟨(abs_of_pos ht.turns.pos).le.trans (by linarith only [ht.low.2]),
    deriv a,a_step ht,ht.eventually.mono fun _ h => h.a_der.hasDerivAt⟩

theorem z_abs (ht : Good l) (hs : s ∈ I) : |z l s| ≤ 1 := by
  rw [abs_of_pos (ht.z_pos hs)]
  linarith only [(ht.z_bounds hs).2]
theorem iz_abs (ht : Good l) (hs : s ∈ I) : |(z l s)⁻¹| ≤ 2 :=
  inv_two (by linarith only [(ht.z_bounds hs).1])
theorem ib_abs (ht : Good l) : |(b l)⁻¹| ≤ 2 :=
  inv_two (by linarith only [ht.turn.1])
theorem J_abs (ht : Good l) (hs : s ∈ I) : |J l s| ≤ 1 := by
  rw [abs_of_pos (J_pos l s)]; exact ht.J_le_one hs
theorem k_abs (ht : Good l) (hs : s ∈ I) : |k l s| ≤ 2 := by
  rw [abs_of_pos (k_pos l s)]; linarith only [ht.k_bound hs]
theorem H_abs (hs : s ∈ I) : |H s| ≤ 1 := by
  rw [abs_of_nonneg (H_mem hs).1]; exact (H_mem hs).2
theorem t_abs (hs : s ∈ I) : |t s| ≤ 1 := by
  rw [abs_of_nonneg (t_nn hs)]; linarith only [t_bound s]

theorem zl_step (ht : Good l) (hs : s ∈ I) : Step (fun u => zl u s) l 3 1200 :=
  ((b_step ht).sub (((b_step ht).sub (a_step ht)).mul (Step.const (H_abs hs)))).mono
    (by norm_num) (by norm_num)

theorem zjet (ht : Good l) (hs : s ∈ I) : Jet (fun u => z u s) l 1 3 1200 :=
  ⟨z_abs ht hs,_,zl_step ht hs,ht.eventually.mono fun _ hz => z_l hz s⟩

theorem rate_step (ht : Good l) (hs : s ∈ I) : Step (fun u => rate u s) l 8000 (10^7) := by
  have iz := (zjet ht hs).step.inv (ht.z_pos hs).ne' (iz_abs ht hs)
  have ib := (bjet ht).step.inv (b_pos_of_scale ht.scale).ne' (ib_abs ht)
  unfold rate
  simp only [div_eq_mul_inv]
  exact ((((zl_step ht hs).mul iz).sub ((b_step ht).mul ib)).scale m_size).mono (by norm_num) (by norm_num)

theorem Jjet (ht : Good l) (hs : s ∈ I) : Jet (fun u => J u s) l 1 (10^4) (10^9) := by
  have h := rate_step ht hs
  have hh : Step (fun u => J u s) l 1 8000 :=
    ⟨J_abs ht hs,_,(prod (J_abs ht hs) h.val).trans (by norm_num),J_l ht hs⟩
  exact ⟨hh.val,_,(hh.mul h).mono (by norm_num) (by norm_num),ht.eventually.mono fun _ hx => J_l hx hs⟩

theorem kjet (ht : Good l) (hs : s ∈ I) : Jet (fun u => k u s) l 2 (10^5) (10^9) := by
  have h := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (rate_step ht hs)
  have hh : Step (fun u => k u s) l 2 20000 :=
    ⟨k_abs ht hs,_,(prod (k_abs ht hs) h.val).trans (by norm_num),k_l ht hs⟩
  exact ⟨hh.val,_,(hh.mul h).mono (by norm_num) (by norm_num),ht.eventually.mono fun _ hx => k_l hx hs⟩

theorem Dl_step (ht : Good l) (hs : s ∈ I) : Step (fun u => Dl u s) l (10^5) (10^10) := by
  have h := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (rate_step ht hs)
  exact (((zl_step ht hs).scale q_size).neg.sub ((kjet ht hs).step.mul h)).mono (by norm_num) (by norm_num)

end
end PKChord.Arc
