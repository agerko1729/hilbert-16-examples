import Quartic75.Center.WCPotential
import Quartic75.Center.WCIntegrandBase

/-!
# The two integrals for the wide chord

The z integral runs from the right wall contact to the left one.
Its primitive on the level is the oval potential minus the base
term. The endpoint contributions of the base term cancel those
subtracted on the wall.
-/

namespace WideChord
open Quartic75 Dyadic Set Filter MeasureTheory
open Dyadic.ChordForm (height wallU wallW wallPsi delta)
open Cap75.Nominal.Oval (potential)
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {x z b : ℝ}

theorem central_contacts (hb : b ∈ right) : Center75.Nominal.Contacts (h b) (A b) b := by
  have hx := av hb
  have hxi : 3/1000 < Center75.xi ∧ Center75.xi < 1/200 := ChordForm.xi_range
  have he : Chart.T - h b = f b := by unfold h; ring
  exact ⟨by linarith only [hx.2,hxi.1],by linarith only [hb.1,hxi.2],
    ⟨Q_pos (left_sub hx),K_pos (left_sub hx)⟩,⟨Q_pos (right_sub hb),K_pos (right_sub hb)⟩,
    (a_eq hb).trans he.symm,he.symm⟩

private theorem wall_reduction (hb : b ∈ right) :
    (∫ t in A b..b, wall t) = (∫ t in A b..b, wallPsi t) +
      base (wallU (A b)) (wallW (A b)) - base (wallU b) (wallW b) := by
  have hm := (left_lt (av hb) hb).le
  have sub : uIcc (A b) b ⊆ domain := by
    rw [uIcc_of_le hm]
    exact Icc_subset_Ioo (left_sub (av hb)).1 (right_sub hb).2
  have i₁ : IntervalIntegrable wallPsi volume (A b) b := ContinuousOn.intervalIntegrable
    (fun t ht => (Center75.Nominal.wall_cont (Q_pos (sub ht)) (K_pos (sub ht))).continuousWithinAt)
  have i₂ : IntervalIntegrable wall volume (A b) b :=
    (wall_cont.mono sub).intervalIntegrable
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => wall_base_deriv (Q_pos (sub ht)) (K_pos (sub ht)) (f_der (sub ht)).deriv)
    (i₁.sub i₂)
  rw [intervalIntegral.integral_sub i₁ i₂] at hs
  linarith only [hs]

private theorem level_conics (hz : z ∈ span) (hb : b ∈ right) :
    Aux.Q (u z b) (w z b) = z ∧ Aux.K (u z b) (w z b) = k z b := by
  have hd := ChordForm.delta_pos.ne'
  unfold Aux.Q Aux.K
  rw [u_sq hz hb,w_sq hz hb]
  constructor <;> field_simp <;> unfold delta <;> ring

private theorem level_eq (hz : z ∈ span) (hb : b ∈ right) :
    height (u z b) (w z b) = f b := by
  rw [height,(level_conics hz hb).1,(level_conics hz hb).2,k,Real.log_exp,
    mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring

private theorem matches_wall (hx : x ∈ domain) (hf : f x = f b) :
    u (Q x) b = wallU x ∧ w (Q x) b = wallW x := by
  have he : k (Q x) b = K x := by
    rw [k,← hf]
    change Real.exp (Chart.m * (Real.log (Q x) + Real.log (K x)/Chart.m - Real.log (Q x))) = _
    rw [add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log (K_pos hx)]
  have H : (Data.q:ℝ) * (1-Q x) - 1 + K x = (wallU x)^2*delta ∧
      1-(Data.p:ℝ)*(1-Q x)-K x = (wallW x)^2*delta := by
    change (Data.q:ℝ)*(1-Aux.Q (wallU x) (wallW x))-1 + Aux.K (wallU x) (wallW x) = _ ∧
      1-(Data.p:ℝ)*(1-Aux.Q (wallU x) (wallW x)) - Aux.K (wallU x) (wallW x) = _
    unfold Aux.Q Aux.K delta
    constructor <;> ring
  unfold u w
  rw [he,H.1,H.2,mul_div_cancel_right₀ _ ChordForm.delta_pos.ne',
    mul_div_cancel_right₀ _ ChordForm.delta_pos.ne',Real.sqrt_sq (wallU_pos hx).le,
    Real.sqrt_sq_eq_abs,abs_of_neg (wallW_neg hx),neg_neg]
  exact ⟨rfl,rfl⟩

private theorem along_arc {p : ℝ → ℝ → ℝ} (hp : ContDiffAt ℝ 2 (Function.uncurry p) (z,b)) :
    DifferentiableAt ℝ (fun t => p t b) z :=
  (hp.comp (f := fun t : ℝ => (t,b)) z (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by norm_num)

private theorem arc_potential (hz : z ∈ span) (hb : b ∈ right) :
    HasDerivAt (fun t => potential (f b) (u t b) (w t b) - base (u t b) (w t b))
      (arc z b) z := by
  have hu := (along_arc (u_smooth hz hb)).hasDerivAt
  have hw := (along_arc (w_smooth hz hb)).hasDerivAt
  obtain ⟨eq,ek⟩ := level_conics hz hb
  have qpos : 0 < Aux.Q (u z b) (w z b) := by rw [eq]; exact lt_trans (by norm_num) hz.1
  have kpos : 0 < Aux.K (u z b) (w z b) := by rw [ek]; exact Real.exp_pos _
  have hn : ∀ᶠ t in 𝓝 z, t ∈ span := isOpen_Ioo.mem_nhds hz
  have hd := (ChordForm.height_deriv hu hw qpos.ne' kpos.ne').unique
    ((hasDerivAt_const z (f b)).congr_of_eventuallyEq (hn.mono (fun _ ht => level_eq ht hb)))
  have hq := (ChordForm.Q_deriv hu hw).unique
    ((hasDerivAt_id' z).congr_of_eventuallyEq (hn.mono (fun _ ht => (level_conics ht hb).1)))
  have he := level_base_deriv hu hw qpos kpos (level_eq hz hb) hd hq
  simpa only [eq,ek,arc] using he

/-- Both integrals are the positive limiting chord test for the
    logarithmic deficit h(b). -/
theorem nominal (hb : b ∈ right) : I b = Center75.Nominal.test (h b) := by
  have hm := (ordered (av hb) hb).le
  have sub : uIcc (Q b) (Q (A b)) ⊆ span := by
    rw [uIcc_of_le hm]
    exact Icc_subset_Ioo (Q_right hb).1 (Q_left (av hb)).2
  have hi : IntervalIntegrable (fun z => arc z b) volume (Q b) (Q (A b)) :=
    ((arc_cont hb).mono sub).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => arc_potential (sub hz) hb) hi
  have el := matches_wall (left_sub (av hb)) (a_eq hb)
  have er := matches_wall (right_sub hb) rfl
  rw [I,wall_reduction hb,he,el.1,el.2,er.1,er.2,(central_contacts hb).test_eq,
    Center75.Nominal.boundary,show Chart.T - h b = f b by unfold h; ring]
  ring

#print axioms nominal
end
end WideChord

