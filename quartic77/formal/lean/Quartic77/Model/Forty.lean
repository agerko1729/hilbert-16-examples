import Quartic77.Model.Checks
import Quartic77.Model.Transfer

/-!
# Forty simple zeros tagged by side of the cut and section energy

The displacement in each window uses its own argument and scale.
Energy is measured from tangency. The formulas use squared arguments
so that no square root or inverse chart is required for separation.
-/

namespace Quartic77.Tangency
open Set

abbrev Index := (Fin 20) ⊕ ((Bool × Fin 9) ⊕ Bool)

theorem card_index : Fintype.card Index = 40 := by simp [Index]

def window : Index → Window
  | .inl i => ordinaryWindow i
  | .inr (.inl (_,i)) => innerWindow i
  | .inr (.inr _) => outerWindow

def side : Index → Bool
  | .inl _ => true
  | .inr (.inl (s,_)) => s
  | .inr (.inr s) => s

def energy (q : ℝ) : Index → ℝ → ℝ
  | .inl _, x => q^2*x^2
  | .inr (.inl _), x => -(q^2*x^2)
  | .inr (.inr _), x => -(q*x^2)

/-- For the lower side this compares to the negative of the scaled
displacement. On the ordinary window only the upper side is used. -/
noncomputable def model (D C : ℝ) : Index → (ℝ → ℝ)
  | .inl _ => ordinary D
  | .inr (.inl _) => inner D
  | .inr (.inr _) => outer D C

theorem tests {D C : ℝ} (h : Range D C) (i : Index) :
    Tests (window i) (model D C i) := by
  rcases i with i | ⟨s,i⟩ | s
  · exact ordinary_tests i h.dl
  · exact inner_tests i h.dl
  · exact outer_tests h

private theorem ev_analytic (p : List ℤ) (x : ℝ) : AnalyticAt ℝ (IntPoly.eval p) x := by
  induction p with
  | nil => exact analyticAt_const
  | cons a p ih => exact analyticAt_const.add (analyticAt_id.mul ih)

private theorem period_analytic (p : List ℤ) (den : ℤ) (D x : ℝ) :
    AnalyticAt ℝ (period p den D) x := by
  have h : AnalyticAt ℝ (fun x => 21*x) x := analyticAt_const.mul analyticAt_id
  have he := (ev_analytic p (21*x)).comp h
  exact (analyticAt_const.mul he).mul analyticAt_const

theorem analytic (D C : ℝ) (i : Index) (x : ℝ) : AnalyticAt ℝ (model D C i) x := by
  rcases i with i | ⟨s,i⟩ | s
  · exact period_analytic pNum pDen D x
  · exact period_analytic hNum hDen D x
  · exact (analyticAt_id.pow 21).mul
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2)))

theorem argument_range {i : Index} {x : ℝ}
    (hx : x ∈ Icc (window i).left (window i).right) : 1/25 < x ∧ x < 4 := by
  rcases i with i | ⟨s,i⟩ | s
  · exact ⟨(ordinary_domain i).1.trans_le hx.1,
      (hx.2.trans_lt (ordinary_domain i).2).trans (by norm_num)⟩
  · exact ⟨(inner_domain i).1.trans_le hx.1,hx.2.trans_lt (inner_domain i).2⟩
  · change x ∈ Icc outerWindow.left outerWindow.right at hx
    rw [outer_endpoints.1,outer_endpoints.2.1] at hx
    constructor <;> linarith only [hx.1,hx.2]

private theorem index_eq {n : ℕ} (w : Fin n → Window)
    (hw : ∀ {i j}, i < j → (w i).right < (w j).left)
    {i j : Fin n} {u v : ℝ} (hu : u ∈ Icc (w i).left (w i).right)
    (hv : v ∈ Icc (w j).left (w j).right) (he : u = v) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((hu.2.trans_lt ((hw h).trans_le hv.1)).ne he).elim
  · exact h
  · exact ((hv.2.trans_lt ((hw h).trans_le hu.1)).ne he.symm).elim

private theorem separate_scales {q u v : ℝ} (hq : 0 < q) (hq' : q < 1/100)
    (hu : 1/25 < u ∧ u < 4) (hv : v ∈ Icc outerWindow.left outerWindow.right) :
    q^2*u^2 < q*v^2 := by
  rw [outer_endpoints.1] at hv
  have ubd : u^2 ≤ 16 := by nlinarith only [hu.1,hu.2]
  have vbd : 1/4 < v^2 := by nlinarith only [hv.1]
  have h : q*u^2 < v^2 := by
    linarith only [mul_le_mul_of_nonneg_left ubd hq.le,hq',vbd]
  rw [pow_two q,mul_assoc]
  exact mul_lt_mul_of_pos_left h hq

/-- Disjointness uses only the geometry of the windows. -/
theorem tag_separates {q : ℝ} (hq : 0 < q) (hq' : q < 1/100)
    {i j : Index} {u v : ℝ}
    (hu : u ∈ Icc (window i).left (window i).right)
    (hv : v ∈ Icc (window j).left (window j).right)
    (hs : side i = side j) (he : energy q i u = energy q j v) : i = j := by
  have a := argument_range hu
  have b := argument_range hv
  have u0 : 0 < u := lt_trans (by norm_num) a.1
  have v0 : 0 < v := lt_trans (by norm_num) b.1
  have equalArg (h : q^2*u^2 = q^2*v^2) : u = v := by
    have hh := mul_left_cancel₀ (pow_ne_zero 2 hq.ne') h
    nlinarith only [hh,u0,v0]
  have up : 0 < q^2*u^2 := by positivity
  have vp : 0 < q^2*v^2 := by positivity
  have up' : 0 < q*u^2 := by positivity
  have vp' : 0 < q*v^2 := by positivity
  rcases i with i | ⟨s,i⟩ | s <;> rcases j with j | ⟨t,j⟩ | t <;>
    simp only [side] at hs <;> simp only [energy] at he
  · rw [index_eq ordinaryWindow ordinary_separated hu hv (equalArg he)]
  · linarith only [up,vp,he]
  · linarith only [up,vp',he]
  · linarith only [up,vp,he]
  · rw [hs,index_eq innerWindow inner_separated hu hv (equalArg (neg_inj.mp he))]
  · exact ((separate_scales hq hq' a hv).ne (neg_inj.mp he)).elim
  · linarith only [up',vp,he]
  · exact ((separate_scales hq hq' b hu).ne (neg_inj.mp he.symm)).elim
  · rw [hs]

/-- Forty distinct section labels for any normalized displacements
satisfying the value and slope tests. An analytic displacement has
order one at each of the indicated zeros by Simple.order_one. -/
theorem forty_transfer {D C q : ℝ} (h : Range D C) (hq : 0 < q) (hq' : q < 1/100)
    (A : Index → ℝ → ℝ) (ha : ∀ i, Close (window i) (model D C i) (A i)) :
    ∃ r : Index → ℝ, Function.Injective (fun i => (side i,energy q i (r i))) ∧
      ∀ i, Simple (window i) (A i) (r i) := by
  choose r hr using fun i => (tests h i).transfer (ha i)
  refine ⟨r,?_,hr⟩
  intro i j he
  exact tag_separates hq hq' (Ioo_subset_Icc_self (hr i).inside)
    (Ioo_subset_Icc_self (hr j).inside) (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- The model bound requires no assumptions on the existence of zeros
or on the returns of a vector field. -/
theorem forty_models {D C q : ℝ} (h : Range D C) (hq : 0 < q) (hq' : q < 1/100) :
    ∃ r : Index → ℝ, Function.Injective (fun i => (side i,energy q i (r i))) ∧
      ∀ i, Simple (window i) (model D C i) (r i) ∧ analyticOrderAt (model D C i) (r i) = 1 := by
  obtain ⟨r,hr,hz⟩ := forty_transfer h hq hq' (model D C) (fun i => (tests h i).close_self)
  exact ⟨r,hr,fun i => ⟨hz i,(hz i).order_one (analytic D C i _)⟩⟩

/-- One literal instance of the model theorem with forty labelled simple
zeros. The coefficients here refer only to the model. -/
theorem forty_example :
    ∃ r : Index → ℝ, Function.Injective (fun i => (side i,energy (1/10^16) i (r i))) ∧
      ∀ i, Simple (window i) (model 3067190 7225885 i) (r i) ∧
        analyticOrderAt (model 3067190 7225885 i) (r i) = 1 :=
  forty_models ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩ (by norm_num) (by norm_num)

end Quartic77.Tangency
