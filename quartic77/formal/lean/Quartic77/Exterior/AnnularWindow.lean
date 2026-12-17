import Quartic77.Exterior.AnnularCompare
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Quartic77.Exterior.AnnularPhysical
import Quartic77.Exterior.PeakWindow

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAWindow, EAImages. -/

/-! # Windows for the displacement of each annular return -/

noncomputable section
namespace Annular77
open Quartic77.Fixed Set
set_option autoImplicit false

abbrev nominalTest (j : Bool) : ℝ → ℝ := Scalar.nominal (H j)

structure WindowData (b : Bool) (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  sign : Fin n → ℝ
  abs_sign : ∀ j, |sign j| = 1
  windows : ∀ j, 554/100+1/10^6 < lo j ∧ lo j < hi j ∧ hi j < Annular77.hi b-1/10^6
  separated : ∀ {j k}, j < k → hi j < lo k
  left : ∀ j, sign j * nominalTest b (lo j) < -(1/G)
  right : ∀ j, 1/G < sign j * nominalTest b (hi j)
  slope : ∀ j h, h ∈ Icc (lo j) (hi j) → 1/G < |deriv (nominalTest b) h|

namespace WindowData
variable {n : ℕ} {b : Bool} (W : WindowData b n)

theorem launch {j : Fin n} {h : ℝ} (hh : h ∈ Icc (W.lo j) (W.hi j)) :
    h ∈ Scalar.launch b :=
  ⟨(W.windows j).1.trans_le hh.1,hh.2.trans_lt (W.windows j).2.2⟩

private theorem signed_error (j : Fin n) {x y : ℝ} (h : |x-y| ≤ 1/G) :
    -(1/G) ≤ W.sign j*x - W.sign j*y ∧ W.sign j*x - W.sign j*y ≤ 1/G := by
  rw [← abs_le, ← mul_sub, abs_mul, W.abs_sign, one_mul]
  exact h

theorem stable_window {D : ℝ → ℝ} (hd : ∀ h ∈ Scalar.launch b, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Scalar.launch b, |D h - nominalTest b h| ≤ 1/G)
    (h₁ : ∀ h ∈ Scalar.launch b, |deriv D h - deriv (nominalTest b) h| ≤ 1/G)
    (j : Fin n) :
    ∃ h ∈ Ioo (W.lo j) (W.hi j), D h = 0 ∧ deriv D h ≠ 0 ∧
      ∀ x ∈ Icc (W.lo j) (W.hi j), D x = 0 → x = h := by
  have hm := (W.windows j).2.1
  have hleft := W.signed_error j (h₀ _ (W.launch ⟨le_rfl,hm.le⟩))
  have hright := W.signed_error j (h₀ _ (W.launch ⟨hm.le,le_rfl⟩))
  have hl : W.sign j * D (W.lo j) < 0 := by linarith only [W.left j,hleft.2]
  have hr : 0 < W.sign j * D (W.hi j) := by linarith only [W.right j,hright.1]
  have hn (h) (hh : h ∈ Icc (W.lo j) (W.hi j)) : deriv D h ≠ 0 := by
    intro hz
    have he := h₁ h (W.launch hh)
    rw [hz,zero_sub,abs_neg] at he
    exact he.not_gt (W.slope j h hh)
  have hc : ContinuousOn D (Icc (W.lo j) (W.hi j)) :=
    fun h hh => (hd h (W.launch hh)).continuousAt.continuousWithinAt
  have diff {u v : ℝ} (hu : u ∈ Icc (W.lo j) (W.hi j)) (hv : v ∈ Icc (W.lo j) (W.hi j))
      (hlt : u < v) : D u ≠ D v := by
    intro he
    have sub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨x,hx,hz⟩ := exists_deriv_eq_zero hlt (hc.mono sub) he
    exact hn x (sub (Ioo_subset_Icc_self hx)) hz
  obtain ⟨h,hh,he⟩ := Peak77.exists_zero hm hc hl hr
  have hh' := Ioo_subset_Icc_self hh
  refine ⟨h,hh,he,hn h hh',?_⟩
  intro x hx hz
  rcases lt_trichotomy x h with hlt|eq|hlt
  · exact ((diff hx hh' hlt) (hz.trans he.symm)).elim
  · exact eq
  · exact ((diff hh' hx hlt) (he.trans hz.symm)).elim

end WindowData
open Filter
open scoped Topology

namespace Scalar
variable {b : Bool} {n : ℕ} {H : Bool → ℝ → ℝ → ℝ}

/-- The unique fixed point in a prescribed closed window. -/
structure Fixed (W : WindowData b n) (H : Bool → ℝ → ℝ → ℝ) (j : Fin n) (x : ℝ) : Prop where
  window : x ∈ Ioo (W.lo j) (W.hi j)
  fixed : ret H x = x
  strict : HasStrictDerivAt (ret H) (deriv (ret H) x) x
  pos : 0 < deriv (ret H) x
  ne : deriv (ret H) x ≠ 1
  unique : ∀ y ∈ Icc (W.lo j) (W.hi j), ret H y = y → y = x

theorem Fixed.mem {W : WindowData b n} {j : Fin n} {x : ℝ} (hx : Fixed W H j x) : x ∈ launch b :=
  W.launch (Ioo_subset_Icc_self hx.window)

theorem fixed_points (W : WindowData b n) (C : Bounds b H) (he : ∀ x ∈ launch b, nominal H x = nominalTest b x) :
    ∃ q : Fin n → ℝ, Function.Injective q ∧ ∀ j, Fixed W H j (q j) := by
  have hd (x) (hx : x ∈ launch b) := (disp_smooth C hx).differentiableAt_one
  have h₀ (x) (hx : x ∈ launch b) : |disp H x - nominalTest b x| ≤ 1/G := by
    rw [← he x hx]
    exact value_error_le C hx
  have h₁ (x) (hx : x ∈ launch b) : |deriv (disp H) x - deriv (nominalTest b) x| ≤ 1/G := by
    have hn : nominal H =ᶠ[𝓝 x] nominalTest b := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) he
    rw [← hn.deriv_eq]
    exact slope_error_le C hx
  choose q hw hz hs hu using W.stable_window hd h₀ h₁
  have ha : StrictMono q := fun j k hjk => (hw j).2.trans ((W.separated hjk).trans (hw k).1)
  refine ⟨q,ha.injective,?_⟩
  intro j
  have hm : q j ∈ launch b := W.launch (Ioo_subset_Icc_self (hw j))
  have hq : ret H (q j) = q j := by
    have h := (div_eq_iff Center77.rho_pos.ne').mp (hz j)
    exact sub_eq_zero.mp (h.trans (zero_mul _))
  refine ⟨hw j,hq,(ret_smooth C hm).hasStrictDerivAt (by norm_num),ret_pos C hm,?_,?_⟩
  · intro hz'
    apply hs j
    rw [(disp_deriv C hm).deriv, ← (ret_deriv C hm).deriv,hz',sub_self,zero_div]
  · intro x hx he'
    apply hu j x hx
    rw [disp,he',sub_self,zero_div]

end Scalar

end Annular77
end

/-! # Physical images from the two half-annuli -/
namespace Annular77
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {m n : ℕ}

structure AnnulusImage (W : WindowData j n) (i : Fin n) (Γ : Set Plane) : Prop where
  cycle : Γ ∈ hyperbolicCycles field
  side : ∀ p ∈ Γ, (if j then 0 < p.2 else p.2 < 0) ∧ Chart.ellipse p < 0
  height : ∀ p ∈ Γ, Chart.energy p ∈ Ioo (-53) (-5)
  window : ∃ h ∈ Ioo (W.lo i) (W.hi i), (Physical.line j).mark h ∈ Γ ∧
    ∀ p ∈ Γ, |Chart.energy p - Chart.energy ((Physical.line j).mark h)| ≤ tiny

theorem AnnulusImage.nonempty {W : WindowData j n} {i : Fin n} {Γ : Set Plane}
    (v : AnnulusImage W i Γ) : Γ.Nonempty := by
  obtain ⟨h,_,hp,_⟩ := v.window
  exact ⟨_,hp⟩

theorem side_images (W : WindowData j n) (C : Scalar.Bounds j (H j)) :
    ∃ v : Fin n → Set Plane, Function.Injective v ∧ ∀ i, AnnulusImage W i (v i) ∧
      ∃ x, ∃ hx : Scalar.Fixed W (H j) i x,
        v i = ((Physical.band C).segment x hx.mem).trace := by
  obtain ⟨q,hq,hf⟩ := Scalar.fixed_points W C (fun _ _ => rfl)
  let B := Physical.band C
  obtain ⟨v,hv,hm⟩ := Peak77.band_traces B q hq (fun i =>
    ⟨(hf i).mem,(hf i).fixed,_,(hf i).strict,(hf i).pos,(hf i).ne⟩)
  refine ⟨v,hv,?_⟩
  intro i
  obtain ⟨hcycle,heq⟩ := hm i
  refine ⟨⟨hcycle,?_,?_,?_⟩,q i,hf i,heq⟩
  · rw [heq]
    rintro _ ⟨t,ht,rfl⟩
    exact Physical.band_side C (hf i).mem ⟨ht.1,ht.2.le⟩
  · rw [heq]
    rintro _ ⟨t,ht,rfl⟩
    exact Physical.band_height C (hf i).mem ⟨ht.1,ht.2.le⟩
  · rw [heq]
    refine ⟨q i,(hf i).window,B.mark_mem (hf i).mem (hf i).fixed,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact Physical.band_energy C (hf i).mem ⟨ht.1,ht.2.le⟩

theorem AnnulusImage.different {L : WindowData false m} {U : WindowData true n}
    {i : Fin m} {k : Fin n} {Γ Γ' : Set Plane}
    (hl : AnnulusImage L i Γ) (hu : AnnulusImage U k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  have h₁ : p.2 < 0 := (hl.side p hp).1
  have h₂ : 0 < p.2 := (hu.side p (he ▸ hp)).1
  exact h₁.not_gt h₂

theorem AnnulusImage.separated_peak {b : Bool} {W : WindowData j n} {U : Peak77.WindowData b m}
    {i : Fin n} {k : Fin m} {Γ Γ' : Set Plane}
    (hl : AnnulusImage W i Γ) (hu : Peak77.PeakImage U k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  linarith only [(hl.height p hp).2,(hu.height p (he ▸ hp)).1]

end
end Annular77
