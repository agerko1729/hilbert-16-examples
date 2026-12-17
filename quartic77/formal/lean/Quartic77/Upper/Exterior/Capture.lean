import Quartic77.Upper.Exterior.RingGap
import Quartic77.Exterior.Count

/-!
# Upper counts on the exterior sections

The signed gaps exclude further annular fixed points in the launch band.
On each peak we give the count in terms of the remaining exclusion for
the nominal period. Capture is stated for orbit images in physical time.
-/
namespace Annular77
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {b : Bool} {h : ℝ}

theorem Scalar.near_test (hx : h ∈ launch b) (he : ret (H b) h = h) :
    |Ring77.test (-h)| ≤ 1 := by
  have hd := value_error_le (bounds b) hx
  rw [disp,he,sub_self,zero_div,zero_sub,abs_neg] at hd
  change |nominalTest b h| ≤ 1/G at hd
  have hh : nominalTest b h = Nominal.test b h := Nominal.period (launch_subset hx)
  have hi : 1/G ≤ 1 := by
    apply (div_le_iff₀ G_pos).mpr
    linarith only [G_ge 0 (by decide)]
  rw [hh] at hd
  exact le_trans (by cases b <;> simpa only [Nominal.test,Bool.false_eq_true,↓reduceIte,abs_neg] using hd) hi

theorem Scalar.in_window (hx : h ∈ launch b) (he : ret (H b) h = h) :
    ∃ i : Fin 3, h ∈ Icc ((Ring77.certified b).lo i) ((Ring77.certified b).hi i) := by
  have hf : -h ∈ Ring77.band := by
    have he' := launch_subset hx
    change 554/100 < h ∧ h < 30 at he'
    constructor <;> linarith only [he'.1,he'.2]
  obtain ⟨i,hi⟩ := Ring77.Upper.small_period hf (near_test hx he)
  refine ⟨i,?_⟩
  change -Ring77.right i ≤ h ∧ h ≤ -Ring77.left i
  constructor <;> linarith only [hi.1,hi.2]

def traces (b : Bool) : Set (Set Plane) :=
  {Γ | ∃ x, ∃ hx : x ∈ Scalar.launch b, Scalar.ret (H b) x = x ∧
    Γ = ((Physical.band (bounds b)).segment x hx).trace}

theorem traces_encard (b : Bool) : (traces b).encard = 3 := by
  obtain ⟨v,hv,hw⟩ := side_images (Ring77.certified b) (bounds b)
  have hr : traces b = range v := by
    ext Γ
    constructor
    · rintro ⟨x,hx,he,rfl⟩
      obtain ⟨i,hi⟩ := Scalar.in_window hx he
      obtain ⟨y,hy,hm⟩ := (hw i).2
      have hz := hy.unique x hi he
      subst x
      exact ⟨i,hm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨x,hx,hm⟩ := (hw i).2
      exact ⟨x,hx.mem,hx.fixed,hm⟩
  rw [hr,← image_univ,hv.encard_image,encard_univ]
  simp

end
end Annular77

namespace Peak77
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {b : Bool} {h : ℝ} {n : ℕ}

theorem Scalar.near_test (hx : h ∈ launch b) (he : ret (H b) h = h) :
    |Nominal.test b h| ≤ 1/G := by
  have hd := value_error_le (bounds b) hx
  rw [disp,he,sub_self,zero_div,zero_sub,abs_neg] at hd
  have hh : nominal (H b) h = Nominal.test b h := Nominal.period (launch_subset hx)
  rwa [hh] at hd

def WindowData.Exhaustive (W : WindowData b n) : Prop :=
  ∀ h ∈ Scalar.launch b, |Nominal.test b h| ≤ 1/G → ∃ i : Fin n, h ∈ Icc (W.lo i) (W.hi i)

def traces (b : Bool) : Set (Set Plane) :=
  {Γ | ∃ x, ∃ hx : x ∈ Scalar.launch b, Scalar.ret (H b) x = x ∧
    Γ = ((Physical.band (bounds b)).segment x hx).trace}

theorem traces_encard (W : WindowData b n) (hc : W.Exhaustive) : (traces b).encard = n := by
  obtain ⟨v,hv,hw⟩ := side_images W (bounds b)
  have hr : traces b = range v := by
    ext Γ
    constructor
    · rintro ⟨x,hx,he,rfl⟩
      obtain ⟨i,hi⟩ := hc x hx (Scalar.near_test hx he)
      obtain ⟨y,hy,hm⟩ := (hw i).2
      have hz := hy.unique x hi he
      subst x
      exact ⟨i,hm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨x,hx,hm⟩ := (hw i).2
      exact ⟨x,hx.mem,hx.fixed,hm⟩
  rw [hr,← image_univ,hv.encard_image,encard_univ]
  simp

end
end Peak77

namespace Quartic77.Upper.Exterior
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false

def regular : Set (Set Plane) :=
  (Peak77.traces false ∪ Peak77.traces true) ∪ (Annular77.traces false ∪ Annular77.traces true)

theorem count_regular (C : Quartic77.Exterior.Certificates)
    (h₁ : C.lower.Exhaustive) (h₂ : C.upper.Exhaustive) :
    regular.encard ≤ 15 := by
  unfold regular
  refine (encard_union_le _ _).trans ((add_le_add (encard_union_le _ _) (encard_union_le _ _)).trans ?_)
  rw [Peak77.traces_encard C.lower h₁,Peak77.traces_encard C.upper h₂,
    Annular77.traces_encard,Annular77.traces_encard]
  norm_num

#print axioms Annular77.traces_encard

end
end Quartic77.Upper.Exterior
