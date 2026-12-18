import Quartic77.Upper.Chord.WGraph
import Quartic77.Upper.Chord.WPressure
import Quartic77.Model.Leibniz

/-! # Displacement on the extended chord -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

def omega (x : ℝ) := B x wall + A x wall * Fx x wall
def E (h x : ℝ) := omega x - B x (Y h x)
def pot (h x : ℝ) := Cap77.Nominal.Oval.potential (Chart.T-h)
  (Fixed.Aux.U x (Y h x)) (Fixed.Aux.W x (Y h x))

variable {h x : ℝ}

theorem Near.omega_smooth (hn : Near x wall) : ContDiffAt ℝ 1 omega x := by
  have ht := hn.smooth.2.1.add (hn.smooth.1.mul hn.smooth.2.2)
  exact ht.comp (f := fun x => (x,wall)) x (by fun_prop)

theorem Rect.B_smooth (e : Rect h x) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ => B z.2 (Y z.1 z.2)) (h,x) :=
  e.patch.near.smooth.2.1.comp (f := fun z : ℝ × ℝ => (z.2,Y z.1 z.2)) (h,x)
    (contDiffAt_snd.prodMk e.smooth)

theorem Rect.E_smooth (e : Rect h x) : ContDiffAt ℝ 1 (uncurry E) (h,x) :=
  ((patch_wall e.2.le).near.omega_smooth.comp (f := Prod.snd) (h,x) contDiffAt_snd).sub e.B_smooth

theorem Rect.pot_deriv (e : Rect h x) :
    HasDerivAt (pot h) (B x (Y h x)) x := by
  let y := Y h x
  let b := -Fx x y / Fy x y
  have hn := e.patch.near
  have h₀ : Fx x y * 1 + Fy x y*b = 0 := by
    have hy : Fy x y ≠ 0 := hn.Fn
    unfold b; field_simp;ring
  have hu : HasDerivAt (fun t => Fixed.Aux.U t (Y h t)) (Fixed.Aux.U 1 b) x :=
    ((hasDerivAt_id' x).const_mul _).sub (e.horizontal.const_mul _)
  have hw : HasDerivAt (fun t => Fixed.Aux.W t (Y h t)) (Fixed.Aux.W 1 b) x :=
    ((hasDerivAt_id' x).const_mul _).add (e.horizontal.const_mul _)
  have hd := (df_eq 1 b hn.chart.1.ne' hn.chart.2.1.ne').trans h₀
  have ht := Cap77.Nominal.Oval.potential_deriv x hu hw hn.chart.1 hn.chart.2.1 e.solution.2 hd
  apply ht.congr_deriv
  rw [hn.psi 1 b,h₀,one_mul,mul_zero,add_zero]

theorem endwall (hh : h ∈ band) (b : Bool) : Y h (endpt b h) = wall := by
  have hs : Rect h (endpt b h) :=
    ⟨by rw [abs_of_pos hh.1]; exact hh.2,half_small (endpt_mem hh b)⟩
  exact hs.wall (endpt_level hh b)

theorem leftwall (hh : h ∈ band) : Y h (L h) = wall := endwall hh false
theorem rightwall (hh : h ∈ band) : Y h (R h) = wall := endwall hh true

theorem local_eq (hh : h ∈ band) : test h = Leibniz.integral L R E h := by
  have he := endpoints hh
  have hab := he.contacts.ab.le
  have hw : IntervalIntegrable omega volume (L h) (R h) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact fun x hx => (patch_wall (he.small hx).le).near.omega_smooth.continuousAt.continuousWithinAt
  have hb : IntervalIntegrable (fun x => B x (Y h x)) volume (L h) (R h) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x hx
    exact ((rect_chord hh hx).B_smooth.comp (f := fun t => (h,t)) x
      (by fun_prop)).continuousAt.continuousWithinAt
  have hb' : (∫ x in L h..R h, B x (Y h x)) = pot h (R h) - pot h (L h) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hb
    rw [uIcc_of_le hab]
    exact fun _ hx => (rect_chord hh hx).pot_deriv
  have hw' : (∫ x in L h..R h, ChordForm.wallPsi x) = ∫ x in L h..R h, omega x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun _ hx => (patch_wall (he.small hx).le).near.wall_psi
  rw [he.contacts.test_eq,boundary,hw',Leibniz.integral]
  unfold E
  rw [intervalIntegral.integral_sub hw hb,hb']
  unfold pot
  rw [leftwall hh,rightwall hh]
  unfold ChordForm.wallU ChordForm.wallW wall
  ring

theorem endpoint_term (hh : h ∈ band) (b : Bool) :
    deriv (endpt b) h * E h (endpt b h) = -A (endpt b h) wall := by
  rw [E,omega,endwall hh b,add_sub_cancel_left]
  linear_combination A (endpt b h) wall * endpt_speed hh b

theorem local_deriv (hh : h ∈ band) : HasDerivAt test
    (-A (R h) wall + A (L h) wall + Leibniz.integral L R (Cap77.d1 E) h) h := by
  have hr : ∀ᶠ y in 𝓝 h, y ∈ band := isOpen_Ioo.mem_nhds hh
  have hreg : ∀ᶠ y in 𝓝 h, Leibniz.Regular L R E y := by
    filter_upwards [hr] with z hz
    exact ⟨endpt_smooth hz false,endpt_smooth hz true,(endpoints hz).contacts.ab.le,
      fun _ ht => (rect_chord hz ht).E_smooth⟩
  have he : test =ᶠ[𝓝 h] Leibniz.integral L R E := hr.mono (fun _ hy => local_eq hy)
  have hd := (Leibniz.hasDerivAt hreg).congr_of_eventuallyEq he
  have h₁ : deriv L h * E h (L h) = -A (L h) wall := endpoint_term hh false
  have h₂ : deriv R h * E h (R h) = -A (R h) wall := endpoint_term hh true
  rwa [h₁,h₂,sub_neg_eq_add] at hd


end
end Quartic77.Chord.Wide
