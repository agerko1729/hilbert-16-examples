import Quartic77.Model.Contacts

/-! # Regularity of the two moving contacts -/
namespace Quartic77.Chord
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function
open scoped Topology
noncomputable section

/-- An implicit solution selected by uniqueness on an open interval. -/
theorem solution_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} {U : E → ℝ} {p : E} {J : Set ℝ} {d : ℝ}
    (hf : ContDiffAt ℝ 1 f (p,U p)) (hg : HasDerivAt (fun y => f (p,y)) d (U p))
    (hd : d ≠ 0) (hj : J ∈ 𝓝 (U p))
    (huniq : ∀ᶠ t in 𝓝 p, ∀ z ∈ J, f (t,z) = f (p,U p) → U t = z) :
    ContDiffAt ℝ 1 U p := by
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hinv : (fderiv ℝ f (p,U p) ∘L .inr ℝ E ℝ).IsInvertible := by
    have hp := hf.differentiableAt_one.hasFDerivAt.comp (U p)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (U p))
    exact ⟨_,(hg.hasFDerivAt_equiv hd).unique hp⟩
  let g := hf.implicitFunction pn hinv
  have hc := hf.contDiffAt_implicitFunction pn hinv
  have he : g p = U p := hf.implicitFunction_apply_self pn hinv
  have hj' : ∀ᶠ y in 𝓝 (g p), y ∈ J := by rw [he]; exact hj
  have hu : ∀ᶠ x in 𝓝 p, g x ∈ J := hc.continuousAt.eventually hj'
  apply hc.congr_of_eventuallyEq
  filter_upwards [hu,huniq,hf.eventually_apply_implicitFunction pn hinv] with t ht hqt heq
  exact hqt _ ht heq

variable {i : Bool} {x y h : ℝ}

theorem Patch.f_smooth (hp : Patch i x y) : ContDiffAt ℝ 1 (uncurry F) (x,y) := by
  obtain ⟨hq,hk,_⟩ := hp.near.chart
  have hz : ContDiffAt ℝ 1 (uncurry Q) (x,y) := by
    unfold Q Chart.Q Fixed.Aux.Q Fixed.Aux.U Fixed.Aux.W uncurry
    fun_prop
  have hz' : ContDiffAt ℝ 1 (uncurry K) (x,y) := by
    unfold K Chart.K Fixed.Aux.K Fixed.Aux.U Fixed.Aux.W uncurry
    fun_prop
  exact (hz.log hq.ne').add ((hz'.log hk.ne').div_const Chart.m)

theorem rx_wall (x : ℝ) : Rx x wall = 2*Contact.R x := by
  rw [rx_eq,Contact.R,Chart.m_eq]
  change _ = 2*(Q x wall*(Contact.b-Contact.a*x)-2789*x*K x wall)
  generalize Q x wall = z,K x wall = k
  unfold Fixed.Aux.U Fixed.Aux.W wall Contact.a Contact.b
  linear_combination -5578*x*k * Chart.unit_rotation

def endpt (b : Bool) : ℝ → ℝ := if b then R else L
def half (i b : Bool) : Set ℝ :=
  if b then Ioo ξ (ξ+rad i) else Ioo (ξ-rad i) ξ

theorem endpt_mem (hh : h ∈ band i) (b : Bool) : endpt b h ∈ half i b := by
  have a := endpoints hh
  cases b
  · exact ⟨a.smallL,a.contacts.a_lt⟩
  · exact ⟨a.contacts.b_gt,a.smallR⟩

theorem half_small {b : Bool} (hx : x ∈ half i b) : |x-ξ| < rad i := by
  cases b <;> simp [half,mem_Ioo] at hx <;> rw [abs_lt] <;>
    constructor <;> linarith only [hx.1,hx.2]

theorem endpt_level (hh : h ∈ band i) (b : Bool) :
    Contact.height (endpt b h) = Chart.T - h := by
  cases b
  · exact (endpoints hh).contacts.left
  · exact (endpoints hh).contacts.right

theorem endpt_regular (hh : h ∈ band i) (b : Bool) : Fx (endpt b h) wall ≠ 0 := by
  let t := endpt b h
  have hx := endpt_mem hh b
  have he := endpt_level hh b
  have hp := (patch_wall (half_small hx).le).near.chart
  have hn : ξ ≠ t := by
    intro e
    change Contact.height t = _ at he
    rw [←e,Contact.contact_eq] at he
    linarith only [hh.1,he]
  have hg := strict_tangent hp.1 hp.2.1
    (lt_of_lt_of_le (by norm_num) Contact.xi_Q.1)
    (lt_of_lt_of_le (by norm_num) Contact.xi_K.1) hn
  rw [Fx,rx_wall]
  have hq := hp.2.2.1
  apply div_ne_zero _ (by linarith)
  intro e
  rw [e,zero_div,mul_zero,add_zero,Contact.contact_eq,he] at hg
  linarith only [hg,hh.1]

theorem endpt_smooth (hh : h ∈ band i) (b : Bool) : ContDiffAt ℝ 1 (endpt b) h := by
  let t := endpt b h
  let g := fun p : ℝ × ℝ => F p.2 wall + p.1
  have hx := endpt_mem hh b
  have hp := patch_wall (half_small hx).le
  have hg : ContDiffAt ℝ 1 g (h,t) :=
    (hp.f_smooth.comp (f := fun p : ℝ × ℝ => (p.2,wall)) (h,t) (by fun_prop)).add contDiffAt_fst
  have ho : IsOpen (half i b) := by cases b <;> exact isOpen_Ioo
  apply solution_smooth (U := endpt b) hg (hp.horiz.add_const h)
    (endpt_regular hh b) (ho.mem_nhds hx)
  have hh' : ∀ᶠ a in 𝓝 h, a ∈ band i := isOpen_Ioo.mem_nhds hh
  filter_upwards [hh'] with a ha z hz he
  change Contact.height z + a = Contact.height (endpt b h)+h at he
  have ht : Contact.height z = Chart.T-a := by linarith only [he,endpt_level hh b]
  have hc := (endpoints ha).contacts
  have hg := (patch_wall (half_small hz).le).near.chart
  have hroot := (hc.roots ⟨hg.1,hg.2.1⟩).mp ht
  cases b
  · exact (hroot.resolve_right (hz.2.trans hc.b_gt).ne).symm
  · exact (hroot.resolve_left (hc.a_lt.trans hz.1).ne').symm

theorem endpt_speed (hh : h ∈ band i) (b : Bool) :
    Fx (endpt b h) wall * deriv (endpt b) h = -1 := by
  have hi := (endpt_smooth hh b).differentiableAt_one.hasDerivAt
  have he : (Contact.height ∘ endpt b) =ᶠ[𝓝 h] fun a => Chart.T-a :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun a ha => endpt_level ha b)
  have ht := (wall_deriv (half_small (endpt_mem hh b)).le).comp h hi
  exact ht.unique (((hasDerivAt_id' h).const_sub Chart.T).congr_of_eventuallyEq he)

end
end Quartic77.Chord
