import Quartic75.Exterior.PKArcJet

/-! # A weighted second derivative estimate for a vanishing radical -/
namespace PKChord.Arc
open LateChord.ArcSize Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l d M : ℝ} {f : ℝ → ℝ}

/-- The lower bound on the radical and the upper bound on the derivative
    of its argument both carry the factor d. One power of d then suffices
    to absorb the denominator in the second derivative. -/
theorem weighted_root (h : Jet f l M (10^8*d) (10^10)) (hd : 0 < d) (hd' : d ≤ 1)
    (hr : 1/100*d ≤ Real.sqrt (f l)) (hr' : Real.sqrt (f l) ≤ 1) :
    Jet (fun x => d*Real.sqrt (f x)) l 1 (10^10) (10^23) := by
  obtain ⟨g,hs,he⟩ := h.der
  let r := fun x => Real.sqrt (f x)
  let v := fun x => g x/(2*r x)
  have hp : 0 < r l := (mul_pos (by norm_num) hd).trans_le hr
  have hg : f l ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  have hpos : 0 < 2*r l := by positivity
  have hv : ∀ᶠ x in 𝓝 l, HasDerivAt r (v x) x := by
    filter_upwards [he,he.self_of_nhds.continuousAt.eventually_ne hg] with x hx hn
    exact hx.sqrt hn
  have vb : |v l| ≤ 10^10 := by
    unfold v
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    linarith only [hs.val,hr,hd]
  obtain ⟨u,hu,du⟩ := hs.der
  have dv : HasDerivAt v ((u-2*(v l)^2)/(2*r l)) l := by
    apply (du.div (hv.self_of_nhds.const_mul 2) hpos.ne').congr_deriv
    unfold v
    field_simp
  have hh : |d/(2*r l)| ≤ 50 := by
    rw [abs_of_pos (div_pos hd hpos),div_le_iff₀ hpos]
    linarith only [hr]
  have db : |d*((u-2*(v l)^2)/(2*r l))| ≤ 10^23 := by
    rw [show d*((u-2*(v l)^2)/(2*r l)) = d/(2*r l)*(u-2*(v l)*(v l)) by ring]
    exact (prod hh (minus hu (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) vb) vb))).trans (by norm_num)
  have hd1 := (abs_of_pos hd).le.trans hd'
  have hdv : Step (fun x => d*v x) l (10^10) (10^23) :=
    ⟨(prod hd1 vb).trans (by norm_num),_,db,dv.const_mul _⟩
  exact ⟨(prod hd1 ((abs_of_pos hp).le.trans hr')).trans (by norm_num),
    _,hdv,hv.mono (fun _ hx => hx.const_mul d)⟩

theorem root_step (h : Step f l M (10^4)) (hr : 1/10^6 ≤ Real.sqrt (f l))
    (hr' : Real.sqrt (f l) ≤ 1) : Step (fun x => Real.sqrt (f x)) l 1 (10^10) := by
  obtain ⟨g,hs,he⟩ := h.der
  have hp : 0 < Real.sqrt (f l) := lt_of_lt_of_le (by norm_num) hr
  have hpos : 0 < 2*Real.sqrt (f l) := by positivity
  refine ⟨(abs_of_pos hp).le.trans hr',_,?_,he.sqrt (Real.sqrt_pos.mp hp).ne'⟩
  rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  linarith only [hs,hr]

end
end PKChord.Arc
