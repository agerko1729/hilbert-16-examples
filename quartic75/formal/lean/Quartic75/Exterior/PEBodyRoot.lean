import Quartic75.Late.LLArcJet

/-! # A weighted second derivative estimate for a vanishing radical -/
namespace PeakEarly.Body
open LateChord.ArcSize Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l d M N V : ℝ} {f : ℝ → ℝ}

/-- The lower bound on the radical and the upper bound on the derivative
    of its argument both carry the factor d. One power of d then suffices
    to absorb the denominator in the second derivative. -/
theorem weighted_root (h : Jet f l M N (10^15)) (hd : 0 < d) (hd' : d ≤ 1)
    (hr : 1/100*d ≤ Real.sqrt (f l)) (hr' : Real.sqrt (f l) ≤ 2)
    (hV : N ≤ V*(2*Real.sqrt (f l))) :
    Jet (fun x => d*Real.sqrt (f x)) l 2 V (50*(10^15+2*V*V)) := by
  obtain ⟨g,hs,he⟩ := h.der
  let r := fun x => Real.sqrt (f x)
  let v := fun x => g x/(2*r x)
  have hp : 0 < r l := (mul_pos (by norm_num) hd).trans_le hr
  have hg : f l ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  have hpos : 0 < 2*r l := by positivity
  have hv : ∀ᶠ x in 𝓝 l, HasDerivAt r (v x) x := by
    filter_upwards [he,he.self_of_nhds.continuousAt.eventually_ne hg] with x hx hn
    exact hx.sqrt hn
  have vb : |v l| ≤ V := by
    unfold v
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    exact hs.val.trans hV
  obtain ⟨u,hu,du⟩ := hs.der
  have dv : HasDerivAt v ((u-2*(v l)^2)/(2*r l)) l := by
    apply (du.div (hv.self_of_nhds.const_mul 2) hpos.ne').congr_deriv
    unfold v
    field_simp
  have hh : |d/(2*r l)| ≤ 50 := by
    rw [abs_of_pos (div_pos hd hpos),div_le_iff₀ hpos]
    linarith only [hr]
  have db : |d*((u-2*(v l)^2)/(2*r l))| ≤ 50*(10^15+2*V*V) := by
    rw [show d*((u-2*(v l)^2)/(2*r l)) = d/(2*r l)*(u-2*(v l)*(v l)) by ring]
    exact prod hh (minus hu (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) vb) vb))
  have hd1 := (abs_of_pos hd).le.trans hd'
  have hdv : Step (fun x => d*v x) l V (50*(10^15+2*V*V)) :=
    ⟨(prod hd1 vb).trans (by norm_num),_,db,dv.const_mul _⟩
  exact ⟨(prod hd1 ((abs_of_pos hp).le.trans hr')).trans (by norm_num),
    _,hdv,hv.mono (fun _ hx => hx.const_mul d)⟩

theorem regular_root (h : Jet f l M (10^6) (10^15))
    (hr : 1/100 ≤ Real.sqrt (f l)) (hr' : Real.sqrt (f l) ≤ 2) :
    Jet (fun x => Real.sqrt (f x)) l 2 (10^8) (10^19) := by
  have hv := weighted_root (d:=1) (V:=10^8) h (by norm_num) le_rfl (by simpa only [mul_one] using hr)
    hr' (by linarith only [hr])
  simp only [one_mul] at hv
  exact hv.mono le_rfl le_rfl (by norm_num)

end
end PeakEarly.Body
