import Quartic77.Upper.Barrier
import Quartic77.Upper.Loop

/-! The orbit traversed once in the auxiliary plane. Its physical time orientation is preserved. -/
namespace Quartic77.Upper
open Fixed Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "v" => Concrete.system
variable {P : Plane} {w : ℝ → Plane} {s c t : ℝ}

variable {Γ : Set Plane}
theorem side (h : PeriodicOrbit v Γ) :
    (∀ P ∈ Γ, 0 < P.2) ∨ (∀ P ∈ Γ, P.2 < 0) := by
  classical
  by_cases hp : ∀ P ∈ Γ, 0 < P.2
  · exact .inl hp
  right
  push Not at hp
  obtain ⟨P,hP,n⟩ := hp
  intro Q hQ
  by_contra! hq
  have ht : IsPreconnected Γ := by
    obtain ⟨f,hf,_,_,rfl⟩ := h
    exact isPreconnected_range hf.continuous
  obtain ⟨q,h₀,hz⟩ := ht.intermediate_value hP hQ continuous_snd.continuousOn ⟨n,hq⟩
  exact (confined h h₀).1 hz

structure ChartLoop (Γ : Set Plane) extends Loop where
  image_eq : range z = xy '' Γ
  back : ∀ i, Fixed.Aux.fromPlane (z i) ∈ Γ
  speed : ∀ i, V i = (1/(Fixed.Aux.L (z i).2)^2) • flow (z i)
  inside : ∀ i, Disk (z i).1 (z i).2
  off : ∀ i, Fixed.Aux.L (z i).2 ≠ 0

theorem chart_loop (h : PeriodicOrbit v Γ) : Nonempty (ChartLoop Γ) := by
  obtain ⟨l,h₁,h₂⟩ := loop_exists Fixed.field_lipschitz h
  let X := fun t => (l.z t).1
  let Z := fun t => (l.z t).2
  let u := xy ∘ l.z
  let V := fun t => (Z t)^2 • flow (u t)
  have hz (t : ℝ) : l.z t ∈ Γ := h₁ ▸ mem_range_self t
  have hn (t : ℝ) : Z t ≠ 0 := (confined h (hz t)).1
  have hu (t : ℝ) : Fixed.Aux.fromPlane (u t) = l.z t := Fixed.Aux.from_to _ (hn t)
  have hv (t : ℝ) : HasDerivAt u (V t) t := by
    have hd : HasDerivAt l.z ((1:ℝ) • v (l.z t)) t := by
      rw [one_smul]
      simpa only [h₂,Function.comp_apply] using (l.der t)
    simpa only [one_mul] using projected hd rfl (hn t)
  have hc (t : ℝ) : V t =
      (((l.V t).1*Z t-X t*(l.V t).2)/(Z t)^2,-(l.V t).2/(Z t)^2) := by
    have ha := first_der (l.der t)
    have hb := second_der (l.der t)
    have ht := (ha.div hb (hn t)).prodMk (((hasDerivAt_const t (1:ℝ)).div hb (hn t)).sub_const d)
    have hq := (hv t).unique ht
    simpa only [zero_mul,one_mul,zero_sub] using hq
  have cv : Continuous V := by
    have ux : Continuous X := continuous_fst.comp l.continuous
    have uz : Continuous Z := continuous_snd.comp l.continuous
    have vx : Continuous (fun t => (l.V t).1) := continuous_fst.comp l.cont
    have vz : Continuous (fun t => (l.V t).2) := continuous_snd.comp l.cont
    exact ((((vx.mul uz).sub (ux.mul vz)).div (uz.pow 2) (fun i => pow_ne_zero 2 (hn i))).prodMk
      (vz.neg.div (uz.pow 2) (fun i => pow_ne_zero 2 (hn i)))).congr (fun i => (hc i).symm)
  have nz (t : ℝ) : V t ≠ 0 := by
    intro he
    rw [hc] at he
    have hy : -(l.V t).2 / Z t ^ 2 = 0 := congrArg Prod.snd he
    have hx : ((l.V t).1*Z t-X t*(l.V t).2)/Z t^2 = 0 := congrArg Prod.fst he
    have a : (l.V t).2 = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right (pow_ne_zero _ (hn t)))
    rw [a,mul_zero,sub_zero] at hx
    exact l.nonzero t (Prod.ext ((mul_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right
      (pow_ne_zero _ (hn t)))).resolve_right (hn t)) a)
  have simple (a b : ℝ) (h₃ : a < b) (h₄ : b < a+l.T) : u a ≠ u b := by
    intro ht; exact l.simple a b h₃ h₄ ((hu a).symm.trans ((congrArg Fixed.Aux.fromPlane ht).trans (hu b)))
  refine ⟨⟨⟨u,V,l.T,l.pos,fun t => congrArg xy (l.repeatZ t),hv,cv,nz,simple⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (range_comp xy l.z).trans (congrArg (fun S => xy '' S) h₁)
  · intro t; rw [hu]; exact hz t
  · intro t; change (Z t)^2 • flow (u t) = _
    have hL : Fixed.Aux.L (u t).2 = 1/Z t := Fixed.Aux.L_toPlane _
    rw [hL,one_div_pow,one_div_one_div]
  · exact fun t => (confined h (hz t)).2.le
  · intro t; change Fixed.Aux.L (xy (l.z t)).2 ≠ 0
    exact (Fixed.Aux.L_toPlane _).symm ▸ one_div_ne_zero (hn t)

end
end Quartic77.Upper
