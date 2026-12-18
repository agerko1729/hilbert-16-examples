import Quartic77.Upper.EndCross

/-! Exactly one regular passage joins opposite cut neighborhoods on a putative low-energy orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

open Clear
namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)
structure Passage where
  a : ℝ
  b : ℝ
  i : Bool
  j : Bool
  ne : i ≠ j
  lo : 0 < a
  ab : a < b
  hi : b < l.T
  in₁ : |l.x a-root i| ≤ 51*cut
  in₂ : |l.x b-root j| ≤ 51*cut
  cut₁ : l.ell a = cut
  cut₂ : l.ell b = cut
  good : ∀ t ∈ Icc a b, 0 ≤ l.gate t
  rest₁ : ∀ t ∈ Icc 0 a, l.gate t ≤ 0
  rest₂ : ∀ t ∈ Icc b l.T, l.gate t ≤ 0

theorem passage (h : PeriodicOrbit Concrete.system Γ) (hl : l.small) (hz : l.gate 0 < 0) :
    Nonempty l.Passage := by
  have he {u v : ℝ} (hh : l.z u = l.z v) : l.gate u = l.gate v := by
    unfold gate ell k₀ x y; rw [hh]
  have hp : l.gate l.T < 0 := (he l.toLoop.ends).trans_lt hz
  obtain ⟨t,ht⟩ := l.gate_yes h hl
  obtain ⟨u,hu,hu'⟩ := l.in_period t
  have hm : 0 < l.gate u := ht.trans_eq (he hu').symm
  have hg := l.gate_c
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Ioo hu.1 hg.continuousOn ⟨hz,hm⟩
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Ioo' hu.2 hg.continuousOn ⟨hp,hm⟩
  have hab : a < b := ha.2.trans hb.1
  obtain ⟨e₁,i,hi,hi'⟩ := l.gate_zero hl ha'
  obtain ⟨e₂,j,hj,hj'⟩ := l.gate_zero hl hb'
  have hij : i ≠ j := by
    intro he
    exact l.simple a b hab (by linarith only [ha.1,hb.2]) (l.end_equal hl ha' hb' hi (he.symm ▸ hj))
  have inj {a b : ℝ} (ha : a ∈ Ioo 0 l.T) (hb : b ∈ Ioo 0 l.T) (e : l.z a = l.z b) : a=b := by
    have hh := l.toLoop.injective 0
    rw [zero_add] at hh
    exact hh (Ioo_subset_Ico_self ha) (Ioo_subset_Ico_self hb) e
  have allzero {t : ℝ} (ht : t ∈ Ioo 0 l.T) (hh : l.gate t = 0) : t = a ∨ t = b := by
    obtain ⟨_,k,hk,_⟩ := l.gate_zero hl hh
    have h3 : k = i ∨ k = j := by cases i <;> cases j <;> cases k <;> simp_all only [ne_eq,not_true_eq_false,true_or,or_true]
    rcases h3 with h3|h3
    · left; exact inj ht ⟨ha.1,hab.trans hb.2⟩ (l.end_equal hl hh ha' (h3 ▸ hk) hi)
    · right; exact inj ht ⟨ha.1.trans hab,hb.2⟩ (l.end_equal hl hh hb' (h3 ▸ hk) hj)
  refine ⟨⟨a,b,i,j,hij,ha.1,hab,hb.2,hi',hj',e₁,e₂,?_,?_,?_⟩⟩
  · intro t ht
    by_contra! hf
    have ht' : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (fun e => hf.ne (e ▸ ha')),
       lt_of_le_of_ne ht.2 (fun e => hf.ne (e.symm ▸ hb'))⟩
    obtain ⟨v,hv,hv'⟩ := isPreconnected_Ioo.intermediate_value ht' ⟨ha.2,hb.1⟩ hg.continuousOn ⟨hf.le,hm.le⟩
    exact (allzero ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩ hv').elim hv.1.ne' hv.2.ne
  · intro t ht
    by_contra! hf
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo ht.1 hg.continuousOn ⟨hz,hf⟩
    have hv₁ := hv.2.trans_le ht.2
    exact (allzero ⟨hv.1,hv₁.trans (hab.trans hb.2)⟩ hv').elim hv₁.ne (hv₁.trans hab).ne
  · intro t ht
    by_contra! hf
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo' ht.2 hg.continuousOn ⟨hp,hf⟩
    have hv₁ := ht.1.trans_lt hv.1
    exact (allzero ⟨ha.1.trans (hab.trans hv₁),hv.2⟩ hv').elim (hab.trans hv₁).ne' hv₁.ne'
end ChartLoop

end
end Quartic77.Upper
