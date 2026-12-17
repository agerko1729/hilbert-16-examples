import Quartic75.Exterior.PEValid

/-! # Joining polynomial panels at their common markers -/
namespace PeakEarly.Cert
open MidChord.Poly MidChord.Poly.Model
open Verify (Curve Kind)
noncomputable section
set_option autoImplicit false
variable {k : Kind} {F : ℝ} {l0 a0 : ℤ} {c : Curve}
variable {n m : ℕ} {a b d ji jm jf i j : ℤ}

def Sum (g : Curve) (n : ℕ) (a b ji jf i : ℤ) :=
  Verify.Panels g n (val a) (val b) (val ji) (val jf) (val i)

theorem Arc.Valid.one {x : Arc} (h : x.Valid (input k l0 a0) k) (hl : l F=val l0)
    (he : x.integral k=i) : Sum (curve k F (val a0)) 1 x.a x.b x.ji x.jf i := by
  have hx : x.Valid (input k l0 a0) (curve k F (val a0)).kind := by rw [curve_kind]; exact h
  have hh := Verify.Panels.one (hx.panel (link k hl))
  rw [curve_kind,Arc.integral_eq,he] at hh
  exact hh

theorem join (u : Sum c n a b ji jm i) (v : Sum c m b d jm jf j) :
    Sum c (n+m) a d ji jf (i+j) := by
  unfold Sum
  rw [WideChord.Check.val_add]
  exact Verify.Panels.add u v

theorem Sum.replace {r : ℤ} (h : Sum c n a b ji jf i)
    (hm : i = r) : Sum c n a b ji jf r := hm ▸ h

theorem Sum.all (h : Sum (curve k F (val a0)) n 0 Dyadic.S ji jf i)
    (hl : l F=val l0) (ht : n ≤ 500) (hi : tighter (literal ji-(input k l0 a0).start)) :
    Verify.Sum (curve k F (val a0)) (val jf) (val i) := by
  have hv := (link k (a0:=a0) hl).start
  refine ⟨n,ht,val ji,markerErr (by norm_num : |(0:ℝ)| ≤ 1) ((literal_fits ji).sub hv) hi,?_⟩
  unfold Sum at h
  have h1 : val Dyadic.S = 1 := div_self MidChord.Poly.Sp.ne'
  have h0 : val 0 = 0 := by rw [val,Int.cast_zero,zero_div]
  simpa only [h0,h1] using h

#print axioms Sum.all
end
end PeakEarly.Cert
