import Quartic75.Exterior.PEModelFit
import Quartic75.Exterior.PEValidBase
import Quartic75.Center.WCCollect

/-! # Soundness of the integer residual checks -/
namespace PeakEarly.Cert
open MidChord.Poly MidChord.Poly.Model
open Verify (Curve Rule Panel Panels Kind X tol jtol)
noncomputable section
set_option autoImplicit false
variable {x : Arc} {s : Limits} {c : Curve} {t y : ℝ} {v : Model}
local notation "S₀" => MidChord.Poly.S

private theorem error_of_size {e : ℤ} {n : ℕ}
    (hs : (S₀:ℝ)*|y| ≤ e) (he : e*10^n ≤ S₀) : |y| ≤ 1/10^n := by
  have hh : (e:ℝ)*10^n ≤ S₀ := by exact_mod_cast he
  have hz : (e:ℝ) ≤ (S₀:ℝ)*(1/10^n) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  exact le_of_mul_le_mul_left (hs.trans hz) MidChord.Poly.Sp

theorem tinyErr (ht : |t| ≤ 1) (hv : Fits t v y) (h : small v) : |y| ≤ tol :=
  error_of_size (hv.size ht) h

theorem markerErr (ht : |t| ≤ 1) (hv : Fits t v y) (h : tighter v) : |y| ≤ jtol :=
  error_of_size (hv.size ht) h

private theorem marker {p : P} {z ji : ℤ} (he : |atZ p z-ji| * 10^110 ≤ S₀) :
    |eval p z-val ji| ≤ jtol := by
  have h : (S₀:ℝ)*|eval p z-val ji| = ((|atZ p z-ji|:ℤ):ℝ) := by
    rw [eval,val,atZ_ev,← sub_div,abs_div,abs_of_pos MidChord.Poly.Sp,mul_div_cancel₀ _ MidChord.Poly.Sp.ne',Int.cast_abs,Int.cast_sub]
  exact error_of_size h.le he

private theorem pos {p : P} (ht : |t| ≤ 1) (h : nonneg p) : 0 ≤ eval p t :=
  div_nonneg (ev_pos _ h ht) MidChord.Poly.Sp.le

private theorem size {p : P} (ht : |t| ≤ 1) (h : bounded p) : |eval (diff p) t| ≤ 10^6 := by
  rw [eval,abs_div,abs_of_pos MidChord.Poly.Sp,div_le_iff₀ MidChord.Poly.Sp]
  have hd : (wt (diff p):ℝ) ≤ 10^6*S₀ := by
    unfold bounded at h
    exact_mod_cast h
  exact (MidChord.Poly.bound _ ht).trans hd

namespace Arc
local notation "a₀" => X (val x.a) (val x.b) t
local notation "d₀" => WideChord.d (val x.a) (val x.b)
local notation "f₀" => eval (diff x.f) t
local notation "g₀" => eval (diff x.g) t

def density (x : Arc) (k : Kind) (t : ℝ) :=
  if k = .patch then eval (diff x.g) t-eval (diff x.f) t else eval (diff x.f) t

private theorem checked_roots (ht : |t| ≤ 1) (hl : Link s c) (hv : x.roots s) :
    Verify.Roots (c.line a₀) (eval x.e t) (eval x.v t) := by
  obtain ⟨ha,hb,hc,hd⟩ := hv
  have hz := x.fitLine hl ht
  exact ⟨pos ht ha,pos ht hb,tinyErr ht (er_fit x.e ht hz) hc,tinyErr ht (wr_fit x.v ht hz) hd⟩

theorem rule (ht : |t| ≤ 1) (hl : Link s c) (h : x.check s c.kind) :
    Rule c a₀ d₀ (eval x.j t) (x.density c.kind t) := by
  rcases c with ⟨k,L,R,i⟩
  cases k
  · obtain ⟨ha,hb,hc,hd⟩ := h
    exact ⟨eval x.u t,pos ht ha,tinyErr ht (x.fitTurnU hl ht) hb,tinyErr ht (x.fitTurnF hl ht) hc,size ht hd⟩
  · obtain ⟨hr,ha,hb,hc,hd,he,hf,hg,hh⟩ := h
    have hz := x.fitLine hl ht
    refine ⟨eval x.e t,eval x.v t,eval x.u t,eval x.w t,f₀,g₀,?_,rfl⟩
    exact ⟨checked_roots ht hl hr,pos ht ha,pos ht hb,
      tinyErr ht ((er_fit x.u ht hz).add (exact_fits _)) hc,
      tinyErr ht ((wr_fit x.w ht hz).sub (exact_fits _)) hd,
      tinyErr ht (x.fitPatchF hl ht) he,tinyErr ht (x.fitPatchG hl ht) hf,size ht hg,size ht hh⟩
  · exact ⟨eval x.e t,eval x.v t,checked_roots ht hl h.1,tinyErr ht (x.fitEllipse true hl ht) h.2⟩
  · exact ⟨eval x.e t,eval x.v t,checked_roots ht hl h.1,tinyErr ht (x.fitEllipse false hl ht) h.2⟩
  · exact True.intro
  · exact tinyErr ht (x.fitTop hl ht) h
  · exact tinyErr ht (x.fitWall hl ht) h

theorem Valid.panel (p : x.Valid s c.kind) (h : Link s c) :
    Panel c (val x.a) (val x.b) (val x.ji) (val x.jf) (eval x.j) (x.density c.kind) where
  le := div_le_div_of_nonneg_right (Int.cast_le.mpr p.le) MidChord.Poly.Sp.le
  dj := fun u => (eval_der x.j u).differentiableAt
  cr := by
    unfold density
    split_ifs
    · exact (Model.continuous _).sub (Model.continuous _)
    · exact Model.continuous _
  ini := by simpa only [Int.cast_neg,Int.cast_one] using marker p.ini
  term := by simpa only [Int.cast_one] using marker p.term
  ode t ht := markerErr (abs_le.mpr ht) (x.fitOde h (abs_le.mpr ht)) p.ode
  res t ht := rule (abs_le.mpr ht) h p.res

theorem integral_eq (x : Arc) (k : Kind) :
    (∫ t in (-1:ℝ)..1, x.density k t) = val (x.integral k) := by
  unfold density integral
  split_ifs
  · rw [intervalIntegral.integral_sub ((Model.continuous _).intervalIntegrable _ _)
      ((Model.continuous _).intervalIntegrable _ _),WideChord.Check.int_eq,WideChord.Check.int_eq]
    unfold val
    rw [Int.cast_sub,sub_div]
  · exact WideChord.Check.int_eq _

#print axioms Valid.panel
end Arc
end
end PeakEarly.Cert
