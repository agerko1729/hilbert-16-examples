import Quartic75.Exterior.PEPanelData
import Quartic75.Exterior.PEBoxes
import Quartic75.Center.WCPacked

/-! # Match the seven kinds of panels to the physical contour data -/
namespace PeakEarly.Cert
open MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one one_fit qv qv_fit kv kv_fit)
open MidChord.Input (q_fits)
open Verify (Kind Curve)
set_option autoImplicit false

structure Limits where
  lo : Model
  hi : Model
  start : Model

def truncateM (v : Model) := (unit 3*v)*(half*half)
def input (k : Kind) (l0 a0 : ℤ) : Limits :=
  let A := literal a0
  let L := literal l0
  let Z := qv L
  match k with
  | .low => ⟨A,Z,MidChord.Input.q*(one-A)-one⟩
  | .patch => ⟨Z,ymM,-(kv L)⟩
  | .jump => ⟨ypM,truncateM ypM,one⟩
  | .base => ⟨Z,truncateM Z,one⟩
  | .ratio => ⟨ypM,Z,one⟩
  | .top => ⟨unit 0,htopM,one⟩
  | .wall => ⟨L,xmM,one⟩

noncomputable section
def curve (k : Kind) (F a : ℝ) : Curve := match k with
  | .low => Verify.lowC F a
  | .patch => Verify.patchC F
  | .jump => Verify.jumpC
  | .base => Verify.baseC F
  | .ratio => Verify.ratioC F
  | .top => Verify.topC
  | .wall => Verify.wallC F

theorem curve_kind (k : Kind) (F a : ℝ) : (curve k F a).kind = k := by cases k <;> rfl

structure Link (s : Limits) (c : Curve) : Prop where
  lo {x : ℝ} : |x| ≤ 1 → Fits x s.lo c.lo
  hi {x : ℝ} : |x| ≤ 1 → Fits x s.hi c.hi
  start : Fits 0 s.start c.start

private theorem truncated {x v : ℝ} {u : Model} (ht : |x| ≤ 1) (h : Fits x u v) :
    Fits x (truncateM u) (3*v/4) := by
  have hc : Fits x (unit 3) 3 := by simpa only [Int.cast_ofNat] using unit_fits (t:=x) 3
  rw [show 3*v/4=3*v*((1/2)*(1/2)) by ring]
  exact (hc.mul h ht).mul (half_fits.mul half_fits ht) ht

theorem link (k : Kind) {F : ℝ} {l0 a0 : ℤ} (hl : l F = val l0) :
    Link (input k l0 a0) (curve k F (val a0)) := by
  have lf {t : ℝ} : Fits t (literal l0) (l F) := hl.symm ▸ literal_fits l0
  have zf {t : ℝ} (ht : |t| ≤ 1) : Fits t (qv (literal l0)) (Z F) := qv_fit ht lf
  have zero : |(0:ℝ)| ≤ 1 := by norm_num
  cases k
  · exact ⟨fun _ => literal_fits a0, zf, (q_fits.mul (one_fit.sub (literal_fits a0)) zero).sub one_fit⟩
  · exact ⟨zf, fun _ => ym_fit, (kv_fit zero lf).neg⟩
  · exact ⟨fun _ => yp_fit, fun ht => truncated ht yp_fit, one_fit⟩
  · exact ⟨zf, fun ht => truncated ht (zf ht), one_fit⟩
  · exact ⟨fun _ => yp_fit, zf, one_fit⟩
  · refine ⟨?_,fun _ => htop_fit,one_fit⟩
    intro t _
    exact_mod_cast unit_fits (t:=t) 0
  · exact ⟨fun _ => lf,fun _ => xm_fit,one_fit⟩
end
end PeakEarly.Cert
