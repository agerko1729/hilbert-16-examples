import Quartic75.Exterior.EANominalArc

/-! # Integrating the axis masses in both directions -/
namespace Annular75.Nominal.Graph
open Quartic75 Set MeasureTheory
open RingChord (axisMass coord coord_smooth coord_root coord_wall flux arcPot wallPot Hit)
noncomputable section
set_option autoImplicit false
variable {j b r : Bool} {h s t : ℝ} (G : Graph j h)

private theorem substitute (i : Bool) (ho : s ≤ t) (hp : ∀ v ∈ Icc s t, G.Part b v) :
    (∫ v in s..t, flux G.curve i v) =
      ∫ w in coord G.curve i s..coord G.curve i t, RingChord.P i (RingChord.Z b i (-h) w) := by
  have hc : ContinuousOn (fun w => RingChord.P i (RingChord.Z b i (-h) w))
      (coord G.curve i '' uIcc s t) := by
    rw [uIcc_of_le ho]
    rintro _ ⟨x,hx,rfl⟩
    exact ((LowChord.P_cont i).continuousAt.comp
      ((coord_root G i (hp x hx)).smooth.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  have hd := coord_smooth G.curve i
  rw [← intervalIntegral.integral_comp_mul_deriv'
    (fun s _ => (hd s).differentiableAt_one.hasDerivAt)
    (fun s _ => ((hd s).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt) hc]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ho]
  intro z hz
  change _ = RingChord.P i (RingChord.Z b i (-h) (coord G.curve i z)) * _
  rw [(coord_root G i (hp z hz)).eq]
  rfl

private theorem oriented (i : Bool) (ho : s ≤ t) (hp : ∀ v ∈ Icc s t, G.Part b v)
    (hw : G.t s = -d) (hw' : G.t t = -d)
    (hs : Hit b (!r) (-h) (G.x s)) (ht : Hit b r (-h) (G.x t)) :
    (∫ v in s..t, flux G.curve i v) = sgn r *
      axisMass b (fun i f z => RingChord.P i (RingChord.Z b i f z)) i (-h) := by
  rw [G.substitute i ho hp,coord_wall G i hw,coord_wall G i hw',← hs.eq,← ht.eq]
  cases r
  · change (∫ w in RingChord.X i (RingChord.x b true (-h))..RingChord.X i (RingChord.x b false (-h)),
      RingChord.P i (RingChord.Z b i (-h) w)) = (-1)*_
    rw [neg_one_mul,intervalIntegral.integral_symm]
    rfl
  · rw [show sgn true = 1 from rfl,one_mul]
    rfl

private theorem endpoints (hw : G.t s = -d) (hs : Hit b r (-h) (G.x s)) :
    wallPot (G.x s) + arcPot (-h) (G.curve.u s) (G.curve.w s) =
      RingChord.cut (RingChord.x b r (-h)) -
      (RingChord.Q (RingChord.x b r (-h)))^(Chart.m-1:ℝ)*RingChord.core (RingChord.x b r (-h))/RingChord.weight (-h) := by
  rw [(G.wall_axes hw).1,(G.wall_axes hw).2,hs.eq]
  exact hs.combine

theorem pass (ho : s ≤ t) (hp : ∀ v ∈ Icc s t, G.Part b v)
    (hw : G.t s = -d) (hw' : G.t t = -d)
    (hs : Hit b (!r) (-h) (G.x s)) (ht : Hit b r (-h) (G.x t)) :
    (∫ v in s..t, -G.curve.pull v) + wallPot (G.x t) - wallPot (G.x s) =
      sgn r * RingChord.piece b (-h) := by
  rw [RingChord.arcPot_integral G.curve ho (fun v hv => (hp v hv).level),
    G.oriented true ho hp hw hw' hs ht,G.oriented false ho hp hw hw' hs ht]
  have hl := G.endpoints hw hs
  have hr := G.endpoints hw' ht
  unfold RingChord.piece RingChord.E RingChord.diff RingChord.mass
  cases r <;> simp only [sgn,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at hl hr ⊢ <;>
    linear_combination hr-hl

theorem wall (ho : s ≤ t) (hw : ∀ v ∈ Icc s t, G.t v = -d) :
    (∫ v in s..t, -G.curve.pull v) = wallPot (G.x s) - wallPot (G.x t) :=
  RingChord.wallPot_integral G.curve ho (fun v hv => G.wall_axes (hw v hv))

end
end Annular75.Nominal.Graph

