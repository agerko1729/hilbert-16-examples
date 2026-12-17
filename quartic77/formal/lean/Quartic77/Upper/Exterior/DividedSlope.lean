import Quartic77.Upper.Exterior.AnchorDeriv
import Quartic77.Upper.Exterior.DividedEdge

/-!
# A bounded derivative test for the divided lower peak

Multiplication by the absolute height removes the large reference
term from the derivative. Each of the four U terms is integrated
in its squared turn coordinate. The W term stays regular. The
splitting point x can be chosen independently at each height.
-/
namespace Lower77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Function Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F x : ℝ}
local notation "m" => Chart.m

def Wmass (F : ℝ) := ∫ z in Z F..Y F, f false F z
def Wrate (F : ℝ) := ∫ z in Z F..Y F, D false F z
def Urate (F x : ℝ) := Arc.J (a F) x - Arc.J (b F) x + Arc.J (a F) (Z F) - Arc.J (b F) (Y F)
def S (F x : ℝ) := edge (r F)-edge (l F) + Wrate F-Urate F x
def weighted (F : ℝ) := Real.exp (m*F)*test F
def center (F : ℝ) := (a F+b F)/2

theorem Good.center_mem (ht : Good F) : center F ∈ Ioo (a F) (b F) := by
  unfold center
  constructor <;> linarith only [ht.turns.order]

theorem Good.markZ (ht : Good F) : Arc.Mark Z F :=
  ⟨ht,⟨ht.order.1,ht.order.2.1.trans ht.order.2.2⟩,ht.z_smooth⟩
theorem Good.markY (ht : Good F) : Arc.Mark Y F :=
  ⟨ht,⟨ht.order.1.trans ht.order.2.1,ht.order.2.2⟩,ht.y_smooth⟩
theorem Good.mark (ht : Good F) (hx : x ∈ Ioo (a F) (b F)) : Arc.Mark (fun _ => x) F :=
  ⟨ht,hx,contDiffAt_const⟩

private theorem wreg (ht : Good F) (hs : Safe F) : LateChord.Leibniz.Regular Z Y (f false) F :=
  ⟨ht.z_smooth.of_le (by norm_num),ht.y_smooth.of_le (by norm_num),ht.order.2.1.le,
    fun z hz => (f_smooth (ht.contacts.left.1.trans_le hz.1) (hs z hz)).of_le (by norm_num)⟩

theorem Good.w_der (ht : Good F) (hs : ∀ᶠ u in 𝓝 F, Safe u) :
    HasDerivAt Wmass (deriv Y F*wD F (Y F)-deriv Z F*wD F (Z F)+m*(Wrate F-Wmass F)) F := by
  have he := LateChord.Leibniz.hasDerivAt ((ht.near.and hs).mono (fun _ h => wreg h.1 h.2))
  have hh := hs.self_of_nhds
  apply he.congr_deriv
  change deriv Y F*wD F (Y F)-deriv Z F*wD F (Z F)+(∫ z in Z F..Y F, Cap75.d1 (f false) F z)=_
  have hl := ht.order.2.1.le
  have hv : ContinuousOn (D false F) (Icc (Z F) (Y F)) := fun z hz =>
    ((D_smooth (ht.contacts.left.1.trans_le hz.1) (hh z hz)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hp : ContinuousOn (f false F) (Icc (Z F) (Y F)) := fun _ hz =>
    (Peak77.Nominal.wD_cont F (ht.contacts.left.1.trans_le hz.1)).continuousWithinAt
  have hi : (∫ z in Z F..Y F, Cap75.d1 (f false) F z) = (∫ z in Z F..Y F, m*(D false F z-f false F z)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro z hz
    simpa only [sign,Bool.false_eq_true,if_false,one_mul] using f_der (ht.contacts.left.1.trans_le hz.1) (hh z hz)
  rw [hi,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hv.intervalIntegrable_of_Icc hl) (hp.intervalIntegrable_of_Icc hl)]
  rfl

def parts (x F : ℝ) := pot (r F)-pot (l F) +
  Arc.arc true (fun _ => x) F - Arc.arc false (fun _ => x) F +
  Arc.arc true Z F - Arc.arc false Y F + Wmass F

theorem Good.parts_eq (ht : Good F) (hx : 0 < x) : test F = parts x F := by
  have hd := ht.wall_value
  unfold test h Peak77.Nominal.test
  simp only [sub_sub_cancel,Bool.false_eq_true,if_false]
  change (∫ s in l F..r F, ChordForm.wallPsi s) + Peak77.Nominal.wallBase (l F) -
    Peak77.Nominal.wallBase (r F) + (∫ z in a F..b F, uD F z) + (∫ z in Y F..b F, uD F z) +
    (∫ z in a F..Z F, uD F z) + Wmass F = _
  rw [hd]
  change _ = pot (r F)-pot (l F) + (∫ z in a F..x, uD F z) - (∫ z in b F..x, uD F z) +
    (∫ z in a F..Z F, uD F z) - (∫ z in b F..Y F, uD F z) + Wmass F
  have h₁ := ht.turns.pos
  have h₂ := h₁.trans ht.turns.order
  rw [Peak77.Nominal.prim_diff (Peak77.Nominal.uD_cont _) h₁ h₂,
    Peak77.Nominal.prim_diff (Peak77.Nominal.uD_cont _) h₁ hx,
    Peak77.Nominal.prim_diff (Peak77.Nominal.uD_cont _) h₂ hx,
    intervalIntegral.integral_symm (Y F) (b F)]
  ring

theorem Good.test_der (ht : Good F) (hs : ∀ᶠ u in 𝓝 F, Safe u) (hx : x ∈ Ioo (a F) (b F)) :
    HasDerivAt test (m*(S F x-test F)) F := by
  have hc := ht.mark hx
  have hd := ((((((ht.right_der.sub ht.left_der).add (hc.arc_der true)).sub (hc.arc_der false)).add
    (ht.markZ.arc_der true)).sub (ht.markY.arc_der false)).add (ht.w_der hs))
  have hz := ht.turns.pos.trans hx.1
  have he : test =ᶠ[𝓝 F] parts x := ht.near.mono (fun _ h => h.parts_eq hz)
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [ht.parts_eq hz]
  have hf : f true = uD := rfl
  simp only [S,Urate,parts,Arc.endpt,Bool.false_eq_true,↓reduceIte,deriv_const,endflux,hf]
  ring

theorem Good.weighted_der (ht : Good F) (hs : ∀ᶠ u in 𝓝 F, Safe u) (hx : x ∈ Ioo (a F) (b F)) :
    HasDerivAt weighted (m*Real.exp (m*F)*S F x) F := by
  apply (((hasDerivAt_const_mul m (x:=F)).exp).mul (ht.test_der hs hx)).congr_deriv
  ring

theorem nearby (hh : h F ∈ Peak77.Scalar.strip false) : Good F ∧ ∀ᶠ u in 𝓝 F, Safe u := by
  have ht : ContinuousAt h F := continuousAt_const.sub continuousAt_id
  refine ⟨?_,?_⟩
  · simpa only [h,sub_sub_cancel] using good_of_strip hh
  · filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hh)] with u hu
    simpa only [h,sub_sub_cancel] using safe_of_strip hu

theorem weighted_der (hh : h F ∈ Peak77.Scalar.strip false) (hx : x ∈ Ioo (a F) (b F)) :
    HasDerivAt weighted (m*Real.exp (m*F)*S F x) F :=
  (nearby hh).1.weighted_der (nearby hh).2 hx

end
end Lower77
