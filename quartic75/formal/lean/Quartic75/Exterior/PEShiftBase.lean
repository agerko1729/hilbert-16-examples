import Quartic75.Exterior.PKWallBase
import Quartic75.Exterior.PEMassBase
import Quartic75.Exterior.PEContactDeriv
import Quartic75.Low.LOWallCoeff
import Quartic75.Low.LOEnd

/-! # A normalized derivative for displacement of the right contact -/
namespace PeakEarly.Shift
open Quartic75 Filter Set
open Dyadic.ChordForm (E H wallU_deriv wallW_deriv)
open LowChord.Fractions (sl N N_eq)
open LowChord (load)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {t F : ℝ}

def push (t : ℝ) := N t+(Data.g:ℝ)*Q t*K' t +
  Q' t*(H₁ (Q t)*(we (Q t)+wallW t)-H₂ (Q t)*(ue (Q t)+wallU t))
def ratio (t : ℝ) := -push t / load t

private theorem quadratic (a b c : ℝ) :
    HasDerivAt (fun s => a + b*Q s + c*(Q s)^2) ((b+2*c*Q t)*Q' t) t := by
  have hq := LateChord.Q_der t
  apply (((hasDerivAt_const t a).add (hq.const_mul b)).add
    ((hq.pow 2).const_mul c)).congr_deriv
  ring

private theorem eu_der (hq : 0 < Q t) : HasDerivAt eu
    ((Q t)^(Chart.m-2:ℝ)*(N t+(Data.g:ℝ)*Q t*K' t +
      Q' t*(H₁ (Q t)*wallW t-H₂ (Q t)*wallU t))) t := by
  have hm := Chart.m_pos.ne'
  have ha := quadratic (t:=t) Data.a0 Data.a1 Data.a2
  have hb := quadratic (t:=t) Data.a3 Data.a4 Data.a5
  have hc := (ha.mul (wallW_deriv t)).sub (hb.mul (wallU_deriv t))
  have hd := ((hc.const_mul Chart.m).sub (LateChord.T_der t)).div
    ((LateChord.Q_der t).const_mul Chart.m) (mul_ne_zero hm hq.ne')
  apply (((LateChord.Q_der t).rpow_const (p:=Chart.m) (Or.inl hq.ne')).mul hd).congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.div_apply]
  rw [LowChord.powers₁ hq,LowChord.powers₂ hq,N_eq,LateChord.omega_eq]
  simp only [Aux.A1,Aux.A2,H₁,H₂,H]
  field_simp
  ring

theorem S_der (hq : 0 < Q t) : HasDerivAt S ((Q t)^(Chart.m-2:ℝ)*push t) t := by
  have hu := intervalIntegral.integral_hasDerivAt_left
    (eU_cont.intervalIntegrable (μ:=MeasureTheory.volume) (Q t) A)
    eU_cont.stronglyMeasurable.stronglyMeasurableAtFilter eU_cont.continuousAt
  have hw := intervalIntegral.integral_hasDerivAt_right
    (eW_cont.intervalIntegrable (μ:=MeasureTheory.volume) L (Q t))
    eW_cont.stronglyMeasurable.stronglyMeasurableAtFilter eW_cont.continuousAt
  have hd := ((eu_der hq).add_const (∫ z in L..A, eU z)).add (hu.comp t (LateChord.Q_der t))
  apply (hd.add (hw.comp t (LateChord.Q_der t))).congr_deriv
  unfold push eU eW
  ring

theorem edge : epX false ∈ Locate.right := ⟨sub_le_self _ (by norm_num),le_rfl⟩
theorem wall_box (ht : t ∈ Locate.right) : t ∈ PKChord.band := by
  constructor <;> linarith only [ht.1,ht.2,LowChord.ep_left.1,LowChord.ep_left.2]

theorem load_eq (t : ℝ) : load t = Q t*PKChord.den t := by
  unfold load PKChord.den
  ring

theorem load_lower (ht : t ∈ Locate.right) : 1/2 ≤ load t := by
  have hu := wall_box ht
  have hq := (Locate.qr ht).1
  have hs := (Locate.kp_size (u:=t) (by linarith only [hu.1]) (by linarith only [hu.2])).1
  have hk := Locate.kr ht
  have he : |K t| ≤ 6/10^85 := abs_le.mpr ⟨by linarith only [hk.2],by linarith only [hk.1,ht.2]⟩
  have ha := LateChord.ArcSize.prod
    (LateChord.ArcSize.prod LateChord.ArcSize.m_size he) (PKChord.qsmall hu)
  have hb : 8/10 ≤ PKChord.den t := by
    change 8/10 ≤ Q t*K' t + Chart.m*K t*Q' t
    nlinarith only [hq,hs,(abs_le.mp ha).1]
  rw [load_eq]
  nlinarith only [hb,hq]

theorem edge_ratio : ratio (epX false) = -sl - (Data.g:ℝ)/Ym := by
  let x := epX false
  have hx : K x = 0 := EllipseRef.epX_K false
  have hq : 0 < Q x := EllipseRef.epX_Q_pos false
  have ha : ue (Q x) = -wallU x := by
    rw [show Q x = EllipseRef.zu (wallU x) from (EllipseRef.epX_Q false).1,
      Ellipse.ue_zu,abs_of_neg (show wallU x < 0 from Ellipse.x_left true)]
  have hb : we (Q x) = -wallW x := by
    rw [show Q x = EllipseRef.zw (wallW x) from (EllipseRef.epX_Q false).2,
      Ellipse.we_zw,abs_of_neg (show wallW x < 0 from Ellipse.x_left false)]
  have hd : K' x = Dyadic.Contact.a*(epX true-x) := by
    have hk := LateChord.K_der x
    rw [show K = _ from funext LowChord.K_split] at hk
    have he := hk.unique ((((hasDerivAt_id' x).sub_const x).const_mul Dyadic.Contact.a).mul
      ((hasDerivAt_id' x).const_sub (epX true)))
    linarith only [he]
  have hp := (PKChord.kslope (wall_box edge)).1.ne'
  change K' x ≠ 0 at hp
  change ratio x = -(N x / (Dyadic.Contact.a*(epX true-x)*(Q x)^2)) - (Data.g:ℝ)/Q x
  rw [← hd,ratio,push,load,hx,ha,hb]
  simp only [neg_add_cancel,mul_zero,sub_zero,add_zero]
  field_simp
  ring

#print axioms S_der
#print axioms edge_ratio
end
end PeakEarly.Shift
