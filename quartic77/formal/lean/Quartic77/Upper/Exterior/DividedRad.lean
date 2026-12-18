import Quartic77.Upper.Exterior.Divided
import Quartic75.Late.LLLeibniz

/-! # Positive radicands and the height derivative away from the turns -/
namespace Lower77
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open ChordForm (delta_pos)
open Peak77.Whole (A B C height height_pos k_eq turns_pair B_inc B_dec)
open Function Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {F z x : ℝ} {i : Bool}
local notation "m" => Chart.m

def rad (i : Bool) (F z : ℝ) := if i then (q*(1-z)-1-kAt F z)/delta
  else (1-p+p*z+kAt F z)/delta
def E (i : Bool) := if i then H₂ else H₁
def root (i : Bool) (F z : ℝ) := Real.sqrt (rad i F z)
def f (i : Bool) (F z : ℝ) := E i z * root i F z/(z^2*kAt F z)
def D (i : Bool) (F z : ℝ) := E i z/(2*delta*z^2*root i F z)
def sign (i : Bool) : ℝ := if i then -1 else 1

theorem rad_sign (hz : 0 < z) : 0 < rad true F z ↔ height F < B z := by
  have hq := Peak77.Coords.q_pos
  have he : rad true F z*delta*z^2789 = q*(B z-height F) := by
    simp only [rad,if_true,k_eq hz,B,A]
    field_simp [delta_pos.ne',hz.ne',hq.ne']
    ring
  constructor
  · intro hp
    have hh := mul_pos (mul_pos hp delta_pos) (pow_pos hz 2789)
    rw [he] at hh
    exact sub_pos.mp (pos_of_mul_pos_right hh hq.le)
  · intro hp
    have hh := mul_pos hq (sub_pos.mpr hp)
    rw [←he] at hh
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hh (pow_nonneg hz.le _)) delta_pos.le

theorem Good.positive (ht : Good F) (hz : 0 < z) : 0 < rad true F z ↔ z ∈ Ioo (a F) (b F) := by
  obtain ⟨hl,hr,hb,hu,hv⟩ := turns_pair ht.turns
  have h₁ : a F ∈ Icc 0 C := ⟨ht.turns.pos.le,hl.le⟩
  have h₂ : b F ∈ Icc C A := ⟨hr.le,hb.le⟩
  rw [rad_sign hz]
  constructor
  · intro he
    have hA : z ≤ A := (sub_pos.mp (pos_of_mul_pos_right
      (show 0 < z^2789*(A-z) from (height_pos F).trans he) (pow_nonneg hz.le _))).le
    constructor
    · exact lt_of_not_ge (fun hn => he.not_ge
        ((B_inc.monotoneOn ⟨hz.le,hn.trans hl.le⟩ h₁ hn).trans_eq hu))
    · exact lt_of_not_ge (fun hn => he.not_ge
        ((B_dec.antitoneOn h₂ ⟨hr.le.trans hn,hA⟩ hn).trans_eq hv))
  · intro he
    rcases le_total z C with hc|hc
    · exact hu ▸ B_inc h₁ ⟨hz.le,hc⟩ he.1
    · exact hv ▸ B_dec ⟨hc,he.2.le.trans hb.le⟩ h₂ he.2

theorem Good.contact_inside (ht : Good F) (hn : x < 0) (hp : 0 < Q x) (hk : K x < 0)
    (he : Contact.height x = F) : Q x ∈ Ioo (a F) (b F) := by
  have hu := (Peak77.Nominal.axis_eq (u:=wallU x) (w:=wallW x) hk he).1
  change Real.sqrt (rad true F (Q x)) = |wallU x| at hu
  apply (ht.positive hp).mp
  apply Real.sqrt_pos.mp
  rw [hu,abs_of_neg (signs (neg_mark hn hk)).1]
  exact neg_pos.mpr (signs (neg_mark hn hk)).1

theorem Good.order (ht : Good F) : a F < Z F ∧ Z F < Y F ∧ Y F < b F := by
  have h := ht.contacts
  have hl := ht.contact_inside (h.order.trans h.neg) h.left.1 h.left.2 h.lo
  have hr := ht.contact_inside h.neg h.right.1 h.right.2 h.hi
  exact ⟨hl.1,q_order h.neg h.order,hr.2⟩

theorem Good.z_smooth (ht : Good F) : ContDiffAt ℝ 2 Z F := by
  have hp : ContDiffAt ℝ 2 Q (l F) := by unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W; fun_prop
  exact hp.comp _ ht.walls.first
theorem Good.y_smooth (ht : Good F) : ContDiffAt ℝ 2 Y F := by
  have hp : ContDiffAt ℝ 2 Q (r F) := by unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W; fun_prop
  exact hp.comp _ ht.walls.second

def Safe (F : ℝ) : Prop := ∀ z ∈ Icc (Z F) (Y F), 0 < rad false F z

theorem safe_of_strip {t : ℝ} (hh : t ∈ Peak77.Scalar.strip false) : Safe (Peak77.F0-t) := by
  let G := Peak77.Nominal.graph hh
  have h := G.turns
  have he : a (Peak77.F0-t) = G.curve.z 0 := congrArg Prod.fst h.eq
  have hg : 40/1000 ≤ a (Peak77.F0-t) := by
    rw [he]
    change _ ≤ Aux.Q (G.u 0) (G.w 0)
    rw [G.qeq]
    exact (G.tile_at 0).2.2
  intro z hz
  have hp : 40/1000 ≤ z := hg.trans ((good_of_strip hh).order.1.le.trans hz.1)
  exact div_pos (by linarith only [Peak77.p_bounds.2,Peak77.p_bounds.1,
    mul_le_mul_of_nonneg_left hp Peak77.Coords.p_pos.le,Peak77.Nominal.kAt_pos (Peak77.F0-t) z])
    delta_pos

theorem E_smooth (i : Bool) : ContDiff ℝ 2 (E i) := by
  cases i
  · change ContDiff ℝ 2 H₁
    unfold H₁ ChordForm.H; fun_prop
  · change ContDiff ℝ 2 H₂
    unfold H₂ ChordForm.H; fun_prop

theorem k_smooth (hz : 0 < z) : ContDiffAt ℝ 2 (uncurry kAt) (F,z) := by
  exact (contDiffAt_const.mul (contDiffAt_fst.sub (contDiffAt_snd.log hz.ne'))).exp
theorem rad_smooth (hz : 0 < z) : ContDiffAt ℝ 2 (uncurry (rad i)) (F,z) := by
  cases i
  · exact ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).add (k_smooth hz)).div_const _
  · exact (((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).sub contDiffAt_const).sub
      (k_smooth hz)).div_const _

theorem f_smooth (hz : 0 < z) (hu : 0 < rad i F z) : ContDiffAt ℝ 2 (uncurry (f i)) (F,z) :=
  (((E_smooth i).contDiffAt.comp (F,z) contDiffAt_snd).mul ((rad_smooth hz).sqrt hu.ne')).div
    ((contDiffAt_snd.pow 2).mul (k_smooth hz))
    (mul_ne_zero (pow_ne_zero _ hz.ne') (Peak77.Nominal.kAt_pos _ _).ne')

theorem D_smooth (hz : 0 < z) (hu : 0 < rad i F z) : ContDiffAt ℝ 2 (uncurry (D i)) (F,z) := by
  have hd := delta_pos
  have hr := Real.sqrt_pos.mpr hu
  exact ((E_smooth i).contDiffAt.comp (F,z) contDiffAt_snd).div
    ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).mul ((rad_smooth hz).sqrt hu.ne'))
    (show 2*delta*z^2*Real.sqrt (rad i F z) ≠ 0 by positivity)

theorem dk (F z : ℝ) : HasDerivAt (fun t => kAt t z) (m*kAt F z) F := by
  apply ((((hasDerivAt_id' F).sub_const (Real.log z)).const_mul m).exp).congr_deriv
  unfold kAt
  ring

theorem drad (F z : ℝ) (i : Bool) : HasDerivAt (fun t => rad i t z) (sign i*m*kAt F z/delta) F := by
  cases i
  · exact (((dk F z).const_add (1-p+p*z)).div_const delta).congr_deriv (by simp [sign])
  · exact (((dk F z).const_sub (q*(1-z)-1)).div_const delta).congr_deriv (by simp [sign])

theorem f_der (hz : 0 < z) (hu : 0 < rad i F z) :
    Cap75.d1 (f i) F z = m*(sign i*D i F z-f i F z) := by
  have hk := Peak77.Nominal.kAt_pos F z
  have hr := Real.sqrt_pos.mpr hu
  have hd := (((drad F z i).sqrt hu.ne').const_mul (E i z)).div
    ((dk F z).const_mul (z^2)) (mul_pos (sq_pos_of_pos hz) hk).ne'
  have hf := (Cap75.d1_has ((f_smooth hz hu).differentiableAt (by norm_num))).unique hd
  rw [hf]
  unfold D f root
  field_simp [hz.ne',delta_pos.ne',hr.ne',hk.ne']

end
end Lower77
