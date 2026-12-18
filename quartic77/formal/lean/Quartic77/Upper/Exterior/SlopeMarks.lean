import Quartic77.Upper.Exterior.SlopeGate
import Quartic77.Exterior.PKProbeHeight

/-! # Ordering the height marks by the left wall coordinate -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open PK77 (den)
open Gate (place)
set_option autoImplicit false
variable {F u x y : ℝ}

structure Left (x : ℝ) : Prop where
  qpos : 0 < Q x
  kneg : K x < 0
  ex : x < Low77.epX false
  dneg : den x < 0

theorem Good.isLeft (h : Good F) : Left (l F) :=
  ⟨h.contacts.left.1,h.contacts.left.2,h.contacts.order.trans h.right,h.transverse.1⟩

theorem Left.neg (hx : Left x) : x < 0 := by linarith only [hx.ex,Low77.ep_left.2]

theorem Left.less (hx : Left x) (hy : Left y) (ho : x < y) :
    Contact.height x < Contact.height y := by
  have safe {s : ℝ} (h : s ∈ Icc x y) : 0 < Q s ∧ K s < 0 := by
    have hv := h.2.trans_lt hy.ex
    constructor
    · rcases h.1.eq_or_lt with rfl|h'
      · exact hx.qpos
      · exact hx.qpos.trans (q_order (h.2.trans_lt hy.neg) h')
    · rw [Low77.K_split]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Contact.a_pos (sub_neg.mpr hv))
        (sub_pos.mpr (hv.trans Low77.ep_order))
  have hs : StrictMonoOn den (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (den_der x).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨hq,hk⟩ := safe (Ioo_subset_Icc_self ht)
    exact den_inc hq hk (ht.2.trans hy.ex)
  have he : StrictMonoOn Contact.height (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ h => (PK77.Move.wall_der (safe h).1 (safe h).2).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hd := hs (Ioo_subset_Icc_self ht) ⟨ho.le,le_rfl⟩ ht.2
    obtain ⟨hq,hk⟩ := safe (Ioo_subset_Icc_self ht)
    rw [(PK77.Move.wall_der hq hk).deriv]
    exact div_pos_of_neg_of_neg (hd.trans hy.dneg) (mul_neg_of_pos_of_neg (mul_pos Chart.m_pos hq) hk)
  exact he ⟨le_rfl,ho.le⟩ ⟨ho.le,le_rfl⟩ ho

theorem Left.le (hx : Left x) (hy : Left y) : Contact.height x ≤ Contact.height y ↔ x ≤ y := by
  constructor
  · exact fun h => le_of_not_gt fun he => (hy.less hx he).not_ge h
  · intro h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (hx.less hy h).le

theorem in_height (ht : Good F) (hx : Left x) (hy : Left y) :
    F ∈ Icc (Contact.height x) (Contact.height y) ↔ l F ∈ Icc x y := by
  have hc := Good.isLeft ht
  rw [mem_Icc,mem_Icc,←hx.le hc,←hc.le hy,ht.contacts.lo]

structure Mark where
  t : ℤ
  Qlog : ℤ
  Klog : ℤ

namespace Mark
open Fine77 PK77.Cert
variable {z : Mark}

def xi (z : Mark) := intI z.t z.t (2^50)
def qi (z : Mark) := QI z.xi
def ki (z : Mark) := subI (k0I.add (((numI 2).mul bI).mul z.xi)) (aI.mul (sqI z.xi))
def di (z : Mark) := (z.qi.mul (KdI z.xi)).add ((mI.mul z.ki).mul (QdI z.xi))
def low (z : Mark) : ℤ := 2789*z.Qlog+z.Klog
def high (z : Mark) := z.low+5580
def Check (z : Mark) :=
  z.t < 0 ∧ 0 < z.qi.lo ∧ z.ki.hi < 0 ∧ z.di.hi < 0 ∧ logOK z.qi z.Qlog ∧ logOK z.ki.neg z.Klog
  deriving Decidable

noncomputable def level (z : Mark) := Contact.height (place z.t)
noncomputable def value (t : ℤ) : ℝ := t/2789000000000

theorem value_le {a b : ℤ} (h : a ≤ b) : value a ≤ value b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)

theorem xfit (z : Mark) : Fit z.xi (place z.t) := by
  apply intF _ _ _ (by positivity)
  simp only [Int.cast_pow,Int.cast_ofNat,place,Quartic77.Packed.real]
  exact ⟨le_rfl,le_rfl⟩

theorem qfit (z : Mark) : Fit z.qi (Q (place z.t)) := QF z.xfit

theorem kfit (z : Mark) : Fit z.ki (K (place z.t)) := by
  rw [Low77.K_eq]
  exact (k0F.add ((twoF.mul bF).mul z.xfit)).sub (aF.mul z.xfit.sq)

theorem dfit (z : Mark) : Fit z.di (den (place z.t)) :=
  (z.qfit.mul (KdF z.xfit)).add ((mF.mul z.kfit).mul (QdF z.xfit))

theorem Check.left (h : z.Check) : Left (place z.t) := by
  have hz := _root_.Dyadic.S_pos
  have hn : place z.t < 0 := div_neg_of_neg_of_pos (show (z.t:ℝ)<0 by exact_mod_cast h.1) (by positivity)
  have hp := pos_of_mul_pos_right ((Int.cast_pos.mpr h.2.1).trans_le z.qfit.1) hz.le
  have hk := neg_of_mul_neg_right (z.kfit.2.trans_lt (show (z.ki.hi:ℝ)<0 by exact_mod_cast h.2.2.1)) hz.le
  have hd := neg_of_mul_neg_right (z.dfit.2.trans_lt (show (z.di.hi:ℝ)<0 by exact_mod_cast h.2.2.2.1)) hz.le
  exact ⟨hp,hk,neg_mark hn hk,hd⟩

theorem Check.bounds (h : z.Check) : z.level ∈ Icc (value z.low) (value z.high) := by
  have hs := _root_.Dyadic.S_pos
  have hl := Low77.LogOK.bounds h.2.2.2.2.1
    (z.qfit.range _ _ _ ⟨Int.cast_pos.mp hs,le_rfl,le_rfl⟩)
  have hr := Low77.LogOK.bounds h.2.2.2.2.2
    (z.kfit.neg.range _ _ _ ⟨Int.cast_pos.mp hs,le_rfl,le_rfl⟩)
  rw [Real.log_neg_eq_log] at hr
  unfold level Contact.height value high low
  rw [Chart.m_eq]
  push_cast at hl hr ⊢
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

theorem Check.le {y : Mark} (h : z.Check) (hy : y.Check) (ho : z.t ≤ y.t) : z.level ≤ y.level :=
  (h.left.le hy.left).mpr (Gate.place_le ho)

end Mark
end Lower77.Box
