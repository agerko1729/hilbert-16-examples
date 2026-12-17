import Quartic77.Upper.Exterior.Vertices
import Quartic77.Upper.Exterior.WallConcave
import Quartic77.Upper.Exterior.SlopeLink

/-! # Two buffers around the wall maximum and the upper cutoff -/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open PK77.Cert (logOK fi logF)
open Fine77 (Fit QF QI intI intF mF)
set_option autoImplicit false
set_option maxRecDepth 16384
variable {x y s F l r : ℝ}

theorem left_of (hx : ok x) (hy : ok y) (hs : 0 < x*y)
    (ht : Contact.height x < Contact.height y) (hd : PK77.den x < 0) : x < y := by
  have hp : 0 < slope x := div_pos_of_neg_of_neg hd (mul_neg_of_pos_of_neg (mul_pos Chart.m_pos hx.1) hx.2)
  have hh := tangent hx hy hs
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith only [hh,ht,sq_nonneg (x-y)]) hp.le)

theorem right_of (hx : ok x) (hy : ok y) (hs : 0 < x*y)
    (ht : Contact.height x < Contact.height y) (hd : 0 < PK77.den x) : y < x := by
  have hp : slope x < 0 := div_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg (mul_pos Chart.m_pos hx.1) hx.2)
  have hh := tangent hx hy hs
  exact sub_neg.mp (neg_of_mul_pos_left (by linarith only [hh,ht,sq_nonneg (x-y)]) hp.le)

def pI (i : ℤ) := intI i i 1000000
noncomputable def pt (i : ℤ) : ℝ := i/1000000

theorem point (i : ℤ) : Fit (pI i) (pt i) :=
  intF _ _ _ (by norm_num) ⟨le_rfl,le_rfl⟩

def Test (i u v a b : ℤ) :=
    0 < (QI (pI i)).lo ∧ (Marks.KI (pI i)).hi < 0 ∧ logOK (QI (pI i)) u ∧
    logOK (Marks.KI (pI i)).neg v ∧ PK77.Cert.slot (fi u v) a b 10000000
  deriving Decidable

theorem Test.bound {i u v a b : ℤ} (h : Test i u v a b) :
    ok (pt i) ∧ (a:ℝ)/10000000 < Contact.height (pt i) ∧ Contact.height (pt i) < (b:ℝ)/10000000 := by
  have hz := QF (point i)
  have hk := Marks.KF (point i)
  have he := (logF hz h.2.2.1).add ((logF hk.neg h.2.2.2.1).div mF (by decide +kernel))
  rw [Real.log_neg_eq_log] at he
  exact ⟨⟨Marks.pos hz h.1,Marks.neg hk h.2.1⟩,h.2.2.2.2.bounds he⟩

noncomputable def start := Peak77.F0-5/10^6

theorem start_mem : h start ∈ Peak77.Scalar.strip false := by
  change 4/10^6 < Peak77.F0-start ∧ Peak77.F0-start < 293/100
  unfold start
  constructor <;> linarith

theorem start_b : -1028688/10^7 < start ∧ start < -1028687/10^7 := by
  unfold start
  constructor <;> linarith only [Box.F0fit.1,Box.F0fit.2]

theorem limits (hx : ok s) (hn : s < 0) (hs : start ≤ Contact.height s) :
    -124934/10^6 ≤ s ∧ s ≤ -124444/10^6 := by
  have h₁ := (show Test (-124934) (-100849017) (-5635109368) (-1028700) (-1028690) by decide +kernel).bound
  have h₂ := (show Test (-124444) (-100713865) (-6016548405) (-1028720) (-1028710) by decide +kernel).bound
  have hd := Marks.neg (Marks.DF (point (-124934))) (by decide +kernel)
  have he := Marks.pos (Marks.DF (point (-124444))) (by decide +kernel)
  push_cast at h₁ h₂
  have hl := left_of h₁.1 hx (mul_pos_of_neg_of_neg (by norm_num [pt]) hn)
    (by linarith only [h₁.2.2,hs,start_b.1]) hd
  have hr := right_of h₂.1 hx (mul_pos_of_neg_of_neg (by norm_num [pt]) hn)
    (by linarith only [h₂.2.2,hs,start_b.1]) he
  unfold pt at hl hr
  push_cast at hl hr
  constructor <;> linarith only [hl,hr]

theorem includes (h : Contacts F l r) (hs : ok s) (hn : s < 0)
    (ht : F < Contact.height s) : s ∈ Ioo l r := by
  obtain ⟨a,b,ha,hb,hc⟩ := Peak77.Nominal.exists_negative hs.1 hs.2 hn ht
  obtain ⟨hl,hr⟩ := Prod.mk.inj (ha.eq.symm.trans h.eq)
  exact ⟨hl ▸ hb,hr ▸ hc⟩

theorem wide (h : Contacts F l r) (hf : F ≤ start) : 1/10000 ≤ r-l := by
  have h₁ := (show Test (-124790) (-100809242) (-5732970831) (-1028650) (-1028640) by decide +kernel).bound
  have h₂ := (show Test (-124550) (-100743056) (-5920853271) (-1028665) (-1028655) by decide +kernel).bound
  push_cast at h₁ h₂
  have hl := (includes h h₁.1 (by norm_num [pt]) (by linarith only [h₁.2.1,hf,start_b.2])).1
  have hr := (includes h h₂.1 (by norm_num [pt]) (by linarith only [h₂.2.1,hf,start_b.2])).2
  unfold pt at hl hr
  push_cast at hl hr
  linarith only [hl,hr]

theorem height_floor (h : 4818/100000 ≤ Real.exp F) : -303284/100000 < F := by
  have he := (show Low77.LogOK 4818 4818 100000 (-303283) (-303280) 100000 by decide +kernel).bounds
    ⟨le_rfl,le_rfl⟩
  push_cast at he
  linarith only [he.1,(Real.log_le_iff_le_exp (by positivity)).mpr h]

theorem upper_limit (hx : ok s) (hn : 0 < s) (hs : -304/100 ≤ Contact.height s) :
    93294/100000 ≤ s ∧ s ≤ 934/1000 := by
  have h := (show Test 934000 (-3050779413) (-6014119138) (-30600000) (-30500000) by decide +kernel).bound
  have he := Marks.pos (Marks.DF (point 934000)) (by decide +kernel)
  push_cast at h
  have hr := right_of h.1 hx (mul_pos (by norm_num [pt]) hn) (by linarith only [h.2.2,hs]) he
  unfold pt at hr
  push_cast at hr
  exact ⟨by linarith only [pos_mark hn hx.2,Low77.ep_right.1],by linarith only [hr]⟩

end Lower77.Wall
