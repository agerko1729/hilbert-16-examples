import Quartic75.Tangency.DYRows
import Quartic75.Tangency.DYForm

/-! # The rational wall differentials as formal series -/

namespace ChordFormula
noncomputable section
open PowerSeries (C coeff constantCoeff)
open Quartic75
local notation "PS" => PowerSeries ℝ
local notation "diff" => PowerSeries.derivative ℝ
local notation "Zs" => toSeries Q
local notation "Ks" => toSeries K
local notation "Us" => toSeries U
local notation "Ws" => toSeries W
local notation "Xs" => toSeries X

theorem Uzero : constantCoeff Us = Dyadic.ChordForm.wallU Dyadic.Contact.xi := by
  rw [toSeries_zero]
  change (c*x+e*d).val = _
  simp only [Term.val_mul,Term.val_add,data_c,data_e,x,d,Term.val_real,val_datum]
  unfold Dyadic.ChordForm.wallU Aux.U
  ring

theorem Wzero : constantCoeff Ws = Dyadic.ChordForm.wallW Dyadic.Contact.xi := by
  rw [toSeries_zero]
  change (e*x-c*d).val = _
  simp only [Term.val_mul,Term.val_sub,data_c,data_e,x,d,Term.val_real,val_datum]
  unfold Dyadic.ChordForm.wallW Aux.W
  ring

theorem UWsign : 0 < constantCoeff Us ∧ constantCoeff Ws < 0 := by
  rw [Uzero,Wzero]
  have h := Dyadic.ChordForm.xi_range
  exact Dyadic.ChordForm.wall_signs ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem qk : constantCoeff (Zs*Ks) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero Qpos.ne' Kpos.ne'

def quadratic (a b c : ℝ) (z : PS) : PS := C a + z*(C b + C c*z)

def wallE : PS :=
  quadratic Data.a0 Data.a1 Data.a2 Zs * Ws - quadratic Data.a3 Data.a4 Data.a5 Zs * Us

def wallT : PS :=
  C (Data.t0:ℝ) + Xs * quadratic Data.t1 Data.t3 Data.t5 (Xs*Xs)

def wallF : PS :=
  (C (Data.m:ℝ)*(wallE-C (Data.g:ℝ)*Ks)-wallT)*(Zs*Ks)⁻¹

theorem Agrees.subtract {a b : Row} {f g : PS} {n : ℕ}
    (ha : Agrees a f n) (hb : Agrees b g n) :
    Agrees (ChordFormula.add a (ChordFormula.times (-1) b)) (f-g) n := by
  simpa only [Term.val_neg, Term.val_one,map_neg,map_one,neg_one_mul,sub_eq_add_neg]
    using ha.add (hb.times (-1))

theorem A_agrees (a b c : ℚ) (n : ℕ) : Agrees (A a b c) (quadratic a b c Zs) n :=
  (toSeries_agrees Q n).quad (datum a) (datum b) (datum c)

theorem E_agrees (n : ℕ) : Agrees E wallE n :=
  ((A_agrees Data.a0 Data.a1 Data.a2 n).mul (toSeries_agrees W n)).subtract
    ((A_agrees Data.a3 Data.a4 Data.a5 n).mul (toSeries_agrees U n))

theorem T_agrees (n : ℕ) : Agrees T wallT n := by
  have h := toSeries_agrees X n
  exact (Agrees.singleton (datum Data.t0) n).add
    (h.mul ((h.mul h).quad (datum Data.t1) (datum Data.t3) (datum Data.t5)))

theorem Fp_agrees (n : ℕ) : Agrees (Fp n) (diff wallF) n := by
  have hk := toSeries_agrees K (n+1)
  have hq := toSeries_agrees Q (n+1)
  have hnum := (((E_agrees (n+1)).add (hk.times (-(datum Data.g)))).times m).subtract
    (T_agrees (n+1))
  unfold Fp wallF
  simpa only [m,val_datum,Term.val_neg,map_neg,neg_mul,sub_eq_add_neg]
    using (hnum.quotient (hq.mul hk) qk).deriv

def wallH (a b c : ℝ) : PS :=
  quadratic (((Data.m:ℝ)-1)*a) ((Data.m:ℝ)*b) (((Data.m:ℝ)+3/2)*c) Zs

def signedDelta (neg : Bool) : ℝ :=
  if neg then -Dyadic.ChordForm.delta else Dyadic.ChordForm.delta

def wallSide (a b c : ℝ) (s : PS) (neg : Bool) (l : ℕ) : PS :=
  (diff Zs * wallH a b c * s * (Zs*(Zs*Ks))⁻¹) *
    (Ks * (C (signedDelta neg) * (s*s))⁻¹)^l

def wallB (l : ℕ) : PS :=
  wallSide Data.a0 Data.a1 Data.a2 Ws true l -
  wallSide Data.a3 Data.a4 Data.a5 Us false l

private theorem H_agrees (a b c : ℚ) (n : ℕ) :
    Agrees (quad ((m-1)*datum a) (m*datum b) ((2*m+3).divide 2 * datum c) Q)
      (wallH a b c) n := by
  have h := (toSeries_agrees Q n).quad ((m-1)*datum a) (m*datum b)
    ((2*m+3).divide 2 * datum c)
  have he : (2*(Data.m:ℝ)+3)/2=(Data.m:ℝ)+3/2 := by ring
  simpa only [wallH,quadratic,Term.val_mul,Term.val_divide,Term.val_sub,Term.val_add,
    Term.val_two,Term.val_three,Term.val_one,Nat.cast_ofNat,m,val_datum,he] using h

theorem side_agrees (a b c : ℚ) (r : Row) (neg : Bool) (n l : ℕ)
    (hz : constantCoeff (toSeries r) ≠ 0) :
    Agrees (side a b c r neg n l) (wallSide a b c (toSeries r) neg l) n := by
  let s := toSeries r
  have hq := toSeries_agrees Q n
  have hk := toSeries_agrees K n
  have hr := toSeries_agrees r n
  have hs : (if neg then -(q-p) else q-p).val = signedDelta neg := by
    split_ifs <;> simp_all [signedDelta,Dyadic.ChordForm.delta,q,p]
  have hd : signedDelta neg ≠ 0 := by
    unfold signedDelta
    split_ifs <;> simp [Dyadic.ChordForm.delta_pos.ne']
  have hden : constantCoeff (C (signedDelta neg) * (s*s)) ≠ 0 := by
    simp only [map_mul,PowerSeries.constantCoeff_C]
    exact mul_ne_zero hd (mul_ne_zero hz hz)
  have hD := (hr.mul hr).times (if neg then -(q-p) else q-p)
  rw [hs] at hD
  induction l with
  | zero =>
    have h := ((toSeries_agrees Q (n+1)).deriv.mul (H_agrees a b c n)).mul hr
    have hd' : constantCoeff (Zs*(Zs*Ks)) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero Qpos.ne' qk
    simpa only [side,List.range_zero,List.foldl_nil,wallSide,pow_zero,mul_one]
      using h.quotient (hq.mul (hq.mul hk)) hd'
  | succ l ih =>
    have h := (hk.mul ih).quotient hD hden neg
    have he : wallSide a b c (toSeries r) neg (l+1) =
        Ks * wallSide a b c (toSeries r) neg l * (C (signedDelta neg)*(s*s))⁻¹ := by
      simp only [wallSide,pow_succ,s]
      ring
    rw [he]
    simpa only [side,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] using h

theorem B_agrees (n l : ℕ) : Agrees (B n l) (wallB l) n :=
  (side_agrees Data.a0 Data.a1 Data.a2 W true n l UWsign.2.ne).subtract
    (side_agrees Data.a3 Data.a4 Data.a5 U false n l UWsign.1.ne')


end
end ChordFormula
