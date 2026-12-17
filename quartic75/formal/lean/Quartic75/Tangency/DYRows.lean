import Quartic75.Tangency.DYFormula
import Quartic75.Tangency.DYPowers

/-!
# Row arithmetic and truncated formal power series

Every scalar operation evaluates to its real counterpart. Agreement of
a row with a formal series through degree n-1 uses zero padding.
-/
namespace ChordFormula
noncomputable section
namespace Term

@[simp] theorem val_int (n : ℤ) : (int n).val = n := rfl
@[simp] theorem val_real (x : ℝ) : (real x).val = x := rfl
@[simp] theorem val_zero : (0 : Term).val = 0 := by exact Int.cast_zero
@[simp] theorem val_one : (1 : Term).val = 1 := by exact Int.cast_one
@[simp] theorem val_two : (2 : Term).val = 2 := by exact Int.cast_ofNat _
@[simp] theorem val_three : (3 : Term).val = 3 := by exact Int.cast_ofNat _

@[simp] theorem val_neg (x : Term) : (-x).val = -x.val := by
  cases x
  · exact Int.cast_neg _
  · rfl

private theorem val_plusInt (x : ℝ) (n : ℤ) :
    (plusInt x n).val = x+(n:ℝ) := by
  unfold plusInt
  split_ifs with h <;> simp [h]

@[simp] theorem val_add (x y : Term) : (x+y).val = x.val + y.val := by
  cases x <;> cases y
  · exact Int.cast_add _ _
  · exact (val_plusInt _ _).trans (add_comm _ _)
  · exact val_plusInt _ _
  · rfl

@[simp] theorem val_sub (x y : Term) : (x-y).val = x.val - y.val := by
  change (x + (-y)).val = _
  rw [val_add,val_neg,sub_eq_add_neg]

private theorem val_timesNat (n : ℕ) (x : ℝ) :
    (timesNat n x).val = (n:ℝ)*x := by
  unfold timesNat
  split_ifs with h h' <;> simp_all

private theorem val_timesInt (n : ℤ) (x : ℝ) :
    (timesInt n x).val = (n:ℝ)*x := by
  unfold timesInt
  split_ifs with h
  · have h' : -(n.natAbs:ℝ) = n := by
      exact_mod_cast (show -(n.natAbs:ℤ) = n by omega)
    rw [val_neg,val_timesNat,← neg_mul,h']
  · have h' : (n.natAbs:ℝ) = n := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z:ℝ)) (show (n.natAbs:ℤ) = n by omega)
    rw [val_timesNat,h']

@[simp] theorem val_mul (x y : Term) : (x*y).val = x.val * y.val := by
  cases x <;> cases y
  · exact Int.cast_mul _ _
  · exact val_timesInt _ _
  · exact (val_timesInt _ _).trans (mul_comm _ _)
  · rfl

@[simp] theorem val_inv (x : Term) : x.inv.val = x.val⁻¹ := rfl

@[simp] theorem val_divide (x : Term) (n : ℕ) :
    (x.divide n).val = x.val / (n:ℝ) := by
  unfold divide
  split_ifs with h <;> simp [h]

end Term

@[simp] theorem val_datum (q : ℚ) : (datum q).val = (q:ℝ) := rfl

@[simp] theorem length_tab (n : ℕ) (f : ℕ → Term) : (tab n f).length = n := by
  simp [tab]

theorem atD_tab {n i : ℕ} (f : ℕ → Term) (hi : i < n) : atD (tab n f) i = f i := by
  rw [atD,List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [tab]

theorem atD_out {r : Row} {i : ℕ} (h : r.length ≤ i) : atD r i = 0 :=
  List.getD_eq_default _ _ h

theorem val_sumN (n : ℕ) (f : ℕ → Term) :
    (sumN n f).val = ∑ i ∈ Finset.range n, (f i).val := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [sumN,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Term.val_add]

theorem byOrder_succ (n : ℕ) (f : Row → ℕ → Term) :
    byOrder (n+1) f = byOrder n f ++ [f (byOrder n f) n] := by
  simp only [byOrder,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

@[simp] theorem length_byOrder (n : ℕ) (f : Row → ℕ → Term) :
    (byOrder n f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [byOrder_succ,ih]

theorem byOrder_match {f : Row → ℕ → Term} {g : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, ∀ r : Row, (∀ j < i, (atD r j).val = g j) → (f r i).val = g i) :
    ∀ i < n, (atD (byOrder n f) i).val = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    intro i hi
    rw [byOrder_succ]
    by_cases hj : i < n
    · rw [atD,List.getD_append _ _ _ _ (by simpa using hj)]
      exact prev i hj
    · have he : i = n := by omega
      subst i
      have last (r : Row) (x : Term) : atD (r ++ [x]) r.length = x := by
        simp [atD,List.getD_eq_getElem?_getD]
      rw [show atD (byOrder n f ++ [f (byOrder n f) n]) n = f (byOrder n f) n
        from (by simpa only [length_byOrder] using last (byOrder n f) (f (byOrder n f) n))]
      exact h n hi _ prev

def Agrees (r : Row) (f : PowerSeries ℝ) (n : ℕ) : Prop :=
  ∀ i < n, (atD r i).val = PowerSeries.coeff i f

def toSeries (r : Row) : PowerSeries ℝ := PowerSeries.mk (fun i => (atD r i).val)

theorem toSeries_agrees (r : Row) (n : ℕ) : Agrees r (toSeries r) n := by
  intro i _
  simp only [toSeries,PowerSeries.coeff_mk]

local notation "PS" => PowerSeries ℝ
open PowerSeries (C coeff constantCoeff)
open Quartic75

@[simp] theorem toSeries_zero (r : Row) : constantCoeff (toSeries r) = (atD r 0).val := by
  simpa using (toSeries_agrees r 1 0 (by decide)).symm

theorem data_c : c.val = (Data.c:ℝ) := by
  simp [c,t,Data.c,pow_two,div_eq_mul_inv]

theorem data_e : e.val = (Data.e:ℝ) := by
  simp [e,t,Data.e,pow_two,div_eq_mul_inv]

theorem Qzero : constantCoeff (toSeries Q) = Dyadic.Contact.Q Dyadic.Contact.xi := by
  rw [toSeries_zero,Dyadic.Contact.Q,Chart.Q_formula]
  change (1-d*d-x*x).val = _
  simp only [Term.val_one,Term.val_sub,Term.val_mul,x,d,Term.val_real,val_datum]
  ring

theorem Kzero : constantCoeff (toSeries K) = Dyadic.Contact.K Dyadic.Contact.xi := by
  rw [toSeries_zero]
  change ((-(p*c*c+q*e*e)*x+2*(q-p)*c*e*d)*x+(1-(p*e*e+q*c*c)*d*d)).val = _
  simp only [Term.val_one,Term.val_two,Term.val_sub,Term.val_mul,Term.val_add,
    Term.val_neg,data_c,data_e,x,d,p,q,Term.val_real,val_datum]
  unfold Dyadic.Contact.K Chart.K Aux.K Aux.U Aux.W
  ring

theorem Qpos : 0 < constantCoeff (toSeries Q) := Qzero.symm ▸ Dyadic.Contact.xi_Q
theorem Kpos : 0 < constantCoeff (toSeries K) := Kzero.symm ▸ Dyadic.Contact.xi_K

variable {a b : Row} {f g : PS} {n : ℕ}

theorem Agrees.shorten (h : Agrees a f n) {k : ℕ} (hk : k ≤ n) :
    Agrees a f k := fun i hi => h i (hi.trans_le hk)

theorem Agrees.add (ha : Agrees a f n) (hb : Agrees b g n) :
    Agrees (ChordFormula.add a b) (f+g) n := by
  have aux (r s : Row) (h : s.length ≤ r.length) (i : ℕ) :
      (atD (tab r.length fun j => atD r j + atD s j) i).val =
        (atD r i).val + (atD s i).val := by
    by_cases hi : i < r.length
    · rw [atD_tab _ hi,Term.val_add]
    · have hr := not_lt.mp hi
      rw [atD_out (by simpa only [length_tab] using hr),atD_out hr,atD_out (h.trans hr)]
      simp
  intro i hi
  rw [map_add,← ha i hi,← hb i hi]
  unfold ChordFormula.add
  split_ifs with h
  · exact (aux _ _ h.le i).trans (add_comm _ _)
  · exact aux _ _ (not_lt.mp h) i

theorem Agrees.times (ha : Agrees a f n) (s : Term) :
    Agrees (ChordFormula.times s a) (C s.val * f) n := by
  intro i hi
  rw [PowerSeries.coeff_C_mul,← ha i hi]
  by_cases h : i < a.length
  · simp [ChordFormula.times,atD,h]
  · rw [atD_out (by simpa [ChordFormula.times] using not_lt.mp h),atD_out (not_lt.mp h)]
    simp

theorem Agrees.deriv (ha : Agrees a f (n+1)) :
    Agrees (ChordFormula.deriv a) (PowerSeries.derivative ℝ f) n := by
  intro i hi
  rw [PowerSeries.coeff_derivative,← ha (i+1) (by omega)]
  by_cases h : i < a.length-1
  · rw [ChordFormula.deriv,atD_tab _ h]
    simp only [Term.val_mul,Term.val_int,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact mul_comm _ _
  · rw [atD_out (by simpa [ChordFormula.deriv] using not_lt.mp h),atD_out (by omega)]
    simp

theorem Agrees.mul (ha : Agrees a f n) (hb : Agrees b g n) :
    Agrees (ChordFormula.mul a b) (f*g) n := by
  intro i hi
  rw [Powers.convolution]
  have he (j : ℕ) (hj : j < i+1) :
      (atD a j * atD b (i-j)).val = coeff j f * coeff (i-j) g := by
    rw [Term.val_mul,ha j (by omega),hb (i-j) (by omega)]
  by_cases h : i < a.length+b.length-1
  · rw [ChordFormula.mul,atD_tab _ h,val_sumN]
    trans ∑ j ∈ Finset.range (i+1), (atD a j * atD b (i-j)).val
    · apply Finset.sum_subset (Finset.range_mono (min_le_right _ _))
      intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      rw [Term.val_mul,atD_out (by omega),Term.val_zero,zero_mul]
    · exact Finset.sum_congr rfl fun j hj => he j (Finset.mem_range.mp hj)
  · rw [atD_out (by simpa [ChordFormula.mul] using not_lt.mp h),Term.val_zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← he j hj,Term.val_mul]
    by_cases hj' : a.length ≤ j
    · rw [atD_out hj',Term.val_zero,zero_mul]
    · rw [atD_out (r:=b) (by omega),Term.val_zero,mul_zero]

theorem Agrees.quotient (ha : Agrees a f n) (hb : Agrees b g n)
    (hn : constantCoeff g ≠ 0) (negative := false) :
    Agrees (ChordFormula.quotient a b n negative) (f*g⁻¹) n := by
  unfold Agrees ChordFormula.quotient
  apply byOrder_match
  intro i hi r hr
  have invval : (if negative then -(-(atD b 0)).inv else (atD b 0).inv).val =
      (coeff 0 g)⁻¹ := by
    split_ifs <;> simp only [Term.val_neg,Term.val_inv,inv_neg,neg_neg,hb 0 (by omega)]
  have hs : (sumN (min i (b.length-1)) fun j => atD b (j+1) * atD r (i-(j+1))).val =
      ∑ j ∈ Finset.range i, coeff (j+1) g * coeff (i-(j+1)) (f*g⁻¹) := by
    rw [val_sumN]
    trans ∑ j ∈ Finset.range i, (atD b (j+1) * atD r (i-(j+1))).val
    · apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
      intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      rw [Term.val_mul,atD_out (by omega),Term.val_zero,zero_mul]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Term.val_mul,hb _ (by omega),hr _ (by omega)]
  rw [Powers.quotient_coeff f g hn i,div_eq_mul_inv]
  simp only [Term.val_mul,Term.val_sub,invval,ha i hi,hs]

theorem Agrees.singleton (s : Term) (n : ℕ) : Agrees [s] (C s.val) n := by
  intro i hi
  cases i <;> simp [atD,PowerSeries.coeff_C]

theorem Agrees.quad (ha : Agrees a f n) (s t u : Term) :
    Agrees (ChordFormula.quad s t u a) (C s.val + f * (C t.val + C u.val * f)) n :=
  (Agrees.singleton s n).add (ha.mul ((Agrees.singleton t n).add (ha.times u)))

end
end ChordFormula
