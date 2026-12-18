import Quartic77.Macro.SmallMass

/-!
# The arc through U = 0

The signed square root of the relative Q deficit passes smoothly
through the turn. The changes in height use a finite geometric sum.
-/
namespace Low77.Turn
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

/-- Geometric sum with a removable singularity already cancelled. -/
def geo (n : ℕ) (w : ℝ) := ∑ i ∈ Finset.range n, w^i

theorem geo_id (n : ℕ) (w : ℝ) : geo n w * (1-w) = 1-w^n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [show geo (n+1) w = geo n w + w^n from Finset.sum_range_succ _ _,pow_succ]
    linear_combination ih

theorem geo_one (n : ℕ) : geo n 1 = n := by simp [geo]

theorem geo_nn (n : ℕ) {w : ℝ} (h : 0 ≤ w) : 0 ≤ geo n w :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg h _)

theorem geo_diff (n : ℕ) : Differentiable ℝ (geo n) := by
  unfold geo
  fun_prop

def R (F : ℝ) := Z true F 0
def T (F : ℝ) := k true F 0
def Qj (F : ℝ) (j : Bool) := Q (x j F)
def Kj (F : ℝ) (j : Bool) := K (x j F)
def Xj (F : ℝ) (i j : Bool) := X i (x j F)
def y (F : ℝ) (j : Bool) := Real.sqrt (1-Qj F j/R F)
def N (s : ℝ) := 1 - s^2
def z (F s : ℝ) := R F * N s
def kap (F s : ℝ) := weight F / (z F s)^Chart.m

local notation "p" => C false
local notation "q" => C true
local notation "δ" => d false

def V2 (F s : ℝ) := (q * R F + kap F s * geo 2789 (N s)) / δ
def D2 (F s : ℝ) := (1-p + p*z F s - kap F s) / δ
def mag (i : Bool) (F s : ℝ) := Real.sqrt (if i then V2 F s else D2 F s)
def coord (i : Bool) (F s : ℝ) := if i then s*mag i F s else -mag i F s
def sec (i : Bool) (s : ℝ) := if i then 1 else s
def jac (i : Bool) (F s : ℝ) :=
  R F * (C i + Chart.m * kap F s / z F s) * sec i s / (δ*mag i F s)

structure Span (F : ℝ) : Prop where
  good : Good F
  lower : Xj F true false ≤ 0
  upper : 0 ≤ Xj F true true
  west : ∀ j, Xj F false j < 0
  order : Qj F true ≤ Qj F false

structure Interior (F s : ℝ) : Prop where
  zpos : 0 < z F s
  wpos : 0 < D2 F s

variable {F s : ℝ}

theorem R_pos (F : ℝ) : 0 < R F := Z_pos true F 0
theorem T_pos (F : ℝ) : 0 < T F := k_pos true F 0
theorem crest (F : ℝ) : q*R F - T F = q-1 := by
  simpa only [R,T,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using conic true F 0
theorem crest_weight (F : ℝ) : (R F)^Chart.m*T F = weight F := weight_eq true F 0

theorem Q_le (h : Good F) (j : Bool) : Qj F j ≤ R F := by
  by_contra! hd
  have hk : Kj F j ≤ T F := by
    have hc : (Qj F j)^Chart.m*Kj F j = weight F := h.weight_at j
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (R_pos F) Chart.m)
    calc
      _ ≤ (Qj F j)^Chart.m*Kj F j :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (R_pos F).le hd.le Chart.m_pos.le)
          (h.pos j).2.le
      _ = _ := hc.trans (crest_weight F).symm
  have he : q*Qj F j-Kj F j = q-1 + -δ*(Xj F true j)^2 := wall_conic true (x j F)
  linarith only [mul_lt_mul_of_pos_left hd (C_pos true),hk,he,crest F,
    mul_nonneg Mid.d_pos.le (sq_nonneg (Xj F true j))]

theorem y_nn (F : ℝ) (j : Bool) : 0 ≤ y F j := Real.sqrt_nonneg _
theorem y_sq (h : Good F) (j : Bool) : (y F j)^2 = 1-Qj F j / R F :=
  Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (R_pos F)).mpr (Q_le h j)))

theorem z_y (h : Good F) (j : Bool) : z F (y F j) = Qj F j := by
  rw [z,N,y_sq h,sub_sub_cancel,mul_div_cancel₀ _ (R_pos F).ne']

theorem kap_y (h : Good F) (j : Bool) : kap F (y F j) = Kj F j := by
  rw [kap,z_y h,div_eq_iff (Real.rpow_pos_of_pos (show 0 < Qj F j from (h.pos j).1) _).ne']
  exact (h.weight_at j).symm.trans (mul_comm _ _)

theorem Span.ys (h : Span F) : y F false ≤ y F true :=
  Real.sqrt_le_sqrt (sub_le_sub_left (div_le_div_of_nonneg_right h.order (R_pos F).le) _)

theorem Span.over (h : Span F) (hs : |s| ≤ y F true) : Qj F true ≤ z F s := by
  have hl := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at hl
  rw [← z_y h.good true]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (R_pos F).le

theorem Span.interior (h : Span F) (hs : |s| ≤ y F true) : Interior F s := by
  have hq : 0 < Qj F true := (h.good.pos true).1
  have hz := h.over hs
  have hk : kap F s ≤ Kj F true := by
    rw [← kap_y h.good true,kap,kap,z_y h.good]
    exact div_le_div_of_nonneg_left (weight_pos _).le (Real.rpow_pos_of_pos hq _)
      (Real.rpow_le_rpow hq.le hz Chart.m_pos.le)
  refine ⟨hq.trans_le hz,div_pos ?_ Mid.d_pos⟩
  have he : p*Qj F true-Kj F true = p-1+δ*(Xj F false true)^2 := wall_conic false (x true F)
  linarith only [mul_le_mul_of_nonneg_left hz (C_pos false).le,hk,he,
    mul_pos Mid.d_pos (sq_pos_of_neg (h.west true))]

theorem Interior.npos (h : Interior F s) : 0 < N s :=
  pos_of_mul_pos_right h.zpos (R_pos F).le
theorem Interior.kpos (h : Interior F s) : 0 < kap F s :=
  div_pos (weight_pos _) (Real.rpow_pos_of_pos h.zpos _)
theorem Interior.vpos (h : Interior F s) : 0 < V2 F s :=
  div_pos (add_pos_of_pos_of_nonneg (mul_pos (C_pos true) (R_pos F))
    (mul_nonneg h.kpos.le (geo_nn 2789 h.npos.le))) Mid.d_pos
theorem Interior.pos (h : Interior F s) (i : Bool) : 0 < mag i F s := by
  cases i
  · exact Real.sqrt_pos.mpr h.wpos
  · exact Real.sqrt_pos.mpr h.vpos
theorem Interior.k_eq (h : Interior F s) :
    kap F s * (N s)^2789 = T F := by
  rw [kap,← crest_weight F,z,Real.mul_rpow (R_pos F).le h.npos.le,
    ← EllipseRef77.power_m (N s)]
  field_simp [(Real.rpow_pos_of_pos (R_pos F) Chart.m).ne',
    (Real.rpow_pos_of_pos h.npos Chart.m).ne']

theorem Interior.k_top (_h : Interior F s) (hg : Good F) :
    kap F s = Kj F true*(Qj F true / z F s)^(2789:ℕ) := by
  have he : (Qj F true)^Chart.m*Kj F true = weight F := hg.weight_at true
  rw [kap,← he,div_pow,EllipseRef77.power_m,EllipseRef77.power_m,mul_comm ((Qj F true)^2789),mul_div_assoc]

end
end Low77.Turn
