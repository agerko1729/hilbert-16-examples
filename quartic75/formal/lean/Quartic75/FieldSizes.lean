import Quartic75.FieldModel
import Quartic75.FieldCorrection

/-!
# Bounds on the sizes of the perturbation coefficients

The bounds follow the homogeneous expressions. The triangle inequality
replaces both additions and subtractions by sums of majorants.
-/
namespace Quartic75.Model
open Form Data
noncomputable section
variable {n m : ℕ} {A B : Form n} {C : Form m} {a b k h : ℚ}

private theorem sumBound (u : A.size ≤ a) (v : B.size ≤ b) :
    (A ⊞ B).size ≤ a+b := add_le_add u v

private theorem negBound (u : A.size ≤ a) : (neg A).size ≤ a := by
  simpa [neg, size] using u

private theorem subBound (u : A.size ≤ a) (v : B.size ≤ b) :
    (A ⊟ B).size ≤ a+b := sumBound u (negBound v)

private theorem mulBound (u : A.size ≤ a) (v : C.size ≤ b) :
    (A ⊠ C).size ≤ a*b := mul_le_mul u v C.size_nonneg (A.size_nonneg.trans u)

private theorem scaleBound (u : |k| ≤ a) (v : A.size ≤ b) :
    (k •ₕ A).size ≤ a*b := mul_le_mul u v A.size_nonneg ((abs_nonneg k).trans u)

private theorem absMul (u : |k| ≤ a) (v : |h| ≤ b) : |k*h| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul u v (abs_nonneg h) ((abs_nonneg k).trans u)

private theorem absSum (u : |k| ≤ a) (v : |h| ≤ b) : |k+h| ≤ a+b :=
  (abs_add_le k h).trans (add_le_add u v)

private theorem absSub (u : |k| ≤ a) (v : |h| ≤ b) : |k-h| ≤ a+b :=
  (abs_sub k h).trans (add_le_add u v)

-- Infix operators combine proofs using the same order as the expressions.
local infixl:65 " ⊕ᵦ " => sumBound
local infixl:65 " ⊖ᵦ " => subBound
local infixl:70 " ⊗ᵦ " => mulBound
local infixr:73 " •ᵦ " => scaleBound

set_option maxHeartbeats 1600000 in
theorem sizes :
    P0.size ≤ 10^9 ∧ P1.size ≤ 10^9 ∧ P2.size ≤ 10^9 ∧
    H0.size ≤ 10^9 ∧ H1.size ≤ 10^9 ∧ H2.size ≤ 10^9 := by
  have X : Form.x.size ≤ 1 := le_rfl
  have L : Form.l.size ≤ 1 := le_rfl
  have Z : Form.z.size ≤ 1 := le_rfl
  have hZ2 : Z2.size ≤ 1 := (Z ⊗ᵦ Z).trans (by norm_num)
  have hZ3 : Z3.size ≤ 1 := (hZ2 ⊗ᵦ Z).trans (by norm_num)
  have hZ4 : Z4.size ≤ 1 := (hZ2 ⊗ᵦ hZ2).trans (by norm_num)
  have hX2 : X2.size ≤ 1 := (X ⊗ᵦ X).trans (by norm_num)
  have hX3 : X3.size ≤ 1 := (hX2 ⊗ᵦ X).trans (by norm_num)
  have hX4 : X4.size ≤ 1 := (hX2 ⊗ᵦ hX2).trans (by norm_num)
  have h2 : |(-2:ℚ)| ≤ 2 := by norm_num
  have hHalf : |(1/2:ℚ)| ≤ 1 := by norm_num
  have hU : U.size ≤ 3 := (c_size •ᵦ X ⊖ᵦ e_size •ᵦ (L ⊖ᵦ d_size •ᵦ Z)).trans (by norm_num)
  have hW : W.size ≤ 3 := (e_size •ᵦ X ⊕ᵦ c_size •ᵦ (L ⊖ᵦ d_size •ᵦ Z)).trans (by norm_num)
  have hQ : Q.size ≤ 19 := (hZ2 ⊖ᵦ hU ⊗ᵦ hU ⊖ᵦ hW ⊗ᵦ hW).trans (by norm_num)
  have hK : K.size ≤ 235 := (hZ2 ⊖ᵦ p_size •ᵦ (hU ⊗ᵦ hU) ⊖ᵦ q_size •ᵦ (hW ⊗ᵦ hW)).trans (by norm_num)
  have hShift : shift.size ≤ 600 := (uU_size •ᵦ hU ⊕ᵦ uW_size •ᵦ hW).trans (by norm_num)
  have hDU : DU.size ≤ 2 := (c_size •ᵦ X ⊖ᵦ e_size •ᵦ L).trans (by norm_num)
  have hDW : DW.size ≤ 2 := (e_size •ᵦ X ⊕ᵦ c_size •ᵦ L).trans (by norm_num)
  have hDQ : DQ.size ≤ 24 := (h2 •ᵦ (hU ⊗ᵦ hDU ⊕ᵦ hW ⊗ᵦ hDW)).trans (by norm_num)
  have hDK : DK.size ≤ 312 := (h2 •ᵦ (p_size •ᵦ (hU ⊗ᵦ hDU) ⊕ᵦ q_size •ᵦ (hW ⊗ᵦ hDW))).trans (by norm_num)
  have hDS : DShift.size ≤ 400 := (uU_size •ᵦ hDU ⊕ᵦ uW_size •ᵦ hDW).trans (by norm_num)
  have hQx : Qx.size ≤ 12 := (h2 •ᵦ (c_size •ᵦ hU ⊕ᵦ e_size •ᵦ hW)).trans (by norm_num)
  have hKx : Kx.size ≤ 156 := (h2 •ᵦ (c_size •ᵦ p_size •ᵦ hU ⊕ᵦ e_size •ᵦ q_size •ᵦ hW)).trans (by norm_num)
  have hSx : |shiftX| ≤ 200 := (absSum (absMul c_size uU_size) (absMul e_size uW_size)).trans (by norm_num)
  have hA1 : A1.size ≤ 120 := (a0_size •ᵦ hZ2 ⊕ᵦ a1_size •ᵦ hQ).trans (by norm_num)
  have hA2 : A2.size ≤ 120 := (a3_size •ᵦ hZ2 ⊕ᵦ a4_size •ᵦ hQ).trans (by norm_num)
  have hB : Model.B.size ≤ 36 := (a2_size •ᵦ hW ⊖ᵦ a5_size •ᵦ hU).trans (by norm_num)
  have hcD := absMul d_size (absSum (absMul c_size a2_size) (absMul e_size a5_size))
  have hcX := absSub (absMul e_size a2_size) (absMul c_size a5_size)
  have hZDK := hZ2 ⊗ᵦ hDK
  have hZKx := hZ3 ⊗ᵦ hKx
  have hZQDS := Z ⊗ᵦ hQ ⊗ᵦ hDS
  have hQQ := hQ ⊗ᵦ hQ
  have hQBQx := hQ ⊗ᵦ hB ⊗ᵦ hQx
  have hDir := Z ⊖ᵦ d_size •ᵦ (e_size •ᵦ hU ⊖ᵦ c_size •ᵦ hW)
  have hQBdir := hQ ⊗ᵦ hB ⊗ᵦ hDir
  have hOD : omegaD.size ≤ 20000 := by
    have h := Z ⊗ᵦ (hA1 ⊗ᵦ hDW ⊖ᵦ hA2 ⊗ᵦ hDU) ⊕ᵦ
      hQBdir ⊕ᵦ
      hcD •ᵦ hQQ ⊖ᵦ g_size •ᵦ hZDK
    exact h.trans (by norm_num)
  have hOX : omegaX.size ≤ 20000 := by
    have h := hZ2 ⊗ᵦ (e_size •ᵦ hA1 ⊖ᵦ c_size •ᵦ hA2) ⊕ᵦ hcX •ᵦ hQQ ⊖ᵦ
      hHalf •ᵦ hQBQx ⊖ᵦ g_size •ᵦ hZKx
    exact h.trans (by norm_num)
  obtain ⟨hr0,hr1,hr2,hs0,hs1,hs2⟩ := correction_sizes
  have hR : R.size ≤ 20000000 := (hW ⊗ᵦ (hr0 •ᵦ hZ2 ⊕ᵦ hr1 •ᵦ hQ ⊕ᵦ hr2 •ᵦ hK)).trans (by norm_num)
  have hS : S.size ≤ 20000000 := (hU ⊗ᵦ (hs0 •ᵦ hZ2 ⊕ᵦ hs1 •ᵦ hQ ⊕ᵦ hs2 •ᵦ hK)).trans (by norm_num)
  have hCD : correctionD.size ≤ 80000000 := (hR ⊗ᵦ hDU ⊕ᵦ hS ⊗ᵦ hDW).trans (by norm_num)
  have hCX : correctionX.size ≤ 40000000 := (c_size •ᵦ hR ⊕ᵦ e_size •ᵦ hS).trans (by norm_num)
  have hResidual : residual.size ≤ 18 :=
    (t0_size •ᵦ hZ4 ⊕ᵦ t1_size •ᵦ (X ⊗ᵦ hZ3) ⊕ᵦ t3_size •ᵦ (hX3 ⊗ᵦ Z)).trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := negBound (hK ⊗ᵦ hDQ) ⊖ᵦ nu_size •ᵦ (hQ ⊗ᵦ hDK)
    exact h.trans (by norm_num)
  · have h := negBound (Z ⊗ᵦ hShift ⊗ᵦ hDQ) ⊖ᵦ nu_size •ᵦ hZQDS ⊖ᵦ
        hQ ⊗ᵦ hK ⊕ᵦ gamma_size •ᵦ hOD
    exact h.trans (by norm_num)
  · have h := negBound (Z ⊗ᵦ hQ ⊗ᵦ hShift) ⊕ᵦ gamma_size •ᵦ (hCD ⊕ᵦ hResidual)
    exact h.trans (by norm_num)
  · have h := negBound (Z ⊗ᵦ (hK ⊗ᵦ hQx ⊕ᵦ nu_size •ᵦ (hQ ⊗ᵦ hKx)))
    exact h.trans (by norm_num)
  · have h := negBound (hZ2 ⊗ᵦ (hShift ⊗ᵦ hQx ⊕ᵦ nu_size •ᵦ hSx •ᵦ hQ)) ⊕ᵦ
        gamma_size •ᵦ hOX
    exact h.trans (by norm_num)
  · have h := gamma_size •ᵦ (Z ⊗ᵦ hCX ⊖ᵦ t5_size •ᵦ hX4)
    exact h.trans (by norm_num)

theorem coefficient_bounds (i : Fin 2 →₀ ℕ) :
    |P0.poly.coeff i| ≤ 10^9 ∧ |P1.poly.coeff i| ≤ 10^9 ∧ |P2.poly.coeff i| ≤ 10^9 ∧
    |H0.poly.coeff i| ≤ 10^9 ∧ |H1.poly.coeff i| ≤ 10^9 ∧ |H2.poly.coeff i| ≤ 10^9 := by
  obtain ⟨hp0,hp1,hp2,hh0,hh1,hh2⟩ := sizes
  exact ⟨(P0.coeff_bound i).trans hp0, (P1.coeff_bound i).trans hp1, (P2.coeff_bound i).trans hp2,
    (H0.coeff_bound i).trans hh0, (H1.coeff_bound i).trans hh1, (H2.coeff_bound i).trans hh2⟩

end
end Quartic75.Model
