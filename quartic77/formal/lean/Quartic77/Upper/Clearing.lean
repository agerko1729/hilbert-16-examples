import Quartic77.Upper.Circular

/-! Differentiating the weighted energy through Q = 0. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

open Set
namespace Clear
abbrev Q := Chart.Q
abbrev K := Chart.K
abbrev Ks := Chart.Kstar
abbrev H := Fixed.Aux.thetaDen
abbrev L := Fixed.Aux.L
def W (y : ℝ) := Real.exp (2789*eps*Real.log (L y))
def z (x y : ℝ) := max (Q x y) 0
def J (x y : ℝ) := W y*(z x y)^2788*H x y

def dq (x y a b : ℝ) := Fixed.Aux.dQ (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b)
def dk (x y a b : ℝ) := Fixed.Aux.dK (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b)
def dks (x y a b : ℝ) := Fixed.Aux.dKstar (Fixed.Aux.U x y) (Fixed.Aux.W x y) (Fixed.Aux.U a b) (Fixed.Aux.W a b)
def tp (x : ℝ) := (Data.t1:ℝ) + (Data.t3:ℝ)*3*x^2 + (Data.t5:ℝ)*5*x^4
def rem (x y a b : ℝ) := Q x y*(rho x y a b - ν*tp x*a)-(1-ν)*Fixed.Aux.T x*dq x y a b
def err (x y a b : ℝ) := W y*(z x y)^2787 * rem x y a b

theorem pos_pow (x : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0)^2788) (2788*(max x 0)^2787) x := by
  let F := fun s : ℝ => (max s 0)^2788
  let G := fun s : ℝ => 2788*(max s 0)^2787
  change HasDerivAt F (G x) x
  have lo (h : x ≤ 0) : HasDerivWithinAt F (G x) (Iic 0) x := by
    have hh : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) (G x) (Iic 0) x := by
      simp only [G,max_eq_right h,zero_pow (by decide : 2787 ≠ 0),mul_zero]
      exact (hasDerivAt_const x 0).hasDerivWithinAt
    exact hh.congr_of_mem (fun y hy => by simp [F,max_eq_right (show y ≤ 0 from hy)]) h
  have hi (h : 0 ≤ x) : HasDerivWithinAt F (G x) (Ici 0) x := by
    have hh : HasDerivAt (fun y : ℝ => y^2788) (G x) x := by
      simpa only [G,max_eq_left h,Nat.cast_ofNat,Nat.reduceSub] using hasDerivAt_pow 2788 x
    exact hh.hasDerivWithinAt.congr_of_mem (fun y hy => by simp [F,max_eq_left (show 0 ≤ y from hy)]) h
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (lo hx.le).hasDerivAt (Iic_mem_nhds hx)
  · have h := (lo hx.le).union (hi hx.ge)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at h
  · exact (hi hx.le).hasDerivAt (Ici_mem_nhds hx)

variable {X Y : ℝ → ℝ} {t : ℝ}
theorem du (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t) :
    HasDerivAt (fun s => Fixed.Aux.U (X s) (Y s)) (Fixed.Aux.U i j) t :=
  (hx.const_mul _).sub (hy.const_mul _)
theorem dw (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t) :
    HasDerivAt (fun s => Fixed.Aux.W (X s) (Y s)) (Fixed.Aux.W i j) t :=
  (hx.const_mul _).add (hy.const_mul _)
theorem Q_der (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t) :
    HasDerivAt (fun s => Q (X s) (Y s)) (dq (X t) (Y t) i j) t :=
  Dyadic.ChordForm.Q_deriv (du hx hy) (dw hx hy)
theorem K_der (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t) :
    HasDerivAt (fun s => K (X s) (Y s)) (dk (X t) (Y t) i j) t :=
  Dyadic.ChordForm.K_deriv (du hx hy) (dw hx hy)
theorem Ks_der (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t) :
    HasDerivAt (fun s => Ks (X s) (Y s)) (dks (X t) (Y t) i j) t :=
  (K_der hx hy).add ((((du hx hy).const_mul _).add ((dw hx hy).const_mul _)).const_mul eps)
theorem T_der (hx : HasDerivAt X i t) : HasDerivAt (fun s => Fixed.Aux.T (X s)) (tp (X t)*i) t := by
  have h := (((hx.const_mul (Data.t1:ℝ)).const_add (Data.t0:ℝ)).add
    ((hx.pow 3).const_mul (Data.t3:ℝ))).add ((hx.pow 5).const_mul (Data.t5:ℝ))
  apply h.congr_deriv
  simp only [tp,Nat.cast_ofNat,Nat.reduceSub];ring
theorem W_der (hy : HasDerivAt Y j t) (hl : L (Y t) ≠ 0) :
    HasDerivAt (fun s => W (Y s)) (W (Y t)*(2789*eps*(j/L (Y t)))) t :=
  (((hy.add_const d).log hl).const_mul (2789*eps)).exp

theorem H_eq (x y : ℝ) : H x y = Q x y*Ks x y-sigma*Fixed.Aux.T x := rfl

theorem J_der (hx : HasDerivAt X i t) (hy : HasDerivAt Y j t)
    (hl : L (Y t) ≠ 0) (ha : Fixed.Aux.alpha (X t) (Y t) i j = 0) :
    HasDerivAt (fun s => J (X s) (Y s)) (2789*sigma*err (X t) (Y t) i j) t := by
  have hq := Q_der hx hy
  have hH := (hq.mul (Ks_der hx hy)).sub ((T_der hx).const_mul sigma)
  apply (((W_der hy hl).mul ((pos_pow _).comp t hq)).mul hH).congr_deriv
  let x := X t
  let y := Y t
  change (W y*(2789*eps*(j/L y))*z x y^2788+W y*(2788*z x y^2787*dq x y i j))*H x y +
    W y*z x y^2788*(dq x y i j*Ks x y+Q x y*dks x y i j-sigma*(tp x*i)) =
    2789*sigma*err x y i j
  rw [regular_split] at ha
  change Ks x y * dq x y i j + ν * Q x y * dks x y i j - sigma * rho x y i j +
    eps*(j/L y)*H x y = 0 at ha
  unfold err rem z
  rcases le_total (Q x y) 0 with h|h
  · simp [max_eq_right h]
  rw [max_eq_left h, show Q x y^2788=Q x y^2787*Q x y from pow_succ _ _,nu_real,H_eq]
  rw [nu_real,H_eq] at ha
  generalize Q x y ^ 2787 = e
  linear_combination 2789*e*W y*Q x y*ha
end Clear

end
end Quartic77.Upper
