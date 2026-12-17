import Quartic77.Upper.Fast

/-! At the two contact neighborhoods the transverse signs are opposite. -/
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

namespace Clear
def sl (i : Bool) : ℝ := if i then 1 else -1
theorem sl_sq (i : Bool) : (sl i)^2=1 := by cases i <;> norm_num [sl]
theorem ycut (hl : |L y| ≤ 1/1000) : -291/1000 ≤ y ∧ y ≤ -279/1000 := by
  change |y+d| ≤ _ at hl
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2,Chart.d_bounds.1,Chart.d_bounds.2]

variable {b' : Bool}
def close (b' : Bool) (x : ℝ) := |x-root b'| ≤ 1/10^6

theorem close.bounds (h : close b' x) : -201/1000 ≤ x ∧ x ≤ 951/1000 := by
  rcases abs_le.mp h with ⟨u,v⟩
  cases b' <;> constructor <;> linarith only [u,v,r₀.1,r₀.2,r₁.1,r₁.2]
theorem close.gap (h : close b' x) (hl : |L y| ≤ 1/1000) : 1/100 ≤ Q x y := by
  have hu := h.bounds
  have hv := ycut hl
  unfold Q;rw [Chart.Q_formula]
  nlinarith only [hu.1,hu.2,hv.1,hv.2]
theorem close.lin (h : close b' x) (hl : |L y| ≤ 1/1000) : 1/2 ≤ sl b' * Clear.lin x y := by
  have hh := ycut hl
  have hb := mul_le_mul mixed_b.1 (show 279/1000 ≤ -y by linarith only [hh.2])
    (by norm_num) (by linarith only [mixed_b.1])
  have hB := mul_le_mul mixed_b.2 (show -y ≤ 291/1000 by linarith only [hh.1])
    (by linarith only [hh.2]) (by norm_num)
  cases b'
  · have hx : x ≤ 0 := by linarith only [r₀.2,(abs_le.mp h).2]
    change 1/2 ≤ -1*(xx*x+mixed*y)
    linarith only [hb,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ xx by linarith only [xx_b.1]) hx]
  · have hx : 92/100 ≤ x := by linarith only [r₁.1,(abs_le.mp h).1]
    have hu := mul_le_mul xx_b.1 hx (by norm_num) (by linarith only [xx_b.1])
    change 1/2 ≤ 1*(xx*x+mixed*y)
    linarith only [hB,hu]

theorem select (h : Disk x y) (hk : |K x y| ≤ band) (hl : |L y| ≤ cut) :
    ∃ i, close i x ∧ |x-root i| ≤ |K x y|+50*cut := by
  obtain ⟨i,hi⟩ := contact h
  unfold band at hk
  refine ⟨i,?_,by linarith only [hi,hl]⟩
  unfold close
  linarith only [hi,hk,hl,cut_le]

theorem transverse {s : ℝ} (h : Disk x y) (hk : |K x y| ≤ band)
    (hs : s^2=1) (hv : 1/2 ≤ s*lin x y) : s*Fixed.Aux.alphaX x y < -1/10^6 := by
  have he := near_X h hk
  rw [←unsign hs] at he
  have hu := mul_le_mul (bandQ hk) hv (by norm_num) (by linarith only [bandQ hk])
  linarith only [hu,(abs_le.mp he).2]

theorem lon_bound (h : Disk x y) : |lon x y| ≤ 50 := by
  have hi : |dk x y 0 1| ≤ 94 := h.rot.dKb diskY.rot
  rw [dk_eq,mul_zero,mul_one,zero_add,abs_mul] at hi
  norm_num only [abs_neg] at hi
  linarith only [hi]

theorem inward {s r w' : ℝ} (h : Disk x y) (hl : Low x y) (hs : s^2=1)
    (hr : r^2=1) (hw : w'^2=1) (hsL : 0 < s*L y)
    (he : r*K x y = band) (hu : 1/2 ≤ w'*lin x y) :
    0 < -r * dk x y (-s*w'*(-Fixed.Aux.alphaY x y)) (-s*w'*Fixed.Aux.alphaX x y) := by
  have hk : |K x y| ≤ band := by rw [←unsign hr,he,abs_of_pos band_pos]
  have hq := (show (1/1000:ℝ) ≤ 1/100 by norm_num).trans (bandQ hk)
  have hh := hl.fast h hs hr hsL he.ge hq
  have ha := mul_le_mul hu hh.le (by norm_num) (by linarith only [hu])
  have hb : |r*(s*(w'*(lon x y*Fixed.Aux.alphaX x y)))| ≤ 50000 := by
    rw [unsign hr,unsign hs,unsign hw]
    exact (lon_bound h ⊗ᵦ slow h).trans (by norm_num)
  rw [dk_eq]
  linarith only [ha,(abs_le.mp hb).2]

theorem tangent_ne (h : Disk x y) (hk : |K x y| ≤ band) (hl : |y| ≤ 3/10) :
    Fixed.Aux.alphaX x y ≠ 0 := by
  have hd : K x y ≤ 1/1000 :=
    ((le_abs_self _).trans hk).trans (by norm_num [band])
  obtain ⟨s,hs,he⟩ := choose_sign (lin x y)
  have hu : 1/2 ≤ s*lin x y := by rw [he]; exact le_trans (by norm_num) (lin_far hd hl)
  have hv := transverse h hk hs hu
  intro e;rw [e,mul_zero] at hv;norm_num at hv
end Clear

end
end Quartic77.Upper
