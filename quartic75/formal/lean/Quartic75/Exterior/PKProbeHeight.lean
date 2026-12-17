import Quartic75.Exterior.PKProbeBase
import Quartic75.Exterior.PKBracket
import Quartic75.Low.LOLog

/-! # Enclosures of the logarithmic launch height and turn width -/
namespace PKChord.Cert
open Quartic75
open Dyadic (S S_pos Box)
open LowChord.Bounds
open MidChord.Poly.Model (val)
set_option autoImplicit false
set_option maxRecDepth 8192

def logOK (a : Box) (l : ℤ) : Prop := LowChord.LogOK a.lo a.hi S l (l+2) (10^9)
  deriving Decidable

def logI (l : ℤ) := intI l (l+2) (10^9)

def refA := pI.add (divI (qI.mul (sqI eI)) (sqI cI))
def refD := refA.mul (sqI cI)
def refU := divI ((qI.mul eI).mul dI) refD
def refK0 := subI (numI 1) (divI ((pI.mul qI).mul (sqI dI)) refD)
def refV := intI 48 48 100
def refK := subI (refA.mul (sqI refV)) refK0
def refZ := subI (subI (numI 1) (divI ((numI 1).add refK) qI))
  ((subI (numI 1) (divI pI qI)).mul (sqI (subI refV refU)))
def fi (u v : ℤ) := (logI u).add (divI (logI v) mI)
def heightI (u v : ℤ) := subI (fi (-84681793) (-4327971477)) (fi u v)

noncomputable section

theorem logF {a : Box} {x : ℝ} {l : ℤ} (h : Fit a x) (ok : logOK a l) :
    Fit (logI l) (Real.log x) :=
  intF _ _ _ (by norm_num) (LowChord.LogOK.bounds ok
    (h.range _ _ _ ⟨Int.cast_pos.mp S_pos,le_rfl,le_rfl⟩))

theorem refKZ : Fit refK (Peak75.k Peak75.v0) ∧ Fit refZ (Peak75.Z Peak75.v0 Peak75.l) := by
  have hc : 0 < (sqI cI).lo := by decide +kernel
  have hd : 0 < refD.lo := by decide +kernel
  have hq : 0 < qI.lo := by decide +kernel
  have ha : Fit refA Peak75.a := pF.add ((qF.mul eF.sq).div cF.sq hc)
  have hdf : Fit refD (Peak75.a*Peak75.c^2) := ha.mul cF.sq
  have hu : Fit refU Peak75.u0 := ((qF.mul eF).mul dF).div hdf hd
  have hk : Fit refK0 Peak75.k0 := oneF.sub (((pF.mul qF).mul dF.sq).div hdf hd)
  have hv : Fit refV Peak75.v0 := intF 48 48 100 (by norm_num) (by norm_num [Peak75.v0])
  have hf : Fit refK (Peak75.k Peak75.v0) := (ha.mul hv.sq).sub hk
  exact ⟨hf, (oneF.sub ((oneF.add hf).div qF hq)).sub
    ((oneF.sub (pF.div qF hq)).mul (hv.sub hu).sq)⟩

theorem F0fit : Fit (fi (-84681793) (-4327971477)) Peak75.F0 :=
  (logF refKZ.2 (by decide +kernel)).add
    ((logF refKZ.1 (by decide +kernel)).div mF (by decide +kernel))

theorem heightFit {b0 u v : ℤ} (ht : 0 < tauR b0)
    (hz : logOK (lit b0) u) (hk : logOK (ti b0) v) :
    Fit (heightI u v) (h (ell b0)) := by
  rw [h,F,b_ell ht]
  exact F0fit.sub ((logF (litF b0) hz).add ((logF (tiF b0) hk).div mF (by decide +kernel)))

theorem mem_of_fit {j : Bool} {b0 u v : ℤ} (hh : Fit (heightI u v) (h (ell b0)))
    (he : slot (heightI u v) 5 (if j then 999 else 150000) 1000000) :
    h (ell b0) ∈ Peak75.Scalar.launch j ∧ h (ell b0) < 15/100 := by
  have hg := he.bounds hh
  cases j <;> norm_num [Peak75.Scalar.launch,Peak75.hi] at hg ⊢ <;>
    refine ⟨⟨hg.1,?_⟩,?_⟩ <;> linarith only [hg.2]

theorem ell_order {a b : ℤ} (ht : 0 < tauR a) (hab : b < a) : ell a < ell b := by
  have hr : val b < val a := div_lt_div_of_pos_right (by exact_mod_cast hab) S_pos
  have hh : tauR a < tauR b :=
    sub_lt_sub_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hr 1) Peak75.Coords.q_pos) 1
  exact Real.log_lt_log ht hh

theorem ell_narrow {a b : ℤ} {d : ℕ} (ha : 0 < tauR a) (hb : 0 < tauR b)
    (hab : b ≤ a) (hsize : 13*(a-b)*10^d ≤ 4*(ti a).lo) :
    ell b - ell a ≤ 4/10^d := by
  have hr : val b ≤ val a := div_le_div_of_nonneg_right (by exact_mod_cast hab) S_pos.le
  have hq : q ≤ 13 := by linarith only [Chart.q_bounds.2]
  have hh : (13:ℝ)*((a:ℝ)-b)*10^d ≤ 4*(ti a).lo := by exact_mod_cast hsize
  have hw : q*(val a-val b) ≤ 4/10^d*tauR a := by
    refine (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hr)).trans ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ S_pos
    have he : (S:ℝ) * (13*(val a-val b)*10^d) = 13*((a:ℝ)-b)*10^d := by
      change (S:ℝ)*(13*((a:ℝ)/S-(b:ℝ)/S)*10^d) = _
      rw [← sub_div]
      field_simp [S_pos.ne']
    rw [he]
    linarith only [hh,(tiF a).1]
  rw [ell,ell,← Real.log_div hb.ne' ha.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans ?_
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ ha).mpr
  have hdiff : tauR b - tauR a = q*(val a-val b) := by unfold tauR; ring
  linarith only [hw,hdiff]

end
end PKChord.Cert

