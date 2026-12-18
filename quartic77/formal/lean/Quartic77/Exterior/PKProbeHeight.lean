import Quartic77.Early.Arithmetic
import Quartic77.Exterior.PKCore
import Quartic77.LogCheck

/- Adapted from Quartic75.Exterior PKTurn, PKProbeBase, PKProbeHeight. -/

/-! # Exact probes for the value of Q at the turn -/
namespace PK77.Cert
open Quartic77.Fixed MidChord.Poly MidChord.Poly.Model
open Mid77.Check (one one_fit)
open Mid77.Input (q_fits)
set_option autoImplicit false

def tauM (b0 : ℤ) : Model := Mid77.Input.q * (one - literal b0) - one

noncomputable section
def tauR (b0 : ℤ) := q*(1-val b0)-1
def ell (b0 : ℤ) := Real.log (tauR b0)
variable {b0 : ℤ}

theorem tau_ell (ht : 0 < tauR b0) : tau (ell b0) = tauR b0 :=
  Real.exp_log ht

theorem b_ell (ht : 0 < tauR b0) : b (ell b0) = val b0 := by
  rw [b, tau_ell ht, tauR, div_eq_iff Peak77.Coords.q_pos.ne']
  ring

theorem tauM_fit {t : ℝ} (hp : 0 < tauR b0) (ht : |t| ≤ 1) :
    Fits t (tauM b0) (tau (ell b0)) := by
  rw [tau_ell hp]
  exact (q_fits.mul (one_fit.sub (literal_fits _)) ht).sub one_fit

theorem b_fit {t : ℝ} (hp : 0 < tauR b0) :
    Fits t (literal b0) (b (ell b0)) := by
  rw [b_ell hp]
  exact literal_fits _

end
end PK77.Cert

/-! # Integer enclosures of the two turning and two contact equations -/
namespace PK77.Cert
open Quartic77.Fixed
open _root_.Dyadic (S S_pos Box)
open Low77.Bounds (intI intF numI numF oneF twoF threeF sqI subI divI Fit)
open Fine77
open MidChord.Poly.Model (val)
set_option autoImplicit false

def lit (v : ℤ) : Box := ⟨v,v⟩
def ti (v : ℤ) := subI (qI.mul (subI (numI 1) (lit v))) (numI 1)
def ki (v : Box) := subI (subI (numI 1) (pI.mul (sqI (XI true v)))) (qI.mul (sqI (XI false v)))
def di (v : Box) := ((QI v).mul (KdI v)).add ((mI.mul (ki v)).mul (QdI v))
def zi (b a s : Box) := subI b ((subI b a).mul ((sqI s).mul (subI (numI 3) ((numI 2).mul s))))

def slot (a : Box) (l r n : ℤ) : Prop := 0 < n ∧ l*S < a.lo*n ∧ a.hi*n < r*S
  deriving Decidable

def relative (a b : Box) (n : ℤ) : Prop := 0 < n ∧ -b.lo ≤ a.lo*n ∧ a.hi*n ≤ b.lo
  deriving Decidable

noncomputable section
variable {x y : ℝ} {a b : Box} {l r n : ℤ}

theorem litF (v : ℤ) : Fit (lit v) (val v) := by
  change (v:ℝ) ≤ (S:ℝ)*((v:ℝ)/S) ∧ (S:ℝ)*((v:ℝ)/S) ≤ v
  rw [mul_div_cancel₀ _ S_pos.ne']
  exact ⟨le_rfl,le_rfl⟩

theorem tiF (v : ℤ) : Fit (ti v) (tauR v) := (qF.mul (oneF.sub (litF v))).sub oneF
theorem kiF (v : ℤ) : Fit (ki (lit v)) (K (val v)) :=
  (oneF.sub (pF.mul (XF true (litF v)).sq)).sub (qF.mul (XF false (litF v)).sq)
theorem diF (v : ℤ) : Fit (di (lit v)) (den (val v)) :=
  ((QF (litF v)).mul (KdF (litF v))).add ((mF.mul (kiF v)).mul (QdF (litF v)))
theorem ziF (u v s : ℤ) : Fit (zi (lit u) (lit v) (lit s)) (zz (val u) (val v) (val s)) :=
  (litF u).sub (((litF u).sub (litF v)).mul ((litF s).sq.mul (threeF.sub (twoF.mul (litF s)))))

theorem slot.bounds (h : slot a l r n) (hf : Fit a x) :
    (l:ℝ)/n < x ∧ x < (r:ℝ)/n := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr h.1
  have hl : (l:ℝ)*S < (a.lo:ℝ)*n := by exact_mod_cast h.2.1
  have hr : (a.hi:ℝ)*n < (r:ℝ)*S := by exact_mod_cast h.2.2
  constructor
  · apply (div_lt_iff₀ hp).mpr
    apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [mul_le_mul_of_nonneg_right hf.1 hp.le,hl]
  · apply (lt_div_iff₀ hp).mpr
    apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [mul_le_mul_of_nonneg_right hf.2 hp.le,hr]

theorem relative.bound (h : relative a b n) (hf : Fit a x) (hg : Fit b y) : |x| ≤ y/n := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr h.1
  have hl : -(b.lo:ℝ) ≤ (a.lo:ℝ)*n := by exact_mod_cast h.2.1
  have hr : (a.hi:ℝ)*n ≤ (b.lo:ℝ) := by exact_mod_cast h.2.2
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ S_pos <;>
    linarith only [mul_le_mul_of_nonneg_right hf.1 hp.le,
      mul_le_mul_of_nonneg_right hf.2 hp.le,hl,hr,hg.1]

end
end PK77.Cert

/-! # Enclosures of the logarithmic launch height and turn width -/
namespace PK77.Cert
open Quartic77.Fixed
open _root_.Dyadic (S S_pos Box)
open Low77.Bounds (intI intF numI numF oneF twoF threeF sqI subI divI Fit)
open Fine77
open MidChord.Poly.Model (val)
set_option autoImplicit false
set_option maxRecDepth 8192

def logOK (a : Box) (l : ℤ) : Prop := Low77.LogOK a.lo a.hi S l (l+2) (10^9)
  deriving Decidable

def logI (l : ℤ) := intI l (l+2) (10^9)

def refA := pI.add (divI (qI.mul (sqI eI)) (sqI cI))
def refD := refA.mul (sqI cI)
def refU := divI ((qI.mul eI).mul dI) refD
def refK0 := subI (numI 1) (divI ((pI.mul qI).mul (sqI dI)) refD)
def refV := intI 49574 49574 100000
def refK := subI (refA.mul (sqI refV)) refK0
def refZ := subI (subI (numI 1) (divI ((numI 1).add refK) qI))
  ((subI (numI 1) (divI pI qI)).mul (sqI (subI refV refU)))
def fi (u v : ℤ) := (logI u).add (divI (logI v) mI)
def heightI (u v : ℤ) := subI (fi (-100779634) (-5812653901)) (fi u v)

noncomputable section

theorem logF {a : Box} {x : ℝ} {l : ℤ} (h : Fit a x) (ok : logOK a l) :
    Fit (logI l) (Real.log x) :=
  intF _ _ _ (by norm_num) (Low77.LogOK.bounds ok
    (h.range _ _ _ ⟨Int.cast_pos.mp S_pos,le_rfl,le_rfl⟩))

theorem refKZ : Fit refK (Peak77.k Peak77.v0) ∧ Fit refZ (Peak77.Z Peak77.v0 Peak77.l) := by
  have hc : 0 < (sqI cI).lo := by decide +kernel
  have hd : 0 < refD.lo := by decide +kernel
  have hq : 0 < qI.lo := by decide +kernel
  have ha : Fit refA Peak77.a := pF.add ((qF.mul eF.sq).div cF.sq hc)
  have hdf : Fit refD (Peak77.a*Peak77.c^2) := ha.mul cF.sq
  have hu : Fit refU Peak77.u0 := ((qF.mul eF).mul dF).div hdf hd
  have hk : Fit refK0 Peak77.k0 := oneF.sub (((pF.mul qF).mul dF.sq).div hdf hd)
  have hv : Fit refV Peak77.v0 := intF 49574 49574 100000 (by norm_num) (by norm_num [Peak77.v0])
  have hf : Fit refK (Peak77.k Peak77.v0) := (ha.mul hv.sq).sub hk
  exact ⟨hf, (oneF.sub ((oneF.add hf).div qF hq)).sub
    ((oneF.sub (pF.div qF hq)).mul (hv.sub hu).sq)⟩

theorem F0fit : Fit (fi (-100779634) (-5812653901)) Peak77.F0 :=
  (logF refKZ.2 (by decide +kernel)).add
    ((logF refKZ.1 (by decide +kernel)).div mF (by decide +kernel))

theorem heightFit {b0 u v : ℤ} (ht : 0 < tauR b0)
    (hz : logOK (lit b0) u) (hk : logOK (ti b0) v) :
    Fit (heightI u v) (h (ell b0)) := by
  rw [h,F,b_ell ht]
  exact F0fit.sub ((logF (litF b0) hz).add ((logF (tiF b0) hk).div mF (by decide +kernel)))

theorem mem_of_fit {j : Bool} {b0 u v : ℤ} (hh : Fit (heightI u v) (h (ell b0)))
    (he : slot (heightI u v) 5 (if j then 999 else 100000) 1000000) :
    h (ell b0) ∈ Peak77.Scalar.launch j ∧ h (ell b0) < 10/100 := by
  have hg := he.bounds hh
  cases j <;> norm_num [Peak77.Scalar.launch,Peak77.hi] at hg ⊢ <;>
    refine ⟨⟨hg.1,?_⟩,?_⟩ <;> linarith only [hg.2]

theorem ell_order {a b : ℤ} (ht : 0 < tauR a) (hab : b < a) : ell a < ell b := by
  have hr : val b < val a := div_lt_div_of_pos_right (by exact_mod_cast hab) S_pos
  have hh : tauR a < tauR b :=
    sub_lt_sub_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hr 1) Peak77.Coords.q_pos) 1
  exact Real.log_lt_log ht hh

theorem ell_narrow {a b : ℤ} {d : ℕ} (ha : 0 < tauR a) (hb : 0 < tauR b)
    (hab : b ≤ a) (hsize : 13*(a-b)*10^d ≤ 4*(ti a).lo) :
    ell b - ell a ≤ 4/10^d := by
  have hr : val b ≤ val a := div_le_div_of_nonneg_right (by exact_mod_cast hab) S_pos.le
  have hq : q ≤ 13 := by change (Data.q:ℝ) ≤ 13; linarith only [Chart.q_bounds.2]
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
end PK77.Cert
