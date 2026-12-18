import Quartic77.Exterior.AnnularTile
import Quartic77.Exterior.AnnularEnergy

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EASpeed, EASpeedRoot, EASpeedBand, EAPath, EAPathFrozen, EAPathInner, EAPathOuter. -/

/-! # Size of the variation of the fan direction -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

def Speed (f : ℝ → ℝ) (x C : ℝ) := ∃ v, HasDerivAt f v x ∧ |v| ≤ C
namespace Speed
open Coords
variable {f g : ℝ → ℝ} {j : Bool} {x : ℝ}

variable {C E P Q : ℝ}

lemma hd (hf : Speed f x C) : HasDerivAt f (deriv f x) x :=
  hf.choose_spec.1.differentiableAt.hasDerivAt
lemma bound (hf : Speed f x C) : |deriv f x| ≤ C := by rw [hf.choose_spec.1.deriv]; exact hf.choose_spec.2
lemma nn (hf : Speed f x C) : 0 ≤ C := (abs_nonneg _).trans hf.bound
lemma le (hf : Speed f x C) (h : C ≤ E) : Speed f x E := ⟨_,hf.hd,hf.bound.trans h⟩

lemma small {x y z : ℝ} (hy : 0 ≤ y) (h : y ≤ x ∧ x ≤ z) : |x| ≤ z := by
  rw [abs_of_nonneg (hy.trans h.1)]; exact h.2
lemma prod {x y : ℝ} (hx : |x| ≤ P) (hy : |y| ≤ Q) : |x*y| ≤ P*Q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma mul (hf : Speed f x C) (hg : Speed g x E) (h₁ : |f x| ≤ P) (h₂ : |g x| ≤ Q) :
    Speed (fun y => f y*g y) x (C*Q+P*E) :=
  ⟨_,hf.hd.mul hg.hd,(abs_add_le _ _).trans (add_le_add (prod hf.bound h₂) (prod h₁ hg.bound))⟩

lemma add (hf : Speed f x C) (hg : Speed g x E) : Speed (fun y => f y+g y) x (C+E) :=
  ⟨_,hf.hd.add hg.hd,(abs_add_le _ _).trans (add_le_add hf.bound hg.bound)⟩

lemma sub (hf : Speed f x C) (hg : Speed g x E) : Speed (fun y => f y-g y) x (C+E) :=
  ⟨_,hf.hd.sub hg.hd,(abs_sub _ _).trans (add_le_add hf.bound hg.bound)⟩

lemma cmul {a : ℝ} (hf : Speed f x C) (ha : |a| ≤ P) : Speed (fun y => a*f y) x (P*C) :=
  ⟨_,hf.hd.const_mul a,prod ha hf.bound⟩
lemma mulc {a : ℝ} (hf : Speed f x C) (ha : |a| ≤ P) : Speed (fun y => f y*a) x (C*P) :=
  ⟨_,hf.hd.mul_const a,prod hf.bound ha⟩
lemma cadd (hf : Speed f x C) (a : ℝ) : Speed (fun y => a+f y) x C := ⟨_,hf.hd.const_add a,hf.bound⟩
lemma subc (hf : Speed f x C) (a : ℝ) : Speed (fun y => f y-a) x C := ⟨_,hf.hd.sub_const a,hf.bound⟩
lemma sq (hf : Speed f x C) (ha : |f x| ≤ P) : Speed (fun y => f y^2) x (C*P+P*C) := by
  simp only [pow_two]; exact hf.mul hf ha ha
lemma divc {a : ℝ} (hf : Speed f x C) (ha : 0 < a) : Speed (fun y => f y/a) x (C/a) := by
  refine ⟨_,hf.hd.div_const a,?_⟩
  rw [abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right hf.bound ha.le

lemma div (hf : Speed f x C) (hg : Speed g x E) (h : 0 < Q) (hl : Q ≤ g x) (hu : |f x/g x| ≤ P) :
    Speed (fun y => f y/g y) x ((C+P*E)/Q) := by
  have he := h.trans_le hl
  have ht := hf.hd.div hg.hd he.ne'
  refine ⟨(deriv f x - (f x/g x)*deriv g x)/g x,ht.congr_deriv (by field_simp),?_⟩
  rw [abs_div,abs_of_pos he]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h hl).trans
    (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hf.bound (prod hu hg.bound))) h.le)

lemma sqrt (hf : Speed f x C) (h : 0 < Q) (hl : Q ≤ Real.sqrt (f x)) :
    Speed (fun y => Real.sqrt (f y)) x (C/(2*Q)) := by
  have he := h.trans_le hl
  refine ⟨_,hf.hd.sqrt (Real.sqrt_pos.mp he).ne',?_⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (f x))]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0<2*Q) (by linarith only [hl])).trans
    (div_le_div_of_nonneg_right hf.bound (by positivity))

lemma ax (j : Bool) (hf : Speed f x C) : Speed (fun y => nx j (f y)) x (2*C) := by
  have hp : 0 < 1+(f x)^2 := by positivity
  have hi := hf.hd
  have hx := ((hi.const_mul (-2)).const_mul (sgn j)).div ((hi.pow 2).const_add 1) hp.ne'
  refine ⟨(-2*ny j (f x))*deriv f x/(1+(f x)^2),hx.congr_deriv ?_,?_⟩
  · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,ny]
    field_simp; ring
  rw [abs_div,abs_of_pos hp]
  apply le_trans (div_le_self (abs_nonneg _) (by nlinarith only [sq_nonneg (f x)]))
  apply prod _ hf.bound
  rw [abs_mul,abs_neg,abs_two]
  linarith only [ny_bound j (f x)]

lemma ay (j : Bool) (hf : Speed f x C) : Speed (fun y => ny j (f y)) x (2*C) := by
  have hp : 0 < 1+(f x)^2 := by positivity
  have hi := hf.hd
  have hx := (((hi.pow 2).const_sub 1).const_mul (sgn j)).div ((hi.pow 2).const_add 1) hp.ne'
  refine ⟨(2*nx j (f x))*deriv f x/(1+(f x)^2),hx.congr_deriv ?_,?_⟩
  · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,nx]
    field_simp; ring
  rw [abs_div,abs_of_pos hp]
  apply le_trans (div_le_self (abs_nonneg _) (by nlinarith only [sq_nonneg (f x)]))
  apply prod _ hf.bound
  rw [abs_mul,abs_two]
  linarith only [nx_bound j (f x)]

lemma cb : |c| ≤ 1 := abs_le.mpr ⟨by linarith only [c_bounds.1],by linarith only [c_bounds.2]⟩
lemma eb : |e| ≤ 1 := abs_le.mpr ⟨by linarith only [e_bounds.1],by linarith only [e_bounds.2]⟩
lemma db : |d| ≤ 29/100 := abs_le.mpr ⟨by linarith only [d_bounds.1],by linarith only [d_bounds.2]⟩
lemma pb : |p| ≤ 2 := abs_le.mpr ⟨by linarith only [p_bounds.1],by linarith only [p_bounds.2]⟩
lemma qb : |q| ≤ 13 := abs_le.mpr ⟨by linarith only [q_bounds.1],by linarith only [q_bounds.2]⟩

lemma au (j : Bool) (hf : Speed f x C) : Speed (fun y => nu j (f y)) x (4*C) :=
  (((ax j hf).cmul cb).sub ((ay j hf).cmul eb)).le (by linarith)
lemma aw (j : Bool) (hf : Speed f x C) : Speed (fun y => nw j (f y)) x (4*C) :=
  (((ax j hf).cmul eb).add ((ay j hf).cmul cb)).le (by linarith)

end Speed

end
end Annular77

/-! # Variation of the two intersections of the fan with the ellipse -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Speed
open Coords
variable {f g : ℝ → ℝ} {j : Bool} {x : ℝ}

variable {C : ℝ}

lemma qa (j : Bool) (hg : Speed g x C) : Speed (fun y => a j (g y)) x (120*C) := by
  have hu := (au j hg).sq (nu_bound j (g x))
  have hw := (aw j hg).sq (nw_bound j (g x))
  exact ((hu.cmul pb).add (hw.cmul qb)).le (by linarith)

lemma qt (j : Bool) (hg : Speed g x C) : Speed (fun y => t j (g y)) x (20*C) := by
  have hu := (au j hg).cmul (prod pb eb)
  have hw := (aw j hg).cmul (prod qb cb)
  exact ((hw.sub hu).cmul db).le (by linarith only [hg.nn])

lemma tb (j : Bool) (x : ℝ) : |t j x| ≤ 10 := by
  have hw := prod (prod qb cb) (nw_bound j x)
  have hu := prod (prod pb eb) (nu_bound j x)
  exact (prod db ((abs_sub _ _).trans (add_le_add hw hu))).trans (by norm_num)

lemma qroot (j : Bool) (hg : Speed g x C) : Speed (fun y => root j (g y)) x (600*C) := by
  have he := ((qt j hg).sq (tb j (g x))).add ((qa j hg).mulc (small (by norm_num) k0_bounds))
  exact (he.sqrt (by norm_num) (root_lower j (g x))).le (by linarith only [hg.nn])

lemma qleft (j : Bool) (hg : Speed g x C) : Speed (fun y => lam0 j (g y)) x (1000*C) := by
  have he := (qroot j hg).add (qt j hg)
  exact (he.div (qa j hg) (by norm_num) (a_bounds j (g x)).1
    (small (by norm_num) (lam0_bounds j (g x)))).le (by linarith only [hg.nn])

lemma qright (j : Bool) (hg : Speed g x C) : Speed (fun y => lam1 j (g y)) x (1000*C) := by
  have he := (qroot j hg).sub (qt j hg)
  exact (he.div (qa j hg) (by norm_num) (a_bounds j (g x)).1
    (small (by norm_num) (lam1_bounds j (g x)))).le (by linarith only [hg.nn])

lemma qD0 (j : Bool) (hg : Speed g x C) : Speed (fun y => D0 j (g y)) x (1001*C) :=
  ((qleft j hg).sub ((ay j hg).cmul db)).le (by linarith only [hg.nn])

lemma qR0 (j : Bool) (hg : Speed g x C) : Speed (fun y => R0 j (g y)) x (5000*C) := by
  have h₁ := prod (show |(2:ℝ)| ≤ 2 by norm_num) db
  have h₂ := prod h₁ (ny_bound j (g x))
  have hs := small (by norm_num) (lam0_bounds j (g x))
  have h := ((ay j hg).cmul h₁).mul (qleft j hg) h₂ hs
  exact ((h.cadd (1-d^2)).sub ((qleft j hg).sq hs)).le (by linarith only [hg.nn])

lemma idle (h : Speed f x (C*0)) : HasDerivAt f 0 x := by
  rw [mul_zero] at h
  exact h.hd.congr_deriv (abs_nonpos_iff.mp h.bound)

end Speed

end
end Annular77

/-! # Ordinary variation bounds, uniform up to the two ellipse edges -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Speed
open Coords
variable {f g : ℝ → ℝ} {j : Bool} {x : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀

lemma mcut : 0 < M-cut := by norm_num [M,cut]
lemma step_der {v : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun y => step (f y)) (v/(M-cut)) x :=
  (hf.sub_const cut).div_const _

lemma step_cube {v : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun y => stretch false (step (f y))) (3*(max (step ω) 0)^2 * (v/(M-cut))) x := by
  rw [←stretch_deriv_nominal]
  exact (((stretch_smooth false).differentiable (by norm_num) (step ω)).hasDerivAt).comp
    (h:=fun y => step (f y)) x (step_der hf)

lemma step_rate (hf : Speed f x 1) : Speed (fun y => step (f y)) x 200 :=
  ((hf.subc cut).divc mcut).le (by norm_num [M,cut])

lemma excess (j : Bool) (y : ℝ) : 0 ≤ R0 j y-M ∧ R0 j y-M ≤ 1 := by
  unfold M
  constructor <;> linarith only [(R0_bounds j y).1,(R0_bounds j y).2]

lemma Z_der {v t : ℝ} (hf : HasDerivAt f v x) (hr : HasDerivAt (fun y => R0 j (g y)) t x) :
    HasDerivAt (fun y => Z j (f y) (g y))
      (v + (t*(max (step ω) 0)^3 + (q₀-M)*(3*(max (step ω) 0)^2*(v/(M-cut))))) x :=
  hf.add ((hr.sub_const M).mul (step_cube hf))

lemma low_Z {v : ℝ} (hf : HasDerivAt f v x) (hg : Speed g x 3) (hs : ω ≤ cut) :
    HasDerivAt (fun y => Z j (f y) (g y)) v x := by
  have h := Z_der hf (qR0 j hg).hd
  have he : step ω ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) mcut.le
  rw [max_eq_right he] at h
  simpa using h

lemma qZ (j : Bool) (hf : Speed f x 1) (hg : Speed g x 3)
    (hw : ω ∈ Icc 0 M) : Speed (fun y => Z j (f y) (g y)) x (10^5) := by
  have he : |max (step ω) 0| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (step_le hw.2) zero_le_one
  have hd : |deriv f x/(M-cut)| ≤ 200 := by
    rw [abs_div,abs_of_pos mcut,div_le_iff₀ mcut,M,cut]
    linarith only [hf.bound]
  have hq : Speed (fun y => stretch false (step (f y))) x 600 := by
    refine ⟨_,step_cube hf.hd,?_⟩
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    calc
      _ ≤ 3*(1:ℝ)^2*200 := by gcongr
      _ = _ := by norm_num
  have hh : |stretch false (step ω)| ≤ 1 := by
    rw [stretch_nominal,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) he
  have hr := ((qR0 j hg).subc M).mul hq (small le_rfl (excess j u₀)) hh
  exact (hf.add hr).le (by norm_num)

lemma qcoeff (j : Bool) (hf : Speed f x 1) (hg : Speed g x 3)
    (hw : ω ∈ Icc 0 M) (hs : cut ≤ ω) : Speed (fun y => coeff j (f y) (g y)) x (10^7) := by
  have ht := step_rate hf
  have hh : |step ω| ≤ 1 := small le_rfl ⟨step_nn hs,step_le hw.2⟩
  have hq := (ht.cadd 1).add (ht.sq hh)
  have hv : |1+step ω+(step ω)^2| ≤ 3 := by
    have hb := step_nn hs
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [step_le hw.2,hb]
  have hr := ((qR0 j hg).subc M).mul hq (small le_rfl (excess j u₀)) hv
  exact ((hr.divc mcut).cadd 1).le (by norm_num [M,cut])

lemma qD {P Q : ℝ} (hg : Speed g x 3) (hz : Speed (fun y => Z j (f y) (g y)) x P)
    (hp : 0 < Q) (hh : Q ≤ b) :
    Speed (fun y => D j (f y) (g y)) x (((29/100)^2*12+P)/(2*Q)) := by
  have hb : |d^2| ≤ (29/100)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) db _
  have hy := ((ay j hg).sq (ny_bound j u₀)).cmul hb
  exact (((hy.cadd (1-d^2)).sub hz).sqrt hp hh).le (by ring_nf; exact le_rfl)

lemma qlam {P : ℝ} (hg : Speed g x 3) (hz : Speed (fun y => D j (f y) (g y)) x P) :
    Speed (fun y => lam j (f y) (g y)) x (2+P) :=
  (((ay j hg).cmul db).add hz).le (by linarith)

lemma qW {P : ℝ} (hg : Speed g x 3) (hl : Speed (fun y => lam j (f y) (g y)) x P)
    (hw : ω ∈ Icc 0 M) : Speed (fun y => W j (f y) (g y)) x (P+16) := by
  have hv := hl.mul (aw j hg) (small (by norm_num) (lam_bounds hw)) (nw_bound j u₀)
  exact (hv.cadd (-(d*c))).le (by linarith)

lemma qJ (j : Bool) (hf : Speed f x 1) (hg : Speed g x 3)
    (hw : ω ∈ Icc 0 M) : Speed (fun y => J j (f y) (g y)) x (10^10) := by
  have hh := D_bounds (j:=j) (u:=u₀) hw
  have hd := qD hg (qZ j hf hg hw) (by norm_num) hh.1
  have hla := (qlam hg hd).add (qright j hg)
  have hld := hd.add (qD0 j hg)
  have h₁ := small (by norm_num) (a_bounds j u₀)
  have h₂ : |lam j ω u₀+lam1 j u₀| ≤ 3 := by
    have h := lam_bounds (j:=j) (u:=u₀) hw
    have h' := lam1_bounds j u₀
    rw [abs_le]; constructor <;> linarith only [h.1,h.2,h'.1,h'.2]
  have h₃ : 1/10 ≤ D j ω u₀+D0 j u₀ := by linarith only [hh.1,(D0_bounds j u₀).1]
  have h₄ := small (by norm_num) (J_bounds (j:=j) (u:=u₀) hw)
  exact (((qa j hg).mul hla h₁ h₂).div hld (by norm_num) h₃ h₄).le (by norm_num)

end Speed
end
end Annular77

/-! # Height variation along a radial tangent in the annular chart -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

def thrust (j : Bool) (w u v : ℝ) := d1 (B j false) w u*(w-w0)+d2 (B j false) w u*v

structure Path (j : Bool) (f g : ℝ → ℝ) (x v : ℝ) : Prop where
  ht : tile j (f x) (g x)
  hf : HasDerivAt f (f x-w0) x
  hg : HasDerivAt g v x
  speed : |v| ≤ 3

namespace Path
open Coords Filter
open scoped Topology
variable {f g : ℝ → ℝ} {j : Bool} {x v : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀
local notation "dw" => (ω-w0)
local notation "slope" => thrust j ω u₀ v

lemma strip (h : Path j f g x v) : ω ∈ Icc 0 M := tile_strip h.ht
lemma interior (h : Path j f g x v) : ω ∈ Ioo 0 M := tile_open h.ht
lemma zp (h : Path j f g x v) : 0 < z := (one_div_pos.mpr G_pos).trans_le (Z_lower h.ht)
lemma kp (h : Path j f g x v) : 0 < κ := (one_div_pos.mpr G_pos).trans_le (k_lower h.ht)
lemma dp (h : Path j f g x v) : 0 < b := lt_of_lt_of_le (by norm_num) (D_bounds h.strip).1

lemma drift (h : Path j f g x v) : |dw| ≤ 2/100 := by
  have hh := h.strip
  rw [M] at hh
  rw [abs_le,w0]
  constructor <;> linarith only [hh.1,hh.2]

lemma gs (h : Path j f g x v) : Speed g x 3 := ⟨_,h.hg,h.speed⟩
lemma fs (h : Path j f g x v) : Speed f x 1 := ⟨_,h.hf,h.drift.trans (by norm_num)⟩

lemma near (h : Path j f g x v) : ∀ᶠ y in 𝓝 x, f y ∈ Icc 0 M :=
  (h.hf.continuousAt.eventually (Ioo_mem_nhds h.interior.1 h.interior.2)).mono
    (fun _ hy => Ioo_subset_Icc_self hy)

lemma score (h : Path j f g x v) {i n : ℝ} (hz : HasDerivAt (fun y => Z j (f y) (g y)) i x)
    (hk : HasDerivAt (fun y => k j (f y) (g y)) n x) : slope = -(i/z) - (n/κ)/Chart.m := by
  have hb := along ((Energy.smooth («b»:=false) h.ht).differentiableAt (by norm_num)) h.hf h.hg
  have he := (Energy.B_near h.ht).comp_tendsto (h.hf.continuousAt.prodMk h.hg.continuousAt)
  have ha := ((hz.log h.zp.ne').neg).sub ((hk.log h.kp.ne').div_const Chart.m)
  exact hb.unique (ha.congr_of_eventuallyEq he)

end Path
end
end Annular77

/-! # Variation along a single ray through a limiting wall segment -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Path
open Coords Filter
open scoped Topology
variable {f g : ℝ → ℝ} {j : Bool} {x v : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀
local notation "dw" => (ω-w0)
local notation "slope" => thrust j ω u₀ v

def slew (j : Bool) (w u : ℝ) := 1 + (R0 j u-M)*(3*(step w)^2/(M-cut))

lemma slew_bounds {w u : ℝ} (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    0 ≤ slew j w u ∧ slew j w u ≤ coeff j w u := by
  have hh := Speed.excess j u
  have hp := step_nn hs
  have hq := step_le hw.2
  have he := Speed.mcut
  have hr : 3*(step w)^2 ≤ 1+step w+(step w)^2 := by nlinarith only [hp,hq]
  unfold slew coeff
  rw [←mul_div_assoc]
  exact ⟨by have := hh.1; positivity,add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hh.1) he.le) _⟩

lemma slew_up {w u : ℝ} (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    (w-w0)*slew j w u ≤ (1/2)*Z j w u := by
  have h₁ : 6*(w-w0) ≤ w-cut := by
    unfold M at hw
    unfold w0 cut
    linarith only [hw.2]
  have h₂ : (w-w0)*3/(M-cut) ≤ (1/2)*step w := by
    rw [step,←mul_div_assoc,div_le_div_iff_of_pos_right Speed.mcut]
    linarith only [h₁]
  have h₃ : w-w0 ≤ (1/2)*w := by
    unfold M at hw
    unfold w0
    linarith only [hw.2]
  have he := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Speed.excess j u).1 (sq_nonneg (step w)))
  rw [Z_large hs,slew]
  convert add_le_add h₃ he using 1 <;> ring

lemma slew_lo {w u : ℝ} (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    -((w-w0)*slew j w u) ≤ R0 j u-Z j w u := by
  rw [Z_gap hw hs,show -((w-w0)*slew j w u) = (w0-w)*slew j w u by ring]
  exact mul_le_mul (sub_le_sub_right (show w0 ≤ M by norm_num [w0,M]) w)
    (slew_bounds hw hs).2 (slew_bounds hw hs).1 (sub_nonneg.mpr hw.2)

lemma idle (h : Path j f g x v) (hv : v=0) : Speed g x 0 := ⟨_,h.hg,by rw [hv,abs_zero]⟩

lemma idle_z (h : Path j f g x v) (hv : v=0) (hs : cut ≤ ω) :
    HasDerivAt (fun y => Z j (f y) (g y)) (dw*slew j ω u₀) x := by
  apply (Speed.Z_der h.hf (Speed.qR0 j (h.idle hv)).idle).congr_deriv
  rw [max_eq_left (step_nn hs),slew]
  ring

lemma idle_l (h : Path j f g x v) (hv : v=0) {i : ℝ}
    (hz : HasDerivAt (fun y => Z j (f y) (g y)) i x) :
    HasDerivAt (fun y => lam j (f y) (g y)) (-i/(2*b)) x := by
  have hn := (Speed.ay j (h.idle hv)).idle
  have he := ((((hn.pow 2).const_mul (d^2)).const_add (1-d^2)).sub hz)
  have hp : 1-d^2+d^2*ν^2-z ≠ 0 := (Real.sqrt_pos.mp h.dp).ne'
  apply ((hn.const_mul d).add (he.sqrt hp)).congr_deriv
  simp [D]

lemma idle_k (h : Path j f g x v) (hv : v=0) {i : ℝ}
    (hl : HasDerivAt (fun y => lam j (f y) (g y)) i x) :
    HasDerivAt (fun y => k j (f y) (g y)) (a j u₀*(l-lam0 j u₀+(l+lam1 j u₀))*i) x := by
  have he := h.idle hv
  have h₁ := (Speed.qa j he).idle
  have h₂ := (Speed.qleft j he).idle
  have h₃ := (Speed.qright j he).idle
  apply ((h₁.mul (hl.sub h₂)).mul (hl.add h₃)).congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring

lemma ratio_k (h : Path j f g x v) {i : ℝ} (hi : -i ≤ q₀-z) :
    a j u₀*(l-lam0 j u₀+(l+lam1 j u₀))*(-i/(2*b)) ≤ 2*κ := by
  have ha := (a_bounds j u₀).1
  have hl := sub_nonneg.mpr (lam_order (j:=j) (u:=u₀) h.strip)
  have hr : l-lam0 j u₀ ≤ l+lam1 j u₀ := by
    linarith only [(lam_pos j u₀).1,(lam_pos j u₀).2]
  have hb := h.dp
  have hq : -i/(2*b) ≤ l-lam0 j u₀ := by
    rw [lam_gap h.strip]
    apply le_trans (div_le_div_of_nonneg_right hi (by positivity))
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Z_strip h.strip).2)
      (by linarith only [hb,(D0_bounds j u₀).1])
      (by linarith only [D_order (j:=j) (u:=u₀) h.strip])
  have h₁ : 0 ≤ a j u₀ := by linarith only [ha]
  have h₂ : 0 ≤ l-lam0 j u₀+(l+lam1 j u₀) := by linarith only [hr,hl]
  have hu := mul_le_mul_of_nonneg_left hq (mul_nonneg h₁ h₂)
  have hv := mul_le_mul_of_nonneg_left hr (mul_nonneg h₁ hl)
  unfold k
  linarith only [hu,hv]

theorem frozen (h : Path j f g x v) (hv : v=0) (hs : cut ≤ ω) : -1 ≤ slope := by
  have hz := h.idle_z hv hs
  have hl := h.idle_l hv hz
  have hk := h.idle_k hv hl
  rw [h.score hz hk]
  have hu := (div_le_iff₀ h.zp).mpr (slew_up (j:=j) (u:=u₀) h.strip hs)
  have hd := (div_le_iff₀ h.kp).mpr (h.ratio_k (slew_lo h.strip hs))
  have he := div_le_div_of_nonneg_right hd Chart.m_pos.le
  have hh : 2/Chart.m ≤ 1/2 := (div_le_iff₀ Chart.m_pos).mpr (by linarith only [Chart.m_bounds.1])
  linarith only [hu,he,hh]
end Path
end
end Annular77

/-! # Growth near the ellipse by factorization -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Path
open Coords Filter
open scoped Topology
variable {f g : ℝ → ℝ} {j : Bool} {x v : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀
local notation "dw" => (ω-w0)
local notation "slope" => thrust j ω u₀ v

lemma short (h : Path j f g x v) (hs : cut ≤ ω) (hk : κ ≤ 1/10^30) : M-ω ≤ 1/10^28 := by
  rw [k_factored h.strip hs] at hk
  have he := sub_nonneg.mpr h.strip.2
  have hc := le_mul_of_one_le_right he (coeff_bounds (j:=j) (u:=u₀) h.strip hs).1
  have hu := mul_le_mul hc (J_bounds (j:=j) (u:=u₀) h.strip).1 (by norm_num) (he.trans hc)
  linarith only [hu,hk]

lemma hard (h : Path j f g x v) (hs : cut < ω) (hk : κ ≤ 1/10^30) :
    ∃ n, HasDerivAt (fun y => k j (f y) (g y)) n x ∧ n ≤ -(1/10^6) := by
  have pr := coeff_bounds (j:=j) (u:=u₀) h.strip hs.le
  have qr := J_bounds (j:=j) (u:=u₀) h.strip
  have hw := (Speed.qcoeff j h.fs h.gs h.strip hs.le).mul (Speed.qJ j h.fs h.gs h.strip)
    (Speed.small (by norm_num) pr) (Speed.small (by norm_num) qr)
  obtain ⟨i,hi,hb⟩ := hw.le (show (10:ℝ)^7*200+550*10^10 ≤ 10^13 by norm_num)
  have hder := (h.hf.const_sub M).mul hi
  have he : (fun y => k j (f y) (g y)) =ᶠ[𝓝 x]
      (fun y => (M-f y)*(coeff j (f y) (g y)*J j (f y) (g y))) := by
    filter_upwards [h.near,h.hf.continuousAt.eventually (Ioi_mem_nhds hs)] with y hy hh
    rw [k_factored hy hh.le,mul_assoc]
  refine ⟨_,hder.congr_of_eventuallyEq he,?_⟩
  change -dw*(coeff j ω u₀*J j ω u₀)+(M-ω)*i ≤ _
  have hl := h.short hs.le hk
  have hl' : 1/2000 ≤ dw := by
    unfold M at hl
    unfold w0
    linarith only [hl]
  have hr : 1/100 ≤ coeff j ω u₀*J j ω u₀ :=
    qr.1.trans (le_mul_of_one_le_left (by linarith only [qr.1]) pr.1)
  have hp := mul_le_mul hl' hr (by norm_num) (by linarith only [hl'])
  have hq := le_of_abs_le (Speed.prod (Speed.small le_rfl ⟨sub_nonneg.mpr h.strip.2,hl⟩) hb)
  linarith only [hp,hq]

theorem inner (h : Path j f g x v) (hs : cut < ω) (hk : κ ≤ 1/10^30) : 1 ≤ slope := by
  obtain ⟨n,hn,hc⟩ := h.hard hs hk
  obtain ⟨i,hi,hd⟩ := Speed.qZ j h.fs h.gs h.strip
  rw [h.score hi hn]
  have hl : i/z ≤ 10^8 := by
    rw [div_le_iff₀ h.zp]
    unfold cut at hs
    linarith only [le_of_abs_le hd,hs,(Z_strip (j:=j) (u:=u₀) h.strip).1]
  have hu : n/κ ≤ -(10^15) := (div_le_iff₀ h.kp).mpr (by linarith only [hc,hk])
  have he : n/κ/Chart.m ≤ -(10^9) := (div_le_iff₀ Chart.m_pos).mpr (by linarith only [hu,Chart.m_bounds.2])
  linarith only [hl,he]

end Path

end
end Annular77

/-! # Growth near the unit circle -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Path
open Coords Filter
open scoped Topology
variable {f g : ℝ → ℝ} {j : Bool} {x v : ℝ}
local notation "ω" => f x
local notation "u₀" => g x
local notation "z" => Z j ω u₀
local notation "ν" => ny j u₀
local notation "l" => lam j ω u₀
local notation "b" => D j ω u₀
local notation "κ" => k j ω u₀
local notation "q₀" => R0 j u₀
local notation "dw" => (ω-w0)
local notation "slope" => thrust j ω u₀ v

lemma distance_outer (h : Path j f g x v) (hs : ω ≤ cut) : 9/10 ≤ b := by
  have he := D_sq (j:=j) (u:=u₀) h.strip
  rw [Z_small hs] at he
  have hh := mul_nonneg (sq_nonneg d) (sq_nonneg ν)
  unfold cut at hs
  nlinarith only [he,h.dp,hh,d_bounds.1,d_bounds.2,hs]

lemma W_speed (h : Path j f g x v) (hs : ω ≤ cut) : Speed (fun y => W j (f y) (g y)) x 20 := by
  have hz : Speed (fun y => Z j (f y) (g y)) x (2/100) :=
    ⟨_,Speed.low_Z h.hf h.gs hs,h.drift⟩
  have hd := Speed.qD h.gs hz (by norm_num) (h.distance_outer hs)
  exact (Speed.qW h.gs (Speed.qlam h.gs hd) h.strip).le (by norm_num)

lemma force_outer (h : Path j f g x v) (hs : ω ≤ cut) :
    6/1000 ≤ κ ∧ |2*(q-p)*W j ω u₀| ≤ 40*κ := by
  have hd : 0 ≤ q-p := by linarith only [q_bounds.1,p_bounds.2]
  have hk := k_small (j:=j) (u:=u₀) h.strip hs
  refine ⟨by linarith only [mul_nonneg hd (sq_nonneg (W j ω u₀)),hk],?_⟩
  have he : 2*|W j ω u₀| ≤ 40*(W j ω u₀)^2+1/40 := by
    nlinarith only [sq_nonneg (40*|W j ω u₀|-1),sq_abs (W j ω u₀)]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(q-p))]
  linarith only [mul_le_mul_of_nonneg_left he hd,hk,q_bounds.2,p_bounds.1]

theorem outer (h : Path j f g x v) (hs : ω ≤ cut) : 1/2 ≤ slope := by
  have hz := Speed.low_Z (j:=j) h.hf h.gs hs
  obtain ⟨t,hw,hb⟩ := h.W_speed hs
  have hk : HasDerivAt (fun y => k j (f y) (g y)) (2*(q-p)*W j ω u₀*t-p*dw) x := by
    have ha := ((hz.const_mul p).const_sub (p-1)).add ((hw.pow 2).const_mul (q-p))
    have he : (fun y => k j (f y) (g y)) =ᶠ[𝓝 x]
        (fun y => p-1-p*Z j (f y) (g y)+(q-p)*(W j (f y) (g y))^2) :=
      h.near.mono fun _ ht => k_eq ht
    apply (ha.congr_of_eventuallyEq he).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  rw [h.score hz hk]
  have hu : dw/z ≤ -(5/6) := by
    rw [div_le_iff₀ h.zp,Z_small hs,w0]
    unfold cut at hs
    linarith only [hs]
  have hv : (2*(q-p)*W j ω u₀*t-p*dw)/κ ≤ 820 := by
    rw [div_le_iff₀ h.kp]
    obtain ⟨hl,hq⟩ := h.force_outer hs
    have ha := le_of_abs_le (Speed.prod hq hb)
    have hb := (abs_le.mp (Speed.prod Speed.pb h.drift)).1
    linarith only [hl,ha,hb]
  have hr : (2*(q-p)*W j ω u₀*t-p*dw)/κ/Chart.m ≤ 1/3 :=
    (div_le_iff₀ Chart.m_pos).mpr (by linarith only [hv,Chart.m_bounds.1])
  linarith only [hu,hr]

end Path
end
end Annular77
