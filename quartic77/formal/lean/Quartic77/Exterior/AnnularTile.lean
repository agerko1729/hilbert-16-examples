import Quartic77.Exterior.PeakTile
import Quartic77.Flow.CCTile

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAData, EATile, EACoordsBase, EACoordsRoot, EACoordsBand, EACoordsGap, EACoords. -/

/-! # A fan of rays covering either half of an exterior annulus -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

export Cap77 (eps sigma ep theta eps_pos sigma_pos sigma_le eps_power)
export Cap75 (d1 d2 FN FN₁ PairBound Twin along d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth)
export Center77 (G tiny G_pos G_ge G_ten G_one G_mono G_step tiny_pos suppressed tiny_le
  tiny_small tiny_bounds eps_eq eps_small stretch stretch_pos stretch_eq stretch_smooth
  stretch_mono stretch_deriv_pos stretch_nominal stretch_deriv_nominal stretch_second_nominal
  sgn rate)
export Peak77 (p q d c e p_bounds q_bounds d_bounds c_bounds e_bounds p_sharp q_sharp d_sharp c_sharp e_sharp)

def M : ℝ := 12/1000
def cut : ℝ := 6/1000
def w0 : ℝ := 11/1000
def plus (b : Bool) (v : ℝ) := stretch b (1+v)
def minus (b : Bool) (v : ℝ) := stretch b (1-v)
def fan (b : Bool) (v : ℝ) := (plus b v-minus b v)/(plus b v+minus b v)
def nx (j : Bool) (u : ℝ) := sgn j*(-2*u)/(1+u^2)
def ny (j : Bool) (u : ℝ) := sgn j*(1-u^2)/(1+u^2)
def nu (j : Bool) (u : ℝ) := c*nx j u-e*ny j u
def nw (j : Bool) (u : ℝ) := e*nx j u+c*ny j u

def a (j : Bool) (u : ℝ) := p*(nu j u)^2+q*(nw j u)^2
def t (j : Bool) (u : ℝ) := d*(q*c*nw j u-p*e*nu j u)
def k0 := 1-(p*e^2+q*c^2)*d^2
def root (j : Bool) (u : ℝ) := Real.sqrt ((t j u)^2+a j u*k0)
def lam0 (j : Bool) (u : ℝ) := (root j u+t j u)/a j u
def lam1 (j : Bool) (u : ℝ) := (root j u-t j u)/a j u
def D0 (j : Bool) (u : ℝ) := lam0 j u-d*ny j u
def R0 (j : Bool) (u : ℝ) := 1-d^2+2*d*ny j u*lam0 j u-(lam0 j u)^2

def step (w : ℝ) := (w-cut)/(M-cut)
def Z (j : Bool) (w u : ℝ) := w+(R0 j u-M)*stretch false (step w)
def D (j : Bool) (w u : ℝ) := Real.sqrt (1-d^2+d^2*(ny j u)^2-Z j w u)
def lam (j : Bool) (w u : ℝ) := d*ny j u+D j w u
def k (j : Bool) (w u : ℝ) := a j u*(lam j w u-lam0 j u)*(lam j w u+lam1 j u)
def J (j : Bool) (w u : ℝ) := a j u*(lam j w u+lam1 j u)/(D j w u+D0 j u)
def coeff (j : Bool) (w u : ℝ) := 1+(R0 j u-M)*(1+step w+(step w)^2)/(M-cut)

def point (j : Bool) (w u : ℝ) : ℝ×ℝ := (lam j w u*nx j u,-d+lam j w u*ny j u)
def U (j : Bool) (w u : ℝ) := d*e+lam j w u*nu j u
def W (j : Bool) (w u : ℝ) := -(d*c)+lam j w u*nw j u
def K (j b : Bool) (w u : ℝ) := k j w u-ep b*Aux.shift (U j w u) (W j w u)
def Jlog (j : Bool) (w u : ℝ) := 4*lam j w u/(1+u^2)
def tile (_j : Bool) (w u : ℝ) : Prop := 100/G ≤ w ∧ 100/G ≤ M-w ∧ |u| ≤ 1
def clip (w : ℝ) := max 0 (min M w)
def B (j b : Bool) (w u : ℝ) :=
  let z := clip w;
  -Real.log (max (1/G^2) (Z j z u)) - Real.log (max (1/G^2) (K j b z u))/Chart.m -
    ep b*Real.log (max (1/10^6) (Jlog j z u))

def V (s r : ℝ) := w0-r*Real.cos s
def Y (s r : ℝ) := r*Real.sin s
def X (_j b : Bool) (s r : ℝ) := fan b (Y s r)
def depth (b : Bool) (v : ℝ) :=
  plus b v+minus b v-((1+v)^3+(1-v)^3+2*ep b) + 2*ep b*Real.log (plus b v+minus b v)
def A (j b : Bool) (s r : ℝ) := B j b (V s r) (X j b s r)+depth b (Y s r)
def hi (_j : Bool) : ℝ := 30
def R (j b : Bool) (s h : ℝ) :=
  Classical.epsilon (fun r : ℝ => r ∈ Set.Ioo (1/10^6) 6 ∧ A j b s r = h)

end
end Annular77

/-! # The common rectangle for the two annular charts -/
namespace Annular77
noncomputable section
open Set
set_option autoImplicit false
variable {j : Bool} {w u : ℝ}

theorem tile_base (j : Bool) : tile j (1/100) 0 := by
  have h : 100/G ≤ 1/1000 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 5 (by decide)])
  refine ⟨h.trans (by norm_num),?_,by norm_num⟩
  exact h.trans (by norm_num [M])

theorem tile_open (h : tile j w u) : w ∈ Ioo 0 M := by
  have h' : 0 < 100/G := div_pos (by norm_num) G_pos
  exact ⟨h'.trans_le h.1,sub_pos.mp (h'.trans_le h.2.1)⟩

theorem tile_strip (h : tile j w u) : w ∈ Icc 0 M := Ioo_subset_Icc_self (tile_open h)

theorem coords (h : tile j w u) : |w| ≤ 1 ∧ |u| ≤ 1 := by
  rw [abs_of_pos (tile_open h).1]
  exact ⟨(tile_strip h).2.trans (by norm_num [M]),h.2.2⟩

end
end Annular77

/-! # Quadratic forms on a ray of the annular chart -/
namespace Annular77.Coords
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem unit (j : Bool) (u : ℝ) : nx j u ^ 2 + ny j u ^ 2 = 1 := by
  have hp : 0 < 1+u^2 := by positivity
  cases j <;> simp only [nx,ny,sgn,Bool.false_eq_true,if_false,if_true] <;>
    field_simp <;> ring

theorem rotation : c^2+e^2 = 1 := Chart.unit_rotation

theorem rotated (j : Bool) (u : ℝ) : nu j u ^ 2 + nw j u ^ 2 = 1 := by
  unfold nu nw
  linear_combination (nx j u^2+ny j u^2)*rotation + unit j u

theorem nx_bound (j : Bool) (u : ℝ) : |nx j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [unit j u,sq_nonneg (ny j u)]

theorem ny_bound (j : Bool) (u : ℝ) : |ny j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [unit j u,sq_nonneg (nx j u)]

theorem nu_bound (j : Bool) (u : ℝ) : |nu j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [rotated j u,sq_nonneg (nw j u)]

theorem nw_bound (j : Bool) (u : ℝ) : |nw j u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [rotated j u,sq_nonneg (nu j u)]

theorem radial_sq (j : Bool) (u r : ℝ) :
    (d*e+r*nu j u)^2 + (-(d*c)+r*nw j u)^2 = d^2-2*d*ny j u*r+r^2 := by
  have hn : e*nu j u - c*nw j u = -ny j u := by
    unfold nu nw
    linear_combination -ny j u*rotation
  linear_combination d^2*rotation + 2*d*r*hn + r^2*(rotated j u)

theorem ellipse_poly (j : Bool) (u r : ℝ) :
    p*(d*e+r*nu j u)^2 + q*(-(d*c)+r*nw j u)^2 - 1 = a j u*r^2-2*t j u*r-k0 := by
  unfold a t k0
  ring

theorem Uid (j : Bool) (w u : ℝ) : Aux.U (point j w u).1 (point j w u).2 = U j w u := by
  change c*(lam j w u*nx j u)-e*(-d+lam j w u*ny j u) = _
  unfold U nu
  ring

theorem Wid (j : Bool) (w u : ℝ) : Aux.W (point j w u).1 (point j w u).2 = W j w u := by
  change e*(lam j w u*nx j u)+c*(-d+lam j w u*ny j u) = _
  unfold W nw
  ring

theorem a_bounds (j : Bool) (u : ℝ) : 1 ≤ a j u ∧ a j u ≤ 13 := by
  have h := rotated j u
  have hv := sq_nonneg (nu j u)
  have hw := sq_nonneg (nw j u)
  unfold a
  constructor
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.1.le hv,
      mul_le_mul_of_nonneg_right q_bounds.1.le hw,h,hv,hw]
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.2.le hv,
      mul_le_mul_of_nonneg_right q_bounds.2.le hw,h,hv,hw]

theorem k0_bounds : 25/100 ≤ k0 ∧ k0 ≤ 26/100 := by
  obtain ⟨pl,pu⟩ := p_sharp
  obtain ⟨ql,qu⟩ := q_sharp
  obtain ⟨el,eu⟩ := e_sharp
  obtain ⟨cl,cu⟩ := c_sharp
  obtain ⟨dl,du⟩ := d_sharp
  have pp : 0 ≤ p := (by linarith only [pl])
  have qp : 0 ≤ q := (by linarith only [ql])
  have ep : 0 ≤ e := (by linarith only [el])
  have cp : 0 ≤ c := (by linarith only [cl])
  have dp : 0 ≤ d := (by linarith only [dl])
  unfold k0
  constructor
  · calc
      _ ≤ (1:ℝ)-(1013216801590/10^12*(351165231317/10^12)^2+10491530294529/10^12*(936313505358/10^12)^2)*
        (283411314742/10^12)^2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1:ℝ)-(1013216801589/10^12*(351165231316/10^12)^2+10491530294528/10^12*(936313505357/10^12)^2)*
        (283411314741/10^12)^2 := by gcongr
      _ ≤ _ := by norm_num

theorem root_sq (j : Bool) (u : ℝ) : root j u ^2 = (t j u)^2 + a j u*k0 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg
    (le_trans (by norm_num) (a_bounds j u).1) (le_trans (by norm_num) k0_bounds.1)))

theorem root_lower (j : Bool) (u : ℝ) : 1/2 ≤ root j u := by
  have h : 0 ≤ root j u := Real.sqrt_nonneg _
  have hh := mul_le_mul (a_bounds j u).1 k0_bounds.1 (by norm_num)
    (le_trans (by norm_num) (a_bounds j u).1)
  nlinarith only [h,hh,root_sq j u,sq_nonneg (t j u)]

theorem lam_pos (j : Bool) (u : ℝ) : 0 < lam0 j u ∧ 0 < lam1 j u := by
  have ha : 0 < a j u := lt_of_lt_of_le (by norm_num) (a_bounds j u).1
  have hp := mul_pos ha (lt_of_lt_of_le (by norm_num) k0_bounds.1)
  have h := root_lower j u
  have hh := root_sq j u
  unfold lam0 lam1
  constructor <;> apply div_pos _ ha <;> nlinarith only [hp,h,hh]

theorem factor (j : Bool) (u r : ℝ) :
    a j u*(r-lam0 j u)*(r+lam1 j u) = a j u*r^2-2*t j u*r-k0 := by
  have ha : a j u ≠ 0 := by linarith only [(a_bounds j u).1]
  unfold lam0 lam1
  field_simp
  linear_combination -root_sq j u

end
end Annular77.Coords

/-! # The two ray intersections with the exterior ellipse -/
namespace Annular77.Coords
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {j : Bool} {u r : ℝ}

private lemma ellipse_norm {x y : ℝ} (h : p*x^2+q*y^2=1) :
    95/1000 ≤ x^2+y^2 ∧ x^2+y^2 ≤ 987/1000 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right p_bounds.2.le (sq_nonneg x),
      mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg y),h,sq_nonneg x]
  · linarith only [mul_le_mul_of_nonneg_right p_sharp.1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg y),h,sq_nonneg y]

private lemma radial_norm (hr : r = lam0 j u ∨ r = -lam1 j u) :
    95/1000 ≤ d^2-2*d*ny j u*r+r^2 ∧ d^2-2*d*ny j u*r+r^2 ≤ 987/1000 := by
  rw [← radial_sq]
  apply ellipse_norm
  rw [← sub_eq_zero,ellipse_poly,← factor]
  rcases hr with h|h <;> simp [h]

private lemma rd_bounds (hr : r = lam0 j u ∨ r = -lam1 j u) :
    2/100 ≤ |r| ∧ |r| ≤ 13/10 := by
  obtain ⟨hl,hu⟩ := radial_norm hr
  have hp : 0 ≤ d := by linarith only [d_bounds.1]
  have hh : |d*ny j u*r| ≤ 284/1000 * |r| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hp (ny_bound j u)).trans d_bounds.2.le) (abs_nonneg _)
  constructor
  · nlinarith only [hl,(abs_le.mp hh).1,abs_nonneg r,sq_abs r,d_bounds.2,hp]
  · nlinarith only [hu,(abs_le.mp hh).2,abs_nonneg r,sq_abs r,d_bounds.1]

theorem lam0_bounds (j : Bool) (u : ℝ) : 2/100 ≤ lam0 j u ∧ lam0 j u ≤ 13/10 := by
  have h := rd_bounds (j:=j) (u:=u) (Or.inl rfl)
  rwa [abs_of_pos (lam_pos j u).1] at h

theorem lam1_bounds (j : Bool) (u : ℝ) : 2/100 ≤ lam1 j u ∧ lam1 j u ≤ 13/10 := by
  have h := rd_bounds (j:=j) (u:=u) (Or.inr rfl)
  rwa [abs_neg,abs_of_pos (lam_pos j u).2] at h

theorem R0_bounds (j : Bool) (u : ℝ) : 13/1000 ≤ R0 j u ∧ R0 j u ≤ 905/1000 := by
  have h := radial_norm (j:=j) (u:=u) (Or.inl rfl)
  unfold R0
  constructor <;> linarith only [h.1,h.2]

theorem D0_sq (j : Bool) (u : ℝ) : D0 j u^2 = 1-d^2+d^2*(ny j u)^2-R0 j u := by
  unfold D0 R0
  ring

theorem base_upper (j : Bool) (u : ℝ) : 1-d^2+d^2*(ny j u)^2 ≤ 1 := by
  have h : ny j u^2 ≤ 1 := by linarith only [unit j u,sq_nonneg (nx j u)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d)]

theorem D0_bounds (j : Bool) (u : ℝ) : 1/10 ≤ D0 j u ∧ D0 j u ≤ 1 := by
  have h := R0_bounds j u
  have ht : d^2 ≤ 81/1000 := by nlinarith only [d_bounds.1,d_bounds.2]
  have hp : 0 < D0 j u := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (lam_pos j u).1.le
    unfold D0 at hh
    unfold R0 at h
    linarith only [h.2,ht,hh,sq_nonneg (lam0 j u)]
  constructor
  · nlinarith only [D0_sq j u,ht,h.2,hp,mul_nonneg (sq_nonneg d) (sq_nonneg (ny j u))]
  · nlinarith only [D0_sq j u,h.1,base_upper j u]

end
end Annular77.Coords

/-! # The radial interpolation from the outer circle to the ellipse -/
namespace Annular77.Coords
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {u w : ℝ}

theorem step_le (hw : w ≤ M) : step w ≤ 1 :=
  (div_le_one (by norm_num [M,cut] : 0 < M-cut)).mpr (sub_le_sub_right hw _)

theorem step_nn (hw : cut ≤ w) : 0 ≤ step w :=
  div_nonneg (sub_nonneg.mpr hw) (by norm_num [M,cut])

theorem Z_small (hw : w ≤ cut) : Z j w u = w := by
  have h : step w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (by norm_num [M,cut])
  simp only [Z,stretch_nominal,max_eq_right h,zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero]

theorem Z_large (hw : cut ≤ w) : Z j w u = w + (R0 j u - M)*(step w)^3 := by
  simp only [Z,stretch_nominal,max_eq_left (step_nn hw)]

theorem Z_strip (hw : w ∈ Icc 0 M) : w ≤ Z j w u ∧ Z j w u ≤ R0 j u := by
  have hp : 0 ≤ R0 j u - M := by unfold M; linarith only [(R0_bounds j u).1]
  have hn : 0 ≤ max (step w) 0 := le_max_right _ _
  have hl : 0 ≤ (max (step w) 0)^3 := pow_nonneg hn _
  have hu : (max (step w) 0)^3 ≤ 1 := pow_le_one₀ hn (max_le (step_le hw.2) (by norm_num))
  rw [Z,stretch_nominal]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp hl),by linarith only [mul_le_of_le_one_right hp hu,hw.2]⟩

theorem Z_bounds (hw : w ∈ Icc 0 M) : 0 ≤ Z j w u ∧ Z j w u ≤ 1 :=
  ⟨hw.1.trans (Z_strip hw).1,((Z_strip hw).2.trans (R0_bounds j u).2).trans (by norm_num)⟩

theorem D_sq (hw : w ∈ Icc 0 M) : D j w u ^2 = 1-d^2+d^2*(ny j u)^2-Z j w u := by
  apply Real.sq_sqrt
  linarith only [(Z_strip (j:=j) (u:=u) hw).2,D0_sq j u,sq_nonneg (D0 j u)]

theorem D_order (hw : w ∈ Icc 0 M) : D0 j u ≤ D j w u := by
  have hp : 0 ≤ D j w u := Real.sqrt_nonneg _
  nlinarith only [(Z_strip (j:=j) (u:=u) hw).2,D0_sq j u,D_sq (j:=j) (u:=u) hw,hp]

theorem D_bounds (hw : w ∈ Icc 0 M) : 1/10 ≤ D j w u ∧ D j w u ≤ 1 := by
  refine ⟨(D0_bounds j u).1.trans (D_order hw),?_⟩
  nlinarith only [(Z_bounds (j:=j) (u:=u) hw).1,base_upper j u,D_sq (j:=j) (u:=u) hw]

theorem lam_order (hw : w ∈ Icc 0 M) : lam0 j u ≤ lam j w u := by
  have h := D_order (j:=j) (u:=u) hw
  unfold D0 at h
  unfold lam
  linarith only [h]

theorem lam_bounds (hw : w ∈ Icc 0 M) : 2/100 ≤ lam j w u ∧ lam j w u ≤ 13/10 := by
  refine ⟨(lam0_bounds j u).1.trans (lam_order hw),?_⟩
  unfold lam
  linarith only [mul_le_mul_of_nonneg_left (le_of_abs_le (ny_bound j u))
    (show 0 ≤ d by linarith only [d_bounds.1]),d_bounds.2,(D_bounds (j:=j) (u:=u) hw).2]

theorem lam_gap (hw : w ∈ Icc 0 M) :
    lam j w u-lam0 j u = (R0 j u-Z j w u)/(D j w u + D0 j u) := by
  have hp : D j w u+D0 j u ≠ 0 := by linarith only [(D_bounds (j:=j) (u:=u) hw).1,(D0_bounds j u).1]
  rw [eq_div_iff hp,show lam j w u-lam0 j u = D j w u-D0 j u by unfold lam D0; ring]
  linarith only [D_sq (j:=j) (u:=u) hw,D0_sq j u]

theorem Qid (hw : w ∈ Icc 0 M) : Aux.Q (U j w u) (W j w u) = Z j w u := by
  have h := radial_sq j u (lam j w u)
  change U j w u^2 + W j w u^2 = _ at h
  unfold Aux.Q
  unfold lam at h
  linarith only [h,D_sq (j:=j) (u:=u) hw]

theorem Kid (_hw : w ∈ Icc 0 M) : Aux.K (U j w u) (W j w u) = -k j w u := by
  rw [k,factor,← ellipse_poly]
  change 1-p*(U j w u)^2-q*(W j w u)^2 = -(p*(U j w u)^2+q*(W j w u)^2-1)
  ring

theorem k_eq (hw : w ∈ Icc 0 M) : k j w u = p-1-p*Z j w u+(q-p)*(W j w u)^2 := by
  rw [← Qid hw,Aux.Q]
  have hh := Kid (j:=j) (u:=u) hw
  change 1-p*U j w u^2-q*W j w u^2 = _ at hh
  linarith only [hh]

end
end Annular77.Coords

/-! # Factorization at the inner edge of the annular chart -/
namespace Annular77.Coords
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {u w : ℝ}

theorem Z_gap (_hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    R0 j u-Z j w u = (M-w)*coeff j w u := by
  rw [Z_large hs,coeff,step]
  have hp : M-cut ≠ 0 := by norm_num [M,cut]
  field_simp
  ring

theorem k_factored (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    k j w u = (M-w)*coeff j w u*J j w u := by
  rw [k,lam_gap hw,Z_gap hw hs,J]
  ring

theorem coeff_bounds (hw : w ∈ Icc 0 M) (hs : cut ≤ w) :
    1 ≤ coeff j w u ∧ coeff j w u ≤ 550 := by
  have h := R0_bounds j u
  have hv := step_nn hs
  have hu := step_le hw.2
  have hb : 0 ≤ R0 j u-M ∧ R0 j u-M ≤ 1 := by
    unfold M; constructor <;> linarith only [h.1,h.2]
  have ha : 0 ≤ 1+step w+(step w)^2 ∧ 1+step w+(step w)^2 ≤ 3 :=
    ⟨by positivity,by nlinarith only [hv,hu]⟩
  unfold coeff
  rw [show M-cut = (6:ℝ)/1000 by norm_num [M,cut]]
  constructor
  · linarith only [mul_nonneg hb.1 ha.1]
  · linarith only [mul_le_mul hb.2 ha.2 ha.1 (by norm_num)]

theorem J_bounds (hw : w ∈ Icc 0 M) :
    1/100 ≤ J j w u ∧ J j w u ≤ 200 := by
  have h := D_bounds (j:=j) (u:=u) hw
  have h0 := D0_bounds j u
  have hp : 0 < D j w u + D0 j u := by linarith only [h.1,h0.1]
  have ha := a_bounds j u
  have hb := lam_bounds (j:=j) (u:=u) hw
  have hc := lam1_bounds j u
  have hd : 0 ≤ lam j w u + lam1 j u := by linarith only [hb.1,hc.1]
  unfold J
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha.1 hd,hb.1,hc.1,h.2,h0.2]
  · linarith only [mul_le_mul_of_nonneg_right ha.2 hd,hb.2,hc.2,h.1,h0.1]

theorem norm_sq (hw : w ∈ Icc 0 M) : U j w u^2+W j w u^2 ≤ 1 := by
  have h := Qid (j:=j) (u:=u) hw
  unfold Aux.Q at h
  linarith only [h,(Z_bounds (j:=j) (u:=u) hw).1]

theorem k_bounds (hw : w ∈ Icc 0 M) : 0 ≤ k j w u ∧ k j w u ≤ 13 := by
  constructor
  · have hp : 0 ≤ lam j w u+lam1 j u := by
      linarith only [(lam_bounds (j:=j) (u:=u) hw).1,(lam1_bounds j u).1]
    exact mul_nonneg (mul_nonneg (le_trans (by norm_num) (a_bounds j u).1)
      (sub_nonneg.mpr (lam_order hw))) hp
  · have h := Kid (j:=j) (u:=u) hw
    change 1-p*U j w u^2-q*W j w u^2 = _ at h
    linarith only [h,norm_sq (j:=j) (u:=u) hw,
      mul_le_mul_of_nonneg_right p_bounds.2.le (sq_nonneg (U j w u)),
      mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg (W j w u)),sq_nonneg (U j w u)]

theorem k_small (hw : w ∈ Icc 0 M) (hs : w ≤ cut) :
    6/1000+(q-p)*(W j w u)^2 ≤ k j w u := by
  rw [k_eq hw,Z_small hs]
  have h := mul_le_mul p_bounds.2.le hs hw.1 (by norm_num)
  unfold cut at h
  linarith only [p_bounds.1,h]

theorem k_lower (ht : tile j w u) : 1/G ≤ k j w u := by
  have hw := tile_strip ht
  rcases le_total w cut with hs|hs
  · have hh := k_small (j:=j) (u:=u) hw hs
    have hd : 0 ≤ q-p := by linarith only [p_bounds.2,q_bounds.1]
    have hf := one_div_le_one_div_of_le (show (0:ℝ)<10^3 by norm_num) (G_ge 3 (by decide))
    linarith only [hh,hf,mul_nonneg hd (sq_nonneg (W j w u))]
  · rw [k_factored hw hs,show 1/G = (100/G)*(1/100) by ring]
    have hh : 100/G ≤ (M-w)*coeff j w u :=
      ht.2.1.trans (le_mul_of_one_le_right (sub_nonneg.mpr hw.2) (coeff_bounds hw hs).1)
    exact mul_le_mul hh (J_bounds hw).1 (by norm_num)
      (le_trans (div_nonneg (by norm_num) G_pos.le) hh)

end
end Annular77.Coords

/-! # Positive margins for both choices of the annular chart -/
namespace Annular77.Coords
open Quartic77.Fixed Set
open Cap77.Geom (prod)
noncomputable section
set_option autoImplicit false
variable {w u : ℝ} {j b : Bool}

theorem U_size (hw : w ∈ Icc 0 M) : |U j w u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [norm_sq (j:=j) (u:=u) hw,sq_nonneg (W j w u)]

theorem W_size (hw : w ∈ Icc 0 M) : |W j w u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [norm_sq (j:=j) (u:=u) hw,sq_nonneg (U j w u)]

theorem perturbation (hw : w ∈ Icc 0 M) (_hu : |u| ≤ 1) :
    |ep b * Aux.shift (U j w u) (W j w u)| ≤ 1/(2*G) := by
  have ha : |Aux.shift (U j w u) (W j w u)| ≤ 200 :=
    (Cap77.Geom.plus (prod Cap77.Geom.uU (U_size hw))
      (prod Cap77.Geom.uW (W_size hw))).trans (by norm_num)
  have hs : G*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
  rw [show 1/(2*G) = (1/G)/2 by ring]
  linarith only [prod (Center77.Geom.ep_tiny b) ha,hs,tiny_pos,
    mul_le_mul_of_nonneg_right (G_ge 3 (by decide)) tiny_pos.le]

theorem Jlog_bounds (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    1/100 ≤ Jlog j w u ∧ Jlog j w u ≤ 6 := by
  have h := lam_bounds (j:=j) (u:=u) hw
  have hp : 0 < 1+u^2 := by positivity
  rw [Jlog,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · nlinarith only [h.1,(abs_le.mp hu).1,(abs_le.mp hu).2]
  · linarith only [h.2,sq_nonneg u]

theorem regular (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    |ep b * Real.log (max (1/10^6) (Jlog j w u))| ≤ 1/10^6 := by
  obtain ⟨hl,hr⟩ := Jlog_bounds (j:=j) hw hu
  rw [max_eq_right (le_trans (by norm_num) hl)]
  have hp : 0 < Jlog j w u := lt_of_lt_of_le (by norm_num) hl
  have hd : (Jlog j w u)⁻¹ ≤ 100 := by rw [← one_div,div_le_iff₀ hp]; linarith only [hl]
  have he : |Real.log (Jlog j w u)| ≤ 100 := abs_le.mpr
    ⟨by linarith only [Real.one_sub_inv_le_log_of_pos hp,hd],
      by linarith only [Real.log_le_sub_one_of_pos hp,hr]⟩
  exact (prod (Center77.Geom.ep_tiny b) he).trans (by linarith only [tiny_le 8 (by decide)])

theorem K_lower (ht : tile j w u) : 1/(2*G) ≤ K j b w u := by
  have hh := perturbation (j:=j) (b:=b) (tile_strip ht) ht.2.2
  unfold K
  linarith only [k_lower ht,le_of_abs_le hh,show 1/G = 2*(1/(2*G)) by ring]

theorem Z_lower (ht : tile j w u) : 1/G ≤ Z j w u :=
  le_trans (div_le_div_of_nonneg_right (by norm_num) G_pos.le) (ht.1.trans (Z_strip (tile_strip ht)).1)

theorem range (ht : tile j w u) :
    1/G ≤ Z j w u ∧ 1/(2*G) ≤ K j b w u ∧ 1/100 ≤ Jlog j w u :=
  ⟨Z_lower ht,K_lower ht,(Jlog_bounds (tile_strip ht) ht.2.2).1⟩

theorem inside (ht : tile j w u) :
    1/G^2 < Z j w u ∧ 1/G^2 < K j b w u ∧ 1/10^6 < Jlog j w u := by
  have hh := range (b:=b) ht
  have hg : 2*G < G^2 := by nlinarith only [G_ten]
  exact ⟨(one_div_lt_one_div_of_lt G_pos (by linarith only [hg,G_pos])).trans_le hh.1,
    (one_div_lt_one_div_of_lt (mul_pos (by norm_num) G_pos) hg).trans_le hh.2.1,
    lt_of_lt_of_le (by norm_num) hh.2.2⟩

theorem B_eq (ht : tile j w u) : B j b w u =
    -Real.log (Z j w u) - Real.log (K j b w u) / Chart.m - ep b * Real.log (Jlog j w u) := by
  have hh := inside (b:=b) ht
  simp only [B,clip,min_eq_right (tile_strip ht).2,max_eq_right (tile_strip ht).1,
    max_eq_right hh.1.le,max_eq_right hh.2.1.le,max_eq_right hh.2.2.le]

theorem B_nominal (ht : tile j w u) : B j false w u =
    -Real.log (Z j w u) - Real.log (k j w u) / Chart.m := by
  rw [B_eq ht]
  simp only [K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero]

end
end Annular77.Coords
