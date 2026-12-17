import Quartic75.Medium.LNEnergyCtrl

/-!
# Horizontal curvature and strict vertical increase

The mixed derivative bound controls the displacement of the
horizontal slope at X = 0 from its value at the tangency.
-/
namespace Mid75.Energy
open Quartic75 Geom Set
noncomputable section
local notation "nu" => (Data.nu:ℝ)
variable {b : Bool} {X t : ℝ}

private theorem n_size : |nu| ≤ 14/10000 := by
  rw [abs_of_pos npos,nu_eq,div_le_iff₀ Chart.m_pos]
  linarith only [Chart.m_bounds.1]

private theorem lij11_size : |lij true true| ≤ 6 :=
  (prod n2 (plus (prod (prod pc cc) cc) (prod (prod qc ec) ec))).trans (by norm_num)

theorem hess12_size (h : tile X t) : |hess b true false X t| ≤ 3*a := by
  obtain ⟨q0,_,k0,_⟩ := conic_range (b:=b) h
  have hs : |S true X t| ≤ 3/100 := (divide (z1 h) q0 (by norm_num)).trans (by norm_num)
  have hg : |S false X t| ≤ 2 :=
    (divide (zl (b:=b) h false).1 q0 (by norm_num)).trans (by norm_num)
  have hn : |N b true X t| ≤ 20 := (divide (l1 h) k0 (by norm_num)).trans (by norm_num)
  have hm : |N b false X t| ≤ 50 :=
    (divide (zl h false).2 k0 (by norm_num)).trans (by norm_num)
  have hz : zij true false = 0 := by
    change -2*((-(Data.e:ℝ))*Data.c + (Data.c:ℝ)*Data.e) = 0
    ring
  have hc : |curvature b true false X t| ≤ 3 := by
    rw [curvature,hz,zero_div,sub_zero]
    have hL := divide (lij_size true false) k0 (by norm_num)
    exact (plus (prod hs hg) (prod nc (minus (prod hn hm) hL))).trans (by norm_num)
  change |1*(-a)*curvature b true false X t| ≤ _
  rw [one_mul,abs_mul,abs_neg,abs_of_pos a_pos]
  exact (mul_le_mul_of_nonneg_left hc a_pos.le).trans_eq (mul_comm _ _)

theorem hess11 (b : Bool) (X t : ℝ) : hess b true true X t = curvature b true true X t := by
  simp [hess,tau]

theorem hess11_range (h : tile X t) : 2 ≤ hess b true true X t ∧ hess b true true X t < 3 := by
  obtain ⟨q0,q1,k0,_⟩ := conic_range (b:=b) h
  have hp := Zpos h
  have hkp := Lpos (b:=b) h
  have hs : |S true X t| ≤ 3/100 := (divide (z1 h) q0 (by norm_num)).trans (by norm_num)
  have hn : |N b true X t| ≤ 20 := (divide (l1 h) k0 (by norm_num)).trans (by norm_num)
  have hl : lij true true ≤ 0 := by rw [l11]; linarith only [Dyadic.Contact.a_pos]
  have hq : 2 ≤ 2 / Z X t := (le_div_iff₀ hp).mpr (by linarith only [q1])
  have hh := div_nonpos_of_nonpos_of_nonneg hl hkp.le
  rw [hess11,curvature,z11,neg_div]
  constructor
  · have hpos := mul_nonneg npos.le
      (sub_nonneg.mpr (hh.trans (mul_self_nonneg (N b true X t))))
    linarith only [hq,mul_self_nonneg (S true X t),hpos]
  · have hd : |-(2/Z X t)| ≤ 2/(9/10) := by
      rw [abs_neg]
      exact divide (by norm_num) q0 (by norm_num)
    have h1 := minus (prod hs hs) hd
    have h2 := minus (prod hn hn) (divide lij11_size k0 (by norm_num))
    exact ((le_abs_self _).trans (plus h1 (prod n_size h2))).trans_lt (by norm_num)

theorem second (h : tile X t) : 3/10 ≤ d2 (B b) X t ∧ d2 (B b) X t ≤ 1 := by
  have he : d2 (B b) X t = S false X t + nu*N b false X t := by
    change D false (B b) X t = _
    rw [D_B_tile h]
    simp [grad,Fgrad,tau,a_pos.ne']
  obtain ⟨q0,q1,k0,_⟩ := conic_range (b:=b) h
  obtain ⟨hl,hu⟩ := z2 h
  have hq : 48/100 ≤ S false X t ∧ S false X t ≤ 6/10 := by
    unfold S
    constructor
    · apply (le_div_iff₀ (Zpos h)).mpr
      linarith only [q1,hl]
    · apply (div_le_iff₀ (Zpos h)).mpr
      linarith only [q0,hu]
  have hk : |nu*N b false X t| ≤ 1/10 :=
    (prod nc (divide (zl h false).2 k0 (by norm_num))).trans (by norm_num)
  rw [he]
  constructor <;> linarith only [hq.1,hq.2,(abs_le.mp hk).1,(abs_le.mp hk).2]

theorem horizontal_zero : grad false true 0 0 = 0 := by
  have z : Z 0 0 = Dyadic.Contact.Q xi := by simp only [Z,u,w,point,mul_zero,add_zero,sub_zero]; rfl
  have k : L false 0 0 = Dyadic.Contact.K xi := by
    simp only [L,sl,u,w,ep,point,mul_zero,add_zero,sub_zero,Bool.false_eq_true,if_false,zero_mul]
    rfl
  have zx : Zi true 0 0 = -2*xi := by
    simp only [Zi,u,w,zi_true,point,mul_zero,add_zero]
  have kx : Li false true 0 0 = 2*(Dyadic.Contact.b-Dyadic.Contact.a*xi) := by
    simp only [Li,li,vi,vj,u,w,ep,point,mul_zero,add_zero,sub_zero,Bool.false_eq_true,
      if_false,if_true,zero_mul,Aux.dK,Aux.U,Aux.W,Dyadic.Contact.a,Dyadic.Contact.b]
    ring
  have hr : Dyadic.Contact.Q xi * (Dyadic.Contact.b-Dyadic.Contact.a*xi) -
      Chart.m*xi*Dyadic.Contact.K xi = 0 := Dyadic.Contact.xi_stationary
  have hg : Fgrad false true 0 0 = 0 := by
    rw [Fgrad,S,N,zx,kx,z,k,nu_eq]
    have hz : Dyadic.Contact.Q xi ≠ 0 := Dyadic.Contact.xi_Q.ne'
    have hk : Dyadic.Contact.K xi ≠ 0 := Dyadic.Contact.xi_K.ne'
    field_simp [Chart.m_pos.ne']
    linear_combination 2 * hr
  rw [grad,hg,mul_zero]

theorem center_slope (b : Bool) : |d1 (B b) 0 0| ≤ 1/10^12 := by
  change |D true (B b) 0 0| ≤ _
  rw [D_B_tile tile0]
  have hg := (grad_pair (b:=b) (b':=false) tile0 tile0 true).close
  simp only [horizontal_zero,sub_zero,gap,abs_zero,mul_zero,add_zero] at hg
  linarith only [hg,tiny_le 40 (by decide)]

theorem first_zero (h : tile 0 t) : |d1 (B b) 0 t| ≤ 1/10^12 + 3*a*|t| := by
  have ht (y : ℝ) (hy : y ∈ Icc (-10000:ℝ) 10000) : tile 0 y := ⟨h.1, abs_le.mpr hy⟩
  have hg (y : ℝ) (hy : y ∈ Icc (-10000:ℝ) 10000) :
      HasDerivWithinAt (d1 (B b) 0) (hess b true false 0 y) (Icc (-10000:ℝ) 10000) y :=
    (partial_D (i:=true) (j:=false) (Zpos (ht y hy)).ne' (Lpos (ht y hy)).ne').hasDerivWithinAt
  have hf (y : ℝ) (hy : y ∈ Icc (-10000:ℝ) 10000) : ‖hess b true false 0 y‖ ≤ 3*a :=
    hess12_size (ht y hy)
  have h0 : (0:ℝ) ∈ Icc (-10000) 10000 := by norm_num
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hf (convex_Icc _ _) h0
    (abs_le.mp h.2)
  simp only [Real.norm_eq_abs,sub_zero] at hm
  have hc := abs_sub_abs_le_abs_sub (d1 (B b) 0 t) (d1 (B b) 0 0)
  linarith only [hc,hm,center_slope b]

theorem first (h : tile X t) : |d1 (B b) X t - (5/2)*X| ≤ 1/10^12 + 3*a*|t| + |X|/2 := by
  let g := fun x : ℝ => d1 (B b) x t - (5/2)*x
  let f := fun x : ℝ => hess b true true x t - 5/2
  have ht (x : ℝ) (hx : x ∈ Icc (-20:ℝ) 20) : tile x t := ⟨abs_le.mpr hx,h.2⟩
  have hg (x : ℝ) (hx : x ∈ Icc (-20:ℝ) 20) : HasDerivWithinAt g (f x) (Icc (-20:ℝ) 20) x := by
    have hp : HasDerivAt (fun x => d1 (B b) x t) (hess b true true x t) x :=
      partial_D (i:=true) (j:=true) (Zpos (ht x hx)).ne' (Lpos (ht x hx)).ne'
    exact (hp.sub (hasDerivAt_const_mul (5/2:ℝ))).hasDerivWithinAt
  have hf (x : ℝ) (hx : x ∈ Icc (-20:ℝ) 20) : ‖f x‖ ≤ 1/2 := by
    obtain ⟨hl,hu⟩ := hess11_range (b:=b) (ht x hx)
    unfold f
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hl,hu]
  have h0 : (0:ℝ) ∈ Icc (-20) 20 := by norm_num
  have hz := first_zero (b:=b) (ht 0 h0)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hf (convex_Icc _ _) h0
    (abs_le.mp h.1)
  simp only [g,Real.norm_eq_abs,mul_zero,sub_zero] at hm
  have hc := abs_sub_abs_le_abs_sub (d1 (B b) X t - 5/2*X) (d1 (B b) 0 t)
  linarith only [hc,hm,hz]

/-- The second partials are jointly continuous, including on the tile boundary. -/
theorem DD_continuous (i j : Bool) (h : tile X t) :
    ContinuousAt (Function.uncurry (D j (D i (B b)))) (X,t) := by
  have hz := (Zpos h).ne'
  have hl := (Lpos (b:=b) h).ne'
  have hc : ContinuousAt (fun p : ℝ × ℝ => hess b i j p.1 p.2) (X,t) := by
    unfold hess curvature S N Zi Li zi li Z L sl u w point
      Aux.Q Aux.K Aux.shift Aux.U Aux.W Aux.dQ Aux.dK
    fun_prop (disch := assumption)
  apply hc.congr_of_eventuallyEq
  have q : ContinuousAt (fun p : ℝ × ℝ => Z p.1 p.2) (X,t) := by
    unfold Z u w point Aux.Q Aux.U Aux.W
    fun_prop
  have k : ContinuousAt (fun p : ℝ × ℝ => L b p.1 p.2) (X,t) := by
    unfold L sl u w point Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  filter_upwards [q.eventually_ne hz,k.eventually_ne hl] with p hq hk
  change D j (D i (B b)) p.1 p.2 = hess b i j p.1 p.2
  rw [D_eq]
  exact (partial_D hq hk).deriv

#print axioms DD_continuous
#print axioms first
#print axioms second
#print axioms origin
#print axioms smooth
end
end Mid75.Energy
