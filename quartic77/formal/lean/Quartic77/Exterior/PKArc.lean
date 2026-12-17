import Quartic77.Exterior.PKWall
import Quartic75.Late.LLLeibniz
import Mathlib.Analysis.Calculus.ParametricIntegral

/- Adapted from Quartic75.Exterior PKArcJet, PKArcEnds, PKArcRoot, PKArcSmooth, PKArcRad, PKArcTerms, PKFixed, PKIntegral. -/

/-! # Height derivatives at a fixed cubic coordinate -/
namespace PK77.Arc
open Quartic77.Fixed Late77.ArcSize Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1

def zl (l s : ℝ) := Move.bp l - (Move.bp l-deriv a l)*H s
def rate (l s : ℝ) := m*(zl l s/z l s-Move.bp l/b l)
def Dl (l s : ℝ) := -(q*zl l s)-k l s*(1-rate l s)

theorem z_l (ht : Good l) (s : ℝ) : HasDerivAt (fun u => z u s) (zl l s) l :=
  (b_der l).sub (((b_der l).sub ht.a_der.hasDerivAt).mul_const (H s))

theorem J_l (ht : Good l) (hs : s ∈ I) : HasDerivAt (fun u => J u s) (J l s * rate l s) l :=
  (((((z_l ht s).log (ht.z_pos hs).ne').sub ((b_der l).log (b_pos_of_scale ht.scale).ne')).const_mul m).exp)

theorem k_l (ht : Good l) (hs : s ∈ I) : HasDerivAt (fun u => k u s) (k l s*(1-rate l s)) l := by
  have h : HasDerivAt tau (tau l) l := Real.hasDerivAt_exp l
  apply (h.div (J_l ht hs) (J_pos l s).ne').congr_deriv
  unfold k
  field_simp [(J_pos l s).ne']

theorem D_l (ht : Good l) (hs : s ∈ I) : HasDerivAt (fun u => D u s) (Dl l s) l := by
  apply (((((z_l ht s).const_sub 1).const_mul q).sub_const 1).sub (k_l ht hs)).congr_deriv
  unfold Dl
  ring

theorem inv_two {x : ℝ} (h : 1/2 ≤ x) : |x⁻¹| ≤ 2 := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) h
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
  linarith only [h]

theorem q_size : |q| ≤ 13 := by rw [abs_of_pos Move.qpos]; exact Move.qmax
theorem p_size : |p| ≤ 2 := by
  change |(Data.p:ℝ)| ≤ _
  rw [abs_le]; constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]

theorem bp_small (ht : Good l) : |Move.bp l| ≤ 1/100 := by
  rw [Move.bp,abs_div,abs_neg,abs_of_pos (tau_pos l),abs_of_pos Peak77.Coords.q_pos,div_le_iff₀ Peak77.Coords.q_pos]
  have hq : 10 ≤ q := by
    change 10 ≤ (Data.q:ℝ)
    linarith only [Chart.q_bounds.1]
  linarith only [ht.scale,hq]

private theorem b_step' (ht : Good l) : Step Move.bp l (1/100) 1 :=
  ⟨bp_small ht,_,Move.bp_size ht,Move.bp_der l⟩

theorem b_step (ht : Good l) : Step Move.bp l 1 1 :=
  ⟨Move.bp_size ht,_,Move.bp_size ht,Move.bp_der l⟩

theorem bjet (ht : Good l) : Jet b l 1 1 1 :=
  ⟨(abs_of_pos (b_pos_of_scale ht.scale)).le.trans (by linarith only [ht.turn.2]),
    Move.bp,b_step ht,Eventually.of_forall b_der⟩

theorem a_step (ht : Good l) : Step (deriv a) l 1 1000 :=
  ⟨ht.a_bound,_,ht.a2_bound,ht.a_der2.hasDerivAt⟩

theorem ajet (ht : Good l) : Jet a l 1 1 1000 :=
  ⟨(abs_of_pos ht.turns.pos).le.trans (by linarith only [ht.low.2]),
    deriv a,a_step ht,ht.eventually.mono fun _ h => h.a_der.hasDerivAt⟩

theorem z_abs (ht : Good l) (hs : s ∈ I) : |z l s| ≤ 1 := by
  rw [abs_of_pos (ht.z_pos hs)]
  linarith only [(ht.z_bounds hs).2]
theorem iz_abs (ht : Good l) (hs : s ∈ I) : |(z l s)⁻¹| ≤ 2 :=
  inv_two (by linarith only [(ht.z_bounds hs).1])
theorem ib_abs (ht : Good l) : |(b l)⁻¹| ≤ 2 :=
  inv_two (by linarith only [ht.turn.1])
theorem J_abs (ht : Good l) (hs : s ∈ I) : |J l s| ≤ 1 := by
  rw [abs_of_pos (J_pos l s)]; exact ht.J_le_one hs
theorem k_abs (ht : Good l) (hs : s ∈ I) : |k l s| ≤ 2 := by
  rw [abs_of_pos (k_pos l s)]; linarith only [ht.k_bound hs]
theorem H_abs (hs : s ∈ I) : |H s| ≤ 1 := by
  rw [abs_of_nonneg (H_mem hs).1]; exact (H_mem hs).2
theorem t_abs (hs : s ∈ I) : |t s| ≤ 1 := by
  rw [abs_of_nonneg (t_nn hs)]; linarith only [t_bound s]

private theorem zl_step' (ht : Good l) (hs : s ∈ I) : Step (fun u => zl u s) l (11/10) 1200 :=
  ((b_step' ht).sub (((b_step' ht).sub (a_step ht)).mul (Step.const (H_abs hs)))).mono
    (by norm_num) (by norm_num)

theorem zl_step (ht : Good l) (hs : s ∈ I) : Step (fun u => zl u s) l 3 1200 :=
  (zl_step' ht hs).mono (by norm_num) le_rfl

theorem zjet (ht : Good l) (hs : s ∈ I) : Jet (fun u => z u s) l 1 3 1200 :=
  ⟨z_abs ht hs,_,zl_step ht hs,ht.eventually.mono fun _ hz => z_l hz s⟩

theorem rate_step (ht : Good l) (hs : s ∈ I) : Step (fun u => rate u s) l 8000 (10^7) := by
  have iz := (zjet ht hs).step.inv (ht.z_pos hs).ne' (iz_abs ht hs)
  have ib := (bjet ht).step.inv (b_pos_of_scale ht.scale).ne' (ib_abs ht)
  unfold rate
  simp only [div_eq_mul_inv]
  exact ((((zl_step' ht hs).mul iz).sub ((b_step' ht).mul ib)).scale m_size).mono (by norm_num) (by norm_num)

theorem Jjet (ht : Good l) (hs : s ∈ I) : Jet (fun u => J u s) l 1 (10^4) (10^9) := by
  have h := rate_step ht hs
  have hh : Step (fun u => J u s) l 1 8000 :=
    ⟨J_abs ht hs,_,(prod (J_abs ht hs) h.val).trans (by norm_num),J_l ht hs⟩
  exact ⟨hh.val,_,(hh.mul h).mono (by norm_num) (by norm_num),ht.eventually.mono fun _ hx => J_l hx hs⟩

theorem kjet (ht : Good l) (hs : s ∈ I) : Jet (fun u => k u s) l 2 (10^5) (10^9) := by
  have h := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (rate_step ht hs)
  have hh : Step (fun u => k u s) l 2 20000 :=
    ⟨k_abs ht hs,_,(prod (k_abs ht hs) h.val).trans (by norm_num),k_l ht hs⟩
  exact ⟨hh.val,_,(hh.mul h).mono (by norm_num) (by norm_num),ht.eventually.mono fun _ hx => k_l hx hs⟩

theorem Dl_step (ht : Good l) (hs : s ∈ I) : Step (fun u => Dl u s) l (10^5) (10^10) := by
  have h := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (rate_step ht hs)
  exact (((zl_step ht hs).scale q_size).neg.sub ((kjet ht hs).step.mul h)).mono (by norm_num) (by norm_num)

end
end PK77.Arc

/-!
# Vanishing of the height derivative of the radicand at both turns

A uniform bound on the mixed derivative controls the first height
derivative by distance to either endpoint.
-/
namespace PK77.Arc
open Quartic77.Fixed Late77.ArcSize Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1

theorem span_size (ht : Good l) : |b l-a l| ≤ 1/5 := by
  rw [abs_of_pos (sub_pos.mpr ht.turns.order)]
  linarith only [ht.low.1,ht.turn.2]

theorem z_speed' (ht : Good l) (hs : s ∈ I) : |-6*(b l-a l)*t s| ≤ 3/10 := by
  have h := (abs_of_nonneg (t_nn hs)).le.trans (t_bound s)
  exact (prod (prod (show |(-6:ℝ)| ≤ 6 by norm_num) (span_size ht)) h).trans (by norm_num)

theorem z_speed (ht : Good l) (hs : s ∈ I) : |-6*(b l-a l)*t s| ≤ 1 :=
  (z_speed' ht hs).trans (by norm_num)

theorem z_s (ht : Good l) (hs : s ∈ I) : Step (z l) s 1 1 :=
  ⟨z_abs ht hs,_,z_speed ht hs,z_der l s⟩

theorem t_s (hs : s ∈ I) : Step t s 1 1 := by
  refine ⟨t_abs hs,1-2*s,abs_le.mpr ⟨by linarith only [hs.2],by linarith only [hs.1]⟩,?_⟩
  apply ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv
  ring

private def speed (l s : ℝ) := m*(-6*(b l-a l)*t s)/z l s

private lemma speed_size (ht : Good l) (hs : s ∈ I) : |speed l s| ≤ 2000 := by
  rw [speed,div_eq_mul_inv]
  exact (prod (prod m_size (z_speed' ht hs)) (iz_abs ht hs)).trans (by norm_num)

private lemma js (ht : Good l) (hs : s ∈ I) : HasDerivAt (J l) (J l s*speed l s) s := by
  apply (JJ_der (ht.z_pos hs)).congr_deriv
  unfold J speed z
  ring

theorem J_s (ht : Good l) (hs : s ∈ I) : Step (J l) s 1 2000 :=
  ⟨J_abs ht hs,_,(prod (J_abs ht hs) (speed_size ht hs)).trans (by norm_num),js ht hs⟩

theorem k_s (ht : Good l) (hs : s ∈ I) : Step (k l) s 2 4000 := by
  refine ⟨k_abs ht hs,-(k l s*speed l s),?_,?_⟩
  · rw [abs_neg]
    exact (prod (k_abs ht hs) (speed_size ht hs)).trans (by norm_num)
  · apply ((hasDerivAt_const s (tau l)).div (js ht hs) (J_pos l s).ne').congr_deriv
    unfold k
    field_simp [(J_pos l s).ne']
    ring

theorem D_s (ht : Good l) (hs : s ∈ I) : Step (D l) s 30 (10^4) := by
  have h := Step.const (l:=s) (show |(1:ℝ)| ≤ 1 by norm_num)
  exact ((((h.sub (z_s ht hs)).scale q_size).sub h).sub (k_s ht hs)).mono (by norm_num) (by norm_num)

private lemma zl_s (ht : Good l) (hs : s ∈ I) : Step (zl l) s (11/10) 12 := by
  have h : Step H s 1 6 := ⟨H_abs hs,_,(prod (show |(6:ℝ)| ≤ 6 by norm_num) (t_abs hs)).trans
    (by norm_num),H_der s⟩
  exact ((Step.const (bp_small ht)).sub (h.scale (minus (bp_small ht) ht.a_bound))).mono
    (by norm_num) (by norm_num)

private lemma rate_s (ht : Good l) (hs : s ∈ I) : Step (rate l) s 8000 (10^5) := by
  have iz := (z_s ht hs).inv (ht.z_pos hs).ne' (iz_abs ht hs)
  have hh := Step.const (l:=s) (prod (bp_small ht) (ib_abs ht))
  unfold rate
  simp only [div_eq_mul_inv]
  exact ((((zl_s ht hs).mul iz).sub hh).scale m_size).mono (by norm_num) (by norm_num)

private lemma Dl_s (ht : Good l) (hs : s ∈ I) : Step (Dl l) s (10^5) (5*10^7) := by
  have h := (Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (rate_s ht hs)
  exact (((zl_s ht hs).scale q_size).neg.sub ((k_s ht hs).mul h)).mono (by norm_num) (by norm_num)

private lemma D_ends (ht : Good l) : D l 0 = 0 ∧ D l 1 = 0 := by
  constructor
  · simp only [D,z_zero,k,J_zero,div_one,qb,sub_self]
  · simp only [D,z_one,ht.k_one,kappa,sub_self]

private lemma Dl_ends (ht : Good l) : Dl l 0 = 0 ∧ Dl l 1 = 0 := by
  have h (s : ℝ) (hs : s ∈ I) (he : ∀ᶠ z in 𝓝 l, D z s = 0) : Dl l s = 0 :=
    (D_l ht hs).unique ((hasDerivAt_const l 0).congr_of_eventuallyEq he)
  exact ⟨h 0 (by norm_num) (ht.eventually.mono fun _ hx => (D_ends hx).1),
    h 1 (by norm_num) (ht.eventually.mono fun _ hx => (D_ends hx).2)⟩

theorem Dl_bound (ht : Good l) (hs : s ∈ I) : |Dl l s| ≤ 10^8*t s := by
  have hd (u : ℝ) (hu : u ∈ I) : DifferentiableAt ℝ (Dl l) u := (Dl_s ht hu).der.choose_spec.2.differentiableAt
  have hb (u : ℝ) (hu : u ∈ I) : ‖deriv (Dl l) u‖ ≤ 5*10^7 := (Dl_s ht hu).first
  have hh (u : ℝ) (hu : u ∈ I) : |Dl l s-Dl l u| ≤ 5*10^7*|s-u| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _) hu hs
  obtain ⟨h0,h1⟩ := Dl_ends ht
  have hl := hh 0 (by norm_num)
  have hr := hh 1 (by norm_num)
  rw [h0,sub_zero,sub_zero,abs_of_nonneg hs.1] at hl
  rw [h1,sub_zero,abs_of_nonpos (sub_nonpos.mpr hs.2)] at hr
  unfold t
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_right hr hs.1]

end
end PK77.Arc

/-! # A weighted second derivative estimate for a vanishing radical -/
namespace PK77.Arc
open Late77.ArcSize Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l d M : ℝ} {f : ℝ → ℝ}

/-- The lower bound on the radical and the upper bound on the derivative
    of its argument both carry the factor d. One power of d then suffices
    to absorb the denominator in the second derivative. -/
theorem weighted_root (h : Jet f l M (10^8*d) (10^10)) (hd : 0 < d) (hd' : d ≤ 1)
    (hr : 1/100*d ≤ Real.sqrt (f l)) (hr' : Real.sqrt (f l) ≤ 1) :
    Jet (fun x => d*Real.sqrt (f x)) l 1 (10^10) (10^23) := by
  obtain ⟨g,hs,he⟩ := h.der
  let r := fun x => Real.sqrt (f x)
  let v := fun x => g x/(2*r x)
  have hp : 0 < r l := (mul_pos (by norm_num) hd).trans_le hr
  have hg : f l ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  have hpos : 0 < 2*r l := by positivity
  have hv : ∀ᶠ x in 𝓝 l, HasDerivAt r (v x) x := by
    filter_upwards [he,he.self_of_nhds.continuousAt.eventually_ne hg] with x hx hn
    exact hx.sqrt hn
  have vb : |v l| ≤ 10^10 := by
    unfold v
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    linarith only [hs.val,hr,hd]
  obtain ⟨u,hu,du⟩ := hs.der
  have dv : HasDerivAt v ((u-2*(v l)^2)/(2*r l)) l := by
    apply (du.div (hv.self_of_nhds.const_mul 2) hpos.ne').congr_deriv
    unfold v
    field_simp
  have hh : |d/(2*r l)| ≤ 50 := by
    rw [abs_of_pos (div_pos hd hpos),div_le_iff₀ hpos]
    linarith only [hr]
  have db : |d*((u-2*(v l)^2)/(2*r l))| ≤ 10^23 := by
    rw [show d*((u-2*(v l)^2)/(2*r l)) = d/(2*r l)*(u-2*(v l)*(v l)) by ring]
    exact (prod hh (minus hu (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) vb) vb))).trans (by norm_num)
  have hd1 := (abs_of_pos hd).le.trans hd'
  have hdv : Step (fun x => d*v x) l (10^10) (10^23) :=
    ⟨(prod hd1 vb).trans (by norm_num),_,db,dv.const_mul _⟩
  exact ⟨(prod hd1 ((abs_of_pos hp).le.trans hr')).trans (by norm_num),
    _,hdv,hv.mono (fun _ hx => hx.const_mul d)⟩

theorem root_step (h : Step f l M (10^4)) (hr : 1/10^6 ≤ Real.sqrt (f l))
    (hr' : Real.sqrt (f l) ≤ 1) : Step (fun x => Real.sqrt (f x)) l 1 (10^10) := by
  obtain ⟨g,hs,he⟩ := h.der
  have hp : 0 < Real.sqrt (f l) := lt_of_lt_of_le (by norm_num) hr
  have hpos : 0 < 2*Real.sqrt (f l) := by positivity
  refine ⟨(abs_of_pos hp).le.trans hr',_,?_,he.sqrt (Real.sqrt_pos.mp hp).ne'⟩
  rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  linarith only [hs,hr]

end
end PK77.Arc

/-! # Smoothness between the two turns of the peak oval -/
namespace PK77.Arc
open Quartic77.Fixed Function Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}

private lemma a1 (ht : Good l) : ContDiffAt ℝ 1 a l :=
  LateChord.Leibniz.smooth_of_twice (ht.eventually.mono fun _ hx => ⟨hx.a_der,hx.a_der2⟩)

private lemma a1_der (ht : Good l) : ContDiffAt ℝ 1 (deriv a) l := by
  let v := fun u => a u * Move.gap (a u) * Move.speed u / Move.det (a u)
  have he : deriv a =ᶠ[𝓝 l] v := by
    filter_upwards [ht.eventually] with x hx
    exact (eq_div_iff (Move.a_branch hx).ne).mpr (Move.a_branch hx).eqn
  have ha := a1 ht
  have hq : q*b l ≠ 0 := mul_ne_zero Move.qpos.ne' (b_pos_of_scale ht.scale).ne'
  have hd : Move.det (a l) ≠ 0 := (Move.a_branch ht).ne
  have hb : ContDiffAt ℝ 1 b l := by unfold b tau; fun_prop
  have hs : ContDiffAt ℝ 1 Move.speed l := by unfold Move.speed tau; fun_prop
  have h0 : ContDiff ℝ 1 Move.gap := by unfold Move.gap; fun_prop
  have h1 : ContDiff ℝ 1 Move.det := by unfold Move.det Move.gap; fun_prop
  have hv : ContDiffAt ℝ 1 v l :=
    ((ha.mul (h0.contDiffAt.comp l ha)).mul hs).div (h1.contDiffAt.comp l ha) hd
  exact hv.congr_of_eventuallyEq he

theorem a_smooth (ht : Good l) : ContDiffAt ℝ 2 a l := by
  obtain ⟨L,R,hx,ho⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht.eventually
  have h : ContDiffOn ℝ (1+1) a (Ioo L R) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun _ ht => (ho ht).a_der.differentiableWithinAt,by simp,
      fun _ ht => (a1_der (ho ht)).contDiffWithinAt⟩
  exact h.contDiffAt (isOpen_Ioo.mem_nhds hx)

theorem U_pos (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < U l s :=
  (mul_pos (by norm_num) (t_pos hs)).trans_le (ht.U_lower (Ioo_subset_Icc_self hs))

theorem terms (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 2 (uncurry uTerm) (l,s) ∧ ContDiffAt ℝ 2 (uncurry wTerm) (l,s) := by
  have h := Ioo_subset_Icc_self hs
  have hn := (ht.z_pos h).ne'
  have hb := (b_pos_of_scale ht.scale).ne'
  have hj := (J_pos l s).ne'
  have hu := (Real.sqrt_pos.mp (U_pos ht hs)).ne'
  have hw := (Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) (ht.W_bounds h).1)).ne'
  have a0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => a p.1) (l,s) :=
    (a_smooth ht).comp (f:=Prod.fst) (l,s) contDiffAt_fst
  have b0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => b p.1) (l,s) := by unfold b tau; fun_prop
  have z0 : ContDiffAt ℝ 2 (uncurry z) (l,s) := by unfold uncurry z zz H; fun_prop
  have j0 : ContDiffAt ℝ 2 (uncurry J) (l,s) :=
    (contDiffAt_const.mul ((z0.log hn).sub (b0.log hb))).exp
  have k0 : ContDiffAt ℝ 2 (uncurry k) (l,s) := contDiffAt_fst.exp.div j0 hj
  have d0 : ContDiffAt ℝ 2 (uncurry D) (l,s) :=
    ((contDiffAt_const.mul (contDiffAt_const.sub z0)).sub contDiffAt_const).sub k0
  have u0 : ContDiffAt ℝ 2 (uncurry U) (l,s) := (d0.div_const _).sqrt hu
  have w0 : ContDiffAt ℝ 2 (uncurry W) (l,s) :=
    (((contDiffAt_const.add (contDiffAt_const.mul z0)).add k0).div_const _).sqrt hw
  have t0 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => t p.2) (l,s) := by unfold t; fun_prop
  have m0 : ContDiffAt ℝ 2 (uncurry weight) (l,s) :=
    (((contDiffAt_const.mul (b0.sub a0)).mul t0).mul j0).div (z0.pow 2) (pow_ne_zero _ hn)
  have h1 : ContDiff ℝ 2 Quartic77.Fixed.Dyadic.ChordForm.H₁ := by unfold Quartic77.Fixed.Dyadic.ChordForm.H₁ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop
  have h2 : ContDiff ℝ 2 Quartic77.Fixed.Dyadic.ChordForm.H₂ := by unfold Quartic77.Fixed.Dyadic.ChordForm.H₂ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop
  exact ⟨(m0.mul (h2.contDiffAt.comp _ z0)).mul u0,(m0.mul (h1.contDiffAt.comp _ z0)).mul w0⟩

end
end PK77.Arc

/-! # Radical estimates uniform up to both turns -/
namespace PK77.Arc
open Quartic77.Fixed Late77.ArcSize Set Filter
open Quartic77.Fixed.Dyadic.ChordForm (delta)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "I" => Icc (0:ℝ) 1

private lemma idelta : |delta⁻¹| ≤ 1 := by
  have h := delta_range.1
  have hp : 0 < delta := by linarith only [h]
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_one hp]
  linarith only [h]

private lemma wrad : |1-p| ≤ 3 :=
  (minus (show |(1:ℝ)| ≤ 1 by norm_num) p_size).trans (by norm_num)

private lemma djet (ht : Good l) (hs : s ∈ I) :
    Jet (fun v => D v s) l 30 (10^8*t s) (10^10) := by
  have hd := Dl_step ht hs
  have hu : Step (fun v => Dl v s) l (10^8*t s) (10^10) := ⟨Dl_bound ht hs,hd.der⟩
  exact ⟨(D_s ht hs).val,_,hu,ht.eventually.mono fun _ h => D_l h hs⟩

theorem Ujet (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => t s * U v s) l 1 (10^10) (10^23) := by
  have h := Ioo_subset_Icc_self hs
  have hw : Jet (fun v => D v s / delta) l 30 (10^8*t s) (10^10) := by
    simp only [div_eq_mul_inv]
    exact ((djet ht h).mul (Jet.const idelta)).mono (by norm_num) (by simp) (by simp)
  exact weighted_root hw (t_pos hs) ((t_bound s).trans (by norm_num)) (ht.U_lower h) (ht.U_upper h)

theorem U_ll (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    |t s*Cap75.d1 (Cap75.d1 U) l s| ≤ 10^23 := by
  have h := (Ujet ht hs).second
  have he : deriv (fun v => t s*U v s) = fun v => t s*deriv (fun z => U z s) v := by
    funext v
    exact deriv_const_mul_field _
  rw [he,deriv_const_mul_field] at h
  exact h

theorem Wjet (ht : Good l) (hs : s ∈ I) :
    Jet (fun v => W v s) l 1 (10^10) (10^23) := by
  have hu := ((Jet.const wrad).add ((zjet ht hs).scale p_size)).add (kjet ht hs)
  have hv : Jet (fun v => (1-p+p*z v s+k v s)/delta) l 7 (10^8*1) (10^10) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  have h := weighted_root hv (by norm_num) le_rfl
    (le_trans (by norm_num) (ht.W_bounds hs).1) (ht.W_bounds hs).2
  simpa only [one_mul,W] using h

theorem U_s (ht : Good l) (i : Bool) : Step (U l) (y i l) 1 (10^10) := by
  have h := ht.y_mem i
  have hs := ht.y_size i
  have hy : 1/10^6 ≤ U l (y i l) := by
    have hp := ht.U_lower h
    unfold t at hp
    nlinarith only [hp,hs.1,hs.2]
  have hh : Step (fun v => D l v/delta) (y i l) 30 (10^4) := by
    simp only [div_eq_mul_inv]
    exact ((D_s ht h).mul (Step.const idelta)).mono (by norm_num) (by norm_num)
  exact root_step hh hy (ht.U_upper h)

theorem W_s (ht : Good l) (hs : s ∈ I) : Step (W l) s 1 (10^10) := by
  have hu := ((Step.const wrad).add ((z_s ht hs).scale p_size)).add (k_s ht hs)
  have hv : Step (fun v => (1-p+p*z l v+k l v)/delta) s 7 (10^4) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Step.const idelta)).mono (by norm_num) (by norm_num)
  exact root_step hv ((show (1:ℝ)/10^6 ≤ 1/10 by norm_num).trans (ht.W_bounds hs).1) (ht.W_bounds hs).2

end
end PK77.Arc

/-! # Bounds on the two terms of the peak density -/
namespace PK77.Arc
open Quartic77.Fixed Late77.ArcSize Set Function
open Quartic77.Fixed.Dyadic.ChordForm (H₁ H₂)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}

def part (l s : ℝ) := wTerm l s - uTerm l s
private def common (l s : ℝ) := 6*(b l-a l)*J l s/(z l s)^2

private lemma Hjet {a b c : ℝ} (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Jet (fun u => Quartic77.Fixed.Dyadic.ChordForm.H a b c (z u s)) l (6*10^4) (2*10^5) (10^8) := by
  have hz := zjet ht hs
  have h := ((Jet.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add (hz.sq.scale (prod m2 hc))
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

private lemma common_jet (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1) :
    Jet (fun v => common v s) l 50 (10^6) (10^11) := by
  have h := (((bjet ht).sub (ajet ht)).scale (show |(6:ℝ)| ≤ 6 by norm_num)).mul (Jjet ht hs)
  have hk := ((zjet ht hs).inv (ht.z_pos hs).ne' (iz_abs ht hs)).sq
  unfold common
  simp only [div_eq_mul_inv,← inv_pow]
  exact (h.mul hk).mono (by norm_num) (by norm_num) (by norm_num)

theorem uj (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => uTerm v s) l (3*10^6) (10^17) (10^30) := by
  have he : (fun v => uTerm v s) = (fun v => common v s*H₂ (z v s)*(t s*U v s)) := by
    funext v
    unfold uTerm weight common
    ring
  have h := Ioo_subset_Icc_self hs
  rw [he]
  exact (((common_jet ht h).mul (Hjet ht h a3_size a4_size a5_size)).mul (Ujet ht hs)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem wj (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => wTerm v s) l (3*10^6) (10^17) (10^30) := by
  have he : (fun v => wTerm v s) = (fun v => common v s*H₁ (z v s)*(t s*W v s)) := by
    funext v
    unfold wTerm weight common
    ring
  have h := Ioo_subset_Icc_self hs
  rw [he]
  have hw := (Wjet ht h).scale (t_abs h)
  exact (((common_jet ht h).mul (Hjet ht h a0_size a1_size a2_size)).mul hw).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem sym_jet (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => density true v s) l (10^7) (10^18) (10^31) :=
  ((uj ht hs).scale (show |(2:ℝ)| ≤ 2 by norm_num)).mono (by norm_num) (by norm_num) (by norm_num)

theorem part_jet (ht : Good l) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun v => part v s) l (10^7) (10^18) (10^31) :=
  ((wj ht hs).sub (uj ht hs)).mono (by norm_num) (by norm_num) (by norm_num)

private lemma Hstep {a b c : ℝ} (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Step (fun v => Quartic77.Fixed.Dyadic.ChordForm.H a b c (z l v)) s (6*10^4) (6*10^4) := by
  have hz := z_s ht hs
  have h := ((Step.const (prod m1 ha)).add (hz.scale (prod m_size hb))).add (hz.sq.scale (prod m2 hc))
  exact h.mono (by norm_num) (by norm_num)

private lemma weight_s (ht : Good l) (hs : s ∈ Icc (0:ℝ) 1) : Step (weight l) s 50 (10^6) := by
  have h := ((t_s hs).scale (prod (show |(6:ℝ)| ≤ 6 by norm_num) (span_size ht))).mul (J_s ht hs)
  have hk := ((z_s ht hs).inv (ht.z_pos hs).ne' (iz_abs ht hs)).sq
  unfold weight
  simp only [div_eq_mul_inv,← inv_pow]
  exact (h.mul hk).mono (by norm_num) (by norm_num)

theorem part_tip (ht : Good l) (i : Bool) : |Cap75.d2 part l (y i l)| ≤ 10^17 := by
  have hs := ht.y_mem i
  have h := weight_s ht hs
  have hw := (h.mul (Hstep ht hs a0_size a1_size a2_size)).mul (W_s ht hs)
  have hu := (h.mul (Hstep ht hs a3_size a4_size a5_size)).mul (U_s ht i)
  exact (hw.sub hu).first.trans (by norm_num)

end
end PK77.Arc

/-! # Differentiation on the open interval between the turns

The two boundary points have measure zero. Interior smoothness and
constant majorants therefore suffice for differentiation twice.
-/
namespace PK77.Arc
open Function Filter Set MeasureTheory
open scoped Topology
open Cap75 (d1)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ}
local notation "I" => Ioo (0:ℝ) 1

def fixed (f : ℝ → ℝ → ℝ) (l : ℝ) := ∫ s in (0:ℝ)..1, f l s

private lemma open_integral (f : ℝ → ℝ → ℝ) :
    fixed f = fun x => ∫ s in I, f x s := by
  funext x
  rw [fixed,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

private lemma measurable (h : ∀ s ∈ I, ContinuousAt (uncurry f) (l,s)) :
    AEStronglyMeasurable (f l) (volume.restrict I) := by
  have hc : ContinuousOn (f l) I := by
    intro s hs
    exact ((h s hs).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

private lemma partial_cont (h : ContDiffAt ℝ 1 (uncurry f) (l,s)) :
    ContinuousAt (uncurry (d1 f)) (l,s) := by
  have hd : ContinuousAt (fun p => fderiv ℝ (uncurry f) p (1,0)) (l,s) :=
    (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp
  exact Cap75.d1_eq hp.differentiableAt_one

theorem fixed_der (ht : Good l)
    (hf : ∀ x, Good x → ∀ s ∈ I, ContDiffAt ℝ 1 (uncurry f) (x,s))
    (h0 : ∀ s ∈ I, |f l s| ≤ C)
    (h1 : ∀ x, Good x → ∀ s ∈ I, |d1 f x s| ≤ C) :
    HasDerivAt (fixed f) (fixed (d1 f) l) l := by
  have hm x (h : Good x) := measurable (fun s hs => (hf x h s hs).continuousAt)
  have hm' := measurable (fun s hs => partial_cont (hf l ht s hs))
  have ha : ∀ᵐ s ∂(volume.restrict I), s ∈ I := ae_restrict_mem measurableSet_Ioo
  have hc : Integrable (fun _ : ℝ => C) (volume.restrict I) := integrableOn_const (by simp)
  have hi := hc.mono' (hm l ht) (ha.mono (fun s hs => h0 s hs))
  have hb : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ {x | Good x}, ‖d1 f x s‖ ≤ C :=
    ha.mono fun s hs x hx => h1 x hx s hs
  have hd : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ {x | Good x},
      HasDerivAt (fun z => f z s) (d1 f x s) x :=
    ha.mono fun s hs x hx => Cap75.d1_has (hf x hx s hs).differentiableAt_one
  rw [open_integral,open_integral]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:={x | Good x}) ht.eventually (ht.eventually.mono hm) hi hm' hb hc hd).2

theorem fixed_bound (h : ∀ s ∈ I, |f l s| ≤ C) : |fixed f l| ≤ C := by
  rw [open_integral]
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=I) (f:=f l)
    (by simp) (fun s hs => h s hs)
  simpa [measureReal_def] using hb

end
end PK77.Arc

/-! # Two height derivatives of the full and cut peak integrals -/
namespace PK77
open Quartic77.Fixed Function Filter Set MeasureTheory
open scoped Topology
open Cap75 (d1 d2)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ}
local notation "I" => Ioo (0:ℝ) 1

namespace Arc
open Late77.ArcSize

private lemma sym_smooth (ht : Good l) (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry (density true)) (l,s) :=
  contDiffAt_const.mul (terms ht hs).1

private lemma part_smooth (ht : Good l) (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry part) (l,s) :=
  (terms ht hs).2.sub (terms ht hs).1

theorem whole_first (ht : Good l) : HasDerivAt whole (fixed (d1 (density true)) l) l := by
  refine fixed_der (C:=10^18) ht (fun _ h _ hs => (sym_smooth h hs).of_le (by norm_num))
    (fun _ hs => (sym_jet ht hs).val.trans (by norm_num)) ?_
  exact fun _ h _ hs => (sym_jet h hs).step.first

theorem whole_second (ht : Good l) :
    HasDerivAt (deriv whole) (fixed (d1 (d1 (density true))) l) l := by
  have he : deriv whole =ᶠ[𝓝 l] fixed (d1 (density true)) :=
    ht.eventually.mono (fun _ hx => (whole_first hx).deriv)
  refine (fixed_der (C:=10^31) ht (fun _ h _ hs => Cap75.d1_smooth (sym_smooth h hs))
    (fun _ hs => (sym_jet ht hs).step.first.trans (by norm_num))
    (fun _ h _ hs => (sym_jet h hs).second)).congr_of_eventuallyEq he

theorem whole_bound (ht : Good l) : |deriv (deriv whole) l| ≤ 10^31 := by
  rw [(whole_second ht).deriv]
  exact fixed_bound (fun _ hs => (sym_jet ht hs).second)

private lemma tip (ht : Good l) (i : Bool) : ContDiffAt ℝ 1 (y i) l :=
  LateChord.Leibniz.smooth_of_twice (ht.eventually.mono (fun _ hx => ⟨hx.y_der i,hx.y_der2 i⟩))

private lemma patch_mem (ht : Good l) (hs : s ∈ Icc (y true l) (y false l)) : s ∈ I :=
  ⟨by linarith only [hs.1,ht.lower],by linarith only [hs.2,ht.upper]⟩

private lemma regular (ht : Good l) : LateChord.Leibniz.Regular (y true) (y false) part l :=
  ⟨tip ht true,tip ht false,ht.order.le,fun _ hs => (part_smooth ht (patch_mem ht hs)).of_le (by norm_num)⟩

private lemma regular' (ht : Good l) : LateChord.Leibniz.Regular (y true) (y false) (d1 part) l :=
  ⟨tip ht true,tip ht false,ht.order.le,fun _ hs => Cap75.d1_smooth (part_smooth ht (patch_mem ht hs))⟩

theorem patch_der (ht : Good l) : DifferentiableAt ℝ patch l :=
  (LateChord.Leibniz.hasDerivAt (ht.eventually.mono fun _ hx => regular hx)).differentiableAt

theorem patch_second (ht : Good l) :
    HasDerivAt (deriv patch) (LateChord.Leibniz.boundary (y false) part l -
      LateChord.Leibniz.boundary (y true) part l +
      LateChord.Leibniz.integral (y true) (y false) (d1 (d1 part)) l) l :=
  LateChord.Leibniz.second (ht.eventually.mono fun _ hx => regular hx)
    (ht.eventually.mono fun _ hx => regular' hx) (ht.y_der2 true) (ht.y_der2 false)

private lemma boundary (ht : Good l) (i : Bool) : |LateChord.Leibniz.boundary (y i) part l| ≤ 10^32 := by
  have hs : y i l ∈ I :=
    ⟨lt_trans (by norm_num) (ht.y_size i).1,lt_trans (ht.y_size i).2 (by norm_num)⟩
  have h := part_jet ht hs
  have hv := ht.y_bound i
  have h1 := prod (ht.y2_bound i) h.val
  have h2 := prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) hv) h.step.first
  have h3 := prod (prod hv hv) (part_tip ht i)
  unfold LateChord.Leibniz.boundary
  rw [pow_two]
  exact (plus (plus h1 h2) h3).trans (by norm_num)

private lemma interior (ht : Good l) :
    |LateChord.Leibniz.integral (y true) (y false) (d1 (d1 part)) l| ≤ 10^31 := by
  have hl : |y false l - y true l| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.order.le)]
    linarith only [ht.lower,ht.upper]
  have hs : uIoc (y true l) (y false l) ⊆ Icc (y true l) (y false l) := by
    rw [uIoc_of_le ht.order.le]
    exact Ioc_subset_Icc_self
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := d1 (d1 part) l)
    (fun _ hz => (part_jet ht (patch_mem ht (hs hz))).second)).trans
      (mul_le_of_le_one_right (by positivity) hl)

theorem patch_bound (ht : Good l) : |deriv (deriv patch) l| ≤ 10^33 := by
  rw [(patch_second ht).deriv]
  exact (plus (minus (boundary ht false) (boundary ht true)) (interior ht)).trans (by norm_num)

end Arc
namespace Good

theorem arc_der (ht : Good l) (full : Bool) : DifferentiableAt ℝ (arc full) l := by
  cases full
  · exact (Arc.whole_first ht).differentiableAt.add (Arc.patch_der ht)
  · exact (Arc.whole_first ht).differentiableAt.neg

private lemma arc_second (ht : Good l) (full : Bool) :
    HasDerivAt (deriv (arc full)) (if full then -deriv (deriv whole) l else
      deriv (deriv whole) l + deriv (deriv patch) l) l := by
  have h := (Arc.whole_second ht).differentiableAt.hasDerivAt
  cases full
  · have he : deriv (arc false) =ᶠ[𝓝 l] deriv whole + deriv patch :=
      ht.eventually.mono fun _ hx => deriv_add (Arc.whole_first hx).differentiableAt (Arc.patch_der hx)
    exact (h.add (Arc.patch_second ht).differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  · have he : deriv (arc true) = -(deriv whole) := deriv.neg'
    rw [he]
    exact h.neg

theorem arc_der2 (ht : Good l) (full : Bool) : DifferentiableAt ℝ (deriv (arc full)) l :=
  (ht.arc_second full).differentiableAt

theorem arc_bound (ht : Good l) (full : Bool) : |deriv (deriv (arc full)) l| ≤ 10^34 := by
  rw [(ht.arc_second full).deriv]
  cases full
  · exact (Late77.ArcSize.plus (Arc.whole_bound ht) (Arc.patch_bound ht)).trans (by norm_num)
  · rw [if_pos rfl,abs_neg]
    exact (Arc.whole_bound ht).trans (by norm_num)

end Good
end
end PK77
