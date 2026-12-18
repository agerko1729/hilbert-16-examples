import Quartic77.Exterior.PKCore

/- Adapted from Quartic75.Exterior.PKContact. -/

namespace Late77.Wall
open Quartic77.Fixed.Dyadic
set_option autoImplicit false
noncomputable section

theorem qd2 (t : ℝ) : HasDerivAt Q' (-2) t := hasDerivAt_const_mul (-2:ℝ)
theorem kd2 (t : ℝ) : HasDerivAt K' (-2*Contact.a) t :=
  (((hasDerivAt_const_mul Contact.a (x:=t)).const_sub Contact.b).const_mul 2).congr_deriv (by ring)
variable {x y a b : ℝ}
theorem bm (h : |x| ≤ a) (g : |y| ≤ b) : |x*y| ≤ a*b := Cap77.Geom.prod h g
theorem ba (h : |x| ≤ a) (g : |y| ≤ b) : |x+y| ≤ a+b := Cap77.Geom.plus h g
theorem bs (h : |x| ≤ a) (g : |y| ≤ b) : |x-y| ≤ a+b := Cap77.Geom.minus h g

end
end Late77.Wall

/-! # The peak parameter domain is open -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}

namespace Move

private theorem unique {i : Bool} {v : ℝ} (ha : a l < b l) (hv : v ∈ Icc (0:ℝ) 1)
    (he : z l v = Q (x i l)) : y i l = v := by
  have hy : y i l ∈ Icc (0:ℝ) 1 ∧ z l (y i l) = Q (x i l) :=
    Classical.epsilon_spec (p:=fun s => s ∈ Icc (0:ℝ) 1 ∧ z l s = Q (x i l)) ⟨v,hv,he⟩
  exact (zz_anti ha).injOn hy.1 hv (hy.2.trans he.symm)

theorem ordinates (ht : Good l) (i : Bool) :
    DifferentiableAt ℝ (y i) l ∧ (∀ᶠ u in 𝓝 l, z u (y i u) = Q (x i u)) := by
  let r := fun u => (b u-Q (x i u))/(b u-a u)
  have ha := ht.a_der
  have hb := (b_der l).differentiableAt
  have hq := (Late77.Wall.qd (x i l)).differentiableAt.comp l (ht.x_der i)
  have hp := (sub_pos.mpr ht.turns.order).ne'
  have hd : DifferentiableAt ℝ r l := (hb.sub hq).div (hb.sub ha) hp
  have he : H (y i l) = r l := by
    apply (eq_div_iff hp).mpr
    have ee := ht.marks i
    unfold z zz at ee
    linarith only [ee]
  have hs : y i l ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith only [(ht.y_size i).1],by linarith only [(ht.y_size i).2]⟩
  have hn : deriv H (y i l) ≠ 0 := by rw [(H_der _).deriv]; exact (mul_pos (by norm_num) (t_pos hs)).ne'
  obtain ⟨g,hg,dg,pg⟩ := inverse (by unfold H; fun_prop) hn hd he
  rw [← hg] at hs
  have hc : ∀ᶠ u in 𝓝 l, y i u = g u ∧ z u (y i u) = Q (x i u) := by
    filter_upwards [pg,dg.continuousAt.eventually (isOpen_Ioo.mem_nhds hs),
      ha.continuousAt.eventually_lt hb.continuousAt ht.turns.order] with u h1 h2 h3
    have h4 : z u (g u) = Q (x i u) := by
      have hx := (eq_div_iff (sub_pos.mpr h3).ne').mp h1
      unfold z zz
      linarith only [hx]
    have h5 := unique h3 (Ioo_subset_Icc_self h2) h4
    exact ⟨h5,by rwa [h5]⟩
  exact ⟨dg.congr_of_eventuallyEq (hc.mono fun _ hz => hz.1),hc.mono fun _ hz => hz.2⟩

theorem den_diff (u : ℝ) : DifferentiableAt ℝ den u := by
  open Late77.Wall in
  exact ((qd u).differentiableAt.mul (kd2 u).differentiableAt).add
    (((kd u).differentiableAt.const_mul Chart.m).mul (qd2 u).differentiableAt)

end Move

theorem Good.y_der (ht : Good l) (i : Bool) : DifferentiableAt ℝ (y i) l := (Move.ordinates ht i).1

theorem Good.eventually (ht : Good l) : ∀ᶠ u in 𝓝 l, Good u := by
  have h1 := ht.a_der.continuousAt
  have h2 := (b_der l).continuousAt
  have h3 := (Move.gap_der (a l)).continuousAt.comp h1
  have h4 : ContinuousAt tau l := Real.continuous_exp.continuousAt
  have cx (i : Bool) := (ht.x_der i).continuousAt
  have cd (i : Bool) := (Move.den_diff (x i l)).continuousAt.comp (cx i)
  have cy (i : Bool) := (ht.y_der i).continuousAt
  filter_upwards [(Move.turn ht).2,(Move.both ht).2,h4.eventually (gt_mem_nhds ht.scale),
    h2.eventually (Ioo_mem_nhds ht.turn.1 ht.turn.2),h1.eventually (Ioo_mem_nhds ht.low.1 ht.low.2),
    h3.eventually (Ioo_mem_nhds ht.kleft.1 ht.kleft.2),
    (cx false).eventually (Ioo_mem_nhds ht.left.1 ht.left.2),
    (cx true).eventually (Ioo_mem_nhds ht.right.1 ht.right.2),
    (cd false).eventually (gt_mem_nhds ht.dl),(cd true).eventually (lt_mem_nhds ht.dr),
    (cy true).eventually (lt_mem_nhds ht.lower),(cy true).eventually_lt (cy false) ht.order,
    (cy false).eventually (gt_mem_nhds ht.upper),(Move.ordinates ht false).2,
    (Move.ordinates ht true).2] with u hu hc hh hb ha hk hl hr hd he hs ht' hv h0 h5
  exact ⟨hu,hc,hh,hb,ha,hk,hl,hr,hd,he,hs,ht',hv,fun i => by cases i <;> assumption⟩

end
end PK77

/-! # Velocity and acceleration estimates for implicit contacts -/
namespace PK77.Move
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Filter
open scoped Topology
open Late77.Wall (bm ba bs)
set_option autoImplicit false
variable {l : ℝ}
local notation "m" => Chart.m
theorem qpos : 0 < q := Peak77.Coords.q_pos
theorem qmax : q ≤ 13 := by
  change (Data.q:ℝ) ≤ 13
  linarith only [Chart.q_bounds.2]

def speed (l : ℝ) := 1-m*tau l/(q*b l)
theorem F_rate (ht : Good l) : HasDerivAt F (speed l/m) l := by
  apply (F_der (b_pos_of_scale ht.scale)).congr_deriv
  unfold speed
  field_simp [Chart.m_pos.ne']

theorem speed_range (ht : Good l) : 0 < speed l ∧ speed l ≤ 1 := by
  have hp := (rate_bounds ht.scale).1
  have hr := (F_der (b_pos_of_scale ht.scale)).unique (F_rate ht)
  have ha := (lt_div_iff₀ Chart.m_pos).mp (show 0 < speed l/m by linarith only [hp,hr])
  have hb := mul_pos qpos (b_pos_of_scale ht.scale)
  exact ⟨by linarith only [ha],sub_le_self 1 (div_nonneg (mul_nonneg Chart.m_pos.le (tau_pos l).le) hb.le)⟩

theorem speed_der (ht : Good l) : HasDerivAt speed ((speed l-1)*(1+tau l/(q*b l))) l := by
  have hb := b_pos_of_scale ht.scale
  have he : HasDerivAt tau (tau l) l := Real.hasDerivAt_exp l
  apply ((((he.const_mul m).div ((b_der l).const_mul q) (mul_pos qpos hb).ne').const_sub 1)).congr_deriv
  unfold speed
  field_simp [qpos.ne',hb.ne']
  ring

theorem speed_bound (ht : Good l) : |deriv speed l| ≤ 2 := by
  have hs := speed_range ht
  have ha : |speed l-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hp := mul_pos qpos (b_pos_of_scale ht.scale)
  have hq : 10 < q := by change 10 < (Data.q:ℝ); linarith only [Chart.q_bounds.1]
  have hi := div_pos (tau_pos l) hp
  have hj : tau l/(q*b l) ≤ 1 := (div_le_one hp).mpr (by linarith only [hq,ht.scale,qb l])
  have hb : |1+tau l/(q*b l)| ≤ 2 := abs_le.mpr ⟨by linarith only [hi],by linarith only [hj]⟩
  rw [(speed_der ht).deriv]
  exact (bm ha hb).trans (by norm_num)

structure Branch (v f g D : ℝ → ℝ) (l : ℝ) : Prop where
  dv : DifferentiableAt ℝ v l
  df : DifferentiableAt ℝ f (v l)
  dg : DifferentiableAt ℝ g (v l)
  dd : DifferentiableAt ℝ D (v l)
  ne : D (v l) ≠ 0
  fv : |f (v l)| ≤ 1
  gv : |g (v l)| ≤ 2
  fp : |deriv f (v l)| ≤ 1
  gp : |deriv g (v l)| ≤ 13
  dp : |deriv D (v l)| ≤ 40000
  eqn : deriv v l * D (v l) = f (v l)*g (v l)*speed l

namespace Branch
variable {v f g D : ℝ → ℝ}
variable (h : ∀ {t}, Good t → Branch v f g D t) (ht : Good l)
include h ht

theorem first : |deriv v l| * |D (v l)| ≤ |g (v l)| := by
  have hh := h ht
  rw [← abs_mul,hh.eqn]
  have hs := speed_range ht
  exact (bm (bm hh.fv (le_refl _)) ((abs_of_pos hs.1).le.trans hs.2)).trans (by simp)

theorem diff : DifferentiableAt ℝ (deriv v) l := by
  have w := h ht
  have hf := w.df.comp l w.dv
  have hg := w.dg.comp l w.dv
  have hd := w.dd.comp l w.dv
  have he := ((hf.mul hg).mul (speed_der ht).differentiableAt).div hd w.ne
  apply he.congr_of_eventuallyEq
  filter_upwards [ht.eventually] with s hs
  exact (eq_div_iff (h hs).ne).mpr (h hs).eqn

theorem second : |deriv (deriv v) l| * |D (v l)| ≤
    15*|deriv v l| + 2*|g (v l)| + 40000*|deriv v l|^2 := by
  have w := h ht
  have hv := w.dv.hasDerivAt
  have hf := w.df.hasDerivAt.comp l hv
  have hg := w.dg.hasDerivAt.comp l hv
  have hd := w.dd.hasDerivAt.comp l hv
  have he : (fun t => deriv v t * D (v t)) =ᶠ[𝓝 l] (fun t => f (v t)*g (v t)*speed t) :=
    ht.eventually.mono fun _ hs => (h hs).eqn
  have hx := (diff h ht).hasDerivAt.mul hd
  have hy := (hf.mul hg).mul (speed_der ht).differentiableAt.hasDerivAt
  have hz := hx.unique (hy.congr_of_eventuallyEq he)
  dsimp only [Pi.mul_apply,Function.comp_apply] at hz
  have hk : deriv (deriv v) l * D (v l) =
    (deriv f (v l)*g (v l) + f (v l)*deriv g (v l))*speed l*deriv v l +
    f (v l)*g (v l)*deriv speed l - deriv D (v l)*deriv v l*deriv v l := by linarith only [hz]
  have hs := speed_range ht
  have vv := le_refl |deriv v l|
  have h1 := ba (bm w.fp w.gv) (bm w.fv w.gp)
  have h2 := bm (bm h1 ((abs_of_pos hs.1).le.trans hs.2)) vv
  have h3 := bm (bm w.fv (le_refl |g (v l)|)) (speed_bound ht)
  have h4 := bm (bm w.dp vv) vv
  rw [← abs_mul,hk]
  exact (bs (ba h2 h3) h4).trans (le_of_eq (by ring))

end Branch
end
end PK77.Move

/-! # The smaller turn remains regular -/
namespace PK77
noncomputable section
open Quartic77.Fixed Filter
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}

namespace Move
local notation "m" => Chart.m

private theorem det_der (u : ℝ) : HasDerivAt det (-(m+1)*q) u := by
  apply (((gap_der u).const_mul m).sub ((hasDerivAt_id' u).const_mul q)).congr_deriv
  ring

theorem a_branch (ht : Good l) : Branch a id gap det l := by
  have hu := ht.turns.pos
  have hv := gap_pos ht
  have hd := det_pos ht
  refine ⟨ht.a_der,differentiableAt_id,(gap_der _).differentiableAt,(det_der _).differentiableAt,
    (lt_of_lt_of_le (by norm_num) hd).ne',?_,?_,?_,?_,?_,?_⟩
  · rw [id_eq,abs_of_pos hu]
    linarith only [ht.low.2]
  · rw [abs_of_pos hv]
    exact ht.kleft.2.le.trans (by norm_num)
  · simp
  · rw [(gap_der _).deriv,abs_neg,abs_of_pos qpos]; exact qmax
  · rw [(det_der _).deriv,abs_mul,abs_neg,abs_of_pos qpos,
      abs_of_pos (show 0 < m+1 by linarith only [Chart.m_pos])]
    nlinarith only [mul_le_mul (show m+1 ≤ 2791 by linarith only [Chart.m_bounds.2])
      qmax qpos.le (by norm_num)]
  · have he : (fun z => base (a z)) =ᶠ[𝓝 l] F :=
      ht.eventually.mono fun _ hz => base_eq hz
    have hc := ((base_der hu hv).comp l ht.a_der.hasDerivAt).unique ((F_rate ht).congr_of_eventuallyEq he)
    field_simp [Chart.m_pos.ne',hv.ne',hu.ne'] at hc
    rw [id_eq]
    linarith only [hc]

end Move

theorem Good.a_der2 (ht : Good l) : DifferentiableAt ℝ (deriv a) l :=
  Move.Branch.diff (fun h => Move.a_branch h) ht

theorem Good.a_small (ht : Good l) : |deriv a l| ≤ 1/4 := by
  have hh := Move.Branch.first (fun h => Move.a_branch h) ht
  have hp := (Move.det_pos ht).trans (le_abs_self _)
  linarith only [hh,mul_le_mul_of_nonneg_left hp (abs_nonneg (deriv a l)),(Move.a_branch ht).gv]

theorem Good.a_bound (ht : Good l) : |deriv a l| ≤ 1 := ht.a_small.trans (by norm_num)

theorem Good.a2_bound (ht : Good l) : |deriv (deriv a) l| ≤ 1000 := by
  have hh := Move.Branch.second (fun h => Move.a_branch h) ht
  have hp := (Move.det_pos ht).trans (le_abs_self _)
  have hu := mul_le_mul_of_nonneg_left hp (abs_nonneg (deriv (deriv a) l))
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht.a_small 2
  linarith only [hh,hu,hv,(Move.a_branch ht).gv,ht.a_small]

end
end PK77

/-! # Estimates retaining the conic factor at each wall contact -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Filter
open scoped Topology
open Late77 (Q' K')
open Late77.Wall (bm ba qd kd qd2 kd2)
set_option autoImplicit false
variable {l : ℝ}

namespace Move
local notation "m" => Chart.m

theorem x_size (ht : Good l) (i : Bool) : |x i l| ≤ 1/2 := by
  cases i
  · exact abs_le.mpr ⟨by linarith only [ht.left.1],by linarith only [ht.left.2]⟩
  · exact abs_le.mpr ⟨by linarith only [ht.right.1],by linarith only [ht.right.2]⟩

theorem q_size (ht : Good l) (i : Bool) : |Q (x i l)| ≤ 1 := by
  rw [abs_of_pos (ht.wall_data i).1,← ht.marks i]
  linarith only [(ht.z_bounds (ht.y_mem i)).2]

theorem k_size (ht : Good l) (i : Bool) : |K (x i l)| ≤ 2 := by
  rw [abs_of_neg (ht.wall_data i).2.1,← ht.k_end i]
  linarith only [ht.k_bound (ht.y_mem i)]

theorem qp_size (ht : Good l) (i : Bool) : |Q' (x i l)| ≤ 1 := by
  unfold Q'
  exact (bm (show |(-2:ℝ)| ≤ 2 by norm_num) (x_size ht i)).trans (by norm_num)

theorem kp_size (ht : Good l) (i : Bool) : |K' (x i l)| ≤ 6 := by
  unfold K'
  have ha : |Contact.a| ≤ 3 := by rw [abs_of_pos Contact.a_pos]; linarith only [Low77.a_range.2]
  have hb : |Contact.b| ≤ 3/2 :=
    abs_le.mpr ⟨by linarith only [Low77.b_range.1],by linarith only [Low77.b_range.2]⟩
  exact (bm (show |(2:ℝ)| ≤ 2 by norm_num)
    (Late77.Wall.bs hb (bm ha (x_size ht i)))).trans (by norm_num)

private theorem dd (u : ℝ) : HasDerivAt den
    (Q' u*K' u+Q u*(-2*Contact.a) + m*(K' u*Q' u+K u*(-2))) u := by
  apply (((qd u).mul (kd2 u)).add (((kd u).const_mul m).mul (qd2 u))).congr_deriv
  change Q' u*K' u+Q u*(-2*Contact.a)+(m*K' u*Q' u+m*K u*(-2)) = _
  ring

theorem dp_size (ht : Good l) (i : Bool) : |deriv den (x i l)| ≤ 40000 := by
  have hk := kp_size ht i
  have hq := qp_size ht i
  have ha : |Contact.a| ≤ 3 := by rw [abs_of_pos Contact.a_pos]; linarith only [Low77.a_range.2]
  have hs : |(-2:ℝ)| ≤ 2 := by norm_num
  have hm : |m| ≤ 2790 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
  rw [(dd _).deriv]
  exact (ba (ba (bm hq hk) (bm (q_size ht i) (bm hs ha)))
    (bm hm (ba (bm hk hq) (bm (k_size ht i) hs)))).trans (by norm_num)

theorem x_branch (ht : Good l) (i : Bool) : Branch (x i) Q K den l := by
  have hu := (ht.wall_data i).1
  have hv := (ht.wall_data i).2.1
  have hq : HasDerivAt Q (Q' (x i l)) (x i l) := qd _
  have hk : HasDerivAt K (K' (x i l)) (x i l) := kd _
  refine ⟨ht.x_der i,hq.differentiableAt,hk.differentiableAt,den_diff _,ht.den_ne i,
    q_size ht i,k_size ht i,?_,?_,dp_size ht i,?_⟩
  · rw [hq.deriv]; exact qp_size ht i
  · rw [hk.deriv]; exact (kp_size ht i).trans (by norm_num)
  · have he : (fun z => Contact.height (x i z)) =ᶠ[𝓝 l] F :=
      ht.eventually.mono fun _ hz => (hz.wall_data i).2.2
    have hc := ((wall_der hu hv).comp l (ht.x_der i).hasDerivAt).unique ((F_rate ht).congr_of_eventuallyEq he)
    field_simp [Chart.m_pos.ne',hv.ne,hu.ne'] at hc
    linarith only [hc]

end Move

theorem Good.x_der2 (ht : Good l) (i : Bool) : DifferentiableAt ℝ (deriv (x i)) l :=
  Move.Branch.diff (fun h => Move.x_branch h i) ht

private theorem xnorm (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 10*|K (x i l)| := by
  have hh := Move.Branch.first (fun h => Move.x_branch h i) ht
  linarith only [hh,mul_le_mul_of_nonneg_left (ht.den_size i) (abs_nonneg (deriv (x i) l))]

theorem Good.xK_bound (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 20*(-K (x i l)) := by
  have h := xnorm ht i
  rw [abs_of_neg (ht.wall_data i).2.1] at h
  linarith only [h,(ht.wall_data i).2.1]

theorem Good.x_bound (ht : Good l) (i : Bool) : |deriv (x i) l| ≤ 100 := by
  linarith only [xnorm ht i,Move.k_size ht i]

private theorem x2norm (ht : Good l) (i : Bool) :
    |deriv (deriv (x i)) l| ≤ 10^9*|K (x i l)| := by
  have hh := Move.Branch.second (fun h => Move.x_branch h i) ht
  have hu := mul_le_mul_of_nonneg_left (ht.den_size i) (abs_nonneg (deriv (deriv (x i)) l))
  have hv := mul_le_mul_of_nonneg_left (ht.x_bound i) (abs_nonneg (deriv (x i) l))
  linarith only [hh,hu,hv,xnorm ht i,abs_nonneg (K (x i l))]

theorem Good.x2K_bound (ht : Good l) (i : Bool) :
    |deriv (deriv (x i)) l| ≤ 10^10*(-K (x i l)) := by
  have h := x2norm ht i
  rw [abs_of_neg (ht.wall_data i).2.1] at h
  linarith only [h,(ht.wall_data i).2.1]

theorem Good.x2_bound (ht : Good l) (i : Bool) : |deriv (deriv (x i)) l| ≤ 10^10 := by
  linarith only [x2norm ht i,Move.k_size ht i]

end
end PK77

/-! # Tangents in the cubic coordinate -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Filter
open scoped Topology
open Late77 (Q')
open Late77.Wall (bm bs qd qd2)
set_option autoImplicit false
variable {l : ℝ}

namespace Move

def bp (l : ℝ) := -tau l/q
def hp (u : ℝ) := 6*t u
def dyDen (i : Bool) (l : ℝ) := (b l-a l)*hp (y i l)
def dyTop (i : Bool) (l : ℝ) :=
  bp l - (bp l-deriv a l)*H (y i l) - Q' (x i l)*deriv (x i) l

theorem bp_der (l : ℝ) : HasDerivAt bp (bp l) l := (Real.hasDerivAt_exp l).neg.div_const q

theorem hp_der (u : ℝ) : HasDerivAt hp (6*(1-2*u)) u := by
  apply (((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).const_mul 6).congr_deriv
  ring

theorem bp_size (ht : Good l) : |bp l| ≤ 1 := by
  have hh : 10 < q := by change 10 < (Data.q:ℝ); linarith only [Chart.q_bounds.1]
  rw [bp,abs_div,abs_neg,abs_of_pos (tau_pos l),abs_of_pos qpos,div_le_one qpos]
  linarith only [ht.scale,hh]

theorem h_size (ht : Good l) (i : Bool) : |H (y i l)| ≤ 1 := by
  have hh := H_mem (ht.y_mem i)
  rw [abs_of_nonneg hh.1]; exact hh.2

theorem hp_size (ht : Good l) (i : Bool) : |hp (y i l)| ≤ 2 := by
  unfold hp
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (t_nn (ht.y_mem i)))]
  linarith only [t_bound (y i l)]

theorem dy_pos (ht : Good l) (i : Bool) : 1/10000 ≤ dyDen i l := by
  have hs := ht.y_size i
  have hh : 15/100 ≤ hp (y i l) := by
    unfold hp t
    nlinarith only [hs.1,hs.2]
  have hl : 75/100000 ≤ b l-a l := by linarith only [ht.turn.1,ht.low.2]
  exact (show (1:ℝ)/10000 ≤ 75/100000*(15/100) by norm_num).trans
    (mul_le_mul hl hh (by norm_num) (sub_nonneg.mpr ht.turns.order.le))

theorem dy_eq (ht : Good l) (i : Bool) : deriv (y i) l * dyDen i l = dyTop i l := by
  have he : (fun u => b u-(b u-a u)*H (y i u)) =ᶠ[𝓝 l] (fun u => Q (x i u)) :=
    ht.eventually.mono fun _ hu => hu.marks i
  have hb := b_der l
  have hh := (H_der (y i l)).comp l (ht.y_der i).hasDerivAt
  have hq := (qd (x i l)).comp l (ht.x_der i).hasDerivAt
  have hv := (hb.sub ((hb.sub ht.a_der.hasDerivAt).mul hh)).unique (hq.congr_of_eventuallyEq he)
  dsimp only [Pi.sub_apply,Function.comp_apply] at hv
  unfold dyDen hp dyTop bp
  linarith only [hv]

theorem dy_ne (ht : Good l) (i : Bool) : dyDen i l ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) (dy_pos ht i)).ne'

theorem dy_small (ht : Good l) (i : Bool) : |deriv (y i) l| ≤ 2*10^6 := by
  have hb := bp_size ht
  have hh := bm (bs hb ht.a_bound) (h_size ht i)
  have hq := bm (qp_size ht i) (ht.x_bound i)
  have hv : |dyTop i l| ≤ 103 := (bs (bs hb hh) hq).trans (by norm_num)
  rw [← dy_eq ht i,abs_mul] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left ((dy_pos ht i).trans (le_abs_self _))
    (abs_nonneg (deriv (y i) l))]

end Move

theorem Good.y_bound (ht : Good l) (i : Bool) : |deriv (y i) l| ≤ 10^7 :=
  (Move.dy_small ht i).trans (by norm_num)

theorem Good.y_der2 (ht : Good l) (i : Bool) : DifferentiableAt ℝ (deriv (y i)) l := by
  have hb := (Move.bp_der l).differentiableAt
  have hp := (Move.hp_der (y i l)).differentiableAt.comp l (ht.y_der i)
  have hh := (H_der (y i l)).differentiableAt.comp l (ht.y_der i)
  have hq := (qd2 (x i l)).differentiableAt.comp l (ht.x_der i)
  have hd : DifferentiableAt ℝ (Move.dyDen i) l := ((b_der l).differentiableAt.sub ht.a_der).mul hp
  have hn : DifferentiableAt ℝ (Move.dyTop i) l := (hb.sub ((hb.sub ht.a_der2).mul hh)).sub (hq.mul (ht.x_der2 i))
  apply (hn.div hd (Move.dy_ne ht i)).congr_of_eventuallyEq
  exact ht.eventually.mono fun _ hs => (eq_div_iff (Move.dy_ne hs i)).mpr (Move.dy_eq hs i)

end
end PK77

/-! # Second derivatives of the moving integration limits -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Filter
open scoped Topology
open Late77 (Q')
open Late77.Wall (ba bm bs qd2)
set_option autoImplicit false
variable {l : ℝ}

namespace Move

private theorem den_est (ht : Good l) (i : Bool) :
    DifferentiableAt ℝ (dyDen i) l ∧ |deriv (dyDen i) l| ≤ 13*10^6 := by
  have hd : HasDerivAt (dyDen i)
      ((bp l-deriv a l)*hp (y i l) + (b l-a l)*(6*(1-2*y i l)*deriv (y i) l)) l :=
    ((b_der l).sub ht.a_der.hasDerivAt).mul ((hp_der (y i l)).comp l (ht.y_der i).hasDerivAt)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  have ha : |b l-a l| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr ht.turns.order)]
    linarith only [ht.turn.2,ht.low.1]
  have hh := ht.y_mem i
  have hb : |6*(1-2*y i l)| ≤ 6 :=
    abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
  have h1 := bm (bs (bp_size ht) ht.a_bound) (hp_size ht i)
  have h2 := bm ha (bm hb (dy_small ht i))
  exact (ba h1 h2).trans (by norm_num)

private theorem top_est (ht : Good l) (i : Bool) :
    DifferentiableAt ℝ (dyTop i) l ∧ |deriv (dyTop i) l| ≤ 2*10^10 := by
  have hb := bp_der l
  have hz := (H_der (y i l)).comp l (ht.y_der i).hasDerivAt
  have hq := (qd2 (x i l)).comp l (ht.x_der i).hasDerivAt
  have hd : HasDerivAt (dyTop i)
      (bp l - ((bp l-deriv (deriv a) l)*H (y i l) +
        (bp l-deriv a l)*(hp (y i l)*deriv (y i) l)) -
        (-2*deriv (x i) l*deriv (x i) l + Q' (x i l)*deriv (deriv (x i)) l)) l :=
    (hb.sub ((hb.sub ht.a_der2.hasDerivAt).mul hz)).sub (hq.mul (ht.x_der2 i).hasDerivAt)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  have hh := bp_size ht
  have h1 := bm (bs hh ht.a2_bound) (h_size ht i)
  have h2 := bm (bs hh ht.a_bound) (bm (hp_size ht i) (dy_small ht i))
  have h3 := bm (bm (show |(-2:ℝ)| ≤ 2 by norm_num) (ht.x_bound i)) (ht.x_bound i)
  have h4 := bm (qp_size ht i) (ht.x2_bound i)
  exact (bs (bs hh (ba h1 h2)) (ba h3 h4)).trans (by norm_num)

end Move

theorem Good.y2_bound (ht : Good l) (i : Bool) : |deriv (deriv (y i)) l| ≤ 10^18 := by
  have he : (fun u => deriv (y i) u * Move.dyDen i u) =ᶠ[𝓝 l] Move.dyTop i :=
    ht.eventually.mono fun _ hu => Move.dy_eq hu i
  have ha := Move.den_est ht i
  have hb := Move.top_est ht i
  have hd := ((ht.y_der2 i).hasDerivAt.mul ha.1.hasDerivAt).unique
    (hb.1.hasDerivAt.congr_of_eventuallyEq he)
  have hc : deriv (deriv (y i)) l * Move.dyDen i l =
      deriv (Move.dyTop i) l - deriv (y i) l*deriv (Move.dyDen i) l := by linarith only [hd]
  have hh := bs hb.2 (bm (Move.dy_small ht i) ha.2)
  rw [← hc,abs_mul] at hh
  have hl := (Move.dy_pos ht i).trans (le_abs_self _)
  linarith only [hh,mul_le_mul_of_nonneg_left hl (abs_nonneg (deriv (deriv (y i)) l))]






end
end PK77
