import Quartic77.Upper.Exterior.WholePeriod
import Quartic77.Early.Contacts
import Quartic77.Exterior.PKContact

/-!
# Continuation throughout the divided lower peak band

Both Q turns and both wall contacts are simple, including between
the tested heights. The derivative of the wall transversality
numerator is positive. Rolle's theorem puts its zero strictly
between any distinct contacts. The inverse branches below extend
the argument of Early.Contacts to all these heights.
-/
namespace Lower77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
open Early77.Locate (Pair branch)
open PK77.Move (gap det base base_der)
open PK77 (den)
open Late77.Wall (kd qd kd2 qd2)
export Early77 (a b l r Z Y h test wallRate turnRate)
export Peak77 (p q c d e)
export Peak77.Nominal (Turns Contacts kAt uAbs wAbs uD wD)
export Late77 (Q K Q' K')
export Quartic77.Fixed.Dyadic.ChordForm (H₁ H₂ wallU wallW delta)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

structure Good (F : ℝ) : Prop where
  turns : Turns F (a F) (b F)
  contacts : Contacts F (l F) (r F)

theorem good_of_strip {t : ℝ} (hh : t ∈ Peak77.Scalar.strip false) : Good (Peak77.F0-t) :=
  ⟨Peak77.Nominal.turns_spec hh,Peak77.Nominal.contacts_spec hh⟩

theorem det_eq (u : ℝ) : det u = 2790*q*(Peak77.Whole.C-u) := by
  unfold det gap Peak77.Whole.C Peak77.Whole.A
  rw [Chart.m_eq]
  change 2789*(q*(1-u)-1)-q*u=2790*q*(2789*(1-1/q)/2790-u)
  field_simp [Peak77.Coords.q_pos.ne']
  ring

theorem Good.det_lo (ht : Good F) : 0 < det (a F) := by
  rw [det_eq]
  exact mul_pos (mul_pos (by norm_num) Peak77.Coords.q_pos)
    (sub_pos.mpr (Peak77.Whole.turns_pair ht.turns).1)
theorem Good.det_hi (ht : Good F) : det (b F) < 0 := by
  rw [det_eq]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) Peak77.Coords.q_pos)
    (sub_neg.mpr (Peak77.Whole.turns_pair ht.turns).2.1)

theorem neg_mark (hp : u < 0) (hk : K u < 0) : u < Low77.epX false := by
  rw [Low77.K_split] at hk
  have he : 0 ≤ Low77.epX true-u := by linarith only [Low77.ep_right.1,hp]
  exact sub_neg.mp (neg_of_mul_neg_right (neg_of_mul_neg_left hk he) Contact.a_pos.le)

theorem signs (hp : u < Low77.epX false) : wallU u < 0 ∧ wallW u < 0 := by
  have hv : u ≤ -(12/100) := by linarith only [hp,Low77.ep_left.2]
  change c*u-e*(-d)<0 ∧ e*u+c*(-d)<0
  have hd : 0 < d := by linarith only [Peak77.d_sharp.1]
  have he : e*d ≤ 36/100*(29/100) := mul_le_mul (by linarith only [Peak77.e_sharp.2])
    (by linarith only [Peak77.d_sharp.2]) hd.le (by norm_num)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hv Peak77.Coords.c_pos.le,Peak77.c_sharp.1,he]
  · linarith only [mul_pos Peak77.Coords.c_pos hd,
      mul_neg_of_pos_of_neg Peak77.Coords.e_pos (show u < 0 by linarith only [hv])]

theorem q_order {v : ℝ} (hv : v < 0) (h : u < v) : Q u < Q v := by
  rw [Low77.Q_eq,Low77.Q_eq]
  nlinarith only [h,hv]

theorem Good.right (ht : Good F) : r F < Low77.epX false :=
  neg_mark ht.contacts.neg ht.contacts.right.2

theorem Good.wall (ht : Good F) (hu : u ∈ Icc (l F) (r F)) :
    0 < Q u ∧ K u < 0 := by
  have hl := hu.2.trans_lt ht.right
  have hv := hu.2.trans_lt ht.contacts.neg
  refine ⟨?_,?_⟩
  · rcases hu.1.eq_or_lt with rfl|hh
    · exact ht.contacts.left.1
    · exact ht.contacts.left.1.trans (q_order hv hh)
  · rw [Low77.K_split]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Contact.a_pos (sub_neg.mpr hl))
      (sub_pos.mpr (hl.trans Low77.ep_order))

theorem den_der (u : ℝ) : HasDerivAt den
    ((m+1)*Q' u*K' u-2*Contact.a*Q u-2*m*K u) u := by
  apply (((qd u).mul (kd2 u)).add (((kd u).const_mul m).mul (qd2 u))).congr_deriv
  change Q' u*K' u+Q u*(-2*Contact.a)+(m*K' u*Q' u+m*K u*(-2)) = _
  ring

theorem den_inc (hp : 0 < Q u) (hk : K u < 0) (hu : u < Low77.epX false) :
    0 < deriv den u := by
  have hl : -1 ≤ u ∧ Q u ≤ 1 := by
    rw [Low77.Q_eq] at hp ⊢
    change 0 < 1-d^2-u^2 at hp
    change -1 ≤ u ∧ 1-d^2-u^2 ≤ 1
    constructor <;> nlinarith only [hp,sq_nonneg d,sq_nonneg u]
  have hr := Early77.Locate.kp_size hl.1 (by linarith only [Low77.ep_left.2,hu])
  have hz : 1/5 ≤ Q' u := by unfold Q'; linarith only [hu,Low77.ep_left.2]
  have hi := mul_le_mul hz hr.1 (by norm_num) (by linarith only [hz])
  have ha := mul_le_of_le_one_right Contact.a_pos.le hl.2
  rw [(den_der u).deriv,Chart.m_eq]
  linarith only [hi,ha,hk,Low77.a_range.2]

theorem Good.transverse (ht : Good F) : den (l F) < 0 ∧ 0 < den (r F) := by
  have hh : ContinuousOn Contact.height (Icc (l F) (r F)) := fun _ hx =>
    (PK77.Move.wall_der (ht.wall hx).1 (ht.wall hx).2).continuousAt.continuousWithinAt
  have ho := ht.contacts.order
  obtain ⟨y,hy,hz⟩ := exists_deriv_eq_zero ho hh (ht.contacts.lo.trans ht.contacts.hi.symm)
  obtain ⟨hp,hk⟩ := ht.wall (Ioo_subset_Icc_self hy)
  rw [(PK77.Move.wall_der hp hk).deriv] at hz
  have ha : den y = 0 := by
    simpa only [zero_mul] using (div_eq_iff (mul_ne_zero
      (mul_ne_zero Chart.m_pos.ne' hp.ne') hk.ne)).mp hz
  have hs : StrictMonoOn den (Icc (l F) (r F)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (den_der x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hv,hw⟩ := ht.wall (Ioo_subset_Icc_self hx)
    exact den_inc hv hw (hx.2.trans ht.right)
  rw [←ha]
  exact ⟨hs ⟨le_rfl,ho.le⟩ (Ioo_subset_Icc_self hy) hy.1,hs (Ioo_subset_Icc_self hy) ⟨ho.le,le_rfl⟩ hy.2⟩

private theorem wall_branch (hq : 0 < Q u) (hk : K u < 0) (hn : den u ≠ 0) (he : Contact.height u = F) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g (wallRate u) F ∧
      ∀ᶠ z in 𝓝 F, (0 < Q (g z) ∧ K (g z) < 0) ∧ Contact.height (g z) = z := by
  have hqc : ContDiffAt ℝ 2 Q u := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 2 K u := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  have hc : ContDiffAt ℝ 2 Contact.height u := (hqc.log hq.ne').add ((hkc.log hk.ne).div_const m)
  have hd := PK77.Move.wall_der hq hk
  obtain ⟨g,hg,hp,hs,hv⟩ := branch hc hd
    (div_ne_zero hn (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hq.ne') hk.ne)) he
  rw [inv_div] at hs
  refine ⟨g,hg,hp,hs,?_⟩
  rw [← hg] at hq hk
  have h1 := (Late77.Wall.qd (g F)).continuousAt.comp hp.continuousAt
  have h2 := (Late77.Wall.kd (g F)).continuousAt.comp hp.continuousAt
  filter_upwards [hv,h1.eventually (lt_mem_nhds hq),h2.eventually (gt_mem_nhds hk)] with z hz h3 h4
  exact ⟨⟨h3,h4⟩,hz⟩

theorem Good.walls (ht : Good F) : Pair l r wallRate Contacts F := by
  have hl : den (l F) ≠ 0 := ht.transverse.1.ne
  have hr : den (r F) ≠ 0 := ht.transverse.2.ne'
  obtain ⟨v,hv,cv,dv,pv⟩ := wall_branch ht.contacts.left.1 ht.contacts.left.2 hl ht.contacts.lo
  obtain ⟨w,hw,cw,dw,pw⟩ := wall_branch ht.contacts.right.1 ht.contacts.right.2 hr ht.contacts.hi
  have ha : v F < w F := by rw [hv,hw]; exact ht.contacts.order
  have hb : w F < 0 := hw ▸ ht.contacts.neg
  have hs : ∀ᶠ z in 𝓝 F, l z = v z ∧ r z = w z ∧ Contacts z (l z) (r z) := by
    filter_upwards [pv,pw,cv.continuousAt.eventually_lt cw.continuousAt ha,
      cw.continuousAt.eventually (gt_mem_nhds hb)] with z h1 h2 h3 h4
    have hc : Contacts z (v z) (w z) := ⟨h3,h4,h1.1,h2.1,h1.2,h2.2⟩
    have h5 : l z = v z := congrArg Prod.fst hc.eq
    have h6 : r z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  have ev : l =ᶠ[𝓝 F] v := hs.mono fun _ hz => hz.1
  have ew : r =ᶠ[𝓝 F] w := hs.mono fun _ hz => hz.2.1
  exact ⟨cv.congr_of_eventuallyEq ev,cw.congr_of_eventuallyEq ew,
    dv.congr_of_eventuallyEq ev,dw.congr_of_eventuallyEq ew,hs.mono fun _ hz => hz.2.2⟩

private theorem turn_branch (hu : 0 < u) (he : gap u = kAt F u) (hn : det u ≠ 0) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g (turnRate u) F ∧
      ∀ᶠ z in 𝓝 F, 0 < g z ∧ gap (g z) = kAt z (g z) := by
  have hh : 0 < gap u := he.symm ▸ Real.exp_pos _
  have hg : ContDiffAt ℝ 2 gap u := by unfold gap; fun_prop
  have hc : ContDiffAt ℝ 2 base u := (contDiffAt_id.log hu.ne').add ((hg.log hh.ne').div_const m)
  have hb : base u = F := by
    rw [base,he,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
    ring
  obtain ⟨g,hv,hp,hs,hw⟩ := branch hc (base_der hu hh)
    (div_ne_zero hn (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hh.ne') hu.ne')) hb
  rw [inv_div] at hs
  refine ⟨g,hv,hp,hs,?_⟩
  rw [← hv] at hu hh
  have hd := (PK77.Move.gap_der (g F)).continuousAt.comp hp.continuousAt
  filter_upwards [hw,hp.continuousAt.eventually (lt_mem_nhds hu),hd.eventually (lt_mem_nhds hh)] with z h1 h2 h3
  refine ⟨h2,?_⟩
  have ha : z-Real.log (g z) = Real.log (gap (g z))/m := by unfold base at h1; linarith only [h1]
  rw [kAt,ha,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log (show 0 < gap (g z) from h3)]

theorem Good.axis (ht : Good F) : Pair a b turnRate Turns F := by
  have hl : det (a F) ≠ 0 := ht.det_lo.ne'
  have hr : det (b F) ≠ 0 := ht.det_hi.ne
  obtain ⟨v,hv,cv,dv,pv⟩ := turn_branch ht.turns.pos ht.turns.lo hl
  obtain ⟨w,hw,cw,dw,pw⟩ := turn_branch (ht.turns.pos.trans ht.turns.order) ht.turns.hi hr
  have ha : v F < w F := by rw [hv,hw]; exact ht.turns.order
  have hs : ∀ᶠ z in 𝓝 F, a z = v z ∧ b z = w z ∧ Turns z (a z) (b z) := by
    filter_upwards [pv,pw,cv.continuousAt.eventually_lt cw.continuousAt ha] with z h1 h2 h3
    have hc : Turns z (v z) (w z) := ⟨h1.1,h3,h1.2,h2.2⟩
    have h5 : a z = v z := congrArg Prod.fst hc.eq
    have h6 : b z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  have ev : a =ᶠ[𝓝 F] v := hs.mono fun _ hz => hz.1
  have ew : b =ᶠ[𝓝 F] w := hs.mono fun _ hz => hz.2.1
  exact ⟨cv.congr_of_eventuallyEq ev,cw.congr_of_eventuallyEq ew,
    dv.congr_of_eventuallyEq ev,dw.congr_of_eventuallyEq ew,hs.mono fun _ hz => hz.2.2⟩


theorem Good.near (ht : Good F) : ∀ᶠ z in 𝓝 F, Good z := by
  filter_upwards [ht.axis.near,ht.walls.near] with z ha hw
  exact ⟨ha,hw⟩

end
end Lower77
