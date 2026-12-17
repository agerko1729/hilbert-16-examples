import Quartic77.Upper.Full.Period
import Quartic77.Upper.Full.Energy

/-! Remove the logarithmic kernel and integrate the displaced simple pole. -/
namespace Full77.Upper
open Quartic77.Fixed CertReal Function MeasureTheory Set
noncomputable section
set_option autoImplicit false

section

variable {h : ℝ} (t i : ℝ)
local notation "u" => rat.U t h
local notation "v" => rat.W t h
local notation "l" => rat.lam t h
local notation "ld" => i*d1 rat.lam t h
local notation "Qv" => rat.Q t h
local notation "Kv" => rat.K t h
local notation "Av" => A t h
local notation "Ad" => i*rat.cur t h

lemma pair_eq (b : ℝ) (hh : h∈intBand) :
    2*coeff.D t l*coeff.common t i l ld Av Ad +
      2*coeff.K t l*coeff.Yd t i l ld*coeff.pole t l Av b =
    Qv*Kv^2*coeff.D t l*i*(density t h-b*logTerm t h) := by
  have hc := common_eq t i hh.2
  rw [mul_comm 2 (coeff.D t l),mul_assoc (coeff.D t l) 2,hc,K_true,
    Yd_true t i h hh.2,pole_eq t b hh.2,D_true]
  have h₁ := (hh.1.trans_le (rat_clear t hh).1).ne'
  have h₂ := (hh.1.trans_le (rat_clear t hh).2).ne'
  unfold density Rays.pair logTerm
  field_simp
  ring

end

variable {k : Label} {T : Tree} {P : Box} {j w δ : ℝ}

def Interior (k : Label) (w : ℝ) : Prop :=
  H w∈intBand ∧ 0 < w ∧ 0 < k.ρ w ∧ |k.β w| < 1

lemma Interior.pos (hw : Interior k w) (t : ℝ) : 0 < k.left t w ∧ 0 < k.right t w := by
  have hp := hw.2.1
  have hr := hw.2.2.1
  simp only [Label.left,Label.right,Coeff.D1,Coeff.D2,Coeff.sq,← pow_two]
  constructor
  · positivity
  · by_cases he : t=0
    · simp [he]
    · positivity

lemma Interior.kernel (hw : Interior k w) (t : ℝ) :
    k.pole t w = (Real.sqrt w*k.V w)*Full77.kernel (k.β w) (Real.sqrt w*k.ρ w) t := by
  have hs := Real.sq_sqrt hw.2.1.le
  unfold Label.pole Full77.kernel
  rw [mul_pow,hs]
  simp only [Label.left,Label.right,Coeff.D1,Coeff.D2,Coeff.sq,←pow_two]
  generalize (t-k.β w)^2+w*(k.ρ w)^2 = x
  generalize (1+k.β w*t)^2+w*(k.ρ w)^2*t^2 = y
  rw [show w*k.V w*k.ρ w = (Real.sqrt w*k.V w)*(Real.sqrt w*k.ρ w) by
    rw [show (Real.sqrt w*k.V w)*(Real.sqrt w*k.ρ w) = (Real.sqrt w)^2*k.V w*k.ρ w by ring,hs]]
  ring

lemma Interior.pole_cont (hw : Interior k w) : Continuous (fun t => k.pole t w) := by
  have hl : Continuous (fun t => k.left t w) := by unfold Label.left Coeff.D1 Coeff.sq; fun_prop
  have hr : Continuous (fun t => k.right t w) := by unfold Label.right Coeff.D2 Coeff.sq; fun_prop
  exact continuous_const.mul ((continuous_const.div hl (fun t => (hw.pos t).1.ne')).add
    (continuous_const.div hr (fun t => (hw.pos t).2.ne')))

lemma Interior.cont (hw : Interior k w) : Continuous (fun t => regular k t w) :=
  ((density_cont hw.1).sub (continuous_const.mul (logTerm_cont hw.1))).sub hw.pole_cont

lemma Interior.period (hw : Interior k w) :
    arc (regular k) (-1) 1 w = Full77.period (H w) - Real.pi*(Real.sqrt w*k.V w) := by
  have ha := (density_cont hw.1).intervalIntegrable (μ:=volume) (-1:ℝ) 1
  have hb := ((logTerm_cont hw.1).intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (k.b w)
  have hc := hw.pole_cont.intervalIntegrable (μ:=volume) (-1:ℝ) 1
  unfold arc regular
  rw [intervalIntegral.integral_sub (ha.sub hb) hc,intervalIntegral.integral_sub ha hb,
    intervalIntegral.integral_const_mul,logTerm_eq hw.1,mul_zero,sub_zero]
  simp_rw [hw.kernel]
  rw [intervalIntegral.integral_const_mul, kernel_eq hw.2.2.2 (mul_pos (Real.sqrt_pos.mpr hw.2.1) hw.2.2.1)]
  unfold Full77.period
  ring

lemma Interior.score_eq (hw : Interior k w) (P : Box) (j : ℝ) :
    scoreDen P k j w * scoreDiff P k j w = exactScore P k j w := by
  have hp := (hw.pos (P.t j)).1.ne'
  have hq := (hw.pos (P.t j)).2.ne'
  let t := P.t j
  let i := P.i
  let v := rat.lam t (H w)
  let vd := i*d1 rat.lam t (H w)
  let Q := coeff.Q t v
  let K := coeff.K t v
  let D := coeff.D t v
  let A := Full77.A t (H w)
  let Ad := i*rat.cur t (H w)
  let x := k.left t w
  let y := k.right t w
  let s := w*k.V w*k.ρ w
  let f := d1 P.F j w
  let g := density t (H w)-k.b w*logTerm t (H w)
  let B := 2*D*coeff.common t i v vd A Ad + 2*K*coeff.Yd t i v vd*coeff.pole t v A (k.b w)
  have he : B = Q*K^2*D*i*g := by
    unfold Q K v
    rw [Q_true,K_true]
    exact pair_eq t i (k.b w) hw.1
  change x ≠ 0 at hp
  change y ≠ 0 at hq
  change Q*(K*K)*D*x*y*(f-i*(g-s*(1/x+1/y))) =
    Q*(K*K)*D*(x*y*f+i*w*k.V w*k.ρ w*(x+y))-B*x*y
  rw [he,show i*w*k.V w*k.ρ w = i*s by unfold s;ring]
  field_simp
  ring


theorem Interior.score_cont (hw : Interior k w) (P : Box) (hs : ContDiff ℝ 2 (uncurry P.F)) :
    Continuous (fun j => scoreDiff P k j w) :=
  (smooth_d hs w).cont.sub (continuous_const.mul (hw.cont.comp (by unfold Box.t; fun_prop)))

lemma Interior.integral (hp : ContDiff ℝ 2 (uncurry P.F)) (hw : Interior k w) :
    arc (scoreDiff P k) (-1) 1 w = P.F 1 w - P.F (-1) w - arc (regular k) P.lo P.hi w := by
  have hf := (smooth_d hp w).cont.intervalIntegrable (μ:=volume) (-1:ℝ) 1
  have hc : Continuous (fun j => P.i*regular k (P.t j) w) :=
    continuous_const.mul (hw.cont.comp (by unfold Box.t; fun_prop))
  have hu := hc.intervalIntegrable (μ:=volume) (-1:ℝ) 1
  have hd (j : ℝ) : HasDerivAt (fun z => P.F z w) (d1 P.F j w) j :=
    d1_has (hp.contDiffAt.differentiableAt (by norm_num))
  unfold arc scoreDiff
  rw [intervalIntegral.integral_sub hf hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun j _ => hd j) hf,
    Box.pull P (fun t => regular k t w)]


theorem Interior.bound {c : ℝ} (hw : Interior k w) (hj : T.Rel (Edge w δ))
    (hp : ∀ P, T.Has P → ContDiff ℝ 2 (uncurry P.F))
    (he : ∀ P, T.Has P → |arc (scoreDiff P k) (-1) 1 w| ≤ c) :
    |T.loss k w| ≤ (T.size:ℝ)*c := by
  induction T with
  | leaf P =>
    rw [Tree.loss,Tree.score,Tree.first,Tree.last,← hw.integral (hp P rfl),
      Tree.size,Nat.cast_one,one_mul]
    exact he P rfl
  | both S T ih it =>
    have a := ih hj.1 (fun P h => hp P (Or.inl h)) (fun P h => he P (Or.inl h))
    have b := it hj.2.1 (fun P h => hp P (Or.inr h)) (fun P h => he P (Or.inr h))
    have hz := intervalIntegral.integral_add_adjacent_intervals
      (hw.cont.intervalIntegrable (μ:=volume) S.first.lo S.last.hi)
      (hw.cont.intervalIntegrable (μ:=volume) S.last.hi T.last.hi)
    have hp : (S.both T).loss k w = S.loss k w+T.loss k w := by
      change _ + _ = arc (regular k) S.first.lo T.last.hi w at hz
      simp only [Tree.loss,Tree.score,Tree.first,Tree.last]
      rw [←hz,←hj.2.2.meet]
      unfold arc; ring
    rw [hp,Tree.size,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add a b)

theorem Interior.error {c : ℝ} {l : Label} (hw : Interior k w) (hg : Checked T l w δ)
    (he : ∀ P, T.Has P → |arc (scoreDiff P k) (-1) 1 w| ≤ c) :
    |value T k w-Full77.period (H w)| ≤ (T.size:ℝ)*c := by
  have h := hw.bound hg.join (fun _ hp => (hg.panel _ hp).F_smooth) he
  rw [Tree.loss,hg.first,hg.last,hw.period] at h
  unfold value
  convert h using 1
  congr 1
  ring

end
end Full77.Upper
