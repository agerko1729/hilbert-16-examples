import Quartic77.Upper.Exterior.MinorTangent

/-! # Polynomial inequalities in the small lower cap -/
namespace Lower77.Wall.Check
open Quartic77.Fixed Quartic77.Fixed.Dyadic
open MidChord.Poly (Model wt ev S Sp)
open MidChord.Poly.Model (Fits)
open Early77.Cert (xpM xp_fit NregM Nreg_fit)
open Mid77.Check (qv kv qv_fit kv_fit sq sq_fit ha hb ha_fit hb_fit two two_fit)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {s t : ℝ}

def num (a b : ℤ) : Model :=
  let h := Fine77.intI a a b
  ⟨[h.lo],h.hi-h.lo⟩

theorem rat (a b : ℤ) (hb : 0 < b) : Fits t (num a b) ((a:ℝ)/b) := by
  have h := Fine77.intF a a b hb (x:=(a:ℝ)/b) ⟨le_rfl,le_rfl⟩
  change ↑(Fine77.intI a a b).lo ≤ (MidChord.Poly.S:ℝ)*((a:ℝ)/b) ∧ (MidChord.Poly.S:ℝ)*((a:ℝ)/b) ≤ ↑(Fine77.intI a a b).hi at h
  simp only [Fits,num,ev,Int.cast_sub,abs_le]
  constructor <;> linarith only [h.1,h.2]

def lower (p : Model) := p.p.headD 0-wt p.p.tail-p.err

theorem pos {a : Model} (h : Fits t a s) (ht : |t| ≤ 1) (ha : 0 < lower a) : 0 < s := by
  have he (p : MidChord.Poly.P) : (p.headD 0:ℝ)-(wt p.tail:ℝ) ≤ ev p t := by
    cases p with
    | nil => simp [wt,ev]
    | cons x xs =>
      have h₁ := MidChord.Poly.bound xs ht
      have h₂ : |t*ev xs t| ≤ wt xs := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans h₁
      change (x:ℝ)-(wt xs:ℝ) ≤ (x:ℝ)+t*ev xs t
      linarith only [(abs_le.mp h₂).1]
  have hm := (abs_le.mp h).1
  have hp : (0:ℝ) < (a.p.headD 0:ℝ)-(wt a.p.tail:ℝ)-(a.err:ℝ) := by
    unfold lower at ha; exact_mod_cast ha
  apply pos_of_mul_pos_right _ Sp.le
  linarith only [he a.p,hm,hp]

structure Vec (α : Type) where
  x : α
  U : α
  W : α
  H : α
  J : α
  Q : α
  gap : α
  V : α
  den : α
  P : α
  N : α
  C : α
  c : α
  tiny : α
  δ : α
  two : α

variable {α : Type} [Add α] [Sub α] [Mul α]
def Vec.A (u : Vec α) : α :=
  u.δ*u.U*u.W*(u.N+u.P*(u.gap-u.Q*(u.tiny*u.Q+u.C*u.den)))-
    u.P*u.x*(u.H*u.W+u.J*u.U)
def Vec.B (u : Vec α) : α :=
  u.two*u.δ*u.δ*(u.U*u.U*u.U)*(u.W*u.W*u.W)*u.Q*(u.c*u.Q-u.C*u.V)+
    u.x*(u.H*(u.W*u.W*u.W)-u.J*(u.U*u.U*u.U))

noncomputable def real (s : ℝ) : Vec ℝ :=
  ⟨s,U false s,W false s,H₂ (Q s),H₁ (Q s),Q s,(Data.g:ℝ)*Q' s,Chart.m*Q' s,
    PK77.den s,Low77.epX true-s,Early77.Nreg s,C s,11/10,1/10^6,delta,2⟩

def pack (v : Model) : Vec Model :=
  let Qd := -two*v
  let md := Mid77.Input.m*Qd
  ⟨v,-Mid77.Check.wallU v,-Mid77.Check.wallW v,Mid77.Check.H2 v,Mid77.Check.H1 v,qv v,
    Mid77.Input.g*Qd,md,qv v*(two*(hb-ha*v))+Mid77.Input.m*kv v*Qd,
    xpM-v,NregM v,num 6775689 (10^7)+num 11 10*v,num 11 10,num 1 (10^6),
    Mid77.Input.q-Mid77.Input.p,two⟩

structure Holds (t : ℝ) (a : Vec Model) (r : Vec ℝ) : Prop where
  x : Fits t a.x r.x
  U : Fits t a.U r.U
  W : Fits t a.W r.W
  H : Fits t a.H r.H
  J : Fits t a.J r.J
  Q : Fits t a.Q r.Q
  gap : Fits t a.gap r.gap
  V : Fits t a.V r.V
  den : Fits t a.den r.den
  P : Fits t a.P r.P
  N : Fits t a.N r.N
  C : Fits t a.C r.C
  c : Fits t a.c r.c
  tiny : Fits t a.tiny r.tiny
  δ : Fits t a.δ r.δ
  two : Fits t a.two r.two

theorem holds {v : Model} (ht : |t| ≤ 1) (h : Fits t v s) : Holds t (pack v) (real s) := by
  have hp : Fits t (-two*v) (Q' s) := two_fit.neg.mul h ht
  have hq := qv_fit ht h
  have hm := Mid77.Input.m_fits (t:=t)
  have hk := kv_fit ht h
  have hd := two_fit.mul ((hb_fit ht).sub ((ha_fit ht).mul h ht)) ht
  have hv := Mid77.Check.hpoly_fit ht Mid77.Input.a3_fits Mid77.Input.a4_fits Mid77.Input.a5_fits hq
  have hz := Mid77.Check.hpoly_fit ht Mid77.Input.a0_fits Mid77.Input.a1_fits Mid77.Input.a2_fits hq
  have h₀ := rat (t:=t) 6775689 (10^7) (by norm_num)
  have h₁ := rat (t:=t) 11 10 (by norm_num)
  have h₂ := rat (t:=t) 1 (10^6) (by norm_num)
  simp only [Int.cast_pow,Int.cast_one,Int.cast_ofNat] at h₀ h₁ h₂
  refine ⟨h,?_,?_,hv,hz,hq,Mid77.Input.g_fits.mul hp ht,hm.mul hp ht,
    (hq.mul hd ht).add ((hm.mul hk ht).mul hp ht),xp_fit.sub h,Nreg_fit ht h,
    h₀.add (h₁.mul h ht),h₁,h₂,Mid77.Input.q_fits.sub Mid77.Input.p_fits,two_fit⟩
  · change Fits t (-Mid77.Check.wallU v) (U false s)
    simpa only [U,sign,Bool.false_eq_true,if_false,neg_one_mul] using (Mid77.Check.wallU_fit ht h).neg
  · change Fits t (-Mid77.Check.wallW v) (W false s)
    simpa only [W,sign,Bool.false_eq_true,if_false,neg_one_mul] using (Mid77.Check.wallW_fit ht h).neg

theorem Holds.pass {a : Vec Model} {b : Vec ℝ} (h : Holds t a b) (ht : |t| ≤ 1) :
    Fits t a.A b.A ∧ Fits t a.B b.B := by
  obtain ⟨hx,hU,hW,hH,hJ,hQ,hgap,hV,hden,hP,hN,hC,hc,htiny,hδ,htwo⟩ := h
  unfold Vec.A Vec.B
  constructor <;> repeat' first | assumption | apply Fits.mul | apply Fits.add | apply Fits.neg

def grid := num (-124689) (10^6)+num 245 (10^6)*Mid77.Check.arg
noncomputable def band := Set.Icc (-124934/10^6:ℝ) (-124444/10^6)

theorem locate (hs : s ∈ band) : ∃ t : ℝ, |t| ≤ 1 ∧ Fits t grid s := by
  let t := (10^6*s+124689)/245
  have ht : |t| ≤ 1 := by
    unfold t; rw [abs_le];constructor <;> linarith only [hs.1,hs.2]
  have h₁ := rat (t:=t) (-124689) (10^6) (by norm_num)
  have h₂ := rat (t:=t) 245 (10^6) (by norm_num)
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_ofNat] at h₁ h₂
  have he := h₁.add (h₂.mul Mid77.Check.arg_fit ht)
  have eq : (-124689:ℝ)/10^6+245/10^6*t=s := by unfold t; ring
  rw [eq] at he
  exact ⟨t,ht,he⟩

theorem local_sign (hs : s ∈ band) :
    0 < H₂ (Q s) ∧ 0 < H₁ (Q s) ∧ 0 < (real s).A ∧ 0 < (real s).B := by
  obtain ⟨t,ht,hx⟩ := locate hs
  have h := holds ht hx
  have hm := h.pass ht
  exact ⟨pos h.H ht (by decide +kernel),pos h.J ht (by decide +kernel),
    pos hm.1 ht (by decide +kernel),pos hm.2 ht (by decide +kernel)⟩

end Lower77.Wall.Check
