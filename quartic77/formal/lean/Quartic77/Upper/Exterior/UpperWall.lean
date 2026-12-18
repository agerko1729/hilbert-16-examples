import Quartic77.Upper.Exterior.MinorModel

/-! # A uniform bound on the defect density along the upper wall -/
namespace Lower77.Wall.Plus
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Low77.Fractions (sl sr)
open ChordForm (delta_pos)
open MidChord.Poly (Model)
open MidChord.Poly.Model (Fits unit unit_fits)
open Early77.Cert (sl_fit sr_fit slM srM SM S_fit xmM xm_fit)
open Mid77.Check (qv qv_fit sq sq_fit two two_fit one one_fit)
open Check (num rat)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
local notation "xm" => Low77.epX false
local notation "xp" => Low77.epX true
local notation "m" => Chart.m
variable {s t : ℝ}
noncomputable def den (s : ℝ) :=
  (Low77.Fractions.S s+((Data.g:ℝ)*(1-m)-sr*m*Q s)*Q' s+10000)*(s-xm)+(sl-sr)*Q s^2

private theorem kd (x : ℝ) : K' x = Contact.a*(xp-x)-Contact.a*(x-xm) := by
  have ht := (((hasDerivAt_id' x).sub_const xm).const_mul Contact.a).mul
    ((hasDerivAt_const x xp).sub (hasDerivAt_id' x))
  have hf : HasDerivAt K (Contact.a*(xp-x)-Contact.a*(x-xm)) x := by
    apply (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall Low77.K_split)).congr_deriv
    change Contact.a*1*(xp-x)+Contact.a*(x-xm)*(0-1)=_
    ring
  exact (Late77.Wall.kd x).unique hf

theorem tame_eq (hs : ok s) (hp : 0 < s) :
    (tame sr s*Q s^2+10000)*(s-xm)=den s := by
  have hg := pos_mark hp hs.2
  have hl := (sub_pos.mpr (Low77.ep_order.trans hg)).ne'
  have hr := (sub_neg.mpr hg).ne
  have ha := Contact.a_pos.ne'
  have hk := hs.2.ne
  have hq := hs.1.ne'
  have hh : Late77.R s = Low77.Fractions.N s / (K s * Q s^2) - (Data.g:ℝ)*m*Q' s/Q s^2 := by
    unfold Late77.R Late77.num
    rw [Low77.Fractions.N_eq]
    field_simp [Chart.m_pos.ne']
  rw [tame,Late77.corrected,hh,Low77.Fractions.divided,Low77.Fractions.affine,
    Low77.K_split,kd,den]
  field_simp
  ring

def model (v : Model) :=
  let a := Mid77.Input.g*(one-Mid77.Input.m)-srM*Mid77.Input.m*qv v
  (SM v+a*(-two*v)+unit 10000)*(v-xmM)+(slM-srM)*sq (qv v)

theorem model_fit {v : Model} (ht : |t| ≤ 1) (h : Fits t v s) : Fits t (model v) (den s) := by
  have hq := qv_fit ht h
  have hm := Mid77.Input.m_fits (t:=t)
  have ha := (Mid77.Input.g_fits.mul (one_fit.sub hm) ht).sub ((sr_fit.mul hm ht).mul hq ht)
  have hp := two_fit.neg.mul h ht
  have hn : Fits t (unit 10000) 10000 := by simpa only [Int.cast_ofNat] using unit_fits (t:=t) 10000
  exact ((((S_fit ht h).add (ha.mul hp ht)).add hn).mul (h.sub xm_fit) ht).add
    ((sl_fit.sub sr_fit).mul (sq_fit hq ht) ht)

noncomputable def band := Icc (93294/100000:ℝ) (934/1000)
def grid := num 93347 100000+num 53 100000*Mid77.Check.arg

theorem locate (hs : s ∈ band) : ∃ t : ℝ, |t| ≤ 1 ∧ Fits t grid s := by
  let t := (100000*s-93347)/53
  have ht : |t| ≤ 1 := by
    unfold t; rw [abs_le];constructor <;> linarith only [hs.1,hs.2]
  have h₁ := rat (t:=t) 93347 100000 (by norm_num)
  have h₂ := rat (t:=t) 53 100000 (by norm_num)
  simp only [Int.cast_ofNat] at h₁ h₂
  have he := h₁.add (h₂.mul Mid77.Check.arg_fit ht)
  have eq : (93347:ℝ)/100000+53/100000*t=s := by unfold t; ring
  rw [eq] at he
  exact ⟨t,ht,he⟩

structure Bounds (s : ℝ) : Prop where
  z : 4/100 ≤ Q s
  top : Q s ≤ 6/100
  u : 9/10 ≤ U true s
  w : 6/100 ≤ W true s
  hu : H₂ (Q s) ≤ 50
  hw : H₁ (Q s) ≤ 2000
  tame : Wall.tame sr s * Q s^2 ≤ -10000

theorem bounds (hs : s ∈ band) (hk : ok s) : Bounds s := by
  obtain ⟨t,ht,hx⟩ := locate hs
  have h := Check.holds ht hx
  have hp := Check.pos (model_fit ht hx).neg ht (by decide +kernel)
  have h₁ := Check.pos (h.Q.sub (rat 4 100 (by norm_num))) ht (by decide +kernel)
  have h₂ := Check.pos ((rat 6 100 (by norm_num)).sub h.Q) ht (by decide +kernel)
  have h₃ := Check.pos (h.U.neg.sub (rat 9 10 (by norm_num))) ht (by decide +kernel)
  have h₄ := Check.pos (h.W.neg.sub (rat 6 100 (by norm_num))) ht (by decide +kernel)
  have h₅ := Check.pos ((unit_fits 50).sub h.H) ht (by decide +kernel)
  have h₆ := Check.pos ((unit_fits 2000).sub h.J) ht (by decide +kernel)
  have hm : 0 < s := by linarith only [hs.1]
  have he := sub_pos.mpr (Low77.ep_order.trans (pos_mark hm hk.2))
  rw [←tame_eq hk hm] at hp
  have hd := neg_of_mul_neg_left (neg_pos.mp hp) he.le
  simp only [Check.real,Int.cast_ofNat] at h₁ h₂ h₃ h₄ h₅ h₆
  have hu : U true s= -U false s := by simp [U,sign]
  have hw : W true s= -W false s := by simp [W,sign]
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [hu,h₃],
    by linarith only [hw,h₄],by linarith only [h₅],by linarith only [h₆],by linarith only [hd]⟩

end Lower77.Wall.Plus
