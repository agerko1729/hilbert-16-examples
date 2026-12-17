import Quartic75.Late.LLProbe
import Quartic75.Deep.DPAnchorBase
import Quartic75.Deep.DPBracket

/-! # From integer probe residuals to a wall anchor

The checks on K use the lower endpoint of an enclosure of τ.
This keeps the same relative precision even at the last contact.
-/

namespace DeepChord.Cert
open Quartic75 MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one one_fit qv kv sq qv_fit kv_fit sq_fit)
set_option autoImplicit false

export LateChord.Cert (tauM tauR ell tau_ell r_ell tauM_fit r_fit low high slot
  probeQ probeK fitTauR ell_order ell_narrow)

structure Probe (r0 a0 b0 sa0 sb0 ja0 jb0 : ℤ) (digits : ℕ) : Prop where
  enough : 178 ≤ digits
  scale : slot (tauM r0) 0 290
  turn : slot (literal r0) 9200 9300
  left : slot (literal a0) (-1168) (-1057)
  right : slot (literal b0) 5380 5400
  atLeft : slot (kv (literal a0)) 0 10000
  leftK : S < 10^115*low (kv (literal a0))
  rightK : slot (kv (literal b0)) 4500 6140
  lower : slot (literal sa0) 25 150
  upper : slot (literal sb0) 5450 5499
  la : (probeQ r0 a0 sa0).absSize*10^digits ≤ S
  tlo : 15*S < 10^116*low (tauM r0)
  thi : 10^116*high (tauM r0) < 17*S
  ka : (probeK r0 a0 ja0).absSize*(2*10^digits) ≤ low (tauM r0)
  lb : (probeQ r0 b0 sb0).absSize*10^digits ≤ S
  kb : (probeK r0 b0 jb0).absSize*(2*10^digits) ≤ low (tauM r0)

noncomputable section

private theorem h0 : |(0:ℝ)| ≤ 1 := by norm_num

private theorem fitRange {f : Model} {x : ℝ} (hf : Fits 0 f x) :
    (low f : ℝ) ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ high f := by
  have he := atZ_ev f.p 0
  rw [Int.cast_zero] at he
  rw [Fits,he,abs_le] at hf
  rw [low,high,Int.cast_sub,Int.cast_add]
  constructor <;> linarith only [hf.1,hf.2]

private theorem fitSlot {f : Model} {x : ℝ} {m n : ℤ} (hf : Fits 0 f x)
    (h : slot f m n) : (m:ℝ) / 10000 < x ∧ x < (n:ℝ) / 10000 := by
  have ha : (m:ℝ)*(S:ℝ) < 10000*(low f:ℝ) := by exact_mod_cast h.1
  have hb : 10000*(high f:ℝ) < (n:ℝ)*(S:ℝ) := by exact_mod_cast h.2
  have hb' := fitRange hf
  constructor <;> apply lt_of_mul_lt_mul_left _ Sp.le <;>
    linarith only [ha,hb,hb'.1,hb'.2]

private theorem qError {r0 a0 sa0 : ℤ} {d : ℕ} (ht : 0 < tauR r0)
    (h : (probeQ r0 a0 sa0).absSize*10^d ≤ S) :
    |Q (val a0) - z (ell r0) (val sa0)| ≤ 1/10^d := by
  have hf : Fits 0 (probeQ r0 a0 sa0) (Q (val a0) - z (ell r0) (val sa0)) :=
    (qv_fit h0 (literal_fits _)).sub
      ((r_fit ht).mul (one_fit.sub (sq_fit (literal_fits _) h0)) h0)
  have hr : ((probeQ r0 a0 sa0).absSize:ℝ)*10^d ≤ S := by exact_mod_cast h
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ Sp
  rw [← mul_assoc,mul_one]
  exact (mul_le_mul_of_nonneg_right (hf.size h0) (by positivity)).trans hr

private theorem kError {r0 a0 sa0 ja0 : ℤ} {d : ℕ} (ht : 0 < tauR r0)
    (hk : |K (val a0)| ≤ 1)
    (hm : |val ja0-J (val sa0)| ≤ tau (ell r0)*(1/10^d)/2)
    (h : (probeK r0 a0 ja0).absSize*(2*10^d) ≤ low (tauM r0)) :
    |K (val a0)*J (val sa0) - tau (ell r0)| ≤ tau (ell r0)*(1/10^d) := by
  have hf : Fits 0 (probeK r0 a0 ja0) (K (val a0)*val ja0 - tau (ell r0)) :=
    ((kv_fit h0 (literal_fits _)).mul (literal_fits _) h0).sub (tauM_fit ht h0)
  have hr : ((probeK r0 a0 ja0).absSize:ℝ)*(2*10^d) ≤ low (tauM r0) := by
    exact_mod_cast h
  have he : |K (val a0)*val ja0 - tau (ell r0)| ≤ tau (ell r0)/(2*10^d) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ Sp
    rw [← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right (hf.size h0) (by positivity)).trans hr).trans
      (fitRange (tauM_fit ht h0)).1
  rw [show K (val a0)*J (val sa0) - tau (ell r0) =
    (K (val a0)*val ja0 - tau (ell r0)) - K (val a0)*(val ja0-J (val sa0)) by ring]
  exact (Cap75.Geom.minus he (Cap75.Geom.prod hk hm)).trans_eq (by ring)

namespace Probe
variable {r0 a0 b0 sa0 sb0 ja0 jb0 : ℤ} {d : ℕ} (P : Probe r0 a0 b0 sa0 sb0 ja0 jb0 d)
include P

theorem ht : 0 < tauR r0 := by
  simpa only [Int.cast_zero,zero_div] using (fitSlot (fitTauR r0) P.scale).1

theorem hs : tau (ell r0) < 29/1000 := by
  have h := (fitSlot (tauM_fit P.ht h0) P.scale).2
  norm_num at h ⊢
  exact h

theorem hv : val sb0 < 55/100 := by
  have h := (fitSlot (literal_fits _) P.upper).2
  norm_num at h
  linarith only [h]

theorem small : (1:ℝ)/10^d ≤ 1/10^178 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) P.enough)

theorem anchor
    (hu : |val ja0-J (val sa0)| ≤ tau (ell r0)*(1/10^d)/2)
    (hv : |val jb0-J (val sb0)| ≤ tau (ell r0)*(1/10^d)/2) :
    Anchor (ell r0) (val a0) (val b0) (val sa0) (val sb0) (1/10^d) := by
  have ha := fitSlot (kv_fit h0 (literal_fits _)) P.atLeft
  have hb := fitSlot (kv_fit h0 (literal_fits _)) P.rightK
  change (_ : ℝ) < K (val a0) ∧ K (val a0) < _ at ha
  change (_ : ℝ) < K (val b0) ∧ K (val b0) < _ at hb
  norm_num at ha hb
  have hka : |K (val a0)| ≤ 1 := by rw [abs_of_pos ha.1]; exact ha.2.le
  have hkb : |K (val b0)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hb.1,hb.2]
  refine ⟨by positivity,P.small,P.hs.trans (by norm_num),
    ?_,?_,?_,?_,?_,?_,?_,qError P.ht P.la,kError P.ht hka hu P.ka,
    qError P.ht P.lb,kError P.ht hkb hv P.kb,?_⟩
  · have H := fitSlot (r_fit P.ht) P.turn
    norm_num at H ⊢
    exact H
  · have H := fitSlot (literal_fits _) P.left
    norm_num at H ⊢
    exact H
  · have H := fitSlot (literal_fits _) P.right
    norm_num at H ⊢
    exact H
  · have H : (S:ℝ) < 10^115*(low (kv (literal a0)):ℝ) := by exact_mod_cast P.leftK
    have H' : (low (kv (literal a0)):ℝ) ≤ (S:ℝ)*K (val a0) :=
      (fitRange (kv_fit h0 (literal_fits _))).1
    apply lt_of_mul_lt_mul_left _ Sp.le
    linarith only [H,H']
  · norm_num
    exact hb
  · have H := fitSlot (literal_fits _) P.lower
    norm_num at H ⊢
    exact H
  · have H := fitSlot (literal_fits _) P.upper
    norm_num at H ⊢
    exact H
  · have ha' : 15*(S:ℝ) < 10^116*(low (tauM r0):ℝ) := by exact_mod_cast P.tlo
    have hb' : 10^116*(high (tauM r0):ℝ) < 17*(S:ℝ) := by exact_mod_cast P.thi
    have H := fitRange (tauM_fit P.ht h0)
    constructor <;> apply lt_of_mul_lt_mul_left _ Sp.le <;>
      linarith only [ha',hb',H.1,H.2]

end Probe
end
end DeepChord.Cert

