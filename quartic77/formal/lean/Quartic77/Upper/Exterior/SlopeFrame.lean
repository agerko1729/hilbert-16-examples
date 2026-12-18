import Quartic77.Upper.Exterior.SlopeTurns
import Quartic77.Upper.Exterior.SlopeContact

/-!
# Transfer of power enclosures to the exact arcs

The proposed turns and right contact determine trial arcs. Small
endpoint residuals bound the difference from the exact frame.
-/
namespace Lower77.Flow
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {F x y z ε t : ℝ}
local notation "m" => Chart.m
abbrev I := Icc (0:ℝ) 1

def blend (x y t : ℝ) := x+(y-x)*t

theorem between (h : x ≤ y) (ht : t ∈ I) : blend x y t ∈ Icc x y := by
  unfold blend
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) ht.1),
    by linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) ht.2]⟩

theorem close_blend {x' y' : ℝ} (hx : |x-x'| ≤ ε) (hy : |y-y'| ≤ ε) (ht : t ∈ I) :
    |blend x y t-blend x' y' t| ≤ ε := by
  unfold blend
  rw [show x+(y-x)*t-(x'+(y'-x')*t)=(1-t)*(x-x')+t*(y-y') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

theorem pow_close_aux (hx : 1/100 ≤ x) (hk : kAt F x ≤ 16) (h : x ≤ y) :
    |kAt F y - kAt F x| ≤ 5000000*(y-x) := by
  have hp : 0 < x := by linarith
  apply slope h (fun _ ht => (k_der F (hp.trans_le ht.1)).differentiableAt)
  intro t ht
  have hv := hp.trans ht.1
  have hl := (k_anti F hp ht.1.le).trans hk
  rw [(k_der F hv).deriv,abs_div,abs_mul,abs_neg,abs_of_pos Chart.m_pos,
    abs_of_pos (Peak77.Nominal.kAt_pos _ _),abs_of_pos hv,Chart.m_eq,div_le_iff₀ hv]
  linarith only [hl,ht.1,hx]

theorem pow_close (hx : 1/100 ≤ x) (hy : 1/100 ≤ y)
    (hk : kAt F x ≤ 16) (hl : kAt F y ≤ 16) (he : |x-y| ≤ ε) :
    |kAt F x - kAt F y| ≤ 5000000*ε := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm]
    linarith only [pow_close_aux hx hk h,(abs_le.mp he).1]
  · linarith only [pow_close_aux hy hl h,(abs_le.mp he).2]

structure Frame where
  L : ℝ
  R : ℝ
  A : ℝ
  B : ℝ

def frame (F : ℝ) : Frame := ⟨l F, r F, a F, b F⟩
def Frame.lo (p : Frame) := Q p.L
def Frame.hi (p : Frame) := Q p.R

structure Prepared (F : ℝ) (p : Frame) : Prop where
  exact : p.L = l F
  left : p.L ≤ -1248/10000
  right : p.R ∈ interior
  pos : 1/80 ≤ p.A
  low : p.A ≤ p.lo
  high : p.hi ≤ p.B
  power : 1/1000 ≤ -K p.L

variable {p : Frame}

theorem Prepared.lo_eq (h : Prepared F p) : p.lo = Z F := by rw [Frame.lo,h.exact]; rfl
theorem Prepared.ord (h : Prepared F p) : p.lo ≤ p.hi :=
  (q_order (by linarith only [h.right.2]) (by linarith only [h.left,h.right.1])).le

theorem Prepared.start (h : Prepared F p) (ht : Good F) : kAt F p.lo = -K p.L := by
  rw [h.lo_eq,h.exact]
  exact Peak77.Nominal.kAt_eq (u:=wallU _) (w:=wallW _) ht.contacts.left.2 ht.contacts.lo

structure Ends (F : ℝ) (p : Frame) (ε : ℝ) : Prop where
  lo : |T F p.A| ≤ ε
  hi : |T F p.B| ≤ ε
  cut : |G F p.R| ≤ ε
  small : ε ≤ 1/10^8

structure Close (F : ℝ) (p : Frame) (ε : ℝ) : Prop where
  exact : p.L = l F
  error : 0 ≤ ε
  right : |p.R-r F| ≤ ε
  top : |p.hi-Y F| ≤ ε
  low : |p.A-a F| ≤ ε
  high : |p.B-b F| ≤ ε
  pos : 1/100 ≤ a F
  nominal : kAt F p.A ≤ 16

theorem Prepared.close (h : Prepared F p) (ht : Good F) (hm : Ends F p ε) :
    Close F p (500*ε) := by
  have hp := (abs_nonneg _).trans hm.lo
  have ha : 0 < p.A := by linarith only [h.pos]
  have hl := lower_close ht ha (h.low.trans_eq h.lo_eq) hm.lo
  have hu := upper_close ht (h.lo_eq.symm.trans_le (h.ord.trans h.high)) hm.hi
  have hr := contact_close ht (h.exact.symm.trans_le h.left) h.right hm.cut hm.small
  rw [abs_sub_comm] at hl hu hr
  have hy : |p.R+r F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,hm.small,h.right.1,h.right.2]
  have hn : kAt F p.A ≤ 16 := by
    have hi := (abs_le.mp hm.lo).1
    unfold T PK77.Move.gap at hi
    linarith only [hi,mul_pos Peak77.Coords.q_pos ha,Peak77.q_bounds.2,hm.small]
  refine ⟨h.exact,by positivity,by linarith only [hr,hp],?_,hl,hu,
    by linarith only [hm.small,h.pos,(abs_le.mp hl).2],hn⟩
  change |Q p.R-Q (r F)| ≤ _
  rw [Low77.Q_eq,Low77.Q_eq]
  change |1-d^2-p.R^2-(1-d^2-(r F)^2)| ≤ _
  rw [show 1-d^2-p.R^2-(1-d^2-(r F)^2) = -(p.R-r F)*(p.R+r F) by ring,abs_mul,abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (by linarith only [hr,hp])

theorem true_power (ht : Good F) (hz : a F ≤ z) : kAt F z ≤ 16 := by
  refine (k_anti F ht.turns.pos hz).trans ?_
  rw [←ht.turns.lo]
  linarith only [Peak77.q_bounds.2,mul_pos Peak77.Coords.q_pos ht.turns.pos]

theorem Close.drift (h : Close F p ε) (hp : Prepared F p) (ht : Good F)
    (hx : p.A ≤ x) (hy : a F ≤ y) (he : |x-y| ≤ ε) :
    |kAt F x-kAt F y| ≤ 5000000*ε := by
  apply pow_close (by linarith only [hp.pos,hx]) (h.pos.trans hy) _ (true_power ht hy) he
  exact (k_anti F (by linarith only [hp.pos]) hx).trans h.nominal

end
end Lower77.Flow
