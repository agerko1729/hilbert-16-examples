import Quartic75.Exterior.PKAnchorTurn
import Quartic75.Exterior.PKAnchorWall

/-! # Certified contacts and arc coordinates throughout a peak window -/
namespace PKChord.Anchor
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {l a0 l0 r0 sr sl tol v C : ℝ}
local notation "P" => Anchor l a0 l0 r0 sr sl tol

private theorem z_dist (p : P) (n : Near l v tol C) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |zz (b l) a0 s-z v s| ≤ 11*C := by
  have hh := H_mem hs
  have hl : |H s| ≤ 1 := by rw [abs_of_nonneg hh.1]; exact hh.2
  have hr : |1-H s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]; linarith only [hh.1]
  rw [show zz (b l) a0 s-z v s = (b l-b v)*(1-H s) + (a0-a v)*H s by unfold z zz; ring]
  have h := LateChord.Wall.ba (LateChord.Wall.bm (p.b_dist n) hr)
    (LateChord.Wall.bm (box_dist (p.turns_at n).2) hl)
  linarith only [h,p.near_pos n]

private theorem z_slope (p : P) (n : Near l v tol C) {s : ℝ}
    (hs : 2/100 ≤ s ∧ s ≤ 97/100) : deriv (z v) s ≤ -(2/10^6) := by
  have ha : 1/1000 ≤ b v-a v := by
    linarith only [(p.turn_at n).1,(p.low_box n (p.turns_at n).2).1.2]
  have ht : (2/100)*(3/100) ≤ t s :=
    mul_le_mul hs.1 (by linarith only [hs.2]) (by norm_num) (by linarith only [hs.1])
  rw [(z_der v s).deriv]
  linarith only [mul_le_mul ha ht (by norm_num) (by linarith only [ha])]

private theorem mark_at (p : P) (n : Near l v tol C) {i : Bool} {x0 s0 : ℝ}
    (hs : 25/1000 ≤ s0 ∧ s0 ≤ 96/100) (hx0 : x0 ∈ wallBox) (hx : x i v ∈ wallBox)
    (he : x i v ∈ box x0 (10^4*C)) (hq : |Q x0-zz (b l) a0 s0| ≤ tol) :
    y i v ∈ box s0 (10^10*C) ∧ z v (y i v) = Q (x i v) := by
  have hi : s0 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hd (s : ℝ) (ht : s ∈ box s0 (10^10*C)) : 2/100 ≤ s ∧ s ≤ 97/100 := by
    constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2,n.small]
  have hp : |z v s0-Q (x i v)| ≤ 2/10^6*(10^10*C) := by
    rw [abs_sub_comm]
    have hh := Q_dist hx0 hx
    rw [abs_sub_comm (Q x0)] at hh
    linarith only [abs_sub_le (Q (x i v)) (Q x0) (z v s0),
      abs_sub_le (Q x0) (zz (b l) a0 s0) (z v s0),hh,box_dist he,hq,
      p.z_dist n hi,n.tol,p.near_pos n]
  obtain ⟨s,ht,hr⟩ := bracket_down (mul_nonneg (by norm_num) (p.near_pos n).le) hp
    (fun t _ => (z_der v t).differentiableAt) (fun t ht => p.z_slope n (hd t ht))
  have hmem : s ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [(hd s ht).1],by linarith only [(hd s ht).2]⟩
  have hy : y i v ∈ Icc (0:ℝ) 1 ∧ z v (y i v) = Q (x i v) :=
    Classical.epsilon_spec (p:=fun t => t ∈ Icc (0:ℝ) 1 ∧ z v t = Q (x i v)) ⟨s,hmem,hr⟩
  have he' := (zz_anti (p.turns_at n).1.order).injOn hy.1 hmem (hy.2.trans hr.symm)
  exact ⟨he'.symm ▸ ht,hy.2⟩

theorem left_at (p : P) (n : Near l v tol C) :
    y false v ∈ box sl (10^10*C) ∧ z v (y false v) = Q (x false v) := by
  have hs := (p.contacts_at n).2.1
  have h : l0 ∈ wallBox := ⟨by linarith only [p.left.1],by linarith only [p.left.2]⟩
  exact p.mark_at n ⟨by linarith only [p.upper.1],p.upper.2.le⟩ h (p.left_box n hs).2.1 hs p.lq

theorem right_at (p : P) (n : Near l v tol C) :
    y true v ∈ box sr (10^10*C) ∧ z v (y true v) = Q (x true v) := by
  have hs := (p.contacts_at n).2.2
  have h : r0 ∈ wallBox := ⟨by linarith only [p.right.1],by linarith only [p.right.2]⟩
  exact p.mark_at n ⟨p.lower.1.le,by linarith only [p.lower.2]⟩ h (p.right_box n hs).2.1 hs p.rq

theorem sr_close (p : P) : |sr-y true l| ≤ 10^10*tol := box_dist (p.right_at p.here).1
theorem sl_close (p : P) : |sl-y false l| ≤ 10^10*tol := box_dist (p.left_at p.here).1

theorem close (p : P) :
    |a0-a l| ≤ 10*tol ∧ |l0-x false l| ≤ 10^4*tol ∧ |r0-x true l| ≤ 10^4*tol ∧
      |sr-y true l| ≤ 10^10*tol ∧ |sl-y false l| ≤ 10^10*tol :=
  ⟨p.a_close,p.l_close,p.r_close,p.sr_close,p.sl_close⟩

theorem good_at (p : P) (n : Near l v tol C) : Good v := by
  obtain ⟨hT,ha⟩ := p.turns_at n
  obtain ⟨hC,hl,hr⟩ := p.contacts_at n
  obtain ⟨hlo,hk⟩ := p.low_box n ha
  obtain ⟨hs,_,_,hd⟩ := p.left_box n hl
  obtain ⟨ht,_,_,he⟩ := p.right_box n hr
  obtain ⟨hL,hL'⟩ := p.left_at n
  obtain ⟨hR,hR'⟩ := p.right_at n
  refine ⟨hT,hC,p.scale_at n,p.turn_at n,hlo,hk,hs,ht,by linarith only [hd],
    by linarith only [he],?_,?_,?_,?_⟩
  · linarith only [hR.1,p.lower.1,n.small]
  · linarith only [hR.2,p.lower.2,hL.1,p.upper.1,n.small]
  · linarith only [hL.2,p.upper.2,n.small]
  · intro i
    cases i
    · exact hL'
    · exact hR'

theorem good (p : P) : Good l := p.good_at p.here

theorem window (p : P) {x : ℝ} (hx : |l-x| ≤ 1/10^50) : Good x :=
  p.good_at ⟨p.here.small,le_rfl,hx⟩

#print axioms good
#print axioms close
#print axioms window
end
end PKChord.Anchor
