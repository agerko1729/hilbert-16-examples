import Quartic77.Upper.Chord.ArcAnchor

/-! # A certificate on an interval of right wall coordinates -/
namespace Low77.Arc
open Quartic77.Packed Quartic77.Chord Set

structure Data where
  l : ℤ
  r : ℤ
  n : ℕ
  b : ℕ
  high : Bool
  packets : List Packet
  L : Line
  CR : Line
  CL : Line
  logsR : Cert.Logs
  logsL : Cert.Logs

namespace Data

def R (d : Data) : Line := [(d.l+d.r)*2^(d.n-23),(d.r-d.l)*2^(d.n-23)]
def start (d : Data) := (d.packets.headD ⟨0,[],[],[],[],[],[]⟩).knot (-1)
def stop (d : Data) := (d.packets.getLastD ⟨0,[],[],[],[],[],[]⟩).knot 1
def estimate (d : Data) := Row.plus (minus d.CR d.CL) (amount d.packets)
def cost (d : Data) := bill d.packets d.high

def ok (d : Data) : Prop :=
  23 ≤ d.n ∧ (2:ℤ)^d.n ≤ M ∧ d.l < d.r ∧
  join d.packets d.start d.stop = true ∧ d.cost ≤ 100*2^d.b ∧
  Range d.n [d.L] (-124) 0 1000 ∧ Range d.n [d.R] 0 93293 100000 ∧
  d.start.close d.n (d.b+20) d.R ∧ d.stop.close d.n d.b d.L ∧
  wallTest d.n d.b d.R d.CR d.logsR ∧ wallTest d.n d.b d.L d.CL d.logsL
  deriving Decidable

structure Ready (d : Data) : Prop where
  valid : d.ok
  panels : ∀ w ∈ d.packets, w.ok d.high d.n d.b

noncomputable section
variable {d : Data} {u F x₀ : ℝ}

/-- The interval coordinate is affine in the physical abscissa. -/
def param (d : Data) (x : ℝ) := (2^23*x-((d.l:ℝ)+d.r))/((d.r:ℝ)-d.l)
def edge (i : ℤ) := (i:ℝ)/2^22
def interval (d : Data) := Icc (edge d.l) (edge d.r)

theorem aff (h : d.ok) (u : ℝ) :
    lin d.n d.R u = ((d.l:ℝ)+d.r+((d.r:ℝ)-d.l)*u)/2^23 := by
  have he : (2:ℝ)^d.n = 2^(d.n-23)*2^23 := by rw [←pow_add,Nat.sub_add_cancel h.1]
  simp only [lin,R,Quartic77.Tangency.IntPoly.eval,Int.cast_mul,Int.cast_add,Int.cast_pow,
    Int.cast_sub,Int.cast_ofNat,mul_zero,add_zero]
  rw [he]
  field_simp

theorem diff_pos (h : d.ok) : 0 < (d.r:ℝ)-d.l :=
  sub_pos.mpr (by exact_mod_cast h.2.2.1)

theorem affine_inverse (h : d.ok) (x : ℝ) : lin d.n d.R (d.param x) = x := by
  rw [aff h,param,mul_div_cancel₀ _ (diff_pos h).ne']
  ring

theorem unit_at (h : d.ok) (hx : x₀ ∈ d.interval) : |d.param x₀| ≤ 1 := by
  rw [param,abs_le,le_div_iff₀ (diff_pos h),div_le_iff₀ (diff_pos h)]
  unfold interval edge at hx
  constructor <;>linarith only [hx.1,hx.2]

theorem Ready.bound (h : d.Ready) (hf : Good F) (hx : x true F ∈ d.interval) :
    |Exact.S F-lin d.n d.estimate (d.param (x true F))| ≤ (d.cost:ℝ)/2^d.b := by
  let t := d.param (x true F)
  have hu := unit_at h.valid hx
  have hr : lin d.n d.R t = x true F := affine_inverse h.valid _
  obtain ⟨_,hn,_,hj,hb,hL,hR,hs,he,hl,hp⟩ := h.valid
  have q (u : ℝ) (e : u ∈ unit) : lin d.n d.L u ∈ leftBand := by
    have hg := hL.bounds (by norm_num : |(0:ℝ)|≤1) (abs_le.mpr e)
    rw [line_pack] at hg
    push_cast at hg
    exact ⟨hg.1,by linarith only [hg.2]⟩
  have v (u : ℝ) (e : u ∈ unit) : lin d.n d.R u ∈ wallBand := by
    have hg := hR.bounds (by norm_num : |(0:ℝ)|≤1) (abs_le.mpr e)
    rw [line_pack] at hg
    push_cast at hg
    exact ⟨by linarith only [hg.1],hg.2⟩
  have h1 := wall_test hl v hu
  have h2 := wall_test hp (fun x e => left_subset (q x e)) hu
  have hc : |wall (x true F)-wall (lin d.n d.L t)-lin d.n (minus d.CR d.CL) t| ≤ 10^9/2^d.b := by
    rw [←hr,line_sub,abs_le]
    change |wall (lin d.n d.R t)-lin d.n d.CR t| ≤ _ at h1
    change |wall (lin d.n d.L t)-lin d.n d.CL t| ≤ _ at h2
    rw [abs_le] at h1 h2
    have ht : 0 ≤ ((2:ℝ)^d.b)⁻¹ := by positivity
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,ht]
  have ha : Closeness d.start d.n t (lin d.n d.R t) (1/2^(d.b+20)) := Knot.tight hs hu
  rw [hr] at ha
  rw [estimate,line_add]
  exact envelope _ h.panels hn hu hf hj ha (Knot.tight he hu) (q _ (abs_le.mp hu)) hc hb

end
end Data
end Low77.Arc
