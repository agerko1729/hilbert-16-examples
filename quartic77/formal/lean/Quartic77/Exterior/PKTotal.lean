import Quartic77.Exterior.PKModel
import Quartic77.Exterior.PKWallModel
/- Adapted from Quartic75.Exterior PKWallApprox, PKWallCheck, PKTotalBase, PKEvidence, PKTotal. -/

/-! # The weighted wall integral with approximate endpoints -/
namespace PK77
noncomputable section
open Quartic77.Fixed Set WallSize Late77.ArcSize
open Late77 (R B corrected wr WallPanel)
open Mid77 (X)
open Wide77 (d X_mem)
set_option autoImplicit false
variable {l A a b u v c tol : ℝ} {pw : ℝ → ℝ}

theorem Anchor.safe_at (q : Anchor l A a b u v tol) (i : Bool) {s : ℝ} (hs : s ∈ band)
    (hx : |s-x i l| ≤ 10^4*tol) : Safe l s := by
  refine ⟨hs,?_⟩
  have hk := Step.dist (convex_Icc _ _) (fun t ht => (kjet ht).step) hs (q.good.x_mem i)
  have hl := (q.good.k_mem (q.good.y_mem i)).1
  rw [q.good.k_end] at hl
  linarith only [q.tol_le,q.scale.1,hx,(abs_le.mp hk).2,hl]

theorem Anchor.safe_a (q : Anchor l A a b u v tol) : Safe l a :=
  q.safe_at false ⟨by linarith only [q.left.1],by linarith only [q.left.2]⟩ q.l_close

theorem Anchor.safe_b (q : Anchor l A a b u v tol) : Safe l b :=
  q.safe_at true ⟨by linarith only [q.right.1],by linarith only [q.right.2]⟩ q.r_close

theorem wr_eq {t : ℝ} (hq : 0 < Q t) (hk : K t < 0) (c w : ℝ) :
    wr t c w = (w-corrected c t)*(Chart.m*Q t^2*K t) := by
  unfold wr corrected R
  field_simp [Chart.m_pos.ne',hk.ne,show Late77.K t ≠ 0 from hk.ne]
  ring

theorem wall_shift (q : Anchor l A a b u v tol) (hc : |c| ≤ 10) :
    |(∫ t in a..b, tau l*corrected c t)-tau l*(∫ t in x false l..x true l, R t)| ≤
      2*10^11*tol := by
  have hl : tau l ≤ 1 := by linarith only [q.scale.2]
  have hx := q.good.endpoint_safe false
  have hy := q.good.endpoint_safe true
  have ha := q.safe_a.corrected_bound hx hl hc
  rw [abs_sub_comm] at ha
  have hb := hy.corrected_bound q.safe_b hl hc
  rw [← q.good.corrected_eq c,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (q.safe_a.corrected_int c hx)
      (hx.corrected_int c q.safe_b),
    ← intervalIntegral.integral_add_adjacent_intervals (hx.corrected_int c hy)
      (hy.corrected_int c q.safe_b),
    show ∀ x y z : ℝ, x+(y+z)-y=x+z by intros; ring]
  exact (plus ha hb).trans (by linarith only [q.l_close,q.r_close])

theorem wall_model (q : Anchor l A a b u v tol) (p : WallPanel tol a b c pw) :
    |tau l*d a b*(∫ t in (-1:ℝ)..1, pw t)-(∫ t in a..b, tau l*corrected c t)| ≤ 2*tol := by
  have hab : a ≤ b := by linarith only [q.left.2,q.right.1]
  have hc : |d a b| ≤ 1 := by
    rw [abs_le]
    unfold d
    constructor <;> linarith only [q.left.1,q.right.2,hab]
  have hf : ContinuousOn (fun t => tau l*corrected c t) (Icc a b) := by
    intro t ht
    have hs := q.safe_a.seg q.safe_b ht
    exact ((corrected_cont c (Qp hs.1) hs.kn).const_mul _).continuousWithinAt
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      |tau l*d a b*pw t-d a b*(tau l*corrected c (X a b t))| ≤ tol := by
    let s := X a b t
    have hs := q.safe_a.seg q.safe_b (X_mem hab ht)
    have hr := p.res t ht
    rw [wr_eq (Qp hs.1) hs.kn] at hr
    have hk : 2 ≤ Chart.m*Q s^2 := by
      have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 8/10 by norm_num) (Q_both hs.1).1 2
      exact le_trans (by norm_num) (mul_le_mul Chart.m_bounds.1.le hsq (by norm_num) Chart.m_pos.le)
    have hd : tau l ≤ -(Chart.m*Q s^2*K s) := by
      have hm := mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hs.kn.le)
      linarith only [hs.2,hm]
    have hk' : Chart.m*Q s^2*K s ≤ 0 := neg_nonneg.mp ((tau_pos _).le.trans hd)
    rw [abs_mul,abs_of_nonpos hk'] at hr
    rw [show tau l*d a b*pw t-d a b*(tau l*corrected c s) =
      d a b*((pw t-corrected c s)*tau l) by ring,abs_mul,abs_mul,abs_of_pos (tau_pos _)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (tau_pos _).le) hc).trans
      ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans hr)
  have hh := Wide77.panel_error hab (p.cont.const_mul (tau l*d a b)) hf he
  rw [← intervalIntegral.integral_const_mul,abs_sub_comm]
  exact hh

end
end PK77

/-! # The wall panel and the two marker terms -/
namespace PK77
noncomputable section
open Quartic77.Fixed Set WallSize Late77.ArcSize
open Late77 (B WallPanel)
open Wide77 (d)
set_option autoImplicit false
variable {l A left right sr sl c tol jr jl : ℝ} {pw : ℝ → ℝ}

private theorem marker_error (q : Anchor l A left right sr sl tol) (i : Bool)
    {j x₀ y₀ : ℝ} (hx₀ : x₀ ∈ band) (hy₀ : y₀ ∈ Icc (0:ℝ) 1)
    (hx : |x₀-x i l| ≤ 10^4*tol) (hq : |Q x₀-zz (b l) A y₀| ≤ tol)
    (hj : |j-JJ (b l) A y₀| ≤ tau l*tol/2) :
    |j*B x₀-J l (y i l)*B (x i l)| ≤ 10^11*tol := by
  have h := q.good
  have ht := q.tol_pos.le
  have hl := h.y_mem i
  have hQ := Step.dist (convex_Icc _ _) (fun _ ht => (qjet ht).step) hx₀ (h.x_mem i)
  have hB := Step.dist (convex_Icc _ _) (fun _ ht => (Bjet ht).step) hx₀ (h.x_mem i)
  have ha : A ≤ b l := by linarith only [q.low.2,q.turn.1]
  have hm := zz_mem ha hy₀
  have hh : |JJ (b l) A y₀-J l (y i l)| ≤ 4000*|zz (b l) A y₀-z l (y i l)| :=
    power_dist (y:=z l (y i l)) ⟨by linarith only [hm.1,q.low.1],hm.2⟩
      ⟨by linarith only [(h.z_bounds hl).1],(h.z_mem hl).2⟩
  rw [h.marks] at hh
  rw [abs_sub_comm] at hq
  have hu : |j-J l (y i l)| ≤ 10^8*tol := by
    linarith only [hh,hj,hQ,hx,hq,ht,mul_le_mul_of_nonneg_right q.scale.2.le ht,
      abs_sub_le (zz (b l) A y₀) (Q x₀) (Q (x i l)),
      abs_sub_le j (JJ (b l) A y₀) (J l (y i l))]
  have he : |J l (y i l)| ≤ 1 := by rw [abs_of_pos (J_pos _ _)]; exact h.J_le_one hl
  rw [show j*B x₀-J l (y i l)*B (x i l) =
    (j-J l (y i l))*B x₀+J l (y i l)*(B x₀-B (x i l)) by ring]
  exact (plus (prod hu (Bjet hx₀).val) (prod he hB)).trans (by linarith only [hx,ht])

theorem wall_error (q : Anchor l A left right sr sl tol) (p : WallPanel tol left right c pw)
    (hr : |jr-JJ (b l) A sr| ≤ tau l*tol/2) (hl : |jl-JJ (b l) A sl| ≤ tau l*tol/2) :
    |tau l*d left right*(∫ t in (-1:ℝ)..1, pw t) + jr*B right - jl*B left - wall l| ≤
      10^19*tol := by
  have h1 := marker_error q true q.safe_b.1
    ⟨by linarith only [q.lower.1],by linarith only [q.lower.2]⟩ q.r_close q.rq hr
  have h2 := marker_error q false q.safe_a.1
    ⟨by linarith only [q.upper.1],by linarith only [q.upper.2]⟩ q.l_close q.lq hl
  have h3 := wall_model q p
  have h4 := wall_shift q p.magnitude
  unfold wall
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,q.tol_pos]


end
end PK77

/-! # Integer sign test for the exterior peak integrals

Both branches use the common denominator m Q(left) Q(right).
The full contour reverses the sign of the three arc integrals.
The cut contour includes the wall and its right minus left boundary term.
-/
namespace PK77.Cert
open Quartic77.Fixed MidChord.Poly MidChord.Poly.Model
open Mid77.Check (qv qv_fit)
open Late77.Cert (WallData denM denR den_fit den_upper bnum bnum_fit signed_lower)
set_option autoImplicit false

def netM (full : Bool) (b0 : ℤ) (wd : WallData) (jr jl x y z : ℤ) :=
  let arcs := literal x + literal y + literal z
  if full then denM wd * (-arcs) else
    let left := literal wd.a
    let right := literal wd.b
    let wallInt := half * (literal wd.integral * literal 1)
    denM wd * (arcs + tauM b0 * wallInt) +
      literal jr * qv left * bnum right - literal jl * qv right * bnum left

def score (full : Bool) (b0 : ℤ) (wd : WallData) (jr jl x y z i : ℤ) (mag : ℕ) : ℤ :=
  let f := netM full b0 wd jr jl x y z
  2*(i*atZ f.p 0 - f.err)*10^mag - 3*(denM wd).atSize 0

noncomputable section
def estimate (full : Bool) (b0 : ℤ) (wd : WallData) (jr jl x y z : ℤ) :=
  let arcs := val x + val y + val z
  if full then -arcs else arcs +
    (tau (ell b0) * ((wd.integral:ℝ)/(2*(S:ℝ)^2)) +
      val jr * Late77.B (val wd.b) - val jl * Late77.B (val wd.a))

private theorem zero_ok : |(0:ℝ)| ≤ 1 := by norm_num

private theorem wallInt_fit (wd : WallData) :
    Fits 0 (half * (literal wd.integral * literal 1)) ((wd.integral:ℝ)/(2*(S:ℝ)^2)) := by
  rw [show (wd.integral:ℝ)/(2*(S:ℝ)^2) = (1/2:ℝ)*(val wd.integral * val 1) by
    simp only [val, Int.cast_one]; ring]
  exact half_fits.mul ((literal_fits wd.integral).mul (literal_fits 1) zero_ok) zero_ok

variable {full : Bool} {b0 jr jl x y z i : ℤ} {wd : WallData} {mag : ℕ}

theorem net_fit (ht : 0 < tauR b0) (ha : 0 < Q (val wd.a)) (hb : 0 < Q (val wd.b)) :
    Fits 0 (netM full b0 wd jr jl x y z) (denR wd * estimate full b0 wd jr jl x y z) := by
  have hs := ((literal_fits (t:=0) x).add (literal_fits y)).add (literal_fits z)
  cases full
  · have ha' := literal_fits (t:=0) wd.a
    have hb' := literal_fits (t:=0) wd.b
    have hw := (tauM_fit ht zero_ok).mul (wallInt_fit wd) zero_ok
    have hp := (den_fit wd).mul (hs.add hw) zero_ok
    have hr := ((literal_fits jr).mul (qv_fit zero_ok ha') zero_ok).mul
      (bnum_fit zero_ok hb' hb.ne') zero_ok
    have hl := ((literal_fits jl).mul (qv_fit zero_ok hb') zero_ok).mul
      (bnum_fit zero_ok ha' ha.ne') zero_ok
    simp only [netM, estimate, Bool.false_eq_true, if_false]
    convert (hp.add hr).sub hl using 1
    unfold denR
    ring
  · exact (den_fit wd).mul hs.neg zero_ok

theorem signed_estimate (ht : 0 < tauR b0) (ha : 0 < Q (val wd.a)) (hb : 0 < Q (val wd.b))
    (hi : |i| = 1) (hs : 0 < score full b0 wd jr jl x y z i mag) :
    (3/2)/10^mag < (i:ℝ)*estimate full b0 wd jr jl x y z := by
  let f := netM full b0 wd jr jl x y z
  let E := estimate full b0 wd jr jl x y z
  have hd : 0 < denR wd := mul_pos (mul_pos Chart.m_pos ha) hb
  have hh : 0 < (10:ℝ)^mag := by positivity
  have hl : ((i*atZ f.p 0 - f.err : ℤ):ℝ) ≤ (S:ℝ)*((i:ℝ)*(denR wd * E)) :=
    signed_lower (net_fit ht ha hb) hi
  have hn : 3*(denM wd).atSize 0 < 2*(i*atZ f.p 0 - f.err)*10^mag := sub_pos.mp hs
  have he : (3:ℝ)*(denM wd).atSize 0 < 2*((i*atZ f.p 0 - f.err:ℤ):ℝ)*10^mag := by
    exact_mod_cast hn
  apply (div_lt_iff₀ hh).mpr
  apply lt_of_mul_lt_mul_left _ (mul_nonneg Sp.le hd.le)
  change (S:ℝ)*denR wd * (3/2) < (S:ℝ)*denR wd * ((i:ℝ)*E * 10^mag)
  linarith only [he, den_upper wd, mul_le_mul_of_nonneg_right hl hh.le]


end
end PK77.Cert

/-! # Statements certifying each peak integral -/
namespace PK77.Cert
open MidChord.Poly.Model (val)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

structure Evidence (full : Bool) (b0 a0 l0 r0 sr0 sl0 : ℤ) (digits mag : ℕ) (i : ℤ) : Prop where
  anchor : Anchor (ell b0) (val a0) (val l0) (val r0) (val sr0) (val sl0) (1/10^digits)
  signed : 1/10^mag < (i:ℝ)*N full (ell b0)

end PK77.Cert

/-! # Certifying a probe from the three panel sums and its integer score -/
namespace PK77.Cert
open MidChord.Poly MidChord.Poly.Model
open Late77.Cert (WallData)
noncomputable section
set_option autoImplicit false

variable {full : Bool} {wd : WallData} {b0 a0 sr0 sl0 jr0 jl0 j10 x y z i : ℤ}
  {digits mag n m k : ℕ}

private theorem budget (hg : mag+20 ≤ digits) : 4*10^19*(1/10^digits:ℝ) ≤ (1/2)/10^mag := by
  have he : (10:ℝ)^(mag+20) ≤ 10^digits := pow_le_pow_right₀ (by norm_num) hg
  rw [pow_add] at he
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he,show 0 ≤ (10:ℝ)^mag by positivity]

variable
  (P : Probe b0 a0 wd.a wd.b sr0 sl0 jr0 jl0 j10 digits)
  (hw : full = false → wd.Valid digits)
  (hp : Sum b0 a0 digits true n 0 sr0 S jr0 x)
  (hq : Sum b0 a0 digits full m sr0 sl0 jr0 jl0 y)
  (hr : Sum b0 a0 digits true k sl0 S jl0 j10 z)
  (hc : n+m+k ≤ 1000)
include P hw hp hq hr hc

theorem estimate_error :
    Anchor (ell b0) (val a0) (val wd.a) (val wd.b) (val sr0) (val sl0) (1/10^digits) ∧
    |estimate full b0 wd jr0 jl0 x y z - N full (ell b0)| ≤ 4*10^19*(1/10^digits) := by
  have hp' := hp.initial
  unfold Sum at hq hr
  rw [show val S = 1 from div_self Sp.ne'] at hr
  have hm := Panel.markers P.initial hp' hq hr hc
  have h := P.anchor hm.1 hm.2.1 hm.2.2
  refine ⟨h,?_⟩
  have he := Panel.error h hp' hq hr hc
  rw [N_eq full h.good]
  cases full
  · have hf := wall_error h (wd.panel (hw rfl)) hm.1 hm.2.1
    rw [mul_assoc,wd.int_eq] at hf
    simp only [estimate,Bool.false_eq_true,if_false] at he ⊢
    rw [add_sub_add_comm]
    exact (Cap77.Geom.plus he hf).trans_eq (by ring)
  · simp only [estimate,if_true,add_zero] at he ⊢
    linarith only [he,h.tol_pos]

/-- The three endpoint checks first establish the anchor and the
nearby genuine contacts. The positive score exceeds three halves of the
requested margin, enough to absorb all analytic errors. -/
theorem checked (hi : |i| = 1) (hg : mag+20 ≤ digits)
    (hs : 0 < score full b0 wd jr0 jl0 x y z i mag) :
    Evidence full b0 a0 wd.a wd.b sr0 sl0 digits mag i := by
  obtain ⟨h,he⟩ := estimate_error P hw hp hq hr hc
  have ha : 0 < Q (val wd.a) := Qp ⟨by linarith only [h.left.1],by linarith only [h.left.2]⟩
  have hb : 0 < Q (val wd.b) := Qp ⟨by linarith only [h.right.1],by linarith only [h.right.2]⟩
  have ht := signed_estimate P.ht ha hb hi hs
  have hu : |(i:ℝ)| = 1 := by exact_mod_cast hi
  have hv : |(i:ℝ)*estimate full b0 wd jr0 jl0 x y z - (i:ℝ)*N full (ell b0)| ≤ (1/2)/10^mag := by
    rw [← mul_sub,abs_mul,hu,one_mul]
    exact he.trans (budget hg)
  rw [show (3/2)/(10:ℝ)^mag = (3/2)*(1/10^mag) by ring] at ht
  rw [show (1/2)/(10:ℝ)^mag = (1/2)*(1/10^mag) by ring] at hv
  exact ⟨h,by linarith only [ht,(abs_le.mp hv).2]⟩

theorem signed (hi : |i| = 1) (hg : mag+20 ≤ digits)
    (hs : 0 < score full b0 wd jr0 jl0 x y z i mag) :
    1/10^mag < (i:ℝ)*N full (ell b0) :=
  (checked P hw hp hq hr hc hi hg hs).signed


end
end PK77.Cert
