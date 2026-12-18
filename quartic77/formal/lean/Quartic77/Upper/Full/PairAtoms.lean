import Quartic77.Upper.Full.BroadShape

/-! Pointwise coefficients for the residual estimates. -/
namespace Whole77.Broad
open Quartic77.Fixed Full77.ArcSize
noncomputable section
set_option autoImplicit false
variable {t h : ℝ}

theorem axes (ht : t∈span) : |(k h).B1 t| ≤ 1 ∧ |(k h).B2 t| ≤ 1 := by
  have hx := (jbounds ht).2
  unfold Rays.J at hx
  rw [cB1,cB2,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [hx,sq_nonneg (rat.B₁ t),sq_nonneg (rat.B₂ t)]
theorem axesd (ht : t∈span) : |(k h).B1d t 1| ≤ 2 ∧ |(k h).B2d t 1| ≤ 2 := by
  have hx := J0_bounds.2
  unfold J0 at hx
  have a : |U0| ≤ 1/2 := by rw [abs_le]; constructor <;> nlinarith only [hx,sq_nonneg W0]
  have b : |W0| ≤ 1/2 := by rw [abs_le]; constructor <;> nlinarith only [hx,sq_nonneg U0]
  have ha : |(0:ℝ)-2*1| ≤ 2 := by norm_num
  have hb : |(2:ℝ)*1| ≤ 2 := by norm_num
  exact ⟨(prod (plus (prod a (abs_le.mpr ht)) b) ha).trans (by norm_num),
    (prod (minus a (prod b (abs_le.mpr ht))) hb).trans (by norm_num)⟩

theorem jsize (ht : t∈span) : |(k h).J t| ≤ 1 := by
  rw [cJ,abs_of_pos (rat_good.pos t)];linarith only [(jbounds ht).2]
theorem lsize (ht : t∈span) : |(k h).L t| ≤ 4 := by
  rw [cL,abs_of_pos (rat_good.L_pos t)]
  have hh := (div_lt_iff₀ (rat_good.pos t)).mp (rat_good.C_bounds t).2
  linarith only [hh,(jbounds ht).2]

abbrev Pair := Cap75.PairBound
structure Site (h t x y κ : ℝ) : Prop where
  hx : Shape h t x
  hy : Shape h t y
  nn : 0 ≤ κ
  v : Pair κ 2 x y
  Q : Pair κ 1 ((k h).Q t x) ((k h).Q t y)
  K : Pair κ 1 ((k h).K t x) ((k h).K t y)

theorem scale_abs (hh : h∈strip) : |(k h).scale| ≤ 1 := by
  change |1-r h| ≤ 1
  rw [abs_le];constructor <;> linarith only [hcompressed hh,(range hh).2.2.1]

theorem relation {x y δ κ : ℝ} (hx : Shape h t x) (hy : Shape h t y)
    (hg : |x-y| ≤ δ) (hr : 200*δ ≤ κ) : Site h t x y κ := by
  have hd := (abs_nonneg _).trans hg
  have hk : δ ≤ κ := by linarith only [hr,hd]
  have he : Pair δ 2 x y := by
    refine ⟨?_,?_,by linarith only [hd,hg]⟩ <;> rw [abs_le] <;> constructor <;>
      linarith only [hx.vlo,hx.vhi,hy.vlo,hy.vhi]
  have hs := Cap75.PairBound.equal hd (scale_abs hx.height)
  have hv := hs.mul (he.mul he)
  have h₁ := Cap75.PairBound.equal hd (show |(1:ℝ)| ≤ 1 by norm_num)
  have hq := (h₁.sub (hv.mul (Cap75.PairBound.equal hd (jsize (h:=h) hx.dir)))).close
  have hl := (h₁.sub (hv.mul (Cap75.PairBound.equal hd (lsize (h:=h) hx.dir)))).close
  refine ⟨hx,hy,hd.trans hk,he.enlarge hk,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [abs_of_pos hx.qpos];exact hx.conics.2.1
  · rw [abs_of_pos hy.qpos];exact hy.conics.2.1
  · unfold Coeff.Q Coeff.sq; linarith only [hq,hr,hd]
  · rw [abs_of_pos hx.kpos];exact hx.conics.2.2.2
  · rw [abs_of_pos hy.kpos];exact hy.conics.2.2.2
  · unfold Coeff.K Coeff.sq; linarith only [hl,hr,hd]

namespace Site
variable {x y κ : ℝ} (H : Site h t x y κ)
include H

theorem const {a b : ℝ} (ha : |a| ≤ b) : Pair κ b a a := Cap75.PairBound.equal H.nn ha
theorem two : Pair κ 2 2 2 := H.const (by norm_num)
theorem five : Pair κ 5 5 5 := H.const (by norm_num)
theorem one : Pair κ 1 1 1 := H.const (by norm_num)
theorem zm : Pair κ 3000 (k h).m (k h).m := H.const m_size
theorem znu : Pair κ 1 (k h).nu (k h).nu := H.const (by
  change |Chart.m⁻¹| ≤ 1
  rw [abs_of_pos (inv_pos.mpr Chart.m_pos),←one_div,div_le_one Chart.m_pos]
  linarith only [Chart.m_bounds.1])
theorem zp : Pair κ 13 (k h).p (k h).p := H.const (by change |(Data.p:ℝ)| ≤ _;exact_mod_cast Data.p_size)
theorem zq : Pair κ 13 (k h).q (k h).q := H.const (by change |(Data.q:ℝ)| ≤ _;exact_mod_cast Data.q_size)
theorem zc : Pair κ 1 (k h).c (k h).c := H.const (by change |(Data.c:ℝ)| ≤ _;exact_mod_cast Data.c_size)
theorem ze : Pair κ 1 (k h).e (k h).e := H.const (by change |(Data.e:ℝ)| ≤ _;exact_mod_cast Data.e_size)
theorem zd : Pair κ 1 (k h).d (k h).d := H.const (by change |d| ≤ 1;rw [abs_le];constructor <;> linarith only [d_bounds.1,d_bounds.2])
theorem zscale : Pair κ 1 (k h).scale (k h).scale := H.const (scale_abs H.hx.height)
theorem zgamma : Pair κ 1 (k h).gamma (k h).gamma := H.const (by change |(Data.gamma:ℝ)| ≤ _;exact_mod_cast Data.gamma_size)
theorem zg : Pair κ 6 (k h).g (k h).g := H.const (by change |(Data.g:ℝ)| ≤ _;exact_mod_cast Data.g_size)
theorem za0 : Pair κ 6 (k h).a0 (k h).a0 := H.const (by change |(Data.a0:ℝ)| ≤ _;exact_mod_cast Data.a0_size)
theorem za1 : Pair κ 6 (k h).a1 (k h).a1 := H.const (by change |(Data.a1:ℝ)| ≤ _;exact_mod_cast Data.a1_size)
theorem za2 : Pair κ 6 (k h).a2 (k h).a2 := H.const (by change |(Data.a2:ℝ)| ≤ _;exact_mod_cast Data.a2_size)
theorem za3 : Pair κ 6 (k h).a3 (k h).a3 := H.const (by change |(Data.a3:ℝ)| ≤ _;exact_mod_cast Data.a3_size)
theorem za4 : Pair κ 6 (k h).a4 (k h).a4 := H.const (by change |(Data.a4:ℝ)| ≤ _;exact_mod_cast Data.a4_size)
theorem za5 : Pair κ 6 (k h).a5 (k h).a5 := H.const (by change |(Data.a5:ℝ)| ≤ _;exact_mod_cast Data.a5_size)
theorem zt0 : Pair κ 6 (k h).t0 (k h).t0 := H.const (by change |(Data.t0:ℝ)| ≤ _;exact_mod_cast Data.t0_size)
theorem zt1 : Pair κ 6 (k h).t1 (k h).t1 := H.const (by change |(Data.t1:ℝ)| ≤ _;exact_mod_cast Data.t1_size)
theorem zt3 : Pair κ 6 (k h).t3 (k h).t3 := H.const (by change |(Data.t3:ℝ)| ≤ _;exact_mod_cast Data.t3_size)
theorem zt5 : Pair κ 6 (k h).t5 (k h).t5 := H.const (by change |(Data.t5:ℝ)| ≤ _;exact_mod_cast Data.t5_size)
theorem zuU : Pair κ 100 (k h).uU (k h).uU := H.const (by change |(Data.uU:ℝ)| ≤ _;exact_mod_cast Data.uU_size)
theorem zuW : Pair κ 100 (k h).uW (k h).uW := H.const (by change |(Data.uW:ℝ)| ≤ _;exact_mod_cast Data.uW_size)
theorem zr0 : Pair κ 20000 (k h).r0 (k h).r0 := H.const Full77.CertReal.corr_abs.1
theorem zr1 : Pair κ 20000 (k h).r1 (k h).r1 := H.const Full77.CertReal.corr_abs.2.1
theorem zr2 : Pair κ 20000 (k h).r2 (k h).r2 := H.const Full77.CertReal.corr_abs.2.2.1
theorem zs0 : Pair κ 20000 (k h).s0 (k h).s0 := H.const Full77.CertReal.corr_abs.2.2.2.1
theorem zs1 : Pair κ 20000 (k h).s1 (k h).s1 := H.const Full77.CertReal.corr_abs.2.2.2.2.1
theorem zs2 : Pair κ 20000 (k h).s2 (k h).s2 := H.const Full77.CertReal.corr_abs.2.2.2.2.2

theorem B1 : Pair κ 1 ((k h).B1 t) ((k h).B1 t) := H.const (axes H.hx.dir).1
theorem B2 : Pair κ 1 ((k h).B2 t) ((k h).B2 t) := H.const (axes H.hx.dir).2
theorem B1d : Pair κ 2 ((k h).B1d t 1) ((k h).B1d t 1) := H.const (axesd H.hx.dir).1
theorem B2d : Pair κ 2 ((k h).B2d t 1) ((k h).B2d t 1) := H.const (axesd H.hx.dir).2
theorem J : Pair κ 1 ((k h).J t) ((k h).J t) := H.const (jsize H.hx.dir)
theorem L : Pair κ 4 ((k h).L t) ((k h).L t) := H.const (lsize H.hx.dir)
end Site
end
end Whole77.Broad
