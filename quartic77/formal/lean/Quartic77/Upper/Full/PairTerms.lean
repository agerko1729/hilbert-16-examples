import Quartic77.Upper.Full.BroadTrace
import Quartic77.Upper.Full.PairAtoms

/-! Algebraic perturbation estimates for the three residual equations. -/
namespace Whole77.Broad.Site
noncomputable section
set_option autoImplicit false
variable {t h x y κ : ℝ} (H : Site h t x y κ) {dx dy ax ay bx byy f : ℝ} {l : Label}
include H
theorem den :
    Pair κ 12008 ((k h).den t x) ((k h).den t y) := by
  have hv := (((H.zm).mul (H.J)).mul (H.K)).add ((H.L).mul (H.Q))
  exact hv.mono H.nn (by norm_num)
theorem U :
    Pair κ 4 ((k h).U t x) ((k h).U t y) := by
  have hv := (H.v).mul (H.B1)
  exact hv.mono H.nn (by norm_num)
theorem W :
    Pair κ 4 ((k h).W t x) ((k h).W t y) := by
  have hv := (H.v).mul (H.B2)
  exact hv.mono H.nn (by norm_num)
theorem X :
    Pair κ 16 ((k h).X t x) ((k h).X t y) := by
  have hv := ((H.zc).mul (H.U)).add ((H.ze).mul (H.W))
  exact hv.mono H.nn (by norm_num)
theorem Y :
    Pair κ 16 ((k h).Y t x) ((k h).Y t y) := by
  have hv := ((H.zc).mul (H.W)).sub ((H.ze).mul (H.U))
  exact hv.mono H.nn (by norm_num)
theorem Jd :
    Pair κ 32 ((k h).Jd t 1) ((k h).Jd t 1) := by
  have hv := (H.two).mul (((H.B1).mul (H.B1d)).add ((H.B2).mul (H.B2d)))
  exact hv.mono H.nn (by norm_num)
theorem Ld :
    Pair κ 832 ((k h).Ld t 1) ((k h).Ld t 1) := by
  have hv := (H.two).mul ((((H.zp).mul (H.B1)).mul (H.B1d)).add (((H.zq).mul (H.B2)).mul (H.B2d)))
  exact hv.mono H.nn (by norm_num)
theorem shift :
    Pair κ 1600 ((k h).shift t x) ((k h).shift t y) := by
  have hv := ((H.zuU).mul (H.U)).add ((H.zuW).mul (H.W))
  exact hv.mono H.nn (by norm_num)
theorem os :
    Pair κ 384 ((k h).os t x) ((k h).os t y) := by
  have hv := ((H.zscale).mul (H.Q)).mul (((H.za2).mul (H.W)).sub ((H.za5).mul (H.U)))
  exact hv.mono H.nn (by norm_num)
theorem ou :
    Pair κ 3114 ((k h).ou t x) ((k h).ou t y) := by
  have hv := ((H.os).mul (H.U)).sub (((H.za3).add ((H.za4).mul (H.Q))).add ((H.za5).mul ((H.Q).mul (H.Q))))
  exact hv.mono H.nn (by norm_num)
theorem ow :
    Pair κ 3114 ((k h).ow t x) ((k h).ow t y) := by
  have hv := ((H.os).mul (H.W)).add (((H.za0).add ((H.za1).mul (H.Q))).add ((H.za2).mul ((H.Q).mul (H.Q))))
  exact hv.mono H.nn (by norm_num)
theorem curl :
    Pair κ (10^8) ((k h).curl t x) ((k h).curl t y) := by
  have hv := (((((H.two).mul (H.U)).mul ((H.K).add ((H.zp).mul (H.Q)))).mul (H.ow)).sub ((((H.two).mul (H.W)).mul ((H.K).add ((H.zq).mul (H.Q)))).mul (H.ou))).sub (((H.Q).mul (H.K)).mul (((H.U).mul (((H.two).mul (H.za1)).add (((H.five).mul (H.za2)).mul (H.Q)))).add ((H.W).mul (((H.two).mul (H.za4)).add (((H.five).mul (H.za5)).mul (H.Q))))))
  exact hv.mono H.nn (by norm_num)
theorem D :
    Pair κ 1026 ((k h).D t x) ((k h).D t y) := by
  have hv := ((H.zd).mul (H.zd)).sub ((H.zscale).mul ((H.Y).mul (H.Y)))
  exact hv.mono H.nn (by norm_num)
theorem todd :
    Pair κ (10^9) ((k h).todd t x) ((k h).todd t y) := by
  have hv := (H.X).mul ((H.zt1).add (((H.zscale).mul ((H.X).mul (H.X))).mul ((H.zt3).add (((H.zt5).mul (H.zscale)).mul ((H.X).mul (H.X))))))
  exact hv.mono H.nn (by norm_num)
theorem turn (pvd : Pair κ 11 (dx) (dy)) :
    Pair κ (10^7) ((k h).turn t 1 x dx) ((k h).turn t 1 y dy) := by
  have hv := (((H.two).mul (H.den)).mul (pvd)).add ((H.v).mul ((((H.zm).mul (H.Jd)).mul (H.K)).add ((H.Ld).mul (H.Q))))
  exact hv.mono H.nn (by norm_num)
theorem gauge (pAd : Pair κ 2000000 (bx) (byy)) :
    Pair κ (10^14) ((k h).gauge t 1 x bx) ((k h).gauge t 1 y byy) := by
  have hv := (((((H.two).mul (H.Q)).mul (H.K)).mul (H.den)).mul (pAd)).sub (((H.zm).mul (((H.B1).mul (H.B2d)).sub ((H.B2).mul (H.B1d)))).mul (H.curl))
  exact hv.mono H.nn (by norm_num)
theorem Ud (pvd : Pair κ 11 (dx) (dy)) :
    Pair κ 30 ((k h).Ud t 1 x dx) ((k h).Ud t 1 y dy) := by
  have hv := ((pvd).mul (H.B1)).add ((H.v).mul (H.B1d))
  exact hv.mono H.nn (by norm_num)
theorem Wd (pvd : Pair κ 11 (dx) (dy)) :
    Pair κ 30 ((k h).Wd t 1 x dx) ((k h).Wd t 1 y dy) := by
  have hv := ((pvd).mul (H.B2)).add ((H.v).mul (H.B2d))
  exact hv.mono H.nn (by norm_num)
theorem Yd (pvd : Pair κ 11 (dx) (dy)) :
    Pair κ 120 ((k h).Yd t 1 x dx) ((k h).Yd t 1 y dy) := by
  have hv := ((H.zc).mul (H.Wd pvd)).sub ((H.ze).mul (H.Ud pvd))
  exact hv.mono H.nn (by norm_num)
theorem omega (pvd : Pair κ 11 (dx) (dy)) :
    Pair κ (10^8) ((k h).omega t 1 x dx) ((k h).omega t 1 y dy) := by
  have hv := (((H.W).mul (((H.zr0).add ((H.zr1).mul (H.Q))).add ((H.zr2).mul (H.K)))).mul (H.Ud pvd)).add (((H.U).mul (((H.zs0).add ((H.zs1).mul (H.Q))).add ((H.zs2).mul (H.K)))).mul (H.Wd pvd))
  exact hv.mono H.nn (by norm_num)
theorem n0 (pvd : Pair κ 11 (dx) (dy)) :
    Pair κ 373680 ((k h).n0 t 1 x dx) ((k h).n0 t 1 y dy) := by
  have hv := ((H.ou).mul (H.Ud pvd)).add ((H.ow).mul (H.Wd pvd))
  exact hv.mono H.nn (by norm_num)
theorem pole (pA : Pair κ 2000000 (ax) (ay)) (pb : Pair κ 2000 (l.b) (l.b)) :
    Pair κ (10^10) ((k h).pole t x ax l.b) ((k h).pole t y ay l.b) := by
  have hv := ((H.zd).mul ((H.todd).sub (((H.Q).mul (H.K)).mul (pA)))).sub ((H.Y).mul (((H.zt0).add (((H.zg).mul (H.zm)).mul (H.K))).sub (((H.Q).mul (H.K)).mul (pb))))
  exact hv.mono H.nn (by norm_num)
theorem common (pvd : Pair κ 11 (dx) (dy)) (pA : Pair κ 2000000 (ax) (ay)) (pAd : Pair κ 2000000 (bx) (byy)) :
    Pair κ (10^13) ((k h).common t 1 x dx ax bx) ((k h).common t 1 y dy ay byy) := by
  have hv := (((H.K).mul (H.omega pvd)).add (((((H.zgamma).mul (pA)).mul (H.K)).sub (H.shift)).mul (H.n0 pvd))).add (((((H.Q).mul (H.K)).mul (H.shift)).mul (pAd)).mul (H.znu))
  exact hv.mono H.nn (by norm_num)
theorem score (pvd : Pair κ 11 (dx) (dy)) (pA : Pair κ 2000000 (ax) (ay)) (pAd : Pair κ 2000000 (bx) (byy)) (pb : Pair κ 2000 (l.b) (l.b)) (pHd : Pair κ 1000000 (f) (f)) (pV : Pair κ 1 (l.V) (l.V)) (pro : Pair κ 2 (l.ρ) (l.ρ)) (pelev : Pair κ 1 (r h) (r h)) (pleft : Pair κ 10 (l.left h t) (l.left h t)) (pright : Pair κ 10 (l.right h t) (l.right h t)) :
    Pair κ (10^20) ((k h).score t 1 x dx ax bx l.b (r h) l.V l.ρ l.β f) ((k h).score t 1 y dy ay byy l.b (r h) l.V l.ρ l.β f) := by
  have hv := ((((H.Q).mul ((H.K).mul (H.K))).mul (H.D)).mul ((((pleft).mul (pright)).mul (pHd)).add (((((H.one).mul (pelev)).mul (pV)).mul (pro)).mul ((pleft).add (pright))))).sub ((((((H.two).mul (H.D)).mul (H.common pvd pA pAd)).add ((((H.two).mul (H.K)).mul (H.Yd pvd)).mul (H.pole pA pb))).mul (pleft)).mul (pright))
  exact hv.mono H.nn (by norm_num)
end
end Whole77.Broad.Site
