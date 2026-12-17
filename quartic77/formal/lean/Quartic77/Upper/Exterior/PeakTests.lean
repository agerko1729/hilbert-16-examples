import Quartic77.Upper.Exterior.MinorLocal
import Quartic77.Upper.Exterior.MinorFall
import Quartic77.Upper.Exterior.UpperCap
import Quartic77.Upper.Exterior.SlopeOrder

/-!
# Exclusion tests above the saddle transition

This module uses only the derived polynomial enclosures in the atlas.
The tables supplying those enclosures are imported separately.
-/
namespace Lower77.Tests
open Quartic77.Fixed Set
open Peak77.Nominal (Positive upper minor)
open Peak77.Whole (height period scale scale_pos D_pos C B)
local notation "D" => Peak77.Whole.D
open Rise (dev dev_pos)
open Box (windows)
open Box.Lower (atlas layout)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {F x y l r : ℝ}

theorem large_lo (ht : Turns F x y) (ho : F ≤ -1/2) : upper F x y < -dev := by
  have he := Peak77.Whole.below (ho.trans Peak77.Whole.low_bound)
  have hp := Peak77.Whole.period_eq ht
  have hs := Peak77.Whole.scale_le (ho.trans (by norm_num))
  have hg : dev < D^2 := Peak77.Whole.D_Huge _ (by decide)
  by_contra! hh
  have h₁ := mul_le_mul_of_nonneg_left hh (scale_pos F).le
  linarith only [hp,he,h₁,hg,mul_le_of_le_one_left dev_pos.le hs]

theorem large_hi (ht : Turns F x y) (ho : Wall.start ≤ F) (hn : F ≤ 0)
    (hu : height F + D^6 ≤ B C) : dev < upper F x y := by
  have hl := PK77.upper.launch ⟨le_rfl,(PK77.upper.windows 0).2.1.le⟩
  have hh : Peak77.Whole.high ≤ F := by
    have hm : 5/10^6 < PK77.upper.lo 0 := hl.1
    unfold Peak77.Whole.high
    unfold Wall.start at ho
    linarith only [hm,ho]
  have he := Peak77.Whole.above hh (pow_pos D_pos 6) (pow_le_one₀ D_pos.le Peak77.Whole.D_le) hu
  rw [show (D^6)^2*D^3=D^15 by ring] at he
  have hp := Peak77.Whole.period_eq ht
  have hg : dev < D^15 := Peak77.Whole.D_Huge _ (by decide)
  by_contra! ha
  have h₁ := mul_le_mul_of_nonneg_left ha (scale_pos F).le
  linarith only [hp,he,h₁,hg,mul_le_of_le_one_left dev_pos.le (Peak77.Whole.scale_le hn)]

theorem plus_major (ht : Turns F x y) (hw : Positive F l r) (hf : -303284/100000 ≤ F) :
    upper F x y + minor F l r < -dev := by
  have hg : -304/100 ≤ F := by linarith only [hf]
  have h₁ := large_lo ht (Wall.Plus.low hw hg)
  have h₂ := Wall.Plus.small hw hg
  linarith only [h₁,h₂,pow_pos (sub_pos.mpr hw.order) 3]

theorem plus_minor (hw : Positive F l r) (hf : -303284/100000 ≤ F) (hp : (1/10:ℝ)^10000 ≤ r-l) :
    minor F l r < -dev := by
  have h₂ := Wall.Plus.small hw (by linarith only [hf])
  have he : dev < 1*(r-l)^3/6 := Wall.cubic_dev (by norm_num) hp
  linarith only [he,h₂]

theorem local_lower (hw : Contacts F l r) (hf : Wall.start ≤ F) :
    1/10^6*(r-l)^3/6 ≤ minor F l r :=
  Wall.lower_cap hw (Wall.limits hw.left (hw.order.trans hw.neg) (hf.trans_eq hw.lo.symm))
    (Wall.limits hw.right hw.neg (hf.trans_eq hw.hi.symm))

theorem start_lower : dev < cap Wall.start := by
  have hw := (nearby Wall.start_mem).1.contacts
  have h₁ := local_lower hw le_rfl
  have h₂ := Wall.wide hw le_rfl
  have h₃ : (1/10:ℝ)^10000 ≤ 1/10000 := by
    rw [show (1:ℝ)/10000=(1/10)^4 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  exact (Wall.cubic_dev (c:=1/10^6) (by norm_num) (h₃.trans h₂)).trans_le h₁

theorem strip (hf : -303284/100000 ≤ F) (hp : F ≤ Wall.start) : h F ∈ Peak77.Scalar.strip false := by
  change 4/10^6 < Peak77.F0-F ∧ Peak77.F0-F < 293/100
  unfold Wall.start at hp
  constructor <;> linarith only [hp,hf,Box.F0fit.2]

theorem minus_minor (hA : atlas.Sound) (hw : Contacts F l r) (hf : -303284/100000 ≤ F)
    (hp : (1/10:ℝ)^10000 ≤ r-l) : dev < minor F l r := by
  rcases le_total Wall.start F with ho|ho
  · exact (Wall.cubic_dev (c:=1/10^6) (by norm_num) hp).trans_le (local_lower hw ho)
  have hz := strip hf ho
  have he := propagate hz Wall.start_mem ho start_lower (fun _ ht =>
    layout.falling hA (Rise.within hz Wall.start_mem ht))
  change dev < minor F (Peak77.Nominal.contacts F).1 (Peak77.Nominal.contacts F).2 at he
  rwa [hw.eq] at he

theorem minus_major (hA : atlas.Sound) (ht : Turns F x y) (hw : Contacts F l r)
    (hf : -303284/100000 ≤ F) (hn : F ≤ 0) (hu : height F + D^6 ≤ B C)
    (he : |upper F x y + minor F l r| ≤ dev) :
    ∃ i, h F ∈ Icc (windows.lo i) (windows.hi i) := by
  rcases le_total Wall.start F with ho|ho
  · have h₁ := large_hi ht ho hn hu
    have h₂ := local_lower hw ho
    linarith only [h₁,h₂,(abs_le.mp he).2,pow_pos (sub_pos.mpr hw.order) 3]
  rw [split ht hw,abs_neg] at he
  exact layout.locate hA (strip hf ho) he

end
end Lower77.Tests
