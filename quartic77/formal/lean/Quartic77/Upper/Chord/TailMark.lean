import Quartic77.Upper.Chord.WTail
import Quartic77.Upper.Chord.TailWall

/-! # A rational test for the last subintervals -/
namespace Low77.Last
open Set Fine Arc
local notation "D" => _root_.Dyadic.S

def aQ (a : ℤ) : ℚ := a/10^12
def bQ (a : ℤ) : ℚ := a/10^6
def bottom : ℤ := 904000000000
def pole0 : ℤ := 932940742316

def okQ (l s : ℤ) : Prop :=
  0 ≤ l ∧ 6/100 ≤ bQ s ∧ bQ s ≤ 1/10 ∧
    919679/10^6 - (aQ l)^2 ≤ 13043/10^6+935466/10^5*(bQ s)^2
  deriving Decidable

def okWall (r m : ℤ) (h : Cert.Logs) : Prop :=
  let e := intI r r (10^12)
  h.OK e true ∧ (valueI e h).hi ≤ D*m
  deriving Decidable

def checked (l r s m : ℤ) (h : Cert.Logs) : Prop :=
  bottom ≤ r ∧ r ≤ pole0 ∧ okQ l s ∧ okWall r m h ∧ m-1350+190-270000+mark (bQ s) ≤ -1
  deriving Decidable

noncomputable section
variable {F : ℝ} {l r s m : ℤ}

theorem q_test (h : EndBand F) (hl : (aQ l:ℝ) ≤ x true F) (hs : okQ l s) :
    270000-(mark (bQ s):ℝ) ≤ total A false F := by
  have hu := (Rat.cast_le (K:=ℝ)).mpr hs.2.2.2
  have ha := (Rat.cast_le (K:=ℝ)).mpr hs.2.1
  have hb := (Rat.cast_le (K:=ℝ)).mpr hs.2.2.1
  push_cast at ha hb hu
  have hh : (0:ℝ) ≤ aQ l := by
    have ht := hs.1
    unfold aQ;positivity
  apply h.lower _ ha hb
  exact ((upperQ hh hl).trans hu).trans (West.bBoundsAt _).1

theorem wall_test {h : Cert.Logs} (hw : okWall r m h) : wall (aQ r:ℝ) ≤ m := by
  have ha : Fit (intI r r (10^12)) (aQ r:ℝ) := by
    apply intF _ _ _ (by norm_num)
    norm_num [aQ]
  have hs := (value_fit hw.1 ha).2
  apply le_of_mul_le_mul_left _ _root_.Dyadic.S_pos
  exact hs.trans (by exact_mod_cast hw.2)

def test (l r : ℤ) : Prop := ∀ {F}, EndBand F → 1350 ≤ wall (x false F) →
    (aQ l:ℝ) ≤ x true F → x true F ≤ (aQ r:ℝ) → Exact.S F ≤ -1

theorem bound {logs : Cert.Logs} (h : checked l r s m logs) : test l r := by
  intro F hf hv hl hr
  have hp : (aQ r:ℝ) ∈ pole := by
    have hb : (r:ℝ) ≤ 932940742316 := by exact_mod_cast h.2.1
    have ha : (904000000000:ℝ) ≤ r := by exact_mod_cast h.1
    unfold pole aQ;push_cast
    constructor <;>linarith only [ha,hb,ep_strict]
  have hd := wall_mono ⟨hf.right,(interior_of_positive (hf.good.pos true).2).2⟩ hp hr
  have ht := hd.trans (wall_test h.2.2.2.1)
  have hm := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2.2
  push_cast at hm
  rw [S_as_mass hf.good,diff_mass_eq (fun i => As_cont i F)]
  unfold diff
  linarith only [hv,ht,hm,hf.U,q_test hf hl h.2.2.1]

theorem join {m : ℤ} (h : test l m) (g : test m r) : test l r := by
  intro F hf hv hl hr
  rcases le_total (x true F) (aQ m:ℝ) with hm|hm
  · exact h hf hv hl hm
  · exact g hf hv hm hr

theorem last_case (hf : EndBand F) (h : (aQ pole0:ℝ) ≤ x true F) : Exact.S F ≤ -1 := by
  have hl : -(30262/10000:ℝ) ≤ F := by
    have hv := Turn.LogOK.bounds (l:=485) (r:=485) (n:=10000) (u:= -30262) (v:=0) (m:=10000)
      (by decide +kernel) (x:=Real.exp g4) (by push_cast;rw [exp_g4]; exact ⟨le_rfl,le_rfl⟩)
    push_cast at hv
    rw [Real.log_exp] at hv
    linarith only [hf.region.1,hv.1]
  have hh := hf.good.range.1
  have hc := cut_approx hf.good (by linarith only [hl]) (by linarith only [hh,Quartic77.Fixed.Chart.T_ceiling])
    (by
      intro j;cases j
      · exact hf.loc
      · have he := (interior_of_positive (hf.good.pos true).2).2
        rw [abs_of_nonpos (sub_nonpos.mpr he.le)]
        norm_num [aQ,pole0] at h
        linarith only [ep_right.2,h])
  have hs := q_test hf h (s:=62260) (by decide +kernel)
  have hw : (mark (bQ 62260):ℝ) ≤ 270000-28500 := by
    exact_mod_cast (show mark (bQ 62260) ≤ 270000-28500 by decide +kernel)
  have hd (j : Bool) : |(Quartic77.Fixed.Data.g:ℝ)/Q (x j F)| ≤ 100 := by
    have hk := (Arc.q_range (Arc.walls hf.good j)).1
    have ha := gF.range (-1) 1 1 (by decide +kernel)
    rw [abs_div,abs_of_pos (hf.good.pos j).1,div_le_iff₀ (hf.good.pos j).1,abs_le]
    push_cast at ha
    constructor <;>linarith only [ha.1,ha.2,hk]
  rw [Exact.S_eq hf.good]
  change diff cut F - ((Quartic77.Fixed.Data.g:ℝ)/Q (x true F) -
    (Quartic77.Fixed.Data.g:ℝ)/Q (x false F)) + total A true F - total A false F ≤ _
  linarith only [hl,(abs_le.mp hc).2,hs,hw,(abs_le.mp (hd false)).2,(abs_le.mp (hd true)).1,hf.U]

end
end Low77.Last
