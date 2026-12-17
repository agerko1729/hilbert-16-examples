import Quartic77.Upper.Detect.Exit
import Quartic77.Upper.Detect.Across
import Quartic77.Upper.Detect.Pulse

/-! Each active wall segment is traversed at most once per period. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i j : Bool}
theorem sign_sq (i : Bool) : sign i ^2 = 1 := by cases i <;> norm_num [sign]
theorem sign_nz (i : Bool) : sign i ≠ 0 := by cases i <;> norm_num [sign]

theorem interior_sign {u v w h s : ℝ} (hu : 0 < s*(u-h)) (hv : 0 < s*(v-h)) (hw : w ∈ uIcc u v) :
    0 < s*(w-h) := by
  rcases mem_uIcc.mp hw with hh|hh <;> rcases le_total 0 s with hp|hp
  · exact hu.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hh.1 _) hp)
  · exact hv.trans_le (mul_le_mul_of_nonpos_left (sub_le_sub_right hh.2 _) hp)
  · exact hv.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hh.1 _) hp)
  · exact hu.trans_le (mul_le_mul_of_nonpos_left (sub_le_sub_right hh.2 _) hp)
theorem same_dir {u v s : ℝ} (h : 0 < u*v) (hv : 0 < s*u) : 0 < s*v := by
  rcases mul_pos_iff.mp h with ⟨hu,hp⟩|⟨hu,hp⟩
  · exact mul_pos (pos_of_mul_pos_left hv hu.le) hp
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hv hu.le) hp

def Face (l : ChartLoop Γ) (i : Bool) := ∀ t,0 < sign i*L (l.y t)
theorem face_exists (l : ChartLoop Γ) : ∃ i,Face l i :=
  signs (l.toLoop.continuous.snd.add continuous_const) l.off
theorem Face.val (s : Face l i) (t : ℝ) : sign i*L (l.y t)=|L (l.y t)| :=
  Clear.signed (sign_sq i) _ (s t).le

open Classical in
def wallTrigger (l : ChartLoop Γ) (F : ℝ) (i j : Bool) (t : ℝ) :=
  if active F j then min (clip-sign i*L (l.y t)) (sign j*l.x t) else -1

variable (h : Track l F) (s : Face l i)
include h s
local notation "g" => wallTrigger l F i j

theorem wall_nonneg {t : ℝ} (ht : 0 ≤ g t) :
    active F j ∧ |L (l.y t)| ≤ clip ∧ 0 < sign j*l.x t := by
  unfold wallTrigger at ht
  split_ifs at ht with hv
  swap
  · linarith only [ht]
  rw [le_min_iff,s.val] at ht
  have hu := sub_nonneg.mp ht.1
  have hz := abs_pos.mp ((by norm_num : (0:ℝ) < 1/100).trans_le ((h.point t).away hu))
  exact ⟨hv,hu,lt_of_le_of_ne ht.2 (mul_ne_zero (sign_nz j) hz).symm⟩

theorem wall_zero {t : ℝ} (ht : g t=0) :
    |L (l.y t)|=clip ∧ 0 < (l.x t-top j)*(l.V t).2 ∧ deriv g t= -sign i*(l.V t).2 := by
  obtain ⟨ha,hb,hj⟩ := wall_nonneg h s ht.ge
  have he : |L (l.y t)|=clip := by
    by_contra! hu
    rw [wallTrigger,if_pos ha,s.val] at ht
    exact (lt_min (sub_pos.mpr (lt_of_le_of_ne hb hu)) hj).ne' ht
  have hv := (h.point t).through hb hj ha (tiny.trans he.ge)
  refine ⟨he,?_,?_⟩
  · rw [(xyspd l t).2,←mul_div_assoc]
    exact div_pos hv (sq_pos_of_ne_zero (l.off t))
  have hd : HasDerivAt (fun u => clip-sign i*L (l.y u)) (-sign i*(l.V t).2) t := by
    apply ((((second_der (l.der t)).add_const d).const_mul (sign i)).const_sub clip).congr_deriv
    ring
  have hi : clip-sign i*L (l.y t) < sign j*l.x t := by rw [s.val,he,sub_self];exact hj
  have he' := hd.continuousAt.eventually_lt ((first_der (l.der t)).const_mul (sign j)).continuousAt hi
  apply (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [he'] with u hu
  rw [wallTrigger,if_pos ha,min_eq_left hu.le]

theorem wall_match_side {t : ℝ} (ht : g t=0) :
    0 < (-sign i*(l.x t-top j))*deriv g t := by
  obtain ⟨_,ha,hb⟩ := wall_zero h s ht
  rw [hb,show (-sign i*(l.x t-top j))*(-sign i*(l.V t).2) = (sign i)^2*((l.x t-top j)*(l.V t).2) by ring,sign_sq,one_mul]
  exact ha

theorem wall_section {t u r : ℝ} (ht : g t=0) (hu : g u=0)
    (hs₁ : 0 < r*(l.x t-top j)) (hs₂ : 0 < r*(l.x u-top j)) : l.z t = l.z u := by
  obtain ⟨ha,_,hj⟩ := wall_nonneg h s ht.ge
  have hv := (wall_nonneg h s hu.ge).2.2
  have he := (wall_zero h s ht).1
  have he' := (wall_zero h s hu).1
  have hy : l.y t = l.y u := by
    have hd := ((s.val t).trans he).trans ((s.val u).trans he').symm
    exact add_right_cancel (mul_left_cancel₀ (sign_nz i) hd)
  have hz (v : ℝ) (h₁ : l.y v=l.y t) (h₂ : l.x v ∈ uIcc (l.x t) (l.x u)) :
      0 < r*(l.V v).2 := by
    have h₃ : 0 < sign j*l.x v := by
      simpa only [sub_zero] using interior_sign (h:=0) (by simpa using hj) (by simpa using hv) h₂
    have h₄ : g v=0 := by rw [wallTrigger,if_pos ha,s.val,h₁,he,sub_self,min_eq_left h₃.le]
    exact same_dir (wall_zero h s h₄).2.1 (interior_sign hs₁ hs₂ h₂)
  have h₃ : (l.y t,l.x t) ∈ range l.toLoop.swap.z := ⟨t,rfl⟩
  have h₄ : (l.y t,l.x u) ∈ range l.toLoop.swap.z := ⟨u,by rw [hy];rfl⟩
  exact Prod.ext (l.toLoop.swap.section_unique ordConnected_uIcc left_mem_uIcc right_mem_uIcc h₃ h₄ hz) hy

theorem trigger_wall (hf : clip < |L (l.y 0)|) : Trigger l.T g := by
  have h₀ : g 0 < 0 := by
    by_contra! hu
    exact hf.not_ge (wall_nonneg h s hu).2.1
  have he : g l.T=g 0 := by unfold wallTrigger ChartLoop.x ChartLoop.y;rw [l.toLoop.ends]
  refine ⟨l.pos,?_,h₀,he.trans_lt h₀,fun t ht => right_ne_zero_of_mul (wall_match_side h s ht).ne',?_⟩
  · unfold wallTrigger
    split_ifs
    · exact (continuous_const.sub (continuous_const.mul (l.toLoop.continuous.snd.add continuous_const))).min
        (continuous_const.mul l.toLoop.continuous.fst)
    · exact continuous_const
  intro t ht u hu ha hb hi
  have inj := l.toLoop.injective 0
  rw [zero_add] at inj
  apply inj (Ioo_subset_Ico_self ht) (Ioo_subset_Ico_self hu)
  have hu := wall_match_side h s ha
  have hv := wall_match_side h s hb
  by_cases hs : 0 < deriv g t
  · exact wall_section h s ha hb (pos_of_mul_pos_left hu hs.le) (pos_of_mul_pos_left hv (hi.mp hs).le)
  have hu' := neg_of_mul_pos_left hu (le_of_not_gt hs)
  have hv' := neg_of_mul_pos_left hv (le_of_not_gt (mt hi.mpr hs))
  exact wall_section (r:=sign i) h s ha hb (by linarith only [hu']) (by linarith only [hv'])
end Detect

end
end Quartic77.Upper
