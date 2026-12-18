import Quartic77.Flow.CCNominalGraph
import Quartic77.Flow.CCTile
import Quartic77.Flow.CCTheta

/-! # A single nominal contour test for the two central charts -/

namespace Center77.Nominal
noncomputable section
open Set Filter Quartic77.Fixed
open scoped Topology
set_option autoImplicit false

local notation "π" => Real.pi
variable {h : ℝ}

/-- Both charts hit the wall maximum at angle π. -/
private theorem mid_hit (j : Bool) (hh : h ∈ Ioo (1/10^37:ℝ) 33) :
    ∃ r ∈ Icc (1/10^42:ℝ) 6, offset j < r ∧ A j false π r = h := by
  have hf : Continuous (fun z : ℝ => z^3) := by fun_prop
  have hmem : h ∈ Icc ((1/10^42:ℝ)^3) (5^3) := by
    constructor <;> linarith only [hh.1,hh.2]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (1/10^42:ℝ) ≤ 5) hf.continuousOn hmem
  have hpos : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have ho : 0 ≤ offset j ∧ offset j ≤ 1 := by cases j <;> norm_num [offset]
  have hF := (Geom.unclip (tile_zero j)).2.2
  simp only [point,mul_zero,add_zero] at hF
  change F j false 0 0 = Quartic77.Fixed.Dyadic.Contact.height xi at hF
  have hB : B j false 0 0 = 0 := by rw [B,hF,xi,Quartic77.Fixed.Dyadic.Contact.contact_eq,sub_self]
  have hY : offset j + (offset j + z) * Real.cos π = -z := by rw [Real.cos_pi]; ring
  have ht : stretch false (-z) = 0 := by
    rw [stretch_nominal,max_eq_right (neg_nonpos.mpr hpos.le)]
    norm_num
  refine ⟨offset j + z,⟨by linarith only [ho.1,hz.1],by linarith only [ho.2,hz.2]⟩,
    by linarith only [hpos],?_⟩
  simp only [A,Real.sin_pi,mul_zero,hY,ht,hB,show et false = 0 from rfl,zero_mul,add_zero]
  linarith only [he]

private def graph (j : Bool) (hh : h ∈ Ioo (1/10^37:ℝ) 33) : Graph j h where
  r := fun s => R j false s h
  smooth s := (R_smooth (j := j) (b := false) (s := s) hh).comp
    (f := fun z : ℝ => (z,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  positive s := lt_trans (by norm_num) (R_mem (j := j) (b := false) (s := s) hh).1
  closed := by simpa only [zero_add] using R_period (j := j) (b := false) (s := 0) hh
  mid := by
    obtain ⟨r,hr,ht,he⟩ := mid_hit j hh
    change offset j + R j false π h * Real.cos π < 0
    rw [R_unique hh hr he,Real.cos_pi]
    linarith only [ht]
  pos s := tile_pos (R_tile (j:=j) (b:=false) (s:=s) hh)
  level s := by
    have hf := (Geom.unclip (R_tile (j:=j) (b:=false) (s:=s) hh)).2.2
    have he := A_R (j:=j) (b:=false) (s:=s) hh
    simp only [A,B,show et false = 0 from rfl,zero_mul,add_zero,hf] at he
    exact he

theorem contacts_exist (hh : h ∈ Ioo (1/10^37:ℝ) 33) : ∃ a b, Contacts h a b :=
  (graph false hh).contacts

theorem contacts (hh : h ∈ Ioo (1/10^37:ℝ) 33) : Contacts h (ends h).1 (ends h).2 := by
  obtain ⟨a,b,hc⟩ := contacts_exist hh
  rw [hc.endpoints]
  exact hc

private theorem H_curve (j : Bool) (hh : h ∈ Ioo (1/10^37:ℝ) 33) (s : ℝ) :
    H j false s h = -(graph j hh).curve.pull s := by
  rw [H_false (j:=j) hh s,(graph j hh).pull_eq]
  dsimp only [Center77.p,Center77.w,X,Y,t,graph,d1]
  ring

def integral (j : Bool) (h : ℝ) := ∫ s in 0..2*π, H j false s h

theorem integral_eq_test (j : Bool) (hh : h ∈ Ioo (1/10^37:ℝ) 33) : integral j h = test h := by
  unfold integral
  rw [intervalIntegral.integral_congr (fun s _ => H_curve j hh s)]
  exact (graph j hh).period

theorem period (j : Bool) (hh : h ∈ Ioo (2/10^37:ℝ) 32) :
    (∫ s in 0..2*π, H j false s h) = test h :=
  integral_eq_test j ⟨lt_trans (by norm_num) hh.1,lt_trans hh.2 (by norm_num)⟩

theorem slope (j : Bool) (hh : h ∈ Ioo (1/10^37:ℝ) 33) : deriv (integral j) h = deriv test h := by
  have he : integral j =ᶠ[𝓝 h] test :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ hx => integral_eq_test j hx)
  exact he.deriv_eq

end
end Center77.Nominal
