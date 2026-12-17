import Quartic75.Medium.UNEnergyData
import Quartic75.Medium.LNEnergyDiff

/-! # Smoothness and derivatives of the deficit on the upper tile -/
namespace Mid75.Upper.Energy
noncomputable section
open Quartic75 Filter Mid75.Upper.Geom
open Mid75.Geom (vi vj)
open Mid75.Energy (line run start run_start)
open scoped Topology

abbrev D := Mid75.Energy.D

def grad (b i : Bool) (X t : ℝ) :=
  -(1/a^2) * (Zi i X t / Z X t + (Data.nu:ℝ) * (Li b i X t / L b X t))

def raw (b : Bool) (X t : ℝ) :=
  (Chart.T-(Real.log (Z X t) + Real.log (L b X t) / Chart.m))/a^2

variable {i b : Bool} {X t : ℝ}

theorem continuous (b : Bool) : Continuous (Function.uncurry (B b)) := by
  have z : Continuous (fun p : ℝ × ℝ => max (91/100) (Z p.1 p.2)) := by
    unfold Z u w point Aux.Q Aux.U Aux.W
    fun_prop
  have l : Continuous (fun p : ℝ × ℝ => max (2/100) (L b p.1 p.2)) := by
    unfold L u w point Mid75.Geom.sl Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  have hz (p : ℝ × ℝ) : max (91/100) (Z p.1 p.2) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hl (p : ℝ × ℝ) : max (2/100) (L b p.1 p.2) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  exact (continuous_const.sub ((z.log hz).add ((l.log hl).div_const Chart.m))).div_const (a^2)

private theorem active (hz : 91/100 < Z X t) (hl : 2/100 < L b X t) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (X,t), 91/100 < Z p.1 p.2 ∧ 2/100 < L b p.1 p.2 := by
  have q : ContinuousAt (fun p : ℝ × ℝ => Z p.1 p.2) (X,t) := by
    unfold Z u w point Aux.Q Aux.U Aux.W
    fun_prop
  have k : ContinuousAt (fun p : ℝ × ℝ => L b p.1 p.2) (X,t) := by
    unfold L u w point Mid75.Geom.sl Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  exact (q.eventually (lt_mem_nhds hz)).and (k.eventually (lt_mem_nhds hl))

theorem unclipped (hz : 91/100 < Z X t) (hl : 2/100 < L b X t) :
    Function.uncurry (B b) =ᶠ[𝓝 (X,t)] Function.uncurry (raw b) := by
  filter_upwards [active hz hl] with p hp
  change B b p.1 p.2 = raw b p.1 p.2
  rw [B,F_formula,max_eq_right hp.1.le,max_eq_right hp.2.le,raw]

theorem smooth (h : tile X t) : ContDiffAt ℝ 2 (Function.uncurry (B b)) (X,t) := by
  have hz := (Zpos h).ne'
  have hl := (Lpos (b:=b) h).ne'
  have hs : ContDiffAt ℝ 2 (Function.uncurry (raw b)) (X,t) := by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => raw b p.1 p.2) (X,t)
    unfold raw Z L Mid75.Geom.sl u w point Aux.Q Aux.K Aux.shift Aux.U Aux.W
    fun_prop (disch := assumption)
  exact hs.congr_of_eventuallyEq (unclipped (inside (b:=b) h).1 (inside (b:=b) h).2)

private theorem du : HasDerivAt (run i X t u) (vi i) (start i X t) := by
  have h : run i X t u = fun s => u X t + vi i*(s-start i X t) := by
    funext s
    cases i <;> simp only [run,line,u,point,Aux.U,start,vi,if_true,
      Bool.false_eq_true,if_false] <;> ring
  rw [h]
  simpa only [mul_one] using
    ((((hasDerivAt_id' (start i X t)).sub_const (start i X t)).const_mul (vi i)).const_add (u X t))

private theorem dw : HasDerivAt (run i X t w) (vj i) (start i X t) := by
  have h : run i X t w = fun s => w X t + vj i*(s-start i X t) := by
    funext s
    cases i <;> simp only [run,line,w,point,Aux.W,start,vj,if_true,
      Bool.false_eq_true,if_false] <;> ring
  rw [h]
  simpa only [mul_one] using
    ((((hasDerivAt_id' (start i X t)).sub_const (start i X t)).const_mul (vj i)).const_add (w X t))

private theorem dZ : HasDerivAt (run i X t Z) (Zi i X t) (start i X t) := by
  have h := Dyadic.ChordForm.Q_deriv (du (i:=i) (X:=X) (t:=t)) (dw (i:=i) (X:=X) (t:=t))
  rw [run_start,run_start] at h
  exact h

private theorem dL : HasDerivAt (run i X t (L b)) (Li b i X t) (start i X t) := by
  have hu := du (i:=i) (X:=X) (t:=t)
  have hw := dw (i:=i) (X:=X) (t:=t)
  have h := Dyadic.ChordForm.K_deriv hu hw
  rw [run_start,run_start] at h
  exact h.add (((hu.const_mul (Data.uU:ℝ)).add (hw.const_mul (Data.uW:ℝ))).const_mul (ep b))

theorem D_B (hz : 91/100 < Z X t) (hl : 2/100 < L b X t) :
    D i (B b) X t = grad b i X t := by
  have hq := (dZ (i:=i) (X:=X) (t:=t)).log (by rw [run_start]; linarith only [hz])
  have hk := (dL (b:=b) (i:=i) (X:=X) (t:=t)).log (by rw [run_start]; linarith only [hl])
  have hd := ((hasDerivAt_const (start i X t) Chart.T).sub
    (hq.add (hk.div_const Chart.m))).div_const (a^2)
  rw [run_start,run_start] at hd
  have h : HasDerivAt (run i X t (raw b)) (grad b i X t) (start i X t) := by
    convert hd using 1
    rw [grad,Mid75.Geom.nu_eq]
    ring
  have he : run i X t (B b) =ᶠ[𝓝 (start i X t)] run i X t (raw b) := by
    have hc : Tendsto (line i X t) (𝓝 (start i X t)) (𝓝 (X,t)) := by
      cases i
      · exact (show ContinuousAt (fun s => (X,s)) t by fun_prop)
      · exact (show ContinuousAt (fun s => (s,t)) X by fun_prop)
    exact (unclipped hz hl).comp_tendsto hc
  rw [D,Mid75.Energy.D_eq]
  exact (h.congr_of_eventuallyEq he).deriv

theorem D_B_tile (h : tile X t) : D i (B b) X t = grad b i X t :=
  D_B (inside (b:=b) h).1 (inside (b:=b) h).2

theorem D_B_near (h : tile X t) :
    Function.uncurry (grad b i) =ᶠ[𝓝 (X,t)] Function.uncurry (D i (B b)) := by
  filter_upwards [active (inside (b:=b) h).1 (inside (b:=b) h).2] with p hp
  exact (D_B hp.1 hp.2).symm

end
end Mid75.Upper.Energy
