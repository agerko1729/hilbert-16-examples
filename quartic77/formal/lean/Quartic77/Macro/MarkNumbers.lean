import Quartic77.Macro.PrimitiveBounds

namespace Low77.Mid.Prim
open LowChord.Mid.Prim (poly appr)
noncomputable section
set_option maxHeartbeats 900000

theorem mark14 : V (113/10000) ≤ 91000 := by
  have h := (bound (x:=113/10000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inl (by norm_num [hi]))).2
  norm_num [vU,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

theorem mark18 : V (229/10000) ≥ 158200 := by
  have h := (bound (x:=229/10000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inl (by norm_num [hi]))).1
  norm_num [vL,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

theorem mark44 : V (574/10000) ≥ 237200 := by
  have h := (bound (x:=574/10000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inl (by norm_num [hi]))).1
  norm_num [vL,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

theorem mark485 : V (6224/100000) ≤ 241370 := by
  have h := (bound (x:=6224/100000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inl (by norm_num [hi]))).2
  norm_num [vU,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

theorem markU : V (6226/100000) ≤ 241400 := by
  have h := (bound (x:=6226/100000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inl (by norm_num [hi]))).2
  norm_num [vU,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

theorem markV : V (30870/100000) ≤ 270100 := by
  have h := (bound (x:=30870/100000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inr (by norm_num [lo]))).2
  norm_num [vU,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

end
end Low77.Mid.Prim
