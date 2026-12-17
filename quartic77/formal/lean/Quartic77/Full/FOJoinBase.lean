import Quartic77.Full.FOEnds
import Quartic77.Full.FOValues

/-! # Assembly of six consecutive polynomial panels -/
namespace Full77.Ends
open MidChord.Poly (P plus)
open CertReal (Tree)
set_option autoImplicit false

def total (s t u v w x : Summary) :=
  plus s.moment (plus t.moment (plus u.moment (plus v.moment (plus w.moment x.moment))))

noncomputable section
def panels (A B C D E F : Table.Box) : Tree :=
  .both (.leaf A.real) (.both (.leaf B.real) (.both (.leaf C.real)
     (.both (.leaf D.real) (.both (.leaf E.real) (.leaf F.real)))))

variable {s t u v w x : Summary} {A B C D E F : Table.Box} {k : Table.Label}

theorem score_six (ha : Checked s A) (hb : Checked t B) (hc : Checked u C)
    (hd : Checked v D) (he : Checked w E) (hf : Checked x F) (z : ℝ) :
    (panels A B C D E F).score z = eval (total s t u v w x) z := by
  change (Tree.leaf A.real).score z + ((Tree.leaf B.real).score z + ((Tree.leaf C.real).score z +
    ((Tree.leaf D.real).score z + ((Tree.leaf E.real).score z + (Tree.leaf F.real).score z)))) = _
  rw [ha.score,hb.score,hc.score,hd.score,he.score,hf.score,total,eval_add,eval_add,eval_add,eval_add,eval_add]

theorem valid_six (hk : k.real.Valid)
    (a : A.real.Valid k.real) (b : B.real.Valid k.real) (c : C.real.Valid k.real)
    (d : D.real.Valid k.real) (e : E.real.Valid k.real) (f : F.real.Valid k.real)
    (hA : D.real.Anchor 0) (hL : A.lo = -128) (hR : F.hi = 128)
    (ab : CertReal.Join A.real B.real) (bc : CertReal.Join B.real C.real)
    (cd : CertReal.Join C.real D.real) (de : CertReal.Join D.real E.real)
    (ef : CertReal.Join E.real F.real)
    (odd : ∀ z ∈ CertReal.dom, CertReal.Size CertReal.tol (fun t => A.real.A (-1) t + F.real.A 1 t) z) :
    CertReal.Valid (panels A B C D E F) k.real where
  label := hk
  count := by change 6 ≤ 1000; decide
  first := by change (A.lo:ℝ)/128 = -1; rw [hL]; norm_num
  last := by change (F.hi:ℝ)/128 = 1; rw [hR]; norm_num
  panel := by
    intro P hP
    change P=A.real ∨ P=B.real ∨ P=C.real ∨ P=D.real ∨ P=E.real ∨ P=F.real at hP
    rcases hP with h | h | h | h | h | h <;> subst P <;> assumption
  join := ⟨trivial,⟨trivial,⟨trivial,⟨trivial,⟨trivial,trivial,ef⟩,de⟩,cd⟩,bc⟩,ab⟩
  anchor := ⟨D.real,0,Or.inr (Or.inr (Or.inr (Or.inl rfl))),hA⟩
  odd := odd

theorem claim (h : CertReal.Valid (panels A B C D E F) k.real)
    (hp : ∀ z, (panels A B C D E F).score z = eval Rescale.pCoeffs z)
    (hv : Level.atT k.V 0 = Rescale.vCoeffs) : Rescale.Claim := by
  refine ⟨_,_,h,fun z => (hp z).trans (eval_dyadic _ _),?_⟩
  intro z
  change Level.val k.V 0 z = _
  rw [eval_zero,hv,eval_dyadic]

#print axioms valid_six
#print axioms claim
end
end Full77.Ends
