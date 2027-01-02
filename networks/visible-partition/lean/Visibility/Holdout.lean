module
public import Visibility.ExactStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Holdout
open Astra.Binary
variable {k m : ℕ}

def trainEdge (m : ℕ) (e : Edge k) : Edge (k+m) :=
  ⟨(Fin.castAdd m e.val.1,Fin.castAdd m e.val.2),e.property⟩

def inside (k : ℕ) (e : Edge m) : Edge (k+m) :=
  ⟨(Fin.natAdd k e.val.1,Fin.natAdd k e.val.2),Nat.add_lt_add_left e.property k⟩

def spoke (i : Fin m) (j : Fin k) : Edge (k+m) :=
  ⟨(Fin.castAdd m j,Fin.natAdd k i),show j.val < k+i.val from
    j.isLt.trans_le (Nat.le_add_right _ _)⟩

abbrev Pieces (k m : ℕ) := Edge k ⊕ ((Fin m × Fin k) ⊕ Edge m)

def join : Pieces k m → Edge (k+m) :=
  Sum.elim (trainEdge m) (Sum.elim (fun p => spoke p.1 p.2) (inside k))

theorem join_bijective (k m) : Function.Bijective (join (k := k) (m := m)) := by
  constructor
  · intro a b h
    have hi := congrArg (fun e : Edge (k+m) => e.val.1.val) h
    have hj := congrArg (fun e : Edge (k+m) => e.val.2.val) h
    rcases a with a|a|a <;> rcases b with b|b|b <;>
      simp only [join,Sum.elim_inl,Sum.elim_inr,trainEdge,spoke,inside,
        Fin.val_castAdd,Fin.val_natAdd,Sum.inl.injEq,Sum.inr.injEq] at hi hj ⊢
    all_goals try omega
    · exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
    · exact Prod.ext (Fin.ext (Nat.add_left_cancel hj)) (Fin.ext hi)
    · exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel hi))
        (Fin.ext (Nat.add_left_cancel hj)))
  · rintro ⟨⟨i,j⟩,h⟩
    change i.val < j.val at h
    by_cases hj : j.val < k
    · exact ⟨.inl ⟨(⟨i.val,h.trans hj⟩,⟨j.val,hj⟩),h⟩,rfl⟩
    let v : Fin m := ⟨j.val-k,by omega⟩
    have hv : Fin.natAdd k v = j := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj))
    by_cases hi : i.val < k
    · exact ⟨.inr (.inl (v,⟨i.val,hi⟩)),Subtype.ext (Prod.ext rfl hv)⟩
    let u : Fin m := ⟨i.val-k,by omega⟩
    have hu : Fin.natAdd k u = i := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
    have hlt : u < v := by change i.val-k < j.val-k; omega
    exact ⟨.inr (.inr ⟨(u,v),hlt⟩),Subtype.ext (Prod.ext hu hv)⟩

def edges (k m : ℕ) : Pieces k m ≃ Edge (k+m) := Equiv.ofBijective _ (join_bijective k m)

abbrev Fans (k m : ℕ) := Fin m → Obs (Fin k)

def views (k m : ℕ) : Graph (k+m) ≃ Graph k × Fans k m × Graph m :=
  ((edges k m).symm.arrowCongr (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))))

def rows (k m : ℕ) (L : Type*) : Labels (k+m) L ≃ Labels k L × Labels m L :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl L)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem rows_left {L : Type*} (x : Labels (k+m) L) (i : Fin k) :
    (rows k m L x).1 i = x (Fin.castAdd m i) := rfl
theorem rows_right {L : Type*} (x : Labels (k+m) L) (i : Fin m) :
    (rows k m L x).2 i = x (Fin.natAdd k i) := rfl

end Holdout
end Visibility
