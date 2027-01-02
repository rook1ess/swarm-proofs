module
public import Visibility.BirthLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Grow
open Astra.Binary
variable {n : ℕ}

def old (e : Edge n) : Edge (n+1) := ⟨(e.val.1.succ,e.val.2.succ),Fin.succ_lt_succ_iff.mpr e.property⟩

def fresh (i : Fin n) : Edge (n+1) := ⟨(0,i.succ),i.succ_pos⟩

def pair : Edge n ⊕ Fin n → Edge (n+1) := Sum.elim old fresh

theorem pair_bijective (n : ℕ) : Function.Bijective (pair (n := n)) := by
  constructor
  · intro a b h
    have h₁ := congrArg (fun e : Edge (n+1) => e.val.1) h
    have h₂ := congrArg (fun e : Edge (n+1) => e.val.2) h
    cases a <;> cases b <;> simp [pair,old,fresh] at h₁ h₂ ⊢
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · exact (Fin.succ_ne_zero _) h₁.symm
    · exact h₂
  · rintro ⟨⟨i,j⟩,h⟩
    change i < j at h
    obtain ⟨y,rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ((Fin.zero_le i).trans_lt h))
    by_cases hi : i = 0
    · subst i
      exact ⟨Sum.inr y,rfl⟩
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact ⟨Sum.inl ⟨(x,y),Fin.succ_lt_succ_iff.mp h⟩,rfl⟩

def edgeEquiv (n : ℕ) := Equiv.ofBijective pair (pair_bijective n)

def split (n : ℕ) : Graph (n+1) ≃ Graph n × Obs (Fin n) :=
  ((edgeEquiv n).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem split_old (g : Graph (n+1)) (e : Edge n) :
    (split n g).1 e = g (old e) := rfl

theorem split_new (g : Graph (n+1)) (i : Fin n) :
    (split n g).2 i = g (fresh i) := rfl

theorem prod_edges (f : Edge (n+1) → ℝ) :
    (∏ e, f e) = (∏ e : Edge n, f (old e)) * (∏ i : Fin n, f (fresh i)) := by
  rw [← (edgeEquiv n).prod_comp f,Fintype.prod_sum_type]
  rfl

def cons {L : Type*} (a : L) (x : Labels n L) : Labels (n+1) L := Fin.cons a x

theorem cons_zero {L : Type*} (a : L) (x : Labels n L) : cons a x 0 = a := rfl
theorem cons_succ {L : Type*} (a : L) (x : Labels n L) (i : Fin n) :
    cons a x i.succ = x i := by simp [cons]

def oldDensity (n : ℕ) (t : ℝ) := t/(n+1)*n

theorem old_rate (hn : 0 < (n:ℝ)) (t : ℝ) :
    oldDensity n t / n = t / ((n+1:ℕ):ℝ) := by
  rw [oldDensity,Nat.cast_add,Nat.cast_one,mul_div_cancel_right₀ _ hn.ne']

end Grow
end Visibility
