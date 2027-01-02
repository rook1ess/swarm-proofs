module

public import Astra.RoundCode
public import Astra.Supply
public import Astra.Empirical

@[expose] public section
noncomputable section
namespace Astra.Scheme
open MeasureTheory FiniteLaw
variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] {M H : ℕ}

abbrev Table (L : Type) (M H : ℕ) := Code L M → Fin (H+1)

def portion (u : Table L M H) (b : Code L M) := ((u b).val:ℝ)/H
def missing (u : Table L M H) (a : L) := (qreal L)⁻¹-∑ b, portion u b*part b a
def feasible (u : Table L M H) := ∀ a, 0 ≤ missing u a

abbrev Action (L : Type) [Fintype L] [DecidableEq L] (M H : ℕ) := {u : Table L M H // feasible u}

noncomputable instance actionFinite (L : Type) [Fintype L] [DecidableEq L] (M H : ℕ) : Fintype (Action L M H) :=
  by
    classical
    infer_instance

instance actionExists (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] (M H : ℕ) :
    Nonempty (Action L M H) := by
  refine ⟨⟨fun _ => 0,fun a => ?_⟩⟩
  simp [missing,portion,(qpos L).le]

omit [Nonempty L] [DecidableEq L] [Fintype L] in
theorem portion_nonneg (u : Table L M H) (b : Code L M) : 0 ≤ portion u b := by
  unfold portion; positivity

theorem missing_sum (u : Table L M H) :
    ∑ i, missing u i = 1-∑ b, portion u b*volume b := by
  unfold missing volume
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_comm (f := fun i b => portion u b*part b i)]
  change qreal L*(qreal L)⁻¹-_ = _
  simp only [← Finset.mul_sum,mul_inv_cancel₀ (qpos L).ne']

def tableLaw (u : Action L M H) : FiniteLaw (Code L M ⊕ L) where
  weight := Sum.elim (fun b => portion u.val b*volume b) (missing u.val)
  nonneg i := by
    cases i with
    | inl b => exact mul_nonneg (portion_nonneg _ _) (volume_pos b)
    | inr a => exact u.property a
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,missing_sum]
    ring


def tablePoint : Code L M ⊕ L → Msg L := Sum.elim decode vertex

theorem table_apply (u : Action L M H) (f : Msg L → ℝ) :
    (tableLaw u).expect (fun i => f (tablePoint i)) =
      (∑ b, portion u.val b*volume b*f (decode b)) + ∑ i, missing u.val i*f (vertex i) := by
  rw [expect,Fintype.sum_sum_type]; rfl

def directions (u : Action L M H) : Balanced L :=
  ⟨(tableLaw u).atoms tablePoint,by
    intro i
    rw [atoms_int,table_apply u (fun x => x.val i)]
    simp only [vertex,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']
    simp only [mul_assoc,volume_decode,missing]
    ring⟩

end Astra.Scheme
