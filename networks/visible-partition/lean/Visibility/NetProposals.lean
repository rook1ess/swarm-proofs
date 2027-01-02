module
public import Visibility.PackedMarks
public import Visibility.CellNet

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open Pin
variable {L : Type*} [Fintype L] {n j : ℕ}

abbrev Series (n : ℕ) := Graph n → Fin n → Mark (Fin n)

def tolerance (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

theorem tolerance_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tolerance_small {ε : ℝ} (hε : 0 < ε) : ∃ i, tolerance i ≤ ε := by
  obtain ⟨i,hi⟩ := exists_nat_gt (1/ε)
  refine ⟨i,(div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr ?_⟩
  linarith [(div_lt_iff₀ hε).mp hi]

variable [NeZero n]

def available (j : ℕ) (z : Cell L n) (k i : Fin n) (U : Series n) : Prop :=
  ∃ M : SBM L, (∀ a b, M.kernel a b ≤ n) ∧ M.cell n = z ∧
    1 - prob (M.joint n 1) (M.packEvent j (tolerance k.val) U) ≤ tolerance i.val

open scoped Classical in
def select (j : ℕ) (z : Cell L n) (k i : Fin n) : Series n :=
  if h : ∃ U, available j z k i U then Classical.choose h else
    fun _ _ => ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩

theorem select_ok (z : Cell L n) (k i : Fin n)
    (h : ∃ U, available j z k i U) : available j z k i (select j z k i) := by
  unfold select
  rw [dite_eq_left h]
  exact Classical.choose_spec h

abbrev Index (L : Type*) (n : ℕ) := Cell L n × Fin n × Fin n × Fin n

theorem index_size (L : Type*) [Fintype L] [DecidableEq L] (m : ℕ) :
    Fintype.card (Index L m) = (m^3+1)^(Fintype.card L+Fintype.card L*Fintype.card L)*m^3 := by
  simp only [Index,Fintype.card_prod,cell_size,Fintype.card_fin]
  ring

/-- The observer sees only the graph. The indexing type specifies
a hypothesized label count and j is the order of the test. -/
def proposals (L : Type*) [Fintype L] (j : ℕ) (g : Graph n) (z : Index L n) :=
  select j z.1 z.2.1 z.2.2.1 g z.2.2.2

theorem proposals_include (z : Cell L n) (k i : Fin n)
    (M N : SBM L) (d δ : ℝ) (hc : M.Close N δ) (hd : d + 2*δ ≤ tolerance k.val) :
    ∀ w, N.packEvent j (tolerance k.val) (select j z k i) w →
      M.packEvent j d (proposals L j) w := by
  rintro w ⟨u,hu⟩
  exact ⟨(z,k,i,u),N.pack_transfer M (hc.symm _ _) hd hu⟩

end Net
end Visibility
