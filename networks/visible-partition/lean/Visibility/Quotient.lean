module
public import Visibility.Model

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- Labelled classes. Two surjections describe the same partition iff their
kernel relations agree. No requirement that the classes have equal weight. -/
abbrev Grouping (L C : Type*) := {π : L → C // Function.Surjective π}

variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]

namespace SBM
variable (M : SBM L) (π : Grouping L C)

def part (c : C) (a : L) := if π.val a = c then M.prior.weight a else 0

def coarsePrior : FiniteLaw C where
  weight c := ∑ a, M.part π c a
  nonneg c := Finset.sum_nonneg fun a _ => by
    unfold part
    split
    · exact M.prior.nonneg _
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simp [part, M.prior.total]

omit [Fintype C] in
theorem part_nonneg (c : C) (a : L) : 0 ≤ M.part π c a := by
  unfold part
  split
  · exact M.prior.nonneg _
  · exact le_rfl

theorem coarse_pos (c : C) : 0 < (M.coarsePrior π).weight c := by
  obtain ⟨a,ha⟩ := π.property c
  exact Finset.sum_pos' (fun x _ => M.part_nonneg π c x)
    ⟨a, Finset.mem_univ _, by simpa [part, ha] using M.full a⟩

def within (c : C) : FiniteLaw L where
  weight a := M.part π c a / (M.coarsePrior π).weight c
  nonneg a := div_nonneg (M.part_nonneg π c a) (M.coarse_pos π c).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (M.coarse_pos π c).ne'

theorem within_const (c : C) (f : L → ℝ) (x : ℝ) (h : ∀ a, π.val a = c → f a = x) :
    (M.within π c).expect f = x := by
  rw [← (M.within π c).expect_const x]
  unfold expect
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : π.val a = c
  · rw [h a ha]
  · simp [within, part, ha]

theorem split_prior (f : L → ℝ) :
    (M.coarsePrior π).expect (fun c => (M.within π c).expect f) = M.prior.expect f := by
  simp only [expect, Finset.mul_sum, ← mul_assoc,
    show ∀ c a, (M.coarsePrior π).weight c * (M.within π c).weight a = M.part π c a from
      fun c a => mul_div_cancel₀ _ (M.coarse_pos π c).ne']
  rw [Finset.sum_comm]
  simp [part, ite_mul]

/-- Conditional mean at both endpoints, defined even for a non-equitable partition. -/
def quotient : SBM C where
  prior := M.coarsePrior π
  full := M.coarse_pos π
  kernel c d := (M.within π c).expect fun a =>
    (M.within π d).expect fun b => M.kernel a b
  positive c d := expect_pos _ fun a => expect_pos _ (M.positive a)
  symmetric c d := by
    rw [swap_expect]
    exact expect_congr _ fun b => expect_congr _ fun a => M.symmetric a b

/-- p-weighted row sum into class d. -/
def row (a : L) (d : C) := ∑ b, M.part π d b * M.kernel a b

def Equitable : Prop :=
  ∀ a a', π.val a = π.val a' → ∀ d, M.row π a d = M.row π a' d

theorem row_eq (a : L) (d : C) :
    (M.within π d).expect (M.kernel a) = M.row π a d / (M.coarsePrior π).weight d := by
  simp only [expect, within, row, Finset.sum_div, div_mul_eq_mul_div]

theorem quotient_row (h : M.Equitable π) (a : L) (d : C) :
    (M.quotient π).kernel (π.val a) d =
      M.row π a d / (M.coarsePrior π).weight d := by
  apply M.within_const
  intro a' ha'
  rw [M.row_eq, h a' a ha' d]

theorem equitable_iff :
    M.Equitable π ↔ ∀ a d, M.row π a d =
      (M.quotient π).kernel (π.val a) d * (M.coarsePrior π).weight d := by
  constructor
  · intro he a d
    rw [M.quotient_row π he, div_mul_cancel₀ _ (M.coarse_pos π d).ne']
  · intro h a a' he d
    rw [h a d, h a' d, he]

def degree (a : L) := M.prior.expect (M.kernel a)

theorem quotient_degree (he : M.Equitable π) (a : L) :
    (M.quotient π).degree (π.val a) = M.degree a := by
  unfold degree
  rw [← M.split_prior π (M.kernel a)]
  apply expect_congr
  intro d
  exact (M.quotient_row π he a d).trans (M.row_eq π a d).symm

theorem quotient_mean :
    (M.quotient π).prior.expect (M.quotient π).degree = M.prior.expect M.degree := by
  rw [← M.split_prior π M.degree]
  apply expect_congr
  intro c
  unfold degree
  change (M.coarsePrior π).expect (fun d => (M.within π c).expect fun a =>
    (M.within π d).expect (M.kernel a)) = _
  rw [swap_expect]
  exact expect_congr _ fun a => M.split_prior π (M.kernel a)

end SBM
end Visibility
