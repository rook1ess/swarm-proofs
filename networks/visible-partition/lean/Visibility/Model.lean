module
public import Astra.Transfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- The hypotheses of the general SBM. There is no degree or rank restriction. -/
structure SBM (L : Type*) [Fintype L] extends Model L where
  full : ∀ a, 0 < prior.weight a

variable {X L : Type*} [Fintype X] [Fintype L]

open scoped Classical in
def hit (A : X → Prop) (x : X) : ℝ := if A x then 1 else 0

def prob (p : FiniteLaw X) (A : X → Prop) := p.expect (hit A)

omit [Fintype X] in
theorem hit_mem (A : X → Prop) (x : X) : hit A x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  split <;> simp

theorem prob_nonneg (p : FiniteLaw X) (A : X → Prop) : 0 ≤ prob p A :=
  p.expect_nonneg fun x => (hit_mem A x).1

theorem prob_le (p : FiniteLaw X) (A : X → Prop) : prob p A ≤ 1 :=
  (p.expect_mono fun x => (hit_mem A x).2).trans_eq (p.expect_const 1)

theorem prob_mono (p : FiniteLaw X) {A B : X → Prop} (h : ∀ x, A x → B x) :
    prob p A ≤ prob p B := by
  apply p.expect_mono
  intro x
  by_cases hx : A x
  · simp [hit, hx, h x hx]
  · simp [hit, hx]; split <;> norm_num

theorem prob_compl (p : FiniteLaw X) (A : X → Prop) :
    prob p (fun x => ¬ A x) = 1 - prob p A := by
  have h (x : X) : hit (fun y => ¬ A y) x = 1 - hit A x := by
    by_cases hx : A x <;> simp [hit, hx]
  simp only [prob, funext h, expect_sub, expect_const]

theorem prob_union (p : FiniteLaw X) (A B : X → Prop) :
    prob p (fun x => A x ∨ B x) ≤ prob p A + prob p B := by
  unfold prob
  rw [← expect_add]
  apply p.expect_mono
  intro x
  by_cases ha : A x <;> by_cases hb : B x <;> norm_num [hit, ha, hb]

/-- Convergence in probability for an observable with a changing sample space. -/
def Vanishes {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (P : ∀ n, FiniteLaw (Ω n)) (A : ∀ n, Ω n → Prop) :=
  Tendsto (fun n => prob (P n) (A n)) atTop (𝓝 0)

namespace SBM
variable (M : SBM L)

include M in
theorem inhabited : Nonempty L := by
  by_contra! h
  have e := M.prior.total
  simp at e

theorem bound : ∃ b : ℝ, 0 < b ∧ ∀ a c, M.kernel a c ≤ b := by
  obtain ⟨x,hx⟩ := (Set.finite_range (fun z : L × L => M.kernel z.1 z.2)).bddAbove
  exact ⟨max 1 x, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a c =>
    (hx ⟨(a,c),rfl⟩).trans (le_max_right _ _)⟩

/-- Clipping in the finite prefix disappears simultaneously for all labellings. -/
theorem exact_law {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Labels n L) (g : Graph n),
    (M.joint n t).weight (x,g) =
      (∏ i, M.prior.weight (x i)) * ∏ e : Edge n,
        let p := t * M.kernel (x e.val.1) (x e.val.2) / n
        if g e then p else 1 - p := by
  obtain ⟨b,_,hb⟩ := M.bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t*b)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn' x g
  apply Model.joint_formula
  intro e
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  exact ⟨div_nonneg (mul_nonneg ht (M.positive _ _).le) hn0.le,
    (div_le_one hn0).mpr ((mul_le_mul_of_nonneg_left (hb _ _) ht).trans hn)⟩

theorem marginal (n : ℕ) (t : ℝ) (f : Graph n → ℝ) :
    (M.joint n t).expect (fun z => f z.2) = (M.law n t).expect f := by
  rw [Model.joint, expect_bind, Model.law, output_expect]

theorem graph_controls {n : ℕ} {t s b A : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 0 < t) (hs : 0 ≤ s)
    (hb : ∀ a c, M.kernel a c ≤ b) (htn : 2*t*b ≤ n) (hsn : s*b ≤ n)
    (hA : (n : ℝ) * (s-t)^2 ≤ A) :
    Controls (M.law n t) (M.law n s) (Real.exp (2*A*b/t)) := by
  intro f hf
  rw [← M.marginal, ← M.marginal]
  exact M.toModel.local_controls hn ht hs hb htn hsn hA _ (fun z => hf z.2)
end SBM
end Visibility
