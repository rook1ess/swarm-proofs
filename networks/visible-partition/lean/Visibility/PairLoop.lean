module
public import Visibility.SeparatedCov
public import Visibility.WeightedLoop

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest Finset
variable {n k l : ℕ} {L : Type*} [Fintype L] {M : SBM L} {w : ℕ → ℝ} {b : ℝ}

def cap (b : ℝ) (k n : ℕ) := (b/n)^(k+3)
def jointError (b : ℝ) (k l n : ℕ) := cap b k n*cap b l n*pairError b (k+3) (l+3) n

theorem cap_nonneg (hb : 0 ≤ b) (k n : ℕ) : 0 ≤ cap b k n := by unfold cap;positivity

theorem joint_nonneg (hb : 0 ≤ b) (k l n : ℕ) : 0 ≤ jointError b k l n :=
  mul_nonneg (mul_nonneg (cap_nonneg hb _ _) (cap_nonneg hb _ _)) (pairError_nonneg hb _ _ _)

theorem term_nonneg (h : Window M b n) (hw : UnitWeight w) (x : Loop k n) :
    0 ≤ (M.law n 1).expect (term w x) := (adorned_bound h hw _ _).1

theorem together (h : Window M b n) (hw : UnitWeight w) (x : Loop k n) (y : Loop l n)
    (hc : (common x y).Nonempty) (he : ¬ edges y ⊆ edges x) :
    (M.law n 1).expect (fun g => term w x g * term w y g) ≤
      cap b k n * (b/n)^(((common x y)ᶜ).card+1) := by
  apply ((FiniteLaw.expect_mono _ (adorned_pair hw _ _ _ _)).trans
    (event_bound h (edges x ∪ edges y))).trans
  rw [← union_sdiff_self_eq_union,card_union_of_disjoint (disjoint_left.mpr
    (fun _ h he => (mem_sdiff.mp he).2 h)),edges_card,pow_add]
  have hp := div_nonneg h.nonneg h.pos.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp ((div_le_one h.pos).mpr h.large)
    (new_edges hc he)) (pow_nonneg hp _)

theorem loop_cov (h : Window M b n) (hw : UnitWeight w) (x : Loop k n) (y : Loop l n) :
    (M.law n 1).covariance (term w x) (term w y) ≤
      (if y ∈ contained x l then (M.law n 1).expect (term (fun i => w i^2) x) else 0) +
      cap b k n * (if y ∈ shared x l then (b/n)^(((common x y)ᶜ).card+1) else 0) +
      jointError b k l n := by
  have hc₀ : 0 ≤ (if y ∈ contained x l then
      (M.law n 1).expect (term (fun i => w i^2) x) else 0) := by
    split
    · exact term_nonneg h hw.square _
    exact le_rfl
  have hs₀ : 0 ≤ cap b k n * (if y ∈ shared x l then (b/n)^(((common x y)ᶜ).card+1) else 0) :=
    mul_nonneg (cap_nonneg h.nonneg _ _) (by split <;>
      first | exact pow_nonneg (div_nonneg h.nonneg h.pos.le) _ | exact le_rfl)
  by_cases hc : (common x y).Nonempty
  · rw [covariance]
    apply le_add_of_le_of_nonneg _ (joint_nonneg h.nonneg _ _ _)
    apply (sub_le_self _ (mul_nonneg (term_nonneg h hw x) (term_nonneg h hw y))).trans
    by_cases he : edges y ⊆ edges x
    · apply le_add_of_le_of_nonneg _ hs₀
      rw [ite_eq_left (show y ∈ contained x l from mem_filter.mpr ⟨mem_univ _,he⟩)]
      exact (expect_congr _ (same_term he w)).le
    apply le_add_of_nonneg_of_le hc₀
    rw [ite_eq_left (show y ∈ shared x l from mem_filter.mpr ⟨mem_univ _,hc,he⟩)]
    exact together h hw x y hc he
  apply le_add_of_nonneg_of_le (add_nonneg hc₀ hs₀)
  simpa only [edges_card,verts_card,term,jointError,cap] using
    separated_cov h hw (separated hc) (inside x) (inside y)

end Weighted
end Visibility
