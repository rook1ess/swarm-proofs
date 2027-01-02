module
public import Visibility.OuterBridge
public import Visibility.MarkedPattern

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest
variable {n : ℕ} {U V : Finset (Fin n)} {s t : Finset (Edge n)} {w : ℕ → ℝ}
    {L : Type*} [Fintype L] {M : SBM L} {b : ℝ}

theorem event_nonneg (s : Finset (Edge n)) (g : Graph n) : 0 ≤ event s g := by
  rw [event_eq]
  exact (hit_mem _ _).1

theorem adorned_pair (hw : UnitWeight w) (s t : Finset (Edge n)) (U V : Finset (Fin n))
    (g : Graph n) : adorned w s U g * adorned w t V g ≤ event (s ∪ t) g := by
  rw [adorned,adorned,mul_mul_mul_comm,event_mul]
  exact mul_le_of_le_one_right (event_nonneg _ _)
    ((mul_le_of_le_one_left (decoration_unit hw V g).1 (decoration_unit hw U g).2).trans
      (decoration_unit hw V g).2)

theorem paired_mark (hw : UnitWeight w) (hd : Disjoint U V) (s t : Finset (Edge n))
    (g : Graph n) :
    adorned w s U g * adorned w t V g ≤ adorned w (s ∪ t) (U ∪ V) g +
      ∑ e ∈ bridges U V, event (insert e (s ∪ t)) g := by
  by_cases he : ∀ e ∈ bridges U V, g e = false
  · rw [adorned,adorned,adorned,mul_mul_mul_comm,event_mul,bridge_free hd he]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => event_nonneg _ _)
  push Not at he
  obtain ⟨e,he,hg⟩ := he
  apply (adorned_pair hw s t U V g).trans
  apply le_add_of_nonneg_of_le (mul_nonneg (event_nonneg _ _) (decoration_unit hw _ _).1)
  apply le_trans _ (Finset.single_le_sum (f := fun e => event (insert e (s ∪ t)) g)
    (fun _ _ => event_nonneg _ _) he)
  have hx : event {e} g = 1 := by simp [event,bit,Bool.eq_true_of_not_eq_false hg]
  have hi := event_mul {e} (s ∪ t) g
  rw [hx,one_mul,Finset.singleton_union] at hi
  exact hi.le

theorem bridge_error (h : Window M b n) (hw : UnitWeight w) (hd : Disjoint U V)
    (hs : s ⊆ internal U) (ht : t ⊆ internal V) :
    (M.law n 1).expect (fun g => adorned w s U g * adorned w t V g) ≤
      (M.law n 1).expect (adorned w (s ∪ t) (U ∪ V)) +
      (b/n)^(s ∪ t).card * ((U ∪ V).card^2 * (b/n)) := by
  apply (expect_mono _ (paired_mark hw hd s t)).trans
  rw [expect_add,expect_sum]
  apply add_le_add le_rfl
  have he (e) (he : e ∈ bridges U V) :
      (M.law n 1).expect (event (insert e (s ∪ t))) ≤ (b/n)^((s ∪ t).card+1) := by
    have hu : e ∉ s ∪ t := fun hh => (Finset.mem_sdiff.mp he).2
      (Finset.union_subset_union hs ht hh)
    exact (event_bound h _).trans_eq (by rw [Finset.card_insert_of_notMem hu])
  apply (Finset.sum_le_sum he).trans
  have hh := h.nonneg
  rw [Finset.sum_const,nsmul_eq_mul,pow_succ]
  have hm : ((bridges U V).card:ℝ) ≤ ((U ∪ V).card:ℝ)^2 := by exact_mod_cast bridge_card U V
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)

end Weighted
end Visibility
