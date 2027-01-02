module
public import Visibility.VisibleShape

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net
variable {L C D : Type*} [Fintype L] [Fintype C] [Fintype D] [DecidableEq C]
    {s t : ℝ} {M : SBM L} {Q : SBM C} {P : SBM D}

def shapeTest (P : SBM D) : Test :=
  fun n g => Fits P 1 (estimateGraph n g) n (guardRadius n)

omit [DecidableEq C] in
theorem RootConsistent.tight {A : Procedure} (h : RootConsistent M A Q t) :
    Vanishes (observe M t) (fun n g => ¬ Fits Q t (A n g) n (guardRadius n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,_,hh⟩ := h _ (half_pos hε)
  filter_upwards [hh,radius_large.eventually (eventually_ge_atTop R)] with n hn he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
  exact (prob_mono _ (B := fun g => ¬ Fits Q t (A n g) n R)
    (fun _ hx h' => hx (h'.mono he))).trans_lt (hn.trans_lt (half_lt_self hε))

namespace SBM
variable (M : SBM L) (π : Grouping L C)

theorem test_same (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (h : SameShape (M.quotient π) t P 1) :
    Vanishes (observe M t) (fun n g => ¬ shapeTest P n g) :=
  event_subset (M.universal_rate π ht hl).tight (fun _ _ hx hf => hx (h.symm.fit hf))

theorem test_different (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (h : ¬ SameShape (M.quotient π) t P 1) :
    Vanishes (observe M t) (shapeTest P) := by
  have hV := (M.universal_rate π ht hl).tight
  unfold Vanishes at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV
    (Eventually.of_forall fun n => prob_nonneg _ _) ?_
  filter_upwards [disjoint_fit h] with n hn
  exact prob_mono _ fun _ he hf => hn _ hf he

def Matches (P : SBM D) (t : ℝ) :=
  Vanishes (observe M t) (fun n g => ¬ shapeTest P n g)

theorem matches_iff (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    M.Matches P t ↔ SameShape (M.quotient π) t P 1 := by
  refine ⟨fun h => ?_,test_same M π ht hl⟩
  by_contra he
  have hc : Contiguous (observe M t) (observe M t) := fun _ h' => h'
  exact hc.no_test _ (test_different M π ht hl he) h

theorem mismatch (ht : 0 < t) (h : ¬ M.Matches P t) : Vanishes (observe M t) (shapeTest P) := by
  obtain ⟨k,σ,hσ⟩ := M.classes_exist (M.leftLaw t).val
  exact test_different M σ ht hσ (fun he => h (test_same M σ ht hσ he))

set_option maxHeartbeats 700000 in
/-- In particular a model with distinct degrees matches itself, including
when it is used as the reference for a test on unknown label sets. -/
theorem distinct_matches (hd : Function.Injective M.degree) : M.Matches M 1 := by
  obtain ⟨k,σ,hσ⟩ := M.classes_exist (M.leftLaw 1).val
  have he := M.classes_equitable σ zero_lt_one (M.left_max zero_lt_one).1 hσ
  have hi : Function.Injective σ.val := by
    intro a i h
    apply hd
    rw [← M.quotient_degree σ he a,← M.quotient_degree σ he i,h]
  let e := Equiv.ofBijective σ.val ⟨hi,σ.property⟩
  apply test_same M σ zero_lt_one hσ
  apply SameShape.symm
  refine ⟨e,fun a => ?_,fun a i => ?_⟩
  · change _ = ∑ b, M.part σ (σ.val a) b
    rw [Finset.sum_eq_single a]
    · simp [part]
    · intro b _ hb
      exact ite_eq_right (hi.ne hb)
    · simp
  · change 1*M.kernel a i = 1*((M.within σ (σ.val a)).expect (fun x =>
      (M.within σ (σ.val i)).expect fun y => M.kernel x y))
    rw [one_mul,one_mul]
    symm
    apply M.within_const
    intro x hx
    rw [hi hx]
    exact M.within_const σ _ _ _ (fun y hy => by rw [hi hy])

end SBM
end Visibility
