module
public import Visibility.GroupsExchange
public import Visibility.TailsPair
public import Visibility.TailsLoss
public import Visibility.TailsZero
public import Visibility.TailsSeeds
public import Visibility.RateInside

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A network and its visible quotient have graph laws at bounded relative entropy,
for any number of visible classes. -/

namespace Route
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C] [DecidableEq L]
  [Nonempty L]

/-- Everything used about marks and the hidden part. -/
theorem inputs (M : SBM L) (π : Grouping L C) : Inputs M π where
  net := (M.quotient π).pair_net
  loss := little_loss M
  loss' := little_loss (M.flatten π)
  marks := (M.flatten π).marks_loss
  seeds := seeds M π
  chains := chains M π
  hidden := M.hidden_goal π

end Route

namespace SBM
universe u v
variable {L : Type u} {C : Type v} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L)
  (π : Grouping L C)

/-- The same classes with other names. -/
def renamed {D : Type*} (π : Grouping L C) (e : C ≃ D) : Grouping L D :=
  ⟨e ∘ π.val,e.surjective.comp π.property⟩

theorem renamed_flat {D : Type*} [Fintype D] [DecidableEq D] (e : C ≃ D) :
    M.flatten (renamed π e) = M.flatten π := by
  have hp (c : C) (a : L) : M.part (renamed π e) (e c) a = M.part π c a := by
    simp only [part,renamed,Function.comp_apply,e.injective.eq_iff]
  have hw (c : C) : M.within (renamed π e) (e c) = M.within π c := by
    apply weights_ext
    intro a
    have hc : (M.coarsePrior (renamed π e)).weight (e c) = (M.coarsePrior π).weight c :=
      Finset.sum_congr rfl fun a _ => hp c a
    change M.part (renamed π e) (e c) a/_ = M.part π c a/_
    rw [hp,hc]
  have hk : (M.flatten (renamed π e)).kernel = (M.flatten π).kernel := by
    funext a b
    change (M.within (renamed π e) (e (π.val a))).expect (fun i =>
      (M.within (renamed π e) (e (π.val b))).expect (M.kernel i)) = _
    rw [hw,hw]
    rfl
  have ext {N N' : SBM L} (h₁ : N.prior = N'.prior) (h₂ : N.kernel = N'.kernel) : N = N' := by
    obtain ⟨⟨p,k,_,_⟩,_⟩ := N
    obtain ⟨⟨p',k',_,_⟩,_⟩ := N'
    obtain rfl : p = p' := h₁
    obtain rfl : k = k' := h₂
    rfl
  exact ext rfl hk

/-- The graph law of the quotient does not depend on the names of the classes. -/
theorem renamed_observe {D : Type*} [Fintype D] [DecidableEq D] (e : C ≃ D) (t : ℝ) :
    observe (M.quotient (renamed π e)) t = observe (M.quotient π) t := by
  funext n
  refine (M.flatten_law (renamed π e) t n).symm.trans ?_
  rw [M.renamed_flat π e]
  exact M.flatten_law π t n

/-- The graph laws of a network and of its quotient have bounded relative entropy in
both directions at every density, splits included, if the quotient is taken by the
classes that hold just above this density. -/
theorem right_visible {t r : ℝ} (ht : 0 < t) (hr : t < r)
    (hπ : ∀ s ∈ Set.Ioo t r, M.Classes π (M.leftLaw s).val) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  classical
  obtain ⟨x⟩ := M.inhabited
  have : Nonempty L := ⟨x⟩
  let e : C ≃ ULift.{u} (Fin (Fintype.card C)) := (Fintype.equivFin C).trans Equiv.ulift.symm
  let ρ := renamed π e
  have : Nonempty (ULift.{u} (Fin (Fintype.card C))) := ⟨e (π.val x)⟩
  have hπ' (s : ℝ) (hs : s ∈ Set.Ioo t r) : M.Classes ρ (M.leftLaw s).val := fun a b =>
    (e.injective.eq_iff (a := π.val a) (b := π.val b)).trans (hπ s hs a b)
  have h := Route.visible_between (M := M) (π := ρ) (fun T s θ l hs hθ hsT hl huniq hcl =>
    Route.exchange (Route.inputs M ρ) hs hθ hsT hl huniq hcl) ht hr hπ'
  rw [M.renamed_observe π e] at h
  exact h

/-- The graph laws of a network and of its visible quotient have bounded relative
entropy in both directions at every density that is not a split, for any number of
classes. The model is arbitrary. -/
theorem many_visible {t : ℝ} (ht : 0 < t) (hn : t ∉ Splits M.leftRel)
    (hl : M.Classes π (M.leftLaw t).val) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  obtain ⟨r,hr,hπ⟩ := M.stronger_partition π ht hn hl
  exact M.right_visible π ht hr fun s hs => classes_between ht hs.1.le hs.2.le hl hπ

/-- The same with the classes of the right law, when they are still the classes at
some larger density. -/
theorem right_law_visible {t r : ℝ} (ht : 0 < t) (hr : t < r)
    (hl : M.Classes π (M.rightLaw t).val) (hπ : M.Classes π (M.leftLaw r).val) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) :=
  M.right_visible π ht hr fun s hs a b =>
    ⟨fun h => M.left_refines s r (ht.trans hs.1) hs.2 a b ((hπ a b).mp h),
      fun h => (hl a b).mpr (M.same_mono (M.right_left ht hs.1) h)⟩

omit [Fintype C] [DecidableEq C] in
/-- Just above every density the classes do not change. -/
theorem right_classes {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, t < r ∧ ∀ s ∈ Set.Ioc t r, M.leftRel s = M.leftRel r := by
  have hne : ((fun s => count (M.leftRel s)) '' Set.Ioi t).Nonempty :=
    (Set.nonempty_Ioi (a := t)).image _
  obtain ⟨r,hr,he⟩ := Nat.sInf_mem hne
  refine ⟨r,hr,fun s hs => ?_⟩
  by_contra hc
  rcases hs.2.eq_or_lt with h | h
  · exact hc (by rw [h])
  have h₁ := count_strict (M.left_refines s r (ht.trans hs.1) h) hc
  have h₂ : sInf ((fun s => count (M.leftRel s)) '' Set.Ioi t) ≤ count (M.leftRel s) :=
    Nat.sInf_le ⟨s,hs.1,rfl⟩
  have h₃ : count (M.leftRel r) = sInf ((fun s => count (M.leftRel s)) '' Set.Ioi t) := he
  omega

omit [Fintype C] [DecidableEq C] in
/-- Every network has, at every density, a quotient at bounded relative entropy whose
classes are the ones that hold just above this density. -/
theorem every_density {t : ℝ} (ht : 0 < t) :
    ∃ (D : Type u) (_ : Fintype D) (_ : DecidableEq D) (ρ : Grouping L D) (r : ℝ), t < r ∧
      (∀ s ∈ Set.Ioo t r, M.Classes ρ (M.leftLaw s).val) ∧
      BoundedKL (observe M t) (observe (M.quotient ρ) t) ∧
      BoundedKL (observe (M.quotient ρ) t) (observe M t) ∧
      Mutual (observe M t) (observe (M.quotient ρ) t) := by
  classical
  obtain ⟨r,hr,h⟩ := M.right_classes ht
  let R := M.leftRel r
  let ρ : Grouping L (Quotient R) := ⟨Quotient.mk R,Quotient.mk_surjective⟩
  have hρ (s : ℝ) (hs : s ∈ Set.Ioo t r) : M.Classes ρ (M.leftLaw s).val := by
    intro a b
    have h₁ : ρ.val a = ρ.val b ↔ (M.leftRel r).r a b := Quotient.eq
    rw [h₁,← h s ⟨hs.1,hs.2.le⟩]
    rfl
  exact ⟨Quotient R,inferInstance,inferInstance,ρ,r,hr,hρ,M.right_visible ρ ht hr hρ⟩

end SBM
end Visibility
