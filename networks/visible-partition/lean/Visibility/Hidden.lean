module
public import Visibility.Splitting
public import Visibility.Contiguity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

universe u
variable {L : Type u} [Fintype L] {M : SBM L} {t : ℝ}

namespace Scale
variable (S : Scale M t) {n : ℕ}

def base (t : ℝ) (M : SBM L) (x : Labels n L) (e : Edge n) :=
  t * M.kernel (x e.val.1) (x e.val.2)

def hidden (x : Labels n L) :=
  mix (signs (Fin n)) (perturbed (base t M x) (amp ∘ x) (S.d/2))

/-- With the true parents made public the observed law is still a mixture. -/
def marked (n : ℕ) := (M.iid n).bind S.hidden

theorem channels (x : Labels n L) (y : Bits n) :
    S.fine.channel t (fun i => (x i,y i)) =
      toss (perturbed (base t M x) (amp ∘ x) (S.d/2) y) := by
  unfold Model.channel toss
  congr 1
  funext e
  simp only [Model.rate,fine,mul_div_cancel₀ _ S.ht.ne',perturbed,
    base,mark,Function.comp_apply]

theorem marked_expect (f : Labels n L × Graph n → ℝ) :
    (S.marked n).expect f =
      (S.fine.joint n t).expect (fun z => f (Prod.fst ∘ z.1,z.2)) := by
  rw [marked,expect_bind,Model.joint,expect_bind]
  simp only [Model.iid,fine,expect_paired]
  apply expect_congr
  intro x
  rw [hidden,mix,output_expect]
  apply expect_congr
  intro y
  rw [← S.channels]
  rfl

theorem marginal (f : Graph n → ℝ) :
    (S.marked n).expect (fun z => f z.2) = (S.fine.law n t).expect f := by
  rw [S.marked_expect]
  exact S.fine.marginal _ _ _

theorem compare :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      Controls (M.joint n t) (S.marked n) B ∧ Controls (S.marked n) (M.joint n t) B := by
  obtain ⟨b,hb,hu⟩ := M.bound
  refine ⟨cost (t*b),cost_pos _,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(t*b)))] with n hn hh
  have hs (x : Labels n L) :
      Controls (M.channel t x) (S.hidden x) (cost (t*b)) ∧
      Controls (S.hidden x) (M.channel t x) (cost (t*b)) :=
    perturb_compare (u := base t M x) (w := amp ∘ x) (by exact_mod_cast hn)
      (fun _ => mul_pos S.ht (M.positive _ _))
      (fun _ => mul_le_mul_of_nonneg_left (hu _ _) S.ht.le)
      hh (mul_pos S.ht hb) S.small (fun i => amp_le (x i)) S.pos (fun _ => S.lower _ _)
  exact ⟨controls_bind _ _ _ _ (fun x => (hs x).1),controls_bind _ _ _ _ (fun x => (hs x).2)⟩

theorem mutual_laws : Mutual (observe M t) (observe S.fine t) := by
  obtain ⟨B,_,hb⟩ := S.compare
  apply mutual_of_control (B := B)
  filter_upwards [hb] with n hn
  constructor
  · intro f hf
    unfold observe
    rw [← S.marginal,← M.marginal]
    exact hn.1 _ fun z => hf z.2
  · intro f hf
    unfold observe
    rw [← S.marginal,← M.marginal]
    exact hn.2 _ fun z => hf z.2


theorem larger (_witness : Scale M t) : Fintype.card L < Fintype.card (L × Bool) := by
  have : Nonempty L := M.inhabited
  rw [Fintype.card_prod,Fintype.card_bool]
  have hp : 0 < Fintype.card L := Fintype.card_pos
  omega

end Scale

/-- An equitable refinement in a form stable under composition, using
all test functions on the parent alphabet. -/
structure Refines {K : Type u} [Fintype K] (D : SBM K) (M : SBM L) (π : K → L) : Prop where
  onto : Function.Surjective π
  prior : ∀ f : L → ℝ, D.prior.expect (fun a => f (π a)) = M.prior.expect f
  kernel : ∀ a (f : L → ℝ),
    D.prior.expect (fun b => D.kernel a b * f (π b)) =
    M.prior.expect (fun b => M.kernel (π a) b * f b)

theorem Refines.trans {K J : Type u} [Fintype K] [Fintype J] {D : SBM K} {N : SBM J}
    {π : K → L} {ρ : J → K} (h : Refines D M π) (h' : Refines N D ρ) :
    Refines N M (π ∘ ρ) :=
  ⟨h.onto.comp h'.onto, fun f => (h'.prior (f ∘ π)).trans (h.prior _),
    fun a f => (h'.kernel a (f ∘ π)).trans (h.kernel _ _)⟩

theorem Scale.refines (S : Scale M t) : Refines S.fine M Prod.fst := by
  refine ⟨(Scale.parent L).property,?_,?_⟩
  · intro f
    change (M.prior.bind fun _ => fair).expect (fun a => f a.1) = _
    simp only [expect_bind,expect_const]
  · intro a f
    change (M.prior.bind fun _ => fair).expect (fun b => S.fine.kernel a b * f b.1) = _
    rw [expect_bind]
    apply expect_congr
    intro c
    dsimp only
    rw [expect_mul_right,S.average_row]

/-- Refinements with arbitrarily many distinct rows, even when the parent has
twins. For every k the resulting label count exceeds that of M by at least k+1. -/
theorem unbounded_refinements (M : SBM L) (ht : 0 < t) (k : ℕ) :
    ∃ (K : Type u) (_ : Fintype K) (D : SBM K) (π : K → L),
      Refines D M π ∧ Function.Injective D.kernel ∧
      Fintype.card L + k < Fintype.card K ∧ Mutual (observe M t) (observe D t) := by
  induction k with
  | zero =>
    obtain ⟨S⟩ := scale_exists M ht
    exact ⟨_,inferInstance,S.fine,Prod.fst,S.refines,S.distinct,S.larger,S.mutual_laws⟩
  | succ k ih =>
    obtain ⟨K,hK,D,π,hr,_,hc,hm⟩ := ih
    obtain ⟨S⟩ := scale_exists D ht
    exact ⟨_,inferInstance,S.fine,π ∘ Prod.fst,hr.trans S.refines,S.distinct,
      by have := S.larger; omega,hm.trans S.mutual_laws⟩

/-- Even if estimation is required only on models with pairwise distinct
rows, no statistic on the full numbered graph consistently counts labels. -/
theorem no_count (M : SBM L) (ht : 0 < t) (T : Statistic ℕ) :
    ¬ (∀ (K : Type u) [Fintype K] (D : SBM K), Function.Injective D.kernel →
        Consistent (observe D t) T (Fintype.card K)) := by
  intro h
  obtain ⟨S⟩ := scale_exists M ht
  obtain ⟨U⟩ := scale_exists S.fine ht
  exact U.larger.ne (U.mutual_laws.forward.identifies (h _ _ S.distinct) (h _ _ U.distinct))

end Visibility
