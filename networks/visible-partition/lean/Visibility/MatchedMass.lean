module
public import Visibility.ClassMatch

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
open ScoreTest
variable {I J : Type*} [Fintype I] [Fintype J] {j : ℕ}
    {x : I → ℝ} {y : J → ℝ} {d ε : ℝ}

def fiber (π : I → Fin j) (c : Fin j) := Finset.univ.filter fun i => π i = c

def total (π : I → Fin j) (p : I → ℝ) (c : Fin j) := ∑ i ∈ fiber π c, p i

def block (π : I → Fin j) (W : I → I → ℝ) (c b : Fin j) :=
  ∑ a ∈ fiber π c, ∑ l ∈ fiber π b, W a l

theorem separate_fiber {z : I → ℝ} {f : I → Fin j} (h : Across z f d) (c : Fin j)
    (a : I) (ha : a ∈ fiber f c) (b : I) (hb : b ∉ fiber f c) : d ≤ |z a - z b| := by
  apply h
  exact fun he => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,he.symm.trans (Finset.mem_filter.mp ha).2⟩)

variable {π : I → Fin j} {σ : J → Fin j} (e : Equiv.Perm (Fin j))

theorem total_join (p : I ⊕ J → ℝ) (c : Fin j) :
    total (Sum.elim (e ∘ π) σ) p (e c) =
      total π (p ∘ Sum.inl) c + total σ (p ∘ Sum.inr) (e c) := by
  simp only [total,fiber,Finset.sum_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,e.injective.eq_iff]
  rfl

theorem total_diff (p : I → ℝ) (q : J → ℝ) (c : Fin j) :
    total (Sum.elim (e ∘ π) σ) (combineMass p q) (e c) =
      total π p c - total σ q (e c) := by
  rw [total_join e,sub_eq_add_neg]
  simp only [total,Function.comp_apply,combineMass,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_neg_distrib]

theorem block_diff (p : I → I → ℝ) (q : J → J → ℝ) (c b : Fin j) :
    block (Sum.elim (e ∘ π) σ) (combineBlock p q) (e c) (e b) =
      block π p c b - block σ q (e c) (e b) := by
  let f := Sum.elim (e ∘ π) σ
  change total f (fun i => total f (combineBlock p q i) (e b)) (e c) = _
  unfold f
  simp_rw [total_join e]
  simp only [total,Function.comp_apply,combineBlock,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const_zero,zero_add,add_zero,Finset.sum_neg_distrib,sub_eq_add_neg,block]

omit [Fintype I] [Fintype J] in
theorem joined_unit (hx : ∀ a, x a ∈ Set.Icc (0:ℝ) 1) (hy : ∀ a, y a ∈ Set.Icc (0:ℝ) 1) :
    ∀ a, |Sum.elim x y a| ≤ 1 := by
  rintro (a|a)
  · exact (abs_of_nonneg (hx a).1).le.trans (hx a).2
  · exact (abs_of_nonneg (hy a).1).le.trans (hy a).2

theorem matched_mass (p : I → ℝ) (q : J → ℝ)
    (hx : ∀ a, x a ∈ Set.Icc (0:ℝ) 1) (hy : ∀ a, y a ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (hd' : d ≤ 1) (h : Across (Sum.elim x y) (Sum.elim (e ∘ π) σ) d)
    (hε : 0 ≤ ε) (hm : ∀ k ≤ Fintype.card I + Fintype.card J,
      |moment p x k - moment q y k| ≤ ε) (c : Fin j) :
    |total π p c - total σ q (e c)| ≤ (4/d)^(Fintype.card I + Fintype.card J)*ε := by
  classical
  rw [← total_diff e,← Fintype.card_sum]
  apply mass_bound (joined_unit hx hy) hd hd' _ (separate_fiber h (e c)) hε
  intro k hk
  rw [combined_moment]
  exact hm k (by simpa using hk)

theorem matched_block (p : I → I → ℝ) (q : J → J → ℝ)
    (hx : ∀ a, x a ∈ Set.Icc (0:ℝ) 1) (hy : ∀ a, y a ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (hd' : d ≤ 1) (h : Across (Sum.elim x y) (Sum.elim (e ∘ π) σ) d)
    (hε : 0 ≤ ε) (hm : ∀ k ≤ Fintype.card I + Fintype.card J, ∀ l ≤ Fintype.card I + Fintype.card J,
      |mixedMoment p x x k l - mixedMoment q y y k l| ≤ ε) (c b : Fin j) :
    |block π p c b - block σ q (e c) (e b)| ≤
      (4/d)^(Fintype.card I + Fintype.card J)*((4/d)^(Fintype.card I + Fintype.card J)*ε) := by
  classical
  rw [← block_diff e,← Fintype.card_sum]
  apply block_bound (joined_unit hx hy) (joined_unit hx hy) hd hd' _ _
    (separate_fiber h (e c)) (separate_fiber h (e b)) hε
  intro k hk l hl
  rw [combined_mixed]
  exact hm k (by simpa using hk) l (by simpa using hl)

end RecoveryFit
end Visibility
