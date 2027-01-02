module
public import Visibility.PairPartner

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Equiv
variable {I X D J : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype D] [DecidableEq D] [Fintype J]
    {i j k : I} {s : Finset I} {P : FiniteLaw J} {Z : J → ℝ} {N : ℕ}

theorem pair_step (h : NormalMoments P Z N) (v : X → D → ℂ)
    {U : (I → X) → ℂ} (hs : Stable s U)
    (hn : s.card ≤ N) (hi : i ∉ s) (hj : j ∈ s) :
    (∑ x, U x * predicted P Z v (insert i s) x) =
      s.card * ∑ x, U x * (pairing (v (x i)) (v (x j)) * predicted P Z v (s.erase j) x) := by
  have he (x : I → X) : predicted P Z v (insert i s) x =
      ∑ l ∈ s, pairing (v (x i)) (v (x l)) * predicted P Z v (s.erase l) x := by
    unfold predicted forms
    simp only [Finset.prod_insert hi,Function.comp_apply]
    exact wick h s (v ∘ x) hn (v (x i))
  conv_lhs =>
    simp only [he,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun l hl => partner_sum P Z v hs hi hl hj

abbrev Slots (I : Type*) := I × Bool

def slots (s : Finset I) := s ×ˢ (Finset.univ : Finset Bool)

omit [Fintype I] [DecidableEq I] in
theorem card_slots (s : Finset I) : (slots s).card = 2*s.card := by
  simp [slots,mul_comm]

omit [Fintype I] in
theorem slots_insert (_hi : i ∉ s) :
    slots (insert i s) = insert (i,false) (insert (i,true) (slots s)) := by
  ext ⟨j,b⟩
  cases b <;> simp [slots]
  
omit [Fintype X] [Fintype I] in
theorem Stable.mono {U : (I → X) → ℂ} {t : Finset I} (h : Stable s U) (ht : t ⊆ s) :
    Stable t U := fun _ ha _ hb => h _ (ht ha) _ (ht hb)

def contractions (s : Finset I) (v : X → D → ℂ) (x : Slots I → X) :=
  ∏ i ∈ s, pairing (v (x (i,false))) (v (x (i,true)))

theorem wick_sum (h : NormalMoments P Z N) (v : X → D → ℂ)
    (s : Finset I) (hn : 2*s.card ≤ N) (U : (Slots I → X) → ℂ) (hs : Stable (slots s) U) :
    (∑ x, U x * predicted P Z v (slots s) x) =
      (pairs s.card:ℂ) * ∑ x, U x * contractions s v x := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    unfold predicted forms
    simp [slots,contractions,pairs,avg_const]
  | @insert i s hi ih =>
    have ha : (i,true) ∉ slots s := by simp [slots,hi]
    have hb : (i,false) ∉ insert (i,true) (slots s) := by simp [slots,hi]
    rw [Finset.card_insert_of_notMem hi] at hn ⊢
    rw [slots_insert hi] at hs ⊢
    have he : (insert (i,true) (slots s)).card = 2*s.card+1 := by
      rw [Finset.card_insert_of_notMem ha,card_slots]
    let T := fun x : Slots I → X => pairing (v (x (i,false))) (v (x (i,true)))
    have ht : Stable (slots s) (fun x => U x*T x) := by
      intro j hj k hk x
      have hj' : j.1 ∈ s := (Finset.mem_product.mp hj).1
      have hk' : k.1 ∈ s := (Finset.mem_product.mp hk).1
      have hx (b) : replaceSlots X j k x (i,b) = x (i,b) := by
        rw [replaced,swap_apply_of_ne_of_ne]
        · intro heq; subst j; exact hi hj'
        · intro heq; subst k; exact hi hk'
      have hu := hs.mono (show slots s ⊆ insert (i,false) (insert (i,true) (slots s))
        from fun _ hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
      simp only [T,hx,hu j hj k hk]
    have hh := ih (by omega) _ ht
    have hu := hs.mono (Finset.subset_insert _ _)
    rw [pair_step h v hu (by omega) hb (Finset.mem_insert_self _ _),he,Finset.erase_insert ha]
    have hc (x) : contractions (insert i s) v x = T x * contractions s v x :=
      Finset.prod_insert hi
    simp only [T, mul_assoc] at hh
    simp only [hc,T]
    rw [hh,pairs_step]
    push_cast
    ring

end Quadrature
end Visibility
