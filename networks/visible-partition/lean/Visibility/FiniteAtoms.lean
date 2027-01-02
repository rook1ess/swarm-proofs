module
public import Visibility.SeparateFinite

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {C : Type*} [Fintype C] {p x y w : C → ℝ}

abbrev Orders (C : Type*) [Fintype C] := Fin (Fintype.card C + Fintype.card C + 1)

def profile (p x : C → ℝ) (i : Orders C) := moment p x i.val

theorem profile_cont (p : C → ℝ) : Continuous (profile p) := by
  unfold profile moment
  fun_prop

theorem profile_range (hp : ∀ a, 0 < p a) (he : profile p x = profile p y) (a : C) :
    ∃ b, y b = x a := by
  classical
  let z : C ⊕ C → ℝ := Sum.elim x y
  let q : C ⊕ C → ℝ := Sum.elim p (fun c => -p c)
  have h (k) (hk : k ≤ (Finset.univ : Finset (C ⊕ C)).card) : moment q z k = 0 := by
    rw [Finset.card_univ,Fintype.card_sum] at hk
    have hh : moment p x k = moment p y k := congrFun he ⟨k,Nat.lt_succ_of_le hk⟩
    rw [moment,Fintype.sum_sum_type]
    simp only [q,z,Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
    exact sub_eq_zero.mpr hh
  have hz := isolate_moment z (x a) Finset.univ q h (by simp)
  by_contra! hn
  rw [Fintype.sum_sum_type] at hz
  simp [q,z,hn] at hz
  have hs : 0 < ∑ b, if x b = x a then p b else 0 :=
    Finset.sum_pos' (fun i _ => by split; exact (hp i).le; exact le_rfl)
      ⟨a,Finset.mem_univ _,by simpa using hp a⟩
  exact hs.ne' hz

theorem same_profile (hp : ∀ a, 0 < p a) (he : profile p x = profile p y)
    (hx : Function.Injective x) : ∃ e : C ≃ C, y = x ∘ e := by
  choose r hr using profile_range hp he
  have hi : Function.Injective r := fun a b h => hx ((hr a).symm.trans
    ((congrArg y h).trans (hr b)))
  let e := Equiv.ofBijective r ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨e.symm,?_⟩
  funext a
  obtain ⟨b,rfl⟩ := e.surjective a
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact hr b

theorem signed_ne (hw : ∃ a, w a ≠ 0) (hx : Function.Injective x) :
    ∃ i : Orders C, profile w x i ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := hw
  have he := isolate_moment x (x a) Finset.univ w (fun k hk => h ⟨k,by
    rw [Finset.card_univ] at hk; omega⟩) (by simp)
  simp only [hx.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  exact ha he

theorem common_score (hp : ∀ a, 0 < p a) (hw : ∃ a, w a ≠ 0) (hx : Function.Injective x) :
    ∃ c : Orders C → ℝ, (∀ i, c i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ y, profile p x = profile p y → combine (profile w y) c ≠ 0 := by
  classical
  obtain ⟨c,hc,h⟩ := combine_ne (Finset.univ : Finset (C ≃ C))
    (fun e => profile w (x ∘ e)) (fun e _ => signed_ne hw (hx.comp e.injective))
  refine ⟨c,hc,fun y he => ?_⟩
  obtain ⟨e,rfl⟩ := same_profile hp he hx
  exact h e (Finset.mem_univ e)

end ScoreTest
end Visibility
