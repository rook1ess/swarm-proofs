module
public import Visibility.ParamTemplate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
variable {j H m D : ℕ} {A P Q : Tables} {δ ε : ℝ}

theorem single_dist {l : ℕ} (hl : l ≤ 2*D) :
    |P.single D l - Q.single D l| ≤ distance P Q D := by
  unfold distance
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact Finset.single_le_sum (f := fun i : Fin (2*D+1) =>
    |P.single D i.val - Q.single D i.val|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨l,Nat.lt_succ_of_le hl⟩ : Fin (2*D+1)))

theorem pair_dist {l k : ℕ} (hl : l ≤ 2*D) (hk : k ≤ 2*D) :
    |P.pairs D l k - Q.pairs D l k| ≤ distance P Q D := by
  unfold distance
  apply le_add_of_nonneg_of_le (by positivity)
  let f := fun i a : Fin (2*D+1) => |P.pairs D i.val a.val - Q.pairs D i.val a.val|
  let i : Fin (2*D+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  let a : Fin (2*D+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact (Finset.single_le_sum (f := f i) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun b => ∑ c, f b c)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

def errorSize (H : ℕ) := 2*((H:ℝ)*penalty H)

theorem errorSize_nonneg (H : ℕ) : 0 ≤ errorSize H :=
  mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg H) (penalty_pos _).le)

structure Agreement (P Q : Tables) (D : ℕ) (ε : ℝ) : Prop where
  one : ∀ l ≤ 2*D, |P.single D l - Q.single D l| ≤ ε
  two : ∀ l ≤ 2*D, ∀ k ≤ 2*D, |P.pairs D l k - Q.pairs D l k| ≤ ε

theorem agreement (hp : loss P A m ≤ H/Real.sqrt m)
    (hq : loss Q A m ≤ H/Real.sqrt m) (hm : H ≤ m) :
    Agreement P Q H (errorSize H/Real.sqrt m) := by
  have he : distance P A H + distance Q A H ≤ errorSize H/Real.sqrt m := by
    rw [errorSize,two_mul,add_div]
    exact add_le_add (distance_bound hp hm) (distance_bound hq hm)
  constructor
  · intro l hl
    apply (abs_sub_le _ (A.single H l) _).trans
    rw [abs_sub_comm (A.single H l) (Q.single H l)]
    exact (add_le_add (single_dist hl) (single_dist hl)).trans he
  · intro l hl k hk
    apply (abs_sub_le _ (A.pairs H l k) _).trans
    rw [abs_sub_comm (A.pairs H l k) (Q.pairs H l k)]
    exact (add_le_add (pair_dist hl hk) (pair_dist hl hk)).trans he

def radius (H : ℕ) := min 1 (Net.unit H/H/4)

theorem radius_pos (hH : 0 < H) : 0 < radius H :=
  lt_min zero_lt_one (div_pos (div_pos (Net.unit_pos _) (Nat.cast_pos.mpr hH)) (by norm_num))

theorem radius_le (H : ℕ) : radius H ≤ 1 := min_le_left _ _

theorem radius_gap (H : ℕ) : 4*radius H ≤ Net.unit H/H := by
  linarith [show radius H ≤ Net.unit H/H/4 from min_le_right _ _]

def alignment (T U : Template j) (H : ℕ) (e : Equiv.Perm (Fin j)) :=
  Across (Sum.elim (T.position H) (U.position H))
    (Sum.elim (e ∘ T.group.val) U.group.val) (radius H)

theorem match_good {T U : Template j} (ht : T.Good A m H) (hu : U.Good A m H)
    (hc : Within (T.position H) T.group (radius H)) (hm : H ≤ m)
    (he : errorSize H/Real.sqrt m < tolerance H (1/H) (radius H)) :
    ∃ e, alignment T U H e := by
  have hp := ht.positive
  exact matched_of_moments (ρ := T.group) (ν := U.group) ht.size hu.size
    (ht.unit H) (hu.unit H) ht.floor hu.floor (by positivity) (radius_pos hp) (radius_le _)
    (fun a b h => (radius_gap H).trans (ht.gap H a b h))
    (fun a b h => (radius_gap H).trans (hu.gap H a b h)) hc
    (div_nonneg (errorSize_nonneg H) (Real.sqrt_nonneg _))
    (agreement ht.fit hu.fit hm).one he

end RecoveryFit
end Visibility
