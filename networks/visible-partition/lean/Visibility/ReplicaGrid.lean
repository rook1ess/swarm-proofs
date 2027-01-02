module
public import Visibility.WeightMesh

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable {N : ℕ}

abbrev Index (L : Type*) (N k : ℕ) := L → Fin ((N+1)*(k+1))

def grid (d b r : ℝ) (i : Index L N k) (a : L) :=
  min b (d + meshWidth d r k * (i a).val)

omit [Fintype L] in
theorem grid_box (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (i : Index L N k) :
    Box d b (grid d b r i) := fun _ =>
  ⟨le_min hb (le_add_of_nonneg_right (mul_nonneg (width_pos hd hr k).le (Nat.cast_nonneg _))),
    min_le_left _ _⟩

omit [Fintype L] in
theorem grid_cover (hd : 0 < d) (hr : 1 ≤ r) (hN : b ≤ d/(2*(1+r))*N)
    (hg : Box d b g) (k : ℕ) :
    ∃ i : Index L N k, ∀ a, |g a-grid d b r i a| ≤ meshWidth d r k := by
  let w := meshWidth d r k
  have hp : 0 < w := width_pos hd hr k
  have hl (a) : g a-d ≤ w * (N*(k+1:ℝ)) := by
    have he : w * (N*(k+1:ℝ)) = d/(2*(1+r))*N := by unfold w meshWidth; field_simp
    rw [he]
    exact (sub_le_self (g a) hd.le).trans ((hg a).2.trans hN)
  let f := fun a => (g a-d)/w
  have h (a) : ⌊f a⌋₊ < (N+1)*(k+1) := by
    have he : f a ≤ ((N*(k+1):ℕ):ℝ) := by
      push_cast
      unfold f
      rw [div_le_iff₀ hp,mul_comm]
      exact hl a
    have hi := Nat.floor_le_of_le he
    rw [Nat.add_mul];omega
  let i : Index L N k := fun a => ⟨_,h a⟩
  refine ⟨i,?_⟩
  intro a
  have hx := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hg a).1) hp.le)
  have hl' : d + w * (i a).val ≤ g a := by
    have he := (le_div_iff₀ hp).mp hx
    change d + w * (⌊f a⌋₊:ℝ) ≤ g a
    unfold f; linarith
  have hv : grid d b r i a = d+w*(i a).val := min_eq_right (hl'.trans (hg a).2)
  rw [hv,abs_of_nonneg (sub_nonneg.mpr hl')]
  have he := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (f a))
  change g a-(d+w*(⌊f a⌋₊:ℝ)) ≤ w
  unfold f at he ⊢
  linarith

theorem grid_size (L : Type*) [Fintype L] [DecidableEq L] (N k : ℕ) :
    (Fintype.card (Index L N k):ℝ) =
      ((N+1:ℝ)*(k+1)) ^ Fintype.card L := by simp [Index]

def meshSum [DecidableEq L] (D : Dual L) (hd : 0 < d) (b r : ℝ) (N k : ℕ) :=
  ∑ i : Index L N k, (sheet D hd (grid d b r i) k / r^k)^2

theorem grid_domination [DecidableEq L] (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hN : b ≤ d/(2*(1+r))*N) {U : ℝ} (hu : ∀ k, meshSum D hd b r N k ≤ U) :
    radius D hd b r ^ 2 ≤ 4*U := by
  have hp : 0 ≤ U := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hu 0)
  have hv : radius D hd b r ≤ √U + radius D hd b r/2 := by
    apply radius_le D hd hb hr
    intro k g hg
    obtain ⟨i,hi⟩ := grid_cover hd hr hN hg k
    have hs := sheet_mesh D hd hb hr (grid_box hd hb hr i) hg hi
    apply hs.trans
    rw [add_mul]
    apply add_le_add _ le_rfl
    rw [← div_le_iff₀ (by positivity)]
    apply (Real.le_sqrt (div_nonneg (sheet_nonneg _ _ _ _) (by positivity)) hp).mpr
    apply le_trans _ (hu k)
    exact Finset.single_le_sum (f := fun j : Index L N k =>
      (sheet D hd (grid d b r j) k/r^k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he := pow_le_pow_left₀ (radius_nonneg D hd hb hr)
    (show radius D hd b r ≤ 2*√U by linarith only [hv]) 2
  rw [mul_pow,sq_sqrt hp] at he
  linarith only [he]

end ReplicaMetric
end Visibility
