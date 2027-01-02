module
public import Visibility.ParamChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
variable {n : ℕ} {x y : ℝ}

def bins (n : ℕ) := n^3 + 1

def bucket (n : ℕ) (x : ℝ) : Fin (bins n) :=
  ⟨min ⌊(n:ℝ)^2*x⌋₊ (n^3),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem bucket_eq (hx : x ≤ n) : (bucket n x).val = ⌊(n:ℝ)^2*x⌋₊ := by
  apply min_eq_left
  have h : (n:ℝ)^2 * x ≤ ↑(n^3 : ℕ) := by
    rw [Nat.cast_pow,pow_succ (n:ℝ) 2]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  exact Nat.floor_le_of_le h

theorem bucket_close (hn : 0 < (n:ℝ)) (hx : x ∈ Set.Icc (0:ℝ) n)
    (hy : y ∈ Set.Icc (0:ℝ) n) (he : bucket n x = bucket n y) :
    |x-y| ≤ 1/(n:ℝ)^2 := by
  have h := congrArg Fin.val he
  rw [bucket_eq hx.2,bucket_eq hy.2] at h
  rw [le_div_iff₀ (by positivity),← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_mul,abs_le]
  have h₁ := Nat.floor_le (mul_nonneg (sq_nonneg (n:ℝ)) hx.1)
  have h₂ := Nat.lt_floor_add_one ((n:ℝ)^2*x)
  rw [h] at h₁ h₂
  have h₃ := Nat.floor_le (mul_nonneg (sq_nonneg (n:ℝ)) hy.1)
  have h₄ := Nat.lt_floor_add_one ((n:ℝ)^2*y)
  constructor <;> linarith

abbrev Cell (L : Type*) (n : ℕ) := (L ⊕ (L × L)) → Fin (bins n)

theorem cell_size (L : Type*) [Fintype L] [DecidableEq L] (n : ℕ) :
    Fintype.card (Cell L n) = (n^3+1)^(Fintype.card L+Fintype.card L*Fintype.card L) := by
  unfold Cell
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
  rfl

end Net

namespace SBM
open Net
variable {L : Type*} [Fintype L] (M N : SBM L) {n : ℕ}

def cell (n : ℕ) : Cell L n
  | .inl i => bucket n (M.prior.weight i)
  | .inr (i,j) => bucket n (M.kernel i j)

theorem cell_close (hn : 1 ≤ (n:ℝ)) (hm : ∀ i j, M.kernel i j ≤ n)
    (hu : ∀ i j, N.kernel i j ≤ n) (h : M.cell n = N.cell n) :
    M.Close N (1/(n:ℝ)^2) := by
  have hn' := zero_lt_one.trans_le hn
  constructor
  · intro i
    exact bucket_close hn' ⟨M.prior.nonneg i,(Pin.weight_le _ i).trans hn⟩
      ⟨N.prior.nonneg i,(Pin.weight_le _ i).trans hn⟩ (congrFun h (.inl i))
  · intro i j
    exact bucket_close hn' ⟨(M.positive i j).le,hm _ _⟩ ⟨(N.positive i j).le,hu _ _⟩
      (congrFun h (.inr (i,j)))

theorem mesh_limit (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, n * (C*(1/(n:ℝ)^2)) ≤ ε := by
  have ht : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop C
  filter_upwards [ht.eventually_lt_const hε,eventually_gt_atTop (0:ℕ)] with n hn hp
  exact le_trans (le_of_eq (by field_simp)) hn.le

end SBM
end Visibility
