module
public import Visibility.IncrementWindow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Window
variable {a b : ℕ → ℝ} {ε η : ℝ}

theorem forward (hη : 0 < η) (hhalf : η ≤ 1/2)
    (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k → (k:ℝ) - n ≤ η*n → b n ≤ a k + ε) :
    Window a b ε := by
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  let d := ⌊η*n⌋₊
  have hd : (d:ℝ) ≤ η*n := Nat.floor_le (by positivity)
  have hd' : η*n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have he : d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨n,n+d+1,by omega,le_rfl,by omega,?_,?_⟩
  · rw [Nat.cast_succ,Nat.cast_add]; linarith
  · intro k hnk hk
    apply hn k hnk
    have : (k:ℝ) ≤ n+d := by exact_mod_cast (by omega : k ≤ n+d)
    linarith

theorem backward (hη : 0 < η) (hhalf : η ≤ 1/2)
    (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → (n:ℝ) - k ≤ η*n → b n ≤ a k + ε) :
    Window a b ε := by
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  let d := ⌊η*n⌋₊
  have hd : (d:ℝ) ≤ η*n := Nat.floor_le (by positivity)
  have hd' : η*n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have he : 2*d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) n)]
  have hsub := Nat.cast_sub (R := ℝ) (by omega : d ≤ n)
  refine ⟨n-d,n+1,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.cast_succ,hsub]; linarith
  · intro k hk hkn
    apply hn k (by omega)
    have : ((n-d:ℕ):ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith

theorem choice {T D δ : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (hd : 0 < δ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 2*η*D ≤ ε ∧ 2*η*T ≤ δ := by
  let η := min (1/2) (min (ε/(2*(D+1))) (δ/(2*T)))
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_rfl : η ≤ _)
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,h₁,?_,?_⟩
  · linarith [(le_div_iff₀ (by positivity)).mp h₃]
  · linarith [(le_div_iff₀ (by positivity)).mp h₄]

end Window
end Visibility
