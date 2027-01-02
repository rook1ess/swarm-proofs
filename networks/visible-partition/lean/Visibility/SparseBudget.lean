module
public import Astra.FiniteLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin

/-- The budget m diverges, while n / m also diverges. The order of
coordinates is (m,n). -/
def sparseBudgets : Filter (ℕ × ℕ) where
  sets := {S | ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N*m ≤ n → (m,n) ∈ S}
  univ_sets := ⟨0,fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨N,h⟩ e
    exact ⟨N,fun m n hm hn => e (h m n hm hn)⟩
  inter_sets := by
    rintro _ _ ⟨N,hN⟩ ⟨K,hK⟩
    refine ⟨max N K,fun m n hm hn => ⟨hN m n ((le_max_left _ _).trans hm) ?_,
      hK m n ((le_max_right _ _).trans hm) ?_⟩⟩
    · exact (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hn
    · exact (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hn

theorem sparse_iff {P : ℕ × ℕ → Prop} : (∀ᶠ z in sparseBudgets, P z) ↔
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N*m ≤ n → P (m,n) := Iff.rfl

instance sparse_nonempty : NeBot sparseBudgets := by
  apply neBot_iff.mpr
  intro h
  obtain ⟨N,hN⟩ := sparse_iff.mp (show ∀ᶠ _ in sparseBudgets, False by simp [h])
  exact hN N (N*N) le_rfl le_rfl

theorem budget_large : Tendsto (fun z : ℕ × ℕ => z.1) sparseBudgets atTop :=
  tendsto_atTop.mpr fun N => sparse_iff.mpr ⟨N,fun _ _ h _ => h⟩

theorem size_large : Tendsto (fun z : ℕ × ℕ => z.2) sparseBudgets atTop := by
  apply tendsto_atTop.mpr
  intro N
  refine sparse_iff.mpr ⟨N+1,fun m n hm hn => ?_⟩
  exact (le_trans (show N ≤ N+1 by omega)
    (Nat.le_mul_of_pos_right _ (by omega : 0 < m))).trans hn

theorem ratio_zero (a : ℝ) :
    Tendsto (fun z : ℕ × ℕ => (z.1:ℝ)*a/(z.2+1)) sparseBudgets (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (|a|/ε)
  apply sparse_iff.mpr
  refine ⟨N,fun m n _ hn => ?_⟩
  change dist ((m:ℝ)*a/(n+1)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_div,abs_mul,Nat.abs_cast,
    abs_of_pos (by positivity : (0:ℝ) < n+1),div_lt_iff₀ (by positivity)]
  have h₀ := (div_lt_iff₀ hε).mp hN
  have h₁ : (N:ℝ)*m ≤ n := by exact_mod_cast hn
  linarith only [hε,mul_le_mul_of_nonneg_left h₀.le (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h₁ hε.le]

theorem budget_range {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ z in sparseBudgets, P z.1 z.2) :
    ∀ᶠ z in sparseBudgets, ∀ k : ℕ, z.2 ≤ 2*k → P z.1 k := by
  obtain ⟨N,hN⟩ := sparse_iff.mp h
  refine sparse_iff.mpr ⟨2*N,fun m n hm hn k hk => ?_⟩
  rw [mul_assoc] at hn
  exact hN m k (by omega) (by change n ≤ 2*k at hk; omega)

theorem budget_succ {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ z in sparseBudgets, P z.1 (z.2+1)) :
    ∀ᶠ z in sparseBudgets, P z.1 z.2 := by
  filter_upwards [budget_range (P := fun m n => P m (n+1)) h,
    size_large.eventually (eventually_ge_atTop 2)] with z hh hz
  have ha : 2 ≤ z.2 := hz
  simpa [Nat.sub_add_cancel (show 1 ≤ z.2 by omega)] using hh (z.2-1) (by omega)

end Pin
end Visibility
