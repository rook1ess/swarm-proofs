module
public import Visibility.WorkSum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

namespace Chain
variable (C : Chain M) (w : ℕ)

def flowAcross (z : ℤ) :=
  ∑ d ∈ Finset.range w, ∑ j ∈ Finset.range (d+1),
    C.totalGain w (z-j) (z-j+(d+1:ℤ))

theorem flow_nonneg (z : ℤ) : 0 ≤ C.flowAcross w z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.gain_pos w _ _

theorem flow_step (z : ℤ) : C.flowAcross w z - C.flowAcross w (z-1) =
    ∑ d ∈ Finset.range w, (C.totalGain w z (z+(d+1:ℤ)) - C.totalGain w (z-(d+1:ℤ)) z) := by
  rw [flowAcross,flowAcross,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  let f := fun j : ℕ => C.totalGain w (z-j) (z-j+(d+1:ℤ))
  have he := Finset.sum_range_sub' f (d+1)
  rw [Finset.sum_sub_distrib] at he
  have h (j : ℕ) : f (j+1) = C.totalGain w (z-1-j) (z-1-j+(d+1:ℤ)) := by
    unfold f
    rw [show z - ((j+1:ℕ):ℤ) = z-1-j by omega]
  simp only [h] at he
  rw [show z-1-(d:ℤ) = z-(d+1:ℤ) by omega,sub_add_cancel] at he
  simpa only [f,Nat.cast_zero,sub_zero] using he

theorem flow_bound (z : ℤ) (hz : (w:ℤ) < z) :
    (2*w+1:ℝ) * ((M.pair (C.tail w) (C.tail w) - M.pair C.low C.low)/2) +
      (C.flowAcross w z - C.flowAcross w (z-1)) ≤ block w z (C.totalGain w z) := by
  let D := M.pair (C.tail w) (C.tail w) - M.pair C.low C.low
  have h₀ : D ≤ C.totalGain w z z + C.totalGain w z z :=
    C.gain_inner w (by omega) (by omega)
  have he (d : ℕ) (hd : d ∈ Finset.range w) :
      D + (C.totalGain w z (z+(d+1:ℤ)) - C.totalGain w (z-(d+1:ℤ)) z) ≤
        C.totalGain w z (z+(d+1:ℤ)) + C.totalGain w z (z-(d+1:ℤ)) := by
    have := Finset.mem_range.mp hd
    have h : D ≤ C.totalGain w z (z-(d+1:ℤ)) + C.totalGain w (z-(d+1:ℤ)) z :=
      C.gain_inner w (by omega) (by omega)
    linarith
  have hh := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  rw [C.flow_step,block]
  change (2*(w:ℝ)+1)*(D/2) + _ ≤ _
  linarith

end Chain

theorem nondecreasing_limit {f g : ℤ → ℝ} {a b : ℝ} (hf : ∀ z, 0 ≤ f z)
    (hg : Tendsto g atTop (𝓝 b)) (hh : ∀ᶠ z in atTop, a + (f z - f (z-1)) ≤ g z) : a ≤ b := by
  by_contra! h
  let d := (a-b)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨z,hz⟩ := eventually_atTop.1 (hh.and (hg.eventually_lt_const
    (show b < a-d by unfold d; linarith)))
  have hle (n : ℕ) : f (z+n) + n*d ≤ f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h₁,h₂⟩ := hz (z+(n+1:ℕ)) (by omega)
      rw [show z + ((n+1:ℕ):ℤ) - 1 = z+n by omega] at h₁
      push_cast at h₁ h₂ ⊢
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (f z / d)
  linarith [(div_lt_iff₀ hd).mp hn,hle n,hf (z+n)]

end Spatial
end Visibility
