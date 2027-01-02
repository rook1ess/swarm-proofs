module
public import Visibility.GapMaximum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace FieldParameters
open Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {T c ε : ℝ}
    {Y Z : Type} [Fintype Y] [Fintype Z]
    (P : FieldParameters M T c Z)

def cap (B ε : ℝ) (k : ℕ) := ε + max 0 (B + Fintype.card L - k * (P.η * P.α))

omit [DecidableEq L] in
theorem cap_next (B ε : ℝ) (k : ℕ) :
    P.cap B ε k ≤ P.cap B ε (k+1) + P.η*P.α := by
  have hp := mul_pos P.se.pos P.tol
  unfold cap
  rw [Nat.cast_succ]
  have h := le_max_right (0:ℝ) (B + Fintype.card L - (k+1) * (P.η * P.α))
  have h' := le_max_left (0:ℝ) (B + Fintype.card L - (k+1) * (P.η * P.α))
  rw [add_assoc]
  apply add_le_add le_rfl
  exact max_le (by linarith) (by linarith)

theorem decrease_gap (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε)
    {B : ℝ} (hB : ∀ u ∈ Set.Ioc 0 T, ∀ x : M.Domain, M.potential u x.val ≤ B) (k : ℕ) :
    ∀ {A : Type} [Fintype A] (W : Side L A),
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t, ∀ ht : 0 < t, t ≤ T → ∀ x : M.Domain,
      W.Steady M ht.le x → P.gap W n t x ≤ P.cap B ε k := by
  induction k with
  | zero =>
    intro A inst W
    filter_upwards [P.slope] with n hn
    intro _ t ht h x _
    apply (P.gap_bound W hB hc ⟨ht,h⟩ (hn t ht h).1 x).trans
    simp only [cap,Nat.cast_zero,zero_mul,sub_zero]
    exact (le_max_right _ _).trans (le_add_of_nonneg_left hε.le)
  | succ k ih =>
    intro A inst W
    have hfields : ∀ᶠ n : ℕ in atTop, ∀ v ∈ P.S, ∀ [NeZero n], ∀ t, ∀ ht : 0 < t,
        t ≤ T → ∀ x : M.Domain, (W.append (P.extra v)).Steady M ht.le x →
          P.gap (W.append (P.extra v)) n t x ≤ P.cap B ε k :=
      P.S.eventually_all.mpr fun v _ => ih (W.append (P.extra v))
    filter_upwards [P.slope,P.close_H W hT,hfields] with n hs hg hf
    intro hn t ht htT x hx
    have hp : 0 < P.cap B ε (k+1) := add_pos_of_pos_of_nonneg hε (le_max_left _ _)
    apply P.cap_step W hT hc hp (fun u hu => (hs u hu.1 hu.2).1) (@hg hn) _ ht htT x hx
    exact fun v hv u hu huT y hy => (hf v hv u hu huT y hy).trans (P.cap_next B ε k)

theorem field_lower (W : Side L Y) (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t, ∀ ht : 0 < t, t ≤ T → ∀ x : M.Domain,
      W.Steady M ht.le x →
      W.potential M t x.val ≤ W.density M t P.m n + c*(1+t) + ε := by
  obtain ⟨B,hB⟩ := base_cap M T
  have hp := mul_pos P.se.pos P.tol
  obtain ⟨k,hk⟩ := exists_nat_gt ((B+Fintype.card L)/(P.η*P.α))
  have he : P.cap B ε k = ε := by
    rw [cap,max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hp).mp hk).le),add_zero]
  filter_upwards [P.slope,P.decrease_gap hT hc hε hB k W] with n hn hh
  intro inst t ht htT x hx
  have h := hh t ht htT x hx
  rw [gap,he] at h
  linarith [P.value_upper W (hn t ht htT).1]

end FieldParameters
end Visibility
