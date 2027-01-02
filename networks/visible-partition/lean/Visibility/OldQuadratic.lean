module
public import Visibility.OldTerm

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

omit [NeZero n] in
theorem sample_series_le {J : Type*} (p : FiniteLaw (Fin n)) (P : FiniteLaw (Labels n L))
    (K : Labels n L → FiniteLaw Y) (hm : 0 < m) {F : J → Eval (Labels n L)}
    {G : Eval (Labels n L)} {f : J → ℝ} {A : ℝ}
    (hs : ∀ Q, HasSum (fun j => F j Q) (G Q)) (ha : HasSum f A)
    (hle : ∀ j, sample p (labelsAt n) P K m (F j) ≤ f j) :
    sample p (labelsAt n) P K m G ≤ A := by
  have h := sample_limit p (labelsAt n) P K (F := fun (s : Finset J) Q => ∑ j ∈ s, F j Q)
    (G := G) (l := atTop) (fun Q => hs Q) m
  apply le_of_tendsto_of_tendsto h ha
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [sample_sum _ _ _ _ _ hm]
  exact Finset.sum_le_sum fun j _ => hle _

def oldRisk (t : ℝ) (l : L) (Q : FiniteLaw (Labels n L)) :=
  (M.birth t Q).expect (M.oldMean t l Q)

theorem old_risk (sm : Small (t/n) b) (hb : 1 ≤ b) {d : ℝ} (hd : 0 < d)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m)
    (K : Labels n L → FiniteLaw Y) (l : L) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.oldRisk t l) ≤
      exp (-t)*exp (t*d⁻¹*(4*b^2)) * (exp (t*b)*M.oldScale t b n m) := by
  have ht : 0 ≤ t := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  refine sample_series_le _ _ _ hm (F := fun k Q => pois t k * M.oldTerm t l k Q)
    (fun Q => M.exact_birth sm (fun a c => (hw a c).2) Q (M.oldMean t l Q))
    (quadratic_majorant t b d⁻¹ (exp (t*b)*M.oldScale t b n m)) ?_
  intro k
  rw [sample_mul,mul_assoc (pois t k)]
  exact mul_le_mul_of_nonneg_left (M.sample_old_term sm hb hd hw hm K l k) (pois_nonneg ht k)

end SBM
end Visibility
