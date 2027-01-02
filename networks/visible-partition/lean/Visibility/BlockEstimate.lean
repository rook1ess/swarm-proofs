module
public import Visibility.ObservedLoss
public import Visibility.FrontControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net Holdout RecoveryFit Astra.Binary
namespace SBM
variable {q m H : ℕ} [NeZero m] (M : SBM (Fin q)) (E : Experiment)
    (π : Grouping (Fin q) (Fin E.claim)) {b ε : ℝ}

theorem initial_prob (A : Sample (E.front m) (Fin q) → Prop) :
    prob (M.joint (E.size m) 1) (fun z => A (initialData E z)) =
      prob (M.joint (E.front m) E.u) A :=
  M.prefix_expect (Nat.le_add_right (E.front m) m)
    (E.test_rate m (Nat.pos_of_ne_zero (NeZero.ne m))) (hit A)

theorem block_fit (hl : M.Classes π (M.leftLaw 1).val)
    (hb : 1 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (ha : M.Adequate E b H) (hc : E.sampleCost b ≤ H*(ε/2)) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ [NeZero m],
      prob (M.joint (E.size m) 1) (fun z => E.checkBlock m z.2 ∧
        ¬ Fits (M.quotient π) 1 (E.blockEstimate m z.2) m (countError H+rateError H)) ≤ ε := by
  filter_upwards [M.ready_high E π hl ha.positive (half_pos hε),
    E.front_large.eventually (small_eventually E.u_pos hb),
    template_fit ha.positive] with m h₁ h₂ h₃
  intro inst
  let P := M.joint (E.size m) 1
  let W := fun z : Sample (E.size m) (Fin q) => M.unready E π H (initialData E z)
  let A := fun z : Sample (E.size m) (Fin q) => E.checkBlock m z.2 ∧
    ¬ Fits (M.quotient π) 1 (E.blockEstimate m z.2) m (countError H+rateError H)
  have hw : prob P W ≤ ε/2 := (M.initial_prob E (M.unready E π H)).le.trans (@h₁ inst)
  have hp := ha.positive
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : 0 < H/Real.sqrt m := by positivity
  have hf : P.expect (M.sampleLoss E π) ≤ H/Real.sqrt m*(ε/2) :=
    (M.sample_error E π h₂.2 hu).trans
      ((div_le_div_of_nonneg_right hc (Real.sqrt_nonneg m)).trans_eq (by ring))
  have h : H/Real.sqrt m * (prob P A - prob P W) ≤ P.expect (M.sampleLoss E π) := by
    apply validate_bound P hd (fun _ => loss_nonneg _ _ _)
    intro z hz hs
    refine ⟨hz.1,fun h => hz.2 ?_⟩
    exact h₃ (M.planted_good E π hu ha h.1 hs) h.2
  change prob P A ≤ ε
  linarith only [hw,le_of_mul_le_mul_left (h.trans hf) hd]

theorem block_tight (hl : M.Classes π (M.leftLaw 1).val) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ m in atTop, ∀ [NeZero m],
      prob (M.joint (E.size m) 1) (fun z => E.checkBlock m z.2 ∧
        ¬ Fits (M.quotient π) 1 (E.blockEstimate m z.2) m R) ≤ ε := by
  obtain ⟨_,b,_,hb,hu⟩ := M.two_sided_bound
  obtain ⟨H,ha,hc⟩ := ((M.adequate_large E b).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (E.sampleCost b/(ε/2))))).exists
  exact ⟨_,add_nonneg (countError_nonneg ha.positive) (rateError_nonneg ha.positive),
    M.block_fit E π hl hb (fun i j => (hu i j).2) ha ((div_le_iff₀ (half_pos hε)).mp hc) hε⟩

end SBM
end Visibility
