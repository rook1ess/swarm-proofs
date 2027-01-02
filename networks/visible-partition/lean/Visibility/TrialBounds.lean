module
public import Visibility.Trial

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net.Experiment
open Real
variable (E : Experiment)

def factor (b : ℝ) := exp (2*((E.w+2:ℕ):ℝ)^2*b)

theorem factor_pos (b : ℝ) : 0 < E.factor b := exp_pos _

theorem large {b : ℝ} : ∀ᶠ n in atTop, 0 < E.batch n ∧
    0 < (E.size (E.batch n):ℝ) ∧ 2*b ≤ (E.size (E.batch n):ℝ) := by
  exact (E.batch_large.eventually (eventually_gt_atTop _)).and
    ((tendsto_natCast_atTop_atTop.comp E.size_large).eventually
      ((eventually_gt_atTop _).and (eventually_ge_atTop _)))

end Net.Experiment

namespace SBM
open Net
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (E : Experiment) {n : ℕ} {b d ε : ℝ}

theorem test_control (hn : 0 < E.batch n) [NeZero (E.batch n)]
    (hb : ∀ i j, M.kernel i j ≤ b) (hk : 0 < (E.size (E.batch n):ℝ))
    (hu : 2*b ≤ (E.size (E.batch n):ℝ)) :
    let p := prob (M.law n 1) (E.test n)
    let q := prob (M.splitLaw E.s (E.w*E.batch n) (E.batch n))
      (result (Fin E.arity) E.order E.τ)
    p^2 ≤ E.factor b * q ∧ (1-p)^2 ≤ E.factor b * (1-q) := by
  dsimp only
  rw [← M.block_result E]
  let A := E.checkBlock (E.batch n)
  let h := E.fits n
  have hp : prob (M.law n 1) (E.test n) =
      prob (M.joint n 1) (fun z => A (prefixSample h z).2) := by
    rw [prob,← M.marginal]
    apply expect_congr
    intro z
    unfold hit A
    rw [E.test_eq hn]
    rfl
  have hq : prob (M.law (E.size (E.batch n)) 1) A =
      prob (M.joint (E.size (E.batch n)) 1) (fun z => A z.2) := by
    rw [prob,← M.marginal]; rfl
  rw [hp,hq]
  constructor
  · exact M.prefix_control h _ (E.slack n) hk hb hu (fun z => A z.2)
  · rw [← prob_compl,← prob_compl]
    exact M.prefix_control h _ (E.slack n) hk hb hu (fun z => ¬ A z.2)

theorem test_null (π : Grouping L C) (hd : 0 < d) (hb : 1 ≤ b) (hε : 0 < ε)
    (hsmall : Fintype.card C < E.claim) :
    ∀ᶠ n in atTop, ∀ M ∈ box L d b ∩ mergeSet π 1, prob (M.law n 1) (E.test n) ≤ ε := by
  let δ := ε^2/E.factor b
  have hδ : 0 < δ := div_pos (by positivity) (E.factor_pos b)
  have he := detection_null π (Fin E.arity) E.width_pos E.s_pos E.u_pos E.u_lt
    E.training_rate hd hb E.τ_pos hδ (show Fintype.card C ≤ E.order from Nat.le_of_lt_succ hsmall)
  filter_upwards [E.large (b := b),E.batch_large.eventually he] with n hn h M hM
  have ik : NeZero (E.batch n) := ⟨hn.1.ne'⟩
  have h' := @h inferInstance ik M hM
  apply le_of_sq_le_sq _ hε.le
  exact (M.test_control E hn.1 (fun i j => (hM.1.2 i j).2) hn.2.1 hn.2.2).1.trans
    ((mul_le_mul_of_nonneg_left h' (E.factor_pos b).le).trans_eq
      (mul_div_cancel₀ _ (E.factor_pos b).ne'))

theorem test_power (h :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ [NeZero (E.w*m)] [NeZero m],
      1 - prob (M.splitLaw E.s (E.w*m) m) (result (Fin E.arity) E.order E.τ) ≤ ε)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 - prob (M.law n 1) (E.test n) ≤ ε := by
  obtain ⟨b,_,hb⟩ := M.bound
  have hd : 0 < ε^2/E.factor b := div_pos (by positivity) (E.factor_pos b)
  filter_upwards [E.large (b := b),E.batch_large.eventually (h _ hd)] with n hn h'
  have ik : NeZero (E.batch n) := ⟨hn.1.ne'⟩
  apply le_of_sq_le_sq _ hε.le
  exact (M.test_control E hn.1 hb hn.2.1 hn.2.2).2.trans
    ((mul_le_mul_of_nonneg_left (@h' inferInstance ik) (E.factor_pos b).le).trans_eq
      (mul_div_cancel₀ _ (E.factor_pos b).ne'))

end SBM
end Visibility
