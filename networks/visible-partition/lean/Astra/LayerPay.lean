module

public import Astra.ReadDetection

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Supply

variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {M t a b δ : ℝ} {μ ν α β : Law L} {A : Supply L}

def signedPrice (μ ν : Law L) (δ : ℝ) (u : Msg L) :=
  gapEval μ ν (fun v => Λ (S.link u v)) + δ

def layerPay (μ ν : Law L) (δ : ℝ) (α : Law L) (j : ℕ) :=
  evalLaw (S.layerLaw j α) (S.signedPrice μ ν δ)

omit [Nontrivial L] in
theorem signed_cont (μ ν : Law L) (δ : ℝ) : Continuous (S.signedPrice μ ν δ) :=
  ((S.probe_cont μ).sub (S.probe_cont ν)).add continuous_const

omit [Nontrivial L] in
theorem price_eval (μ ν α : Law L) (δ : ℝ) :
    evalLaw α (S.signedPrice μ ν δ) = S.coupling α μ-S.coupling α ν+δ := by
  have hv : S.signedPrice μ ν δ = fun u => S.probe μ u-S.probe ν u+δ := rfl
  erw [evalLaw,hv,integral_add (compact_int ((S.probe_cont μ).sub (S.probe_cont ν))) (integrable_const _),
    integral_sub (compact_int (S.probe_cont μ)) (compact_int (S.probe_cont ν)),
    integral_const,probReal_univ,one_smul]
  rfl

omit [Nontrivial L] in
theorem price_nonneg (hp : ∀ ρ : Law L, Centered ρ → S.coupling ν ρ-S.coupling μ ρ ≤ δ) :
    NonnegTest (S.signedPrice μ ν δ) := by
  refine ⟨S.signed_cont μ ν δ,fun ρ hρ => ?_⟩
  rw [price_eval,S.coupling_comm ρ μ,S.coupling_comm ρ ν]
  linarith only [hp ρ hρ]

theorem price_sum (μ ν : Law L) (δ : ℝ) :
    S.layerPay μ ν δ μ 0+S.layerPay μ ν δ ν 0 =
    2*(S.Hamiltonian μ-S.Hamiltonian ν+δ) := by
  rw [layerPay,layerPay,layerLaw,id_eq,id_eq,price_eval,price_eval,S.coupling_comm ν μ]
  unfold Hamiltonian
  ring

theorem price_difference (μ ν : Law L) (δ : ℝ) (j : ℕ) :
    S.layerPay μ ν δ μ j-S.layerPay μ ν δ ν j = S.fadedPair j (gapEval μ ν) := by
  have hh : S.layerPay μ ν δ = fun α j =>
      evalLaw α (fun u => gapEval μ ν (fun v => Λ (S.link (S.layers j u) v)))+δ := by
    funext α j
    rw [layerPay,layer_int _ _ (S.signed_cont _ _ _),evalLaw,evalLaw]
    unfold signedPrice
    erw [integral_add (compact_int (((S.probe_cont μ).sub (S.probe_cont ν)).comp (S.layers_cont j)))
      (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  rw [hh]
  dsimp only
  rw [add_sub_add_right_eq_sub]
  rfl

theorem price_mixed [DecidableEq L] (μ ν : Law L) (δ : ℝ) (j : ℕ)
    (he : sizeAt S.testBase (gapEval α β) ≤ a) :
    |S.layerPay μ ν δ α j-S.layerPay μ ν δ β j| ≤
      S.energyCost*(a*sizeAt S.testBase (gapEval μ ν)) := by
  have hc : Continuous (fun u => gapEval μ ν (fun v => Λ (S.link u v))) :=
    (S.probe_cont μ).sub (S.probe_cont ν)
  change |gapEval (S.layerLaw j α) (S.layerLaw j β) (S.signedPrice μ ν δ)| ≤ _
  unfold signedPrice
  rw [(linear_gap _ _).plus hc continuous_const,gap_const,add_zero]
  apply (S.mixed_bound _ _ μ ν).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((S.layer_size _ _ j).trans he)
      ((limited_gap μ ν).size_nonneg S.base_gt.le)) S.energyCost_pos.le

end Astra.Sym
