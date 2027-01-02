module

public import Astra.PairSpread

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw

variable {L X : Type} [Fintype L] [Nontrivial L] [Fintype X]
    (S : Sym L) (p : FiniteLaw X) (m : X → Law L)

omit [Nontrivial L] in
theorem pair_average {μ : Law L}
    (hm : ∀ ν, p.expect (fun x => S.coupling (m x) ν) = S.coupling μ ν) :
    p.expect (fun x => p.expect fun y => S.pairRemainder (m x) (m y)) =
    4*(p.expect (fun x => S.Hamiltonian (m x))-S.Hamiltonian μ) := by
  have h₁ x : p.expect (fun y => S.coupling (m x) (m y)) = S.coupling (m x) μ := by
    simp only [S.coupling_comm (m x),hm]
  have h₂ : p.expect (fun x => S.coupling μ (m x)) = S.coupling μ μ := by
    simp only [S.coupling_comm μ,hm]
  simp only [pairRemainder,Hamiltonian,expect_sub,expect_const,expect_div,h₁,hm,h₂]
  ring

theorem average_error {μ : Law L}
    (hm : ∀ ν, p.expect (fun x => S.coupling (m x) ν) = S.coupling μ ν)
    {B V : ℝ} (F : Finset (Direction L Bool)) {r : X → ℝ}
    (he : ∀ x y, |S.pairRemainder (m x) (m y)| ≤ S.energyCost *
        (r x+r y+B*S.testsTotal (gapEval (m x) (m y)) F)^2)
    (hr : p.expect (fun x => r x^2) ≤ V)
    (hc : ∀ a, fluctuation p m (fun u => u.val a) ≤ V)
    (hp : ∀ R ∈ F, fluctuation p m (S.probe R.law) ≤ V) :
    |p.expect (fun x => S.Hamiltonian (m x))-S.Hamiltonian μ| ≤
      S.energyCost*(4+B^2*testCount F)/2*V := by
  let H x y := S.testsTotal (gapEval (m x) (m y)) F
  have hh := p.abs_expect_dom (fun x => p.abs_expect_dom (he x))
  rw [pair_average S p m hm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hh
  simp only [expect_mul_left] at hh
  have hu : p.spread (fun x y => r x+r y+B*H x y) ≤
      2*(4*V+B^2*(testCount F*V)) := by
    apply (p.spread_add (fun x y => r x+r y) (fun x y => B*H x y)).trans
    rw [p.spread_scale H B]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((p.spread_noise r).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (mul_le_mul_of_nonneg_left (S.total_spread p m F hc hp) (sq_nonneg _))) (by norm_num)
  have hv := hh.trans (mul_le_mul_of_nonneg_left hu S.energyCost_pos.le)
  linarith only [hv]

variable [DecidableEq L]

theorem average_control {T : ℝ} (hT : 0 ≤ T) :
    ∃ (F : Finset (Direction L Bool)) (C : ℝ), 0 < C ∧
    ∀ t ∈ Set.Icc (0:ℝ) T, ∀ K, CommonInput K →
    ∀ {I : Type} [Fintype I] (P : FiniteLaw I) (M : I → Law L) (μ : Law L),
    (∀ ν, P.expect (fun x => S.coupling (M x) ν) = S.coupling μ ν) →
    ∀ V : ℝ, P.expect (fun x => S.readSize t K (M x)^2) ≤ V →
    (∀ a, fluctuation P M (fun u => u.val a) ≤ V) →
    (∀ R ∈ F, fluctuation P M (S.probe R.law) ≤ V) →
    |P.expect (fun x => S.Hamiltonian (M x))-S.Hamiltonian μ| ≤ C*V := by
  obtain ⟨F,B,hB,h⟩ := S.pair_control hT
  have := S.energyCost_pos
  refine ⟨F,S.energyCost*(4+B^2*testCount F)/2,by unfold testCount; positivity,?_⟩
  intro t ht K hK I _ P M μ hμ V hv hc hp
  exact S.average_error P M hμ F (fun x y => h t ht K hK (M x) (M y)) hv hc hp

end Astra.Sym
