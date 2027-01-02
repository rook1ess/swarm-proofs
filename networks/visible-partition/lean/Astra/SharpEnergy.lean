module

public import Astra.LabelFrequency

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Signal Binary
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
    {n : ℕ} [NeZero n] {Y : Type} [Fintype Y] (B : Signal (Labels n L) Y)

def errorMoment (t : ℝ) (K : Law L → Law L) :=
  (S.model.iid n).after B.send fun r => S.readSize t K (empirical r)^2

theorem probe_variance (R : Direction L Bool) :
    let p := S.model.iid n
    fluctuation (p.output B.send) (fun y => empirical (p.posterior B.send y))
      (S.probe R.law) = B.incrementVar (R.mark S n) p := by
  intro p
  have he (r : FiniteLaw (Labels n L)) :
      evalLaw (empirical r) (S.probe R.law) = (R.mark S n).cost r :=
    (R.mark_cost S r).symm
  unfold fluctuation
  simp only [he,covariance_centered,incrementVar,after,sq]

theorem sharp_energy {T : ℝ} (hT : 0 ≤ T) :
    ∃ (F : Finset (Direction L Bool)) (C : ℝ), 0 < C ∧
    ∀ u ∈ Set.Icc (0:ℝ) T, ∀ K, CommonInput K →
    ∀ {n : ℕ} [NeZero n] {Y : Type} [Fintype Y] (B : Signal (Labels n L) Y) (V : ℝ),
      0 ≤ V →
      (∀ R ∈ F, B.incrementVar (R.mark S n) (S.model.iid n) ≤ V) →
      |(S.model.iid n).after B.send (fun r => S.Hamiltonian (empirical r)) -
        S.Hamiltonian (avgBelief (S.model.iid n) B.send)| ≤
      C*(1/n + S.errorMoment B u K + V) := by
  obtain ⟨F,C,hC,h⟩ := S.average_control hT
  refine ⟨F,C,hC,?_⟩
  intro u hu K hK n _ Y _ A V hv hh
  have he : 0 ≤ S.errorMoment A u K := after_nonneg _ _ fun _ => sq_nonneg _
  have hn : 0 ≤ 1/(n:ℝ) := by positivity
  let p := S.model.iid n
  apply h u hu K hK (p.output A.send) (fun y => empirical (p.posterior A.send y)) _
    (fun ν => (S.coupling_mean p A.send ν).symm)
  · exact (le_add_of_nonneg_left hn).trans (le_add_of_nonneg_right hv)
  · intro a
    exact (S.model.first_variance A.send a).trans (by linarith)
  · intro R hR
    rw [S.probe_variance]
    exact (hh R hR).trans (by linarith)

theorem sharp_slope {T : ℝ} (hT : 0 ≤ T) :
    ∃ (F : Finset (Direction L Bool)) (C : ℝ), 0 < C ∧
    ∀ u ∈ Set.Icc (0:ℝ) T, ∀ K, CommonInput K →
    ∀ {n : ℕ} [NeZero n] {Y : Type} [Fintype Y] (B : Signal (Labels n L) Y)
      {t : ℝ} (s : Small (t/n) S.upper) (j : ℕ) (V : ℝ),
      0 ≤ V → (∀ R ∈ F, S.predictionVariance B s R j ≤ V) →
      |S.enrichSlope (S.padded B j) t -
        S.Hamiltonian (avgBelief (S.model.iid n) (S.data (S.padded B j) s).send)| ≤
        (t*fee S.lower S.upper + 2*S.upper^2)/n +
          Real.sqrt (S.corrCost*(S.noiseSlope B s (j+1) - S.noiseSlope B s j)) +
          C*(1/n + S.errorMoment (S.data (S.padded B j) s) u K + V) := by
  obtain ⟨F,C,hC,h⟩ := S.sharp_energy hT
  refine ⟨F,C,hC,?_⟩
  intro u hu K hK n _ Y _ A t s j V hv hh
  have he : SamePost (S.data (S.padded A j) s) (S.graphBatch A s j) (S.model.iid n) :=
    fun f => after_swap _ _ _ _ f
  rw [← noise_gain]
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (S.graph_pair_bound _ s)
  apply h u hu K hK _ V hv
  intro R hr
  rw [he.increment]; exact hh R hr

end Astra.Sym
