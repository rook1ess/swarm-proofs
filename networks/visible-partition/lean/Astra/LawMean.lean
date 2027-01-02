module

public import Astra.Smoothed

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw MeasureTheory

variable {L I : Type*} [Fintype L] [Fintype I]
  (p : FiniteLaw I) (f : I → Law L)

def lawMean : Law L :=
  ⟨∑ i, ENNReal.ofReal (p.weight i) • (f i).toMeasure,by
    constructor
    rw [sum_apply]
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i),p.total,ENNReal.ofReal_one]⟩

theorem lawMean_int {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂(lawMean p f).toMeasure =
      p.expect (fun i => ∫ u, g u ∂(f i).toMeasure) := by
  change ∫ u, g u ∂(∑ i, ENNReal.ofReal (p.weight i) • (f i).toMeasure) = _
  rw [integral_finsetSum_measure (fun i _ => (compact_int hg).smul_measure ENNReal.ofReal_lt_top.ne)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (p.nonneg _),smul_eq_mul,expect]

theorem lawMean_centered (hf : ∀ i, Centered (f i)) : Centered (lawMean p f) := by
  intro a
  rw [lawMean_int _ _ (coord_cont a)]
  exact (p.expect_congr (g := fun _ => _) fun i => hf i a).trans (p.expect_const _)

theorem lawMean_inc {g : I → Law L} (h : ∀ i, Refines (f i) (g i)) :
    Refines (lawMean p f) (lawMean p g) := by
  intro v hv
  rw [lawMean_int _ _ hv.1,lawMean_int _ _ hv.1]
  exact p.expect_mono fun i => h i _ hv

theorem Sym.coupling_mix (S : Sym L) (ν : Law L) :
    S.coupling (lawMean p f) ν = p.expect (fun i => S.coupling (f i) ν) :=
  lawMean_int p f (S.probe_cont ν)

theorem Sym.ordered_jensen [Nonempty L] (S : Sym L)
    (h : ∀ i j, Refines (f i) (f j) ∨ Refines (f j) (f i)) :
    S.Hamiltonian (lawMean p f) ≤ p.expect (fun i => S.Hamiltonian (f i)) := by
  have he := p.expect_mono fun i => p.expect_mono fun j => S.ordered_square (h i j)
  simp only [expect_mul_left,expect_add,expect_const] at he
  have hh : S.coupling (lawMean p f) (lawMean p f) =
      p.expect (fun i => p.expect (fun j => S.coupling (f i) (f j))) := by
    rw [S.coupling_mix]
    apply expect_congr
    intro i
    rw [S.coupling_comm,S.coupling_mix]
    exact expect_congr _ fun j => S.coupling_comm _ _
  rw [Hamiltonian,hh]
  simp only [Hamiltonian,expect_div]
  linarith

end Astra
