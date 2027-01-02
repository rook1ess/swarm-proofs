module

public import Astra.OptimalSlopes

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}
open MeasureTheory

omit [DecidableEq L] in
theorem H_trivial : S.Hamiltonian (trivialLaw L) = 0 := by
  change (∫ u, ∫ v, Λ (S.link u v) ∂Measure.dirac (origin L)
    ∂Measure.dirac (origin L))/2 = 0
  simp only [integral_dirac,S.link_origin,Λ_one,zero_div]

theorem positive_winner (ht : 0 < t) (hp : S.threshold < t) {x : Balanced L}
    (hx : x ∈ S.winners t) : 0 < S.Hamiltonian x.val := by
  apply half_pos
  apply S.coupling_pos
  intro he
  have hv := hx.2.2
  rw [he,S.potential_trivial] at hv
  exact ((S.positive_iff ht).mpr hp).ne hv

theorem mean_right_derivative (hq : 5 ≤ Fintype.card L) (ht : 0 < t) :
    S.Mean t ↔ 0 < derivWithin S.F (Set.Ioi t) t := by
  obtain ⟨x,hx,hmax,hd⟩ := S.right_derivative ht
  rw [hd.derivWithin (uniqueDiffWithinAt_Ioi _),(S.recovery hq t ht).2.2.1]
  constructor
  · intro hu
    rcases hu.eq_or_lt with he|hl
    · subst t
      obtain ⟨μ,hf,hn,hv⟩ := S.coexist (S.strict_KS hq)
      have hm : S.Hamiltonian μ ∈ S.energies S.threshold :=
        ⟨μ,hf,hv.trans S.at_threshold.symm,rfl⟩
      exact (half_pos (S.coupling_pos hn)).trans_le (hmax.2 hm)
    exact S.positive_winner ht hl hx
  intro hp
  by_contra! hl
  have hne : x.val ≠ trivialLaw L := by
    intro he
    rw [he,S.H_trivial] at hp
    exact hp.false
  have hh := S.below_negative ht hl hx.2.1 hne
  rw [hx.2.2,(S.zero_iff ht).mpr hl.le] at hh
  exact hh.false

theorem left_zero (ht : 0 < t) (hl : t ≤ S.threshold) :
    derivWithin S.F (Set.Iio t) t = 0 := by
  obtain ⟨x,_,hmin,hd⟩ := S.left_derivative ht
  have hm : (0:ℝ) ∈ S.energies t :=
    ⟨trivialLaw L,S.fixed_trivial ht.le,(S.potential_trivial t).trans ((S.zero_iff ht).mpr hl).symm,
      S.H_trivial⟩
  rw [hd.derivWithin (uniqueDiffWithinAt_Iio _)]
  exact le_antisymm (hmin.2 hm) (S.H_bounds x.val).1

theorem high_left_derivative (hq : 5 ≤ Fintype.card L) (ht : 0 < t) :
    S.High t ↔ 0 < derivWithin S.F (Set.Iio t) t := by
  rw [(S.recovery hq t ht).2.1]
  rcases le_or_gt t S.threshold with hl|hl
  · rw [S.left_zero ht hl]
    exact iff_of_false (not_lt.mpr hl) (lt_irrefl _)
  obtain ⟨x,hx,_,hd⟩ := S.left_derivative ht
  rw [hd.derivWithin (uniqueDiffWithinAt_Iio _)]
  exact iff_of_true hl (S.positive_winner ht hl hx)

theorem kink (hq : 5 ≤ Fintype.card L) :
    derivWithin S.F (Set.Iio S.threshold) S.threshold = 0 ∧
    0 < derivWithin S.F (Set.Ioi S.threshold) S.threshold :=
  ⟨S.left_zero S.threshold_pos le_rfl,
    (S.mean_right_derivative hq S.threshold_pos).mp (S.boundary_law hq).2.1⟩

end Astra.Sym
