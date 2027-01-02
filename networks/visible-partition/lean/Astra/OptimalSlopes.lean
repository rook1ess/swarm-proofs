module

public import Astra.EnergyExtrema

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

omit [DecidableEq L] in
theorem slope_below (ht : 0 ≤ t) (hu : t < u) {μ : Law L} (hf : S.Fixed t μ)
    (he : S.Φ t μ = S.F t) : S.Hamiltonian μ ≤ slope S.F t u := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hu)]
  unfold Hamiltonian
  linarith only [he,S.F_support (ht.trans hu.le) ht hf]

omit [DecidableEq L] in
theorem slope_above (ht : 0 ≤ t) (hu : t < u) {μ : Law L} (hf : S.Fixed u μ)
    (he : S.Φ u μ = S.F u) : slope S.F t u ≤ S.Hamiltonian μ := by
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hu)]
  unfold Hamiltonian
  linarith only [he,S.F_support ht (ht.trans hu.le) hf]

/-- The active maximizing laws give the entire one-sided slope range,
    with symmetric witnesses at both endpoints. -/
theorem right_derivative (ht : 0 < t) :
    ∃ x ∈ S.winners t, IsGreatest (S.energies t) (S.Hamiltonian x.val) ∧
      HasDerivWithinAt S.F (S.Hamiltonian x.val) (Set.Ioi t) t := by
  obtain ⟨x,hx,hmax⟩ := (S.winners_compact ht.le).exists_isMaxOn
    (S.winners_nonempty ht.le) S.H_continuous.continuousOn
  have hl {a : ℝ} (ha : S.Hamiltonian x.val < a) :
      ∀ᶠ u in 𝓝 t, ∀ y ∈ S.winners u, ¬a ≤ S.Hamiltonian y.val := by
    apply S.winners_near ht (P := fun b => a ≤ b) isClosed_Ici
    exact fun y hy => not_le.mpr ((show S.Hamiltonian y.val ≤ S.Hamiltonian x.val
      from hmax hy).trans_lt ha)
  have he : Tendsto (slope S.F t) (𝓝[>] t) (𝓝 (S.Hamiltonian x.val)) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [eventually_mem_nhdsWithin] with u hu
      exact hb.trans_le (S.slope_below ht.le hu hx.2.1 hx.2.2)
    intro a ha
    filter_upwards [(hl ha).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with u hb hu
    obtain ⟨y,hy⟩ := S.winners_nonempty (ht.le.trans (le_of_lt hu))
    exact (S.slope_above ht.le hu hy.2.1 hy.2.2).trans_lt (lt_of_not_ge (hb y hy))
  refine ⟨x,hx,⟨⟨x.val,hx.2.1,hx.2.2,rfl⟩,?_⟩,
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t : t ∉ Set.Ioi t)).mpr he⟩
  rintro _ ⟨μ,hf,hv,rfl⟩
  apply ge_of_tendsto he
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  exact S.slope_below ht.le hu hf hv

theorem left_derivative (ht : 0 < t) :
    ∃ x ∈ S.winners t, IsLeast (S.energies t) (S.Hamiltonian x.val) ∧
      HasDerivWithinAt S.F (S.Hamiltonian x.val) (Set.Iio t) t := by
  obtain ⟨x,hx,hmin⟩ := (S.winners_compact ht.le).exists_isMinOn
    (S.winners_nonempty ht.le) S.H_continuous.continuousOn
  have hl {a : ℝ} (ha : a < S.Hamiltonian x.val) :
      ∀ᶠ u in 𝓝 t, ∀ y ∈ S.winners u, ¬S.Hamiltonian y.val ≤ a := by
    apply S.winners_near ht (P := fun b => b ≤ a) isClosed_Iic
    exact fun y hy => not_le.mpr (ha.trans_le (hmin hy))
  have h₀ : ∀ᶠ u in 𝓝[<] t, 0 < u := (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds
  have he : Tendsto (slope S.F t) (𝓝[<] t) (𝓝 (S.Hamiltonian x.val)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [(hl ha).filter_mono nhdsWithin_le_nhds,h₀,eventually_mem_nhdsWithin]
        with u hb hv hu
      obtain ⟨y,hy⟩ := S.winners_nonempty hv.le
      rw [slope_comm]
      exact (lt_of_not_ge (hb y hy)).trans_le (S.slope_below hv.le hu hy.2.1 hy.2.2)
    intro b hb
    filter_upwards [h₀,eventually_mem_nhdsWithin] with u hv hu
    rw [slope_comm]
    exact (S.slope_above hv.le hu hx.2.1 hx.2.2).trans_lt hb
  refine ⟨x,hx,⟨⟨x.val,hx.2.1,hx.2.2,rfl⟩,?_⟩,
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t : t ∉ Set.Iio t)).mpr he⟩
  rintro _ ⟨μ,hf,hv,rfl⟩
  apply le_of_tendsto he
  filter_upwards [h₀,eventually_mem_nhdsWithin] with u hv' hu
  rw [slope_comm]
  exact S.slope_above hv'.le hu hf hv

end Astra.Sym
