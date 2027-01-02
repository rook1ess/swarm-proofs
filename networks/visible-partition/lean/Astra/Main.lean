module

public import Astra.UniformRate

@[expose] public section
noncomputable section
namespace Astra
namespace Sym

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

theorem boundary_law (hq : 5 ≤ Fintype.card L) : S.Boundary :=
  S.critical_probability (S.strict_KS hq) (S.rate_of_uniform S.uniform_kl S.threshold_pos)

theorem recovery (hq : 5 ≤ Fintype.card L) (t : ℝ) (ht : 0 < t) : S.RecoveryAt t :=
  S.recovery_of_uniform hq S.uniform_kl t ht

end Sym

/-- The assortative sparse symmetric block model, including the equality case. -/
theorem main : MainClaim :=
  main_of_critical_rate fun _ _ _ S => S.rate_of_uniform S.uniform_kl S.threshold_pos

end Astra
