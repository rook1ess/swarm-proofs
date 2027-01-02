module
public import Solution
public import BlockModel.Solution
public import Visibility.NoFinest
public import Visibility.GroupsSplitCase
public import Visibility.SpectralVisibility
public import Visibility.Hidden
public import Astra.OriginalMain
public import Astra.DensityLimit
public import Astra.BoundaryCurve
public import Astra.SlopeCriterion
public import Astra.EffectiveBracket

/-!
# Axioms behind the main theorems

Each line prints the axioms that a theorem depends on, through all files. Only `propext`,
`Classical.choice` and `Quot.sound` may appear.
-/

/-! The statements of `Challenge.lean`. -/
#print axioms VisiblePartition.visible_partitions
#print axioms VisiblePartition.splitting_densities
#print axioms VisiblePartition.entropy_rate
#print axioms VisiblePartition.recovery
#print axioms VisiblePartition.told_apart
#print axioms VisiblePartition.learning
#print axioms VisiblePartition.learning_rate
#print axioms VisiblePartition.contiguity

/-! The statements of `BlockModel/Challenge.lean`. -/
#print axioms BlockModel.threshold_bounds
#print axioms BlockModel.threshold_iff
#print axioms BlockModel.recovery_above
#print axioms BlockModel.no_recovery_below
#print axioms BlockModel.at_threshold
#print axioms BlockModel.divergence_rate
#print axioms BlockModel.divergence_pos
#print axioms BlockModel.weak_signal

/-! Further results on general models. -/
#print axioms Visibility.SBM.entropy_limit
#print axioms Visibility.SBM.variational_partitions
#print axioms Visibility.SBM.universal_soft
#print axioms Visibility.SBM.many_visible
#print axioms Visibility.unbounded_refinements
#print axioms Visibility.no_count
#print axioms Visibility.Critical.example_pair
#print axioms Visibility.Critical.split_four
#print axioms Visibility.Critical.split_quotient_fails
#print axioms Visibility.no_finest

/-! Further results on the symmetric block model. -/
#print axioms Astra.original_main
#print axioms Astra.Sym.kink
#print axioms Astra.Curve.curve_bounds
#print axioms Astra.Curve.curve_dense
#print axioms Astra.Scheme.finite_bracket
