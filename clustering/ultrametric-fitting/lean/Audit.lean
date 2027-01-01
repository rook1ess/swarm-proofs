module
public import Swarm.Work
public import Swarm.Certificate

/- Interface, then all explicitly named theorems in Swarm/*.lean. -/
#print Fit.edges
#print Fit.sse
#print Fit.Ultra
#print Fit.Strong
#print Fit.Computed
#print Fit.Guarantee
#check Fit.approximation
#check Fit.treefit_800
#check Fit.treefit_min
#check Fit.Rational.fitWith_correct
#check Fit.Rational.fit_800
#check Fit.Rational.fit_sse
#check Fit.Rational.certified_sound
#check Fit.Rational.reduction
#check Fit.Rational.plan_total_bits
#check Fit.Rational.merge_bits

-- ActiveSystem.lean
#print axioms Fit.Rational.tight_spec
#print axioms Fit.Rational.tight_active
#print axioms Fit.Rational.Fits.scaled
#print axioms Fit.Rational.system_iff
#print axioms Fit.Rational.vertex_system
#print axioms Fit.Rational.vertex_size

-- Algorithm.lean
#print axioms Fit.Rational.solve_exact
#print axioms Fit.Rational.plan_optimal
#print axioms Fit.Rational.fitWith_correct
#print axioms Fit.Rational.fit_800
#print axioms Fit.Rational.fit_sse

-- Bands.lean
#print axioms Fit.lower_add
#print axioms Fit.top_third
#print axioms Fit.bottom_third
#print axioms Fit.nine_pos
#print axioms Fit.nine_neg

-- BitBounds.lean
#print axioms Fit.Rational.W_pos
#print axioms Fit.Rational.W_le
#print axioms Fit.Rational.base_fit
#print axioms Fit.Rational.pad_fit
#print axioms Fit.Rational.grid_fit
#print axioms Fit.Rational.grid_bits
#print axioms Fit.Rational.obj_fit
#print axioms Fit.Rational.obj_bits
#print axioms Fit.Rational.fit_bits

-- Block.lean
#print axioms TreeTail.ev_mono
#print axioms TreeTail.ev_const
#print axioms TreeTail.ev_add
#print axioms TreeTail.ev_sub
#print axioms TreeTail.ev_mul
#print axioms TreeTail.ev_map
#print axioms TreeTail.mean_map
#print axioms TreeTail.Tree.nonempty
#print axioms TreeTail.total_map
#print axioms TreeTail.Tree.flip
#print axioms TreeTail.mean_flip
#print axioms TreeTail.F_step
#print axioms TreeTail.F_center
#print axioms TreeTail.Block.ne
#print axioms TreeTail.mu_ev
#print axioms TreeTail.Block.step
#print axioms TreeTail.Block.center
#print axioms TreeTail.mean_nonneg
#print axioms TreeTail.Block.means_nn
#print axioms TreeTail.F_bound
#print axioms TreeTail.Block.bound
#print axioms TreeTail.Block.flip
#print axioms TreeTail.Block.mu_flip
#print axioms TreeTail.Block.J_flip
#print axioms TreeTail.Block.steps
#print axioms TreeTail.small_mean
#print axioms TreeTail.middle_mean
#print axioms TreeTail.large_mean
#print axioms TreeTail.lemma_two

-- Blocks.lean
#print axioms Fit.rect_right
#print axioms Fit.rect_left
#print axioms Fit.Semi.swap
#print axioms Fit.History.self
#print axioms Fit.Semi.lip
#print axioms Fit.cross_le
#print axioms Fit.History.tree
#print axioms Fit.History.common
#print axioms Fit.avg_mul
#print axioms Fit.avg_cap
#print axioms Fit.block_bound
#print axioms Fit.within
#print axioms Fit.apart

-- Certificate.lean
#print axioms Fit.Rational.primal_sound
#print axioms Fit.Rational.bill_unit
#print axioms Fit.Rational.bill_cons
#print axioms Fit.Rational.premium_nonpos
#print axioms Fit.Rational.qcost_eq
#print axioms Fit.Rational.lower_bound
#print axioms Fit.Rational.check_optimal
#print axioms Fit.Rational.certified_sound

-- Checks.lean
#print axioms RoundingChecks.grid_displacement
#print axioms RoundingChecks.two_band
#print axioms RoundingChecks.two_band_vectors
#print axioms RoundingChecks.split_sign
#print axioms RoundingChecks.combine_bounds
#print axioms RoundingChecks.grid_bucket
#print axioms RoundingChecks.band_sum
#print axioms RoundingChecks.finite_rounding_bound

-- Coefficients.lean
#print axioms Fit.Rational.BoundedRow.weaken
#print axioms Fit.Rational.BoundedRow.plus
#print axioms Fit.Rational.BoundedRow.minus
#print axioms Fit.Rational.eqRows_bound
#print axioms Fit.Rational.total_bound
#print axioms Fit.Rational.num_bound
#print axioms Fit.Rational.scaled_coord
#print axioms Fit.Rational.coord_bound
#print axioms Fit.Rational.sep_bound
#print axioms Fit.Rational.edge_bound
#print axioms Fit.Rational.layer_bound
#print axioms Fit.Rational.obj_bound
#print axioms Fit.Rational.scale_info
#print axioms Fit.Rational.all_rows_bound

-- Columns.lean
#print axioms TreeTail.ev_distance
#print axioms TreeTail.cross_single
#print axioms TreeTail.cross_cons
#print axioms TreeTail.row_avg
#print axioms TreeTail.cross_avg
#print axioms TreeTail.CommonTree.average
#print axioms TreeTail.rectangle_tail

-- Counts.lean
#print axioms Fit.Rational.joins_bound
#print axioms Fit.Rational.settle_ne
#print axioms Fit.Rational.merge_budget
#print axioms Fit.Rational.merge_count
#print axioms Fit.Rational.grid_size
#print axioms Fit.Rational.lenProd
#print axioms Fit.Rational.num_vars
#print axioms Fit.Rational.num_rows

-- Cramer.lean
#print axioms Fit.Rational.Fits.neg
#print axioms Fit.Rational.Fits.prod
#print axioms Fit.Rational.fits_product
#print axioms Fit.Rational.ratio_fit
#print axioms Fit.Rational.det_bound
#print axioms Fit.Rational.cramer_bound
#print axioms Fit.Rational.gram_inj
#print axioms Fit.Rational.system_bound
#print axioms Fit.Rational.detCap_lt

-- Cuts.lean
#print axioms Fit.rect_congr
#print axioms Fit.rect_ite
#print axioms Fit.Partition.sum
#print axioms Fit.Partition.blocks
#print axioms Fit.seven
#print axioms Fit.eight

-- Eliminate.lean
#print axioms Fit.FM.cast_eval
#print axioms Fit.FM.mix_val
#print axioms Fit.FM.mem_project
#print axioms Fit.FM.val_insert
#print axioms Fit.FM.project_valid
#print axioms Fit.FM.fold_max
#print axioms Fit.FM.lower_spec
#print axioms Fit.FM.extend_valid

-- Encode.lean
#print axioms Fit.Rational.mass_val
#print axioms Fit.Rational.norm_val
#print axioms Fit.Rational.sep_val
#print axioms Fit.Rational.obj_val
#print axioms Fit.Rational.edge_spec
#print axioms Fit.Rational.layer_spec
#print axioms Fit.Rational.encoding

-- Execute.lean
#print axioms Fit.Rational.choice_iff
#print axioms Fit.Rational.settle_spec
#print axioms Fit.Rational.scan_spec
#print axioms Fit.Rational.lift_level
#print axioms Fit.Rational.round_trace
#print axioms Fit.Rational.round_verified

-- Finite.lean
#print axioms Fit.split_mass
#print axioms Fit.widths
#print axioms Fit.lengths
#print axioms Fit.square_lift

-- Grid.lean
#print axioms Fit.tail_atom
#print axioms Fit.atom_feasible
#print axioms Fit.atom_cost
#print axioms Fit.grid_loss
#print axioms Fit.grid_bound

-- Input.lean
#print axioms Fit.base_ne
#print axioms Fit.base_nn
#print axioms Fit.floor_nn
#print axioms Fit.base_mem
#print axioms Fit.padded_mem
#print axioms Fit.padded_sym
#print axioms Fit.base_card
#print axioms Fit.grid_ne
#print axioms Fit.grid_floor
#print axioms Fit.loss_double
#print axioms Fit.clean_ultra
#print axioms Fit.clamp_box
#print axioms Fit.clamp_cost

-- LP.lean
#print axioms Fit.tail_cont
#print axioms Fit.semi_closed
#print axioms Fit.feasible_closed
#print axioms Fit.Feasible.le_one
#print axioms Fit.Feasible.congr
#print axioms Fit.optimal_exists

-- Levels.lean
#print axioms Fit.run_exists
#print axioms Fit.Run.inv
#print axioms Fit.Run.layers
#print axioms Fit.tail_top
#print axioms Fit.final_same
#print axioms Fit.Layers.cut
#print axioms Fit.Cut.strong

-- Main.lean
#print axioms Fit.strictly_positive
#print axioms Fit.output_spec
#print axioms Fit.approximation
#print axioms Fit.Computed.correct
#print axioms Fit.treefit_800
#print axioms Fit.best_exists
#print axioms Fit.treefit_min

-- Merge.lean
#print axioms Fit.Feasible.anti
#print axioms Fit.map_sum_le
#print axioms Fit.rect_le
#print axioms Fit.History.mono
#print axioms Fit.History.ne
#print axioms Fit.Coarse.trans
#print axioms Fit.Partition.refl
#print axioms Fit.Same.symm
#print axioms Fit.Partition.trans
#print axioms Fit.mem_fuse
#print axioms Fit.fuse_image
#print axioms Fit.fuse_coarse
#print axioms Fit.Partition.fuse
#print axioms Fit.fuse_lt
#print axioms Fit.stage_exists
#print axioms Fit.Stage.spec
#print axioms Fit.Stage.count
#print axioms Fit.singles_good

-- Mesh.lean
#print axioms Fit.gap_mem
#print axioms Fit.gaps_card
#print axioms Fit.mesh_sub
#print axioms Fit.mesh_card
#print axioms Fit.mesh_lower
#print axioms Fit.tick_mem
#print axioms Fit.has_gap
#print axioms Fit.near_tick
#print axioms Fit.nearest

-- Minimum.lean
#print axioms Fit.Strong.mapOn
#print axioms Fit.Strong.map
#print axioms Fit.compact_box
#print axioms Fit.minimum
#print axioms Fit.move_valid
#print axioms Fit.bucket_mean

-- Rational.lean
#print axioms Fit.Rational.liftP_eq
#print axioms Fit.Rational.mem_lift
#print axioms Fit.Rational.lift_insert
#print axioms Fit.Rational.lift_min
#print axioms Fit.Rational.lift_gap
#print axioms Fit.Rational.mesh_iff
#print axioms Fit.Rational.lift_mesh
#print axioms Fit.Rational.lift_base
#print axioms Fit.Rational.lift_grid
#print axioms Fit.Rational.lift_floor
#print axioms Fit.Rational.lift_pad
#print axioms Fit.Rational.lift_tail
#print axioms Fit.Rational.lift_rect
#print axioms Fit.Rational.lift_cap

-- Rounding.lean
#print axioms Fit.weighted_bound
#print axioms Fit.sign_eq
#print axioms Fit.sign_le
#print axioms Fit.rounding

-- Rows.lean
#print axioms Fit.FM.val_num
#print axioms Fit.FM.val_coord
#print axioms Fit.FM.val_plus
#print axioms Fit.FM.val_minus
#print axioms Fit.FM.val_scale
#print axioms Fit.FM.val_total
#print axioms Fit.FM.holds_eq
#print axioms Fit.FM.holds_append
#print axioms Fit.FM.holds_one
#print axioms Fit.FM.holds_all
#print axioms Fit.Rational.mem_points
#print axioms Fit.Rational.mem_pairs
#print axioms Fit.Rational.keys_no
#print axioms Fit.Rational.mem_vars
#print axioms Fit.Rational.goal_var

-- Scale.lean
#print axioms Fit.Rational.Fits.zero
#print axioms Fit.Rational.Fits.one
#print axioms Fit.Rational.Fits.weaken
#print axioms Fit.Rational.Fits.add
#print axioms Fit.Rational.Fits.sub
#print axioms Fit.Rational.Fits.sq
#print axioms Fit.Rational.Fits.enlarge
#print axioms Fit.Rational.Fits.bounds
#print axioms Fit.Rational.Fits.bits
#print axioms Fit.Rational.Fits.tick_bound
#print axioms Fit.Rational.fits_sum
#print axioms Fit.Rational.denom_pos
#print axioms Fit.Rational.denom_bound
#print axioms Fit.Rational.fits_common

-- Size.lean
#print axioms Fit.Rational.table_size
#print axioms Fit.Rational.plan_bits
#print axioms Fit.Rational.plan_total_bits
#print axioms Fit.Rational.merge_bits

-- Solver.lean
#print axioms Fit.FM.base_min
#print axioms Fit.FM.solve_spec

-- SumBits.lean
#print axioms Fit.Rational.fits_list
#print axioms Fit.Rational.size_times
#print axioms Fit.Rational.planDen_le
#print axioms Fit.Rational.sep_fit
#print axioms Fit.Rational.sep_bits
#print axioms Fit.Rational.rect_bits
#print axioms Fit.Rational.cap_bits
#print axioms Fit.Rational.cluster_size

-- Tree.lean
#print axioms TreeTail.total_mono
#print axioms TreeTail.total_add
#print axioms TreeTail.total_sub
#print axioms TreeTail.total_mul
#print axioms TreeTail.total_const
#print axioms TreeTail.total_one
#print axioms TreeTail.total_append
#print axioms TreeTail.pair_mono
#print axioms TreeTail.pair_add
#print axioms TreeTail.pair_sub
#print axioms TreeTail.pair_product
#print axioms TreeTail.cross_append
#print axioms TreeTail.cross_swap
#print axioms TreeTail.n_add
#print axioms TreeTail.Tree.pos
#print axioms TreeTail.Tree.self_bound
#print axioms TreeTail.stats
#print axioms TreeTail.z_mass
#print axioms TreeTail.low_cross
#print axioms TreeTail.high_cross
#print axioms TreeTail.global_cross
#print axioms TreeTail.charge
#print axioms TreeTail.Tree.sparse
#print axioms TreeTail.Tree.tail
#print axioms TreeTail.Tree.centered
#print axioms TreeTail.lemma_one

-- Vertex.lean
#print axioms Fit.FM.val_congr
#print axioms Fit.FM.vertex_congr
#print axioms Fit.FM.valid_congr
#print axioms Fit.FM.active_proj
#print axioms Fit.FM.extend_eq
#print axioms Fit.FM.vertex_extend
#print axioms Fit.FM.solve_vertex

-- Work.lean
#print axioms Fit.Rational.size_sum
#print axioms Fit.Rational.pass_size
#print axioms Fit.Rational.passes_eq
#print axioms Fit.Rational.visits_eq
#print axioms Fit.Rational.visits_bound
#print axioms Fit.Rational.terms_bound
#print axioms Fit.Rational.reduction
