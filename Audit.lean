import CriticalLattice

#print CriticalLattice.Harmonic
#print CriticalLattice.Plane
#print CriticalLattice.Plane.Holds
#print CriticalLattice.PlaneSupported
#print CriticalLattice.SparseHarmonic
#print CriticalLattice.ZeroType
#print CriticalLattice.CriticalCount
#print CriticalLattice.SmallLowerSet
#print CriticalLattice.SmallUpperNorm
#print CriticalLattice.SmallExponentialLower
#print CriticalLattice.SmallExponentialNorm
#print CriticalLattice.Fixed
#print CriticalLattice.Background
#print CriticalLattice.RealFixedForward
#print CriticalLattice.RealMovingForward
#print CriticalLattice.EvenReduction
#print CriticalLattice.HeavyAt
#print CriticalLattice.Carrier
#print CriticalLattice.Amplified
#print CriticalLattice.LowerTails
#print CriticalLattice.FixedLocal
#print CriticalLattice.MovingLocal
#print CriticalLattice.Amplification.Frame
#print CriticalLattice.Amplification.Mode
#print CriticalLattice.Amplification.PositiveRelation
#print CriticalLattice.Amplification.BlockStep
#print CriticalLattice.Amplification.FirstOrder

#check CriticalLattice.K_lt
#check CriticalLattice.Plane.box_count
#check CriticalLattice.covered_count
#check CriticalLattice.exists_hole
#check CriticalLattice.Harmonic.walk_deficit
#check CriticalLattice.Harmonic.escape
#check CriticalLattice.uniform_holes
#check CriticalLattice.sparse_zero
#check CriticalLattice.decomposition_unique
#check CriticalLattice.constant_unique
#check CriticalLattice.count_meets_complement
#check CriticalLattice.lower_one_sided_iff
#check CriticalLattice.upper_norm_iff
#check CriticalLattice.moving_threshold
#check CriticalLattice.moving_lower_threshold
#check CriticalLattice.local_inverse
#check CriticalLattice.affine_support_classification
#check CriticalLattice.Translation.repeated_shift
#check CriticalLattice.Translation.mult_power
#check CriticalLattice.parallel_inverse
#check CriticalLattice.Carrier.good_through
#check CriticalLattice.finite_affine_inverse
#check CriticalLattice.sparse_of_affine_cover
#check CriticalLattice.subcritical_vanish
#check CriticalLattice.lift_count_card
#check CriticalLattice.harmonic_up_iff
#check CriticalLattice.project_sparse
#check CriticalLattice.decompose_down
#check CriticalLattice.fixed_reduce
#check CriticalLattice.moving_reduce
#check CriticalLattice.fixed_real
#check CriticalLattice.fixed_real_abs
#check CriticalLattice.moving_real
#check CriticalLattice.moving_real_abs
#check CriticalLattice.fixed_complex
#check CriticalLattice.moving_complex
#check CriticalLattice.Example.sharp_support
#check CriticalLattice.finite_to_global
#check CriticalLattice.heavy_count
#check CriticalLattice.global_of_heavy
#check CriticalLattice.supported_of_heavy
#check CriticalLattice.Moments.prune
#check CriticalLattice.half_threshold
#check CriticalLattice.SmallExponentialNorm.sub
#check CriticalLattice.LittleTails.rigid
#check CriticalLattice.background_of_amplification
#check CriticalLattice.fixed_from_local
#check CriticalLattice.moving_from_local
#check CriticalLattice.Amplification.choose_ray
#check CriticalLattice.Amplification.grid_bound
#check CriticalLattice.Amplification.Mode.local_boost
#check CriticalLattice.Amplification.Mode.amplified
#check CriticalLattice.Amplification.Mode.cover
#check CriticalLattice.Amplification.PositiveRelation.absolute
#check CriticalLattice.Amplification.triple_period
#check CriticalLattice.Amplification.FirstOrder.cover
#check CriticalLattice.Amplification.moving_iff
#check CriticalLattice.Amplification.moving_norm_iff
#check CriticalLattice.Amplification.fixed_iff
#check CriticalLattice.Amplification.fixed_norm_iff
#check CriticalLattice.Amplification.little_rigidity

#print axioms CriticalLattice.K_lt
#print axioms CriticalLattice.Plane.box_count
#print axioms CriticalLattice.covered_count
#print axioms CriticalLattice.exists_hole
#print axioms CriticalLattice.Harmonic.walk_deficit
#print axioms CriticalLattice.Harmonic.escape
#print axioms CriticalLattice.uniform_holes
#print axioms CriticalLattice.sparse_zero
#print axioms CriticalLattice.decomposition_unique
#print axioms CriticalLattice.constant_unique
#print axioms CriticalLattice.count_meets_complement
#print axioms CriticalLattice.lower_one_sided_iff
#print axioms CriticalLattice.upper_norm_iff
#print axioms CriticalLattice.moving_threshold
#print axioms CriticalLattice.moving_lower_threshold
#print axioms CriticalLattice.local_inverse
#print axioms CriticalLattice.affine_support_classification
#print axioms CriticalLattice.Translation.repeated_shift
#print axioms CriticalLattice.Translation.mult_power
#print axioms CriticalLattice.parallel_inverse
#print axioms CriticalLattice.Carrier.good_through
#print axioms CriticalLattice.finite_affine_inverse
#print axioms CriticalLattice.sparse_of_affine_cover
#print axioms CriticalLattice.subcritical_vanish
#print axioms CriticalLattice.lift_count_card
#print axioms CriticalLattice.harmonic_up_iff
#print axioms CriticalLattice.project_sparse
#print axioms CriticalLattice.decompose_down
#print axioms CriticalLattice.fixed_reduce
#print axioms CriticalLattice.moving_reduce
#print axioms CriticalLattice.fixed_real
#print axioms CriticalLattice.fixed_real_abs
#print axioms CriticalLattice.moving_real
#print axioms CriticalLattice.moving_real_abs
#print axioms CriticalLattice.fixed_complex
#print axioms CriticalLattice.moving_complex
#print axioms CriticalLattice.Example.sharp_support
#print axioms CriticalLattice.finite_to_global
#print axioms CriticalLattice.heavy_count
#print axioms CriticalLattice.global_of_heavy
#print axioms CriticalLattice.supported_of_heavy
#print axioms CriticalLattice.Moments.prune
#print axioms CriticalLattice.half_threshold
#print axioms CriticalLattice.SmallExponentialNorm.sub
#print axioms CriticalLattice.LittleTails.rigid
#print axioms CriticalLattice.background_of_amplification
#print axioms CriticalLattice.fixed_from_local
#print axioms CriticalLattice.moving_from_local
#print axioms CriticalLattice.Amplification.choose_ray
#print axioms CriticalLattice.Amplification.grid_bound
#print axioms CriticalLattice.Amplification.Mode.local_boost
#print axioms CriticalLattice.Amplification.Mode.amplified
#print axioms CriticalLattice.Amplification.Mode.cover
#print axioms CriticalLattice.Amplification.PositiveRelation.absolute
#print axioms CriticalLattice.Amplification.triple_period
#print axioms CriticalLattice.Amplification.FirstOrder.cover
#print axioms CriticalLattice.Amplification.moving_iff
#print axioms CriticalLattice.Amplification.moving_norm_iff
#print axioms CriticalLattice.Amplification.fixed_iff
#print axioms CriticalLattice.Amplification.fixed_norm_iff
#print axioms CriticalLattice.Amplification.little_rigidity

#print CriticalLattice.Filtering.X
#print CriticalLattice.Filtering.Generator
#print CriticalLattice.Filtering.Power
#print CriticalLattice.Filtering.SmallType
#print CriticalLattice.Filtering.Killed
#print CriticalLattice.Filtering.UniformPower
#print CriticalLattice.Filtering.Separated
#print CriticalLattice.Filtering.bank
#print CriticalLattice.Filtering.oneRound
#print CriticalLattice.Filtering.AmplificationInput
#print CriticalLattice.Filtering.WindowCount
#print CriticalLattice.Filtering.InteriorHarmonic
#print CriticalLattice.Filtering.PackingEstimate
#print CriticalLattice.Filtering.PowerEstimate
#print CriticalLattice.Filtering.Inputs
#print CriticalLattice.External.Remez
#print CriticalLattice.External.lap
#print CriticalLattice.External.LargeScale
#print CriticalLattice.External.DiscreteRemez
#print CriticalLattice.External.extension
#print CriticalLattice.External.SteinTomas
#check CriticalLattice.Filtering.local_variance
#print axioms CriticalLattice.Filtering.local_variance
#check CriticalLattice.Filtering.gradient
#print axioms CriticalLattice.Filtering.gradient
#check CriticalLattice.Filtering.Generator.pointwise
#print axioms CriticalLattice.Filtering.Generator.pointwise
#check CriticalLattice.Filtering.Generator.avg_inverse
#print axioms CriticalLattice.Filtering.Generator.avg_inverse
#check CriticalLattice.Filtering.Generator.inverse_avg
#print axioms CriticalLattice.Filtering.Generator.inverse_avg
#check CriticalLattice.Filtering.Generator.zero_inverse
#print axioms CriticalLattice.Filtering.Generator.zero_inverse
#check CriticalLattice.Filtering.lower_set
#print axioms CriticalLattice.Filtering.lower_set
#check CriticalLattice.Filtering.injective_zero
#print axioms CriticalLattice.Filtering.injective_zero
#check CriticalLattice.Filtering.surjective_zero
#print axioms CriticalLattice.Filtering.surjective_zero
#check CriticalLattice.Filtering.fixed_order
#print axioms CriticalLattice.Filtering.fixed_order
#check CriticalLattice.Filtering.background
#print axioms CriticalLattice.Filtering.background
#check CriticalLattice.Filtering.fixed_background
#print axioms CriticalLattice.Filtering.fixed_background
#check CriticalLattice.Filtering.through_finite
#print axioms CriticalLattice.Filtering.through_finite
#check CriticalLattice.Filtering.fixed_box_bound
#print axioms CriticalLattice.Filtering.fixed_box_bound
#check CriticalLattice.Filtering.charge
#print axioms CriticalLattice.Filtering.charge
#check CriticalLattice.Filtering.small_type
#print axioms CriticalLattice.Filtering.small_type
#check CriticalLattice.Filtering.block_formula
#print axioms CriticalLattice.Filtering.block_formula
#check CriticalLattice.Filtering.moving
#print axioms CriticalLattice.Filtering.moving
#check CriticalLattice.Filtering.fixed
#print axioms CriticalLattice.Filtering.fixed
#check CriticalLattice.Filtering.both_forward
#print axioms CriticalLattice.Filtering.both_forward
#check CriticalLattice.Filtering.little_zero
#print axioms CriticalLattice.Filtering.little_zero
#check CriticalLattice.Filtering.little_absolute
#print axioms CriticalLattice.Filtering.little_absolute
#check CriticalLattice.Filtering.gaussian_of_windows
#print axioms CriticalLattice.Filtering.gaussian_of_windows
#check CriticalLattice.Filtering.forward_even
#print axioms CriticalLattice.Filtering.forward_even
#check CriticalLattice.Filtering.power_input
#print axioms CriticalLattice.Filtering.power_input
#check CriticalLattice.Filtering.packing_input
#print axioms CriticalLattice.Filtering.packing_input
#check CriticalLattice.Filtering.Inputs.forward
#print axioms CriticalLattice.Filtering.Inputs.forward
#check CriticalLattice.Filtering.reduction
#print axioms CriticalLattice.Filtering.reduction
#check CriticalLattice.Filtering.critical_real
#print axioms CriticalLattice.Filtering.critical_real
#check CriticalLattice.Filtering.critical_complex
#print axioms CriticalLattice.Filtering.critical_complex
#check CriticalLattice.Liouville.sphere_compact
#print axioms CriticalLattice.Liouville.sphere_compact
#check CriticalLattice.Liouville.extreme_constant
#print axioms CriticalLattice.Liouville.extreme_constant
#check CriticalLattice.Liouville.nonnegative_constant
#print axioms CriticalLattice.Liouville.nonnegative_constant
#check CriticalLattice.Liouville.bounded_below_constant
#print axioms CriticalLattice.Liouville.bounded_below_constant
#check CriticalLattice.External.lap_zero_iff
#print axioms CriticalLattice.External.lap_zero_iff
#check CriticalLattice.External.exponents
#print axioms CriticalLattice.External.exponents

#print CriticalLattice.Filtering.AbsoluteInputs
#print CriticalLattice.Filtering.WindowEstimates
#check CriticalLattice.Filtering.AbsoluteInputs.decompose
#print axioms CriticalLattice.Filtering.AbsoluteInputs.decompose
#check CriticalLattice.Filtering.moving_abs_real
#print axioms CriticalLattice.Filtering.moving_abs_real
#check CriticalLattice.Filtering.moving_abs_complex
#print axioms CriticalLattice.Filtering.moving_abs_complex
#check CriticalLattice.Filtering.AbsoluteInputs.fixed
#print axioms CriticalLattice.Filtering.AbsoluteInputs.fixed
#check CriticalLattice.Filtering.fixed_abs_real
#print axioms CriticalLattice.Filtering.fixed_abs_real
#check CriticalLattice.Filtering.fixed_abs_complex
#print axioms CriticalLattice.Filtering.fixed_abs_complex
#check CriticalLattice.Filtering.integrated_overlap
#print axioms CriticalLattice.Filtering.integrated_overlap
#check CriticalLattice.Filtering.windows_of_estimates
#print axioms CriticalLattice.Filtering.windows_of_estimates

#print CriticalLattice.Filtering.Layer.Peeled
#print CriticalLattice.Filtering.Layer.Transverse
#print CriticalLattice.Filtering.Layer.MixedStep
#print CriticalLattice.Filtering.Layer.Core
#print CriticalLattice.Filtering.Layer.Remaining
#print CriticalLattice.Tails.Approximation
#print CriticalLattice.Filtering.Window.LocalInput
#check CriticalLattice.Filtering.Generator.double
#print axioms CriticalLattice.Filtering.Generator.double
#check CriticalLattice.Filtering.Generator.grow
#print axioms CriticalLattice.Filtering.Generator.grow
#check CriticalLattice.Filtering.kernel_mass
#print axioms CriticalLattice.Filtering.kernel_mass
#check CriticalLattice.Filtering.Layer.uniform
#print axioms CriticalLattice.Filtering.Layer.uniform
#check CriticalLattice.Filtering.Layer.amplification
#print axioms CriticalLattice.Filtering.Layer.amplification
#check CriticalLattice.Filtering.Layer.support
#print axioms CriticalLattice.Filtering.Layer.support
#check CriticalLattice.Filtering.Layer.light_finite
#print axioms CriticalLattice.Filtering.Layer.light_finite
#check CriticalLattice.Filtering.Layer.average_tail
#print axioms CriticalLattice.Filtering.Layer.average_tail
#check CriticalLattice.Filtering.Layer.lift_parallel
#print axioms CriticalLattice.Filtering.Layer.lift_parallel
#check CriticalLattice.Filtering.Layer.mixed_cover
#print axioms CriticalLattice.Filtering.Layer.mixed_cover
#check CriticalLattice.Filtering.Layer.residual
#print axioms CriticalLattice.Filtering.Layer.residual
#check CriticalLattice.Filtering.Layer.Core.decompose
#print axioms CriticalLattice.Filtering.Layer.Core.decompose
#check CriticalLattice.Filtering.Layer.Core.constant
#print axioms CriticalLattice.Filtering.Layer.Core.constant
#check CriticalLattice.Filtering.Layer.Core.forward
#print axioms CriticalLattice.Filtering.Layer.Core.forward
#check CriticalLattice.Filtering.Layer.critical_real
#print axioms CriticalLattice.Filtering.Layer.critical_real
#check CriticalLattice.Filtering.Layer.critical_complex
#print axioms CriticalLattice.Filtering.Layer.critical_complex
#check CriticalLattice.Tails.transfer
#print axioms CriticalLattice.Tails.transfer
#check CriticalLattice.Tails.walk_point
#print axioms CriticalLattice.Tails.walk_point
#check CriticalLattice.Tails.propagate
#print axioms CriticalLattice.Tails.propagate
#check CriticalLattice.Tails.weak_of_approx
#print axioms CriticalLattice.Tails.weak_of_approx
#check CriticalLattice.Tails.lower_of_approximation
#print axioms CriticalLattice.Tails.lower_of_approximation
#check CriticalLattice.Tails.little_zero
#print axioms CriticalLattice.Tails.little_zero
#check CriticalLattice.Filtering.Window.power_growth
#print axioms CriticalLattice.Filtering.Window.power_growth
#check CriticalLattice.Filtering.Window.slow_liouville
#print axioms CriticalLattice.Filtering.Window.slow_liouville
#check CriticalLattice.Filtering.Window.regular_scale
#print axioms CriticalLattice.Filtering.Window.regular_scale
#check CriticalLattice.Filtering.Window.Frame.square
#print axioms CriticalLattice.Filtering.Window.Frame.square
#check CriticalLattice.Filtering.Window.regular_concentration
#print axioms CriticalLattice.Filtering.Window.regular_concentration
#check CriticalLattice.Filtering.Window.of_local
#print axioms CriticalLattice.Filtering.Window.of_local
#check CriticalLattice.Filtering.Window.gaussian_of_local
#print axioms CriticalLattice.Filtering.Window.gaussian_of_local
#check CriticalLattice.Filtering.Window.midpoint_law
#print axioms CriticalLattice.Filtering.Window.midpoint_law
#check CriticalLattice.Filtering.Window.slab_tail
#print axioms CriticalLattice.Filtering.Window.slab_tail

/- Inspect every logical declaration, including private and generated lemmas. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let mut visited : Lean.NameSet := {}
  let mut total : Lean.NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`CriticalLattice).isPrefixOf mod do continue
    for key in data.constNames do
      let some decl := env.find? key | throwError "Missing {key}"
      if (decl.isUnsafe || decl.isPartial) && key.toString.endsWith "._unsafe_rec" then
        continue
      if decl.isUnsafe || decl.isPartial || decl.isAxiom then
        throwError "Unexpected declaration {key}"
      if visited.contains key then continue
      visited := visited.insert key
      for ax in (← Lean.collectAxioms key) do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {key}"
        total := total.insert ax
  let n := visited.toArray.size
  if n == 0 then throwError "No project declarations"
  Lean.logInfo m!"Checked axiom dependencies of all {n} logical declarations. Union = {total.toArray}"
