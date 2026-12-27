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
