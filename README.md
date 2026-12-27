# Critical level sets of lattice harmonic functions

Lean 4 research project for Xiyu Hu, *Critical level sets of harmonic functions on the integer lattice*. Source for the statement and section references is the author's `Lattice.tex` (December 2026). This code was developed with AI assistance.

**Partial formalization.** The converse implications of Theorem 1.1 and uniqueness are proved, as are several forward results and sharp examples. The unrestricted forward implications still require new proofs in even dimensions. See [Remaining forward problem](#remaining-forward-problem) for the missing inputs.

## Model

* `Point d` is the integer lattice indexed by `Fin d`. The box radius is a natural number. `K d = d / 2 + 1` uses integer division.
* `Harmonic` is the nearest-neighbour equation with coefficient 2d on the whole lattice. Scalar-valued proofs work for real and complex functions via real normed spaces.
* `Plane` stores disjoint signed blocks, integral levels, and the number d−K of equations. Every block is a pair, except for at most one triple in even dimension. This forces the table of free-axis counts in Section 1. Every such system has full rank by `Plane.surjective`.
* `PlaneSupported` is containment of the support in finitely many of these actual translates. `SparseHarmonic` requires the whole function to be harmonic. The proof makes no assumption that the restrictions to individual planes are harmonic.
* `ZeroType` imposes the uniform bound exp(εR) in every sufficiently large centered box, for every ε > 0. `CriticalCount` gives the eventual bound C R^K with natural C, which allows rounding up an arbitrary positive constant.

## Results with no paper-specific inputs

| Claim | Declarations and source |
| --- | --- |
| One signed plane has ≤ (2R+1)^K points in any translated box, and finite unions have uniformly bounded distance to holes | `Plane.box_count`, `covered_count`, `exists_hole` in [Geometry](CriticalLattice/Geometry.lean) |
| Fixed lower and fixed absolute thresholds, including the necessary bound on the constant once a decomposition exists | `lower_one_sided_iff`, `upper_norm_iff` in [Counts](CriticalLattice/Counts.lean) |
| Moving lower and absolute threshold counts follow from the stated background and support | `moving_threshold`, `moving_lower_threshold` in [Counts](CriticalLattice/Counts.lean) |
| Uniform-hole principle and uniqueness of both summands | `uniform_holes`, `decomposition_unique`, `constant_unique` in [Rigidity](CriticalLattice/Rigidity.lean) |
| At a nonzero site the radius-two support has affine dimension ≥ K, and every full-rank system of d−K affine equations containing it has the required signed form on lattice points | `local_inverse` in [Flat](CriticalLattice/Flat.lean) |
| Polynomial elimination and classification for finitely many parallel layers under an arbitrary power of the Laplacian | `Translation.mult_power`, `parallel_inverse` in [Affine](CriticalLattice/Affine.lean) and [Parallel](CriticalLattice/Parallel.lean) |
| A finite cover by arbitrary real affine flats of dimension ≤ K implies a cover by ≤ the original number of admissible planes. A finite subcritical cover forces the function to vanish. These results also hold for powers of the Laplacian | `Carrier.good_through`, `finite_affine_inverse`, `subcritical_vanish` in [Union](CriticalLattice/Union.lean) |
| Sharp support examples with exactly (2R+1)^K nonzero points for every R | `Example.sharp_support` in [Examples](CriticalLattice/Examples.lean) |
| Pruning by an invertible integer test matrix for complex weights | `Moments.prune` in [Moment](CriticalLattice/Moment.lean) |

### Shorter proofs used in the project

For uniqueness, the signed-plane count gives a hole in every translate of a fixed finite box. Write M for a local norm bound. The mean-value equation and triangle inequality show that the deficit M−‖u‖ at a neighbour is at most 2d times the deficit at the centre. Along a uniformly bounded walk to a zero this forces a fixed multiplicative increase somewhere nearby whenever the centre is nonzero. Iterating contradicts zero exponential type. See [Growth](CriticalLattice/Growth.lean) and [Rigidity](CriticalLattice/Rigidity.lean).

For arbitrary real normals, take the lexicographically ordered image of the lattice. In a finite translation equation on a nonzero function occupying finitely many levels, normalize the highest block of shifts to level zero. Applying this block alone kills the lowest occupied level and commutes with the equation. Iteration produces a nonzero function killed by that block and by the remainder. Induction on the remaining shifts shows every projected shift occurs at least twice. See [Peel](CriticalLattice/Peel.lean).

For the Laplacian the central shift needs a free axis, and every nonzero normal column needs another column agreeing up to sign. Pivot normalization and counting force precisely the signed block possibilities. A power of the Laplacian is handled by the last nonzero iterate. To pass from parallel to arbitrary finite covers, multiply by an affine factor vanishing on a selected carrier. This costs one additional Laplacian power. The induction in [Union](CriticalLattice/Union.lean) proves that every nonzero point lies on an admissible member of the original cover.

## A forward result for one free axis and first powers

The [FirstOrder](CriticalLattice/FirstOrder.lean) theorems handle a special case of the local amplification step of Section 7. A `Frame` consists of an injective integer grid of rank K tangent to a signed plane. For a residual v, the first-order hypotheses impose the equations

* 2d v(x) = v(x+a) + v(x−a) in the free direction,
* v(x+t) = −v(x) along each pair step t, or the two equations v(x±p) + v(x±q) + v(x) = 0 along a triple with step t = 3p.

These hypotheses give no support restriction. The triple equations imply periodicity under 3p by cancellation. [Ray](CriticalLattice/Ray.lean) proves that one of the two free rays achieves at least a factor of two in norm per step. [Mode](CriticalLattice/Mode.lean) extends this growth across an entire shifted grid box using norm invariance. [Boost](CriticalLattice/Boost.lean) shows that, through each nonzero site, one plane contains at least (R/(12C))^K sites in the radius-R box where the norm exceeds exp(R log(2)/(24C)), for all sufficiently large R. The integer C depends on the grid. The onset radius may depend on the site.

Independently, [Positive](CriticalLattice/Positive.lean) deduces sparse moving absolute tails from sparse moving lower tails for every real function annihilated by a nonempty finite sum of translations, including repeated shifts. Each pair or triple supplies such a relation. Combining the two arguments proves `FirstOrder.cover` for d ≥ 3. In namespace `Amplification`, `fixed_iff`, `fixed_norm_iff`, `moving_iff`, and `moving_norm_iff` prove both directions for harmonic functions whose difference from a supplied constant or zero-type harmonic background satisfies the displayed equations. `little_rigidity` gives equality with the background under little-o moving norm counts in this setting.

Finding the background and reducing a general harmonic function to appropriate translation equations remain open in this project. This argument does not treat higher powers, the two-free-axis case, or combinations of different directions.

## Remaining forward problem

The implication from a **count alone** to a cover or to a background has not been proved. An arbitrary finite affine cover, even without prescribed directions, is a substantial extra input. The project has no new axioms. Explicit hypotheses on intermediate estimates still need proofs.

* [Heavy](CriticalLattice/Heavy.lean) and [FiniteCover](CriticalLattice/FiniteCover.lean) formalize the passage from an eventual per-site lower bound on the number of large values on a nearby plane to a global bounded cover. A dimension-dependent bound on incidence counts replaces the subsequence argument. The local lower bound is proved for the special modes above. The general bound is still needed.
* [Finish](CriticalLattice/Finish.lean) separates three remaining estimates. `LowerTails` turns one-sided sparse moving thresholds into sparse absolute thresholds. `FixedLocal` selects a constant and proves local amplification for the residual. `MovingLocal` selects a harmonic zero-type background and proves local amplification for the residual. These are sufficient hypotheses for the general case. The first-order results above discharge the amplification and tail conversions for the stated class. The moment recovery, quantitative propagation and packing, uniform annihilators, filtering, and the Gaussian argument of the paper are not all formalized.
* [Descent](CriticalLattice/Descent.lean) proves descent from one extra dimension. A vertical lattice line covered by finitely many planes meets one of them twice. Its equation is therefore independent of the extra coordinate. Projecting the surviving equations gives arbitrary affine carriers, and the finite-affine theorem removes the projected triple obstruction. [Reduction](CriticalLattice/Reduction.lean) and [Complex](CriticalLattice/Complex.lean) prove the conditional iff statements with uniqueness once the real one-sided forward implication in the corresponding even dimension is supplied.
* The full uniform count of planes in terms of d and the original counting constant, and the full little-o rigidity statement, are also open here. `LittleTails.rigid` treats the latter after small moving tails and local amplification have been established.

## Reproduction

Lean and mathlib are pinned in the project. Run the following commands from this directory after installing elan.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints definitions, checks the key statements and reports their transitive axiom sets. Inspect the hypotheses of each theorem separately from its axiom set. The original development used a local path override for a cached mathlib checkout at the pinned revision. The portable manifest does not require that override.


The captured results are in [Verification.txt](Verification.txt). Run `lake env lean --run ReplayChecked.lean` to replay all logical declarations in a fresh mathlib environment.
