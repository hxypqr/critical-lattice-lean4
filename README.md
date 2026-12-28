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

## Filtering and the background

The §10 construction now has a proof in the namespace `CriticalLattice.Filtering`. This construction starts from the precise local estimates described below.

1. [Variance](CriticalLattice/Variance.lean) proves a gradient inequality by induction using the mean-value identity and subharmonicity of the squared first difference. If |u| ≤ M on the radius-n box about x and z is a unit step, then 2d u(x)² + n |u(x+z)−u(x)|² ≤ 2d M².
2. For a positive average A of unit and holding steps, take n = 32d. The previous bound on an enlarged cube shows that I−A reduces the prefactor in the growth bound C exp(aR) by at least a factor of two whenever 0 < a ≤ log(2)/(32d). [Average](CriticalLattice/Average.lean) and [Inverse](CriticalLattice/Inverse.lean) prove convergence of the pointwise geometric series and both inverse identities on harmonic functions. This proof avoids the lazy walk asymptotics.
3. [Product](CriticalLattice/Product.lean) proves that finite products commute, preserve harmonicity and zero type, and are invertible at zero type. The one-sided count passes to averages by a finite union over the shifts. [Bank](CriticalLattice/Bank.lean) uses all signed block presentations with levels set to zero and explicitly normalizes their positive generators.
4. [FiniteTest](CriticalLattice/FiniteTest.lean) fixes a single box radius *after* invoking the local annihilation estimate. A filter functional vanishing on the kernel of restriction to the good sites factors through the finite-dimensional range of restriction. The operator norm, maximized over finitely many exceptional sets, controls the loss in passing from zeros to small values. This constant may depend on the radius and filter. The growth bound absorbs it, so there is no need for a determinant estimate at growing radii.
5. [Charge](CriticalLattice/Charge.lean) uses separation to charge disjoint boxes to exceptional sites and obtains a filter order for each rate. [FixedOrder](CriticalLattice/FixedOrder.lean) then proves that **one order works at every rate**, constructs a harmonic zero-type background, and proves annihilation of the residual by every product of that order. For the fixed-level problem it derives a common constant from the corresponding zero-type rigidity principle.

The nonnegative Liouville theorem in [PositiveLiouville](CriticalLattice/PositiveLiouville.lean) has a complete proof using compactness of normalized positive harmonic functions, their extreme points and Krein–Milman. [Window](CriticalLattice/Window.lean) proves the last integration and Cauchy–Schwarz step for the Gaussian windows. [Gaussian](CriticalLattice/Gaussian.lean) then proves the contradiction between (greg) and zero exponential type in the even-dimensional application.

## Section 7. Powers and mixed products

[LayerPower](CriticalLattice/LayerPower.lean) proves amplification for **all powers of one direction**, assuming the separation estimate of Section 6. The proof uses the averaging variance bound to force growth in a generator kernel. When the block averages vanish on the adjacent levels, restricting to a single layer preserves harmonicity. Otherwise a nonzero block average reduces the order, and [LayerMass](CriticalLattice/LayerMass.lean) transfers the resulting count to the original function. Signed pairs, triples and multiple free coordinates are allowed.

[MixLayers](CriticalLattice/MixLayers.lean) shows that a block average supported on finitely many parallel layers can be lifted back to a finite cover when this holds for every block and both signs in that direction. [MixCover](CriticalLattice/MixCover.lean) inducts on the length of a list with repetitions, removing any selected occurrence. Its remaining premise `Layer.MixedStep` concerns only lists with two distinct entries. Every individual average already has a cover by translates from the shorter list, and in every direction some average cannot be covered by parallel translates alone. The transverse case is still open.

## Section 8. From lower tails to absolute tails

For d ≥ 3, [`Tails.lower_of_approximation`](CriticalLattice/TailApprox.lean) derives `LowerTails d` from two explicit inputs. The internal input `Tails.Approximation d` is a restricted form of the manuscript's local polynomial approximation estimate (th-approx). The external input `External.DiscreteRemez d` is Bou-Rabee's Lemma 3.1. Both remain hypotheses. The proof uses the following steps.

1. [TailTests](CriticalLattice/TailTests.lean) and [TailGrid](CriticalLattice/TailGrid.lean) build products of one-variable interpolation polynomials on each residue class. If a class contains more large sites than there are exceptional negative sites, linear dependence gives a test p vanishing on the negative sites with |p| = 1 at a large site. The proof tracks the order of the Laplacian needed to annihilate the product.
2. [TailTransfer](CriticalLattice/TailTransfer.lean) applies a positive polyharmonic growth estimate, `SubsetControl`, to p²(u+T). [TailDoubling](CriticalLattice/TailDoubling.lean) propagates a majority bound to successive doubled boxes. The resulting count comparison gives both `lower_tails` and the little-o version `little_transfer` under `SubsetControl`.
3. [TailAverage](CriticalLattice/TailAverage.lean) proves sparse-time extrapolation for a lazy walk. Subtracting the original function from a block average lowers its polyharmonic order by one. [TailTilt](CriticalLattice/TailTilt.lean) bounds a point value by a walk average using an exponentially weighted quadratic function moving with a fixed drift. [TailPropagation](CriticalLattice/TailPropagation.lean) combines these estimates to propagate a bound on a small cube and absorbs the exponentially small error in `WeakRemez`. This proves `subset_of_weak`.
4. [TailDensity](CriticalLattice/TailDensity.lean) finds a small translated cube with a fixed density of good sites by double counting. [TailRemez](CriticalLattice/TailRemez.lean) combines polynomial approximation there with the discrete Remez inequality to prove `weak_of_approx`. [TailApprox](CriticalLattice/TailApprox.lean) chooses the relative size of the cube and then the polynomial degree to achieve the required accuracy.

## Section 9. Gaussian windows and one-sided rigidity

In `Filtering.Window`, write H(R) for the logarithm of the maximum of 1 and |u| on the radius-R box. For d ≥ 3, [WindowZero](CriticalLattice/WindowZero.lean) proves that every nonconstant harmonic function with `SmallLowerSet u b` satisfies R^(d−K) ≤ C (1+H(R))^(d−1) for all sufficiently large R. Thus `slow_liouville` proves constancy whenever the ratio (1+H(R))^(d−1)/R^(d−K) tends to zero along a subsequence. These results require no analytic inputs. In even dimensions the growth exponent (d−K)/(d−1) improves the manuscript's (d−K)/d.

1. [WindowEnergy](CriticalLattice/WindowEnergy.lean) bounds the squared mass of the negative part by summing differences along paths to zeros. [WindowFlux](CriticalLattice/WindowFlux.lean) proves that the flux of its square doubles across a shell with sufficiently few negative sites. Counting disjoint shells gives the growth bound in [WindowGrowth](CriticalLattice/WindowGrowth.lean).
2. [WindowRegular](CriticalLattice/WindowRegular.lean) finds arbitrarily large scales with a height jump and controlled doubling. [WindowShell](CriticalLattice/WindowShell.lean) and [WindowConcentration](CriticalLattice/WindowConcentration.lean) construct a cube of centers on which the normalized Gaussian mass outside a separated shell is exponentially small in H(R). [WindowMidpoint](CriticalLattice/WindowMidpoint.lean) proves the midpoint identity, a likelihood-ratio tail bound and a ball selection lemma for the overlap argument.
3. [WindowClip](CriticalLattice/WindowClip.lean) caps the squared amplitudes and proves a lower bound on retained mass from a projection error and a higher moment estimate. [WindowFrame](CriticalLattice/WindowFrame.lean) integrates the overlap over measurable bands. [WindowSpectral](CriticalLattice/WindowSpectral.lean) combines this with the final Cauchy–Schwarz estimate.

The remaining hypothesis of [`Window.of_local`](CriticalLattice/WindowConcentration.lean) is `Window.LocalInput d`. At each sufficiently large regular scale with the proved shell concentration, it asks for a set of good centers of volume comparable to R^d and a family of windows satisfying the negative mass, projection error, higher moment, overlap decay and band volume bounds in `Window.Frame`. Constructing these data still requires the frequency localization, curvature and covariance arguments. The theorem derives `WindowCount d` from these data. General zero exponential type alone does not imply the growth condition of `slow_liouville`.

## Remaining forward problem

The implications from the original counting assumptions alone remain open. The table lists all **internal estimates** assumed by the indicated entry points. The local estimates are required only in `EvenReduction d`, which is d for even d and d+1 otherwise.

| Lean entry point in `Filtering` | Explicit hypotheses beyond dimension and harmonicity |
| --- | --- |
| [Layer.critical_real, Layer.critical_complex](CriticalLattice/Revised.lean) | `Layer.Remaining` requires `Separated`, `UniformPower (bank d)`, `Layer.MixedStep`, `Tails.Approximation`, `Window.LocalInput` and the external `External.DiscreteRemez`. [Route](CriticalLattice/Route.lean) proves the moving absolute decomposition from the first three alone. |
| [moving_abs_real, moving_abs_complex](CriticalLattice/Absolute.lean) | `AbsoluteInputs` comprising §6 `PackingEstimate`, §6 `PowerEstimate` and §7 `AmplificationInput` |
| [fixed_abs_real, fixed_abs_complex](CriticalLattice/Absolute.lean) | The same three and the §9 estimate `WindowCount` |
| [critical_real, critical_complex](CriticalLattice/Local.lean) | `Inputs` comprising those four and the §8 transfer `LowerTails`. The individual absolute-value theorems above give the sharper dependencies. |

* [Heavy](CriticalLattice/Heavy.lean) and [FiniteCover](CriticalLattice/FiniteCover.lean) prove global covering from local amplification. The general amplification estimate for harmonic residuals killed by the signed block products remains open. The first-order results above cover one special class.
* [Descent](CriticalLattice/Descent.lean) projects admissible carriers from one extra dimension. A vertical line covered by finitely many planes meets one twice, so that plane is independent of the extra coordinate. The finite-affine theorem handles the projected triple obstruction.
* [Little](CriticalLattice/Little.lean) derives zero type from little-o moving norm counts and separation alone. Little-o fixed absolute counts give constancy assuming separation and zero-type rigidity. [`Tails.little_zero`](CriticalLattice/TailDoubling.lean) derives zero type from one-sided little-o moving counts assuming separation and `SubsetControl`. The uniform count of planes in terms of d and the original counting constant remains open.

See [External.md](External.md) for the checked source statements, their Lean representations, and the distinction between those references and the five internal estimates.

## Reproduction

Lean and mathlib are pinned in the project. Run the following commands from this directory after installing elan.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run ReplayChecked.lean
```

[Audit.lean](Audit.lean) prints definitions, checks the key statements and reports their transitive axiom sets. [ReplayChecked.lean](ReplayChecked.lean) replays the logical declarations against a fresh mathlib environment. Executable recursion helpers are listed separately. [Verification.txt](Verification.txt) contains the local results. Inspect the hypotheses of each theorem separately from its axiom set. The original development used a local path override for a cached mathlib checkout at the pinned revision. The portable manifest does not require that override.
