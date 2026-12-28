# Reference statements and proof boundaries

The numbering below follows the author's December 2026 `Lattice.tex`. The four propositions in [External.lean](CriticalLattice/External.lean) record the mathematical content of the relevant references in the conventions used here. [Audit.lean](Audit.lean) prints their full types. None is asserted as an axiom. The §8 derivation `Tails.lower_of_approximation` takes `External.DiscreteRemez` as an explicit hypothesis. The entry points in [Local.lean](CriticalLattice/Local.lean) and [Absolute.lean](CriticalLattice/Absolute.lean) state their own dependencies.

“Source checked” means a manual comparison of statements with the displayed source. It gives no Lean proof of logical equivalence. The source documents and this repository have independent version histories.

## Direct citations

| Manuscript location | Reference and check | Correspondence and limits |
| --- | --- | --- |
| §1, line 138 | BLMS, Wang, Hu and Bou-Rabee provide historical context. No theorem by Wang or Hu is invoked as a premise here. | No Wang or Hu theorem is imported. Their priority and background claims were not independently checked. |
| §4, lines 384–400 | Buhovsky, Logunov, Malinnikova and Sodin, [arXiv:1712.07902v1](https://arxiv.org/pdf/1712.07902v1), §3, Lemma 3.1, source checked. See also Bou-Rabee, Lemma 2.1. | `External.Remez` uses a real polynomial of degree ≤ k, a closed interval J and a measurable subset E of positive length. Any bound M on E gives the bound (4 length(J)/length(E))^k M throughout J. The source uses a supremum and a maximum. Hu's diagonal vector interpolation and lattice propagation still need their own proof. |
| §8, line 1464 | Bou-Rabee, [arXiv:2611.39828](https://arxiv.org/pdf/2611.39828), Lemma 2.2, pp. 5–6, source checked. | `External.LargeScale d` takes integer N sufficiently large, 1 ≤ m ≤ ρN, 1 ≤ r ≤ m+1 and the r-th Laplacian zero on Q(3N). The total degree is ≤ m. The error on Q(ρN) is at most 2^(−m) times a bound on Q(3N). Hu's estimate (th-approx) has a strict degree bound and different scale and order dependence. It requires a further proof. |
| §8, line 1464 | Bou-Rabee, same source, Lemma 3.1, p. 6, source checked. | `External.DiscreteRemez d` takes 1 ≤ R ≤ N, 0 < δ ≤ 1, density at least δ in the lattice cube Q(R) and degree ≤ k ≤ δR / 2^(d+1) in **each** variable. The target is the real cube of radius 3N. The multiplier is (C(d)N/(δR))^(dk). [`Tails.polynomial_bound`](CriticalLattice/TailDensity.lean) specializes to R = N, density 1/2^(d+1), and a total degree bound implying the individual bounds. |
| §9, lines 1724–1746 | The paper cites Stein for the restriction method. The endpoint was cross-checked against D. Oliveira e Silva, [Sharp restriction theory](https://www.icts.res.in/sites/default/files/seminar%20doc%20files/Day1_SRT.pdf#page=14). The cited book was not checked page by page. | `External.SteinTomas n` is the dual endpoint in one fixed smooth graph chart with invertible Hessian, compact amplitude support and n ≥ 1 in the application. Here n = d−2. This step is a translation of the classical statement to graph coordinates. No quantitative theorem uniform over a chart family is claimed. |

### Conventions

* The box with real radius t ≥ 0 has lattice radius floor(t). The value of a supremum in the above finite-box estimates is represented by a universally quantified upper bound. One can specialize that bound to the maximum.
* For positive dimension the lattice Laplacian in `External.lap` is the unnormalized neighbour sum minus 2d times the centre. Dividing by 2d preserves the kernel of each positive power. The first-order identification with the project equation is proved in `External.lap_zero_iff`. The higher-power change of normalization here is a manual comparison.
* In dimension n+1, restriction has exponent 2(n+2)/(n+4). Its dual is 2(n+2)/n. Passing from surface measure to graph parameters on a fixed compact set uses a bounded positive Jacobian. Changing the Fourier normalization only changes the constant. `External.exponents` proves the required arithmetic identities for d ≥ 3. Uniform chart bounds, sampling back on the lattice, and estimates for the overlap of good windows remain internal steps. The Plancherel, stationary phase, interpolation and fractional integration arguments in the manuscript's sketch have not been assembled into Lean proofs.
* The nonnegative Liouville theorem of §9 is proved in [PositiveLiouville.lean](CriticalLattice/PositiveLiouville.lean) using mathlib's Krein–Milman theorem. The small-type inverse of §10 uses the variance proof in [Variance.lean](CriticalLattice/Variance.lean). Neither theorem needs a new external assumption.

### The approximation input in §8

[`Tails.Approximation d`](CriticalLattice/TailApprox.lean) uses integer reciprocal scales δ = 1/K and globally polyharmonic functions of order r. For constants C, L ≥ 1, every K ≥ L, sufficiently large R depending on K, and 1 ≤ r ≤ m with Lm ≤ R, a bound M on Q(2R) must give a polynomial of total degree at most m with error at most (C/K)^m C^r R^(d+1) M on Q(floor(R/K)). Translation to the chosen centre occurs in [TailRemez](CriticalLattice/TailRemez.lean).

The formulation relaxes the manuscript's degree < m and factor R^((d+1)/2). Its scale-dependent error permits arbitrarily high exponential accuracy in m by increasing K. `External.LargeScale` alone supplies a fixed base 1/2. The project has no proof that this cited estimate yields the required accuracy. The Chebyshev extension, high-order difference estimates and polynomial remainder in (th-approx) remain internal work.

## Internal obligations

| Hypothesis | Work still required |
| --- | --- |
| `Filtering.PackingEstimate` | §6, separated large values on a finite cube. This real specialization uses c = 1/B with positive integer B and integer spacings. The manuscript derives it through §§2–5. |
| `Filtering.PowerEstimate` | §6, a uniform order of annihilation under a local support bound, restricted to normalized positive block filters. |
| `Filtering.AmplificationInput` | §7, local growth for the harmonic residual annihilated by all products of one order. The formulation includes elimination of the remaining free-axis operator. A one-free-axis first-order case has a separate proof. |
| `CriticalLattice.LowerTails` | §8, reduced to the approximation input above and `External.DiscreteRemez` by [`Tails.lower_of_approximation`](CriticalLattice/TailApprox.lean). The same inputs imply `Tails.SubsetControl`, which suffices for [`Tails.little_transfer`](CriticalLattice/TailDoubling.lean). The absolute-value theorems in [Absolute.lean](CriticalLattice/Absolute.lean) omit `LowerTails`. |
| `Filtering.WindowCount` | §9, inequality (greg) along arbitrarily large scales for the relevant even-dimensional nonconstant case. [Window.lean](CriticalLattice/Window.lean) deduces it from `WindowEstimates`, the mass lower bound and integrated overlap upper bound for retained windows. Constructing such windows remains open. The moving absolute theorem omits this hypothesis. |

The filter bank lists every signed presentation through the origin. Equivalent presentations can repeat the same geometric direction. A proof passing through the manuscript's direction-indexed ideals would need to account for these extra factors, including the local radius loss from their shifts. For example, for a fixed order one can take cubes at half scale about each point of Q(10R), enlarge the input counting constant, and absorb the bounded shifts inside the smaller output cube for large R. This comparison has not been formalized.

There is no general uniform plane count in terms only of the dimension and the original fixed-level counting constant in this version. The audit and replay cover the formalized theorems with their displayed hypotheses.
