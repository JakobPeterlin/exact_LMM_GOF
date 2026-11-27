# Formal verification project for the paper (Lean 4 / Mathlib)

The [current manuscript audit](MANUSCRIPT_AUDIT.md) lists the numbered results in manuscript order, with the remaining written proof steps.

Run `./check.sh` here (it needs the `.lake` build cache; `lake exe cache get` downloads the Mathlib part). This is the source copy distributed with the paper. The pinned Lean toolchain and Mathlib revision
are retained. Dependency/build caches are local and excluded from Git.
The axiom audit reads the theorem-like labels of `../main.tex` and `../sections/*.tex`
(the current paper and supplement) and checks them against `PROOF_MAP.md`; `source-baseline.tex`
preserves the original statements for the history. The project was reduced on 16 October 2026 to
the modules the current documents need (`pruning/`, `STATEMENT_CHANGES.md` entry 55).
See the revision sections of `PROOF_MAP.md` for the verified components and
the written asymptotic arguments that are not fully formalised.
A build cannot establish that a sampling model satisfies a conditional theorem's
hypotheses. In particular, the original crossed-instance module does not prove
the ML/REML rates that the manuscript previously claimed.

The `exactpower/` extension contains, for every numbered statement of the paper and of the
supplement that is not already a single theorem of the base library, a Lean theorem (or one per
part) that states the printed conclusion under the printed hypotheses: Proposition 2, Theorem 4,
Corollaries 5 and 6, Proposition 7 and Theorem 8 of the paper, and S1, S3 to S7 and S10 of the
supplement (modules `EPExact*`, `EPRate*`, `EPActual`, `EPHomogeneous`, 27 November 2026). It also
holds the steps of these proofs: the power bounds for the exact secondary draws, with the constant 2
for the KS statistic by Gaussian prefix reflection and the constant 1 for root CvM, the joint
calibration and its no-ties bound, the finite-rank numerical example, the quintic Lipschitz bound,
and the conditional-moment and tightness examples. The check of 27 November 2026 covers 30 modules
and 361 named declarations in namespace `EP`.

Run `python3 lean/exactpower/check_proofs.py --paper-lean <built project>` from
the paper folder after the base build. The checker compares the imported base
sources to the built project, compiles the extension and audits its axioms.
See [the manuscript audit](MANUSCRIPT_AUDIT.md), [the proof descriptions](exactpower/README.txt)
and [the validation log](../validation/lean-exactpower-20261127.txt).

The revised three-profile full-ordering result now has an actual ML/REML
sampling-to-calibration assembly for a single KS or root-CvM statistic and a
single fixed or implemented relative smoothing scale. Approximate global
optimisation, finite second moments of the random effects, independent
Gaussian errors, rank/trace conditions, explicit slope activity, measurable
likelihood-summary selection and positive finite pure-error dimension are
stated in `MLREMLFullCalibration`. Noise/prediction consistency, grid
nondegeneracy, radial replacement, Gaussian anti-concentration and conditional
and unconditional fixed/growing-bootstrap rank limits are derived, not
assumed. `IndependentReferenceKernel` connects the appended reference draws
to the original joint law. See `PROOF_MAP.md` for exact statements.

The full audit completed on 19 October 2026 checked 4147 named theorems,
2542 mapped names, all 39 manuscript/supplement labels and all 8114 compiled
project declarations. Only `propext`, `Classical.choice` and `Quot.sound`
are permitted. The verification records are in
`../extensions/mean_independence/`.

The new supplement theorem `thm:gls-cluster` proves validity of the actual
GLS-corrected Gaussian outer-group multipliers under misspecified covariance.
`GLSClusterValidity.regularFit`, `.ks_valid` and `.cvm_valid` derive the fit
expansion, empirical score accuracy and rejection limits from iid complete
outer groups, finite error second moments, bounded smooth working matrices,
centred raw and derivative moments, and an explicit fit rate. Full-design
conditional mean zero supplies those moments, including in conventional
nested LMMs with independent group coefficients and omitted random slopes.
The primary and estimated scores are defined by the actual matrix formulas.
The result allows singular empirical design matrices on vanishing-probability
events and singular nonzero limiting score covariance. It does not certify
all ML/REML rates, indicators, growing grids or globally crossed arrays.
Run `python3 -m unittest test_audit.py` for the audit-parser checks.

Within-test smoothing-scale calibration now has a complete full fitted
three-profile ML/REML assembly in `MLREMLFullScaleCalibration`. Both fixed
and implemented relative scales are covered, sharing the same Gaussian row.
It derives conditional and unconditional fixed-B tie intervals and exact
asymptotic levels for arbitrary B tending to infinity. The full named-theorem and environment audit above includes these results.

Actual component sampling, partial-grid and original-O rank calibration now
compile for the concrete two-column-per-group factor model under (DS)/(LS).
The O marks and fitted Gaussian reference are identified with the combined
projection. Both full and partial assemblies allow a finite mixture of
indicators, fixed positive and implemented relative scales in one test.
The full audit above includes these additions and the primitive Gaussian
full/partial wrappers: group coefficient laws derive contribution moments,
covariance positivity and slope activity. The original intercept-only full-ordering case with a nonzero fixed slope
also has an actual ML/REML assembly. `MLREMLGeneralCalibration` derives
fixed-design general F/O calibration from actual ML/REML sampling and the
explicit fitted (GC)/(PN) conditions, including actual-secondary continuity
and fixed/growing-B rank limits. Original intercept-only partial/component calibration is now assembled under (DS)
and nonzero fixed slope; random effects need only finite covariance. Mixed structural
intercept/slope full and partial O calibration now also compiles, including primitive
Gaussian sufficient cases. Structural masks use literal zero columns, with exact
native rank/projection/likelihood/ordering/reference reductions; no nonzero slope
columns are added to intercept-only factors. These modules passed the full audit in `../build/submission-omitted-slope-f-rank-lean-audit.txt`. Retained covariance-rate F,
boundary and omitted-slope extensions still have outstanding formal obligations.
The boundary covariance assertion is now assembled from original Gaussian
sampling and actual global ML/REML fitting for both one-level and complete
crossed designs. The crossed proof allows zero components and arbitrary
relative group-count growth. Final F calibration remains a separate whole-
Gaussian replacement argument; the explicit-(GC) theorem does not prove it. Graph stability, finite component recovery, conditional
Gaussian laws, slope activity, grid and entropy bounds have many verified
components; those must not be described as complete extension theorems.

The optional spherical finite-grid benchmark now has its original-sample
conditional and unconditional conservative-rank assembly in `SphericalCalibration`,
including ties and the actual fitted O Gaussian-reference normalization.
These declarations passed the full project and environment audits.

The proofs use exact real arithmetic and do not certify Julia execution or
roundoff. Numerical checks and simulation provenance are recorded separately.

## Original project documentation

The following archived narrative concerns `source-baseline.tex` and the
original paired example. Its completeness statements do not apply to the
revised manuscript or the outstanding extensions described above.

# Lean companion to paper.tex

**Status: every numbered theorem, lemma, proposition and corollary of
`paper.tex` has a proved Lean counterpart.** `PROOF_MAP.md` maps each paper label
to its Lean theorems. `STATEMENT_CHANGES.md` records every place where a Lean
statement is worded differently from the paper, with the reason. `NOTES.md`
lists the unnumbered remarks that are not formalized. The narrative below
records how the formalization was built up.
The paired example's original matrix GLS/BLUP primary statistic now has a proved full
function-space limit from the original independent random-intercept and error
arrays and the actual constrained ML/REML fit. The exact finite-sample joint
sample-mean law is proved as well. The joint finite-dimensional limit of the original
matrix oracle, the fitted means and the coefficient vectors in (E2) is now proved
from the primitive Gaussian array, including uniform almost-sure coefficient convergence.
The original symmetric-square-root matrix bootstrap has both a conditional
functional limit for every bounded continuous test, almost surely in the data,
and uniform bounded-Lipschitz convergence in outer probability. Its leading
process and GLS score vector have the same joint limit as the primary vector
(S3); the exact score law proves conditional tightness (S1). The fitted original
matrix covariance, ordering cdf and coefficient now satisfy (S2) and (S4),
including measurable uniform errors and the deterministic cdf modulus, directly
from the primitive Gaussian array and either ordinary constrained ML or REML.
For arbitrary random designs, the general residual projection, full-vector
Gaussian independence, conditional mark kernel and F-whitening law are now
derived. Projection measurability is proved across rank changes by regularized
matrix limits. Both original oracle statistics satisfy the dyadic indicator
bound and global O3 equicontinuity under random-design sampling. The conditional
mark kernel disintegrates the joint design/ordering/residual law; the original
probability space is connected using mathlib's actual conditional distribution.
Primitive independent normal sampling derives the Gaussian means and covariances.
Finite-dimensional mixed-Gaussian convergence is now proved from covariance
convergence in probability, including singular limits. It applies to the actual
BLUP-ordered residual vectors with measurable ordering-dependent weights and
to the F-whitened vectors with measurable design-dependent weights. The indicator
specialization identifies the exact empirical covariance kernel. Consistent
finite Gaussian and mixed-Gaussian laws and their countable process realizations
are constructed. Portmanteau and Borel–Cantelli derive the countable candidate's
uniform continuity from the original equicontinuity bounds. Completion and
measurable extension construct a tight full-index limit and identify every finite
law. The original O_S and F indicator oracles now have assembled functional-limit
theorems under both global O3 and localized O3-L. For O3-L, the proof retains
exceptional-event probabilities and constructs a single comparison geometry from
the compact product of countably many completions. No common geometry or
candidate tightness is added as an assumption.
The general primary transfer theorem is now proved from E1--E4 and the
oracle limit. E2 still supplies only joint finite-dimensional convergence.
Compact sets of bounded paths supply finite coordinate approximations;
common finite refinements and the coefficient/score norm bounds give the
full fitted-process limit. The corrected candidate's measurable tight version
is constructed using separable almost-sure ranges, without assuming that a
product of marginally measurable nonseparable random elements is measurable.
The exact matrix plug-in identity and all normalization factors are checked.
The alternative GLS projection proposition is now checked as well. Moore–Penrose
inverses are constructed for arbitrary finite real matrices and identified uniquely
by their four equations. The two projections give the same actual GLS residual;
its Gaussian law and joint independence from fitted means and orderings are derived.
The exact conditional mark kernel is proved on the original sampling space for
measurable random designs, including changing combined ranks. The original
projection's nonzero GLS cross-covariance and the three-observation counterexample
are also checked. This result uses known true covariance and scale, as in the paper.
The ordering-distribution propositions are now checked: the observed cdf excess
gives O3, dominated random limits make that excess vanish, compact environments
give O3-L, and any almost surely continuous random cdf limit gives O3-L without
a density envelope. The last result constructs the tight continuous-cdf law,
shrinking deterministic thresholds, measurable current-cdf localization events,
and compact-family comparison geometry. The covariance-kernel route and the
global oracle limits preserve almost-sure simultaneous comparisons. The full
quantile covering bound is proved for every positive exponent and constant.
The smooth-weight theorems, the general conditional secondary-process theorem,
the assembled estimated-process theorems and every assumption and conclusion of
the paired-example theorem are now checked as well (last rows of the table below).
The statistical example in `paper.tex` has a written proof; the exact scope of its
machine verification is below.

Run from the repository root:

```sh
./Lean/check.sh
```

This builds the proofs and checks the transitive axiom dependencies of **every
project theorem**. Only Lean's standard `propext`, `Classical.choice`, and
`Quot.sound` are allowed. The audit rejects the placeholder axiom, custom axioms, and native
computation axioms. `Audit.lean` lists the statements; `axioms.log` records Lean's
output. The local toolchain is in the ignored `.tools/` directory. With a normal
Lean/elan installation the same script uses `lake` from PATH.

The compiler is pinned by `lean-toolchain` and mathlib by `lakefile.toml` and
`lake-manifest.json`. No dependency tracks an unpinned branch.

## What is checked

| File | Actual scope |
| --- | --- |
| `ResidualProcesses/Algebra.lean` | Covariance and cross-covariance identities, self-adjoint projection contraction, the indicator covariance modulus, cdf/kernel error bounds, scalar plug-in splitting and covariance correction. This module takes projection properties as hypotheses; `GeneralProjection.lean` constructs the projection for arbitrary designs, while `PairedMatrices.lean` checks the explicit paired formula. |
| `ResidualProcesses/Paired.lean` | Pair transformation, residual projection, covariance inverse and BLUP matrix, interval representation, centering and secondary covariance algebra, cdf-to-ordering/kernel bounds, nondegeneracy from cdf properties. |
| `ResidualProcesses/Likelihood.lean` | Global minimization of the scalar variance objective, the interior objective, the constrained pooled objective, and the sample-mean squared-error identity. Both ML and REML degrees of freedom are covered by the same positive real parameter. |
| `ResidualProcesses/ConstrainedRates.lean` | Proves that pooling cannot increase the maximum variance-coordinate error relative to an ordered true pair. Derives uniform root-n stochastic bounds for either actual constrained ML or REML, including the pooled branch, and for the original random-intercept and error variance estimates directly from the primitive Gaussian sampling array. No estimator rate or eventual interior event is assumed. |
| `ResidualProcesses/Probability.lean` | Genuine measure-theoretic Gaussian independence; independence of Gaussian averages and differences with equal variances; almost-sure ML/REML variance consistency derived from iid Gaussian sampling and mathlib's strong law; eventual interior selection and consistency of the constrained covariance estimates; root-`n` Chebyshev bounds for Gaussian sample means and empirical second moments, the exact ML variance-error decomposition, and uniform root-`n` tail bounds for the actual ML and REML variance estimates; pointwise indicator strong law. |
| `ResidualProcesses/EmpiricalCDF.lean` | Finite quantile-grid error bound, deterministic quantile existence, and almost-sure uniform empirical-cdf convergence derived from iid sampling for a continuous strictly increasing population cdf. Also proves that pointwise convergence of monotone cdfs is uniform and that consistent affine threshold maps converge uniformly in cdf distance. |
| `ResidualProcesses/GaussianCDF.lean` | Continuity, strict increase and positive tails of a nondegenerate normal cdf, normal-law identification of indicator expectations, normal specialization of the uniform empirical-cdf theorem, and the Gaussian law of the BLUP center. Thus the intermediate cdf regularity hypotheses are discharged from a normal distribution. |
| `ResidualProcesses/ExampleLimits.lean` | Uniform almost-sure convergence of the paired ordering-cdf and interval-kernel formulas from iid normal sampling; positivity of the stated limiting variance; uniform cdf-distance control of the fitted inverse thresholds under actual constrained ML or REML; eventual positivity of fitted shrinkage and coefficient; the exact empirical indicator-product kernel identity on that eventual event; and uniform almost-sure convergence of the fitted ordering cdf, indicator mean, leading kernel, and centered secondary-kernel formulas. |
| `ResidualProcesses/FiniteDimCLT.lean` | A general iid finite-dimensional central limit theorem derived from mathlib's scalar CLT and Cramér--Wold theorem. `JointVectorCLT.lean` and the paired joint-limit modules now handle the indicators together with the estimated fixed effects and coefficient vectors. |
| `ResidualProcesses/MarkedCLT.lean` | Scalar CLTs for every finite linear combination of the paired interval indicators, both with oracle marks and after population-mean centering. Boundedness, measurability, centering, and finite variance of each marked summand are proved from the sampling assumptions. The Gaussian target variances are population second moments; the normal-law interval probability, signed indicator mean, intersection cross moment, and corrected covariance `(p(s,t)-H(s)H(t))/4` are also proved, including its diagonal second moment. This checks oracle and population-centered Cramér--Wold projections; vector convergence to the constructed candidate and sample centering are assembled in the modules below. |
| `ResidualProcesses/Covering.lean` | Finite cdf grids with at most `N+1` centers on arbitrary index sets, their covariance-metric bound, finite nets of every positive radius for `C=α=1`, and dyadic net maps that become exact on finite index sets. |
| `ResidualProcesses/GaussianChaining.lean` | Centered Gaussian MGFs, two-sided tails, finite maxima, deterministic telescoping, the countable-link chaining inequality, and dimension-uniform finite approximation. Derives the finite-pattern modulus bound in Lemma `dyadic-modulus`: at radius `2^(-k)`, the probability of an increment exceeding `(96k+160)2^(-k)` is at most `60·2^(-k)`. Both budgets vanish, giving uniform stochastic equicontinuity across finite processes. No tightness, maximal inequality or sample-path regularity is postulated. |
| `ResidualProcesses/GaussianLinear.lean` | Derives increment MGFs and the covariance semimetric of linear processes from independent standard normals. Specializes the chaining theorem to projected indicator coefficients, deriving cdf domination from self-adjoint projection contraction. Constructs `n+1` explicit pattern representatives, including ties and the empty pattern. |
| `ResidualProcesses/ConditionalModulus.lean` | Integrates the finite Gaussian modulus through an actual Markov kernel, transfers it to a deterministic comparison metric while retaining the exceptional-event probability, and proves equicontinuity for triangular arrays with growing finite index sets. Also proves the comparison transfer for arbitrary index sets in outer probability. |
| `ResidualProcesses/ConditionalIndicators.lean` | Proves joint measurability of random projected coefficients and the real-indexed canonical modulus event via the explicit representatives. Integrates the conditional bound for random orderings and projections. Derives global real-indexed asymptotic equicontinuity from conditional standard-normal sampling and the O3 covariance-error condition. The LMM modules below derive and apply this representation for arbitrary measurable random designs. |
| `ResidualProcesses/ProcessApproximation.lean` | Derives uniform random-index replacement from equicontinuity and uniform convergence of index distances in outer probability, without independence of the fitted indices and marks. Constructs deterministic finite approximations from equicontinuity and finite nets, and proves that uniform outer-probability perturbations preserve equicontinuity. |
| `ResidualProcesses/OuterExpectation.lean` | Defines nonnegative upper expectation by measurable majorants, proves agreement with ordinary integration on measurable functions and with outer probability on arbitrary indicators, and proves bounded-Lipschitz perturbation, asymptotic equivalence, and convergence-together results. No measurability of the approximated random maps is assumed. |
| `ResidualProcesses/LipschitzApproximation.lean` | Constructs lower and upper Lipschitz envelopes of every continuous unit-range test on an arbitrary pseudometric space. Proves their bounds, Lipschitz constants and pointwise convergence, without assuming uniform continuity of the test. |
| `ResidualProcesses/OuterWeakConvergence.lean` | Proves homogeneity and translation of upper expectation, defines signed upper expectations for bounded continuous tests and proves independence of the finite shift. Derives convergence of all bounded continuous upper expectations from unit bounded-Lipschitz tests, using the envelopes and dominated convergence under the limit law. Also derives asymptotic measurability of each test and full outer weak limit transfer under metric errors vanishing in outer probability. The source random maps may be nonmeasurable. |
| `ResidualProcesses/BoundedProcesses.lean` | Uses mathlib's actual `lp(∞)` supremum-norm space. Proves coordinate characterizations of its metric, continuous finite-coordinate embeddings, boundedness of the indicator sample paths, and bounded-Lipschitz upper-expectation convergence from finite-dimensional distribution limits and uniform finite approximation to a specified candidate limit. Construction and verification of the candidate limit remain obligations in the paper applications. |
| `ResidualProcesses/GaussianRegularity.lean` | Extends the finite Gaussian modulus bound to countable index sets using continuity from below of outer measure. Proves summability of the failure probabilities and derives almost-sure uniform continuity by Borel–Cantelli. No supremum measurability or sample-path continuity is assumed. |
| `ResidualProcesses/ContinuousVersion.lean` | Constructs a measurable continuous-function-valued version from measurable dense coordinates and almost-sure uniform continuity, including treatment of the exceptional set by a measurable null superset. Handles dense subsets and dense enumerations with repeated coordinates. Combines this construction with the Gaussian regularity theorem and proves tightness of the continuous path law on compact metric index spaces. |
| `ResidualProcesses/ContinuousPaths.lean` | Embeds continuous paths isometrically into `lp(∞)`, constructs finite nets from compactness, and proves finite-net approximation of a measurable continuous limit in probability. Assembles full bounded-continuous outer weak convergence from finite-dimensional convergence and equicontinuity. Covers compact index spaces and arbitrary index sets mapped into a compact metric space; finite nets are constructed in both cases. Proves tightness of the candidate law in the full, possibly nonseparable, bounded-function space. Existence and identification of the continuous candidate are still application obligations. |
| `ResidualProcesses/CountableExtension.lean` | Proves the countable Kolmogorov extension theorem for consistent real finite-dimensional probability laws. Disintegrates successive prefixes, constructs the Ionescu--Tulcea trajectory, and proves all prescribed finite marginals. No infinite-dimensional probability law is assumed. |
| `ResidualProcesses/ReindexedLaws.lean` | Reindexes consistent finite-dimensional laws along arbitrary maps, including repeated coordinates, and constructs the law of any countable list of coordinates. |
| `ResidualProcesses/GaussianLimits.lean` | Identifies an almost-sure Gaussian limit from convergence of its means and variance parameters, using characteristic functions. Includes zero-variance limits and does not assume convergence of moments. |
| `ResidualProcesses/BrownianConstruction.lean` | Constructs a measurable continuous Brownian process on `[0,1]` from the consistent finite Gaussian laws, the countable extension theorem, and the checked chaining theorem. Proves all finite scalar-projection laws at arbitrary times by approximation from dense coordinates. Neither Brownian existence nor path continuity is an input. |
| `ResidualProcesses/BrownianProperties.lean` | Derives the Brownian means, variances and covariance; constructs a continuous centered Gaussian bridge with its exact covariance; proves oracle and corrected interval-increment covariance formulas, including their cdf-time specialization. Constructs the paired bridge-increment candidate as a measurable tight random element of the actual `lp(∞)` space, with all finite projections Gaussian and the exact corrected covariance. This constructs the limit candidate, not convergence of the estimated empirical process to it. |
| `ResidualProcesses/MarkedVectorCLT.lean` | A genuine finite-vector CLT for bounded weights of iid independent Gaussian marks, using Cramér--Wold and derived cross-moments. The target is identified by its Gaussian finite projections and moments. |
| `ResidualProcesses/PairedFiniteLimits.lean` | Constructs the paired bridge candidate and proves convergence of every population-centered empirical finite vector to it, with the exact corrected covariance. The target law is constructed, not assumed to exist. |
| `ResidualProcesses/CDFProbability.lean` | Reduces uniform empirical-cdf exceedances to rational thresholds, proves their measurability, derives convergence in probability from the Gaussian uniform strong law, and constructs the measurable real uniform-error variable. Bounds every empirical increment by the population increment plus twice this error. |
| `ResidualProcesses/EmpiricalCentering.lean` | Proves Gaussian root-sample-mean tightness, a uniform product remainder bound without independence, and the exact sample/population-centering identity. Derives uniform vanishing of the centering difference and genuine finite-vector convergence of the sample-centered process to the constructed bridge candidate. |
| `ResidualProcesses/MarkedEquicontinuity.lean` | Constructs the independent product-sampling kernel for the actual Gaussian marked empirical cdf. Derives its global stochastic equicontinuity from the Gaussian sampling laws and the empirical-cdf bound, with no assumed covariance-error convergence. Proves uniform marked replacement at arbitrary data-dependent thresholds whose population-cdf distance vanishes in probability. |
| `ResidualProcesses/FittedThresholds.lean` | Proves measurability of the actual constrained ML/REML estimates, fitted inverse thresholds and uniform threshold-error events, including nonregular finite-sample branches. Converts the proved almost-sure uniform threshold limit into the probability limit needed for marked replacement. |
| `ResidualProcesses/ProductSampling.lean` | Transports laws, independence and Gaussianity through a sampling map with a specified law, justifying the coordinate samples on an independent product space. Derives independence and identical distributions of the coordinate pairs from the two independent samples via finite product laws. Also proves that disjoint rows of an independent array are independent and that independent pairs with independent components give independent full coordinate processes. |
| `ResidualProcesses/PairedReplacement.lean` | Combines the preceding results to prove uniform marked replacement at each actual constrained ML/REML inverse threshold. Includes the normal model `D_j = β + τ η_j`, where the fitted thresholds use the very same marks. Also proves sample-centered threshold replacement and consistency of the actual constrained covariance fit on the product sampling space. No estimator rate or remainder convergence is assumed. |
| `ResidualProcesses/CenteredReplacement.lean` | Proves uniform vanishing of empirical masses of random threshold bands, sample-centered marked replacement and root-sample-mean tightness on the product space. Uniform sums and products are handled in outer probability without assuming independence of the error terms. |
| `ResidualProcesses/PairedOrdering.lean` | Proves the exact two-indicator inverse-threshold identity, combines the centered replacements at both thresholds, and derives vanishing probability of the exceptional fitted-shrinkage event. Establishes ordering replacement for the actual fitted sample-centered paired statistic under constrained ML/REML. |
| `ResidualProcesses/GaussianSupremum.lean` | Derives a dimension-uniform supremum tail from the Gaussian chaining theorem by rescaling coefficients and using the empty indicator pattern as a zero anchor. Proves measurability via explicit finite representatives and integrates the bound over arbitrary independent random orderings. No process tightness is assumed. |
| `ResidualProcesses/PairedScale.lean` | Proves supremum stochastic bounds for marked, centered and fitted indicator paths; derives consistency of the fitted scale ratio from the actual likelihood variance estimates; and proves full uniform equivalence of the feasible paired statistic to the true-ordering sample-centered process. Checks its exact expression in terms of the observations `M_j,D_j`. The functional-limit modules combine this with the proved limit of the true-ordering process. `PairedMatrices.lean` and `PairedMatrixLimit.lean` now identify the full original matrix statistic and transfer this limit to it. |
| `ResidualProcesses/PairedEquicontinuity.lean` | Derives population-centered paired-process equicontinuity for the compact pair of cdf times from the marked-cdf modulus and root-sample-mean bound. No asymptotic regularity is assumed. |
| `ResidualProcesses/PairedFunctional.lean` | Constructs bounded sample paths and the continuous paired bridge on the compact square. Proves full bounded-continuous outer weak convergence of the sample-centered process from the independent iid Gaussian sampling laws, with a measurable tight Gaussian candidate and the exact corrected covariance. |
| `ResidualProcesses/PairedFeasibleLimit.lean` | Proves full functional convergence of the observable scalar paired statistic under either actual constrained ML or REML, by applying the proved ordering law and uniform replacement. No estimator consistency, rate, remainder or tightness assumption is added. |
| `ResidualProcesses/PairedSampling.lean` | Starts with the original independent Gaussian random-intercept and error array. Proves the observation transformation, the transformed marginal Gaussian laws and independence of the complete pair-mean and pair-difference sequences. |
| `ResidualProcesses/GaussianSampleMeans.lean` | Derives exact Gaussian finite-sum laws by convolution and the centered root-(2n) sample-mean law. Proves the exact joint mean law with diagonal variances directly from the original primitive array. |
| `ResidualProcesses/SamplingTransport.lean` | Proves outer-integral subadditivity, upper-expectation pullback bounds and complementary lower bounds. Uses them to transport full outer weak convergence through measurable sampling maps without assuming measurability of empirical paths. |
| `ResidualProcesses/PairedOriginalLimit.lean` | Constructs the canonical product sampling representation, standardizes the observed differences and proves the primary scalar functional limit on the original random-intercept sampling space under either actual ML or REML. Proves the statistic is unchanged by changing sampling representations with the same realized observations. |
| `ResidualProcesses/PairedMatrices.lean` | Builds the full group and fixed-effect designs. Verifies the four Moore–Penrose equations and uniqueness, the residual projection blocks, the physical covariance decomposition and inverse, the BLUP map, design injectivity, the full GLS formula and common-scale invariance. Identifies the matrix indicator statistic with the scalar paired sum for every nonsingular fit, including the pooled branch. |
| `ResidualProcesses/PairedMatrixLimit.lean` | Constructs bounded paths for the original matrix statistic even at exceptional fits. Proves exact equality with the observable scalar path on nonsingular fits, derives vanishing exceptional-fit probability from actual ML/REML consistency, reconstructs the original observations from their pair coordinates, and proves the full matrix-statistic functional limit directly from the independent primitive Gaussian array. |
| `ResidualProcesses/JointVectorCLT.lean` | Proves a multivariate iid CLT with unbounded square-integrable score coordinates. Derives the moments of bounded marked weights and their zero cross-covariances with an unmarked ordering-dependent score. |
| `ResidualProcesses/BrownianJoint.lean` | Constructs continuous Brownian paths together with an independent normal score. The indicator increments and the pair-difference score share the Brownian endpoint; all finite projections are proved Gaussian. |
| `ResidualProcesses/PairedJointMoments.lean` | Derives the exact covariance matrix of the paired indicator/mean summands from their Gaussian sampling law and matches it with the constructed candidate. |
| `ResidualProcesses/PairedJointLimit.lean` | Proves the joint finite-dimensional limit of the oracle indicators and the actual root-(2m) sample-mean errors directly from the primitive independent random-intercept and error array. No joint-limit or asymptotic-linearity assumption is added. |
| `ResidualProcesses/PairedJointCoefficient.lean` | Proves uniform almost-sure coefficient convergence and appends the finite coefficient vectors by Slutsky's theorem. The final theorem derives the paired example's (E2) joint limit from the primitive array. |
| `ResidualProcesses/PairedOracleMatrices.lean` | Computes the original matrix oracle and its coefficient from the design, projection and BLUP matrices. Proves their scalar identities and assembles the joint finite-dimensional limit for the original matrix quantities. |
| `ResidualProcesses/GaussianVectorLaws.lean` | Proves exact equality of finite vector laws from scalar projections, then identifies centered Gaussian vectors by their covariances, including singular cases. |
| `ResidualProcesses/EmpiricalBridge.lean` | For arbitrary fixed ordering data, including ties, proves that the entire centered Gaussian multiplier empirical-cdf path has the law of a Brownian bridge at empirical-cdf times. Derives its moments and finite Gaussian laws and lifts the equality to the supremum-norm space through finite indicator patterns. |
| `ResidualProcesses/BridgeCoupling.lean` | Extends the exact whole-path equality to paired increments. Proves that uniform cdf-time convergence gives supremum-norm convergence of coupled continuous bridge paths, hence convergence of every bounded continuous conditional expectation. |
| `ResidualProcesses/PairedBootstrap.lean` | Derives almost-sure uniform fitted empirical-cdf time convergence from actual constrained ML/REML estimation. Proves the fitted scalar secondary process's conditional bounded-continuous-test limit on a common probability-one data event, with a constructed tight Gaussian bridge candidate, directly from the primitive random-intercept/error array. |
| `ResidualProcesses/PairedBootstrapMatrices.lean` | Derives the pair-coordinate covariance factor, pseudo-outcome means, GLS re-estimation and the exact identity between the original secondary matrix residual statistic and the fitted centered multiplier process. |
| `ResidualProcesses/GaussianMatrixLaws.lean` | Proves that Gaussian matrix transforms with equal Gram matrices have identical laws, allowing different finite generator dimensions and singular covariances. Checks the Gram identity for the positive semidefinite matrix square root. |
| `ResidualProcesses/PairedBootstrapLaws.lean` | Proves the full path-law equivalence between the paper's scaled symmetric covariance square root and the pair-coordinate factor. Derives the original matrix bootstrap's conditional functional limit for every bounded continuous test, almost surely in the original sampling array, under actual ML or REML. |
| `ResidualProcesses/UniformBridgeCoupling.lean` | Constructs a continuous-path modulus, proves dominated convergence of its truncated expectation, and bounds all unit bounded-Lipschitz tests by the same coupling error. Derives uniform conditional convergence in outer probability from time-map error probabilities and a vanishing exceptional event. |
| `ResidualProcesses/PairedBootstrapUniform.lean` | Derives both fitted empirical-cdf time-error probabilities and the vanishing irregular-fit probability. Proves uniform bounded-Lipschitz conditional convergence in outer probability for the original square-root matrix bootstrap directly from the primitive Gaussian sampling array and actual constrained ML/REML fits. |
| `ResidualProcesses/EmpiricalBrownian.lean` | Proves the exact finite-vector Brownian law of the uncentered Gaussian empirical cdf together with its normalized sample-mean endpoint. Retains the dependence needed for joint process/score limits. |
| `ResidualProcesses/PairedBootstrapJoint.lean` | Combines the empirical Brownian vector with an independent pair-average score and proves the exact joint Gaussian representation for every finite threshold family. |
| `ResidualProcesses/ConditionalCoupling.lean` | Derives uniform conditional bounded-Lipschitz convergence in outer probability from a jointly measurable finite-dimensional coupling and a vanishing exceptional event. The common truncated-distance integral is measurable and converges by dominated convergence. |
| `ResidualProcesses/PairedBootstrapJointLimit.lean` | Proves joint measurability of the fitted Brownian-time vector and its almost-sure convergence from actual ML/REML variance consistency and uniform fitted-cdf convergence. Derives the scalar joint conditional BL limit. |
| `ResidualProcesses/PairedBootstrapJointMatrices.lean` | Identifies both actual GLS re-estimation errors and the original leading matrix process with the joint multiplier vector. Proves the symmetric-square-root law comparison for this entire vector. |
| `ResidualProcesses/PairedBootstrapJointMatrixLimit.lean` | Derives (S3) for the original matrix bootstrap from the primitive sampling array. The final theorem puts the primary matrix vector and conditional bootstrap vector on the same constructed limiting probability space. |
| `ResidualProcesses/PairedBootstrapScores.lean` | Proves the exact product normal law of the actual GLS bootstrap errors, with variances twice the fitted pair variances. Derives an explicit norm-tail bound and conditional tightness from actual ML/REML consistency, verifying the probabilistic requirement in (S1). |
| `ResidualProcesses/PairedCovarianceMatrices.lean` | Derives QG=0, symmetry, idempotence and QVQ-transpose=Q for the original matrices. Proves the exact paired leading-kernel formula, a universal finite-sample indicator modulus, and inverse-threshold formulas for the original matrix cdf, kernel and coefficient. |
| `ResidualProcesses/MatrixMeasurability.lean` | Proves measurability of the total matrix inverse, including singular matrices, and rectangular matrix products and matrix-vector products. |
| `ResidualProcesses/PairedFittedCovariance.lean` | Defines the fitted ordering, cdf, leading kernel and coefficient from the actual GLS/BLUP matrices; proves their ordering/cdf measurability and their exact scalar identities on regular fits. |
| `ResidualProcesses/PairedCovarianceLimits.lean` | Derives regular-fit events and uniform almost-sure convergence of the original fitted matrix cdf, leading kernel and coefficient, including the fitted scale, from ordinary constrained ML/REML consistency and the proved threshold limits. |
| `ResidualProcesses/UniformCDFError.lean` | Constructs measurable supremum errors for random monotone functions against continuous cdfs. Proves right-continuity of indicators and rational witnesses for right-continuous error exceedances. |
| `ResidualProcesses/PairedSecondaryRegularity.lean` | Proves measurability of the actual fitted kernel/coefficient and uniform coefficient errors; derives the measurable cdf-error covariance modulus for every finite sample and uniform continuity of the deterministic limiting coefficient in the cdf semimetric. Identifies that coefficient with the primary joint-limit coefficient. |
| `ResidualProcesses/PairedSecondaryConditions.lean` | Assembles (S2) and (S4), including actual probability limits and a measurable nonnegative modulus error, directly from the original independent Gaussian random-intercept/error array and ordinary constrained ML or REML. The Conditions structure explicitly states each obligation; the final theorem assumes none of them. |
| `ResidualProcesses/GeneralProjection.lean` | Constructs the orthogonal projection onto the complement of the full design column space. Derives symmetry, idempotence, contraction, annihilation and the covariance identity without a rank assumption. Identifies it with the Moore–Penrose residual formula using the defining equations. |
| `ResidualProcesses/GaussianMatrixTransforms.lean` | Derives Gaussian laws of full matrix transforms and their pairs, transformed means and covariances, independence from zero cross-covariance, and exact factor laws for centered Gaussian vectors, including singular cases. |
| `ResidualProcesses/LMMOracle.lean` | Proves positivity and invertibility of I+GΛG-transpose from positive semidefiniteness of Λ, derives the BLUP cross-covariance identity and independence of the full ordering and mark vectors, and identifies the projected standard-normal residual law. |
| `ResidualProcesses/LMMConditionalLaw.lean` | Constructs primitive Gaussian observation errors and random effects using their covariance square root, derives the residual covariance, and proves the exact ordering/mark product law and a genuine constant conditional mark kernel. Valid for arbitrary fixed designs and symmetric selected covariance contributions within the full design space. |
| `ResidualProcesses/LMMWhitening.lean` | Derives the inverse-square-root covariance identity and the full independent standard-normal law of the original F-oracle residual vector. |
| `ResidualProcesses/LMMIndicatorOracle.lean` | Proves the original oracle's canonical-modulus event is measurable via finite indicator patterns. Transports the full ordering/mark law to the independent-normal representation and derives the explicit dyadic modulus for the original BLUP ordering and projected marks from the same data. Includes a theorem from primitive Gaussian sampling alone. |
| `ResidualProcesses/LMMOracleEquicontinuity.lean` | Proves the outer-probability comparison on the original sample space and global O3 equicontinuity for the actual BLUP-ordered indicator oracle, with arbitrary fixed-design arrays and growing observation and random-effect dimensions. The only asymptotic input is the covariance-error comparison and its vanishing tail. |
| `ResidualProcesses/LMMWhitenedIndicators.lean` | Proves the F-oracle's modulus-event measurability and dyadic indicator bound by transporting the derived whitening law. |
| `ResidualProcesses/ProjectionMeasurability.lean` | Proves that (I+kGG-transpose)-inverse converges to the constructed residual projection, using an orthonormal eigenbasis and the Gram kernel identity. Deduces measurability of the projection matrix and continuous-linear-map representation across arbitrary rank changes. |
| `ResidualProcesses/RandomLMMOracle.lean` | Proves joint measurability of the random-design covariance, BLUP ordering, projected marks and finite-pattern modulus event. Integrates the original oracle's dyadic bound under a conditional Gaussian model holding for almost every design. |
| `ResidualProcesses/RandomLMMEquicontinuity.lean` | Derives global O3 equicontinuity for the original random-design BLUP-ordered indicator oracle, with growing observation and random-effect dimensions. |
| `ResidualProcesses/RandomLMMWhitening.lean` | Proves covariance-square-root and whitening measurability, then derives the random-design F-oracle modulus and global O3 equicontinuity. |
| `ResidualProcesses/ConditionalParameterMaps.lean` | Constructs measurable parameter-dependent pushforward kernels, identifies their joint sampling measures, and proves disintegration from an almost-everywhere conditional product factorization. |
| `ResidualProcesses/RandomLMMKernels.lean` | Constructs the projected-normal Markov kernel as a measurable function of the design and proves that it disintegrates the original marks given the design and BLUP ordering. Also proves the exact joint product law of the random design and actual F-whitened residual vector. |
| `ResidualProcesses/RandomLMMPrimitive.lean` | Constructs the residual measurably from primitive independent standard-normal observation errors and random effects. Derives its conditional Gaussian law, zero mean and mixed-model covariance, and proves the original conditional mark kernel and both oracle modulus bounds from these sampling assumptions. |
| `ResidualProcesses/LMMOriginalSpace.lean` | Uses the actual conditional distribution of the residual given the observed design to transfer the conditional mark kernel and both original oracle modulus bounds to the original probability space. No extra coupling or independent mark representation is assumed. |
| `ResidualProcesses/FiniteGaussianLaws.lean` | Constructs centered Gaussian laws from covariance square roots, proves their means, covariances, measurable kernels and coordinate restrictions, and constructs a countable Gaussian law from any positive semidefinite kernel. Singular covariances and repeated coordinate selections are included. |
| `ResidualProcesses/MixedGaussianLimits.lean` | Proves covariance-square-root coupling convergence from covariance convergence in probability by extracting almost-sure further subsequences. Derives mixed-Gaussian finite-dimensional weak limits for conditional Gaussian vectors and transfers them through exact finite laws. |
| `ResidualProcesses/MixedGaussianConstruction.lean` | Constructs consistent mixed-Gaussian finite laws from a measurable random kernel and integrates their restriction identities. Proves existence of a countable process and identifies every finite marginal with its explicit covariance-square-root mixture. |
| `ResidualProcesses/OriginalGaussianLimits.lean` | Transfers conditional Gaussian mixture laws and finite-dimensional limits to the original observation space. The conditioning variables and their spaces may vary with sample size, while covariance convergence stays under the original measure. |
| `ResidualProcesses/LMMFiniteLaws.lean` | Derives the exact covariance-mixture law of arbitrary measurable ordering-weighted original BLUP residual vectors from M2 and the proved conditional mark kernel. Identifies the covariance as AQA-transpose. |
| `ResidualProcesses/LMMFiniteLimits.lean` | Proves the original weighted O_S-oracle's finite-dimensional mixed-Gaussian limit from the conditional mixed-model sampling assumptions and covariance convergence in probability. Allows arbitrary growing observation and random-effect dimensions. |
| `ResidualProcesses/LMMFiniteIndicators.lean` | Specializes the preceding theorem to actual normalized indicator vectors and proves the exact covariance entry n-inverse times h(s)-transpose Q h(t). No conditional Gaussian output law is assumed. |
| `ResidualProcesses/LMMWhitenedFinite.lean` | Derives weighted whitened conditional means and covariances from M2 and proves the original F-oracle's finite-dimensional mixed-Gaussian limit from covariance convergence in probability. |
| `ResidualProcesses/LimitRegularity.lean` | Transfers eventual finite-modulus bounds to the candidate by Portmanteau, extends them to countably many coordinates, and proves almost-sure uniform continuity by Borel–Cantelli. Applies to mixed laws without assuming that a Gaussian mixture is sub-Gaussian. |
| `ResidualProcesses/ContinuousLimitConstruction.lean` | Combines consistent finite laws, countable extension and derived uniform continuity to construct a measurable continuous candidate on a compact completion. Identifies its dense-coordinate finite laws. Includes arbitrary measurable random covariance kernels. |
| `ResidualProcesses/DenseFunctionalLimits.lean` | Derives finite convergence for selected dense indices and finite nets from those indices. Proves the full bounded-continuous outer weak limit from dense finite convergence and full-index equicontinuity. |
| `ResidualProcesses/ConstructedFunctionalLimits.lean` | Constructs a measurable tight functional limit from finite laws and equicontinuity on an index set represented densely in a compact metric space. No candidate process is assumed. |
| `ResidualProcesses/FunctionalFiniteLaws.lean` | Proves continuity of finite evaluation on the supremum-norm space. Derives ordinary finite-dimensional convergence from an outer functional limit and identifies the candidate's finite laws by uniqueness. |
| `ResidualProcesses/PrecompactFunctionalLimits.lean` | Constructs the compact completion and dense sequence of a totally bounded semimetric index space. Assembles the general finite-law/equicontinuity criterion with a measurable tight uniformly continuous limit and all finite laws identified. |
| `ResidualProcesses/MixedFunctionalLimits.lean` | Constructs the full mixed-Gaussian functional limit from finite covariance convergence in probability, exact finite Gaussian mixture laws and equicontinuity. |
| `ResidualProcesses/LMMGlobalOracle.lean` | Assembles the original O_S indicator oracle's full functional limit under conditional mixed-model sampling, O2 and global O3. Derives finite Gaussian mixture laws, equicontinuity, a measurable tight candidate, path regularity and all finite laws. |
| `ResidualProcesses/LMMGlobalWhitened.lean` | Assembles the corresponding full global-O3 theorem for the original F-whitened indicator oracle, deriving its finite laws and stochastic modulus from the conditional model. |
| `ResidualProcesses/FunctionalReindexing.lean` | Transfers full outer weak convergence, candidate measurability and tightness through a fixed index map. Proves that a surjective index map preserves the supremum metric, allowing an index copy carrying the comparison semimetric. |
| `ResidualProcesses/LocalizedGeometry.lean` | Combines a countable family of totally bounded comparison geometries by pulling back a compatible metric on the compact product of their completions. Derives a constructed tight functional limit when the equicontinuity geometry depends on the tolerated error probability. |
| `ResidualProcesses/LocalizedEquicontinuity.lean` | Proves the O3-L outer-probability comparison, retaining exceptional-event, covariance-error and Gaussian-modulus probabilities separately. A vanishing sequence of exceptional-event tolerances yields the localized equicontinuity criterion. |
| `ResidualProcesses/LMMLocalizedOracle.lean` | Assembles the original O_S indicator oracle's full functional limit under conditional mixed-model sampling, O2 and localized O3-L. Constructs and identifies the measurable tight mixed-Gaussian limit. |
| `ResidualProcesses/LMMLocalizedWhitened.lean` | Assembles the corresponding localized O3-L functional theorem for the original F-whitened indicator oracle. |
| `ResidualProcesses/PrimaryCorrection.lean` | Defines the fixed-effect correction in the full bounded-path space. Proves its continuity, its norm bound and the uniform deterministic error bound for the primary expansion. |
| `ResidualProcesses/StochasticBounds.lean` | Derives norm stochastic boundedness from weak convergence by Portmanteau and from stationary measurable laws by vanishing tails. Proves outer-probability rules for sums, products and bilinear transformations, without moment or independence assumptions. |
| `ResidualProcesses/PrimaryExpansion.lean` | Proves the uniform primary expansion from E1--E4 and maps E2's joint finite-dimensional limits through the correction. The score bound is derived from weak convergence and the coefficient bound from its measurable finite norm. |
| `ResidualProcesses/CompactPathApproximation.lean` | Constructs finite-coordinate approximations uniformly on compact subsets of the full bounded-path space, then in probability under tight laws. Handles coefficient vectors simultaneously and constructs common finite refinements, proving their error bounds. |
| `ResidualProcesses/TightFiniteLimits.lean` | Proves full bounded-continuous outer weak convergence from finite-dimensional limits and arbitrary deterministic finite approximation to a measurable tight candidate. Common refinements supply one approximation for source and candidate. |
| `ResidualProcesses/PrimaryApproximation.lean` | Shows that finite approximation persists under uniform replacement and subtraction. Derives finite approximation of a tight coefficient path multiplied by a stochastically bounded score, with arbitrary dependence. |
| `ResidualProcesses/OuterApproximation.lean` | Derives finite approximation of the original processes from their full outer weak limit and candidate tightness using bounded continuous cutoff tests. No source-path measurability or common comparison metric is assumed. |
| `ResidualProcesses/TightTransformations.lean` | Derives separable almost-sure ranges from tight marginal laws. Proves measurability up to a null modification and tightness of continuous joint transformations, and constructs the corrected limit's measurable tight version. |
| `ResidualProcesses/PrimaryFunctionalLimit.lean` | Assembles the full general estimated-primary transfer theorem from the oracle limit, E1--E4, and the exact plug-in identity. Gives the uniform expansion and a measurable tight limit equal almost surely as a whole path to G minus A-transpose T. E2 is not strengthened to joint functional convergence. |
| `ResidualProcesses/PrimaryMatrixExpansion.lean` | Proves the exact plug-in decomposition and the sigma-times-n coefficient normalization directly for finite matrices. Applies to arbitrary weights, including indicators and smooth weights, and does not assume regularity of the fitted covariance. |
| `ResidualProcesses/ProjectionGeometry.lean` | Derives column-space decompositions and projection identities. Sequential removal of random-effect and projected fixed-effect columns equals projection off the combined design, and the two alternative projections agree on fitted residuals. |
| `ResidualProcesses/GeneralPenrose.lean` | Constructs the Moore–Penrose inverse of every finite real matrix by spectral inversion of its Gram matrix. Proves all four defining equations and uniqueness, the Gram residual formula, and the paper's augmented-design formula for P1. No rank assumption or pseudoinverse identities are postulated. |
| `ResidualProcesses/GLSProjections.lean` | Derives information-matrix invertibility and both alternative projection identities from full-rank GLS with known mixed-model covariance. Proves the standardized Gaussian residual law and independence from the fitted coefficient and all orderings jointly. |
| `ResidualProcesses/GLSCovariance.lean` | Derives the original projected GLS residual's cross-covariance with the fitted ordering and evaluates the paper's nonzero three-observation counterexample from the actual matrices. |
| `ResidualProcesses/GLSConditionalLaw.lean` | Identifies the fitted summaries and both Moore–Penrose residual transformations with actual GLS quantities. Proves their product law and the exact constant conditional projected-normal mark kernel for fixed design. |
| `ResidualProcesses/RandomGLS.lean` | Proves measurability of the random-design GLS maps and constructs the conditional projected-normal kernel given design and fitted summaries. Transfers it through the actual conditional distribution to the original sampling space, allowing combined-design rank changes. |
| `ResidualProcesses/CDFGeometry.lean` | Proves the exact quantile covering bound for arbitrary positive constants and exponents, with atoms and unattained endpoints allowed. Constructs the cdf comparison semimetric for exponents at most two and proves total boundedness. |
| `ResidualProcesses/RightContinuousSuprema.lean` | Constructs ordered rational pairs approaching arbitrary ordered real pairs from the right. Proves the rational-pair supremum identity and measurability, including uniform errors between two random cdfs. |
| `ResidualProcesses/OrderingDomination.lean` | Constructs the observed-cdf excess, proves its measurability and pointwise increment comparison, and derives its convergence from uniform cdf convergence and almost-sure domination of the random limit. Gives O3-F to O3 and the deterministic-limit special case. |
| `ResidualProcesses/OrderingLocalization.lean` | Proves global-to-local domination, the compact-environment criterion, and both pointwise and almost-sure versions of the uniform-kernel route with error exactly four times the kernel error. |
| `ResidualProcesses/ContinuousCDFLaw.lean` | Extends a continuous cdf to the compactified real line, replaces exceptional paths on a measurable null set, and derives a measurable tight law in the uniform norm from measurable coordinates and almost-sure continuity. |
| `ResidualProcesses/CompactFamilyGeometry.lean` | Constructs the square-root increment semimetric of any compact family of bounded paths. Proves its triangle inequality and total boundedness using finite-coordinate approximation of compact sets. |
| `ResidualProcesses/ShrinkingProbabilityBounds.lean` | Derives positive decreasing deterministic thresholds tending to zero whose error-exceedance probabilities vanish, directly from convergence in probability without a rate or moment bound. |
| `ResidualProcesses/CDFCompactDistance.lean` | Proves that distance from a current cdf to a compact continuous-function family is measurable from cdf coordinates alone. Compactness supplies an attained minimum and the required increment bound. No measurability of the empirical cdf as an l-infinity-valued random element is assumed. |
| `ResidualProcesses/ContinuousCDFLocalization.lean` | Assembles O1 plus almost-sure continuity of a random cdf limit into O3-L, constructing its tight law, observed-data events, vanishing deterministic errors and totally bounded geometry without a density envelope. |
| `ResidualProcesses/ConditionalEventBounds.lean` | Integrates a measurable conditional event bound on the original sampling space through the disintegration kernel of the actual joint law. |
| `ResidualProcesses/ContinuousModulus.lean` | Reduces strict canonical-modulus events of continuous finite-sample paths to rational threshold pairs, giving measurable real-indexed events and the dyadic chaining bound without a finite-pattern hypothesis. |
| `ResidualProcesses/StrictEquicontinuity.lean` | Proves the deterministic comparison with a strict canonical radius, so that continuous smooth paths can use rational-pair measurability with the indicator chaining constants. |
| `ResidualProcesses/SmoothWeights.lean` | Continuous monotone smoothing weights, their averaged cdf, normalized coefficient vectors and the universal covariance modulus. |
| `ResidualProcesses/SmoothSplice.lean` | Gluing two functions at a point preserves the derivative when values and derivatives agree; used for the joins of the paper's smoothing function. |
| `ResidualProcesses/QuinticSmoothing.lean` | The paper's concrete quintic smoothing function is twice continuously differentiable, monotone and `[0,1]`-valued with the required limits, hence an instance of `SmoothWeights.Weight`. |
| `ResidualProcesses/SmoothMatrices.lean` | The smooth process and covariance as the paper's finite matrix expressions; measurability, bounded paths and the projected Gaussian modulus. |
| `ResidualProcesses/SmoothOriginalModulus.lean` | The smooth Gaussian modulus for the original BLUP ordering and marks under arbitrary measurable random designs and rank changes. |
| `ResidualProcesses/SmoothWhitening.lean` | The smooth `F` process from the actual whitened residual: canonical metric, Gaussian modulus and original-space probability bound. |
| `ResidualProcesses/SmoothCDFRegularity.lean` | (O1) for finite λ gives almost-sure continuity of the random limiting cdf and hence (O3-L) for fixed continuous weights (`prop:O3-sufficient` part (d)). |
| `ResidualProcesses/SmoothGlobalOracle.lean`, `SmoothGlobalWhitened.lean`, `SmoothLocalizedOracle.lean`, `SmoothLocalizedWhitened.lean` | Theorem `thm:oracle` (smooth weights, finite λ) for `O_S` and `F` under (O2) and (O3) or (O3-L) for finite λ, with the constructed measurable tight mixed-Gaussian limit. |
| `ResidualProcesses/CorollaryFO.lean` | Corollary `cor:FO`: `K^F(s,t) = F^F(s∧t)`, the common projection `Q` for every `O_S`, the whitening identity and the moduli, with no group-count condition. |
| `ResidualProcesses/CovarianceLimitPSD.lean` | A limit in probability of positive semidefinite matrices is almost surely positive semidefinite; so (O2) alone gives the positive semidefiniteness of the limiting kernel. |
| `ResidualProcesses/OrderingSubMeasurability.lean` | Proposition `prop:O3-sufficient` parts (a), (b), (c) and (e) (the former ordering propositions) with errors and events measurable for the ordering/design σ-algebra, as in (O3) and (O3-L). |
| `ResidualProcesses/LimitIdentification.lean` | A measurable tight element whose finite laws are limits of the oracle process has the oracle limit's Borel law and inherits its uniformly continuous paths. |
| `ResidualProcesses/LimitReplacement.lean` | Outer weak limits among measurable tight elements are determined by finite-dimensional laws; centered Gaussian finite laws are fixed by the covariance. |
| `ResidualProcesses/EstimatedProcesses.lean` | Theorem `thm:estimated` for `O_S` and `F` under (O3) and (O3-L), assembled from the model, (O2), (O3) and (E1)–(E4), with the exact plug-in identity for the actual feasible process. |
| `ResidualProcesses/EstimatedSmooth.lean` | Theorem `thm:estimated` (smooth weights, finite λ) for the smooth processes. |
| `ResidualProcesses/SecondaryTransfer.lean` | The abstract conditional secondary transfer: the three-bracket bounded-Lipschitz decomposition and its limit. |
| `ResidualProcesses/SecondaryProcesses.lean` | The pseudo-outcome, GLS re-estimation, the exact identity `Ŵ# = W# − Âᵀ√n(β̂#−β̂)` and the conditional Gaussian modulus of the leading process. |
| `ResidualProcesses/SecondaryIndicator.lean` | Theorem `thm:secondary` for `O_S` and `F`. |
| `ResidualProcesses/SecondarySmooth.lean` | Theorem `thm:secondary` (smooth weights, finite λ) for `O_S` and `F`. |
| `ResidualProcesses/PairedLikelihood.lean` | Proposition `prop:paired-estimates`: the explicit ML and REML estimates are global maximizers of the actual Gaussian and restricted likelihoods over `0 < w ≤ v`. |
| `ResidualProcesses/PairedModel.lean` | (M1)–(M2) for the paired example, including the Gaussian law of the fixed-effect residual from the primitive array. |
| `ResidualProcesses/PairedOracleConditions.lean` | Lemma `lem:paired-oracle`: (O1)–(O3) with the stated deterministic limits and the Brownian representation of the oracle limit. |
| `ResidualProcesses/PairedRemainders.lean` | (E3) and (E4) for the original matrix plug-in remainders under actual ML/REML. |
| `ResidualProcesses/PairedExample.lean` | (E1), (E2) and (S1) for the paired example in the paper's form; the first likelihood branch holds with probability tending to one; `S_M, S_D > 0` almost surely. |
| `ResidualProcesses/PairedExampleLimits.lean` | The conclusions of `thm:paired-example` with one explicit limit `ℍ`: primary limit, conditional secondary limit, covariance and positive diagonal. |
| `ResidualProcesses/EnvelopeDominators.lean` | Remark `rem:O3-envelopes`: a density envelope, a finite mixture, a family with an integrable envelope, and a bounded location shift each give the dominator of `prop:O3-sufficient` part (a). |
| `ResidualProcesses/JumpNonTightness.lean` | Remark `rem:O3-necessity`: step paths with distinct jump points are `|z|` apart in `ℓ∞`, a compact set contains finitely many jump locations at a fixed amplitude, and the jump process `Z 1{t ≥ b}` with nonatomic `b` gives outer probability zero to every compact set. |
| `ResidualProcesses/ProjectionRemarks.lean` | Proposition `prop:O3-sufficient` part (f) (formerly `rem:O3-projection`) and Remark `rem:projection-power`: `ρ_n² = n⁻¹‖Q(a_t−a_s)‖²`, the decomposition route to (O3), `W^O ≡ 0` for group-constant orderings, `Q r = Q ε`, and `H_S Q = 0`. |
| `ResidualProcesses/PairedGeneralDefs.lean` | The paired example written in the notation of the general theorems: rows enumerated by `Fin (2m)`, deterministic design space `Unit`, `Λ = D₁ I`, `σ = √(2w)`, and a threshold index copy of `ℝ` carrying the cdf semimetric of (O3). |
| `ResidualProcesses/PairedGeneralModel.lean` | The paired model in the general theorems' form: `Q = residualMatrix G` via Moore–Penrose uniqueness, `V = (2w)⁻¹ Σ`, the BLUP predictor, the conditional law `hmodel` for a deterministic design, (O2) as matrix convergence in probability, and (O3) on the cdf-semimetric index. |
| `ResidualProcesses/PairedGeneralPaths.lean` | The paired paths in the general form: `Ŵ`, `R_ord`, `R_cov`, `A_n` identified with the paired matrix expressions; (E1)–(E4) and the joint finite-dimensional limit in exactly the shapes of `estimated_projected_indicator`. |
| `ResidualProcesses/PairedGeneralEstimated.lean` | `thm:estimated` applied literally to the paired example: a single application of the general theorem with every hypothesis discharged. |
| `ResidualProcesses/PairedGeneralSecondary.lean` | `thm:secondary` applied literally to the paired example: (S0)–(S4) for the actual re-estimated GLS score under `N(0, I_{2m})` multipliers (law transfer by the Gram identity), and the general theorem applied. |
| `ResidualProcesses/TextFacts.lean` | Running-text facts of Sections 2–4: right-continuity of indicator paths, (O2) matrix/entry equivalence, band confinement of indicator disagreements, the scale-only form of (E4) for `O_S`, `QX = 0` sufficiency, and the Lipschitz constant `15λ/8` of the quintic weight. |
| `ResidualProcesses/SmoothInstances.lean` | The smooth ordering propositions instantiated for the smooth `O_S` and `F` semimetrics, the reduction of the smooth definitions to the indicator ones at `σ_∞ = 1{x ≤ 0}`, and the multi-level BLUP identity `H_S r = Σ_{l∈S} G_l Λ_l G_lᵀ V⁻¹ r`. |
| `ResidualProcesses/SecondarySufficient.lean` | Sufficient conditions of Section 4.4: (S4) domination (indicator and finite-λ weights) from the fitted excess, the exact GLS score expansion with its Chebyshev bound and conditional tightness from a bounded trace, and a.s. uniformly continuous limit coefficient paths from a Lipschitz-type modulus. |
| `ResidualProcesses/MeasureCramerVonMises.lean` | CvM primary and conditional limits for arbitrary fitted probability measures, using a continuous upper-integral extension on bounded paths. |
| `ResidualProcesses/CDFCvMLimits.lean` | Exact CDF-to-CvM connections, the smooth Stieltjes and empirical measures, actual primary/conditional specializations, and threshold measurability of indicator and smooth paths. |
| `ResidualProcesses/AlternativeConcentration.lean` | The corrected (P2) criterion with the pseudo-true scale retained, derived from centered conditional vector noise and its transformed covariance; no additional moment bound on the random covariance norm. |
| `ResidualProcesses/QuinticBump.lean` | Second-derivative bound and Taylor expansion of the quintic weight; its derivative is a unimodal bump, written as the difference of two monotone weight functions (`lowWeight`, `highWeight`). |
| `ResidualProcesses/WeightedSupremum.lean` | Uniform-in-threshold tail bounds for Gaussian processes with contracted marks: weighted smooth processes, indicator processes, the coordinate maximum, and a Markov bound for weighted absolute sums. |
| `ResidualProcesses/OrderingReplacementSmooth.lean` | Theorem `thm:ordering-smooth`: (E3) for smooth weights under the perturbation expansion (V1), independence of the directions from the marks (V2) and the normalized design (V3); Taylor expansion, bump decomposition, weighted supremum tails and the product-law transfer of conditional tail bounds. |
| `ResidualProcesses/OrderingReplacementIndicator.lean` | Theorem `thm:ordering-indicator`: (E3) for indicator weights and the `F` process with a linear fixed-effect estimator under the band condition (D); projection split of the standard normal vector, finite-pattern chaining on the flipped indicators, integration over the row-space component. |
| `ResidualProcesses/CovarianceReplacement.lean` | Theorem `thm:covariance-replacement`: (E4) for `O_S` from scale consistency and the bounded fitted process at the true scale, and for `F` from the whitening expansion in the trace-free form that survives crossed designs (Lipschitz weights; indicator weights under (D_{1/2}) with the Gaussian coordinate maximum). |
| `ResidualProcesses/RandomInterceptInstance.lean` | The random-intercept instance of `prop:ml-reml`: closed forms of `V⁻¹`, `H = C V⁻¹` and `V^{-1/2}` as block matrices, the orthogonality `P V Hᵀ = P V (∂_c H)ᵀ = 0`, scalar Taylor bounds for the block coefficients, operator bounds, the exact fitted-value perturbation identity (V1) with its remainder bound, and the whitening expansion with an explicit remainder constant. |
| `ResidualProcesses/RandomInterceptVerification.lean` | The random-intercept instance of `prop:ml-reml` assembled: (E3) for the `O` process with smooth weights and, through the exact affine representation of the BLUP perturbation, with indicator weights, and (E4) for the `F` process with smooth weights, all from root-`n` rates of the fixed-effect, scale and variance-ratio estimates, by instantiating the general verification theorems with the block-matrix algebra. |
| `ResidualProcesses/HalfspacePatterns.lean` | Homogeneous halfspaces on points of `ℝ^m` shatter no `m+1` points; with Pajor's inequality and the Sauer–Shelah lemma from Mathlib, the indicator pattern pairs of an affine `(D+1)`-parameter family number at most `(2n+1)^{D+2}`. |
| `ResidualProcesses/OrderingReplacementAffine.lean` | Theorem `thm:ordering-affine`: (E3) for indicator weights when the fitted-value perturbation is affine in a finite-dimensional parameter that may depend on the marks; union bound over the pattern set with vanishing conditional variances, rational reduction, independence transfer. |
| `ResidualProcesses/OrderingReplacementRemainder.lean` | Corollary `cor:ordering-remainder`: the affine indicator theorem survives a remainder of sup-norm order `ρ_n` when the estimated fitted values are not concentrated at that scale (D*_ρ); thin band around the estimated values, Gaussian coordinate maximum. |
| `ResidualProcesses/BalancedCrossedInstance.lean` | Balanced two-way crossed random intercepts (eq. crossed-formulas): the commutative idempotent algebra of the factor-mean projections, `V⁻¹`, `H = C V⁻¹`, `V^{-1/2}`, orthogonality to the residual projection, the exact affine representation (B), and the assembled (E3) for the `O` process with indicator and smooth weights. |
| `ResidualProcesses/PairedTextFacts.lean` | Running-text facts of the paired example: relabeling for `β < 0`, unboundedness of the likelihood when `S_D = 0`, the pooled-branch gap, the explicit dyadic display, PSD of the Brownian kernel by the indicator integral, and the modulus of `H`. |

`Paired.lean` additionally checks the exact affine indicator-threshold identity,
the interval-product and empirical-cdf kernel identities, the numerical
uniform-error bounds for fitted indicator means and kernels, and the
fixed-effect centering correction. The `ExampleLimits.lean` limit
theorems use the strong-law consistency results for the **actual constrained
ML/REML formulas**. They do not assume threshold or kernel convergence.

The iid normal inputs above are data-distribution assumptions, not assumptions
that an estimator is consistent or that a process converges. In particular,
`gaussian_ml_consistency`, `gaussian_reml_consistency`,
`paired_ml_covariance_consistency`, `paired_reml_covariance_consistency`, and
`gaussian_uniform_empirical_cdf` do not assume their conclusions as inputs.

## What is not formalized

`PROOF_MAP.md` records the proved declarations associated with each
numbered result and `STATEMENT_CHANGES.md` records their hypotheses and
representations. The build and axiom audit certify those Lean declarations;
the label/name check alone does not certify the prose-to-Lean translation.
The CvM connections and the (P2) variance criterion identified in the
September 28 review have now been repaired and explicitly connected.

`NOTES.md` retains the unformalized items: the VC-class route to (E3),
literature-based finite-group arguments, and the fully assembled oracle
theorem for the P₁-modified statistic. The quoted entropy-integral argument
is replaced by the proved dyadic chaining argument. No placeholder axiom
is used.

## Relation to the revised manuscript

The manuscript retains the proof in `paper.tex` and does not use `paper2.tex`.
It specifies ordinary constrained ML or REML with GLS fixed effects. Its general
estimation conditions are explicitly transfer-theorem verification obligations;
its paired indicator example derives them in a concrete sampling regime.
Jiang (2017), Sections 2.1--2.2, supplies context on design-dependent rates
and the distinction between likelihood-equation roots and global maximizers.
The paired example's rates are proved directly from its actual global
likelihood formulas; no result from the book is introduced as an axiom.

The example uses independent groups of size two, positive error and random-intercept
variances, and a nonzero within-pair fixed effect. Its written feasible limit is
one half of a difference of Brownian-bridge evaluations. The centering correction
is essential: the limiting covariance is `(p(s,t) - H(s)H(t))/4`, not `p(s,t)/4`.

## Implemented statistics (2026-10-05 extension)

The source now also treats the fitted-value-grid statistics in
`sec:implemented-statistics`. `TiedIndicatorStatistics.lean` proves complete
indicator tie blocks, empirical multiplicities and the singleton-window guard
for a finite smoothing prefix shortcut. `SampledKolmogorovSmirnov.lean` proves
sampled-grid/support approximation and primary, conditional and p-value limits.
`ImplementedCvM.lean` proves the raw empirical integral identity, stored-RSS rank
normalization, and scalar calibration under either raw-CDF geometry or the
explicit ordinary-distance integration premise. Nine further finite identities
specify duplicate-only row evaluation and zero paths under cellwise mark
orthogonality. Together these 90 theorem declarations
are included in `check.sh` and the axiom audit. See PROOF_MAP.md and
STATEMENT_CHANGES.md entries 22--23 for exact assumptions and scope.

The optional spherical finite-grid benchmark now has its original-sample
conditional and unconditional conservative-rank assembly in `SphericalCalibration`,
including ties and the actual fitted O Gaussian-reference normalization.
These declarations passed the full project and environment audits.

The proofs use exact real arithmetic. They do not certify Julia execution,
roundoff, or unchanged historical exports. This archived extension preceded the current scale and relative-scale work;
the revised scope and outstanding obligations are stated at the top of this file.

## This copy (paper 1, 23 October 2026)

The project of the exact paper: the transitive import closure of the modules behind its statements (401 modules, about 84,000 lines; `pruning/closure1.py` and `pruning/prune.py`), plus `OPExchangeability.lean` and `OPExactCalibration.lean` for the permutation calibration. `python3 audit.py` passes for 3741 theorems; the proof map names 1988 of them and covers all 32 theorem-like labels of `../main.tex` and `../sections/*.tex`. `.lake` is a symbolic link to the build cache of the original project.

## Fresh audit, 30 October 2026

The complete check passed for this paper: 3741 named theorems, 1988 mapped theorem references, 20 current manuscript/SI labels, and 7248 compiled project declarations. See `../validation/lean-20261030.txt` for commands, pinned versions, source/log hashes and the shared-cache rerun. These counts describe the formal library, not a percentage of manuscript claims.
