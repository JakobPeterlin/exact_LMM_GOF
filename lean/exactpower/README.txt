Exact-power extension of the paper's Lean project (15 November 2026)
====================================================================

Formal counterparts of statements of the paper that previously had written
proofs only: main-text Theorem 8 (thm:consistency-main) with its supplement
proof (lem:exact-secondary-moment, thm:exact-power, cor:exact-consistency),
the root-CvM variant of the working-Gaussian consistency theorem thm:power,
and Corollary 5 (cor:joint-main).  First version 15 November 2026 (seven
modules); second round the same evening: the countable and whole-line
supremum case, the grid statistic K_n, the no-ties lower bound of
Corollary 5 and the fixed-B Monte Carlo root-CvM statement (module
EPKolmogorov and additions to EPSupTransfer, EPJoint and EPRootCvm), and
further claims of the paper that had written proofs only: the numerical
example after Proposition 3 (EPJoint), the exact second moment of a
root-mean-square statistic (EPAssembly), the minimum-p rule and the ML/REML
variance condition of Theorem 8, the Lipschitz constant 15 lambda/8 of the
quintic weight with the sufficient condition for (P1-G) and its transfer
along (P3) (EPKolmogorov), the characterisation of mean independence
through lower half-lines, also conditionally on the design (module
EPMeanIndependence), and the Exp(1) illustration of the O_p form of
conditional tightness (module EPTightness).  Audit of the assumed
hypotheses, 16 November 2026: module EPAudit and the section "Audit of
assumed hypotheses (16 November 2026)" at the end of this file.

Check (about one minute):

  python3 lean/exactpower/check_proofs.py --paper-lean <built Lean project>

run from the paper folder.  --paper-lean names a Lean project with the pinned
toolchain (leanprover/lean4:v4.35.0-rc2), a built Mathlib at the revision
pinned in ../lake-manifest.json and built base modules ResidualProcesses.*;
by default it is ../ (this paper's lean/ folder, which needs a build cache).
The script (1) checks that the modules of lean/ are exactly the listed
ones and contain no sorry, admit or axiom declaration; (2) checks that the
transitive closure of the imported base modules ResidualProcesses.* has
byte-identical sources in this paper's lean/ResidualProcesses and in the
--paper-lean project (234 modules); (3) compiles the modules in
dependency order into a temporary directory; (4) prints the axioms of every
named declaration and fails unless only propext, Classical.choice and
Quot.sound occur.  The result of the latest run is in VALIDATION.txt and
../../validation/lean-exactpower-20261116-audit.txt (earlier runs:
../../validation/lean-exactpower-20261115-round2.txt, ten modules, and
../../validation/lean-exactpower-20261115.txt, seven modules).

All declarations are in namespace EP.  Module, main theorems, manuscript
statement:

EPPower (imports base Consistency, ScaleRankLaw, ProjectedLikelihood)
  thm:exact-power and the deterministic parts of thm:consistency-main.
  A statistic is a seminorm T on mark vectors (the path map m -> w_m is
  linear); primary T(c + z0), secondary T(c + z_b), offset T(c),
  Delta = T(c + z0) - T(c) > 0 (the case Delta = 0 is vacuous in the paper).
  - gap_le_of_reach: triangle inequality step of (i).
  - single_reach_le, reach_union_le, exact_power_i: (i), Markov's inequality
    from a second-moment bound E T(z_b)^2 <= M (lintegral form, hypothesis
    hM; M = C_T d^2 is Lemma lem:exact-secondary-moment) and the union bound
    over the B draws, for the Monte Carlo p-value Consistency.mcPValue.
  - radius_sq_le (d^2 <= n/r when sigma^2 >= ||Ry||^2/n), profiled_variance_ge
    (the profiled ML/REML variance nu^-1 (y - X beta)' V^-1 (y - X beta),
    V = I + Z G Z', any beta, 0 < nu <= n, is at least ||Ry||^2/n, from the
    likelihood split ProjectedLikelihood.residual_quadratic_decomposition),
    rate_le, exact_power_ii: (ii), P(p > 1/(B+1)) <= B C/(r tau^2).
  - eq_of_rank_le_one, minp_rank_le, minp_pvalue_le, exact_power_iii: (iii),
    the counting argument for the symmetric minimum-p rule ScaleRankLaw.pvalue.
  - consistency_of_rate (r tau^2 -> infinity in probability gives a
    conditional probability of {p > 1/(B+1)} tending to zero in
    probability, the general condition of Theorem 8), consistency_of_bound
    (the case r -> infinity and tau >= delta with probability tending to
    one), unconditional_bound (the B C_T/(r delta^2) + P(tau < delta)
    form), exact_consistency_ks: cor:exact-consistency (a) for the KS
    statistic, through Consistency.primary_statistic_diverges; case (c) for
    F_E is consistency_of_bound with the offset condition as hypothesis.

EPRootCvm (imports EPPower, base FittedGridConsistency)
  Root-CvM variant of thm:power and cor:exact-consistency (b).  The root
  statistic of a bounded path W is eLpNorm W 2 mu = ||W||_{L^2(mu)} for a
  data-dependent probability measure mu on thresholds.
  - rootCvm_le_ks: ||W||_{L^2(mu)} <= sup |W| for a measurable path.
  - rootCvm_sub_le, rootCvm_primary_diverges: under P{||m||_{L^2(mu)} >= sqrt c}
    -> 1 (equivalently P{int m^2 dmu >= c} -> 1), sup |n^-1/2 W* - m| -> 0 in
    probability and (P3), the primary root statistic is at least
    (sqrt c - eta) sqrt n with probability tending to one (Minkowski).
  - pvalue_of_diverge, rootCvm_consistency: the conditional p-value of the
    root-CvM test with the working-Gaussian secondary paths tends to zero in
    probability, the conditional tightness being transferred from the KS
    statistic (the conclusion of Consistency.secondary_statistic_tight).
  - rootCvm_mc_rejects: the Monte Carlo p-value with fixed B, at any level
    alpha with alpha(B+1) >= 1: the conditional probability of {p > alpha}
    tends to zero in probability (so P(p <= alpha) -> 1), through
    Consistency.mc_pvalue_rejects.
  - exact_consistency_rootCvm: cor:exact-consistency (b), any 0 < delta < sqrt c.
  Paths are assumed measurable in the threshold (hypotheses hWm, hmm, hsm).

EPMoment (imports base SphericalDiagnosticDraw)
  lem:exact-secondary-moment: second-moment matrix and root-mean-square case.
  - integral_ratio: E(c_i c_j/||c||^2) = delta_ij/r for c standard Gaussian in
    R^r (invariance under coordinate sign changes and swaps); direction_moment:
    E((v'c)^2/||c||^2) = ||v||^2/r.
  - projected_moment: E (s'u)^2 = s'Rs/r for u = R xi/||R xi||, xi standard
    Gaussian in R^n, R = noiseProjection Z X, r = noiseDimension Z X =
    dim ran R (second-moment matrix R/r), through the orthonormal coordinates
    of ran R (GaussianSubspaces.coordinates_law).
  - secondary_point_moment, secondary_point_le: E w_z(t)^2 = d^2 n^-1 s_t'R s_t
    <= d^2 for weights in [0,1], z = a u, a = ||z0||, d^2 = a^2/r.
  - rms_moment_le: E T(w_z)^2 <= d^2 for T(w)^2 = int w^2 dmu, any probability
    measure mu and measurable weights t -> s_t (in the lintegral form of
    hypothesis hM of exact_power_i).

EPSup (imports EPMoment)
  Supremum case, Gaussian part.  The two textbook results cited by the
  written proof are definitions of propositions that enter as hypotheses:
  - SudakovFerniqueBM ("cited theorem, not formalised"): Sudakov-Fernique
    inequality (Adler and Taylor 2007, Section 2.2) for the processes
    k -> <v_k, xi> and k -> B(F_k), B standard Brownian motion, when
    ||v_k - v_l||^2 <= |F_k - F_l| and F_k in [0,1], together with
    E max_{[0,1]} B = sqrt(2/pi): E max_k <v_k, xi> <= sqrt(2/pi).
  - GaussianPoincare ("cited theorem, not formalised"): Gaussian Poincare
    inequality for 1-Lipschitz functions (Boucheron, Lugosi and Massart 2013,
    Theorem 3.20, extended from smooth to Lipschitz functions by
    approximation): Var f(xi) <= 1.
  Formal: memLp_of_lipschitz (Lipschitz functions of a standard Gaussian
  vector are square integrable), supStat_le_add (anchor: T(G) <= max G +
  max(-G)), supStat_lipschitz, supLin_lipschitz, sup_gaussian_moment
  (E T(G)^2 <= 1 + 8/pi under the two hypotheses), increment_le
  (n^-1 ||R(s_k - s_l)||^2 <= |F_k - F_l| for monotone weights in [0,1],
  F_k = n^-1 sum_i s_{k,i}, the step "as in the proof of lem:modulus").

EPSupTransfer (imports EPSup)
  Supremum case, transfer and assembly.
  - integral_norm_sq (E||c||^2 = r), integral_punctured, polar_moment
    (E ||c||^2 H(c/||c||) = r E H(c/||c||), from the independence of length
    and direction, GaussianPolar.gaussian_direction_radius_independent).
  - sup_transfer: E T(w_z)^2 = d^2 E T(G)^2, G(t) = n^-1/2 s_t' R xi.
  - sup_moment_comparable: E T(w_z)^2 <= (1 + 8/pi) d^2 under
    SudakovFerniqueBM and GaussianPoincare, for a finite threshold set with
    pairwise comparable weight vectors in [0,1]^n (s_k <= s_l or s_l <= s_k
    coordinatewise) and an anchor threshold k0 with s_k0 = 0; sup_moment is
    the case of a linearly ordered set with weights monotone in the
    threshold; point_abs_le and sup_moment_lintegral give the bound in the
    lintegral form of hypothesis hM of exact_power_i.

EPAssembly (imports EPPower, EPSupTransfer)
  Main-text Theorem 8 (thm:consistency-main) end to end, for the actual
  exact secondary draws z_b = ||z0|| R xi_b/||R xi_b|| with independent
  standard Gaussian xi_b (product measure over the B draws), any offset c
  (zero for an O-type process), any response y and any sigma > 0 with
  sigma^2 >= ||Ry||^2/n:
  - supSeminorm, power_bound_sup: the supremum statistic over a finite
    linearly ordered threshold set (weights in [0,1], monotone, anchor
    threshold), P(p > 1/(B+1)) <= B (1 + 8/pi)/(r tau^2), under
    SudakovFerniqueBM and GaussianPoincare.
  - sqrt_integral_add_le (Minkowski in L^2(mu) via Cauchy-Schwarz),
    rms_integrable, rmsSeminorm, power_bound_rms: the root-mean-square
    statistic for any probability measure mu on the thresholds and
    measurable weights in [0,1], P(p > 1/(B+1)) <= B/(r tau^2); no cited
    theorem enters.
  - rms_moment_eq, power_bound_rms_exact: the remark after thm:exact-power,
    E T(w_z)^2 = d^2 int n^-1 s_t'R s_t dmu(t) exactly (Fubini), and part (i)
    with this value in place of C_T d^2: P(p > 1/(B+1)) <= B M/Delta^2.

EPKolmogorov (imports EPAssembly, base SmoothInstances, QuinticSmoothing,
FittedGridConsistency)
  Supremum case for countable and whole-line threshold sets, and the grid
  statistic K_n.
  - SudakovFerniqueFinite: the cited hypothesis SudakovFerniqueBM for every
    finite (nonempty) index set ("cited theorem, not formalised").
  - pathVal, draw: n^-1/2 s'm and the exact draw z = a R xi/||R xi||.
  - sup_moment_finite: any finite threshold set with pairwise comparable
    weight vectors in [0,1]^n, no anchor threshold (the zero weight vector is
    adjoined; it is comparable with every such vector).
  - sup_moment_seq: a countable threshold set enumerated by a sequence
    (repetitions allowed): the finite maxima increase to the supremum and are
    bounded by a = ||z0||, so the bound passes to the limit (dominated
    convergence; the written proof says monotone convergence).
  - path_right_continuous, sup_real_eq_sup_rat, sup_real_eq_sup_seq: for
    weights sigma(u_i - t) with sigma nonincreasing, values in [0,1] and
    left-continuous, the path is right-continuous in t and its supremum over
    the real line equals its supremum over the rationals.
  - ks_moment: E T_KS(w_z)^2 <= (1 + 8/pi) d^2 for the whole-line statistic
    T_KS(w) = sup_{t in R} |w(t)|.
  - lintegral_sq_le, power_bound_of_moment: assembly of Theorem 8 for any
    seminorm statistic with measurable value at the draw and second moment
    at most C d^2.
  - ksSeminorm, power_bound_ks: main-text Theorem 8 for the whole-line KS
    statistic, P(p > 1/(B+1)) <= B (1 + 8/pi)/(r tau^2).
  - pvalue_gt_of_reach, power_bound_minp: the minimum-p sentence of Theorem 8
    for the actual draws: for the symmetric minimum-p rule over columns with
    their own seminorm statistics and offsets, all using the same draws,
    P(p_dd > J/(B+1)) is at most the power bound B C/(r tau^2) of any one
    column (exact_power_iii with power_bound_of_moment).
  - finiteSeminorm, power_bound_finite: the same for the supremum over any
    finite threshold set (no order, no anchor), in particular the grid
    statistic K_n (thresholds the fitted ordering values) at any scale.
  - indicator_left_continuous, indicator_antitone, indicator_bounds,
    weight_left_continuous, quintic_left_continuous: the indicator weight
    SmoothInstances.indicatorWeight and every continuous weight
    SmoothWeights.Weight, in particular the quintic weight
    QuinticSmoothing.weight lambda, satisfy the conditions of ks_moment.
  - exact_consistency_grid: cor:exact-consistency (a) for the grid statistic
    K_n under (P1)-(P3) and (P1-G), through
    FittedGridConsistency.primary_grid_statistic_diverges.
  - baseFirst_abs_le, quintic_hasDerivAt, quintic_deriv_formula,
    quintic_lipschitz, quintic_visibility: the quintic weight has derivative
    -30 lambda (lambda x)^2 (1 - lambda x)^2 on (0, 1/lambda), is Lipschitz
    with constant 15 lambda/8, and |sum_i {sigma(y_i - g) - sigma(y_i - t)}
    e_i| <= (15 lambda/8) |g - t| sum_i |e_i| (discussion of (P1-G) in the
    supplement; formerly a written calculation).
  - tendsto_mul_of_bounded, p1g_of_quintic: (P1-G) holds at a finite,
    possibly fitted, scale when lambda |g_n - t_n| -> 0 in probability and
    n^-1 sum_i |e_i| = O_p(1).
  - visibility_sub_le, p1g_transfer_of, p1g_transfer: given (P3), (P1-G) for
    the fitted path is equivalent to the same condition for W*.
  - profiled_sigma_ge: the ML/REML profiled variance
    nu^-1 (y - X beta)' V^-1 (y - X beta), 0 < nu <= n, satisfies the
    hypothesis sigma^2 >= ||Ry||^2/n of the power bounds (Theorem 8 for ML
    and REML fits).

EPJoint (imports base ExactConditionalCalibration, WeakRankCalibration)
  cor:joint-main.  jointStat, joint_calibration: for any finite family of
  columns, column c using the marks of process proc c (with its offset) and a
  measurable statistic stat c of the summaries and those marks, all columns
  of a row sharing one projected direction, the joint minimum-p rule has
  conditional size at most floor(alpha(B+1))/(B+1), and the actual column
  vector has the reference kernel as conditional law; an instance of
  ExactConditionalCalibration.exact_conditional_calibration_general.
  - iid_minp_lower: for B + 1 independent rows with a common law whose
    column statistics are almost surely pairwise distinct, P(p <= alpha) >=
    max{0, floor(alpha(B+1)) + 1 - J}/(B+1) (an instance of
    WeakRankCalibration.minp_exchangeable), 0 <= alpha < 1.
  - joint_lower_bound, joint_lower_unconditional: the lower bound of
    prop:finite-rank-main with J the number of columns, conditionally on the
    summaries (reference kernel and implemented Gaussian draws) when the
    no-ties condition holds for those summaries, and unconditionally when it
    holds for almost every value of the summaries.
  - minp_example_B999: the numerical example after prop:finite-rank-main,
    with B = 999 and five columns the rejection probability at level 0.05
    lies in [0.046, 0.050] under the no-ties condition.

EPMeanIndependence (imports EPPower)
  Supplement, "Conditional moments and their scope": mean_independence_iff,
  for integrable U and measurable real T, E(U | T) = 0 almost surely if and
  only if E{U 1{T <= t}} = 0 for every t (setIntegral_preimage_zero: the two
  finite measures B -> E{U+ 1{T in B}} and B -> E{U- 1{T in B}} agree on
  lower half-lines, hence everywhere); mean_independence_cond_iff, the
  version conditional on the design: for a sub-sigma-algebra D,
  E(U | T, D) = 0 if and only if E{U 1{T <= t} | D} = 0 for every t
  (rectangles, rectangles_isPiSystem, rectangles_generate: the sets
  A n {T in B}, A in D, form a pi-system generating sigma(T) v D).

EPTightness (imports EPPower)
  Supplement, paragraph "The form of conditional tightness" after the proof
  of thm:power: exp_score_not_tight, for a score with conditional law
  N(0, V), V ~ Exp(1), 0 < eps < 1 and every R,
  P{P#(|T#| > R) > eps} > 0; from gaussian_Icc_le (P(|N(0,v)| <= R) <=
  2R/sqrt(2 pi v)) and gaussian_tail_gt (P(|N(0,v)| > R) > eps for all large
  v).

EPAudit (imports EPKolmogorov, EPJoint, base ExactConditionalCalibrationFO,
ExactConditionalCalibrationSingle, ConditionalDiagnosticAssembly)
  Audit of assumed hypotheses (16 November 2026), namespace EP.Audit:
  satisfiability of the cited hypotheses and of the hypothesis bundles of
  the main theorems in a degenerate but legitimate instance (one
  observation, no fixed or random-effect columns, so R = I and r = 1).
  - sudakovFerniqueBM_fin1, sudakovFerniqueFinite_fin1,
    gaussianPoincare_fin1: the cited hypotheses hold on R^1 (proved).
  - noiseDimension_Z0, noiseProjection_Z0_mulVec: r = 1 and R y = y.
  - power_bound_ks_hypotheses, power_bound_finite_hypotheses,
    power_bound_sup_hypotheses, power_bound_rms_hypotheses,
    calibration_hypotheses, representation_hypotheses, no_ties_gaussian,
    gaussian_columns_atomless, consistency_hypotheses: every hypothesis of
    the audited theorem holds in the instance; an `example` after each
    applies the theorem (power_bound_ks, power_bound_finite,
    power_bound_sup, power_bound_rms, exact_conditional_calibration_general,
    _fitted, _single, joint_calibration, general_conditional_representation,
    minp_pvalue_interval, minp_example_B999, exact_consistency_ks).

What remains written (not formal), and differences of statement:
  - the two cited theorems above (hypotheses SudakovFerniqueBM,
    SudakovFerniqueFinite and GaussianPoincare);
  - the countable supremum is formal for a threshold set enumerated by a
    sequence and the whole-line supremum for weights sigma(u_i - t) with a
    nonincreasing, left-continuous sigma with values in [0,1] (both weights
    of the paper); the conclusions concern the statistics as functions of the
    mark vector (seminorms), not the paths as random elements;
  - the no-ties condition of cor:joint-main is the almost sure pairwise
    distinctness of the B + 1 statistics in each column under the product of
    the reference laws (for the unconditional form, for almost every value
    of the summaries); 0 <= alpha < 1;
  - in the root-CvM variant the primary condition int m^2 dmu >= c is stated
    in the equivalent form ||m||_{L^2(mu)} >= sqrt c (eLpNorm), and the
    statistics are values in [0, infinity] (finite for measurable bounded
    paths, rootCvm_le_ks; rootCvm_mc_rejects uses their real values).
  - p1g_of_quintic states O_p(1) as "for every eta > 0 there is M > 0 with
    P{n^-1 sum_i |e_i| > M} <= eta eventually"; exp_score_not_tight states
    that P{P#(|T#| > R) > eps} is positive (no sample size enters, so it is
    constant by construction).

Audit of assumed hypotheses (16 November 2026)
==============================================

Why.  The check above verifies that the proofs compile without sorry and
with the three standard axioms; it cannot see whether a hypothesis can hold.
A cited theorem stated too strongly, or a bundle of hypotheses that cannot
hold together, makes a formal theorem vacuous.  Every assumed hypothesis was
therefore checked for faithfulness to its source and for satisfiability.

Scope.  The Prop-valued hypotheses (with the premises of implications inside
a conclusion) of the formal theorems that PROOF_MAP.md, the statement map
(../../tables/statement-map.tex) and ../../sections/si-lean.tex present as
counterparts of manuscript statements: 32 theorems of this extension
(ks_moment, sup_moment_seq, projected_moment, rms_moment_le, power_bound_ks,
power_bound_finite, power_bound_sup, power_bound_rms, power_bound_rms_exact,
power_bound_minp, exact_power_i, exact_power_ii, exact_power_iii,
consistency_of_rate, consistency_of_bound, unconditional_bound,
exact_consistency_ks, exact_consistency_grid, exact_consistency_rootCvm,
rootCvm_consistency, rootCvm_mc_rejects, joint_calibration,
joint_lower_bound, joint_lower_unconditional, minp_example_B999,
profiled_sigma_ge, quintic_lipschitz, p1g_of_quintic, p1g_transfer,
mean_independence_iff, mean_independence_cond_iff, exp_score_not_tight) and
the 27 base theorems that the statement map cites for Lemma 1 to Theorem 8
of the main text.  294 hypothesis occurrences in 59 theorems.  No base
theorem in this scope takes a structure, class or named Prop of assumptions,
and the base library contains no cited theorem stated as a hypothesis (its
Gaussian chaining is proved).

Classes: (a) cited classical theorem stated as a hypothesis; (b) property of
the data, model or algorithm that the manuscript also assumes (a printed
condition); (c) step that the manuscript proves in writing, assumed in the
formal statement; (d) definitional or technical input.
Counts: (a) 10 occurrences of 3 named hypotheses; (b) 119; (c) 21; (d) 144.

(a) Cited theorems: faithful and satisfiable.
  - SudakovFerniqueBM ι K (EPSup; hypothesis of sup_gaussian_moment,
    sup_moment_comparable, sup_moment, sup_moment_lintegral,
    power_bound_sup): for every v : K -> R^ι and F : K -> [0,1] with
    ||v_k - v_l||^2 <= |F_k - F_l|, E max_k <v_k, xi> <= sqrt(2/pi), xi
    standard Gaussian on R^ι, K finite and nonempty.
    Source: the Sudakov-Fernique inequality (Adler and Taylor 2007, Section
    2.2; Theorem 2.2.3 there to my recollection, number not checked against
    the book): for centred Gaussian vectors X, Y on a finite index set with
    E(X_k - X_l)^2 <= E(Y_k - Y_l)^2 for all k, l, E max X <= E max Y.  With
    X_k = <v_k, xi> (increment variance ||v_k - v_l||^2) and Y_k = B(F_k)
    for a standard Brownian motion (increment variance |F_k - F_l|),
    E max_k X_k <= E max_k B(F_k) <= E sup_[0,1] B = E|B(1)| = sqrt(2/pi)
    (reflection principle).  The index set is finite, so no separability or
    boundedness condition is missing; the maximum is Lipschitz, hence
    integrable (memLp_of_lipschitz, formal), so the Bochner integral is the
    expectation; sqrt(2/pi) is a universal constant.  Verdict: implied by
    the cited theorems; faithful.  Satisfiable: a true theorem for every
    finite ι, K; proved in Lean on R^1 for every K
    (Audit.sudakovFerniqueBM_fin1: the spread of the v_k is at most one, so
    E max_k v_k xi <= E|xi|/2 <= 1/2 <= sqrt(2/pi)).
  - SudakovFerniqueFinite ι (EPKolmogorov; hypothesis of sup_moment_finite,
    sup_moment_seq, ks_moment, power_bound_finite, power_bound_ks): the
    previous statement for every finite nonempty K : Type.  Same verdict;
    Audit.sudakovFerniqueFinite_fin1.
  - GaussianPoincare ι (EPSup; hypothesis of all the theorems above):
    Var f(xi) <= 1 for every 1-Lipschitz f : R^ι -> R.  Source: the Gaussian
    Poincare inequality (Boucheron, Lugosi and Massart 2013, Theorem 3.20 as
    cited; number not checked against the book), Var f(X) <= E||grad f(X)||^2
    for continuously differentiable f, extended to Lipschitz f by smoothing:
    f_e = f * phi_e is smooth with ||grad f_e|| <= 1 and |f_e - f| <= e E||Z||,
    so Var f_e(xi) -> Var f(xi).  A Lipschitz f is measurable and square
    integrable under the Gaussian law (formal), so Mathlib's variance is the
    variance; the constant 1 is universal.  Verdict: faithful.  Satisfiable:
    proved on R^1 (Audit.gaussianPoincare_fin1: Var f(xi) <= E(f(xi) - f(0))^2
    <= E xi^2 = 1).
  Neither statement has the defect of the hypothesis found unsatisfiable in
  the companion bundle on 15 November (no finitely-many-values shortcut, no
  free constant, no missing moment or separability condition).

(c) Assumed steps: all 21 are discharged by formal theorems; none is a
written-only gap.
  - hM (exact_power_i, exact_power_ii), hmom (power_bound_minp): the second
    moment bound C_T d^2 of lem:exact-secondary-moment, formal (rms_moment_le,
    sup_moment_finite, sup_moment_seq, ks_moment) and composed formally in
    power_bound_ks, power_bound_finite, power_bound_sup and power_bound_rms
    (through power_bound_of_moment).
  - hd (exact_power_ii): d^2 <= n/r, radius_sq_le, composed formally there.
  - hσy (power_bound_ks, _finite, _sup, _rms, power_bound_minp):
    sigma^2 >= ||R y||^2/n, profiled_sigma_ge for ML and REML; the bounds hold
    for every such sigma.
  - hbound (consistency_of_rate, consistency_of_bound, unconditional_bound,
    exact_consistency_ks, _grid, _rootCvm): the conditional rejection
    probability is at most K/(r tau^2), the power bounds above for each data
    set; the corollaries state it for an abstract function prej, and its
    identification with the conditional rejection probability of the exact
    test (r the residual dimension at sample size n, tau the primary
    statistic over sqrt n) is by instantiation, documented here, not
    mechanised.
  - htight (rootCvm_consistency, rootCvm_mc_rejects): conditional O_p
    tightness of the KS secondary statistic, the conclusion, in the same
    form, of Consistency.secondary_statistic_tight under (S0), (S1), (P0).
  - hA (exact_conditional_calibration_general, _single, joint_calibration,
    joint_lower_unconditional): A R = R for the diagnostic matrices, Lemma 1
    (GLSProjections.residual_fixes_combined and the other Lemma 1 rows); for
    the fitted A_F, A_O composed formally in
    ExactConditionalCalibrationFO.exact_conditional_calibration_fitted.

(b) Printed conditions (119), all satisfiable: r > 0 (hr, hR); r -> infinity,
r tau^2 -> infinity in probability, tau >= delta with probability tending to
one (hr, hρ, hτ); tau_n > 0 (hΔ; the bound is trivial otherwise); Gaussian
errors independent of the random effects (hε, hbε); full-rank X (hX),
positive semidefinite covariances (hG, hΛ, hGs), containment X = Z H (hX of
contained_O_marks, contained_O_secondary); (P1)-(P3) and (P1-G) (hP1, hP2,
hP3, hG; the sufficient conditions hgt, he); n -> infinity (hNt, hNlim);
exchangeability and the tie bound (hex, hg); atomless columns and the
no-ties condition (hatom, hties and the premises of joint_lower_bound,
joint_lower_unconditional and of the equality parts of
exact_conditional_calibration_single); distinct fitted values (hy); the
conditions of internal_O_blindness (hsplit, hTT', hT'T, hZW, hq, hv,
hlogdet, hquad, hcand, hδ, hfit, hselect, hselection and its
nondegeneracy premise; hselect, hselection are the measurable selection
recorded in si-lean.tex).

(d) Definitional or technical inputs (144): measurability (hm, hmeas, hsm,
hWm, hmm, hmb, hmε, hmξ, hs of a scale map, hmA, hmG, hstat, hT, hU, hD,
hτm, hw); weights (hσb, hanti, hleft, hs, hcomp, hmono, h0, hw01, ho);
positivity and ranges (hσ, ha, hn, hN, hc, hC, hK, hδ, hδc, hε, hα, hα0, hα1,
hk, hν, hνn, hlam, hε0, hε1, ht, hle1); definitions (hσ of profiled_sigma_ge,
hE, hspan of the contrast basis); the fresh simulation draws (hξ, hfresh).

Satisfiability of the hypothesis bundles (Lean: module EPAudit).
  - Theorem 8, lem:exact-secondary-moment, thm:exact-power (Lean): every
    hypothesis of power_bound_ks, including the two cited ones, holds for
    n = 1, no columns (R = I, r = 1), indicator weight, ordering values 0,
    y = 1, sigma = 1, offset 0 and any B (power_bound_ks_hypotheses); the
    same for power_bound_finite, power_bound_sup (two thresholds, anchor)
    and power_bound_rms (point mass threshold law).  ks_moment,
    sup_moment_seq, sup_moment_finite, projected_moment, rms_moment_le take
    subsets of these hypotheses; exact_power_ii (hence exact_power_i) is
    applied with all its hypotheses discharged inside power_bound_of_moment,
    and power_bound_minp with one column has the hypotheses of
    power_bound_of_moment, discharged as in power_bound_ks.
  - cor:exact-consistency (Lean for exact_consistency_ks): (P1)-(P3),
    r_m = m -> infinity and the bound hold for a one-point probability
    space, n = 1, the deterministic path of height 1 equal to its oracle
    version, c = 1/2 (consistency_hypotheses).  Written: exact_consistency_grid
    and primary_grid_statistic_diverges with the one-point grid (hG holds
    with equality), exact_consistency_rootCvm with the point mass threshold
    law, c = 1/4, delta = 1/4.
  - Root-CvM variant of thm:power (written): N_m = m + 1, W* = W^ =
    sqrt(N_m) times the path 1, mean path 1, point-mass threshold law,
    c = 1/4, secondary paths 0 (htight with R = 0), one-point probability
    space; every event in (P1)-(P3) and in htight is empty.
  - Theorem 4, Corollaries 5 and 6 (exact form) (Lean): the error law, the
    independence, A R = R and r > 0 hold for the Gaussian sample on R^1 with
    b = 0 and A = I (calibration_hypotheses); examples apply
    exact_conditional_calibration_general, _fitted (G = 0), _single and
    joint_calibration.  Atomless columns (gaussian_columns_atomless) and the
    no-ties condition for iid Gaussian rows (no_ties_gaussian) make
    minp_pvalue_interval, iid_minp_lower and minp_example_B999 non-vacuous.
    joint_lower_bound and joint_lower_unconditional (written): in the
    instance on R^1 the reference law is a two-point law (direction +-1), so
    their no-ties premise fails there; for r >= 2 the direction u is uniform
    on the sphere S^(r-1), and a statistic max_k |a_k'u| with some a_k != 0
    (a_k = n^(-1/2) R s_k) has an atomless law, because each of its level
    sets lies in finitely many hyperplane sections of the sphere, which are
    null when r >= 2; FiniteRankCalibration.iid_statistic_injective then
    gives the premise.
  - Proposition 2 (Lean for general_conditional_representation): product of
    two Gaussian samples on R^1, errors the first factor, fresh draws the
    second, b = 0, G = 0 (representation_hypotheses).  Written:
    contained_O_marks, contained_O_secondary (X = Z H with H = 0),
    actual_gls_residual_identity (Lambda = 0).
  - Proposition 3 (written): exchangeable_rank_bounds and card_lowRanks_ge
    with the point mass at 0 (permutation invariant; one tie class, g = |ι|).
  - Lemma 1 (written): G = Lambda = 0, t = 1, X without columns, E = I
    (orthonormal, E E' = R = I).
  - Corollary 6, asymptotic form internal_O_blindness (written): N_n = n + 1,
    no columns (q_n = p = 0), sigma = 1, b = 0, the errors the first N_n
    coordinates of an iid N(0,1) sequence, G_s = 0, the candidate family the
    true parameter alone, fit = select = it, delta = 0, weights 1: the rank
    ratio, log det(I)/N and the quadratic term vanish, the approximate
    optimum holds with equality, and the nondegeneracy premise holds with
    a = 1/2 since w'R w/N = 1.
  - Proposition 7: fixed_effect_vanishes_iff with injective fitted values
    (n = 1); fixed_effect_mean_function has no hypothesis.
  - Running-text claims (written, trivial): profiled_sigma_ge (G = 0,
    nu = n), quintic_lipschitz (lambda = 1), p1g_of_quintic (g = t, e = 0),
    p1g_transfer (W^ = W*), mean_independence_iff and _cond_iff (U = 0),
    exp_score_not_tight (eps = 1/2).

Result: no cited hypothesis is unfaithful, no hypothesis or bundle is
unsatisfiable, and no formal theorem in the scope is vacuous.  Nothing was
repaired and no statement changes its formal status; the cited
Sudakov-Fernique and Gaussian Poincare inequalities remain written (cited)
in general dimension.  Check: 11 modules, 181 named declarations, only
propext, Classical.choice and Quot.sound
(../../validation/lean-exactpower-20261116-audit.txt).

Finite-grid KS bound (20 November 2026)
EPGridMoment derives a bound on the KS second moment by summing the exact
pointwise second moments. The computable constant is gridTrace, equal to
the sum of the projected variances divided by n. EP.grid_ks_power_moment
recovers the constant 2 on every grid where that sum is at most 2. Both declarations use the actual spherical secondary draw.

Ordered KS moment and power (20 November 2026)
EP.OrderedKS.whole_line and .grid_moment bound the actual spherical KS
second moment by 2 d². The sorting, summation by parts, Gaussian projection
contraction and prefix reflection are proved in EPOrderedWeights,
EPProjectionMaximum, EPGaussianPrefix and EPReflection. The resulting
power_whole_line and power_grid are independent of the named hypotheses
of the older bound for abstract comparable columns.

Assembled statements (27 November 2026)
Thirteen modules were added: EPActual, EPHomogeneous, EPExactInstances, EPExactLaw,
EPExactMean, EPExactSecondary, EPExactAnchored, EPRateML, EPRateJoint,
EPRateColumns, EPRateMoment, EPRatePower and EPRateGaussian are listed in
check_proofs.py with the earlier ones (30 modules in all). They state the
printed statements of the paper and of the supplement as single theorems, under
the printed hypotheses, from the theorems described above; the statements whose
last step was described in this file as a written instantiation ("by
instantiation, documented here, not mechanised") are now instantiated in Lean
(EPActual, EPRateML, EPRateJoint). The list by statement is the first table of
../PROOF_MAP.md, and the description by module is its last section.  No theorem
of the new modules uses SudakovFerniqueBM, SudakovFerniqueFinite or
GaussianPoincare.  Check of 27 November 2026: 30 modules, 361 named
declarations, axioms propext, Classical.choice and Quot.sound only
(../../validation/lean-exactpower-20261127.txt).
