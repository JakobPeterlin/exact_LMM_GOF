# Statement changes: `paper.tex` → Lean

This file lists every place where a Lean statement is worded differently
from the corresponding statement in `paper.tex`. Entry numbers are
referenced from the "Changes" column of `PROOF_MAP.md`.

Each entry gives the original statement, the Lean statement, and the
reason. Three kinds of difference occur:

- **Generalization**: a paper hypothesis is weakened or dropped. The Lean
  theorem implies the paper statement.
- **Representation**: a notion the paper uses informally, such as a
  conditional law, is written out as explicit Lean data. The paper's
  setting provides that data.
- **Correction**: the literal paper statement is false in an edge case. A
  counterexample is given, and a Lean theorem shows that the needed
  hypothesis holds almost surely under the paper's model.

No entry adds a hypothesis that makes a statement vacuous. Each extra
hypothesis is satisfied in the paper's own setting, and entries 12 and 13
point to the Lean theorems that verify this for the paired example.

**Labels after the restructuring of the paper (2026-09-24).** The paper
now treats indicator weights (`λ = ∞`) and smooth weights (finite `λ`)
with one set of conditions and one theorem each, so the former labels
`thm:smooth-oracle`, `thm:smooth-estimated` and `thm:smooth-secondary`
are now the finite-`λ` cases of `thm:oracle`, `thm:estimated` and
`thm:secondary`, and the former conditions (W1)–(W3), (W3-L), (WE1)–(WE3),
(WS1)–(WS3) are (O1)–(O3), (O3-L), (E2)–(E4), (S2)–(S4) for finite `λ`.
The former `prop:O3-dominated-limit`, `rem:O3-automatic`,
`prop:O3-local-environment`, `prop:continuous-random-limit`,
`prop:O3-kernel` and `rem:O3-projection` are parts (a), (a), (b), (c),
(e) and (f) of `prop:O3-sufficient`. The former (M3) is merged into the
text, so the model conditions are (M1)–(M2). The notation changed
(`P_n` for the projection, `Z_n` for the random-effect design, `y_n` for
the outcome vector, `y_n^a` for the fitted values, `e_n` for the raw
residual, `σ_λ(v, t)` for the weight vector); the entries below keep the wording of the version of the
paper they were written against where it does not matter, and Lean
identifiers were not renamed.

---

## 1. Model (M1)–(M2) in conditional-residual form (Representation and Generalization)

Affects `lem:orthogonality`, `thm:oracle`, `thm:estimated` and
`thm:secondary` (indicator and smooth cases).

**Original.** (M1): fixed numbers of levels and coefficients, designs
`G_{n,l} = Π_{n,l} Z_{n,l}`, and `X_n` of rank `p` eventually. (M2):
`Λ_{n,l} = I ⊗ D_l` with `D_l` symmetric nonnegative definite; given
`𝒟_n`, `b_{n,l} ~ N(0, σ²Λ_{n,l})` and `ε_n ~ N(0, σ²I)` are mutually
independent, and `Y_n = X_nβ + ε_n + Σ_l G_{n,l} b_{n,l}`. The ordering for
`O_S` is the BLUP built from the covariance contributions of the levels in `S`.

**Lean.** The design is any measurable random element `D m : Ω → E m`.
Measurable maps of the design give the combined random-effect design
`G m`, the covariance `Λ m`, the selected contribution `ΛS m`, the scale
`σ m` and the mean `μ m`. The hypothesis `hmodel` says that, for almost
every design value `e`:

- `Λ m e` is positive semidefinite;
- `ΛS m e` is symmetric;
- `σ m e ≠ 0`;
- the regular conditional law `condDistrib (R m) (D m) P e` of the
  fixed-effect residual `r_n = Y_n − X_nβ` is centered Gaussian with
  covariance `σ² (I + G Λ Gᵀ)`.

**Reason.** The oracle conclusions depend on the model only through the
conditional law of `r_n` given the design. (M1)–(M2) imply `hmodel`: take
`Λ` block diagonal with blocks `I ⊗ D_l`, and take `ΛS` to be the blocks of
the levels in `S`. `RandomLMMPrimitive.lean` and `LMMConditionalLaw.lean`
prove this from primitive independent Gaussian random effects and errors.
The Lean hypothesis is therefore weaker than the paper's:

- `Λ` need not have Kronecker structure;
- the dimensions `N m` and `J m` are arbitrary;
- the rank condition on `X_n` is not needed for the oracle statements.

## 2. Index set as a pseudometric type `I` with thresholds `t : I → ℝ` (Representation)

Affects every process theorem (`thm:oracle`, `thm:estimated`,
`thm:secondary`; indicator and smooth cases).

**Original.** Processes are indexed by `t ∈ ℝ` and live in `ℓ∞(ℝ)`. The
comparison semimetric `ρ_{0,a}` is a second structure on `ℝ`.

**Lean.** Processes are indexed by a type `I` carrying a totally bounded
pseudometric, and a map `t : I → ℝ` gives the thresholds. Paths live in
`BoundedPath I = lp (fun _ : I ↦ ℝ) ∞`.

**Reason.** In Lean, `ℝ` has a fixed metric instance, so a second
semimetric needs a copy of the type. The paper's statement is the case
where `I` is a copy of `ℝ` carrying `ρ_{0,a}` and `t` is the identity. The
space `ℓ∞(I)` depends only on the index set, so it is the same as `ℓ∞(ℝ)`.
In the localized theorems, the comparison geometries are separate types
`T k` with maps `j k : I → T k`.

## 3. Hypotheses (O1) / (W1) dropped from the oracle and estimated theorems (Generalization; paper amended)

Affects `thm:oracle` and `thm:estimated` (indicator and smooth cases).

**Original.** These theorems assumed (O1): `sup_t |F_n(t) − F(t)| →_p 0`
(or (W1) for smoothed orderings).

**Lean.** No (O1) or (W1) hypothesis.

**Paper, amended.** The restructured paper no longer lists (O1) among the
hypotheses of `thm:oracle` and `thm:estimated`; (O1) enters only through
the sufficient conditions in `prop:O3-sufficient` (a)–(d) and through the
Cramér–von Mises part of `prop:pvalues`. The paper and the Lean statements
now agree on this point.

**Reason.** The proofs use only (O2) and (O3) (or (O3-L)). (O1) is an
ingredient for *verifying* (O3) or (O3-L). Dropping it gives stronger
theorems.

(O2)'s nonnegative-definiteness of `K` is kept as the explicit hypothesis
`hposK`, as in the paper. `CovarianceLimitPSD.lean` also proves that it
follows from the convergence in (O2) alone.

## 4. Error variables in (O3) / (W3) need not be measurable (Generalization)

Affects the global (O3)/(W3) forms of the oracle, estimated and secondary
theorems.

**Original.** (O3): nonnegative variables `ζ_n`, measurable for
`σ(u_n, 𝒟_n)`, with `ζ_n →_p 0` and `ρ_n²(s,t) ≤ ρ_0²(s,t) + ζ_n` for all
`s, t`, outside one null set for each `n`.

**Lean.** `∀ m, ∀ᵐ ω, ∀ s v, ρ² ≤ dist(s,v)² + ζ m ω`, together with
`P{r < ζ m} → 0` for every `r > 0`. No measurability or nonnegativity of
`ζ` is required.

**Reason.** Neither is used in the proof. The ordering propositions
(entry 7) still produce the measurable version the paper describes.

## 5. (O3-L) / (W3-L) along a sequence of tolerances (Generalization)

Affects the localized oracle, estimated and smooth theorems.

**Original.** For **every** `γ > 0` there are:

- `σ(u_n, 𝒟_n)`-measurable events `E_{n,γ}` with
  `limsup P(E_{n,γ}ᶜ) ≤ γ`;
- a totally bounded semimetric `ρ_γ`;
- measurable errors `ζ_{n,γ} →_p 0`;

such that the comparison holds on `E_{n,γ}`.

**Lean.** The same data is required only along a sequence `γ k → 0`, with
geometries `T k`, events `A k m` and errors `ζ k m`. Measurability of the
events and errors is not required.

**Reason.** The proof uses a vanishing sequence of tolerances. The paper's
condition gives the Lean one with `γ k = 1/(k+1)`.

## 6. The limits in (E2) and (S3) are measurable tight random elements on an explicit space (Representation)

Affects `thm:estimated` and `thm:secondary` (indicator and smooth cases).

**Original.** (E2) has two parts:

- a bounded, tight, possibly random `A^a` with `sup_t ‖A_n(t) − A(t)‖ →_p 0`
  (the paper now says "bounded, Borel measurable, tight"; the word
  "Borel measurable" was added to match the Lean statement);
- for every finite set of thresholds,
  `(W_n(t_j), T_n, A_n(t_j)) ⇝ (𝔾(t_j), T, A(t_j))` jointly, where `𝔾` is
  the oracle limit.

**Lean.** `A : Ω → q → BoundedPath I` is measurable and tight with
`Small (A_n − A)`. The joint finite-dimensional limit is
`(Gl, Tlim, Alim)` on a probability space `(Ω', Q')`, where
`Gl : Ω' → BoundedPath I` and `Alim` are measurable and tight. The
conclusion is proved for a measurable tight `Y` with
`Y = Gl − Alimᵀ Tlim` `Q'`-almost surely.

**Reason.** Weak convergence in the nonseparable space `ℓ∞` needs a Borel
measurable, tight limit, and the paper supplies one: by `thm:oracle`, `𝔾`
is tight. `LimitIdentification.lean` proves that such a `Gl` has the same
law as the oracle limit and, under (O3), uniformly continuous paths. The
Lean statement does not strengthen (E2) to joint functional convergence;
only finite-dimensional joint laws are used.

## 7. Ordering propositions with an explicit σ-algebra `𝓕 n` (Representation)

Affects `prop:O3-sufficient`, parts (a), (b), (c) and (e) (the former
`prop:O3-dominated-limit`, `prop:O3-local-environment`,
`prop:continuous-random-limit` and `prop:O3-kernel`).

**Original.** Errors and events are measurable for `σ(u_n, 𝒟_n)`.

**Lean** (`OrderingSubMeasurability`):

- `𝓕 n` is an arbitrary sub-σ-algebra, and errors and events are
  `𝓕 n`-measurable;
- in parts (a) and (c), the
  ordering cdf coordinates `F_n(t)` are assumed `𝓕 n`-measurable
  (`hmF𝓕`);
- in part (b), `Θ_n` and `Δ_{n,Θ}` are assumed
  `𝓕 n`-measurable, exactly as in the paper;
- in part (e), the kernel error `δ_n` is assumed `𝓕 n`-measurable,
  as in the paper.

**Reason.** In the paper `𝓕 n = σ(u_n, 𝒟_n)`, and the empirical ordering
cdf `F_n` is a function of `u_n`, so `hmF𝓕` holds; it is a property of the
setting, not an extra assumption. The earlier
versions in `OrderingDomination` and `OrderingLocalization` state
measurability for the ambient σ-algebra and are kept.

## 8. Arbitrary fitted ordering, scale and fixed-effect error (Generalization)

Affects `thm:estimated` and `thm:secondary` (indicator and smooth cases).

**Original.** `û_n` is the BLUP ordering at the ML/REML covariance
estimate, `σ̂` is the fitted scale, and `d_n = β̂ − β` for the GLS
estimate.

**Lean.** `uhat`, `σhat` and `dhat` (and, in the secondary theorems,
`βhat` and `Λhat`) are arbitrary random quantities.

**Reason.** The conclusions depend on them only through (E1)–(E4), and
through (S1)–(S4) with the feasibility condition of entry 11. The exact
plug-in identity `EstimatedProcesses.feasible_identity` holds for any
values.

## 9. Conditioning on `𝒰` via an environment map and a Markov kernel (Representation)

Affects `thm:secondary` (indicator and smooth cases).

**Original.**
`sup_{h ∈ BL₁} |E_#{h(Ŵ_n^#)} − E{h(Ĝ) ∣ 𝒰}| →_p 0`. (S3) and (S4) refer
to the conditional law of `(𝔾, T)` given `𝒰`, and to `A^a` being
`𝒰`-measurable.

**Lean.**

- `𝒰` is generated by a measurable `env : Ω → Eenv`.
- The conditional law of the limit given `𝒰` is a Markov kernel
  `κ : Kernel Eenv Ω'`, and the joint law is `(P.map env) ⊗ₘ κ`.
- `A^a` is `Alim ∘ env`, so it is `𝒰`-measurable by construction.
- `E{h(Ĝ) ∣ 𝒰}(ω)` is `∫ h(Glim x − Alim(env ω)ᵀ Tl x) dκ(env ω)(x)`.
- The bootstrap expectation `E_#` integrates the multiplier vector
  `ξ ~ N(0, I)`.

The (E2) process component is stated as tightness of `Glim` under the
joint law and finite-dimensional convergence of `W_n` to it.

**Reason.** Lean needs a conditional law as a regular conditional
distribution, and a Markov kernel is the standard form. The conclusion is
the paper's display, with `sup_{h ∈ BL₁}` written as the probability that
some 1-Lipschitz `h` bounded by 1 exceeds `ε`.

## 10. Unused hypotheses dropped from the secondary theorems (Generalization; paper amended)

Affects `thm:secondary` (indicator and smooth cases).

**Original.** "Under the assumptions of Theorem `thm:estimated`, with (O3)
rather than only (O3-L), and (S1)–(S4)." The smooth version was analogous,
with (W·), (WE·) and (WS1)–(WS3).

**Lean.** The theorems assume:

- the model;
- (O2) and (O3) (indicator or smooth weights);
- the process component of (E2);
- (S1), (S3) and (S4) (indicator or smooth weights);
- the feasibility condition of entry 11.

(O1), (E1), (E3), (E4) and (S2) are not assumed. The error `ζ̂_n` in (S4)
need not be measurable.

**Paper, amended.** The restructured paper states `thm:secondary` with
exactly the hypotheses "(M1)–(M2), (O2), (O3), the joint limit in (E2),
and (S0), (S1), (S3), (S4)". Condition (S2) is kept in the paper because
the Cramér–von Mises part of `prop:pvalues` uses it. The only remaining
difference is the measurability of `ζ̂_n`.

**Reason.** The proof of the conditional limit does not use them. Stronger
theorems result.

## 11. Feasible fitted covariance with probability tending to one (paper amended: new (S0))

Affects `thm:secondary` (indicator and smooth cases).

**Original.** The pseudo-outcome is
`y^# = X β̂ + σ̂ V̂^{1/2} ξ` with the fitted ML/REML covariance. The paper
implicitly took fitted parameters in the parameter space (`σ̂ > 0`,
`Λ̂` nonnegative definite), so that `V̂^{1/2}` exists.

**Lean.** Hypothesis
`P{¬(0 < σ̂ ∧ Λ̂ positive semidefinite)} → 0`.

**Paper, amended.** `paper.tex` now states this explicitly as assumption
(S0), "Feasible fitted covariance", lists (S0) among the hypotheses of
`thm:secondary` (both cases), and notes that constrained ML
and REML satisfy it by construction. The text after the pseudo-outcome
definition also says that `V̂^{1/2}` is the symmetric nonnegative-definite
square root. The Lean statement and the paper now agree.

**Reason.** In Lean the fitted parameters are arbitrary random variables
(entry 8), and `V̂^{1/2}` is the positive semidefinite square root only
when `Λ̂` is positive semidefinite. (S0) is realistic: any estimator with
values in the parameter space satisfies it, including the paired
example's ML/REML fit, for which `PairedExample`/`PairedMatrixLimit` show
`P{ŵ ≤ 0 ∨ v̂ ≤ 0} → 0`.

## 12. `prop:paired-estimates`: the explicit maximizers need `S_M > 0` and `S_D > 0` (paper amended)

**Original.** "Let `m ≥ 2`. … Both methods give `α̂ = M̄`, `β̂ = D̄`. The
covariance estimates are [the explicit constrained formula]."

**Lean.** `PairedLikelihood.ml_global_maximizer` and
`PairedLikelihood.reml_global_maximizer` assume `m ≥ 2`,
`0 < S_M` and `0 < S_D`. They conclude:

- the explicit estimate lies in the parameter space `0 < ŵ ≤ v̂`;
- it maximizes the likelihood globally over `0 < w ≤ v`;
- for REML, the GLS estimate at it is `(M̄, D̄)`.

`PairedExample.paired_likelihood_sums_pos` proves that `S_M > 0` and
`S_D > 0` almost surely under the paired sampling model for every
`m ≥ 2`.

**Paper, amended.** The proposition now reads "… and assume `S_M > 0` and
`S_D > 0`; this holds almost surely, since the `M_j` and the `D_j` have
nonatomic laws. (If `S_D = 0`, the likelihood is unbounded as `w → 0` and
has no maximizer.)" The Lean statements match the amended text.

**Reason (counterexample to the original).** If `S_D = 0`, for example
when all `D_j` are equal, the formula gives `ŵ = 0`, outside the parameter
space, and with `v` fixed `m log w + S_D/w = m log w → −∞` as `w → 0`, so
the log-likelihood is unbounded above and has no maximizer.

## 13. `thm:paired-example`: assumptions verified both concretely and by literal instantiation (Representation)

**Original.** "Under (paired model), with either likelihood estimator,
all the assumptions of Theorems `thm:estimated` and `thm:secondary` hold
for `O = O_1`. In particular, `Ŵ_{2m} ⇝ ℍ`, … [secondary limit,
covariance, diagonal]."

**Lean.**

- The conclusions (the primary limit `ℍ`, the conditional secondary limit
  to the same `ℍ`, the covariance `(p − HH)/4`, and the positive diagonal
  `p_t(1 − p_t)/4` with `0 < p_t < 1`) are proved directly in
  `PairedExampleLimits.paired_example_limits`. Its only hypotheses are the
  primitive sampling assumptions and `β > 0`.
- Each assumption is proved as its own theorem for the actual paired
  matrices and the actual ML/REML fit, from the primitive independent
  Gaussian array (`PairedModel`, `PairedOracleConditions`,
  `PairedExample`, `PairedRemainders`, `PairedSecondaryConditions`,
  `PairedBootstrapJointMatrixLimit`).
- In addition, the general theorems are applied literally:
  `PairedGeneralForm.paired_estimated_instantiation` and
  `PairedGeneralForm.paired_secondary_instantiation` are proved by a single
  application of `EstimatedProcesses.estimated_projected_indicator` and
  `SecondaryIndicator.secondary_projected_indicator` with the paired data
  (deterministic design, `G` the group design, `Λ = D₁ I`, `σ = √(2w)`,
  `Λ̂ = D̂₁ I`, `σ̂ = √(2ŵ)`, the constrained ML/REML fit, and the
  multiplier law `N(0, I_{2m})`), every hypothesis being discharged by
  `PairedGeneralModel`, `PairedGeneralPaths` and `PairedGeneralSecondary`.

**Reason.** The paper's proof verifies each condition in the example's
explicit form. The Lean formalization does the same and, on top of that,
records the instantiation of the general theorems, so that "all the
assumptions hold" is a checked statement about the general hypothesis
lists themselves and not only about their concrete forms. The only
notational differences are those of entries 1, 2, 6 and 9: rows are
enumerated by `Fin (2m)` via `finProdFinEquiv`, the threshold index is a
copy of `ℝ` carrying the cdf semimetric `|F⁰(t) − F⁰(s)|^{1/2}`, and
`𝒰` is trivial (`env` constant, `κ` the constant kernel `P'`).

## 14. Sufficient condition for conditional tightness in (S1) (Correction; paper amended)

**Original.** "For a linear GLS estimator, the expansion in (S1) is exact;
conditional tightness still requires control of its covariance, for
example `n σ̂² ‖(Xᵀ V̂⁻¹ X)⁻¹‖_op = O_p(1)`."

**Lean.** `SecondarySufficient.root_score_exact` (the exact expansion),
`SecondarySufficient.root_score_tail` (Chebyshev:
`ν{‖T#‖ > R} ≤ n σ̂² tr{(XᵀV̂⁻¹X)⁻¹}/R²`), and
`SecondarySufficient.gls_score_S1_of_trace_bound`: if the feasibility event
has probability tending to one and `P{n σ̂² tr{(XᵀV̂⁻¹X)⁻¹} > K} → 0` for
some constant `K`, then (S1)'s conditional tightness holds in the form used
by the secondary theorem (`∀ η>0, ∃ R, P{ν{R < ‖T#‖} > η} → 0`). Under the
weaker `O_p(1)` hypothesis only the doubly-`O_p` statement
`SecondarySufficient.gls_score_conditional_tight_of_bounded` is proved.

**Paper, amended.** (S1) now states what conditional tightness means
(`∀ ε>0 ∃ R: P*{P_#(‖T#‖>R) > ε} → 0`, the form used throughout the
paper's paired example), and the sufficient condition reads: the trace
`n σ̂² tr{(XᵀV̂⁻¹X)⁻¹}` is bounded by a constant `K` on an event of
probability tending to one. A sentence explains why `O_p(1)` alone does
not suffice.

**Reason (counterexample to the original).** Let the conditional variance
of a scalar score be `c_n`, independent of the data, i.i.d. exponential.
Then `c_n = O_p(1)`, but `P{P_#(|T#| > R) > ε} = P{c_n > R²/z_ε²}` is a
positive constant for every `R`, so the displayed conditional tightness
fails. The amended condition is realistic: for ML/REML in the paired
example `n σ̂² tr{(XᵀV̂⁻¹X)⁻¹} = 2(v̂ + ŵ)`, which consistency bounds by a
fixed constant outside an event of vanishing probability (this is exactly
the argument the paper's example already uses).

## 15. `prop:mean-function`: fixed design and an explicit Gaussian factor (Representation)

**Original.** The proposition conditions on the design `𝒟_n` and assumes
`η_n ∣ 𝒟_n ~ N(0, Ω_n)`; the pseudo-true parameters are design-measurable.

**Lean** (`MeanFunction`). The design matrices `X`, `B`, `J`, the mean `μ`,
the covariance `Ω` (positive semidefinite) and the pseudo-true parameters
`β*`, `σ*` are fixed, and the noise is `η = Ω^{1/2} ξ` with
`ξ ~ N(0, I_n)` (`standardNormalLaw`), `Ω^{1/2}` the symmetric square root
`CFC.sqrt Ω`. The mean function is
`meanFunction g B J Ω X β μ σ t = (∑ i, ∫ g(y*_i − t) e*_i dξ)/n`.

**Reason.** The paper's statement is a fibre statement: for each design
value, the conditional law of `η_n` is `N(0, Ω_n)`, which is the law of
`Ω_n^{1/2} ξ`. The formulas are exact identities for every fixed design,
so the conditional statement follows by evaluating them fibrewise. The
smooth case is stated for any `g` with a bounded continuous derivative and
instantiated with the quintic weight `σ_λ`; `σ* ≠ 0` is needed only in
`bias_zero_iff`. Part (c)'s homogeneity hypothesis is written as
"all `ν_i` coincide and all `s²_i` coincide".

## 16. `thm:power`: conditional tightness in the `O_p` form (Correction; paper amended)

**Original (first draft of the restructured paper).** "`T_KS(Ŵ^#)` is
conditionally tight: for every `ε > 0` there is `R` with
`P*{P_#(T_KS(Ŵ^#) > R) > ε} → 0`", under (P0)
`σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`.

**Lean** (`Consistency.secondary_statistic_tight`). For all `η, η' > 0`
there is `R` with `P{P_#{‖Ŵ^#‖ > R} > η} < η'` eventually.

**Paper, amended.** Theorem `thm:power` now states the `O_p` form, notes
that it suffices for the `p`-value conclusion, and notes that the stronger
form holds when the coefficient bound holds for a fixed constant with
probability tending to one.

**Reason (counterexample to the original).** The same as in entry 14: if
`sup_t ‖Â_n(t)‖` has a fixed nondegenerate law independent of `n` (it is
`O_p(1)`), then `P{P_#(‖Ŵ^#‖ > R) > ε}` is a positive constant for every
`R`, because `‖Ŵ^#‖ ≥ ‖Âᵀ S^#‖ − ‖W^#‖` and `S^#` has a nondegenerate
conditional law. The abstract hypotheses of the Lean theorem are exactly
(P1)–(P3) in the form stated in the paper; the concrete versions
(`consistency_projected_indicator` etc.) take the paper's secondary
construction with arbitrary fitted quantities (entry 8) and (S0), (P0),
(S1) as stated, and conclude `P{p_n > ε} → 0` for the conditional
`p`-value `P_#{‖Ŵ‖ ≤ ‖Ŵ^#‖}`.

## 17. `prop:pvalues`: real-valued statistics and outer-probability limits (Representation)

Covers all parts of `prop:pvalues`; the statistic and measure repairs to
part (ii) are detailed below.

**Original.** `T_KS(Ŵ) ⇝ T_KS(Ĝ)`, conditional bounded-Lipschitz
convergence of `T_KS(Ŵ^#)`, `p_n = 1 − Φ(T_KS(Ŵ)) + o_p(1)` and
`P(p_n ≤ α) → α` for a continuous distribution function `Φ` of
`T_KS(Ĝ)`.

**Lean** (`PValues`). `T_KS` is the supremum norm `‖·‖` of `BoundedPath I`.
Weak convergence of the real statistic is stated as convergence of
`boundedUpperMean` for every bounded continuous test on `ℝ`, derived from
the same statement on `BoundedPath I` (the conclusion of `thm:estimated`);
the conditional statement is derived from the conclusion of `thm:secondary`
by composing unit bounded-Lipschitz tests with the norm. The limit law is
`ρ = Q'.map (‖Y‖)` and `Φ = cdfReal ρ`. The conditional `p`-value is
`(ν m).real {ξ | ‖Ŵ‖ ≤ ‖Ŵ^#‖}` (the paper's `P_#{T(Ŵ^#) ≥ T(Ŵ)}`), and
`P(p_n ≤ α) → α` is stated for upper probabilities of `{p_n ≤ α}` and of
`{p_n > α}` (limits `α` and `1 − α`), because `p_n` need not be measurable
in the paper's framework.

**Reason.** These are the paper's statements written in the outer
(Hoffmann–Jørgensen) form used throughout the formalization.

**Part (ii)** (`CramerVonMises`, `MeasureCramerVonMises`,
`CDFEquicontinuous`, `CDFCvMLimits`). The general finite-sample statistic
is `∫ w² dμ_n` for the probability measure with the paper's fitted cdf.
The discrete average `n⁻¹ ∑ w(pts_i)²` is used only for indicator weights.
For smooth weights, `smoothMeasure` is the Stieltjes measure of
`SmoothWeights.mean`; `smoothMeasure_cdf` proves the exact cdf identity.
`empiricalMeasure_cdf` and `empirical_statistic_eq` establish the
corresponding indicator identities.

The corrected intermediate hypothesis (H) requires oscillation at most
`ε/3` at distances at most `δ`, and integration error at most `ε`.
The previous claim that the grid estimate supplied the version with both
tolerances `ε` was incorrect. The compact-approximation constants in
`CramerVonMises` have been adjusted, and `CDFCvMLimits.empirical_good_events`
actually applies the empirical CDF estimate to this corrected premise.
`CDFEquicontinuous.integral_convergence_of_cdf` proves the same estimate
for arbitrary probability measures. `measure_good_events`,
`primary_from_cdf` and `conditional_from_cdf` apply it in the complete
measure-based limit proofs. The four `smooth_*_from_cdf` and
`empirical_*_from_cdf` corollaries substitute the actual fitted measures;
(H) is not an extra, unproved assumption of these final corollaries.

For nonmeasurable threshold paths, the fitted functional is extended by
the upper integral of `w²`. `measureCvm_lipschitz` proves local Lipschitz
continuity on the whole bounded-path space, and `measureCvm_eq_integral`
identifies it with the ordinary statistic on measurable paths. The new
`smooth_path_measurable` and `indicator_path_measurable` lemmas verify
threshold measurability structurally for arbitrary ordering and residual
vectors, including fitted and multiplier residuals. No Borel measurability
of the indicator path map as a random element in supremum norm is imposed
on the primary process. As before, the limiting random element is
measurable and tight with a.s. uniformly continuous paths, supplied by the
process limit theorems. The cdf-index copy has the usual measurable sets of
ℝ and distance `√|F(s) − F(t)|`; its open sets are proved measurable.
These repairs add no estimation assumptions.

**Monte Carlo.** The statement is `mc_rejection_limit`: the upper expectation of the
conditional rejection probability `P_#{p̂ ≤ α}` (computed as
`P(Bin(B, p_n) < ⌊α(B+1)⌋)` by `mc_rejection_probability`) converges to
`⌊α(B+1)⌋/(B+1)`.


## 18. Sufficient condition for (P2): retain the pseudo-true scale (Correction; paper amended)

The old running-text condition bounded only
`‖(V*)⁻¹ᐟ² Ω (V*)⁻¹ᐟ²‖_op`. The normalized residual also divides by
`σ*`, which can vary with sample size. The corrected quantity is
`C_n = (σ*_n)⁻² ‖(V*_n)⁻¹ᐟ² Ω_n (V*_n)⁻¹ᐟ²‖_op`.
The conditional variance is at most `C_n/n`; `C_n/n →_p 0` is sufficient,
and in particular `C_n = O_p(1)` suffices. No lower bound on `σ*_n`
uniform in n and no expectation bound on `C_n` is added.

`AlternativeConcentration.normalized_variance` proves the exact weighted
variance identity, and `transformed_variance_bound` derives the operator
bound after the transformation `B`. `conditional_matrix_concentration`
actually applies that bound under the original vector conditional law,
deriving the scalar second moment and zero mean from the centered noise
coordinates. Its remaining smallness premise is exactly the corrected
normalized covariance bound, not concentration of the statistic itself.
`bounded_div_size_small` and its identity-index special case
`bounded_div_sample_small` prove the `O_p(1)` implication;
`conditional_matrix_concentration_of_bounded` applies it to the complete
matrix criterion. In addition,
`conditional_variance_concentration` / `conditional_concentration_of_bounded`
prove the conditional Chebyshev step by truncating the random bound.
The arguments need only finite second moments; Gaussianity is unnecessary
for this sufficient condition. The ML/REML estimator conditions and the
paired example have not been strengthened.

## 19. Verification theorems for (E3)–(E4): fixed design, contracted Gaussian marks (Representation)

The paper's Theorems `thm:ordering-smooth`, `thm:ordering-indicator`,
`thm:covariance-replacement` and Proposition `prop:ml-reml` are stated for a
deterministic design (the text says that for a random design they hold
conditionally on the design). The Lean statements are fibre statements of the
same kind: the sample sizes `N m`, the fitted values of the `F` process, and
the matrices `M`, `BX`, `Λ`, `X`, `M'_k` are deterministic sequences, and the
marks are `Γ ξ` with `ξ ~ N(0, I)` and `Γ` a contraction (`‖Γᵀ x‖ ≤ ‖x‖`),
which covers `Γ = I` (the `F` process), `Γ = P_n` (the `O_S` processes) and
any `Σ ≤ I`. For the `O_S` process the random fitted values `y` and the
directions `u` are arbitrary measurable functions independent of the marks
`Γ ξ` (condition (V2)), exactly as in the paper.

Hypotheses are the paper's, in the forms used by the proofs:
`√n d = O_p(1)`, `√n γ = O_p(1)`, `n⁻¹‖u_k‖² = O_p(1)`, `‖r‖ →_p 0` are
`StochasticBounds.Bounded`/`Small` statements; `n^{-1/2}‖M‖_op ≤ C_M` and
`n^{-1/2}‖B X‖_op ≤ C_B` are stated as `∑ i ((M v) i)² ≤ C² n ∑ j (v j)²`;
bounded covariates are entrywise bounds; (D) is the eventual band condition
`∀ c ε, ∀ᶠ m, ∀ s, #{i : |y_i − s| ≤ c/√n}/n ≤ ε` (the paper's deterministic
`sup_s n⁻¹ #{…} → 0`); (D⁺) is `#{i : |U_i − s| ≤ δ} ≤ C_D (n δ + 1)`; the
whitening expansion carries a random scalar operator bound `ρ` on its
remainder with `√n ρ →_p 0`. In `thm:covariance-replacement`(b) the Lean
statement takes the expansion `∑ γ'_k M'_k + R_n` as the matrix multiplying
`e − X d` (the user of the theorem substitutes the expansion identity), the
raw residual as `σ V^{1/2} ξ` with `‖V^{1/2}‖_op ≤ C_V`, and, for smooth
weights, any Lipschitz weight function (the quintic weight has constant
`15λ/8`, `TextFacts.sigma_lipschitzWith`). Part (a) is stated with the bounded
oracle process as a hypothesis (`hW`), discharged by `oracle_process_bounded_*`
for deterministic fitted values; for random fitted values independent of the
marks the same tail bound is integrated as in `ordering_replacement_smooth`.
`thm:ordering-indicator` keeps the paper's hypotheses (bounded covariates,
`√n d = O_p(1)`, (D)) and takes `n^{-1/2}‖σ⁻¹ V^{-1/2} X‖_op` bounded as a
separate hypothesis, which bounded covariates imply.

For `prop:ml-reml` only the random-intercept instance of the paper's remark
(eq. random-intercept-formulas) is formalized in `RandomInterceptInstance`:
the closed forms of `V⁻¹`, `H = C V⁻¹` and `V^{-1/2}`, the orthogonality
`P V Hᵀ = P V (∂_c H)ᵀ = 0` behind (V2), the exact perturbation identity (V1)
with its remainder bound, and the whitening expansion with an explicit
remainder constant; `RandomInterceptVerification` then instantiates the general
theorems: (E3) for the `O` process and (E4) for the `F` process, both with
smooth weights, follow from `√n(β̂ − β) = O_p(1)`, `√n(σ̂ − σ) = O_p(1)`,
`√n(ĉ − c) = O_p(1)`, `ĉ ≥ 0`, bounded covariates and bounded group sizes,
with the raw residual represented as `σ V^{1/2} ξ` for the symmetric square
root `V^{1/2}`. The general multi-level matrix calculus, the (E4) part for
`O_S` and the `λ = ∞` parts of the proposition's instance, and the imported
ML/REML rates (Jiang 2017, Theorems 2.1–2.4) are not formalized. No paper
statement was changed.

## 20. The affine indicator theorem: band condition at one scale, pattern count as a separate lemma (Representation)

`thm:ordering-affine` is formalized as
`OrderingReplacementAffine.ordering_replacement_indicator_affine` with the
same representation as entry 19 (fixed design, marks `Γ ξ`, `(y, W)` random
and independent of the marks, `ζ` arbitrary). The band condition
(D_{1/2−κ}) is the outer-probability statement
`∀ c > 0, ∃ C, P{∃ s, C n^{1/2+κ} < #{i : |y_i − s| ≤ c n^{κ−1/2}}} → 0`;
the perturbation-matrix bound `n^{-κ} max_i ‖w_i‖ = O_p(1)` is stated in the
sup norm over all entries of `W` (the paper's Euclidean row norms differ by
the factor `√D`). The pattern count of Step 1 is the separate theorem
`HalfspacePatterns.ncard_patternPairs_le` (`vcDim ≤ m` for homogeneous
halfspaces by linear dependence, then Mathlib's `Finset.card_le_card_shatterer`
and `Finset.card_shatterer_le_sum_vcDim`), passed to the probabilistic theorem
`ordering_replacement_indicator_affine_of_count` as the hypothesis `hcount`.
The Lean proof reduces the supremum over real `(t, ζ)` to rational parameters
in a slightly larger open box, which is the measurability remark of Step 3.
In `thm:covariance-replacement`(b) with indicator weights the Lean hypothesis
is now the paper's (D_{1/2}) in the eventual form
`∀ c > 0, ∃ C, ∀ᶠ m, ∀ s, #{i : |U_i − s| ≤ c/√n} ≤ C √n` (previously the
all-scale form `#{…≤ δ} ≤ C_D (n δ + 1)`). No paper statement was changed.

## 21. Remainder corollary, trace-free covariance replacement, balanced crossed layout (Representation)

`cor:ordering-remainder` is `OrderingReplacementRemainder.ordering_replacement_indicator_remainder`:
the hypotheses of `ordering_replacement_indicator_affine` plus `‖r‖_∞ = O_p(ρ_n)`
as `Bounded ((ρ_m)⁻¹ ‖r‖)` and (D*_ρ) as the outer-probability statement
`∀ c ε > 0, P{∃ s, ε n^{1/4} < #{i : |ŷ_i − s| ≤ c ρ_n}} → 0` for
`ŷ = y + W ζ + r`. `thm:covariance-replacement`(b) is formalized with the
paper's conditions in the form `‖M'_k S‖_op ≤ C`, `n^{-1/2}‖M'_k X‖_op ≤ C_MX`,
`‖R_n S‖_op ≤ ρ`, `n^{-1/2}‖R_n X‖_op ≤ ρ` with `√n ρ →_p 0`, where `S` is any
matrix with the raw residual `σ S ξ` (the paper writes `V^{1/2}` and
`√n ‖R_n V^{1/2}‖_op → 0`, which implies the bound on `R_n X` through
`‖R_n‖_op ≤ ‖R_n V^{1/2}‖_op`); no bound on `‖V‖_op` or `tr V` enters, in Lean
or in the paper. The balanced crossed layout of eq. (crossed-formulas) is
formalized in `BalancedCrossedInstance` with the shrinkage-coefficient rates
`√n(φ_j(θ̂) − φ_j(θ)) = O_p(1)` and (D_{1/4}) for the oracle fitted values as
hypotheses; the paper derives the rates from Jiang's `√a(θ̂₁ − θ₁) = O_p(1)`,
`√b(θ̂₂ − θ₂) = O_p(1)`, which is not formalized. No paper statement was changed.

## 22. Implemented smooth-grid and tied-indicator statistics (new source extension)

Added `lem:implemented-indicator`, `lem:sampled-ks`, and
`prop:implemented-pvalues` to `paper.tex`. The original ideal-functional
proposition remains unchanged. Finite smooth KS targets a specified support,
with two-sided fitted-grid coverage and primary/conditional equicontinuity;
it is not automatically the whole-line supremum. Empirical CvM uses the RAW
ordering measure and is stored as the root sum of squares. A common sqrt(n)
factor and the square root preserve per-scale and minimum-p ranks; replacing
root by square is not asserted to preserve standard-deviation selection.

The empirical-CvM theorem offers (a) continuous raw-cdf convergence plus limit
uniform continuity in the raw-cdf geometry, or (b) ordinary-distance uniform
continuity plus the explicit uniform integration premise (H). Route (a) is
not claimed to cover smooth paths that vary on flat regions of the raw cdf.
Route (b) permits atomic ordering laws, but its H premise is not discharged
for all numerical designs. Scalar limit cdf continuity is required separately.

The finite indicator identities include every complete equality block and
its empirical multiplicity. The finite-smoothing selector theorem counts
the anchor: a singleton forward window permits the ordinary-prefix shortcut;
a window of two points need not. The source additions are proved by exact
finite identities and compositions of existing process-limit/CvM/p-value
results. They certify real arithmetic mathematics, not Julia execution or
floating-point error. Audit discovery now also includes inline `@[simp]`
theorem declarations, which the earlier scanner omitted.


## 23. Structural predictor-row ties before indicator evaluation

The implementation paragraph following `lem:implemented-indicator` now distinguishes
exact equality of predictor rows from numerical proximity of fitted values. Identical
rows can receive different last bits under a batch BLAS evaluation; complete-block
indicator reduction alone cannot repair this input discrepancy.

`TiedIndicatorStatistics` specifies duplicate-only canonical row evaluation. It proves
that unique rows retain their old value, duplicate rows use a common deterministic
evaluator, equal rows have equal canonical values, and exact evaluation is unchanged.
The congruence theorem allows any output type (including a fixed floating-point row
evaluator); the linear-predictor corollary is over the reals. Julia regression tests
check the concrete fixed and grouped random-effect implementations separately.
This specification is not a verified Julia refinement or a bound on roundoff.

The same entry includes the finite cellwise-zero identity: if marks sum to zero
in every cell, all weights constant on those cells give an identically zero
process (indicator or smooth). This is the finite algebra behind saturated
random-design degeneracy. It does not certify a dataset's fitted design or a
floating-point tolerance; those are checked separately. A zero statistic has
a degenerate law and does not satisfy the atomless calibration premise.

## 24. Theory completion (10 October 2026): conventions

Entries 24 and later concern the current main paper and supplement
(`sections/*.tex`), not `source-baseline.tex`. Unless an entry says otherwise, the Lean statement uses
the triangular-array conventions of the earlier assemblies: a sequence of
probability spaces `P n`, conclusions `→_p` as `LikelihoodPrediction.Converges`
or `StochasticBounds.Small`, and rank calibration as `ScaleRankLaw.RankValid`
(conditional) and `ScaleUnconditionalCalibration.RankValid` (unconditional),
covering the fixed-B tie interval, the exact single-column limit and every
growing `B_n`. Approximate-global ML/REML fits are stated as an almost-sure
comparison with every feasible candidate, with an explicit measurable selection
of the likelihood summaries. (PN) is the explicit nondegeneracy premise
`ProjectedStatisticKernel.Nondegenerate` in probability. Where a written proof
was changed to follow the verified argument, the entry says so.

## 25. `lem:uniform-F-replacement`: tail form (Representation; paper amended)

The written lemma stated expectation bounds `E sup … = O(a_nℓ_n)`, `O(a_n)` and
`C δ (log(C/δ))^{1/2}`. The Lean theorems
(`UniformReplacement.uniform_weight_replacement`, `uniform_gls_replacement`,
`weight_equicontinuity`) give tail bounds: for every `ε ∈ (0,1]` there is a
constant depending only on `p`, the parameter dimension and `ε` such that the
supremum is at most that constant times `ε_n` with probability at least `1−ε`,
uniformly in `n` and the design. Every use in `thm:covariance-rate-F` and
`thm:relative-boundary-F` needs only these `O_p` forms. The lemma now states the
tail form; the equicontinuity modulus is `C_ε δ (log(e/δ))^{1/2}`
(`equiModulus_le_log`). The matrix inputs (`‖M_θ‖ ≤ ε`, Lipschitz constant
`L` with `La ≤ κε`) are the bounds proved in `RootStability*`. The covering
argument uses volumetric nets in an arbitrary norm on the parameter space, as
`thm:relative-boundary-F` requires.

## 26. `cor:balanced-boundary-F`: direct calibration route (Representation; paper proof amended)

The written proof applied `thm:relative-boundary-F` and
`cor:continuous-prediction-F`. The Lean proof uses a direct route, now also the
written proof: every feasible covariance shares the eigenprojections and
preserves `col[1, X_W]`, so GLS is least squares, the fitted ordering is the
oracle ordering exactly, the secondary F matrix is `Π₀`, and the primary marks
are `Σ_k (λ_k0/λ̂_k)^{1/2} E_k Π₀ ξ` (`BoundaryFAlgebra`, `BoundaryFBalanced`).
No logarithmic rate, entropy bound or small-band condition is used.
Hypotheses of `BoundaryFFinal.crossed_design_calibration` /
`one_level_design_calibration`: complete `L`-way crossing (`L ≥ 2`) with equal
replication and every group count diverging, or one balanced level with
`m → ∞` groups of size `k ≥ 2`; component variances in `[0, K]` written as
`t₀ ≤ λ_l0 ≤ t₀ + K·(group size)`; `[1, X_W]` injective with `Z_lᵀX_W = 0`;
bounded rows and coefficients; `‖[1, X_W]b‖² ≥ c n ‖b‖²`; the empirical cdf of
the population predictions converging pointwise to a continuous `F` with
`F(y) − F(x) ≥ c(y − x)` on an open interval (the paper's density lower bound,
in cdf form; uniform convergence is derived, `BoundaryFDesignCDF.polya`). The
(PN) version with an explicit `Π₀`-grid condition is
`BoundaryFCrossed.crossed_calibration` / `one_level_calibration`.

## 27. `lem:fixed-rank-nondegeneracy` (Representation; paper proof clarified)

`FixedRankGridIndicator.indicator_bounds` and `FixedRankGridQuintic.quintic_bounds`
are deterministic with explicit constants for every design of fitted rank at
most `p`; the projection forms hold for every orthogonal `Π` with
`rank(I − Π) ≤ p`, and the in-probability forms are
`FixedRankGridProbability.*_condition`. The quintic bound is uniform over
`λ ∈ [λ₋, λ₊]`. The written elimination argument for the smooth weights now
says that the coefficients are eliminated in increasing threshold order, as in
the formal proof.

## 28. `thm:omitted-slope-diagnostics`, O-type parts (Generalization; paper proof amended)

The Lean assertions hold for any finite set of at least two crossed intercept
factors with the omitted slope on one of them (`O`, `O_R` = factor sets without
the slope factor, `O_C` = sets containing it); the paper has two factors.
Indicators are the closed indicator `1{v ≤ t}` of the paper. For consistency
(assertion 2) the written proof sketched uniform convergence of (SG) to a
population variance. The Lean proof instead bounds (SG) below directly: the
exact identity `OmittedSlopeOEGrid.EVar_additive`, the deterministic bound
`E_nondegenerate_det` (tight fitted centres, slope bounded away from zero, and
anti-concentration of the fitted slope-factor centres), the exact
column-contrast law `OmittedSlopeOEAnti.contrast_law` and
`actual_anticoncentration`. The written proof now follows this route.

## 29. `lem:working-noise` (Generalization; paper amended)

`WorkingNoiseConsistency.working_noise` does not assume independence of `v` and
`ε`; the written proof never used it, and the lemma now says so. Square
integrability of `v` is assumed for each `n`; (WC) implies it, since
`E‖v‖² ≤ λ_max(C*_n) E vᵀ(C*_n)⁻¹v`. REML uses an orthonormal error-contrast
matrix (`ContrastBasis`); the log-determinant compression step is
`DeterminantMonotone.logdet_compression`.

## 30. `thm:projected-calibration`, `cor:projected-layouts`, `cor:orthogonal-fixed`, `cor:internal-blindness` (Representation)

The containment and orthogonal-split hypotheses are stated as
`X = Z H` (`ContainedCalibration.contained_O_calibration`) and
`X = [Z H, X_W] T` with `T` invertible and `Zᵀ X_W = 0`
(`OrthogonalFixedCalibration.orthogonal_O_calibration`); invariance under the
coordinate change is `DesignReparametrization`. Both (GC) premises are derived,
leaving (PN). In `cor:projected-layouts`, "bounded operator norms of the true
random-coefficient covariances" is the Loewner bound `G₀ ⪯ K·I` on the
block-diagonal covariance (equivalent for block-diagonal matrices) and
"bounded average squared random covariates" is `Σ_ij Z_ij² ≤ K n`
(`projected_layouts`, `trace_le_of_le`). `cor:internal-blindness` has the (PN)
version `InternalBlindness.internal_O_blindness` and the bounded-grid version
`NestedBlindnessInternal.internal_O_blindness_bounded_grid`.

## 31. `prop:partial-gls`, `cor:within-dominance` (Representation)

`PartialGLS.partial_gls_correction` derives the within-block coefficient
formula from the actual GLS normal equations rather than the profiled
quadratic; the trace bound is `tr Δ_O ≤ tr(A^{-1/2} B A^{-1/2}) = tr(A⁻¹B)`.
`WithinDominance.within_dominance_GC` uses the literal restricted smallest
eigenvalue `ℓ̂_n`; for a deterministic design, `λ_min(A) ≥ cn` and
`‖X_W‖ ≤ C√n` are eventual bounds. The orientation paragraph (random centred
covariates) is the separate theorem
`WithinDominanceOrientation.orientation_WD`.

## 32. `lem:bounded-grid-radial`, `cor:balanced-random-coefficients` (Generalization and Representation)

In `BoundedGridMLREML.mlreml_bounded_grid_calibration` the premises
`r_n → ∞` and `d_n →_p 1` are derived from `rank(Z) = o(n)` and noise
consistency, and "the Gaussian statistic is nonzero almost surely" is weakened
to "degenerate columns have vanishing probability". The main-text corollary
`cor:profile-main` (= `cor:balanced-random-coefficients`) is
`BalancedProfileCorollary.balanced_random_coefficients` on the native complete
`L`-way design `X = 1_M ⊗ 1_s ⊗ B`, `Z_l = A_l ⊗ 1_s ⊗ B`, with `B` a fixed
`h × p` matrix of full column rank, distinct rows and `h > p`, random
coefficients with covariance `I ⊗ Γ_l` (not necessarily Gaussian, groups
uncorrelated), bounded `Γ_l` and `p Σ_l m_l = o(n)`.

## 33. `cor:nested-blindness`, O part (Generalization)

`NestedBlindness.nested_O_blindness` and `nested_O_blindness_intercepts` allow
unequal replication across subject groups and any law of the subject effects
with bounded second moments, independent of the Gaussian errors; `β = 0` is
allowed. The working family is either `{σ²I + γZZᵀ}` or the literal intercept
family `{tI + uZZᵀ}`.

## 34. `prop:conditional-size-bound`, `prop:projection-extensions`, `lem:relative-root-stability` (Representation)

`ConditionalSizeBound.actual_conditional_size_bound` states the bound for the
actual conditional primary kernel and iid actual Gaussian secondary references,
for every `η > 0` and every `B`. `ProjectionExtensions` states the zero-path
identity for weights in `col(Z)` for every estimate and outcome, and the oracle
independence for any independent random-effect law when `H_S P = 0`.
`RootStability.rootRatio_lipschitz` gives the explicit constant
`8(1 + log(b/c))` for `c ≤ C₀ ≤ b`, `‖H‖, ‖K‖ ≤ 1/2`, through a scalar
resolvent integral (no matrix-valued integration); the commuting case has
constant `√2`. With `tr C₀ ≤ κn` this is the `ℓ_n = log(en)` form.

## 35. `cor:data-driven-minp` (= main `cor:scale-main`), `prop:finite-grid-extension` (Representation and Generalization)

Parts (b) and (c) are `WeakRankCalibration.minp_fixed`, `minp_fixed_limsup_liminf`,
`minp_exchangeable`, `minp_atomless`, `minp_uniform`, `minp_growing` and
`minp_rankValid`. Their hypotheses are the corollary's statistic-level
consequences: convergence in law of the primary statistic vector (all bounded
continuous test functions) and conditional bounded-Lipschitz convergence in
probability of the secondary statistic-vector law to the same law, in the form of
`PValues.ks_conditional`, with continuous marginal limit cdfs. The fixed-B
statement is stronger than the paper's: the limiting rejection probability exists
and lies between `max{0,k+1−m}/N` and `k/N`. Growing B is stated as
`P(p̂ ≤ α) → α` for every `α ∈ (0,1)`, which is equivalent to `p̂ ⇝ Unif(0,1)`
since `p̂ ∈ (0,1]`. In `prop:finite-grid-extension` the centred Gaussian limit is
parametrised as `Aξ` (`centeredLaw_eq_factorLaw` shows that this covers every
centred Gaussian law, and `*_centered` give the covariance form), and
"nondegenerate" is "not almost surely zero at every scale"
(`factor_block_null_iff`). The conditional convergence of the secondary statistic
is proved on continuity sets in probability, because the mass-weighted root-CvM
map is not jointly Lipschitz in the masses and values.

## 36. `lem:relative-scale` and `eq:scale-convolution` (Representation; paper proof amended)

The written proof made the smooth replacement remainders locally uniform in
`λ`. The Lean proof writes `Ŵ_{λ_n} − Ŵ_{λ_0}` as a scale integral of the
`g`-weighted path, `g(z) = −zq(z)`, replaces the fitted ordering by the oracle
ordering inside `g` (Lipschitz, Cauchy–Schwarz with `‖Δ‖ = O_p(1)` from (V1)),
and bounds the oracle-ordering `g`-path by `C` times the indicator path with the
fitted marks. Only `O_p(1)` bounds are used, because `|log(λ_n/λ_0)| → 0`. The
written proof now follows this route. As in `thm:ordering-smooth`, the Lean
statements use deterministic design matrices and unconditional independence
(the fixed-design form of (V1)–(V3)); the conditional-on-design formulation for
random designs is not formalised separately. The relative scale is any positive
measurable function equal to `c/I_n` on `{I_n > 0}`. In the concrete O_S
secondary instance, (P0) is used as `‖σ̂⁻¹QXw‖₂ ≤ |κ|√n‖w‖_∞`, which the paper's
(P0) implies up to the factor `√q`. The quantile step allows every empirical
quantile convention satisfying the generalized-inverse inequalities
(`IsQuantile`), including the implemented order statistic. The `10⁹`
implementation cap is outside the lemma, as the paper states.

## 37. `cor:crossed-F`, `cor:crossed-quadratic-power`, `thm:omitted-crossed-power`, `cor:nested-blindness` (F part) (Generalization and Representation)

`ScalarF*` covers any number `L ≥ 2` of completely crossed intercept factors and
any replication `s ≥ 1` of the three profiles (the paper: two factors, one
observation per profile and cell), zero component variances, and any `β`; only
the relative-scale process limit (`relative_scale_limit`) needs `β ≠ 0`, which the
dense crossed model assumes (`β > 0`). Data-dependent scales and indicator flags
need only be positive almost surely. Process limits are stated in
`BoundedPath ℝ = ℓ∞(ℝ)`: the primary process converges in distribution, and for
each bounded continuous test function the conditional secondary expectation
converges in probability to the same limit; `secondary_bl` bounds the
bounded-Lipschitz distance by `‖Δ_n − Δ‖_∞`. No process limit is asserted for
indicators, as in the paper. In `thm:omitted-crossed-power` the row variance may
be zero (`u ≥ 0`; the paper assumes `u > 0`), and every global fit is identified
almost surely with the explicit pooled/unpooled optimiser; `z_{1−α/2}` in (LP) is
any `q` with `Φ(q) = 1 − α/2`; the intermediate limit
`Z_n/√m ⇝ N(0, τ²/(σ²+τ²))` is not stated separately. The F part of
`cor:nested-blindness` (`ScalarFNested`) holds for subject effects with any law,
with no moment or independence assumption, by a direct likelihood squeeze
(`noise_bounds`) instead of `lem:working-noise`. Its index type is the F chain's
native `Obs`, not `ThreeProfileDesign.Obs` of `NestedBlindness`; the designs are the
same but the two formalisations are not linked by an equivalence.

## 38. `thm:covariance-rate-F`, `thm:relative-boundary-F`, `cor:continuous-prediction-F` (Generalization and Representation)

`CovarianceRateF*` proves all three statements and the side claims of
`thm:covariance-rate-F` (indicator nondegeneracy under (SB), equivalence of the
observable fitted-kernel condition, the single-column exact limit). Bounded fixed
coefficients are not needed in S14/S15: the relative-scale perturbation depends
only on the scale-free ratio `|I(v̂) − I(ṽ)|/min(I(v̂), I(ṽ))`; they are used in
S10, as in the paper. Upper bounds on `t₀` and on the eigenvalues of `Γ_l0` are not
needed beyond `tr C₀ ≤ κn`. Any measurable symmetric covariance estimate with the
stated rate is allowed, not only ML/REML, as the paper remarks. The relative-scale
condition is stated for the central 90% range (upper minus lower implemented
quantile), as in the paper. `O_p(1)` and (SB) are written as "for every γ there is
δ > 0 with the probability eventually at most γ". Weak convergence of the
prediction distribution to a continuous law is pointwise empirical-cdf convergence
(uniform convergence is derived), and the density lower bound is a slope lower
bound on the limit cdf. (CE) uses the Euclidean norm of all entries of `Γ_l`
rather than `vech Γ_l` (equivalent up to a factor `√2`). The commuting hypothesis
is stated for all symmetric parameters, which is equivalent to commutation on a
neighbourhood because `C_θ` is affine in `θ`. The expectation bounds of
`lem:uniform-F-replacement` enter through the tail forms (entry 25).

## 39. `cor:data-driven-minp`, part (a), and the F secondary assertion of `lem:relative-scale` (Representation)

The vector of per-scale processes is represented as one path on
`JointScaleIndex.JointIndex J I`, isometric to `J → ℓ∞(I)` with the maximum of the
supremum norms. As for `𝔾` in the project's (E2) (entry 6), the joint limit is a
stipulated measurable candidate with tight scale components; joint tightness and
the identification of its components are proved, but the joint law is not
constructed from the joint finite-dimensional laws. Joint (O2) is not assumed
separately: the oracle part of joint (E2) supplies it. The secondary assertion
re-runs the project's conditional chaining theorem on the joint index, so its
hypotheses are the per-scale ingredients of `thm:secondary` plus joint (S3); joint
(S4) is derived and joint (S2) is not used. The joint index distance is
`2^{|J|}d(s,t)` within a scale and `+2` across scales, which absorbs the union
bound over scales in the fixed chaining constants. The statistic-level theorems
use a measurable primary statistic vector and the secondary statistic law as the
Markov kernel `L n ω = (ν n).map(…)`. The concrete instances use one smooth weight
per scale under the global (O3) or, for the estimated processes, the localized
(O3-L) (`JointScaleLocalized`); the F secondary relative-scale assertion
(`ScaleConvolutionSecondaryF`) needs the F form of (P0) only on the feasible event.
For the implemented statistics (`JointScaleImplemented*`) the per-scale conditions
of `prop:implemented-pvalues` are hypotheses, as in the corollary: the grid KS
statistic targets the supremum over the specified support with the coverage and
moduli of `lem:sampled-ks` (two-sided coverage is assumed, not derived from
`coverage_of_raw_cdf_convergence`); empirical root CvM uses the raw-cdf route with
uniform continuity of the limit paths in the cdf semimetric, or the
empirical-integration premise of the Euclidean route; the root CvM is the
upper-integral root statistic, equal to the normalized RMS `gridRoot` for
threshold-measurable paths, which are assumed; the stored RSS form is covered
through the identity of p-values (`pvalue_gridRSS_eq`). Measurability of the
implemented primary statistic vector, the Markov kernel of the secondary statistic
vector and continuity of the limiting marginal cdfs are hypotheses, inherited from
`WeakRankCalibration.minp_fixed`.

## 40. `F_C` in `cor:nested-blindness` and `thm:omitted-crossed-power` (Representation; paper proof completed)

`CholeskyWhitening` formalises the implemented structured Cholesky construction:
`R` upper triangular with positive diagonal and `RᵀR = I + ZλᵀZλ`,
`A = I + Zλ(I+R)⁻¹Zλᵀ` with `AᵀA = V`, and the whitener `A^{-T}`. The written
justification ("a diagonal random-space Cholesky factor, so the whiteners
coincide") omitted the step that `A` is then symmetric with `A ⪰ I` and `A² = V`,
hence the principal root by uniqueness; the Lean proof makes this step explicit
(`cholA_eq_sqrt`) and the written proof now states it. Triangularity and the
positive diagonal are used; an arbitrary `R` with `RᵀR = S` would not suffice.
`F_C` is defined (`CholeskyWhiteningF.fittedRankC`) only for the one-factor
intercept fits of these two results; nothing is claimed for crossed or
multi-factor fits, where `F_C ≠ F` in general. In Lean, reference pseudo-outcomes
for both `F` and `F_C` apply a square-root factor of the fitted covariance to an
`n`-dimensional standard normal vector; the implementation draws
`σ̂(ξ₀ + Zλξ₁)`, which has the same law but a different coupling. That equality
in law is not formalised, for `F` or for `F_C`. Within the implementation `F` and
`F_C` coincide on the same draws because the whiteners are equal
(`cholB_eq_inv_sqrt`).

## 41. `lem:crossed-fit`, `thm:dense-crossed` (Representation)

`DenseCrossed*` assumes `m, k ≥ 2` at every stage and allows a separate law at
each stage. Fits are arbitrary almost-sure global minimisers of the actual ML or
REML objective; a global fit exists with probability tending to one
(`DenseCrossedFitExistenceProb.fit_exists_probability`). The calibration and
process-limit theorems use a measurable selection of the fit through the
sufficient statistic `((I−R)y, ‖Ry‖²)`, which formalises "ties resolved using
these sufficient statistics"; the existence of a measurable selection is not
proved. The ML bounds are proved by coordinatewise monotonicity of the profiled
objective rather than by the interior score equations; the event and the
conclusion are the paper's. In part (i), (PN) is derived directly from the model
through a good event and a product law of large numbers
(`DenseCrossedPN.ordering_nondegenerate`), not from the positivity of the limiting
kernel diagonal. The kernel is defined in double-centred integral form and proved
equal to eq. (crossed-kernel) (`DenseCrossedKernelForm.crossedKernel_eq`); "positive
definite" is formalised as positive semidefinite on every finite set with a
strictly positive diagonal. In part (ii), primary convergence is outer weak
convergence because indicator paths are not Borel in `ℓ∞`; the statistic-level
convergence in law is ordinary. On the event `{I_n^a ≤ 0}`, whose probability tends
to zero, the process-level relative weight uses the scale 1 while the implemented
grid weights fall back to the indicator; the statistic-level theorem
(`DenseCrossedStatisticLimits.dense_crossed_statistic_limits`) concerns the exact
implemented statistics. One statistic type (KS or root CvM) is used for all columns
of a test, as for the minimum-`p` families of the paper. The root-CvM limit is the
upper integral against the raw limiting ordering law, which equals the integral for
measurable paths. The single-scale Monte Carlo test is the one-column case of the
symmetric minimum-`p` p-value, which equals the ordinary plus-one rank p-value
(for one column, `p_r ≤ p_0` holds exactly when `T_r ≥ T_0`, ties included).

## 42. `lem:radial-conditioning`, `thm:nested-smooth` (Generalization and Representation)

`RadialGeneral.radial_conditioning` uses the summary `((I−R)y, ‖Ry‖²)`, which
generates the same σ-field as the paper's `((I−R)y, ‖Ry‖)`. The weights may be any
measurable functions of the summary with values in `[0,1]` that are nested in the
threshold within each of the `J` families, which covers indicator and smooth
weights at any summary-measurable orderings and scales; the threshold sets are
arbitrary types. In `thm:nested-smooth` ML/REML is an approximate global optimiser
with vanishing normalised slack and a measurable selection through the likelihood
summary; the explicit closed-form fits are proved separately on events of
probability tending to one, and `m > 1` is required for the REML denominators. The
process limits are stated for fixed positive scales, jointly over finitely many,
on `J × ℝ` with an explicitly constructed stacked smoothed-cdf semimetric (the
paper does not name one); relative scales are covered by the calibration theorem,
as in the paper. Conditional convergence is bounded-Lipschitz convergence in outer
probability, as for `thm:secondary`. The limit variance is positive at every scale
and threshold (`nested_limit_nondegenerate`), which is stronger than the written
"for suitable t". The statistic-level assertions (`NestedSmoothStatistic*`) use the
model's `β ≠ 0` for nondegeneracy: at `β = 0` the limiting kernel vanishes
identically (`popKernel_beta_zero`). The root-CvM limit functional is the
1-Lipschitz (McShane) extension of `x ↦ (∫ x(j,t)² dρ)^{1/2}` to all bounded paths,
proved equal to `(∫ Z_j² dρ)^{1/2}` on the limit paths; atomlessness is obtained from
dimension-uniform anti-concentration of the conditional grid statistics transferred
through the conditional limit. The statistic-limit route covers fixed scales; the
relative-scale calibration clause is covered by `nested_smooth_calibration` through
(PN).

## 43. `prop:ml-reml` (general multi-level case) and main `thm:ml-main` (Representation and Generalization)

`MLREMLGeneral*` formalises the general multi-level case, which was previously
formalised only for the random-intercept and balanced crossed instances (Section 4
rows of `PROOF_MAP.md`). The model is in conditional-residual form `e = σSξ` with
`ξ ~ N(0, I)` and any factor `S` with `SSᵀ = V(θ)`, for a deterministic design.
The parametrisation is any linear `D_l(θ) = Σ_k θ_k E_{l,k}` with fixed symmetric
`E_{l,k}` (the "free entries" of the paper are the case of coordinate matrices), and
the bound on `‖∂_k V‖` is `z² Σ_{l,k} ‖E_{l,k}‖`. The second-order expansion of
`V ↦ V^{-1/2}` on `{V ⪰ I}` uses the Sylvester equation instead of the resolvent
integral of the written proof, with the same constants `1/2` and `3/8`
(`MLREMLGeneralMatrix.invSqrt_expansion`); the remainder of `θ ↦ H_S(θ)` uses exact
algebraic identities, with parameter differences in the `ℓ¹` norm. In part (b) the
Gaussian maximum bound for `|(A_k e)_i|` uses `‖A_k S‖ ≤ a‖V‖^{1/2}` instead of the
row-`ℓ¹` variance bound. (D_{1/2}) for `Xβ` is stated deterministically and
(D_{1/4}) for `y^{O_S}` in probability. The standing assumptions `σ̂ > 0` and
`rank X = p` are not used. For part (b) and the F process the general-family
theorems apply directly with the concatenated design; no separate multi-level
wrapper is stated. In `thm:ml-main` Conditions D and E are hypotheses in the form of
the estimated-process theorems; for finite `λ` the theorems
`MLREMLGeneralMainO1.ml_main_*_smooth_O1` assume only (O1)–(O2), deriving (O3-L)
from `prop:O3-sufficient`(d); there the (O1) limit is a distribution function for
every outcome, measurable at each point. The estimator rates remain hypotheses, as
in the paper, and the remarks that nested designs satisfy (B) remain written
arguments.

## 44. `lem:weighted-clt` and `thm:non-gaussian-F`: non-Gaussian observation errors (Generalization and Representation)

New results, added on 10 October 2026. The error vector at stage `n` has independent
coordinates with a common law `μ` (mean 0, variance `σ² > 0`); the laws may vary with
`n` as probability measures on a common space. `NonGaussianCLT.tendstoInDistribution_weighted_sum`
(and `_div`) prove the weighted central limit theorem through characteristic functions
and Lévy's continuity theorem, with negligibility stated as "for every ε > 0 eventually
every |a_{n,i}| ≤ ε"; `NonGaussianCLTEnergy.energy_quadratic_form_lln` proves the energy
law of large numbers for symmetric idempotent `R_n` with trace → ∞ and measurable
coordinates with a finite fourth moment. Part (a) of `thm:non-gaussian-F`
(`NonGaussianScalarFIID.nested_columns_fixed_level_iid`, `_growing_level_iid`) assumes only
the error law with a finite fourth moment, any law of the subject effects and actual
global ML/REML fits; the (OC) null with a growing number of rows is
`NonGaussianScalarFOCNoise.oc_null_columns_fixed_level_iid` / `_growing_level_iid`, under the
same assumptions. Part (b) (`NonGaussianScalarFIID.crossed_columns_*`) allows
cell-constant effects of any law, which may depend on the errors, and assumes noise
consistency `σ̂² →_p σ²` as stated. For additive crossed intercepts,
`NonGaussianScalarFCrossedEnergy.crossed_additive_columns_*` and
`NonGaussianScalarFCrossedIID.crossed_additive_columns_*_atomless` derive ML/REML noise
consistency from the residual-energy limit (proved from the error law), almost-sure
positive residual energy (proved for an atomless error law) and a factor-cost input;
`NonGaussianScalarFCrossedCost.crossed_additive_columns_*_iid` derive the factor-cost
input as well, so part (b) holds for ML/REML assuming only an atomless error law with a
finite fourth moment, additive intercepts of any law (possibly dependent on the errors)
whose average square is bounded in probability (implied by bounded second moments), a
nontrivial residual block at every stage (`hr`), and global fits. The probability of a zero fitted slope tends to zero for
every β, including β = 0 (`slope_zero_vanishes`), so the written proof needs no
continuity assumption on `μ`; the fitted rank equals the scalar experiment up to that
probability (`NonGaussianScalarFCrossed.probability_approx`).


## 45. `thm:non-gaussian-F-general`: F processes under non-Gaussian errors (Representation and Generalization)

New result, added on 10 October 2026. Part (a) is `NonGaussianOracle.nongaussian_oracle_whitened_indicator_limit`
(and `_of_negligible`, `_iid`), `nongaussian_oracle_whitened_smooth_limit`, and the mixed-model
forms `nongaussian_lmm_whitened_indicator_limit` / `_smooth_limit`, in which the residual is
`σ(ξ_ε + GΛ^{1/2}ξ_b)` with independent coordinates whose laws come from a finite family of
centred laws with unit variance and finite fourth moment. The ordering, the kernel `K` and the
domination remainder `ζ_n` are deterministic (no random environment), `K` need not be assumed
positive semidefinite (it is derived), and the finite laws are `FiniteGaussianLaws.finiteFamily K S`.
Negligibility is the column condition `max_j ∑_i |Γ_n(i,j)| = o(√N_n)` (or its threshold form);
it excludes levels with finitely many groups, so `cor:FO`'s Gaussian-case statement without a
restriction on the number of groups does not carry over. For smooth weights, (O3) is required
in the stronger form with increments of the smoothed ordering cdf (`mean w u`), which follows from
its uniform convergence; the canonical-metric form would need a Móricz-type maximal inequality.
Tightness uses fourth moments through dyadic chaining (`partial_sum_maximal_scaled`).
Part (b): (E2) is `NonGaussianReplacement.joint_E2_linear` (`_indicator`, `_smooth`); (E3) for finite λ
is `ordering_replacement_smooth_iid` (deterministic ordering, bounded design entries); (E4) is
`covariance_replacement_smooth_iid` / `_indicator_iid`, which need `K_n ≤ C N_n` for the mark
dimension; the indicator (E3) is `NonGaussianOrderingLinear.ordering_replacement_indicator_F_subexp`
under (D_{1/2}) and a Bernstein MGF bound (`NonGaussianOrderingBernstein.BernsteinMGF`), implied by a
finite exponential moment (`bernsteinMGF_of_integrable_exp_abs`) and satisfied by centred
exponential-family laws (`exists_bernsteinMGF_centred_tilted`); for F it needs (D_{1/2}) rather than
(D), because the Gaussian proof of `thm:ordering-indicator` uses the independence of `Πξ` and `Rξ`.
The coordinate maximum is `O_p(n^{1/4})` from fourth moments. The assembled estimated-process theorems
`estimated_whitened_smooth_iid` / `_indicator_iid` and their end-to-end forms
(`NonGaussianFComplete.estimated_whitened_smooth_complete`,
`NonGaussianFCompleteFamily.estimated_whitened_smooth_complete_fam` (finitely many laws, fourth moments),
`NonGaussianFCompleteRect.estimated_whitened_indicator_complete_rect`, the latter for the mixed model
`R = σSη` with rectangular `S`, `K ≤ C·N` and coordinate laws from a finite family) take the GLS
linearisation `√n d − Lη → 0`, convergence of the coefficient paths and the whitening expansion as
hypotheses, as in the Gaussian theorem; (E2) also needs convergence of the cross-covariances of the
process values with `Lη`, of `LLᵀ`, and negligible rows of `L`. The limit `(𝔾, T)` is constructed
jointly on `ℓ∞(I ⊕ q)` (`joint_functional_limit`), so the oracle limit used is its first marginal. Part (c) is the composition with the existing
secondary-process and p-value theorems, whose hypotheses concern fitted quantities and Gaussian
pseudo-outcomes only; no separate Lean theorem restates it.

## 46. `thm:non-gaussian-projected`: projected indicator processes under non-Gaussian errors (Representation and Generalization)

New result, added on 11 October 2026. The design is `NestedInterceptDesign` / `FinestBlockDesign`
(columns of `Z` constant within the finest fitted groups, every finest-group indicator in
`col(Z)`); `Λ` is positive semidefinite and `ΛS` arbitrary, so every `O_S`, including `O` and each
`O_l`, is covered. The errors are iid with a common law, independent of random effects of any
law (`IndepFun`); the growth conditions are those of the text (`hsmall`, `hbig`); no condition on
top-level units is needed because nothing is assumed independent across them.

Part (a) is `NonGaussianProjectedOracle.nongaussian_projected_oracle_indicator_limit` (explicit
leverage hypothesis `(Π_W)_ii ≤ C/N`), `NonGaussianProjectedOracleWithin.nongaussian_projected_oracle_indicator_limit_within`
(fixed design `[ZH, X_W]` with `Zᵀ X_W = 0`, bounded rows and a Gram bound, from which the leverage
bound is derived) and the abstract core `nongaussian_projected_core_limit` (any data independent of
the errors, any ordering map invariant under within-group permutations, marks σ⁻¹(δ − Wε) for a
symmetric idempotent `W` of leverage `O(1/N)` annihilating the group indicators). The process is the
written `W_n^R`, with marks `Rε/σ`; its conclusion has the form of the Gaussian `O_S` theorem
`LMMGlobalOracle.original_global_indicator_limit` (a measurable, tight limit with uniformly
continuous paths, finite laws `mixedFamily P K hK S`, so `K` may be random, and outer weak
convergence). (O2) is the Gaussian theorem's matrix form for the kernel `n⁻¹ sᵀ R s`. Deviation:
(O3) is assumed for the ordering-cdf increments, `|F_n(t_s) − F_n(t_v)| ≤ d(s,v)² + ζ_n` with
`ζ_n → 0` in probability, rather than for the projected canonical metric, because the
fourth-moment chaining runs over rank windows; it implies the Gaussian (O3) and follows from
uniform convergence of the ordering cdf to a continuous deterministic limit
(`NonGaussianProjectedOracleO3.o3_of_uniform_in_probability`), as the text states. The written
conditioning on group multisets is formalised by averaging over block permutations, which leave
the joint law of random effects and errors invariant.

Part (b) is `NonGaussianProjectedFitEnergy.fitted_projected_indicator_nested_energy_oracle` and
`_energy_band` (with the earlier forms `NonGaussianProjectedFitNested.fitted_projected_indicator_nested`
and `_nested_oracle`, in which the reference fit may not depend on the energy). Standardized iid
errors with `∫ exp(s|x|) dμ < ∞`; the reference fit `Θ(Z_d, Qy, ‖withinDev(Zb + σε)‖²)`, a measurable
function of invariant data with positive semidefinite covariance part (the energy is that of
`y − Xβ`, i.e. `‖Pε‖²`, which is permutation invariant; `‖withinDev y‖²` is not when `Q⊥Xβ ≠ 0`); the
rate `n^{1/2−κ}‖y̌ − U‖_∞ = O_p(1)` and (D_{1/2−κ}) in probability for the oracle ordering `U`; the
flip condition either as a count `F` with `F (log(2n+1)+1)/√n → 0` or, as in the text, as a
deterministic sup-norm bound `ρ_n` with the band count at radius `ρ_n` (`flip_count_of_band`);
and `σ/σ̂ → 1`. Hoeffding's bound for sampling without replacement is
`NonGaussianProjectedFitPermutation.perm_mgf_le` (a Doob martingale over positions with Hoeffding's
lemma). The ML/REML sentence of the theorem is
`NonGaussianProjectedFitCalibration.scale_ratio_mlreml` (via `NonGaussianProjectedFitNoise.noise_consistency_iid`):
iid errors with a finite fourth moment, `rank Z = o(n)`, and the candidate conditions
`log det(I + Z G* Zᵀ/σ²) = o(n)` and `E vᵀ C*⁻¹ v = o(n)` for the random-effect contribution `v`,
which the rank and trace conditions of `lem:projected-noise` imply at the true covariance. That
theorem is stated for `Fin`-indexed design columns; the end-to-end theorems below keep `σ/σ̂ → 1`
as a hypothesis, and their composition with it is a reindexing of columns that is not
formalised.

Part (c) is `NonGaussianProjectedFitMonteCarlo.fitted_ks_mc_calibration` (fixed `B`,
`⌊α(B+1)⌋/(B+1)`), `NonGaussianProjectedFitCalibration.fitted_ks_calibration` (ideal p-value)
and, for the implemented grid CvM statistic, `fitted_cvm_mc_calibration` and
`fitted_cvm_pvalue_uniform`. The secondary limit comes from the abstract
`SecondaryTransfer.conditional_secondary_limit` (`fitted_secondary_limit`); the implemented
secondary marks equal `Rξ` (`secondaryMarks_noise`). The Gaussian `secondary_projected_indicator`
is not used because it rebuilds the oracle from a Gaussian model. Hypotheses: (S3) (`hS3`) and the
fitted canonical-metric domination (`hdom`) for KS; for CvM the domination is derived from uniform
convergence of the fitted ordering cdf to a continuous limit, and tightness of the limit law and
continuity of the limiting CvM cdf are assumed. The symmetric minimum-p rule over several scales
is not composed, and the text does not claim it.

End to end: `NonGaussianProjectedComplete.lean` (namespace `NonGaussianProjectedFit`) proves
`nongaussian_projected_fitted_complete` and `_band` (the oracle hypotheses of (a) and the fitted
hypotheses of (b) give a limit with the properties of (a) to which the fitted process converges,
and sup|Ŵ − W^R| → 0), `nongaussian_projected_ks_mc_complete` and `nongaussian_projected_cvm_mc_complete`
(fixed-B calibration; in the CvM form (O3) and the secondary domination are derived from uniform cdf
convergence). The orthonormal factor of `Π_W` with entries `O(n^{-1/2})` is constructed from the row
and Gram bounds (`within_design_basis`), and the error law is rescaled to the oracle's
unstandardized form. The column type of `X_W` is fixed. Not formalised: smooth weights, random
slopes, crossed intercepts, bounded group sizes (excluded; see `rem:projected-skew`), and the
verification of the rate and flip conditions for actual ML/REML, which the text states as conditions.

## 47. `thm:exact-main` (Statistical Papers version): exact conditional calibration for arbitrary fixed designs (Representation and Generalization)

New main-text theorem of the Statistical Papers version, added on 11 October 2026; the
supplement's `prop:projected-sphere` (containment) and the exact alternative noted after
`prop:conditional-size-bound` are its special cases. Formal statement:
`ExactConditionalCalibration.exact_conditional_calibration_general`. The fit is any measurable
function of the summaries `(Πy, ‖Ry‖²)` giving a scale `σ̂` and, per diagnostic, a matrix `A_j`
with `A_j R = R` (satisfied by the actual F and O matrices, `ExactConditionalCalibrationFO`);
the reference marks are `σ̂⁻¹ A_j Πy + (‖Ry‖/σ̂) Rξ_b/‖Rξ_b‖`, i.e. `c_j + d√r Rξ_b/‖Rξ_b‖`. The
statistic is any measurable function of the summaries and the mark vectors, which covers
H-measurable orderings, scales and weights. Conclusions: the conditional law of the actual
statistic vector given the summaries is the reference kernel; the symmetric minimum-p rule is
conservative, `P(p̂ ≤ α | H) ≤ ⌊α(B+1)⌋/(B+1)`, conditionally and unconditionally, with
arbitrary ties; for a single column (`ExactConditionalCalibrationSingle`) equality holds when
the conditional law is atomless, and the minimum-p rule has the tie interval
`[(k+1−J)/(B+1), k/(B+1)]` for atomless columns. Representation choices: the radius is written
`‖Ry‖/σ̂` with Lean's total inverse, so `σ̂ > 0` is not needed; `W V̂ Wᵀ = I` is not used for the
F whitener, only `W R = R`; the containment and orthogonal-split reductions are proved as
`M.fst`-almost-everywhere kernel identities, and `contained_grid_reduction` recovers the
conditional-law conjunct of `SphericalCalibration.actual_spherical_calibration`. No rank, trace,
nondegeneracy, Gaussian random effects, global optimum or asymptotics are assumed, as in the text.

## 48. `cor:internal-blindness`: independence of the random-design component (Correction; paper amended)

Found on 11 October 2026 during the review of the Statistical Papers version. The written
corollary inherited from `lem:working-noise` the remark that no independence between `v` and
`ε` is required; that is true for the noise consistency of the lemma but not for the
calibration conclusion of the corollary, whose radial argument needs `Rε` independent of
`(I − R)y`. The formal statement `InternalBlindness.internal_O_blindness` has always required
`v` square-integrable and independent of the Gaussian errors; the written statement (Supplementary
Information and main-text Corollary `cor:blind-main`) now states these hypotheses.

## 49. `thm:projected-main`: second form without the rank and trace conditions (Extension; paper amended)

Added on 11 October 2026 after the round-2 review of the Statistical Papers version, which observed
that (R), `rank(Z) = o(n)`, fails for every design with bounded group sizes and random coefficients
at the finest level (the nested and three-level simulation designs have `rank(Z)/n → 0.42` and
`0.22`), so that main Theorem 8 as stated did not cover them. The written proof of Theorem 8 uses
(R) and (T) only through Lemma 6 (`σ̂² →p σ²`) and through `r → ∞`, with the radial factor
normalised by `r`. The formal route (`ProjectedRadialProcess.projected_radial_replacement`)
normalised the coupling by `n` and therefore used `rank(Z)/n → 0` directly;
`DimensionRadialCalibration` repeats the coupling with the `r`-normalisation and proves
`contained_O_calibration_consistent` and `orthogonal_O_calibration_consistent`: the conclusions of
Theorem 8 for a contained or orthogonally split fixed design under (PN), Gaussian errors independent of random effects of arbitrary law, `r → ∞` and
`σ̂² →p σ²`, for ANY fit that is a measurable function of the sufficient summaries (no
likelihood, rank, trace or random-effect moment hypothesis). The paper's Theorem 8 now ends with
this second form; Table 3 and the calibration paragraph of Section 7 cite it for the nested and
three-level designs, with `σ̂` consistency as the assumption that replaces (R) and (T) there. The
first form (likelihood fit, (R), (T)) is unchanged and still formalised by
`ContainedCalibration.contained_O_calibration`.

## 50. `thm:power`: the Cramér–von Mises clause is a written remark (Scope; paper amended)

Found on 11 October 2026 during the round-3 review of the Statistical Papers version. Main-text
Theorem 20 (`thm:consistency-main`) had a last sentence extending the consistency conclusion to the
Cramér–von Mises statistic; the supplement stated that extension only as a remark after
Theorem S11 with the smoothed grid measure and without proof, and the formal counterparts of
`thm:power` (`Consistency.primary_statistic_diverges`, `secondary_statistic_tight`, the
`consistency_*` theorems) are supremum-norm statements. The clause was removed from the numbered
statement and is now a remark after Theorem 20 and after Theorem S11, for a general probability
measure on the fitted grid, with its two-line proof (the L²(μ_n) norm of n^{-1/2} Ŵ is bounded
below by ‖m_n‖_{L²(μ_n)} minus the supremum error, and the CvM reference statistic is bounded by the
KS one, which transfers conditional tightness). It is listed among the written, non-formalised
arguments in Appendix B and Section S7.

## 51. Supplementary Information restatements for the condensed manuscript (Scope; no formal change)

Written on 11 October 2026 for `paper1_short/`. The condensed Supplementary Information restates
three results of the technical report so that no numbered statement of the submission depends on
an object that exists only in the report. (i) SI Theorem `thm:nested-smooth` (two-level nested
model) restates report Theorem 36 without its relative-scale clause, which needs the quantile
conditions of the report's Lemma 34 (`lem:relative-scale`); the SI statement keeps the fixed
finite scales, the single-scale rank size and the minimum-p bounds over fixed scales. The formal
theorem covers the full statement, of which the SI statement is a special case. (ii) SI
Proposition `prop:O3-sufficient` restates parts (a), (c) and (d) of the report's Proposition 13
as (a), (b) and (c); parts (b), (e) and (f) stay in the report with their formal counterparts.
(iii) SI Corollary `cor:projected-layouts` and Lemma `lem:bounded-grid-radial` are verbatim copies
of report Corollary 49 and Lemma 57, with the calibration theorem cited as Theorem 6 of the
paper. No hypothesis changed.

## 52. Main-text restatements aligned with their formal counterparts (Correction; paper amended)

Found on 11 October 2026 in the round-4 mathematical check of the condensed manuscript. (i) Theorem 7(iv)
of the main text (`thm:asymptotic-main`, counterpart `prop:implemented-pvalues`) stated the CvM clause
with uniform convergence of the raw ordering distribution to a continuous limit only; the formal statement
and the SI proposition also require the tight limit process to have uniformly continuous paths in the
semimetric |J(s) − J(t)|^{1/2}. The hypothesis was added to the main-text statement. (ii) Proposition 8(b)
(`prop:mean-main`) now says "at the true parameters", as the formal statement `MeanFunction` and the SI
proposition do. (iii) The written CvM remark after Theorem 9 now states the uniform concentration of the
oracle sum that the SI variant uses. No formal statement changed.

## 53. `thm:power`, `thm:consistency-main`: the implemented fitted-grid statistic and condition (P1-G) (Correction; paper amended)

Found on 12 October 2026. Main-text Theorem 9 (`thm:consistency-main`) concluded that "the Monte
Carlo test is consistent", and the statistic of that test is the maximum of the path over the fitted
ordering values (main-text equation (6), `K_n` in the Supplementary Information). The supplementary
theorem `thm:power` and its formal counterparts (`Consistency.primary_statistic_diverges`,
`pvalue_tendsto_zero`, `mc_pvalue_rejects`, the four `consistency_*` theorems) concern the whole-line
supremum, with the threshold `t_n` of (P1) an element of the index set. For indicator weights the
grid maximum equals the whole-line supremum (`lem:implemented-indicator`), so nothing was missing
there. For a finite smoothing scale the grid maximum can be smaller than the supremum, and
(P1)–(P3) do not imply that it diverges: the drift at `t_n` need not be visible at the fitted values.

Change. A new condition (P1-G), visibility on the fitted grid, is required when `λ < ∞`: there are
data-measurable fitted values `g_n` with `n^{-1/2}|Ŵ_n(g_n) − Ŵ_n(t_n)| →_p 0`. The main-text theorem
now concludes for the implemented statistic `T_{KS,n}`; the supplementary theorem keeps its
whole-line statement and adds that the same conclusions hold for `K_n`, for `λ = ∞` without further
conditions and for `λ < ∞` under (P1-G); the proof has a new paragraph. The same change was made in
the technical report (`simulations/report/sections/source-theory.tex`).

Formal counterpart: the new module `FittedGridConsistency` (14 theorems). `primary_grid_statistic_diverges`
gives the divergence of the grid statistic under (P1)–(P3) and (P1-G) for a data-dependent grid and
witness; `grid_tight_of_path_tight` transfers the conditional tightness of
`Consistency.secondary_statistic_tight` to the grid statistic, so reference tightness is derived and
not assumed; `grid_consistency_of_secondary`, `grid_consistency_projected_smooth` and
`grid_consistency_whitened_smooth` give the vanishing of the conditional `p`-value of the implemented
test for the paper's reference processes at a finite scale, and `grid_mc_pvalue_rejects` the Monte
Carlo conclusion. `primary_grid_statistic_diverges_of_attained` records that (P1-G) is not needed when
the grid attains the supremum. `lipschitz_visibility` is the deterministic inequality behind the
written sufficient condition for (P1-G).

Not formalised, and stated as written remarks: the Lipschitz constant `15λ/8` of the quintic weight
(its derivative is `−30λ(λx)²(1−λx)²` on `(0, 1/λ)`), and the equivalence, given (P3), of (P1-G) with
the same condition for the oracle path. The formal grid is any data-dependent family of `N m` points
of the index set; the fitted-value grid is the case in which their thresholds are the fitted ordering
values. The Cramér–von Mises variant (entry 50) is unchanged: its hypothesis is stated in the `L²`
norm of the grid measure, so visibility is part of it.

## 54. `thm:asymptotic-main`(iv): main-text restatement under named hypotheses (Scope; no formal change)

Date: 12 October 2026 (referee round 5, paper1_C).

Before. Part (iv) of the main-text theorem began "Suppose in addition that the limits are
deterministic and the limiting statistic has a continuous distribution function", without saying in
addition to what, without naming (O3) (part (iii) admits (O3-L)), and with the two Cramér–von Mises
routes joined by "or, for the statistic on the fitted grid", which made the first route (the smoothed
integral of `prop:pvalues`(ii), equal to the grid statistic only for `λ = ∞`) look like an
alternative for the same statistic.

After. "(iv) Under the hypotheses of (ii) and (iii), with (O3), suppose that the limits `F^a`, `K^a`
and `A^a` are deterministic, so that `U` is trivial, and that the limiting statistic has a continuous
distribution function, under the measurability conventions of Section S3. For KS, [unchanged]. For CvM
with indicator weights, suppose (O1), (S2), that `F^a` is continuous and that (O3) holds with
`ρ²_{0,a}(s,t) = |F^a(t) − F^a(s)|`; for a finite scale, suppose that the raw ordering distribution
converges uniformly to a continuous limit `J` and the limit process has uniformly continuous paths in
`|J(s) − J(t)|^{1/2}`." This is the hypothesis set of `prop:pvalues` (parts (i)–(iii)) and
`prop:implemented-pvalues` as formalised; the supplementary statements and the Lean theorems are
unchanged. The same round renamed the fixed-effect estimation error `d = β̂ − β` of the main text and
`d_n` of the supplement to `δ`, `δ_n` (the radial factor keeps `d`), restated "Theorem S27 discharges
every one of the conditions" as "establishes the conclusions of (ii)–(iv) directly" with a
step-to-condition map at the start of its proof, and restored the paragraph defining `U` and `G^a` to
Section S3.5 before the conditions that use it. No hypothesis of any statement changed.

## 55. Restructured paper (R marks, the exact test as the main result): coverage by instantiation (Scope)

Date: 16 October 2026 (branch `restructure-R`).

The paper now defines the marks of the `O`-type processes with `R = I − [X, Z][X, Z]⁺`, the
orthogonal projection onto `col[X, Z]^⊥` (the thesis's `P₁′`, `prop:thesis-projections` of the
technical report, the package's `LMM_P1`), in place of `P = I − Z Z⁺`; the exact test of
`thm:exact-main` is the recommended test for these processes, the Gaussian construction remains the
calibration of `F`, and the paper's numbered statements are Proposition 1 (`prop:finite-rank-main`),
Lemma 2 (`lem:orth-main`), Theorem 3 (`thm:asymptotic-main`), Proposition 4 (`prop:mean-main`),
Theorem 5 (`thm:consistency-main`), Lemma 6 (`lem:residual-space`, added in the round-6 revision: the
identities `V̂^{±1} R = R V̂^{±1} = R`, `V̂^{±1/2} R = R V̂^{±1/2} = R`, `Γ R = 0`, `M R = R M = R`,
`Ĥ_S R = 0`, `A R = R A = R` for `A = I + Z K Zᵀ`, and the likelihood split
`(y − Xγ)ᵀ V̂⁻¹ (y − Xγ) = (Πy − Xγ)ᵀ V̂⁻¹ (Πy − Xγ) + ‖Ry‖²`: `GLSProjections.combined_covariance`,
`inverse_fixes_combined`, `estimator_annihilates_combined`, `residual_fixes_combined`,
`predictor_annihilates_combined`, `DiagnosticDecomposition.sqrt_fixes_combined`,
`whitening_fixes_combined`, `GeneralProjection.residual_matrix_annihilates`,
`LikelihoodSummaries.profiled_quadratic_summary`, `ml_objective_summary`, `reml_objective_summary`),
Proposition 7 (`prop:exact-main`, now the `O`-type direction representation with a one-sentence `F`
part), Theorem 8 (`thm:exact-main`) and Corollary 9 (`cor:blind-main`, now exact and stated for
`v ∈ col[X, Z]`). The formulas of the `F` part (`A_F = A M`, `c_F`, `E_F`, `Σ_F` for any whitener with
`A V̂ Aᵀ = I` and `A R = R`) are the supplement's `prop:exact-F` (round 8), covered by
`ConditionalDiagnosticAssembly.general_conditional_representation` (the conditional laws, with the
symmetric root as the whitener of its fitted diagnostics; the primary marks of a general mark map
`A` with `A R = R` are `ExactConditionalCalibration.exact_conditional_calibration_general`),
`GLSConditionalLaw.corrected_joint_law`, `corrected_conditional_kernel`, the `SecondaryDiagnosticLaw`
lemmas (`E_F R = 0`, the independent replacement of the `Π ξ` component), and, for an arbitrary
whitener with `A V̂ Aᵀ = I` and `A R = R` (round 9, Referee A's finding 2),
`GeneralWhitenerGram.whitener_transpose_fixes` (`Aᵀ R = R`) and `general_whitener_secondary`
(`J_F R = R J_F = R`, `J_F J_Fᵀ = I − A X I_X⁻¹ Xᵀ Aᵀ` symmetric idempotent, `E_F E_Fᵀ = Σ_F − R`
positive semidefinite and at most `I − R`); the structured factor of the one-level implementation is
an instance.
The remark after Theorem 5 that its conclusions carry over to the exact test when `d = O_p(1)` is a
written argument without a formal counterpart (listed in S9). Dropped from the paper: `cor:exact-contained` (containment is
automatic for `R`) and `thm:projected-main` (its second form survives as supplement
`prop:gaussian-O`). Dropped from the supplement: `thm:nested-smooth`, `cor:projected-layouts`,
`lem:bounded-grid-radial`, `lem:working-noise`, `cor:internal-blindness`, `cor:nested-blindness`,
and the list of report results (former S11). Added to the supplement: `prop:minp-scales` (the joint
calibration over scales of the report's `cor:data-driven-minp`, stated with the scale replacement
through the convolution identity of `lem:relative-scale` as a proof step), `prop:ml-F` (the `F` part
of the report's `prop:ml-reml`(a), proof sketch), and `prop:gaussian-O`.

**Instantiation.** Every formal statement about the projected processes is stated for an arbitrary
design matrix `G` with `residualMatrix G` (`GeneralProjection`: the orthogonal projection onto
`range(G)^⊥`, no rank assumption), a nonnegative-definite relative covariance `Λ` and the predictor
`predictor G Λ ΛS` (for example `LMMOracle.residual_ordering_independent`, the oracle, estimated
and secondary theorems and `MeanFunction`). The `R` versions of Lemma 2, Theorem 3, Proposition 4
and Theorem 5 are the instances `G = [Z, X]`, `Λ' = diag(Λ, 0)`, `ΛS' = diag(ΛS, 0)`: the
covariance `I + G Λ' Gᵀ = I + Z Λ Zᵀ` and the predictors `H_S` are unchanged, and
`residualMatrix [Z, X] = R` (`GLSProjections.combinedProjection`). The exact results take `Z` and
`X` separately and are stated with `noiseProjection Z X = R` and `summary Z X = (Πy, ‖Ry‖)`
(`ExactConditionalCalibration.exact_conditional_calibration_general`, hypothesis
`A q j * noiseProjection Z X = noiseProjection Z X` on the mark maps): the `O`-type marks of the
restructured paper are the mark map `A = R` itself, so Proposition 7 (the direction representation,
`GLSConditionalLaw.actual_gls_residual_identity` for `R M = R`), Theorem 8 and Corollary 9 (the same
theorem with the random-effect vector `b` of arbitrary law; for `v ∈ col[X, Z]` of arbitrary law it
is applied with the random design `[Z, X]`, for which `noiseProjection [Z, X] X = R` and the summary
`(Πy, ‖Ry‖)` are unchanged, while the fit remains any measurable function of that summary) are direct
instances with no offset; the `F` part of Proposition 7 is the former statement unchanged. `prop:gaussian-O` is the
second form of the former `thm:projected-main` (`DimensionRadialCalibration.contained_O_calibration_consistent`
and `orthogonal_O_calibration_consistent`, any summary-measurable fit, `σ̂ → σ` and `r → ∞`)
instantiated with the design `[Z, X]`, under which containment holds trivially; its sufficient
condition is `MLPrediction.ml_noise_and_prediction_asymptotic` / `REMLPrediction.reml_noise_and_prediction_asymptotic`
(`lem:projected-noise`). `prop:minp-scales` is `DataDrivenRanks` (the finite-sample bounds),
`JointScale*` (joint limits from per-scale limits), `ScaleConvolution*` (the convolution identity and
the relative-scale replacement) and `WeakRankCalibration.minp_*` (the limiting rejection
probabilities). `prop:ml-F` is `MLREMLGeneralProposition.ml_reml_a_whitened_V123`,
`ml_reml_a_whitening_expansion`, `ml_reml_a_whitened_smooth` with `CovarianceReplacement.covariance_replacement_*`
and `OrderingReplacementAffine.ordering_replacement_indicator_affine` for `λ = ∞` (entries 19–21, 43);
the rates remain hypotheses as before. `thm:omitted-crossed-power` is unchanged (`ScalarFOC*`).

**Not formalised.** As before, the Cramér–von Mises variant of the consistency theorem stated
after it; the Lipschitz constant of the quintic weight in the remark on (P1-G) is a written
calculation. The main-text remark that `P ê = R y + ` a component in `col(P X)` fixed given the fit
(after Proposition 7) is `GLSCovariance.basic_projected_gls_cross_covariance` with
`TextFacts.cross_covariance_eq_zero_of_QX`.

**Pruning.** With the dropped statements the project proves more than the paper and the
supplement state. `pruning/closure.py` computes the transitive import closure of the modules behind
the kept statements: 428 of the 758 modules (95,919 of 195,546 lines) are needed; the 330 others
(`pruning/drop.txt`: the non-Gaussian theory, the dense crossed model, the omitted-slope
diagnostics, the nested worked example, the covariance-rate and boundary results for `F`, the
quadratic-alternative and paired-bootstrap material, the projected-layout and bounded-grid results,
the nested-blindness corollary) verify report-only or dropped statements. `pruning/prune.py --apply`
was run on 16 October 2026 after the full project had passed `./check.sh` (build, axiom audit of
7750 theorems, environment audit of 15650 declarations): it deleted the 330 modules and rewrote
the root import file; the proof-map rows of the pruned theorems (3332 names) were removed, the
coverage table of the restructured paper was added at the top of `PROOF_MAP.md`, and `audit.py`
now reads the theorem-like labels of `../main.tex` and `../sections/*.tex` instead of the
historical `source-baseline.tex`. The reduced project passes `./check.sh`: 428 modules, 95,919
lines, 4054 theorems audited, 2472 mapped names, all 38 labels of the paper and the supplement (after the round-8 additions `lem:residual-space` and `prop:exact-F`)
mapped, 7850 declarations in the environment audit. After the round-9 addition of
`GeneralWhitenerGram` (Proposition S-exact-F for an arbitrary whitener): 429 modules, 96,058 lines,
4057 theorems audited, 2475 mapped names, 7864 declarations (`check-pruned.log` of 17 October 2026).

**Recorded differences of the restructured statements.** (i) The formal proof of
`lem:projected-anticoncentration` (`GaussianUniformKS.uniform_ks_anticoncentration`,
`GaussianUniformCvM.uniform_cvm_anticoncentration`, `GaussianProjectedAntiConcentration.*`) is a
direct quantitative bound from lower and upper density bounds, whereas the written proof is a
compactness argument; the statements agree. (ii) `cor:blind-main` is stated for `v ∈ col[X, Z]` of
arbitrary law; the formal theorem takes the random part as `Z b` with `b` of arbitrary law and is
applied with the random design `[Z, X]` (see the instantiation paragraph above). (iii) The formal
counterparts of `prop:ml-F` take the route of the modules `MLREMLGeneralProposition` and
`CovarianceReplacement`: the fitted-ordering weights are handled by the ordering-replacement
theorems (first-order expansion for finite `λ`, the sign-pattern bound of
`OrderingReplacementAffine` under (D_{1/2}) for `λ = ∞`) applied to the marks `M_k V^{1/2} e^F`,
which is the argument indicated in the written sketch.

## 56. Diagnostic interpretation (19 October 2026)

The main text and supplement distinguish residual conditional moments from
the assumptions needed for calibration. The unnumbered interpretation
paragraph proves the familiar equivalence between zero conditional mean and
zero lower-half-line moments, and identifies the pooled observation used by
the mean function. This explanatory measure-theoretic argument is not a new
numbered, machine-verified theorem. The numbered mean-function proposition
now says that covariance errors contribute to its *mean function* through
ordering heterogeneity, rather than claiming that this is the only detection
mechanism. Its formula, hypotheses, proof and formal counterpart are unchanged.
No calibration theorem is broadened by this revision. The model states
independence of coefficient vectors across groups and levels explicitly;
the broader dependent-law robustness result is labelled as misspecification.
## 57. Mean-independent finite-grid F with outer-cluster calibration (19 October 2026)

The standalone note `../extensions/mean_independence/extension.pdf` introduces
a robust recalibration of a finite-grid F process. The existing manuscript's
Gaussian F theorem and exact O theorem are unchanged. The new reference uses
Gaussian multipliers on estimated, estimation-corrected outer-cluster scores.
Independent outer clusters can contain any finite number of nested levels
or crossings confined within the cluster; global crossed arrays are outside
the result.

`ClusterMeanCalibration.ks_calibrated` and `.cvm_calibrated` derive fixed- and
growing-reference rank calibration from iid centred L2 scores, a fitted
influence expansion, empirical L2 score accuracy, and nondegeneracy. CLT,
covariance consistency and conditional reference convergence are conclusions,
not convergence assumptions. `MeanIndependenceMoments` checks the conditional
mean-zero implication for bounded weighted moments. `ClusterMeanCLT`,
`ClusterCovariance`, and `ClusterScoreApprox` supply the probability steps.
The exact multiplier-law and plus-one-count identities are also checked.

The fit expansion and estimated-score accuracy are explicit regularity
assumptions. The note gives a smooth Taylor argument for these conditions;
it does not claim a new Lean proof of universal misspecified ML/REML
regularity, indicator-ordering replacement, or growing-grid tightness.
See the note's README for the complete scope and verification record.

## 58. Actual GLS correction under covariance misspecification (19 October 2026)

Theorem `thm:gls-cluster` is added to the supplement, without replacing the
main paper's F or O reference laws. Fourteen `GLSCluster*` modules contain
67 new named theorems. The final `GLSClusterValidity` results concern the
actual fitted residual primary and `(Khat-Bhat Lhat) residual` scores,
where `Bhat=Dhat Hhat^(-1)` is calculated from fitted design averages.

Both `RegularFit` obligations that remained assumptions in entry 57 are
now derived. Genuine iid LLN/CLT results, an actual quadratic Taylor bound,
exact GLS cancellation, empirical inverse continuity and pointwise
residual-mark bounds give the primary influence expansion and empirical
L2 accuracy. The empirical projection and its consistency are derived;
singular empirical design matrices are handled on events whose probabilities
vanish. Measurability of the primary and scores is derived from measurable
working matrices and fits. The existing multiplier-law and rank theorems
then give the actual plus-one KS/root-CvM rejection limits.

Formal `SmoothMark` hypotheses are deterministic local matrix Lipschitz and
quadratic Taylor bounds. `GLSClusterSmoothConditions` derives them from
bounded first derivatives with Lipschitz first derivatives, and derives that
Lipschitz condition from bounded second derivatives. The tangent coefficients
are evaluations of the derivative on the coordinate basis. The written
C2 formulation is the corresponding familiar sufficient condition, with
measurability of matrices and derivatives stated explicitly.

`GLSClusterDesignMean.all_moments_zero` proves that conditional mean zero
given the full design implies all raw and tangent zero moments. The nested
LMM paragraph uses mutually independent centred coefficient vectors for
distinct group/level labels; within-vector intercept/slope correlation is
allowed. Scalar ordering mean independence alone is not claimed sufficient
for the GLS shortcut. No correct covariance, orthogonal components or
Gaussian sampling assumption appears.

The finite cluster-size/design bounds, smooth fixed finite grid, nonsingular
population mean-design matrix and rate `sqrt(G) ||thetaHat-theta0||^2 -> 0`
are explicit. Neither universal misspecified ML/REML rates nor validity for
indicator weights, growing grids, few outer groups or global crossed arrays
is claimed. The code-level real formulas agree with the numerical follow-up;
floating-point execution and optimization are not formally certified.


## 57. Graph-calibrated F_G integrated into the paper (20 October 2026)

The supplement adds `prop:fg-identity` and `thm:fg-validity`.
Their sources are copied unchanged from general_structure_F_test at
0caf354 into extensions/graph_calibration; the audit script's default
library path is adapted to this repository. The end-to-end result is
FG.cvm_valid, for a fixed finite grid and positive CvM masses. Primitive
moment and fit-envelope conditions remain hypotheses. Neither arbitrary
ML/REML stability nor the concrete operator-norm sufficient-condition
reductions are newly claimed as mechanically verified. The original
nine numbered main-text results are unchanged.

## 58. Presentation and explicit measurability (20 October 2026, rounds 14–16)

The main paper presents the exact calibration before the detection and general
asymptotic results; theorem numbers change, while labels remain stable. The
full asymptotic conditions remain in the supplement. The statement map is
regenerated from the compiled labels.

The general-whitener clauses in `prop:exact-main` and `prop:exact-F` now explicitly
require the whitener to be measurable with respect to the likelihood summaries.
This was already required by `ExactConditionalCalibrationFO`, whose whitener
argument is a measurable function of the summaries (`W`, `hmW`). Algebraic
whitening identities alone do not imply this measurability. The exact theorem
also explicitly identifies its F offset as `c_F`; its calibration conclusion
is unchanged.

The indicator-weight proof sketch of `prop:ml-F` now takes a Gaussian union
bound over the deterministic affine-pattern class conditional on the design.
It no longer describes the marks as Gaussian conditional on the data-selected
pattern. It separately bounds the fixed-effect shift in the marks. This follows
the existing deterministic-pattern route in `OrderingReplacementAffine`.
No Lean source or primitive hypothesis is changed.

Interpretive corrections distinguish radial scale differences from a guaranteed
finite-sample direction of size distortion, retain the no-ties condition for
the two-sided minimum-p rank interval, and distinguish the finite-grid F_G
statistic from the original full-grid statistic. These do not enlarge the
scope of the formal calibration theorems.

## 59. F_G likelihood-to-calibration bridge (20 October 2026)

Corollary `cor:fg-ml-reml` supplies a conditional ML/REML alternative to
assuming the fitted-error envelopes in `thm:fg-validity`. Six new
`FGMLREML*` modules formalize the actual matrix likelihood derivatives,
profiled and auxiliary joint objectives, the GLS mean fit, linear/quadratic
score moments under the true coefficient law, likelihood-curvature parameter
bounds, coefficient Taylor envelopes and final fixed/growing-B CvM size.
`FGValidity` now splits `OracleExperiment` from `RegularExperiment`;
the latter's two fitted-error fields are constructed by the new bridge.
The prior validity theorem and reference algorithm are unchanged.

No correct working covariance, Gaussian true coefficients or orthogonal
covariance components are required. The score bias under misspecification
is retained, with a separate normal-cone lemma for a constrained comparison
value. Parameter consistency and stochastic fit envelopes are derived.
Likelihood localization/curvature and deterministic coefficient Taylor bounds
remain explicit, model-specific hypotheses, including changes of the fitted
ordering, grid, spans and graph inverse. The formal calculus uses matrix
directions; the identification of a chosen covariance parametrization with
those directions and of its diagnostic maps with the displayed coefficients
is recorded in the written statement and the existing reconstruction identity.
The result does not automatically certify arbitrary nested/crossed ML/REML
fits or the floating-point implementation. The written corollary is assembled
from the named constructors and final theorem in the graph proof map.


## 60. Nested, sparse and strong dense F_G design results (22 October 2026)

Added `thm:fg-bounded-degree` and `thm:fg-dense-strong`, retaining the same
primary process, fitted-value ordering, five smoothing scales, graph covariance
reconstruction and reference. No simulations or numerical test code were changed.

The bounded-degree result derives diagnostic coefficient bounds from absolute
working-matrix and inverse-normal envelopes; nested bounded outer blocks provide
a sufficient class. Sparse crossings may have a giant connected component but
need the stated summability. Spectral boundedness alone is not substituted for
summability. The likelihood curvature/localization condition remains explicit.

The strong dense result replaces a bounded inverse-normal condition by minimum
working-energy optimality of the actual reconstructed quadratic estimator. A
stable OLS-graph comparison and design balances bound its energy. Covariance
comparison transfers the result to the true law; the proof does not cover every
strong omitted slope outside the working span. Its score-equation route permits
mixed information rates through deterministic preconditioning. The score is
still the actual ML/REML derivative and remains linear plus quadratic; zero
lossDiff in `scoreEquationControl` is only an interface to the earlier radius
proof, not a constant-likelihood assertion.

New formal geometry includes graph counts, local leverage, the residual normal
expansion, absolute matrix-energy bounds, supported inverse reconstruction,
observation-coordinate remainder moments, minimum-energy optimality with literal
masked constraints, covariance domination, and stable comparison corrections.
`FGDesignAssembly` connects those moment/rate inputs and the fit constructors to
both fixed- and growing-B CvM conclusions. Identifying a covariance family with
its smooth coefficient maps and uniform envelopes remains a mathematical
regularity check, as in the previous ML/REML corollary; the formal theorem is not
a model-formula compiler or a universal stability theorem for numerical fits.

Corrected a pre-existing smoothness shortcut: empirical quantile knots are
Lipschitz, not generally differentiable in beta. `FGQuantileGrid` proves the
order-statistic/interpolated-quantile and range bounds, including ties, and derives
an augmented-coordinate fit envelope from the actual likelihood parameter bound.
The quintic weights only require second directional derivatives; the scalar
remainder inequality is formally derived from the existing second-derivative
calculus. No sorting-permutation derivative is assumed.


## Editorial reorganisation (2 November 2026)

Section 3 now treats exact conditional calibration for both projected and fixed-part processes; Section 4 collects blindness and power. The algorithm is in Section 2. The conditional-law proposition writes the radius as `norm(z_0)` instead of `d * sqrt(r)` and leaves Gaussian secondary covariance details in the comparison and supplement. These are algebraically equivalent presentations; no Lean theorem source changed.

The duplicate main-text oracle orthogonality lemma was removed; `lem:orthogonality` and `lem:modulus` remain in the supplement. The main consistency statement now explicitly names the Gaussian reference and includes the previously stated exact projected extension under `d = O_p(1)`. That extension is justified by the written conditional-tightness and radial-rescaling argument in the supplement, not by a new Lean theorem. It makes no consistency assertion for the exact fixed-part test. The generated statement map records this distinction and the updated main-text numbering.


## Power bound for the exact tests (11 November 2026)

Main-text Theorem 8 (`thm:consistency-main`) no longer states consistency for the working-Gaussian reference with a written extension to exact projected tests under `d = O_p(1)`. It now states a finite-sample bound for the exact tests: given the data, the probability that a secondary statistic reaches the primary one is at most `B C_T / (r tau_n^2)`, where `tau_n` is the excess of the primary statistic over the offset path divided by `sqrt(n)`, `C_T = 1` for root CvM and `1 + 8/pi` for KS. The supplement proves it in `lem:exact-secondary-moment`, `thm:exact-power` and `cor:exact-consistency`. These are written proofs with no formal counterpart; the supremum case cites the Sudakov-Fernique and Gaussian Poincare inequalities. The former condition `d = O_p(1)` is replaced by the deterministic bound `d^2 <= n/r` for a profiled error variance, and the exact fixed-part test is now covered through its offset path.

The working-Gaussian consistency theorem `thm:power` is unchanged in the supplement and keeps its formal counterparts, including `Consistency.primary_statistic_diverges`, which the new corollary uses for the growth of the primary statistic. No Lean source was changed.

Mentions of the within-block permutation calibration were removed from the manuscript; the retained permutation modules correspond to no statement of the paper.


## Formal counterparts of the exact power bound, the root-CvM variant and the joint corollary (15 November 2026)

The extension `exactpower/` (namespace `EP`) formalises statements that had written proofs only:
`lem:exact-secondary-moment`, `thm:exact-power`, `cor:exact-consistency` and main-text Theorem 8
(`thm:consistency-main`), the root-CvM variant of `thm:power`, and Corollary 5 (`cor:joint-main`).
No base module and no manuscript statement was changed. Differences between the written and the
formal statements:

- Statistics in `thm:exact-power` are seminorms on mark vectors (`Seminorm ℝ E`), which covers the
  supremum and root-mean-square statistics of linear paths. Part (i) assumes `Δ > 0` (the written
  case `Δ = 0` is vacuous) and takes the second-moment bound as hypothesis `hM` in `ℝ≥0∞` form; the
  moment lemma supplies it (`rms_moment_le`, `sup_moment_lintegral`). `power_bound_sup` and
  `power_bound_rms` compose the two for the actual draws `z_b = ‖z₀‖ Rξ_b/‖Rξ_b‖` with independent
  standard Gaussian `ξ_b`, any offset `c`, any response and any `σ̂ > 0` with `σ̂² ≥ ‖R y‖²/n`; the
  statistics are the seminorms `supSeminorm` (finite threshold set) and `rmsSeminorm` (any
  probability measure `μ`, Minkowski's inequality proved from Cauchy–Schwarz).
- Part (ii): `profiled_variance_ge` proves `ν σ̂² ≥ ‖R y‖²` from the likelihood split for the
  relative covariance `V = I + Z G Zᵀ`, any coefficient vector and any `0 < ν ≤ n`; `radius_sq_le`
  and `rate_le` give `d² ≤ n/r` and the rate form.
- Part (iii) is stated for `ScaleRankLaw.pvalue`, the symmetric minimum-`p` rule of the exact
  calibration theorem, with ties allowed.
- `lem:exact-secondary-moment`: `r` is `noiseDimension Z X = dim ran R`. The root-mean-square case
  allows any probability measure `μ` on the thresholds and requires the weights `t ↦ s_t` to be
  measurable. The supremum case is stated for a finite, linearly ordered threshold set that contains
  an anchor threshold with zero weights, for weights in `[0,1]` that are monotone in the threshold
  (as `σ_λ(y_i − t)` is); the written reduction of a countable set by monotone convergence and the
  addition of the anchor are not formalised. The two cited results enter as the named hypotheses
  `SudakovFerniqueBM` (Sudakov-Fernique inequality for `k ↦ ⟪v_k, ξ⟫` against `k ↦ B(F_k)` when
  `‖v_k − v_l‖² ≤ |F_k − F_l|`, with `E max_{[0,1]} B = √(2/π)`) and `GaussianPoincare`
  (`Var f(ξ) ≤ 1` for 1-Lipschitz `f`); they are cited theorems, not formalised. Square
  integrability of Lipschitz functions, the anchor inequality, the Lipschitz constant, the increment
  bound and the independence of length and direction (`polar_moment`) are proved.
- `cor:exact-consistency` and Theorem 8: `consistency_of_rate` gives the consequence under
  `r τ² → ∞` in probability, and `consistency_of_bound` the case `r → ∞` and `τ ≥ δ` with
  probability tending to one. Part (a) is formal for the supremum statistic through
  `Consistency.primary_statistic_diverges`; the grid statistic `K_n` at a finite scale under (P1-G) is
  not linked. Part (c) is `consistency_of_bound` with the offset condition as hypothesis. The
  conclusion is that the conditional probability of `{p̂ > 1/(B+1)}` tends to zero in probability;
  `unconditional_bound` gives the written `B C_T/(r δ²) + o(1)` form.
- Root-CvM variant of `thm:power`: the root statistic is `eLpNorm W 2 μ` (values in `[0, ∞]`), the
  condition `P{∫ m² dμ ≥ c} → 1` is stated as `P{‖m‖_{L²(μ)} ≥ √c} → 1`, the paths are assumed
  measurable in the threshold, and the conditional tightness of the KS secondary statistic is a
  hypothesis (it is the conclusion of `Consistency.secondary_statistic_tight` under (S0), (S1), (P0)).
- `cor:joint-main`: `joint_calibration` restates parts (1), (3) and (4) of
  `ExactConditionalCalibration.exact_conditional_calibration_general` for columns built from a
  process index and a measurable statistic of the summaries and that process's marks; the lower bound
  of `prop:finite-rank-main` under its no-ties condition is not restated.



## Exact-power extension, second round: whole-line KS statistic, grid statistic, joint lower bound, fixed-B root CvM (15 November 2026, evening)

The parts of the 15 November entry above that were left written are now formal in the extension
`exactpower/` (new module `EPKolmogorov`; additions to `EPSupTransfer`, `EPJoint` and `EPRootCvm`).
No base module and no manuscript statement was changed; the supplement's description of the formal
coverage (Section S-lean and the sentence closing the root-CvM paragraph of the section on
alternatives) was updated. Differences between the written and the formal statements:

- `lem:exact-secondary-moment`, supremum case. `sup_moment_comparable` replaces the linear order and
  monotone weights of `sup_moment` by pairwise comparable weight vectors (`s_k ≤ s_l` or `s_l ≤ s_k`
  coordinatewise); `sup_moment` is now its corollary. `sup_moment_finite` needs no anchor threshold:
  the zero weight vector is adjoined, which is comparable with every weight vector in `[0,1]^n`.
  `sup_moment_seq` treats a countable threshold set enumerated by a sequence (repetitions allowed):
  the finite maxima increase to the supremum and are bounded by `‖z₀‖`, so the bound passes to the
  limit by dominated convergence (the written proof says monotone convergence). The Sudakov–Fernique
  hypothesis is now needed for every finite index set (`SudakovFerniqueFinite`, still a cited
  theorem, not formalised).
- Whole-line KS statistic. For weights `σ(u_i − t)` with `σ` nonincreasing, with values in `[0,1]`
  and left-continuous, the path is right-continuous in `t` (`path_right_continuous`) and its
  supremum over `ℝ` equals its supremum over the rationals (`sup_real_eq_sup_rat`); this is the formal
  counterpart of the written remark that a path is continuous for `λ < ∞` and takes finitely many
  values for `λ = ∞`.
  The indicator weight and every continuous weight, in particular the quintic weight
  `QuinticSmoothing.weight`, satisfy the conditions (`indicator_left_continuous`,
  `indicator_antitone`, `indicator_bounds`, `weight_left_continuous`, `quintic_left_continuous`).
  `ks_moment` gives `E T_KS(w_z)² ≤ (1 + 8/π) d²` and `power_bound_ks` main-text Theorem 8 for the
  whole-line statistic, as the seminorm `ksSeminorm` of the mark vector.
- Grid statistic `K_n`. `power_bound_finite` is Theorem 8 for the supremum over any finite threshold
  set (no order, no anchor), which includes `K_n` at every scale. `exact_consistency_grid` is
  `cor:exact-consistency` (a) for `K_n` under (P1)–(P3) and (P1-G), through
  `FittedGridConsistency.primary_grid_statistic_diverges`; the grid is any data-dependent finite set of
  thresholds, the fitted ordering values being a special case.
- `cor:joint-main`, lower bound. `iid_minp_lower` (an instance of
  `WeakRankCalibration.minp_exchangeable`) gives `P(p̂ ≤ α) ≥ max{0, ⌊α(B+1)⌋ + 1 − J}/(B+1)` for
  `B + 1` independent rows with a common law, `0 ≤ α < 1`, when the statistics of each column are
  almost surely pairwise distinct. `joint_lower_bound` states it conditionally on the summaries, for
  the reference kernel and for the implemented Gaussian draws, under that no-ties condition for the
  given summaries; `joint_lower_unconditional` states it unconditionally when the condition holds for
  almost every value of the summaries.
- Root-CvM variant of `thm:power`, Monte Carlo `p`-value with fixed `B`. `rootCvm_mc_rejects`: under
  the hypotheses of `rootCvm_consistency`, at every level `α` with `α(B+1) ≥ 1` the conditional
  probability of `{p̂ > α}` tends to zero in probability, through `Consistency.mc_pvalue_rejects`;
  the Monte Carlo `p`-value is computed from the real values of the (finite) root statistics.

Further claims with written proofs only, formalised in the same round (new modules
`EPMeanIndependence` and `EPTightness`; additions to `EPAssembly`, `EPKolmogorov` and `EPJoint`):

- The numerical example after `prop:finite-rank-main` (`B = 999`, five scales, level `0.05`,
  interval `[0.046, 0.050]` under the no-ties hypothesis): `minp_example_B999`, for independent rows
  with a common law of the five-column statistic vector.
- The remark after `thm:exact-power` (exact second moment of a root-mean-square statistic):
  `rms_moment_eq` gives `E T(w_z)² = d² ∫ n⁻¹ s_tᵀ R s_t dμ(t)` for the draws `z = ‖z₀‖ Rξ/‖Rξ‖`
  (any `0 ≤ ‖z₀‖`, any probability measure `μ`, measurable weights in `[0,1]`), and
  `power_bound_rms_exact` part (i) with this value in place of `C_T d²`.
- The minimum-`p` sentence of Theorem 8 for the actual exact draws: `power_bound_minp`, for columns
  given by seminorm statistics `T_j` with offsets `c_j` and the same draws, `P(p̂_dd > J/(B+1))` is at
  most the bound `B C/(r τ²)` of any one column with second moment at most `C d²`; with
  `J ≤ α(B+1)` the consistency statement follows from `consistency_of_rate` as for one column.
- Theorem 8 for ML and REML fits: `profiled_sigma_ge` states the hypothesis `σ̂² ≥ ‖R y‖²/n` of the
  power bounds for `σ̂² = ν⁻¹ (y − Xβ)ᵀ V⁻¹ (y − Xβ)`, `V = I + Z G Zᵀ` with `G` positive
  semidefinite, any `β` and `0 < ν ≤ n`.
- The discussion of (P1-G) in the supplement section on the conditions: the derivative
  `−30λ(λx)²(1 − λx)²` of the quintic weight on `(0, 1/λ)` (`quintic_deriv_formula`), its Lipschitz
  constant `15λ/8` (`quintic_lipschitz`; formerly a written calculation, see the `thm:power` rows of
  `PROOF_MAP.md`), the visibility bound (`quintic_visibility`), the sufficient condition
  (`p1g_of_quintic`: `λ|g_n − t_n| → 0` in probability and `n⁻¹ Σ_i |ê_i| = O_p(1)`, with `O_p(1)` in
  the form "for every `η > 0` there is `M > 0` with `P{n⁻¹ Σ_i |ê_i| > M} ≤ η` eventually"; the scale
  may depend on the data), and the equivalence of (P1-G) for `Ŵ` and for `W*` given (P3)
  (`p1g_transfer`).
- The paragraph on conditional moments in the supplement section on the mean function:
  `mean_independence_iff`, `E(U | T) = 0` almost surely if and only if `E{U 1{T ≤ t}} = 0` for every
  `t`, for integrable `U` and measurable real `T` on a probability space (conditional expectation
  given `σ(T)`). The sentence that the same argument applies conditionally on the design is
  `mean_independence_cond_iff`: for a sub-σ-algebra `𝒟`, `E(U | σ(T) ∨ 𝒟) = 0` almost surely if
  and only if `E{U 1{T ≤ t} | 𝒟} = 0` almost surely for every `t`.
- The paragraph on the form of conditional tightness after the proof of `thm:power` (new module
  `EPTightness`): `exp_score_not_tight`, for a score with conditional law `N(0, V)`, `V ∼ Exp(1)`
  (`expMeasure 1`), `0 < ε < 1` and every `R`, `P{P^#(|T^#| > R) > ε} > 0`. The statement that this
  probability is a constant is by construction (no sample size enters); that `V` has a tight law is
  not restated.
- Still written: the cited Sudakov–Fernique and Gaussian Poincaré inequalities (named hypotheses).
- Documentation only: the `PROOF_MAP.md` row of Theorem 4 (`thm:exact-main`) now names the formal
  counterparts of its minimum-`p` lower bound, `ExactConditionalCalibrationSingle.minp_pvalue_interval`
  for the reference law and `joint_lower_bound`, `joint_lower_unconditional` for the actual
  experiment (with the columns of one process).

## Audit of assumed hypotheses (16 November 2026)

No statement changes. Every Prop-valued hypothesis of the formal theorems that `PROOF_MAP.md`, the
statement map and `sections/si-lean.tex` present as counterparts of manuscript statements (the 32
main theorems of `exactpower/` and the 27 base theorems cited for Lemma 1 to Theorem 8 of the main
text; 294 occurrences) was classified as a cited theorem (10 occurrences of the three named
hypotheses `SudakovFerniqueBM`, `SudakovFerniqueFinite`, `GaussianPoincare`), a printed condition
of the manuscript (119), a step proved in writing and assumed formally (21) or a definitional or
technical input (144), and checked for faithfulness and satisfiability (section "Audit of assumed
hypotheses (16 November 2026)" of `exactpower/README.txt`).

- The three cited hypotheses are implied by their sources under the hypotheses the formal theorems
  supply (finite index sets, universal constants `sqrt(2/pi)` and `1`, integrability formal) and
  hold on `R^1`: new module `exactpower/lean/EPAudit.lean` (namespace `EP.Audit`) proves them there
  and proves that the hypothesis bundles of the power bounds of Theorem 8 (with both cited
  hypotheses), of `exact_consistency_ks`, of the exact calibration theorems (Theorem 4,
  Corollaries 5 and 6, Proposition 2) and the no-ties and atomlessness conditions can be satisfied
  in a one-observation instance; the remaining bundles have written instances.
- All 21 assumed steps are discharged by formal theorems (moment bounds and `d² ≤ n/r` composed in
  `power_bound_of_moment`; `σ̂² ≥ ‖R y‖²/n` by `profiled_sigma_ge`; the power bound in the
  consistency corollaries by the power bounds for each data set, an instantiation not mechanised;
  conditional tightness by `Consistency.secondary_statistic_tight`; `A R = R` by Lemma 1).
- The no-ties premise of `joint_lower_bound` fails in the one-observation instance (the reference
  law is a two-point law) and holds for `r ≥ 2` by a written argument; this is a property of that
  instance, not of the statement.
- Check: 11 modules, 181 named declarations, axioms `propext`, `Classical.choice`, `Quot.sound` only
  (`../validation/lean-exactpower-20261116-audit.txt`).

## Assembled statements (27 November 2026)

No manuscript statement and no existing Lean module changed. Thirteen modules were added to
`exactpower/lean/` (`EPActual`, `EPHomogeneous`, `EPExact*`, `EPRate*`). Each printed statement now
has a Lean theorem, or one per part, with the printed hypotheses and the printed conclusion; until
this date several statements were covered by theorems for the steps of their proofs, combined in
writing. Points of form of the new theorems:

- Theorem 4, Corollaries 5 and 6: stated for the marks `R y` with `R = I − [X, Z][X, Z]⁺` and for
  `F` with a whitener `W` such that `W R = R`; `A R = R` is derived, not assumed. Equality of the
  rejection probability is stated under atomless conditional laws of the statistics. Corollary 6:
  `y = Xβ + v + σε` with `v` almost surely in `col[X, Z]` and independent of `ε`.
- Proposition 2: the whitener satisfies `W V̂ Wᵀ = I` and `W R = R` (both proved for the symmetric
  inverse root); `σ̂ > 0`.
- Theorem 8, S4, S6: ML and REML through the profiled variance with any divisor `0 < ν ≤ n`; the
  unconditional probability is taken under the product of the law of the data and the law of the
  `B` Gaussian vectors, and the measurability of the rejection event is a hypothesis; weights are
  nonincreasing, left-continuous and take values in `[0, 1]` (both printed weights).
- S3: the supremum over any set of thresholds, constant 2.
- S5: (P0) in its printed operator-norm form; for the grid statistic with indicator weights the
  primary path is the indicator path of the fitted ordering values and the grid is that set of values.
- S7: fixed design; (a) with injective fitted values for the equivalence.
- S10: a general real process with sub-Gaussian increments with respect to a semimetric dominated by
  a distribution function, on a countable index set or one with finitely many patterns.

