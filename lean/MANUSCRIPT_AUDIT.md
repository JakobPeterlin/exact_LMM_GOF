# Paper 1 manuscript and Lean audit

Every numbered statement of the paper (Lemma 1 to Theorem 8) and of the supplement (S1 to S10) has a Lean theorem, or one theorem for each of its parts, that states the printed conclusion under the printed hypotheses. The statement index is the first table of [PROOF_MAP.md](PROOF_MAP.md), "Current manuscript (27 November 2026): statement → Lean theorem". The table for the statements of the paper is also printed in the supplement; it is generated from that table by `scripts/statement_map.py`.

## Where the theorems are

- Base library `ResidualProcesses/`: the residual-space identities (Lemma 1), the rank bounds (Proposition 3), the general exact calibration theorem and the conditional law of the marks, the mean-function identities, the consistency theorems for Gaussian draws (S5) and the auxiliary lemmas (S2, S8, S9).
- Extension `exactpower/lean/`, modules `EPExact*`: Proposition 2 (`EPExactLaw`), Theorem 4 and Corollaries 5 and 6 with the marks `R y` (`EPExactInstances`), Proposition 7 and S7 (`EPExactMean`, `EPHomogeneous`), S1 (`EPExactSecondary`), S10 (`EPExactAnchored`).
- Extension, modules `EPRate*` and `EPActual`: Theorem 8, S3, S4 and S6 for the actual rotations, for ML and REML fits (`EPRateML`), in the unconditional form (`EPRateJoint`, `EPRateColumns`), with the constant 2 for the supremum over any threshold set (`EPRateMoment`) and in the form of S4 (i) and (iii) (`EPRatePower`).
- The other modules of the extension hold the steps (`EPPower`, `EPMoment`, `EPOrderedKS` and the modules it imports, `EPRootCvm`, `EPJoint`), the claims of the running text (`EPKolmogorov`, `EPMeanIndependence`, `EPTightness`) and the satisfiability witnesses (`EPAudit`).

## Points of form

The differences between a printed statement and its Lean theorem are differences of form; they are listed in the section "Formal verification" of the supplement and, statement by statement, in `PROOF_MAP.md` and `STATEMENT_CHANGES.md`. The main ones: designs are fixed matrices; a fit is a measurable function of the summaries; statistics are functions of the mark vector; the unconditional rejection probability is taken under the product of the law of the data and the law of the Gaussian vectors, with the measurability of the rejection event as an input.

No theorem needed for a statement of the paper assumes a result of the literature. The modules `EPSup`, `EPSupTransfer` and parts of `EPAssembly` and `EPKolmogorov` contain an earlier comparison argument for the supremum statistic under the named hypotheses `SudakovFerniqueBM`, `SudakovFerniqueFinite` and `GaussianPoincare`; the statements of the paper do not use it.

## Check

Run `make lean` from the paper folder (it builds the base library with Lake and then runs `lean/exactpower/check_proofs.py`). The latest record of the extension check is [validation/lean-exactpower-20261127.txt](../validation/lean-exactpower-20261127.txt). Earlier records and the history of the formalisation are in `README.md`, `exactpower/README.txt` and the dated sections of `PROOF_MAP.md`; the numbers of statements in those historical sections are those of earlier versions of the manuscript.
