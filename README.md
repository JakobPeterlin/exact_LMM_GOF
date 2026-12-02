# Exact conditional calibration of residual processes in linear mixed models

Jakob Peterlin, Institute for Biostatistics and Medical Informatics, Faculty of Medicine, University of Ljubljana

This repository holds the sources of the paper and of its Supplementary Information, the code and stored results of its simulations and data analyses, and the Lean 4 project that checks its proofs.

The paper concerns cumulative residual tests for fitted linear mixed models, which sum residuals in the order of a fitted prediction and compare their path with simulated paths. It gives a calibration that is exact at every sample size: under independent homoscedastic Gaussian errors, the residual projected off all fixed and random design columns has a uniform direction, given its length and the response component inside the design span, so that rotating the projected residual reproduces the conditional law of the observed path. The paper also gives a finite-sample power bound, compares rotations with Gaussian draws in simulations with 6 to 1261 residual degrees of freedom, and analyses two small classical data sets.

The asymptotic theory of these tests, with Gaussian draws and unit multipliers, is developed in the companion paper, "Asymptotic calibration of projected residual processes in multilevel linear mixed models" ([arXiv:2611.40802](https://arxiv.org/abs/2611.40802)), whose repository is <https://github.com/JakobPeterlin/multi_level_LMM_GOF>.

## Layout

| Path | Content |
| --- | --- |
| `main.tex`, `supplement.tex`, `sections/`, `tables/`, `figures/`, `refs.bib` | LaTeX sources of the paper and the Supplementary Information |
| `main.pdf`, `supplement.pdf` | the compiled documents |
| `Makefile`, `scripts/` | build and check scripts for the documents; `statement-map.md` lists the Lean theorems behind each numbered statement of the paper |
| `simulations/` | Julia project: the implementation of the tests (package `GOFLMM` 0.1.0 in `simulations/GOFLMM/`), the pinned Julia 1.12 environment, the scripts and the stored summaries of the runs |
| `lean/` | Lean 4 project with its check scripts; `lean/PROOF_MAP.md` records how the Lean theorems correspond to the statements, and `lean/exactpower/` holds the theorems for the numbered statements, the power bounds and the joint test |
| `validation/` | logs of the Lean checks |

## Building the documents

```sh
make all
```

This runs `latexmk` (pdfLaTeX and BibTeX) on both documents, regenerates the statement map and runs `scripts/check_build.py`, which reports unresolved references, page counts and the numbering of the statements. It needs a TeX distribution with `latexmk`, Python 3 and `pdftotext`.

## Simulations and data analyses

`simulations/README.md` lists, for each result of the paper, the scripts and the stored results, and gives the commands. The environment is installed with

```sh
cd simulations
julia +1.12 --project=. -e 'using Pkg; Pkg.instantiate()'
```

From the root of the repository:

- `make small-studies` recomputes the two small studies of the application section (gasoline yield and rat growth) and their figure;
- `make calibration-figures` rebuilds the calibration figure from the stored rejection counts, and `make check-calibration-data` verifies the checksums of its sources;
- `make application-process-figure` rebuilds the process figure of the response-time analysis in the supplement.

Simulated data are reproducible from the seeds recorded in the scripts. Raw simulation output is not stored; the summaries in `simulations/data/exp_pro/` are.

## Checking the Lean proofs

The project uses the toolchain `leanprover/lean4:v4.35.0-rc2` (file `lean/lean-toolchain`) and Mathlib at revision `c7765f47afb820bd2999764f62969e3fb42d7214` (file `lean/lake-manifest.json`). Lake downloads Mathlib and its dependencies; `lake exe cache get` fetches the compiled Mathlib files so that Mathlib is not rebuilt.

```sh
cd lean && lake exe cache get && cd ..
make lean
```

`make lean` builds the project, audits every theorem and every compiled declaration for the axioms it depends on, checks that every statement label of the manuscript is in the proof map, and compiles and audits the modules of `lean/exactpower/`. The section "Formal verification" of the Supplementary Information describes what is verified.

## Data

- The gasoline data of Prater (1956) are distributed as `petrol` with the R package `MASS`; `simulations/scripts/small_studies.jl` reads them through `RDatasets.jl`.
- The rat weights of Box (1950) are those distributed with Fitzmaurice, Laird and Ware, *Applied Longitudinal Analysis* (2nd ed., 2011); they are stored in `simulations/data/external/box1950-rats.csv`, with a source note in `simulations/data/external/README.md`.
- The `kb07` data of Kronmüller and Barr (2007), used in the supplement, are distributed with the Julia package `MixedModels.jl` (data release `MixedModelsDatasets`, OSF project `a94tr`).

The Data availability section of the paper states no licence for these data sets.

## How to cite

Peterlin, J. (2026). *Exact conditional calibration of residual processes in linear mixed models*. arXiv:2611.40832. <https://arxiv.org/abs/2611.40832>. Code and Lean proofs: <https://github.com/JakobPeterlin/exact_LMM_GOF>.

## Licence

The code is licensed under the MIT licence (`LICENSE`). The text of the manuscript, the figures and the PDFs are licensed under CC BY 4.0 (`LICENSE-text.md`). The Springer Nature template files and the third-party data and packages included for reproducibility keep their own licences.
