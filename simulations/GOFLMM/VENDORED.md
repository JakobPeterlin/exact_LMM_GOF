Vendored from GOFLMM.jl, branch `perf/fused-pipeline` (the row-blocked evaluation of the test,
uncommitted working tree of 2026-10-04 on top of `paper` commit b6463519abe5a97c922a40fde3cc4502591d6dc3),
plus the extension of 2026-10-04 made here and copied back to that working tree: several
smoothing scales per test on the same secondary processes, scales relative to the ordering
interval of each process (`relative=true`, λ = c/I) and the data-driven scale (`p_adapt`).
The two copies are identical apart from this file (.DS_Store and .vscode are not included).

History: exported from commit e67af4e (2026-09-25) and fixed here; the fixes were committed to
the paper branch as 5366b6c and e20e1d8. Updated to 4c664d0 (2026-09-26): the square-root factor
from the blocked Cholesky factor and one-pass KS/CvM statistics. Updated to e23ed66 (2026-09-27):
@turbo kernels, tiled transpose_add!, one-pass moment updates. Updated to b646351 (2026-09-27):
gof(gof, lmm, λ), one test workspace for all λ. The p-values are unchanged. Updated to the
fused pipeline and extended (2026-10-04): the indicator-weight p-values of the smoke test are
identical to those of the first implementation (same seeds, same draws).

Updated 2026-10-11 from the revalidated copy `../paper1_B/numerical/GOFLMM` (the package state
behind the paper's application tables): `random_effects.jl` and `processes.jl` evaluate exactly
repeated design rows (and repeated random-design rows within a group) in one fixed coefficient
order (`canonicalize_duplicate_fits!`), so that identical rows receive identical fitted values and
structural ties are not split by BLAS blocking (unique rows keep the previous arithmetic);
`pipeline.jl` uses the unchanged prefix kernel when there are no ties; `lmm.jl` takes the fixed
design from `MixedModels.fullrankx` (correct for rank-deficient X, identical otherwise) and accepts
`whitening = :cholesky` (default, the F_C of the paper) or `:symmetric` (the principal root,
`principal_root.jl`); `gof.jl` passes the keyword through. Checked with `scripts/check_vendored.jl`:
the kb07 p-values of the package now reproduce `data/exp_pro/application/kb07.csv` in all 144
nondegenerate cells (before the port, 6 cells differed because the eight F cell means were split
into 10–13 floating-point values), and replicates of the paper configuration are bit-identical to
the stored chunks.
