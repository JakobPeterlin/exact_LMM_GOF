# The paper and the supplement read each other's .aux through xr (prefixes S- and M-); hence two
# passes of each.
.PHONY: all main supplement supplement-again main-again map check lean clean
all:
	mkdir -p build
	python3 scripts/format_supplement_tables.py
	$(MAKE) supplement
	$(MAKE) main
	$(MAKE) supplement-again
	$(MAKE) main-again
	$(MAKE) map
	$(MAKE) supplement-again
	$(MAKE) main-again
	$(MAKE) check
supplement:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error supplement.tex > build/supplement-build.log 2>&1 || (tail -40 build/supplement-build.log; exit 1)
supplement-again:
	latexmk -g -pdf -interaction=nonstopmode -halt-on-error -file-line-error supplement.tex > build/supplement-build.log 2>&1 || (tail -40 build/supplement-build.log; exit 1)
main-again:
	latexmk -g -pdf -interaction=nonstopmode -halt-on-error -file-line-error main.tex > build/main-build.log 2>&1 || (tail -40 build/main-build.log; exit 1)
main:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error main.tex > build/main-build.log 2>&1 || (tail -40 build/main-build.log; exit 1)
map:
	python3 scripts/statement_map.py > /dev/null
check:
	python3 scripts/check_build.py
lean:
	cd lean && ./check.sh
	python3 lean/exactpower/check_proofs.py
clean:
	latexmk -C main.tex supplement.tex

# Rebuild the radial-calibration figure from the stored rejection counts.
.PHONY: calibration-figures check-calibration-data
calibration-figures:
	julia +1.12 --project=simulations simulations/scripts/calibration_figures.jl
check-calibration-data:
	cd simulations && shasum -a 256 -c ../figures/calibration-sources.sha256

.PHONY: application-process-figure
application-process-figure:
	cd simulations && julia +1.12 --project=. scripts/kb07_exact_processes.jl

# The two small studies of the application section: tables (99,999 draws per fit, a few minutes) and figure.
.PHONY: small-studies
small-studies:
	cd simulations && GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/small_studies.jl
	cd simulations && julia +1.12 --project=. scripts/small_studies_figure.jl
