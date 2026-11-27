# External data

`box1950-rats.csv`: body weights (g) of 27 rats at weeks 0 to 4 under a control (rats 1-10),
thiouracil (11-20) or thyroxin (21-27) in the drinking water. Original source: G. E. P. Box (1950),
Problems in the analysis of growth and wear curves, Biometrics 6, 362-389. The values are those
distributed with Fitzmaurice, Laird and Ware, Applied Longitudinal Analysis (2nd ed., Wiley, 2011),
which are also the data frame `RatWeight` of the R package `heplots`; they were written here in long
format. The copy `ratdrink` of the R package `faraway` differs for one thiouracil animal (116 and
140 in weeks 3 and 4 instead of 114 and 138) and is not used.

The gasoline data of the other small study are not stored here: `scripts/small_studies.jl` reads the
data frame `petrol` of the R package `MASS` through `RDatasets.jl`.
