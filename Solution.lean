module

public import CarlitzIndependence

@[expose] public section

/-!
# Solution

Imports the full development, which proves every theorem listed in `comparator.json`:
the main theorems (`theorem_1_1_general`, `theorem_1_2`, `trdeg_period_exp`,
`algebraicIndependent_expOne_H`, `algebraicIndependent_expOne_fundamentalPeriod`,
`trdeg_period_hyperderivatives`, `corollary16_fundamentalPeriod`) and the facts that the
definitions in `Challenge.lean` use (`polynomialMap_injective`, `E_cauchy`, `Hpartial_cauchy`,
`w_theta`, `hasseTheta_isPWO`, and the algebraicity of `Ω` over `K_∞`). Comparator checks that
these are exactly the statements in `Challenge.lean` and that they use only the permitted axioms.
-/
