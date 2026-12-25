# Published statement fidelity

The formalization was audited against the original Zenodo PDF, DOI 10.5281/zenodo.21894000, SHA-256 `e3e6aa34ba299198042b6d12da410dc6c6cd51e5cbdedddaa81d5209cf535b68`. The PDF and each supplementary file were re-downloaded and matched the Zenodo-recorded MD5. Supplementary arithmetic is not a proof assumption. The independent Challenge states the comparison targets using canonical Mathlib imports alone.

| Published result | Exact Lean declaration(s) |
|---|---|
| Theorem 1.1, $J_9(0)<0$ and a two-sided open interval | `level_nine_counterexample`, `level_nine_open_interval` |
| Corollary 1.2, positivity and strict log-convexity of eighth derivative on a two-sided neighborhood | `local_log_eighth_convex` |
| Corollary 1.3, positive fourth and fifth derivatives at zero, positive fifth derivative on a right interval, no complete monotonicity on any interval | `ThetaConcavity.ComplexAnalysis.squareRoot_fourth_pos`, `squareRoot_fifth_pos`, `squareRoot_fifth_local_pos`, `squareRoot_not_completely_monotone` |
| Lemma 2.1, any natural derivative order, function equality on all real arguments | `phi_derivative_formula` |
| Equations (9)-(11) and four Bernstein windows and two tail certificates | `eval_Q8`, `eval_Q10`, four `p8/p10_at_*_window` statements and two `p8/p10_tail` statements |
| Proposition 8.1, all fixed natural orders at least one and all real arguments beyond a threshold | `J_far_tail` |
| Corollary 8.2, at least one positive zero of finite odd analytic order (no uniqueness claim) | `J9_odd_transition`, plus `J9_positive_zero`, analyticity of kernel and Turán function |
| Analytic square-root extension used in Corollary 1.3 | `analyticS_eq_sqrt`, `evenCoeff_phi_deriv`, `analyticS_deriv_zero` |

The exact original kernel and derivative order, including each quantifier and strict/non-strict sign, are retained. The derivative recurrence uses the integral-scaled polynomials Q. The proof uses direct polynomial cancellation and analytic factorization instead of a finite zero count for the final sign-transition theorem. The two-sided interval is measured by absolute value, and the right neighborhood uses the literal square root of the real variable. The result is independent of the distinct Open Problem 4.14 and does not settle RH.
