# Exact level-nine counterexample to a theta-derivative Turán conjecture

This Lean development formalizes the principal result and its mathematical corollaries in Ryan Kielhorn's [published paper, August 2026](https://doi.org/10.5281/zenodo.21894000).

For the even Jacobi theta kernel

`Phi(u) = sum_{m>=1} pi*m^2*(2*pi*m^2*exp(4*u)-3)*exp(5*u-pi*m^2*exp(4*u))`,

write `J_n(u) = (Phi^(n)(u))^2 - Phi^(n-1)(u)*Phi^(n+1)(u)`. The main theorem proves `J_9(0) < 0` directly. It also proves that derivatives eight and ten at zero are positive and derivative nine vanishes.

`ThetaAnalysis.lean` proves local uniform summability and termwise differentiability of the Gaussian-polynomial series, and obtains evenness of the stated kernel using the canonical Jacobi transformation theorem. `ThetaSolution.lean` proves the integer derivative recurrence, its exact evaluations at orders eight and ten, four rational Bernstein window certificates and the shifted tail positivity certificates. The sign proof splits off the first two terms and uses exact rational exponential bounds plus nonnegative remaining terms. Neither a numerical sign computation nor the paper's external verification script is a proof premise.

The main result refutes Coffey and Csordas's Conjecture 2.5, restated as Csordas Open Problem 4.13. It also proves the open-interval sign and log-convexity statements, the analytic square-root derivative signs and failure of complete monotonicity, the all-fixed-level far-tail positivity, and the positive zero of odd analytic order. It neither establishes nor refutes the Riemann hypothesis, and does not address the distinct Open Problem 4.14.

## Exact scope of the 27 comparisons

The names below are in namespace `ThetaLevelNine` except for the seven analytic square-root targets in `ThetaConcavity.ComplexAnalysis`.

- `eval_Q8` and `eval_Q10`: for all real x, Q_8(x)=4^8 p_8(x) and Q_10(x)=4^10 p_10(x).
- For every real v in [0,1], `p8_at_pi_window` gives p_8(31/10+v/10)>36000; `p8_at_fourpi_window` gives p_8(62/5+2v/5)>-80000000; `p10_at_pi_window` gives p_10(31/10+v/10)>-500000; `p10_at_fourpi_window` gives p_10(62/5+2v/5)>6300000000. The two tail theorems give strict positivity for each real x≥23.
- `phi_ninth_zero`, `phi_eighth_pos`, `phi_tenth_pos`, and `level_nine_counterexample`: exactly the four signs/equality at u=0 specified above. `phi_derivative_formula` proves function equality for every natural derivative order with the integer-scaled recurrence and the full infinite series.
- `level_nine_open_interval`: there exists ε>0 such that every real u with |u|<ε has J_9(u)<0. `local_log_eighth_convex`: there exists ε>0 such that every real u with |u|<ε has both Φ^(8)(u)>0 and the second derivative of log Φ^(8)(u) positive.
- `J_far_tail`: for every natural n≥1, there exists real U such that J_n(u)>0 for every real u≥U. `J9_positive_zero`: there exists real t>0 with J_9(t)=0. The kernel and J_n are real analytic at every real center (the J definition is also meaningful for n=0 using natural subtraction). `J9_odd_transition`: there exists a real c>0 with J_9(c)=0, finite analytic order, and odd natural analytic order.
- `analyticS_eq_sqrt`: the even-coefficient Cauchy series extension equals Φ(√t) for 0≤t<1/9. `evenCoeff_phi_deriv` and `analyticS_deriv_zero`: for every natural index n, (2n)! times the nth even coefficient is Φ^(2n)(0), and n! times that coefficient is the nth derivative of the extension at zero. The fourth and fifth extension derivatives are positive at zero. `squareRoot_fifth_local_pos` gives a positive ε≤1/9 on which the actual fifth derivative of Φ(√t) is positive at every 0<t<ε. `squareRoot_not_completely_monotone`: for every ε>0, it is false that all natural derivative orders n and all 0<t<ε have (-1)^n S^(n)(t)≥0.

## Reproduction

Lean 4.36.0-rc2. Mathlib revision `69552756cd8a2d2d48763cf7279fd814d6a1224d`.

```sh
lake exe cache get
lake build ThetaChallenge ThetaOddTransition
```

`ThetaChallenge.lean` contains intentional statement holes and only canonical Mathlib imports. The Solution never imports the Challenge. The complete current build contains 27 named comparison targets and 7,663 jobs. The exact 27 targets passed statement and permitted-axiom comparison locally and all three unchanged stock verification kernels. Official registry verification is separate.

## Sources and AI disclosure

Coffey and Csordas, [On the log-concavity of a Jacobi theta function](https://doi.org/10.1090/S0025-5718-2013-02681-6), 2013, Conjecture 2.5. Csordas, [Fourier transforms of positive definite kernels and the Riemann xi-function](https://doi.org/10.1007/s40315-014-0105-8), 2015, Open Problem 4.13. The paper cites Michalowski's [distinct Toeplitz minor result](https://doi.org/10.48550/arXiv.2602.20313) as adjacent work.

The original paper discloses extensive Anthropic Claude and OpenAI GPT assistance in research, proof development, exact checking, review and exposition. Ryan Kielhorn accepts responsibility for that manuscript. ChatGPT Dot prepared this new Lean proof of the already published counterexample. The formalization is licensed CC BY 4.0. Machine verification is not independent human peer review.
