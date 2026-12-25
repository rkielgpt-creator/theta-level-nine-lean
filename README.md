# Exact level-nine counterexample to a theta-derivative Turán conjecture

This Lean development formalizes the principal result and its mathematical corollaries in Ryan Kielhorn's [published paper, August 2026](https://doi.org/10.5281/zenodo.21894000).

For the even Jacobi theta kernel

`Phi(u) = sum_{m>=1} pi*m^2*(2*pi*m^2*exp(4*u)-3)*exp(5*u-pi*m^2*exp(4*u))`,

write `J_n(u) = (Phi^(n)(u))^2 - Phi^(n-1)(u)*Phi^(n+1)(u)`. The main theorem proves `J_9(0) < 0` directly. It also proves that derivatives eight and ten at zero are positive and derivative nine vanishes.

`ThetaAnalysis.lean` proves local uniform summability and termwise differentiability of the Gaussian-polynomial series, and obtains evenness of the stated kernel using the canonical Jacobi transformation theorem. `ThetaSolution.lean` proves the integer derivative recurrence, its exact evaluations at orders eight and ten, four rational Bernstein window certificates and the shifted tail positivity certificates. The sign proof splits off the first two terms and uses exact rational exponential bounds plus nonnegative remaining terms. Neither a numerical sign computation nor the paper's external verification script is a proof premise.

The main result refutes Coffey and Csordas's Conjecture 2.5, restated as Csordas Open Problem 4.13. It also proves the open-interval sign and log-convexity statements, the analytic square-root derivative signs and failure of complete monotonicity, the all-fixed-level far-tail positivity, and the positive zero of odd analytic order. It neither establishes nor refutes the Riemann hypothesis, and does not address the distinct Open Problem 4.14.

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
