# Exact local verification

Zenodo release DOI 10.5281/zenodo.21894000: all three archived files match Zenodo MD5s. Paper PDF SHA-256 `e3e6aa34ba299198042b6d12da410dc6c6cd51e5cbdedddaa81d5209cf535b68`.

- Lean 4.36.0-rc2 and Mathlib revision `69552756cd8a2d2d48763cf7279fd814d6a1224d`.
- Complete local build: 7,639 jobs. All twelve theorem axiom reports contain only propext, Classical.choice, Quot.sound.
- Independent exact Challenge source SHA-256 `e2f9c5fc22ff7395e17fc8aad8a42704aa075f29bb21aade7837ef46b4954a49`. Standalone Challenge compiled from identical source bytes in an isolated directory using canonical dependency imports.
- Challenge export SHA-256 `19322584e27b8010535594c6f270602ab8b9798ada598ea35a4a975807c0b96a`.
- Solution export SHA-256 `e3d23d9c89621b9f536cbf17dcbc7c722861210751299bbfba730da300ae2293`.
- Compiled Challenge and Solution theorem types all alpha-equivalent; polynomial and kernel definitions checked. The kernel definition uses explicit natural casts to avoid module-specific generated numeral proof names.
- Supported comparator export mode reached isolated kernel launch after statement and axiom comparison; local isolated subprocess launcher could not create its network namespace. No isolation bypass or checker relaxation was used. Each stock kernel was separately executed on the same exact solution export: Lean exit zero, NanoDa exit zero, con-ron verified exit zero (52,450 declarations).

These are exact local preparation results, not the registry's mechanical or editorial verdict or human peer review. Standard Palomar submission remains required.

## Additional local consequences

The full open interval conclusion of Theorem 1.1 and both positivity and strict log-convexity in Corollary 1.2 are now proved from continuity and the exact derivative quotient identity in ThetaLocal.lean. The 7,638-job build passed. These additional targets have not yet undergone independent Challenge/solution comparison or stock kernel export replay; the remaining paper corollaries and far-tail sign also still need complete formalization.

## Analytic square-root and far-tail audit

Corollary 1.3 is proved exactly for the analytic extension of Φ(√t) at zero: fourth and fifth derivatives strictly positive, fifth derivative positive on a right neighborhood, and therefore failure of complete monotonicity on every (0,ε). The independent companion-paper analytic series implementation is reused with the identical published kernel. Four proof modules passed a whole-source audit covering 193 safe declarations with standard axioms only. The far-tail leading polynomial, exact Wronskian cancellation, and positive leading coefficient at degree 2n+5 (J at level n+1) compile. The uniform omitted-mode bound, convergence of every polynomial/tail product to zero, the exact decomposition of J, and Proposition 8.1 for all fixed levels are now formally proved. Existence of a positive zero of J9 is also proved by the intermediate value theorem. Corollary 8.2 is now fully proved: analyticity about every real center by locally uniform complex convergence; a general negative-to-positive crossing theorem produces a finite odd analytic order at an actual zero. The final 27-target comparison and stock kernel replay are underway.

The complete 7,663-job vertex has been replayed after replacing generated numeral-proof-dependent constants by explicit casts and a fixed nonnegativity proof. Fresh 27-target comparator exports are in progress. Earlier complete mathematical proof is unchanged; the old mismatched generated proof names do not constitute a passing comparison.

The R-refactored comparator advanced to the definition of the real kernel q and reported a generated-constant mismatch. The mathematically unchanged q uses explicit natural casts in both Challenge and original proof module now; 7,663 jobs pass and fresh exact exports are running. Printed full values of q, series, R, cauchyP and cauchyCoeff agree textually across the modules.

## Exact expanded target verification after restoration
The final deterministic real kernel q and explicit-cast complex definitions were clean-rebuilt (7,663 jobs). The independent 27-target Challenge and Solution comparison reached the three official kernel launches, establishing the statement and axiom comparison. The sandbox host again refused the legitimate comparator network namespace (NETLINK_ROUTE); the unchanged exact exports separately passed all three stock kernels, each exit 0. Challenge export SHA256 ebf71ad46791b017f74d3d583fcc762b869d72c37bdf67b7c73ef4314adaae7c and Solution bf235ff43695ae6e54d32b73b5c64fd76451fa03cc92264ee719765e117a9ff2. The expanded whole-source audit then checked 267 safe declarations across eight solution modules; the one unsafe/partial compiler declaration was excluded, and only the three standard axioms were reached. A fresh isolated release-directory build completed successfully (7,663 jobs) on 25 December 2026. These are local checks, not an official Palomar submission.
