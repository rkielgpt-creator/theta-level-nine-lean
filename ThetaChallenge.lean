module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace ThetaLevelNine
open Polynomial Real
noncomputable section

/-! Exact certificates from DOI 10.5281/zenodo.21894000, equations (9)-(24). -/
def Q : ℕ → ℝ[X]
  | 0 => 2*X-3
  | n+1 => C 4 * X * (Q n).derivative + (C 5-C 4*X)*Q n

def p8 (x : ℝ) : ℝ := ((-1171875 : ℝ) + (214061730 : ℝ) * x^1 + (-2640409856 : ℝ) * x^2 + (7716000128 : ℝ) * x^3 + (-8263546368 : ℝ) * x^4 + (3959811072 : ℝ) * x^5 + (-932413440 : ℝ) * x^6 + (110460928 : ℝ) * x^7 + (-6225920 : ℝ) * x^8 + (131072 : ℝ) * x^9) / 4^8

def p10 (x : ℝ) : ℝ := ((-29296875 : ℝ) + (17404625130 : ℝ) * x^1 + (-465085447904 : ℝ) * x^2 + (2550198207392 : ℝ) * x^3 + (-4859302525440 : ℝ) * x^4 + (4118830453760 : ℝ) * x^5 + (-1771695636480 : ℝ) * x^6 + (414887460864 : ℝ) * x^7 + (-54370959360 : ℝ) * x^8 + (3930193920 : ℝ) * x^9 + (-144703488 : ℝ) * x^10 + (2097152 : ℝ) * x^11) / 4^10

theorem eval_Q8 : ∀ x : ℝ, (Q 8).eval x = 4^8 * p8 x := by
  sorry

theorem eval_Q10 : ∀ x : ℝ, (Q 10).eval x = 4^10 * p10 x := by
  sorry

theorem p8_at_pi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (36000:ℝ) < p8 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) := by
  sorry

theorem p8_at_fourpi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (-80000000:ℝ) < p8 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) := by
  sorry

theorem p10_at_pi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (-500000:ℝ) < p10 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) := by
  sorry

theorem p10_at_fourpi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (6300000000:ℝ) < p10 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) := by
  sorry

theorem p8_tail : ∀ x : ℝ, 23 ≤ x → 0 < p8 x := by
  sorry

theorem p10_tail : ∀ x : ℝ, 23 ≤ x → 0 < p10 x := by
  sorry


namespace Analysis

def q (m : ℕ) (u : ℝ) : ℝ := Real.pi * (m:ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*u)

def mode (a : ℝ) (P : ℝ[X]) (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (a*u-q m u) * P.eval (q m u)

def series (a : ℝ) (P : ℝ[X]) (u : ℝ) : ℝ := ∑' n : ℕ, mode a P (n+1) u


def phi (u : ℝ) : ℝ := ∑' n : ℕ, Real.pi * ((n+1:ℕ):ℝ)^2 *
  ((Nat.cast (2:ℕ):ℝ)*Real.pi*((n+1:ℕ):ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*u)-(Nat.cast (3:ℕ):ℝ)) *
    Real.exp ((Nat.cast (5:ℕ):ℝ)*u-Real.pi*((n+1:ℕ):ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*u))

end Analysis

open Analysis in
theorem phi_ninth_zero : iteratedDeriv 9 phi 0 = 0 := by
  sorry

open Analysis in
theorem phi_eighth_pos : 0 < iteratedDeriv 8 phi 0 := by
  sorry

open Analysis in
theorem phi_tenth_pos : 0 < iteratedDeriv 10 phi 0 := by
  sorry

open Analysis in
theorem level_nine_counterexample : (iteratedDeriv 9 phi 0)^2 -
    iteratedDeriv 8 phi 0 * iteratedDeriv 10 phi 0 < 0 := by
  sorry

open Analysis in
theorem phi_derivative_formula (r : ℕ) : iteratedDeriv r phi = fun u => series 1 (X*Q r) u := by
  sorry
def J (n : ℕ) (u : ℝ) : ℝ :=
  (iteratedDeriv n Analysis.phi u)^2 -
    iteratedDeriv (n-1) Analysis.phi u * iteratedDeriv (n+1) Analysis.phi u

theorem level_nine_open_interval : ∃ ε : ℝ, 0 < ε ∧
    ∀ u : ℝ, |u|<ε → J 9 u<0 := by
  sorry

theorem local_log_eighth_convex : ∃ ε : ℝ, 0 < ε ∧
  ∀ x : ℝ, |x|<ε → 0 < iteratedDeriv 8 Analysis.phi x ∧
    0 < iteratedDeriv 2 (fun u => log (iteratedDeriv 8 Analysis.phi u)) x := by
  sorry
theorem J_far_tail (n : ℕ) (hn : 1≤n) : ∃ U : ℝ, ∀ u, U≤u → J n u>0 := by
  sorry

theorem J9_positive_zero : ∃ t : ℝ, 0<t ∧ J 9 t=0 := by
  sorry

theorem phi_real_analytic_everywhere (r : ℝ) : AnalyticAt ℝ ThetaLevelNine.Analysis.phi r := by
  sorry

theorem J_real_analytic (n : ℕ) (r : ℝ) : AnalyticAt ℝ (J n) r := by
  sorry

theorem J9_odd_transition :
    ∃ c : ℝ, 0<c ∧ J 9 c=0 ∧ analyticOrderAt (J 9) c≠⊤ ∧ Odd (analyticOrderNatAt (J 9) c) := by
  sorry

end
end ThetaLevelNine

namespace ThetaConcavity.ComplexAnalysis
open Real Complex Set MeasureTheory
noncomputable section
def qC (m : ℕ) (z : ℂ) : ℂ := (Real.pi:ℂ)*(m:ℂ)^2*Complex.exp ((Nat.cast (4:ℕ):ℂ)*z)

def phiMode (m : ℕ) (z : ℂ) : ℂ :=
  (Real.pi:ℂ)*(m:ℂ)^2*((Nat.cast (2:ℕ):ℂ)*qC m z-(Nat.cast (3:ℕ):ℂ))*Complex.exp ((Nat.cast (5:ℕ):ℂ)*z-qC m z)

def phiC (z : ℂ) : ℂ := ∑' n : ℕ, phiMode (n+1) z


def R : NNReal := ⟨(Nat.cast (1:ℕ):ℝ)/(Nat.cast (3:ℕ):ℝ), div_nonneg (Nat.cast_nonneg 1) (Nat.cast_nonneg 3)⟩

def cauchyP : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries phiC 0 R


def cauchyCoeff (n : ℕ) : ℂ := cauchyP n (fun _ => 1)


def realCoeff (n : ℕ) : ℝ := (cauchyCoeff n).re


def evenCoeff (n : ℕ) : ℝ := realCoeff (2*n)


def analyticS (t : ℝ) : ℝ := ∑' n : ℕ, evenCoeff n*t^n


open ThetaLevelNine.Analysis in
theorem analyticS_eq_sqrt {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1/9) :
    analyticS t = phi (Real.sqrt t) := by
  sorry

open ThetaLevelNine.Analysis in
theorem evenCoeff_phi_deriv (n : ℕ) :
    ((2*n).factorial:ℝ)*evenCoeff n = iteratedDeriv (2*n) phi 0 := by
  sorry

theorem analyticS_deriv_zero (n : ℕ) :
    iteratedDeriv n analyticS 0 = (n.factorial:ℝ)*evenCoeff n := by
  sorry

theorem squareRoot_fourth_pos : 0 < iteratedDeriv 4 analyticS 0 := by
  sorry

theorem squareRoot_fifth_pos : 0 < iteratedDeriv 5 analyticS 0 := by
  sorry

theorem squareRoot_fifth_local_pos : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/9 ∧
    ∀ t : ℝ, 0<t → t<ε →
      0 < iteratedDeriv 5 (fun u => ThetaLevelNine.Analysis.phi (Real.sqrt u)) t := by
  sorry

theorem squareRoot_not_completely_monotone (ε : ℝ) (hε : 0<ε) :
    ¬ (∀ n : ℕ, ∀ t : ℝ, 0<t → t<ε →
      0 ≤ (-1:ℝ)^n*iteratedDeriv n (fun u => ThetaLevelNine.Analysis.phi (Real.sqrt u)) t) := by
  sorry


end
end ThetaConcavity.ComplexAnalysis
