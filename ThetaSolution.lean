module

public import ThetaAnalysis
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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

private theorem q_exact_0 : Q 0 = (-3:ℝ[X]) + (2:ℝ[X]) * X^1 := by
  simp [Q]
  ring

private theorem q_exact_1 : Q 1 = (-15:ℝ[X]) + (30:ℝ[X]) * X^1 + (-8:ℝ[X]) * X^2 := by
  rw [Q, q_exact_0]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_2 : Q 2 = (-75:ℝ[X]) + (330:ℝ[X]) * X^1 + (-224:ℝ[X]) * X^2 + (32:ℝ[X]) * X^3 := by
  rw [Q, q_exact_1]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_3 : Q 3 = (-375:ℝ[X]) + (3270:ℝ[X]) * X^1 + (-4232:ℝ[X]) * X^2 + (1440:ℝ[X]) * X^3 + (-128:ℝ[X]) * X^4 := by
  rw [Q, q_exact_2]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_4 : Q 4 = (-1875:ℝ[X]) + (30930:ℝ[X]) * X^1 + (-68096:ℝ[X]) * X^2 + (41408:ℝ[X]) * X^3 + (-8448:ℝ[X]) * X^4 + (512:ℝ[X]) * X^5 := by
  rw [Q, q_exact_3]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_5 : Q 5 = (-9375:ℝ[X]) + (285870:ℝ[X]) * X^1 + (-1008968:ℝ[X]) * X^2 + (976320:ℝ[X]) * X^3 + (-343040:ℝ[X]) * X^4 + (46592:ℝ[X]) * X^5 + (-2048:ℝ[X]) * X^6 := by
  rw [Q, q_exact_4]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_6 : Q 6 = (-46875:ℝ[X]) + (2610330:ℝ[X]) * X^1 + (-14260064:ℝ[X]) * X^2 + (20633312:ℝ[X]) * X^3 + (-11109120:ℝ[X]) * X^4 + (2536960:ℝ[X]) * X^5 + (-245760:ℝ[X]) * X^6 + (8192:ℝ[X]) * X^7 := by
  rw [Q, q_exact_5]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_7 : Q 7 = (-234375:ℝ[X]) + (23680470:ℝ[X]) * X^1 + (-195822152:ℝ[X]) * X^2 + (407806560:ℝ[X]) * X^3 + (-315824768:ℝ[X]) * X^4 + (107860480:ℝ[X]) * X^5 + (-17274880:ℝ[X]) * X^6 + (1253376:ℝ[X]) * X^7 + (-32768:ℝ[X]) * X^8 := by
  rw [Q, q_exact_6]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_8 : Q 8 = (-1171875:ℝ[X]) + (214061730:ℝ[X]) * X^1 + (-2640409856:ℝ[X]) * X^2 + (7716000128:ℝ[X]) * X^3 + (-8263546368:ℝ[X]) * X^4 + (3959811072:ℝ[X]) * X^5 + (-932413440:ℝ[X]) * X^6 + (110460928:ℝ[X]) * X^7 + (-6225920:ℝ[X]) * X^8 + (131072:ℝ[X]) * X^9 := by
  rw [Q, q_exact_7]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_9 : Q 9 = (-5859375:ℝ[X]) + (1931243070:ℝ[X]) * X^1 + (-35181575048:ℝ[X]) * X^2 + (141733641600:ℝ[X]) * X^3 + (-204398474240:ℝ[X]) * X^4 + (132049462272:ℝ[X]) * X^5 + (-42879234048:ℝ[X]) * X^6 + (7374864384:ℝ[X]) * X^7 + (-672202752:ℝ[X]) * X^8 + (30277632:ℝ[X]) * X^9 + (-524288:ℝ[X]) * X^10 := by
  rw [Q, q_exact_8]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

private theorem q_exact_10 : Q 10 = (-29296875:ℝ[X]) + (17404625130:ℝ[X]) * X^1 + (-465085447904:ℝ[X]) * X^2 + (2550198207392:ℝ[X]) * X^3 + (-4859302525440:ℝ[X]) * X^4 + (4118830453760:ℝ[X]) * X^5 + (-1771695636480:ℝ[X]) * X^6 + (414887460864:ℝ[X]) * X^7 + (-54370959360:ℝ[X]) * X^8 + (3930193920:ℝ[X]) * X^9 + (-144703488:ℝ[X]) * X^10 + (2097152:ℝ[X]) * X^11 := by
  rw [Q, q_exact_9]
  norm_num [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_ofNat, Polynomial.C_eq_natCast]
  ring

theorem eval_Q8 : ∀ x : ℝ, (Q 8).eval x = 4^8 * p8 x := by
  intro x
  rw [q_exact_8]
  norm_num [p8]
  ring

theorem eval_Q10 : ∀ x : ℝ, (Q 10).eval x = 4^10 * p10 x := by
  intro x
  rw [q_exact_10]
  norm_num [p10]
  ring

theorem p8_at_pi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (36000:ℝ) < p8 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) := by
  intro t ht h1
  have hu : 0 ≤ 1-t := by linarith
  have he : p8 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) - (36000:ℝ) =
      (6382333365911 / 8000000000 : ℝ) * t^0 * (1-t)^9 +
      (2419056257209873 / 128000000000 : ℝ) * t^1 * (1-t)^8 +
      (1966916939333103 / 16000000000 : ℝ) * t^2 * (1-t)^7 +
      (12746557866400583 / 32000000000 : ℝ) * t^3 * (1-t)^6 +
      (12259423671091957 / 16000000000 : ℝ) * t^4 * (1-t)^5 +
      (59926532431451891 / 64000000000 : ℝ) * t^5 * (1-t)^4 +
      (11816943331517817 / 16000000000 : ℝ) * t^6 * (1-t)^3 +
      (11708341776862567 / 32000000000 : ℝ) * t^7 * (1-t)^2 +
      (1662355138788453 / 16000000000 : ℝ) * t^8 * (1-t)^1 +
      (1655510286539217 / 128000000000 : ℝ) * t^9 * (1-t)^0 := by
    unfold p8
    ring
  have hp : 0 < p8 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) - (36000:ℝ) := by
    rw [he]
    by_cases hz : t = 0
    · subst t
      norm_num
    · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      positivity
  linarith

theorem p8_at_fourpi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (-80000000:ℝ) < p8 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) := by
  intro t ht h1
  have hu : 0 ≤ 1-t := by linarith
  have he : p8 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) - (-80000000:ℝ) =
      (6278717647144789869 / 128000000000 : ℝ) * t^0 * (1-t)^9 +
      (51455309373701718937 / 128000000000 : ℝ) * t^1 * (1-t)^8 +
      (46130722761589879389 / 32000000000 : ℝ) * t^2 * (1-t)^7 +
      (94560563927404224077 / 32000000000 : ℝ) * t^3 * (1-t)^6 +
      (242425761916627626307 / 64000000000 : ℝ) * t^4 * (1-t)^5 +
      (199086038427046968479 / 64000000000 : ℝ) * t^5 * (1-t)^4 +
      (51200515491754007721 / 32000000000 : ℝ) * t^6 * (1-t)^3 +
      (15130253242678727473 / 32000000000 : ℝ) * t^7 * (1-t)^2 +
      (7993841399730804981 / 128000000000 : ℝ) * t^8 * (1-t)^1 +
      (58380985446042673 / 128000000000 : ℝ) * t^9 * (1-t)^0 := by
    unfold p8
    ring
  have hp : 0 < p8 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) - (-80000000:ℝ) := by
    rw [he]
    by_cases hz : t = 0
    · subst t
      norm_num
    · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      positivity
  linarith

theorem p10_at_pi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (-500000:ℝ) < p10 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) := by
  intro t ht h1
  have hu : 0 ≤ 1-t := by linarith
  have he : p10 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) - (-500000:ℝ) =
      (2678870204848045173 / 6400000000000 : ℝ) * t^0 * (1-t)^11 +
      (217626730661357841713 / 51200000000000 : ℝ) * t^1 * (1-t)^10 +
      (99552237553670004003 / 5120000000000 : ℝ) * t^2 * (1-t)^9 +
      (540521773533911314441 / 10240000000000 : ℝ) * t^3 * (1-t)^8 +
      (120626565908959805823 / 1280000000000 : ℝ) * t^4 * (1-t)^7 +
      (2962880354603540975353 / 25600000000000 : ℝ) * t^5 * (1-t)^6 +
      (1269839502151494149893 / 12800000000000 : ℝ) * t^6 * (1-t)^5 +
      (301137416000344522101 / 5120000000000 : ℝ) * t^7 * (1-t)^4 +
      (14890681486616037557 / 640000000000 : ℝ) * t^8 * (1-t)^3 +
      (58052128638526545273 / 10240000000000 : ℝ) * t^9 * (1-t)^2 +
      (18143208714081350463 / 25600000000000 : ℝ) * t^10 * (1-t)^1 +
      (1283807763224628417 / 51200000000000 : ℝ) * t^11 * (1-t)^0 := by
    unfold p10
    ring
  have hp : 0 < p10 ((31 / 10 : ℝ) + (1 / 10 : ℝ)*t) - (-500000:ℝ) := by
    rw [he]
    by_cases hz : t = 0
    · subst t
      norm_num
    · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      positivity
  linarith

theorem p10_at_fourpi_window : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (6300000000:ℝ) < p10 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) := by
  intro t ht h1
  have hu : 0 ≤ 1-t := by linarith
  have he : p10 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) - (6300000000:ℝ) =
      (11624160929387074541 / 51200000000000 : ℝ) * t^0 * (1-t)^11 +
      (185060449643131674743907 / 51200000000000 : ℝ) * t^1 * (1-t)^10 +
      (375253421243028945426199 / 10240000000000 : ℝ) * t^2 * (1-t)^9 +
      (1712139699628508155708129 / 10240000000000 : ℝ) * t^3 * (1-t)^8 +
      (2314310823153985616576253 / 5120000000000 : ℝ) * t^4 * (1-t)^7 +
      (20525642831666995932684847 / 25600000000000 : ℝ) * t^5 * (1-t)^6 +
      (24960881810498330986344179 / 25600000000000 : ℝ) * t^6 * (1-t)^5 +
      (4215022332250309420520529 / 5120000000000 : ℝ) * t^7 * (1-t)^4 +
      (4879639437746277048607853 / 10240000000000 : ℝ) * t^8 * (1-t)^3 +
      (1853170544836242926178307 / 10240000000000 : ℝ) * t^9 * (1-t)^2 +
      (2084806086288139397679799 / 51200000000000 : ℝ) * t^10 * (1-t)^1 +
      (211033200128148033591713 / 51200000000000 : ℝ) * t^11 * (1-t)^0 := by
    unfold p10
    ring
  have hp : 0 < p10 ((62 / 5 : ℝ) + (2 / 5 : ℝ)*t) - (6300000000:ℝ) := by
    rw [he]
    by_cases hz : t = 0
    · subst t
      norm_num
    · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      positivity
  linarith

theorem p8_tail : ∀ x : ℝ, 23 ≤ x → 0 < p8 x := by
  intro x hx
  have hy : 0 ≤ x-23 := by linarith
  have he : p8 x = (9858990124695147 / 65536 : ℝ) + (3200923520229009 / 32768 : ℝ) * (x-23)^1 + (13530819780109 / 512 : ℝ) * (x-23)^2 + (2039415910723 / 512 : ℝ) * (x-23)^3 + (47706208039 / 128 : ℝ) * (x-23)^4 + (1447215259 / 64 : ℝ) * (x-23)^5 + (894054 : ℝ) * (x-23)^6 + (44587 / 2 : ℝ) * (x-23)^7 + (319 : ℝ) * (x-23)^8 + (2 : ℝ) * (x-23)^9 := by
    unfold p8
    ring
  rw [he]
  positivity

theorem p10_tail : ∀ x : ℝ, 23 ≤ x → 0 < p10 x := by
  intro x hx
  have hy : 0 ≤ x-23 := by linarith
  have he : p10 x = (188063981590051483 / 1048576 : ℝ) + (2684952589619903685 / 524288 : ℝ) * (x-23)^1 + (51778449886431069 / 16384 : ℝ) * (x-23)^2 + (28242540746677661 / 32768 : ℝ) * (x-23)^3 + (279681915037825 / 2048 : ℝ) * (x-23)^4 + (14285103597461 / 1024 : ℝ) * (x-23)^5 + (61571564649 / 64 : ℝ) * (x-23)^6 + (2908396641 / 64 : ℝ) * (x-23)^7 + (23264475 / 16 : ℝ) * (x-23)^8 + (241585 / 8 : ℝ) * (x-23)^9 + (368 : ℝ) * (x-23)^10 + (2 : ℝ) * (x-23)^11 := by
    unfold p10
    ring
  rw [he]
  positivity

private theorem pi_bounds : (31/10:ℝ) < π ∧ π < (16/5:ℝ) :=
  ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

private theorem exp_three_bounds : (20:ℝ) < exp 3 ∧ exp 3 < 21 := by
  have e1 : (2.718:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have e2 : exp 1 < (2.719:ℝ) := by linarith [Real.exp_one_lt_d9]
  have he : exp 3 = exp 1 ^ 3 := by
    simpa using Real.exp_nat_mul (1:ℝ) 3
  rw [he]
  constructor
  · have hh : (2.718:ℝ)^3 < exp 1 ^ 3 := by gcongr
    linarith
  · have hh : exp 1 ^ 3 < (2.719:ℝ)^3 := by gcongr
    linarith

private theorem exp_pi_interval : (1/20000:ℝ) < exp (-3*π) ∧ exp (-3*π) < (1/10000:ℝ) := by
  have h9 : exp 9 = exp 3 ^ 3 := by
    convert Real.exp_nat_mul (3:ℝ) 3 using 1 <;> norm_num
  have e9lo : (8000:ℝ) < exp 9 := by
    rw [h9]
    have hh : (20:ℝ)^3 < exp 3 ^ 3 := by gcongr; exact exp_three_bounds.1
    linarith
  have e9hi : exp 9 < (9261:ℝ) := by
    rw [h9]
    have hh : exp 3 ^ 3 < (21:ℝ)^3 := by gcongr; exact exp_three_bounds.2
    linarith
  have e03 : (13/10:ℝ) ≤ exp (3/10) := by linarith [Real.add_one_le_exp (3/10)]
  have e06 : exp (3/5) < (2:ℝ) := by
    by_contra! h
    have hh : (2:ℝ)^5 ≤ exp (3/5)^5 := by gcongr
    have he : exp (3/5)^5 = exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he] at hh
    linarith [exp_three_bounds.2]
  have lo : (10000:ℝ) < exp (3*π) := calc
    10000 < (8000:ℝ)*(13/10) := by norm_num
    _ ≤ exp 9 * exp (3/10) := by
      gcongr
    _ = exp (9+3/10) := (Real.exp_add _ _).symm
    _ < exp (3*π) := Real.exp_lt_exp.mpr (by linarith [pi_bounds.1])
  have hi : exp (3*π) < (20000:ℝ) := calc
    exp (3*π) < exp (9+3/5) := Real.exp_lt_exp.mpr (by linarith [pi_bounds.2])
    _ = exp 9 * exp (3/5) := Real.exp_add _ _
    _ < 9261*2 := by
      calc
        exp 9 * exp (3/5) ≤ 9261 * exp (3/5) := mul_le_mul_of_nonneg_right e9hi.le (exp_nonneg _)
        _ < 9261*2 := mul_lt_mul_of_pos_left e06 (by norm_num)
    _ < 20000 := by norm_num
  rw [show -3*π = -(3*π) by ring, Real.exp_neg]
  constructor
  · convert (inv_lt_inv₀ (by norm_num : (0:ℝ)<20000) (exp_pos (3*π))).2 hi using 1 <;> norm_num
  · convert (inv_lt_inv₀ (exp_pos (3*π)) (by norm_num : (0:ℝ)<10000)).2 lo using 1 <;> norm_num

private theorem p8_pi : (36000:ℝ) < p8 π := by
  let t : ℝ := 10*π-31
  have ht : 0 ≤ t := by dsimp [t]; linarith [pi_bounds.1]
  have h1 : t ≤ 1 := by dsimp [t]; linarith [pi_bounds.2]
  convert p8_at_pi_window t ht h1 using 1
  · dsimp [t]; ring
private theorem p8_fourpi : (-80000000:ℝ) < p8 (4*π) := by
  let t : ℝ := 10*π-31
  have ht : 0 ≤ t := by dsimp [t]; linarith [pi_bounds.1]
  have h1 : t ≤ 1 := by dsimp [t]; linarith [pi_bounds.2]
  convert p8_at_fourpi_window t ht h1 using 1
  · dsimp [t]; ring
private theorem p10_pi : (-500000:ℝ) < p10 π := by
  let t : ℝ := 10*π-31
  have ht : 0 ≤ t := by dsimp [t]; linarith [pi_bounds.1]
  have h1 : t ≤ 1 := by dsimp [t]; linarith [pi_bounds.2]
  convert p10_at_pi_window t ht h1 using 1
  · dsimp [t]; ring
private theorem p10_fourpi : (6300000000:ℝ) < p10 (4*π) := by
  let t : ℝ := 10*π-31
  have ht : 0 ≤ t := by dsimp [t]; linarith [pi_bounds.1]
  have h1 : t ≤ 1 := by dsimp [t]; linarith [pi_bounds.2]
  convert p10_at_fourpi_window t ht h1 using 1
  · dsimp [t]; ring


-- The analytic derivative representation is proved from the locally-uniform
-- Gaussian majorant in ThetaAnalysis, not assumed as a statement hypothesis.
open Analysis in
private theorem step_Q (r : ℕ) : step 1 (X*Q r) = X*Q (r+1) := by
  rw [Q]
  simp [step,Polynomial.derivative_mul,Polynomial.C_ofNat]
  ring

open Analysis in
theorem phi_derivative_formula (r : ℕ) : iteratedDeriv r phi = fun u => series 1 (X*Q r) u := by
  induction r with
  | zero =>
    rw [iteratedDeriv_zero]
    funext u
    rw [phi_eq_series]
    simp [Q,Polynomial.C_ofNat]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext u
    rw [(series_deriv 1 (X*Q r) u).deriv,step_Q]

open Analysis in
private theorem odd_derivative_sign (r : ℕ) (u : ℝ) :
    iteratedDeriv r phi (-u) = (-1:ℝ)^r * iteratedDeriv r phi u := by
  induction r generalizing u with
  | zero => simpa using phi_even u
  | succ r ih =>
    have hfun : (fun x => iteratedDeriv r phi (-x)) = fun x => (-1:ℝ)^r*iteratedDeriv r phi x := funext ih
    have hd := deriv_comp_neg (iteratedDeriv r phi) u
    rw [hfun,deriv_const_mul] at hd
    · simp only [iteratedDeriv_succ,pow_succ]
      calc
        _ = -((-1:ℝ)^r * deriv (iteratedDeriv r phi) u) := by linarith [hd]
        _ = _ := by ring
    · rw [phi_derivative_formula]
      exact (series_deriv 1 (X*Q r) u).differentiableAt

open Analysis in
theorem phi_ninth_zero : iteratedDeriv 9 phi 0 = 0 := by
  have h := odd_derivative_sign 9 0
  norm_num at h
  linarith

open Analysis in
private theorem series_at_zero_pos (P : ℝ[X]) (f : ℝ → ℝ) (a : ℝ)
    (ha : 0<a) (hP : ∀ x : ℝ, P.eval x = a*f x)
    (hfirst : 0 < f π + 4*exp (-3*π)*f (4*π))
    (htail : ∀ x : ℝ, 23 ≤ x → 0 < f x) : 0 < series 1 (X*P) 0 := by
  unfold series
  let F : ℕ → ℝ := fun n => mode 1 (X*P) (n+1) 0
  change 0 < ∑' n : ℕ, F n
  have hs : Summable F := mode_summable 1 (X*P) 0
  rw [← hs.sum_add_tsum_nat_add 2]
  have htail0 : 0 ≤ ∑' n : ℕ, F (n+2) := by
    apply tsum_nonneg
    intro n
    have hq : 23 ≤ q (n+2+1) 0 := by
      simp [q]
      have hn : (3:ℝ) ≤ (n:ℝ)+2+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (9:ℝ) ≤ ((n:ℝ)+2+1)^2 := by nlinarith [sq_nonneg ((n:ℝ)+2+1-3)]
      nlinarith [pi_bounds.1, mul_nonneg (sub_nonneg.mpr pi_bounds.1.le) (sub_nonneg.mpr hsq)]
    dsimp [F,mode]
    rw [Polynomial.eval_mul,Polynomial.eval_X,hP]
    exact mul_nonneg (exp_nonneg _) (mul_nonneg (by linarith) (mul_nonneg ha.le (htail _ hq).le))
  have hfirst2 : F 0 + F 1 = a*π*exp (-π)*(f π + 4*exp (-3*π)*f (4*π)) := by
    norm_num [F,mode,q,hP]
    rw [show -(π*4) = -π + -3*π by ring,Real.exp_add]
    rw [show π*4 = 4*π by ring]
    ring
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at *
  rw [hfirst2]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos ha Real.pi_pos) (exp_pos _)) hfirst) htail0

open Analysis in
theorem phi_eighth_pos : 0 < iteratedDeriv 8 phi 0 := by
  rw [phi_derivative_formula]
  apply series_at_zero_pos (Q 8) p8 (4^8) (by positivity) eval_Q8 _ p8_tail
  have h1 := mul_lt_mul_of_pos_right p8_fourpi (exp_pos (-3*π))
  have h2 := mul_lt_mul_of_neg_left exp_pi_interval.2 (by norm_num : (-80000000:ℝ)<0)
  nlinarith only [h1,h2,p8_pi]

open Analysis in
theorem phi_tenth_pos : 0 < iteratedDeriv 10 phi 0 := by
  rw [phi_derivative_formula]
  apply series_at_zero_pos (Q 10) p10 (4^10) (by positivity) eval_Q10 _ p10_tail
  have h1 := mul_lt_mul_of_pos_right p10_fourpi (exp_pos (-3*π))
  have h2 := mul_lt_mul_of_pos_left exp_pi_interval.1 (by norm_num : (6300000000:ℝ)>0)
  nlinarith only [h1,h2,p10_pi]

open Analysis in
theorem level_nine_counterexample : (iteratedDeriv 9 phi 0)^2 -
    iteratedDeriv 8 phi 0 * iteratedDeriv 10 phi 0 < 0 := by
  rw [phi_ninth_zero]
  have hp := mul_pos phi_eighth_pos phi_tenth_pos
  nlinarith only [hp]

end
end ThetaLevelNine
