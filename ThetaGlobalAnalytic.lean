module
public import ThetaFarTailAnalytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
namespace ThetaLevelNine
open Real Set Filter ThetaConcavity.ComplexAnalysis
open scoped Topology
noncomputable section

def shiftDecay (r : ℝ) : ℝ := Real.pi * exp (4*r)/36

theorem shiftDecay_pos (r : ℝ) : 0 < shiftDecay r := by unfold shiftDecay; positivity

def shiftMajor (r : ℝ) (m : ℕ) : ℝ :=
  (2*Real.pi^2*(m:ℝ)^4*exp (9*(r+1/3)) +
   3*Real.pi*(m:ℝ)^2*exp (5*(r+1/3)))*exp (-shiftDecay r*(m:ℝ))

theorem shiftMajor_summable (r : ℝ) : Summable (shiftMajor r) := by
  have h4 := (Real.summable_pow_mul_exp_neg_nat_mul 4 (shiftDecay_pos r)).mul_left (2*Real.pi^2*exp (9*(r+1/3)))
  have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 2 (shiftDecay_pos r)).mul_left (3*Real.pi*exp (5*(r+1/3)))
  convert h4.add h2 using 1
  funext m
  unfold shiftMajor
  ring

theorem shiftMode_bound (r : ℝ) (m : ℕ) (hm : 1≤m) {z : ℂ} (hz : ‖z-(r:ℂ)‖≤1/3) :
    ‖phiMode m z‖ ≤ shiftMajor r m := by
  have hq : qC m z = (Real.exp (4*r):ℂ)*qC m (z-(r:ℂ)) := by
    unfold qC
    norm_num only [Nat.cast_ofNat]
    rw [show (4:ℂ)*z=4*(r:ℂ)+4*(z-(r:ℂ)) by ring,Complex.exp_add,Complex.ofReal_exp]
    push_cast
    ring
  have hL := qC_re_lower m hz
  have hqlo : shiftDecay r*(m:ℝ)^2 ≤ (qC m z).re := by
    rw [hq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hh := mul_le_mul_of_nonneg_left hL (Real.exp_nonneg (4*r))
    unfold shiftDecay
    linarith only [hh,show Real.exp (4*r)*(Real.pi*(m:ℝ)^2/36)=Real.pi*Real.exp (4*r)/36*(m:ℝ)^2 by ring]
  have hr : z.re≤r+1/3 := by
    have h := (abs_le.mp (realimag_bounds hz).1).2
    simpa [Complex.sub_re,sub_le_iff_le_add,add_comm] using h
  have hmm : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hqm : shiftDecay r*(m:ℝ) ≤ (qC m z).re :=
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((m:ℝ)-1)]) (shiftDecay_pos r).le).trans hqlo
  have hb (a : ℝ) (ha : 0≤a) : exp (a*z.re-(qC m z).re) ≤ exp (a*(r+1/3))*exp (-shiftDecay r*(m:ℝ)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hr ha
    linarith
  have hexpand : phiMode m z =
      (2*(Real.pi:ℂ)^2*(m:ℂ)^4)*Complex.exp (9*z-qC m z) -
        (3*(Real.pi:ℂ)*(m:ℂ)^2)*Complex.exp (5*z-qC m z) := by
    unfold phiMode
    rw [show 9*z-qC m z = 4*z+(5*z-qC m z) by ring,Complex.exp_add]
    unfold qC
    norm_num only [Nat.cast_ofNat]
    ring
  rw [hexpand]
  calc
    _ ≤ ‖(2*(Real.pi:ℂ)^2*(m:ℂ)^4)*Complex.exp (9*z-qC m z)‖ +
        ‖(3*(Real.pi:ℂ)*(m:ℂ)^2)*Complex.exp (5*z-qC m z)‖ := norm_sub_le ..
    _ = (2*Real.pi^2*(m:ℝ)^4)*Real.exp (9*z.re-(qC m z).re) +
        (3*Real.pi*(m:ℝ)^2)*Real.exp (5*z.re-(qC m z).re) := by
      simp [norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.sub_re,abs_of_nonneg Real.pi_pos.le]
    _ ≤ (2*Real.pi^2*(m:ℝ)^4)*(exp (9*(r+1/3))*exp (-shiftDecay r*(m:ℝ))) +
        (3*Real.pi*(m:ℝ)^2)*(exp (5*(r+1/3))*exp (-shiftDecay r*(m:ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (hb 9 (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_left (hb 5 (by norm_num)) (by positivity))
    _ = _ := by unfold shiftMajor; ring

theorem phiC_analyticAt_real (r : ℝ) : AnalyticAt ℂ phiC (r:ℂ) := by
  have hd : DifferentiableOn ℂ phiC (Metric.ball (r:ℂ) (1/3)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm ((shiftMajor_summable r).comp_injective Nat.succ_injective)
      (fun n => (phiMode_differentiable (n+1)).differentiableOn) Metric.isOpen_ball
    intro n z hz
    exact shiftMode_bound r (n+1) (by omega) (by
      simpa [Metric.mem_closedBall,dist_eq_norm] using Metric.ball_subset_closedBall hz)
  exact hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

theorem phi_real_analytic_everywhere (r : ℝ) : AnalyticAt ℝ ThetaLevelNine.Analysis.phi r := by
  have h := (phiC_analyticAt_real r).re_ofReal
  convert h using 1
  funext x
  rw [phiC_ofReal,Complex.ofReal_re]

theorem J_real_analytic (n : ℕ) (r : ℝ) : AnalyticAt ℝ (J n) r := by
  unfold J
  have h := ((phi_real_analytic_everywhere r).iterated_deriv n).pow 2 |>.sub
    (((phi_real_analytic_everywhere r).iterated_deriv (n-1)).mul ((phi_real_analytic_everywhere r).iterated_deriv (n+1)))
  convert h using 1
  funext u
  simp [iteratedDeriv_eq_iterate]

end
end ThetaLevelNine
