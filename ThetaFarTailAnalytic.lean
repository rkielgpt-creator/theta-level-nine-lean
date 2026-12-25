module
public import ThetaFarTailPolynomial
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp
@[expose] public section
namespace ThetaLevelNine
open Polynomial Real Filter Set
open scoped Topology
noncomputable section

def polyMass (P : ℝ[X]) : ℝ := ∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j|

theorem polyMass_nonneg (P : ℝ[X]) : 0≤polyMass P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem eval_mass_bound (P : ℝ[X]) {x : ℝ} (hx : 1≤x) :
    |P.eval x| ≤ polyMass P*x^P.natDegree := by
  rw [P.eval_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (P.natDegree+1), P.coeff i*x^i| ≤
        ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i*x^i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i| * x^P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      have hx0 : 0≤x := by linarith
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx0 i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by simpa using hi)) (abs_nonneg _)
    _ = _ := by unfold polyMass; rw [Finset.sum_mul]

def tailTerm (P : ℝ[X]) (q : ℝ) (k : ℕ) : ℝ :=
  exp (-((((k+2:ℕ):ℝ)^2-1)*q))*P.eval (((k+2:ℕ):ℝ)^2*q)

def tailMajor (P : ℝ[X]) (k : ℕ) : ℝ :=
  (((k+2:ℕ):ℝ)^(2*P.natDegree))*exp (-((k+2:ℕ):ℝ))

theorem tailMajor_summable (P : ℝ[X]) : Summable (tailMajor P) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul (2*P.natDegree) (show (0:ℝ)<1 by norm_num))
  have hh := h.comp_injective (show Function.Injective (fun k : ℕ=>k+2) from fun _ _ he=>by dsimp at he; omega)
  convert hh using 1 <;> ext k <;> simp [tailMajor,Function.comp_def]

theorem tailMajor_nonneg (P : ℝ[X]) (k : ℕ) : 0≤tailMajor P k := by
  unfold tailMajor
  positivity

theorem tailTerm_bound (P : ℝ[X]) {q : ℝ} (hq : 1≤q) (k : ℕ) :
    |tailTerm P q k| ≤ (polyMass P*q^P.natDegree*exp (-q))*tailMajor P k := by
  let m : ℝ := ((k+2:ℕ):ℝ)
  have hm : 2≤m := by dsimp [m]; exact_mod_cast (show 2≤k+2 by omega)
  have hqm : 1≤m^2*q := by nlinarith [mul_nonneg (show 0≤m^2-1 by nlinarith) (show 0≤q-1 by linarith)]
  have hxe : (m^2-1)*q≥q+m := by
    have h1 : 0≤m^2-2-m := by nlinarith [mul_nonneg (show 0≤m-2 by linarith) (show 0≤m+1 by linarith)]
    nlinarith [mul_nonneg h1 (show 0≤q by linarith),mul_nonneg (show 0≤m by linarith) (show 0≤q-1 by linarith)]
  have hexp : exp (-((m^2-1)*q)) ≤ exp (-q)*exp (-m) := by
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)
  change |exp (-((m^2-1)*q))*P.eval (m^2*q)|≤_
  rw [abs_mul,abs_of_nonneg (exp_nonneg _)]
  calc
    _ ≤ (exp (-q)*exp (-m))*(polyMass P*(m^2*q)^P.natDegree) :=
      mul_le_mul hexp (eval_mass_bound P hqm) (abs_nonneg _) (by positivity)
    _ = _ := by unfold tailMajor; dsimp [m]; rw [mul_pow,pow_mul]; ring

def tailRest (P : ℝ[X]) (q : ℝ) : ℝ := ∑' k, tailTerm P q k

theorem tailRest_bound (P : ℝ[X]) {q : ℝ} (hq : 1≤q) :
    |tailRest P q| ≤ (polyMass P*(∑' k,tailMajor P k))*q^P.natDegree*exp (-q) := by
  have hnom : Summable (fun k => (polyMass P*q^P.natDegree*exp (-q))*tailMajor P k) :=
    (tailMajor_summable P).mul_left _
  have ha : Summable (fun k=>|tailTerm P q k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (tailTerm_bound P hq) hnom
  have hterm : Summable (tailTerm P q) := by
    exact ha.of_abs
  unfold tailRest
  calc
    _ ≤ ∑' k, |tailTerm P q k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=tailTerm P q) (by simpa only [Real.norm_eq_abs] using ha)
    _ ≤ ∑' k, (polyMass P*q^P.natDegree*exp (-q))*tailMajor P k :=
      ha.tsum_le_tsum (tailTerm_bound P hq) hnom
    _ = _ := by rw [tsum_mul_left]; ring

def tailConstant (P : ℝ[X]) : ℝ := polyMass P*(∑' k,tailMajor P k)

theorem tailConstant_nonneg (P : ℝ[X]) : 0≤tailConstant P :=
  mul_nonneg (polyMass_nonneg _) (tsum_nonneg (tailMajor_nonneg _))

theorem tailRest_tendsto_zero (P : ℝ[X]) :
    Tendsto (tailRest P) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun q : ℝ=>tailConstant P*(q^P.natDegree*exp (-q)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
    rw [Real.norm_eq_abs,← mul_assoc]
    exact tailRest_bound P hq
  · have h : Tendsto (fun q : ℝ=>tailConstant P*(q^P.natDegree*exp (-q))) atTop (𝓝 (tailConstant P*0)) :=
      tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P.natDegree)
    simpa using h

theorem polynomial_mul_tail_tendsto_zero (P Q : ℝ[X]) :
    Tendsto (fun q=> P.eval q*tailRest Q q) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun q : ℝ=>(polyMass P*tailConstant Q)*(q^(P.natDegree+Q.natDegree)*exp (-q)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (polyMass P*q^P.natDegree)*(tailConstant Q*q^Q.natDegree*exp (-q)) :=
        mul_le_mul (eval_mass_bound P hq) (tailRest_bound Q hq) (abs_nonneg _) (mul_nonneg (polyMass_nonneg _) (pow_nonneg (by linarith : 0≤q) _))
      _ = _ := by rw [pow_add]; ring
  · have h : Tendsto (fun q : ℝ=>(polyMass P*tailConstant Q)*(q^(P.natDegree+Q.natDegree)*exp (-q))) atTop (𝓝 ((polyMass P*tailConstant Q)*0)) :=
      tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (P.natDegree+Q.natDegree))
    simpa using h

def baseQ (u : ℝ) : ℝ := Real.pi * exp (4*u)

theorem normalized_series_exact (P : ℝ[X]) (u : ℝ) :
    Analysis.series 1 P u = exp (u-baseQ u)*(P.eval (baseQ u)+tailRest P (baseQ u)) := by
  unfold Analysis.series
  rw [← (Analysis.mode_summable 1 P u).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,Nat.zero_add]
  have hfirst : Analysis.mode 1 P 1 u = exp (u-baseQ u)*P.eval (baseQ u) := by
    simp [Analysis.mode,Analysis.q,baseQ]
  rw [hfirst]
  have hterm (k : ℕ) : Analysis.mode 1 P (k+1+1) u =
      exp (u-baseQ u)*tailTerm P (baseQ u) k := by
    unfold Analysis.mode Analysis.q tailTerm baseQ
    rw [←mul_assoc,←exp_add]
    push_cast
    congr 1
    · congr 1
      ring
    · congr 1
      ring
  rw [show (fun k : ℕ => Analysis.mode 1 P (k+1+1) u) =
    fun k=> exp (u-baseQ u)*tailTerm P (baseQ u) k from funext hterm,tsum_mul_left]
  unfold tailRest
  ring

def normalizedMode (j : ℕ) (q : ℝ) : ℝ := (p j).eval q+tailRest (p j) q

theorem normalized_phi_derivative (j : ℕ) (u : ℝ) :
    iteratedDeriv j Analysis.phi u = exp (u-baseQ u)*normalizedMode j (baseQ u) := by
  rw [phi_derivative_formula]
  exact normalized_series_exact (p j) u

def tailError (n : ℕ) (q : ℝ) : ℝ :=
  2*(p (n+1)).eval q*tailRest (p (n+1)) q +
    tailRest (p (n+1)) q*tailRest (p (n+1)) q -
    (p n).eval q*tailRest (p (n+2)) q -
    (p (n+2)).eval q*tailRest (p n) q -
    tailRest (p n) q*tailRest (p (n+2)) q

theorem tailError_tendsto_zero (n : ℕ) : Tendsto (tailError n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun q=> (2:ℝ)*((p (n+1)).eval q*tailRest (p (n+1)) q)) atTop (𝓝 (2*0)) :=
    tendsto_const_nhds.mul (polynomial_mul_tail_tendsto_zero (p (n+1)) (p (n+1)))
  have h2 := (tailRest_tendsto_zero (p (n+1))).mul (tailRest_tendsto_zero (p (n+1)))
  have h3 := polynomial_mul_tail_tendsto_zero (p n) (p (n+2))
  have h4 := polynomial_mul_tail_tendsto_zero (p (n+2)) (p n)
  have h5 := (tailRest_tendsto_zero (p n)).mul (tailRest_tendsto_zero (p (n+2)))
  have hh := (((h1.add h2).sub h3).sub h4).sub h5
  convert hh using 1
  · funext q
    unfold tailError
    ring
  · norm_num

theorem normalized_J_exact (n : ℕ) (u : ℝ) :
    J (n+1) u = exp (u-baseQ u)^2 *
        ((tailPoly n).eval (baseQ u)+tailError n (baseQ u)) := by
  unfold J
  simp only [Nat.add_sub_cancel,normalized_phi_derivative,tailPoly,tailError,normalizedMode,
    eval_sub,eval_pow,eval_mul]
  ring

theorem baseQ_atTop : Tendsto baseQ atTop atTop := by
  unfold baseQ
  exact (tendsto_const_mul_atTop_of_pos (by positivity : (0:ℝ)<Real.pi)).2
    (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<4)).2 tendsto_id))

theorem J_far_tail (n : ℕ) (hn : 1≤n) : ∃ U : ℝ, ∀ u, U≤u → J n u>0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpoly : Tendsto (tailPoly n).eval atTop atTop :=
    (tailPoly n).tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (by rw [(tailPoly_degree_positive n).1]; omega))
      (tailPoly_degree_positive n).2.le
  have hp : ∀ᶠ q : ℝ in atTop, 1<(tailPoly n).eval q := hpoly.eventually_gt_atTop 1
  have he : ∀ᶠ q : ℝ in atTop, -1<tailError n q := (tailError_tendsto_zero n) (Ioi_mem_nhds (by norm_num))
  have hb : ∀ᶠ u : ℝ in atTop, J (n+1) u>0 := by
    filter_upwards [baseQ_atTop.eventually hp,baseQ_atTop.eventually he] with u hpu heu
    rw [normalized_J_exact]
    exact mul_pos (by positivity) (by linarith)
  simpa [eventually_atTop,Nat.add_comm] using hb

theorem J9_positive_zero : ∃ t : ℝ, 0<t ∧ J 9 t=0 := by
  have h0 : J 9 0<0 := level_nine_counterexample
  obtain ⟨U,hU⟩ := J_far_tail 9 (by norm_num)
  let B := max U 1
  have hB : 0<B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hp : 0<J 9 B := hU B (le_max_left _ _)
  have h := intermediate_value_Icc hB.le (J_continuous 9).continuousOn
  have hz : (0:ℝ) ∈ Icc (J 9 0) (J 9 B) := ⟨h0.le,hp.le⟩
  obtain ⟨t,ht,hzt⟩ := h hz
  refine ⟨t,?_,hzt⟩
  have hnonzero : t≠0 := by intro ht0; rw [ht0] at hzt; linarith
  exact lt_of_le_of_ne ht.1 hnonzero.symm

end
end ThetaLevelNine
