module
public import ThetaSolution
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
namespace ThetaLevelNine
open Polynomial Real Set Filter
open scoped Topology
noncomputable section

theorem phi_derivative_differentiable (r : ℕ) :
    Differentiable ℝ (iteratedDeriv r Analysis.phi) := by
  intro u
  rw [phi_derivative_formula]
  exact (Analysis.series_deriv 1 (X*Q r) u).differentiableAt

def J (n : ℕ) (u : ℝ) : ℝ :=
  (iteratedDeriv n Analysis.phi u)^2 -
    iteratedDeriv (n-1) Analysis.phi u * iteratedDeriv (n+1) Analysis.phi u

theorem J_continuous (n : ℕ) : Continuous (J n) := by
  unfold J
  exact ((phi_derivative_differentiable n).continuous.pow 2).sub ((phi_derivative_differentiable (n-1)).continuous.mul (phi_derivative_differentiable (n+1)).continuous)

theorem level_nine_open_interval : ∃ ε : ℝ, 0 < ε ∧
    ∀ u : ℝ, |u|<ε → J 9 u<0 := by
  have h : J 9 0<0 := level_nine_counterexample
  have hN : {u : ℝ | J 9 u<0} ∈ 𝓝 (0:ℝ) :=
    (J_continuous 9).continuousAt.eventually (Iio_mem_nhds h)
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp hN
  exact ⟨ε,he,fun u hu => hsub (by simpa [Metric.mem_ball, Real.dist_eq] using hu)⟩

theorem phi_log_eighth_formula (x : ℝ) (h : 0 < iteratedDeriv 8 Analysis.phi x) :
    iteratedDeriv 2 (fun u => log (iteratedDeriv 8 Analysis.phi u)) x =
      -J 9 x/(iteratedDeriv 8 Analysis.phi x)^2 := by
  let g := iteratedDeriv 8 Analysis.phi
  have h1 (u : ℝ) : HasDerivAt g (iteratedDeriv 9 Analysis.phi u) u := by
    simpa only [g,iteratedDeriv_succ] using (phi_derivative_differentiable 8 u).hasDerivAt
  have h2 (u : ℝ) : HasDerivAt (iteratedDeriv 9 Analysis.phi) (iteratedDeriv 10 Analysis.phi u) u := by
    simpa only [iteratedDeriv_succ] using (phi_derivative_differentiable 9 u).hasDerivAt
  have hp : ∀ᶠ u in 𝓝 x, 0 < g u :=
    (h1 x).continuousAt.eventually (Ioi_mem_nhds h)
  have hh : deriv (fun u => log (g u)) =ᶠ[𝓝 x] fun u => iteratedDeriv 9 Analysis.phi u / g u := by
    filter_upwards [hp] with u hu
    exact ((h1 u).log hu.ne').deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (fun u => log (g u))) x = _
  rw [hh.deriv_eq]
  change deriv (iteratedDeriv 9 Analysis.phi / g) x = _
  rw [((h2 x).div (h1 x) h.ne').deriv]
  unfold J g
  norm_num
  ring

theorem local_log_eighth_convex : ∃ ε : ℝ, 0 < ε ∧
  ∀ x : ℝ, |x|<ε → 0 < iteratedDeriv 8 Analysis.phi x ∧
    0 < iteratedDeriv 2 (fun u => log (iteratedDeriv 8 Analysis.phi u)) x := by
  obtain ⟨ε,hε,hn⟩ := level_nine_open_interval
  have hp : {u : ℝ | 0 < iteratedDeriv 8 Analysis.phi u} ∈ 𝓝 (0:ℝ) :=
    (phi_derivative_differentiable 8).continuous.continuousAt.eventually
      (Ioi_mem_nhds phi_eighth_pos)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro x hx
  have hpos : 0 < iteratedDeriv 8 Analysis.phi x :=
    hsub (by simpa [Metric.mem_ball,Real.dist_eq] using lt_of_lt_of_le hx (min_le_right _ _))
  refine ⟨hpos,?_⟩
  rw [phi_log_eighth_formula x hpos]
  exact div_pos (neg_pos.mpr (hn x (lt_of_lt_of_le hx (min_le_left _ _)))) (sq_pos_of_pos hpos)

end
end ThetaLevelNine
