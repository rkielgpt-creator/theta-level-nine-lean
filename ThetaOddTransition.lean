module
public import ThetaGlobalAnalytic
@[expose] public section
namespace ThetaLevelNine
open Real Set Filter
open scoped Topology
noncomputable section

/-- A negative-to-positive crossing of a real analytic function forces an
odd-order zero. The supremum of the negative set replaces an enumeration of
isolated zeros and does not require a global discreteness assumption. -/
theorem odd_transition_of_analytic (f : ℝ→ℝ) (hf : Continuous f)
    (ha : ∀ x, AnalyticAt ℝ f x) {B : ℝ} (hB : 0<B)
    (h0 : f 0<0) (hp : 0<f B) :
    ∃ c : ℝ, 0<c ∧ c<B ∧ f c=0 ∧ analyticOrderAt f c≠⊤ ∧
      Odd (analyticOrderNatAt f c) := by
  let S : Set ℝ := {x | 0≤x ∧ x≤B ∧ f x<0}
  have hS0 : (0:ℝ)∈S := ⟨le_rfl,hB.le,h0⟩
  have hS : S.Nonempty := ⟨0,hS0⟩
  have hb : BddAbove S := ⟨B,fun x hx => hx.2.1⟩
  let c := sSup S
  have hcB : c≤B := csSup_le hS (fun _ hx=>hx.2.1)
  have hc0 : 0≤c := le_csSup hb hS0
  have hcl : c∈closure S := csSup_mem_closure hS hb
  have hcneg : f c≤0 := by
    apply le_of_not_gt
    intro h
    have hN : {x | 0<f x} ∈ 𝓝 c := hf.continuousAt.eventually (Ioi_mem_nhds h)
    obtain ⟨x,hx,hxs⟩ := (mem_closure_iff_nhds.mp hcl) _ hN
    exact (not_lt_of_ge hx.le) hxs.2.2
  have hcB' : c<B := by
    refine lt_of_le_of_ne hcB ?_
    intro he
    rw [he] at hcneg
    linarith
  have hc0' : 0<c := by
    have hN : {x | f x<0} ∈ 𝓝 (0:ℝ) := hf.continuousAt.eventually (Iio_mem_nhds h0)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
    let x := min ε B/2
    have hm : 0<min ε B := lt_min hε hB
    have hx : 0<x := by dsimp [x]; linarith
    have hxm : x<min ε B := by dsimp [x]; linarith
    have hxball : x∈Metric.ball (0:ℝ) ε := by
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hx] using lt_of_lt_of_le hxm (min_le_left ε B)
    have hxs : x∈S := ⟨hx.le,(lt_of_lt_of_le hxm (min_le_right ε B)).le,hball hxball⟩
    exact hx.trans_le (le_csSup hb hxs)
  have hc : f c=0 := by
    apply le_antisymm hcneg
    by_contra! hn
    have hN : {x | f x<0} ∈ 𝓝 c := hf.continuousAt.eventually (Iio_mem_nhds hn)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
    let x := c+min ε (B-c)/2
    have hm : 0<min ε (B-c) := lt_min hε (by linarith)
    have hx : c<x := by dsimp [x]; linarith
    have hxm : x-c<min ε (B-c) := by dsimp [x]; linarith
    have hxball : x∈Metric.ball c ε := by
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hx)] using lt_of_lt_of_le hxm (min_le_left ε (B-c))
    have hxs : x∈S := ⟨hc0.trans hx.le,(by linarith [lt_of_lt_of_le hxm (min_le_right ε (B-c))]),hball hxball⟩
    exact (not_lt_of_ge (le_csSup hb hxs)) hx
  have hfin : analyticOrderAt f c≠⊤ := by
    intro ht
    have hN : {x | f x=0} ∈ 𝓝 c := analyticOrderAt_eq_top.mp ht
    obtain ⟨x,hx,hxs⟩ := (mem_closure_iff_nhds.mp hcl) _ hN
    exact (ne_of_lt hxs.2.2) hx
  refine ⟨c,hc0',hcB',hc,hfin,?_⟩
  obtain ⟨g,hg,hg0,he⟩ := (ha c).analyticOrderAt_ne_top.mp hfin
  by_contra! hOdd
  have hev : Even (analyticOrderNatAt f c) := Nat.not_odd_iff_even.mp hOdd
  have he' : ∀ᶠ x in 𝓝 c, f x=(x-c)^analyticOrderNatAt f c*g x := by
    filter_upwards [he] with x hx
    simpa [smul_eq_mul] using hx
  have hgneg : g c<0 := by
    by_contra! hn
    have hgp : 0<g c := lt_of_le_of_ne hn hg0.symm
    have hgN : ∀ᶠ x in 𝓝 c, 0<g x := hg.continuousAt.eventually (Ioi_mem_nhds hgp)
    have hN : {x | f x=(x-c)^analyticOrderNatAt f c*g x ∧ 0<g x} ∈ 𝓝 c := he'.and hgN
    obtain ⟨x,hx,hxs⟩ := (mem_closure_iff_nhds.mp hcl) _ hN
    have hpow : 0≤(x-c)^analyticOrderNatAt f c := hev.pow_nonneg _
    have hfx : 0≤f x := by rw [hx.1]; exact mul_nonneg hpow hx.2.le
    exact (not_lt_of_ge hfx) hxs.2.2
  have hGN : ∀ᶠ x in 𝓝 c, g x<0 := hg.continuousAt.eventually (Iio_mem_nhds hgneg)
  have hN : {x | f x=(x-c)^analyticOrderNatAt f c*g x ∧ g x<0} ∈ 𝓝 c := he'.and hGN
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
  let x := c+min ε (B-c)/2
  have hm : 0<min ε (B-c) := lt_min hε (by linarith)
  have hx : c<x := by dsimp [x]; linarith
  have hxm : x-c<min ε (B-c) := by dsimp [x]; linarith
  have hxball : x∈Metric.ball c ε := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hx)] using lt_of_lt_of_le hxm (min_le_left ε (B-c))
  have hxg := hball hxball
  have hfx : f x<0 := by rw [hxg.1]; exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hx) _) hxg.2
  have hxs : x∈S := ⟨hc0.trans hx.le,(by linarith [lt_of_lt_of_le hxm (min_le_right ε (B-c))]),hfx⟩
  exact (not_lt_of_ge (le_csSup hb hxs)) hx

theorem J9_odd_transition :
    ∃ c : ℝ, 0<c ∧ J 9 c=0 ∧ analyticOrderAt (J 9) c≠⊤ ∧ Odd (analyticOrderNatAt (J 9) c) := by
  obtain ⟨U,hU⟩ := J_far_tail 9 (by norm_num)
  let B := max U 1
  have hB : 0<B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hp : 0<J 9 B := hU B (le_max_left _ _)
  obtain ⟨c,hc,_,hz,hfin,ho⟩ := odd_transition_of_analytic (J 9) (J_continuous 9) (J_real_analytic 9) hB level_nine_counterexample hp
  exact ⟨c,hc,hz,hfin,ho⟩

end
end ThetaLevelNine
