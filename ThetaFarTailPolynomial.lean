module
public import ThetaAnalyticSquareRoot
@[expose] public section
namespace ThetaLevelNine
open Polynomial Real
noncomputable section

def p (j : ℕ) : ℝ[X] := X*Q j

theorem p_recurrence (j : ℕ) :
    p (j+1)=C 4*X*(p j).derivative+(1-C 4*X)*p j := by
  unfold p
  rw [Q]
  simp [Polynomial.derivative_mul,Polynomial.C_ofNat]
  ring

theorem p_degree_leading (j : ℕ) :
    (p j).natDegree=j+2 ∧ (p j).leadingCoeff=2*(-4:ℝ)^j := by
  induction j with
  | zero =>
    have hp : p 0=C 2*X^2+C (-3)*X := by unfold p Q; simp [Polynomial.C_ofNat,Polynomial.C_neg]; ring
    rw [hp]
    have hd : (C (-3:ℝ)*X).natDegree < (C (2:ℝ)*X^2).natDegree := by norm_num
    rw [natDegree_add_eq_left_of_natDegree_lt hd,leadingCoeff_add_of_degree_lt' (degree_lt_degree hd)]
    norm_num
  | succ j ih =>
    have hn : p j≠0 := by
      intro hz
      rw [hz,natDegree_zero] at ih
      omega
    let L := C 4*X*(p j).derivative+p j
    let H := C (-4)*X*p j
    have hp : p (j+1)=L+H := by rw [p_recurrence]; dsimp [L,H]; simp [Polynomial.C_ofNat,Polynomial.C_neg]; ring
    have hH : H.natDegree=j+3 := by
      unfold H
      rw [natDegree_mul (by simp) hn, natDegree_mul (by norm_num) X_ne_zero]
      simp [ih.1]
      omega
    have hL : L.natDegree≤j+2 := by
      unfold L
      apply (natDegree_add_le _ _).trans
      refine max_le ?_ ih.1.le
      have hd := natDegree_derivative_le (p j)
      have hd' : (C (4:ℝ)*X).natDegree≤1 := by simp
      exact (natDegree_mul_le_of_le hd' hd).trans (by rw [ih.1]; omega)
    have hlt : L.natDegree<H.natDegree := by omega
    rw [hp,natDegree_add_eq_right_of_natDegree_lt hlt,leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),hH]
    constructor
    · omega
    · unfold H
      rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one,ih.2,pow_succ]
      ring

def tailPoly (n : ℕ) : ℝ[X] := (p (n+1))^2-p n*p (n+2)

theorem tailPoly_wronskian (n : ℕ) :
    tailPoly n=C 4*X*(p (n+1)*(p n).derivative-(p (n+1)).derivative*p n) := by
  unfold tailPoly
  nth_rw 1 [show n+2=n+1+1 by omega, p_recurrence (n+1)]
  have h := p_recurrence n
  calc
    _ = p (n+1)*(C 4*X*(p n).derivative+(1-C 4*X)*p n)-
      p n*(C 4*X*(p (n+1)).derivative+(1-C 4*X)*p (n+1)) := by rw [←h]; ring
    _ = _ := by ring

theorem tailPoly_degree_positive (n : ℕ) :
    (tailPoly n).natDegree=2*n+5 ∧ 0 < (tailPoly n).leadingCoeff := by
  rw [tailPoly_wronskian]
  let A := p (n+1)*(p n).derivative
  let B := (p (n+1)).derivative*p n
  have hdeg (j : ℕ) := (p_degree_leading j).1
  have hlead (j : ℕ) := (p_degree_leading j).2
  have hp (j : ℕ) : p j≠0 := by
    intro h
    have hn := hdeg j
    rw [h,natDegree_zero] at hn
    omega
  have hpd (j : ℕ) : (p j).derivative≠0 := by
    apply derivative_ne_zero.mpr
    rw [hdeg]
    omega
  have hder (j : ℕ) : (p j).derivative.natDegree=j+1 := by
    rw [natDegree_derivative,hdeg]
    omega
  have hA : A.natDegree=2*n+4 := by
    unfold A
    rw [natDegree_mul (hp _) (hpd _),hdeg,hder]
    omega
  have hB : B.natDegree=2*n+4 := by
    unfold B
    rw [natDegree_mul (hpd _) (hp _),hdeg,hder]
    omega
  have hcA : A.coeff (2*n+4) = (p (n+1)).leadingCoeff * ((p n).leadingCoeff * (n+2:ℝ)) := by
    rw [←hA,←leadingCoeff]
    unfold A
    rw [leadingCoeff_mul,leadingCoeff_derivative,hdeg]
    push_cast
    ring
  have hcB : B.coeff (2*n+4) = ((p (n+1)).leadingCoeff * (n+3:ℝ))*(p n).leadingCoeff := by
    rw [←hB,←leadingCoeff]
    unfold B
    rw [leadingCoeff_mul,leadingCoeff_derivative,hdeg]
    push_cast
    ring
  have hc : 0 < (A-B).coeff (2*n+4) := by
    rw [coeff_sub,hcA,hcB,hlead,hlead,pow_succ]
    have hn : (-4:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    nlinarith [sq_pos_of_ne_zero hn]
  have hAB : (A-B).natDegree=2*n+4 := by
    exact le_antisymm ((natDegree_sub_le _ _).trans (by rw [hA,hB,max_self])) (le_natDegree_of_ne_zero hc.ne')
  have hne : A-B≠0 := by intro h; rw [h,coeff_zero] at hc; exact lt_irrefl _ hc
  have hpos : 0 < (A-B).leadingCoeff := by rwa [leadingCoeff,hAB]
  change (C 4*X*(A-B)).natDegree=2*n+5 ∧ 0 < (C 4*X*(A-B)).leadingCoeff
  rw [natDegree_mul (by simp) hne, natDegree_mul (by norm_num) X_ne_zero,hAB,
    leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
  constructor
  · simp; omega
  · positivity

end
end ThetaLevelNine
