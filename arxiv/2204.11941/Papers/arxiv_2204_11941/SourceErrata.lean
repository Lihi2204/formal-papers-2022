module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941 (v1), https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11941.AsymptoticExtinction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Disproofs (`arXiv:2204.11941`)

Formalizes concrete disproofs on interior `StemCellParams` instances and special-function
identities for the seven intermediate formula discrepancies in
`arxiv.tex`:

1. `Papers.arxiv_2204_11941.erratum_dynamics_offspring_ne_progenyPGFB`: the $B$-cell offspring
   probabilities $(q^2, 2pq, p^2)$ in `(dynamics)` (`arxiv.tex:66-68`) yield univariate PGF
   $(q + p y)^2 \ne h_B(x, y) = (p + q y)^2$ (`arxiv.tex:88`).
2. `Papers.arxiv_2204_11941.erratum_whittakerM_hypergeometric_exponent`: the Section 3
   Whittaker-hypergeometric relation (`arxiv.tex:114`) writes $z^{a + 1/2}$ instead of
   $z^{b + 1/2}$ in $M(a, b, z)$.
3. `Papers.arxiv_2204_11941.erratum_meanCellB_forcing_coeff`: Section 4.1 (`arxiv.tex:144-153`)
   writes the $E_B$ forcing coefficient as $2\lambda_A(1 - \alpha)$ instead of $2\lambda_A\alpha$.
4. `Papers.arxiv_2204_11941.erratum_theorem1c_backward_ode_missing_FA`: the Supplement proof of
   Theorem 1(c) (`arxiv.tex:451`) omits the factor $F_A$ in $-\lambda_A F_A$.
5. `Papers.arxiv_2204_11941.noncriticalBFAOfConst_eq_iff` and
   `Papers.arxiv_2204_11941.erratum_noncriticalBKappa_half_specialization`: initial-condition
   equivalence for $F_A(\bar{z}) = x$ and disproof of the Supplement's $\alpha = 1/2$ specialization
   $-\mu(x + y)/4$ in $\kappa$ (`arxiv.tex:498`).
6. `Papers.arxiv_2204_11941.erratum_theorem2c_kappa0_theta2_sq`: the Supplement proof of
   Theorem 2(c) (`arxiv.tex:545`) writes $(1 + \theta_2^2)$ instead of $(1 + \theta_2)$ in
   $\kappa_0$.
7. `Papers.arxiv_2204_11941.erratum_theorem2c_prefactor_and_rate`: the Supplement proof of
   Theorem 2(c) (`arxiv.tex:583, 595-596`) writes $p^2$ instead of $(p^2)^{-\theta_1}$ for
   $-1 < \theta_1 < 0$, repeats the exponent $-\lambda_B(p - q)\theta_1 t$ instead of
   $\lambda_B(p - q)t$ for $\theta_1 < -1$, and omits the $-\mu\alpha(1 - \alpha)(q^2 - p^2)/q^4$
   prefactor term.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2204_11941

/-- Disproof 1 (`arxiv.tex:66-68` vs `88`): on interior `P` (`lamA := 1, lamB := 1, alpha := 1/2,
p := 1/4`, which satisfies `P.IsSupercriticalB`), the offspring distribution `(q^2, 2pq, p^2)`
from `(dynamics)` has PGF at `0` distinct from `progenyPGFB P.p P.q 0 0`. -/
theorem erratum_dynamics_offspring_ne_progenyPGFB :
    let P : StemCellParams :=
      ⟨1, 1, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    P.IsSupercriticalB ∧
      TauCeti.Probability.pgf id
          (ProbabilityTheory.binaryOffspringMeasure (P.q ^ 2) (2 * P.p * P.q) (P.p ^ 2)) 0 ≠
        progenyPGFB P.p P.q 0 0 := by
  intro P
  have hsup : P.IsSupercriticalB := by
    change P.p < P.q
    rw [StemCellParams.q_def]
    norm_num [P]
  refine ⟨hsup, ?_⟩
  have hq : 0 ≤ P.q ^ 2 := sq_nonneg P.q
  have hpq : 0 ≤ 2 * P.p * P.q :=
    mul_nonneg (mul_nonneg zero_le_two P.p_nonneg) P.q_nonneg
  have hp : 0 ≤ P.p ^ 2 := sq_nonneg P.p
  rw [ProbabilityTheory.pgf_binaryOffspringMeasure hq hpq hp, progenyPGFB_def,
    StemCellParams.q_def]
  norm_num [P]

/-- Disproof 2 (`arxiv.tex:114`): replacing the exponent
`b + 1/2` by `a + 1/2` in `M(a, b, z)` disagrees with `Complex.whittakerM 1 (1 / 2) 2`. -/
theorem erratum_whittakerM_hypergeometric_exponent :
    Complex.exp (-(2 : ℂ) / 2) * (2 : ℂ) ^ ((1 : ℂ) + 1 / 2) *
        Complex.kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) 2 ≠
      Complex.whittakerM 1 (1 / 2) 2 := by
  have h1 : Complex.whittakerM 1 (1 / 2) 2 = 2 * Complex.exp (-(2 : ℂ) / 2) :=
    Complex.whittakerM_one_half 2
  have h2 :
      Complex.whittakerM 1 (1 / 2) 2 =
        Complex.exp (-(2 : ℂ) / 2) * (2 : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2) *
          Complex.kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) 2 :=
    Complex.whittakerM_def 1 (1 / 2) 2
  have hexp : Complex.exp (-(2 : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hpow1 : (2 : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2) = 2 := by
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
  have hk : Complex.kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) 2 = 1 := by
    rw [hpow1] at h2
    have hmul :
        (2 * Complex.exp (-(2 : ℂ) / 2)) *
            Complex.kummerM ((1 / 2 : ℂ) - 1 + 1 / 2) (1 + 2 * (1 / 2 : ℂ)) 2 =
          2 * Complex.exp (-(2 : ℂ) / 2) := by
      linear_combination -h2 + h1
    exact mul_left_cancel₀ (mul_ne_zero h2_ne hexp) (by simpa [mul_one] using hmul)
  have hpow_add : (2 : ℂ) ^ ((1 : ℂ) + 1 / 2) = 2 * (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_add _ _ h2_ne, Complex.cpow_one]
  intro heq
  rw [hk, hpow_add, h1] at heq
  have hhalf_eq : (2 : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    have hmul : (2 * Complex.exp (-(2 : ℂ) / 2)) * (2 : ℂ) ^ (1 / 2 : ℂ) =
        (2 * Complex.exp (-(2 : ℂ) / 2)) * 1 := by
      linear_combination heq
    exact mul_left_cancel₀ (mul_ne_zero h2_ne hexp) hmul
  have hsq : (2 : ℂ) = 1 := by
    calc
      (2 : ℂ) = (2 : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2) := by
        rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
      _ = (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) := Complex.cpow_add _ _ h2_ne
      _ = 1 * 1 := by rw [hhalf_eq]
      _ = 1 := one_mul 1
  exact absurd hsq (by norm_num)

/-- Disproof 3 (`arxiv.tex:144-153`, Section 4.1): on interior `P` (`lamA := 1, lamB := 1,
alpha := 1/4, p := 1/2`), (a) the true $B$-cell forcing coefficient $2\lambda_A\alpha E_A(0)$
differs from Section 4.1's $2\lambda_A(1 - \alpha)E_A(0)$, (b) `meanCellBGeneral P 1` differs
from `meanCellBExact P 1`, and (c) `meanCellBGeneral P` does not satisfy the true $E_B$ ODE at
`t = 0`. -/
theorem erratum_meanCellB_forcing_coeff :
    let P : StemCellParams :=
      ⟨1, 1, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    2 * P.lamA * P.alpha * meanCellA P 0 ≠ 2 * P.lamA * (1 - P.alpha) * meanCellA P 0 ∧
      meanCellBGeneral P 1 ≠ meanCellBExact P 1 ∧
      ¬ HasDerivAt (meanCellBGeneral P)
        (2 * P.lamA * P.alpha * meanCellA P 0 +
          P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBGeneral P 0) 0 := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · rw [meanCellA_zero]
    norm_num [P]
  · intro heq
    have hgen :
        meanCellBGeneral P 1 =
          (2 * P.lamA * (1 - P.alpha) /
              (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
            (Real.exp (P.lamA * (1 - 2 * P.alpha) * 1) -
              Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * 1)) := rfl
    rw [hgen, meanCellBExact_def, StemCellParams.q_def] at heq
    norm_num [P] at heq
    have hexp1 : Real.exp (1 / 2 : ℝ) = 1 := by linarith
    have hgt : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  · intro hd_true
    have hne : P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2) ≠ 0 := by
      rw [StemCellParams.q_def]
      norm_num [P]
    have hd_gen := hasDerivAt_meanCellBGeneral hne 0
    have hderiv_eq := hd_true.unique hd_gen
    rw [meanCellA_zero, meanCellBGeneral_zero, StemCellParams.q_def] at hderiv_eq
    norm_num [P] at hderiv_eq

/-- Disproof 4 (`arxiv.tex:451`, Supplement `Proof of Theorem 1c`): on interior `P` (`lamA := 1,
lamB := 1, alpha := 1/4, p := 1/4`), (a) the Supplement's line-451 RHS without `F_A` disagrees
with the backward ODE RHS at `(0, 0)`, and (b) no solution `(FA, FB)` of
`SatisfiesBackwardSystem P 0 0 (Ici 0)` satisfies the line-451 derivative at `t = 0`. -/
theorem erratum_theorem1c_backward_ode_missing_FA :
    let P : StemCellParams :=
      ⟨1, 1, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩;
    -(P.lamA : ℂ) + (P.lamA : ℂ) * ((1 - (P.alpha : ℂ)) * 0 + (P.alpha : ℂ) * 0) ^ 2 ≠
        -(P.lamA : ℂ) * 0 + (P.lamA : ℂ) * progenyPGFA (P.alpha : ℂ) 0 0 ∧
      ∀ FA FB : ℝ → ℂ, SatisfiesBackwardSystem P 0 0 (Ici 0) FA FB →
        ¬ HasDerivAt FA
          (-(P.lamA : ℂ) +
            (P.lamA : ℂ) * ((1 - (P.alpha : ℂ)) * FA 0 + (P.alpha : ℂ) * FB 0) ^ 2) 0 := by
  intro P
  have ha :
      -(P.lamA : ℂ) + (P.lamA : ℂ) * ((1 - (P.alpha : ℂ)) * 0 + (P.alpha : ℂ) * 0) ^ 2 ≠
        -(P.lamA : ℂ) * 0 + (P.lamA : ℂ) * progenyPGFA (P.alpha : ℂ) 0 0 := by
    rw [progenyPGFA_def]
    norm_num [P]
  refine ⟨ha, fun FA FB hsys hd_wrong ↦ ?_⟩
  rcases hsys with ⟨hFA0, hFB0, hderiv⟩
  have hd_true := (hderiv 0 self_mem_Ici).1
  have heq := hd_wrong.unique hd_true
  rw [hFA0, hFB0] at heq
  exact ha heq

/-- Initial-condition bridge lemma for Theorem 1(c): when `aPlus + C * aMinus ≠ 0`, the general
solution `noncriticalBFAOfConst P C` evaluates to `x` at `zBar = noncriticalBP P y` if and only
if `(bPlus + C * bMinus) / (aPlus + C * aMinus) = noncriticalBKappa P x y`. -/
theorem noncriticalBFAOfConst_eq_iff {P : StemCellParams} (hP : P.IsNoncriticalB)
    (hα : P.alpha ≠ 1) (C x y : ℂ) (hy : y ≠ 1) (hzBar : noncriticalBP P y ≠ 0) :
    let zBar : ℂ := noncriticalBP P y
    let q : ℂ := (P.q : ℂ)
    let θ₁ : ℂ := noncriticalBTheta1 P
    let θ₂ : ℂ := noncriticalBTheta2 P
    let θ₃ : ℂ := noncriticalBTheta3 P
    let aPlus : ℂ := zBar ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P zBar
    let bPlus : ℂ :=
      (1 + θ₁) / 2 * zBar ^ (-(1 - θ₁) / 2) * noncriticalBF0Plus P zBar +
        ((1 + θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 + θ₁)) * zBar ^ ((1 + θ₁) / 2) *
          noncriticalBF1Plus P zBar
    let aMinus : ℂ := zBar ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P zBar
    let bMinus : ℂ :=
      (1 - θ₁) / 2 * zBar ^ (-(1 + θ₁) / 2) * noncriticalBF0Minus P zBar +
        ((1 - θ₁ + θ₂) ^ 2 - θ₃ ^ 2) / (4 * q ^ 2 * (1 - θ₁)) * zBar ^ ((1 - θ₁) / 2) *
          noncriticalBF1Minus P zBar
    aPlus + C * aMinus ≠ 0 →
      (noncriticalBFAOfConst P C (noncriticalBP P y) = x ↔
        (bPlus + C * bMinus) / (aPlus + C * aMinus) = noncriticalBKappa P x y) := by
  intro zBar q θ₁ θ₂ θ₃ aPlus bPlus aMinus bMinus hdenom
  have hzBar0 : zBar ≠ 0 := hzBar
  have hpq_real : P.p - P.q ≠ 0 := sub_ne_zero.mpr hP
  have hmu : (noncriticalBMu P : ℂ) ≠ 0 := by
    rw [noncriticalBMu_def]
    exact_mod_cast div_ne_zero P.lamA_pos.ne' (mul_ne_zero P.lamB_pos.ne' hpq_real)
  have hα1 : 1 - (P.alpha : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hα.symm)
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hpq : (P.p : ℂ) - (P.q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hP)
  have hpq_sum : (P.p : ℂ) + (P.q : ℂ) = 1 := by exact_mod_cast P.p_add_q
  have hzBar_sub_q2 : zBar - q ^ 2 = ((P.p : ℂ) - (P.q : ℂ)) / (1 - y) := by
    dsimp only [zBar, q]
    rw [noncriticalBP_def, div_sub' hy1]
    congr 1
    linear_combination ((P.p : ℂ) - (P.q : ℂ)) * hpq_sum
  have hzq : zBar - q ^ 2 ≠ 0 := by
    rw [hzBar_sub_q2]
    exact div_ne_zero hpq hy1
  have hfb0 : (zBar - (P.p : ℂ) ^ 2) / (zBar - q ^ 2) = y := by
    have hzBar_sub_p2 : zBar - (P.p : ℂ) ^ 2 = y * ((P.p : ℂ) - (P.q : ℂ)) / (1 - y) := by
      dsimp only [zBar]
      rw [noncriticalBP_def, div_sub' hy1]
      congr 1
      linear_combination y * ((P.p : ℂ) - (P.q : ℂ)) * hpq_sum
    rw [hzBar_sub_p2, hzBar_sub_q2]
    field_simp [hy1, hpq]
  have hpref : -zBar / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hzBar0) (mul_ne_zero hmu (pow_ne_zero 2 hα1))
  change noncriticalBFAOfConst P C zBar = x ↔
    (bPlus + C * bMinus) / (aPlus + C * aMinus) = noncriticalBKappa P x y
  rw [noncriticalBFAOfConst_def, noncriticalBKappa_def]
  change (-zBar / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
      ((bPlus + C * bMinus) /
          (zBar ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P zBar +
            C * zBar ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P zBar) +
        (1 + θ₂) / (2 * (zBar - q ^ 2)) -
        (1 / zBar - ((noncriticalBMu P : ℂ) / zBar) *
          (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
            ((zBar - (P.p : ℂ) ^ 2) / (zBar - q ^ 2)) - 1)) / 2) = x ↔
    (bPlus + C * bMinus) / (aPlus + C * aMinus) =
      (1 / zBar) * (-(noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2 * x +
        (1 + (noncriticalBMu P : ℂ) -
          2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (noncriticalBMu P : ℂ) * y) / 2) -
        (1 + θ₂) / (2 * (zBar - q ^ 2))
  have hden_eq :
      zBar ^ ((1 + θ₁) / 2) * noncriticalBF0Plus P zBar +
        C * zBar ^ ((1 - θ₁) / 2) * noncriticalBF0Minus P zBar = aPlus + C * aMinus := by
    dsimp only [aPlus, aMinus]
    ring
  rw [hden_eq, hfb0]
  generalize bPlus = Bplus
  generalize bMinus = Bminus
  generalize aPlus + C * aMinus = D at hdenom ⊢
  have hid :
      (-zBar / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
          ((Bplus + C * Bminus) / D + (1 + θ₂) / (2 * (zBar - q ^ 2)) -
            (1 / zBar - ((noncriticalBMu P : ℂ) / zBar) *
              (2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * y - 1)) / 2) - x =
        (-zBar / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2)) *
          ((Bplus + C * Bminus) / D -
            ((1 / zBar) * (-(noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2 * x +
              (1 + (noncriticalBMu P : ℂ) -
                2 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * (noncriticalBMu P : ℂ) * y) / 2) -
              (1 + θ₂) / (2 * (zBar - q ^ 2)))) := by
    field_simp [hmu, hα1, hzBar0, hzq, hdenom]
    ring
  rw [← sub_eq_zero, hid, mul_eq_zero, or_iff_right hpref, sub_eq_zero]

/-- Disproof 5 (`arxiv.tex:498`, Supplement `Proof of Theorem 1c`): on interior `P` (`lamA := 1,
lamB := 1, alpha := 1/4, p := 1/4`) at `x := 1/2, y := 1/3`, the Supplement's formula for
$\kappa$ using $-\mu(x + y)/4$ (the $\alpha = 1/2$ specialization) disagrees with
`noncriticalBKappa P x y`. -/
theorem erratum_noncriticalBKappa_half_specialization :
    let P : StemCellParams :=
      ⟨1, 1, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    let x : ℂ := (1 / 2 : ℂ)
    let y : ℂ := (1 / 3 : ℂ)
    let kappaSupp : ℂ :=
      ((1 - y) / ((P.p : ℂ) ^ 2 - y * (P.q : ℂ) ^ 2)) *
        (-(noncriticalBMu P : ℂ) * (x + y) / 4 + (1 + (noncriticalBMu P : ℂ)) / 2 -
          (1 + noncriticalBTheta2 P) * ((P.p : ℂ) ^ 2 - y * (P.q : ℂ) ^ 2) /
            (2 * ((P.p : ℂ) - (P.q : ℂ))))
    kappaSupp ≠ noncriticalBKappa P x y := by
  intro P x y kappaSupp heq
  dsimp only [kappaSupp] at heq
  rw [noncriticalBKappa_def, noncriticalBP_def, noncriticalBMu_def, StemCellParams.q_def] at heq
  generalize noncriticalBTheta2 P = θ₂ at heq
  norm_num [P, x, y] at heq
  ring_nf at heq
  norm_num at heq

/-- Disproof 6 (`arxiv.tex:545`, Supplement `Proof of Theorem 2c`): on interior `P` (`lamA := 1,
lamB := 1, alpha := 1/4, p := 1/4`), the Supplement's formula for $\kappa_0$ using
`(1 + (noncriticalBTheta2 P) ^ 2)` disagrees with `noncriticalBKappa P 0 0`. -/
theorem erratum_theorem2c_kappa0_theta2_sq :
    let P : StemCellParams :=
      ⟨1, 1, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    let kappa0Supp : ℂ :=
      (1 / (P.p : ℂ) ^ 2) *
        ((1 + (noncriticalBMu P : ℂ)) / 2 -
          (1 + (noncriticalBTheta2 P) ^ 2) * (P.p : ℂ) ^ 2 / (2 * ((P.p : ℂ) - (P.q : ℂ))))
    kappa0Supp ≠ noncriticalBKappa P 0 0 := by
  intro P kappa0Supp heq
  have hq : P.q = 3 / 4 := by
    rw [StemCellParams.q_def]
    norm_num [P]
  have hμ : noncriticalBMu P = -2 := by
    rw [noncriticalBMu_def, hq]
    norm_num [P]
  have hθ₂_sq : (noncriticalBTheta2 P) ^ 2 = -(1 / 3 : ℂ) := by
    rw [noncriticalBTheta2_def, hq, hμ]
    have hrad :
        (((3 / 4 : ℝ) : ℂ) ^ 2 -
            4 * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) * ((-2 : ℝ) : ℂ) *
              ((P.p : ℂ) - ((3 / 4 : ℝ) : ℂ))) =
          -(3 / 16 : ℂ) := by
      norm_num [P]
    rw [hrad, div_pow, sq, ← Complex.cpow_add _ _ (by norm_num),
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
    norm_num [P]
  have h1 : kappa0Supp = -7 + (noncriticalBTheta2 P) ^ 2 := by
    dsimp only [kappa0Supp]
    rw [hq, hμ]
    norm_num [P]
    ring
  have h2 : noncriticalBKappa P 0 0 = -7 + noncriticalBTheta2 P := by
    rw [noncriticalBKappa_def, noncriticalBP_def, hq, hμ]
    norm_num [P]
    ring
  have hθ₂ : noncriticalBTheta2 P = -(1 / 3 : ℂ) := by
    linear_combination -heq + h1 - h2 + hθ₂_sq
  have hsq : (-(1 / 3 : ℂ)) ^ 2 = -(1 / 3 : ℂ) := by
    calc
      (-(1 / 3 : ℂ)) ^ 2 = (noncriticalBTheta2 P) ^ 2 := by rw [hθ₂]
      _ = -(1 / 3 : ℂ) := hθ₂_sq
  norm_num at hsq

/-- Disproof 7 (`arxiv.tex:583, 595-596`, Supplement `Proof of Theorem 2c`): on interior `P₁`
(`lamA := 9, lamB := 16, alpha := 1/2, p := 7/32`, with `-1 < noncriticalBTheta1Real P₁`) and
interior `P₂` (`lamA := 4, lamB := 1, alpha := 1/4, p := 1/4`, with `noncriticalBTheta1Real P₂ < -1`
and `P₂.alpha ≠ 1/2`), (a) line 583 writes `p^2` instead of `(p^2)^(-θ₁)`, (b) line 596 writes
decay exponent `-λ_B(p - q)θ₁` instead of `λ_B(p - q)`, and (c) the Supplement omits the nonzero
prefactor term `μ α (1 - α) (q^2 - p^2) / q^4`, so its prefactor differs from the
`theorem2c_supercriticalB_rate_lt_neg_one` limit. -/
theorem erratum_theorem2c_prefactor_and_rate :
    let P₁ : StemCellParams :=
      ⟨9, 16, 1 / 2, 7 / 32, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    let P₂ : StemCellParams :=
      ⟨4, 1, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    (-1 < noncriticalBTheta1Real P₁ ∧
      ((P₁.p ^ 2 : ℝ) : ℂ) ≠ ((P₁.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P₁ : ℂ))) ∧
    (noncriticalBTheta1Real P₂ < -1 ∧ P₂.alpha ≠ 1 / 2 ∧
      Real.exp (-P₂.lamB * (P₂.p - P₂.q) * noncriticalBTheta1Real P₂ * 1) ≠
        Real.exp (P₂.lamB * (P₂.p - P₂.q) * 1) ∧
      (noncriticalBMu P₂ : ℂ) * (P₂.alpha : ℂ) * (1 - (P₂.alpha : ℂ)) *
          ((P₂.q : ℂ) ^ 2 - (P₂.p : ℂ) ^ 2) / (P₂.q : ℂ) ^ 4 ≠ 0 ∧
      -((P₂.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P₂ : ℂ) * (1 - (P₂.alpha : ℂ)) ^ 2) *
          (((1 + noncriticalBTheta1 P₂ + noncriticalBTheta2 P₂) ^ 2 - noncriticalBTheta3 P₂ ^ 2) /
              (4 * (P₂.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P₂)) -
            (1 + noncriticalBTheta2 P₂) / (2 * (P₂.q : ℂ) ^ 2)) ≠
        -((P₂.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P₂ : ℂ) * (1 - (P₂.alpha : ℂ)) ^ 2) *
          (((1 + noncriticalBTheta1 P₂ + noncriticalBTheta2 P₂) ^ 2 - noncriticalBTheta3 P₂ ^ 2) /
              (4 * (P₂.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P₂)) -
            (1 + noncriticalBTheta2 P₂) / (2 * (P₂.q : ℂ) ^ 2) -
            (noncriticalBMu P₂ : ℂ) * (P₂.alpha : ℂ) * (1 - (P₂.alpha : ℂ)) *
              ((P₂.q : ℂ) ^ 2 - (P₂.p : ℂ) ^ 2) / (P₂.q : ℂ) ^ 4)) := by
  intro P₁ P₂
  have hθ₁_1 : noncriticalBTheta1Real P₁ = -(24 / 25) := by
    rw [noncriticalBTheta1Real_def, noncriticalBMu_def, StemCellParams.q_def]
    dsimp only [P₁]
    rw [show (1 - 7 / 32 : ℝ) ^ 2 - 4 * (1 / 2) * (1 - 1 / 2) * (7 / 32) ^ 2 =
        (24 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hθ₁_1_gt : -1 < noncriticalBTheta1Real P₁ := by linarith
  have ha :
      ((P₁.p ^ 2 : ℝ) : ℂ) ≠ ((P₁.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P₁ : ℂ)) := by
    rw [hθ₁_1]
    dsimp only [P₁]
    rw [show -((-(24 / 25 : ℝ) : ℝ) : ℂ) = ((24 / 25 : ℝ) : ℂ) by push_cast; ring,
      show (((7 / 32 : ℝ) ^ 2 : ℝ) : ℂ) = ((49 / 1024 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 49 / 1024)]
    intro heq
    have hr : (49 / 1024 : ℝ) = (49 / 1024 : ℝ) ^ (24 / 25 : ℝ) := Complex.ofReal_injective heq
    have hpow : (49 / 1024 : ℝ) ^ 25 = ((49 / 1024 : ℝ) ^ (24 / 25 : ℝ)) ^ 25 :=
      congrArg (· ^ 25) hr
    rw [← Real.rpow_natCast ((49 / 1024 : ℝ) ^ (24 / 25 : ℝ)) 25,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 49 / 1024),
      show (24 / 25 : ℝ) * (25 : ℕ) = (24 : ℕ) by norm_num, Real.rpow_natCast] at hpow
    norm_num at hpow
  have hθ₁_2_eq : noncriticalBTheta1Real P₂ = -(32 / 3) * Real.sqrt (33 / 64) := by
    rw [noncriticalBTheta1Real_def, noncriticalBMu_def, StemCellParams.q_def]
    dsimp only [P₂]
    ring_nf
  have hsqrt : (5 / 8 : ℝ) < Real.sqrt (33 / 64) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hθ₁_2_lt : noncriticalBTheta1Real P₂ < -1 := by linarith
  have hb :
      Real.exp (-P₂.lamB * (P₂.p - P₂.q) * noncriticalBTheta1Real P₂ * 1) ≠
        Real.exp (P₂.lamB * (P₂.p - P₂.q) * 1) := by
    refine Real.exp_injective.ne ?_
    have hcoeff : P₂.lamB * (P₂.p - P₂.q) = -(1 / 2) := by
      rw [StemCellParams.q_def]
      norm_num [P₂]
    have hcoeff_neg : -P₂.lamB * (P₂.p - P₂.q) = 1 / 2 := by linarith
    rw [hcoeff, hcoeff_neg]
    linarith
  have hterm :
      (noncriticalBMu P₂ : ℂ) * (P₂.alpha : ℂ) * (1 - (P₂.alpha : ℂ)) *
          ((P₂.q : ℂ) ^ 2 - (P₂.p : ℂ) ^ 2) / (P₂.q : ℂ) ^ 4 ≠ 0 := by
    rw [noncriticalBMu_def, StemCellParams.q_def]
    norm_num [P₂]
  have hc_pref :
      -((P₂.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P₂ : ℂ) * (1 - (P₂.alpha : ℂ)) ^ 2) *
          (((1 + noncriticalBTheta1 P₂ + noncriticalBTheta2 P₂) ^ 2 - noncriticalBTheta3 P₂ ^ 2) /
              (4 * (P₂.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P₂)) -
            (1 + noncriticalBTheta2 P₂) / (2 * (P₂.q : ℂ) ^ 2)) ≠
        -((P₂.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P₂ : ℂ) * (1 - (P₂.alpha : ℂ)) ^ 2) *
          (((1 + noncriticalBTheta1 P₂ + noncriticalBTheta2 P₂) ^ 2 - noncriticalBTheta3 P₂ ^ 2) /
              (4 * (P₂.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P₂)) -
            (1 + noncriticalBTheta2 P₂) / (2 * (P₂.q : ℂ) ^ 2) -
            (noncriticalBMu P₂ : ℂ) * (P₂.alpha : ℂ) * (1 - (P₂.alpha : ℂ)) *
              ((P₂.q : ℂ) ^ 2 - (P₂.p : ℂ) ^ 2) / (P₂.q : ℂ) ^ 4) := by
    intro heq
    have hpref0 :
        -((P₂.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P₂ : ℂ) * (1 - (P₂.alpha : ℂ)) ^ 2) ≠ 0 := by
      rw [noncriticalBMu_def, StemCellParams.q_def]
      norm_num [P₂]
    set X : ℂ := -((P₂.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P₂ : ℂ) * (1 - (P₂.alpha : ℂ)) ^ 2)
    set Y : ℂ :=
      ((1 + noncriticalBTheta1 P₂ + noncriticalBTheta2 P₂) ^ 2 - noncriticalBTheta3 P₂ ^ 2) /
          (4 * (P₂.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P₂)) -
        (1 + noncriticalBTheta2 P₂) / (2 * (P₂.q : ℂ) ^ 2)
    set Z : ℂ :=
      (noncriticalBMu P₂ : ℂ) * (P₂.alpha : ℂ) * (1 - (P₂.alpha : ℂ)) *
        ((P₂.q : ℂ) ^ 2 - (P₂.p : ℂ) ^ 2) / (P₂.q : ℂ) ^ 4
    have hmul0 : X * Z = 0 := by linear_combination heq
    exact (mul_ne_zero hpref0 hterm) hmul0
  exact ⟨⟨hθ₁_1_gt, ha⟩, ⟨hθ₁_2_lt, by norm_num [P₂], hb, hterm, hc_pref⟩⟩

end Papers.arxiv_2204_11941

end
