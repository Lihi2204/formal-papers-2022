module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and Johnson-Lindenstrauss
   Flattening Conjecture", arXiv:2208.05223 (v1), https://arxiv.org/abs/2208.05223. Original
   paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Papers.arxiv_2208_05223.MatrixOperators

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Modular Johnson–Lindenstrauss Flattening Lemmas, Problem, and Conjecture

This module formalizes the classical Johnson–Lindenstrauss flattening lemmas (original Lipschitz,
Frankl–Maehara, Dasgupta–Gupta deterministic and randomized Gaussian forms, and matrix forms)
together with the modular Johnson–Lindenstrauss flattening problem (including strictly positive and
asymptotically optimal rate functions), conjecture, and invariant-basis-number and `W*`-algebra
variants from Section 2 of K. Mahesh Krishna, *Modular Bourgain-Tzafriri Restricted Invertibility
Conjectures and Johnson-Lindenstrauss Flattening Conjecture* (`arXiv:2208.05223v1`).

## Main declarations

- **Classical real Johnson–Lindenstrauss flattening lemmas**:
  `Papers.«arxiv-2208.05223».exists_lipschitz_johnsonLindenstrauss`,
  `Papers.«arxiv-2208.05223».franklMaeharaDim`,
  `Papers.«arxiv-2208.05223».franklMaeharaDim_def`,
  `Papers.«arxiv-2208.05223».one_le_franklMaeharaDim`,
  `Papers.«arxiv-2208.05223».dasgupta_gupta_bound_lt_franklMaeharaDim`,
  `Papers.«arxiv-2208.05223».exists_map_johnsonLindenstrauss_frankl_maehara`,
  `Papers.«arxiv-2208.05223».gaussian_johnsonLindenstrauss_dasgupta_gupta_prob`,
  `Papers.«arxiv-2208.05223».exists_linearMap_johnsonLindenstrauss_dasgupta_gupta`,
  `Papers.«arxiv-2208.05223».exists_map_johnsonLindenstrauss_dasgupta_gupta`,
  `Papers.«arxiv-2208.05223».exists_matrix_johnsonLindenstrauss`.
- **Modular Johnson–Lindenstrauss flattening predicates, problem, and conjecture**:
  `Papers.«arxiv-2208.05223».IsModularJLFlatteningMatrix`,
  `Papers.«arxiv-2208.05223».IsModularJLFlatteningMatrixMulVec`,
  `Papers.«arxiv-2208.05223».IsModularJLFlatteningMatrix.norm_sq_bounds`,
  `Papers.«arxiv-2208.05223».IsModularJLFlatteningMatrix.mono_dim`,
  `Papers.«arxiv-2208.05223».IsModularJLRateFor`,
  `Papers.«arxiv-2208.05223».IsModularJLRateForMulVec`,
  `Papers.«arxiv-2208.05223».IsModularJLRateFunction`,
  `Papers.«arxiv-2208.05223».IsPosModularJLRateFor`,
  `Papers.«arxiv-2208.05223».IsPosModularJLRateFor.toIsModularJLRateFor`,
  `Papers.«arxiv-2208.05223».IsPosModularJLRateFunction`,
  `Papers.«arxiv-2208.05223».isPosModularJLRateFor_log_max_two_div_sq_iff`,
  `Papers.«arxiv-2208.05223».IsOptimalModularJLRateFor`,
  `Papers.«arxiv-2208.05223».isOptimalModularJLRateFor_iff_add_one`,
  `Papers.«arxiv-2208.05223».IsOptimalModularJLRateFunction`,
  `Papers.«arxiv-2208.05223».IsOptimalModularJLRateFunction.of_forall`,
  `Papers.«arxiv-2208.05223».exists_optimalModularJLRateFor_of_isPosModularJLRateFor`,
  `Papers.«arxiv-2208.05223».exists_optimalModularJLRateFunction_iff`,
  `Papers.«arxiv-2208.05223».isModularJLRateFor_log_div_sq_iff`,
  `Papers.«arxiv-2208.05223».isModularJLRateFunction_log_div_sq_iff`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureFor`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjectureForMulVec`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjecture`,
  `Papers.«arxiv-2208.05223».ModularJLConjectureIBN`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjecture.ibn`,
  `Papers.«arxiv-2208.05223».ModularJLConjectureWStar`,
  `Papers.«arxiv-2208.05223».ModularJohnsonLindenstraussConjecture.wstar`,
  `Papers.«arxiv-2208.05223».isModularJLFlatteningMatrixMulVec_iff_modHom`,
  `Papers.«arxiv-2208.05223».isModularJLRateForMulVec_iff_modHom`,
  `Papers.«arxiv-2208.05223».modularJohnsonLindenstraussConjectureForMulVec_iff_modHom`.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Section 2:
- Theorem 2.1 (`\label{JL}`, lines 153–162): `exists_lipschitz_johnsonLindenstrauss`.
- Theorem 2.2 (lines 164–173): `franklMaeharaDim`,
  `exists_map_johnsonLindenstrauss_frankl_maehara`.
- Theorem 2.3 (lines 174–185):
  `gaussian_johnsonLindenstrauss_dasgupta_gupta_prob`,
  `exists_linearMap_johnsonLindenstrauss_dasgupta_gupta`,
  `exists_map_johnsonLindenstrauss_dasgupta_gupta`.
- Theorem 2.4 (lines 186–195): `exists_matrix_johnsonLindenstrauss`.
- Problem 2.5 (`\label{MODULARPROBLEM}`, lines 198–207):
  `IsModularJLRateFor`, `IsModularJLRateFunction`, `IsPosModularJLRateFor`,
  `IsPosModularJLRateFunction`, `IsOptimalModularJLRateFor`, `IsOptimalModularJLRateFunction`.
- Conjecture 2.6 (`\label{MJLC}`, lines 209–219):
  `ModularJohnsonLindenstraussConjectureFor`, `ModularJohnsonLindenstraussConjecture`.
- Remark 2.7(i) (lines 220–222):
  `ModularJLConjectureIBN`, `ModularJohnsonLindenstraussConjecture.ibn`,
  `ModularJLConjectureWStar`, `ModularJohnsonLindenstraussConjecture.wstar`.

## Formalization notes

In `RESTRICTED.tex` (`arXiv:2208.05223v1`), Problem 2.5 (line 205)
and Conjecture 2.6 (line 217) print $(1 - \varepsilon)$ on both the lower and upper sides of the
modular inner-product distortion inequality, and line 201 writes $\phi(\mathscr{A}, \varepsilon,
M)$ for $\phi(\mathcal{A}, \varepsilon, M)$. Here `IsModularJLFlatteningMatrix`,
`IsModularJLRateFor`, `IsModularJLRateFunction`, and `ModularJohnsonLindenstraussConjectureFor`
implement the repaired $(1 + \varepsilon)$ upper bound and evaluate $\phi$ at $\mathcal{A}$; see
`Papers/arxiv-2208.05223/JohnsonLindenstraussLiteralDisproof.lean` and
`Papers/arxiv-2208.05223/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix NNReal WithCStarModule

namespace Papers.arxiv_2208_05223

/-! ### 1. Classical Real Johnson–Lindenstrauss Flattening Lemmas -/

section ClassicalJL

private lemma eps_cubic_denom_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < ε ^ 2 / 2 - ε ^ 3 / 3 := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
  nlinarith

private lemma eps_sq_div_six_le {ε : ℝ} (hε1 : ε < 1) :
    ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  nlinarith

private lemma four_log_div_cubic_le {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ 24 / ε ^ 2 * Real.log (M : ℝ) := by
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hlog : 0 ≤ 4 * Real.log (M : ℝ) := by positivity [Real.log_pos hM1]
  have hsq : 0 < ε ^ 2 / 6 := by positivity
  calc 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3)
      ≤ 4 * Real.log (M : ℝ) / (ε ^ 2 / 6) :=
        div_le_div_of_nonneg_left hlog hsq (eps_sq_div_six_le hε1)
    _ = 24 / ε ^ 2 * Real.log (M : ℝ) := by ring

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.exp (1 / 2 : ℝ))
    have hcancel : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      field_simp [hexp_pos.ne']
    linarith
  have hlog := Real.log_le_log hexp_pos h2
  rwa [Real.log_exp] at hlog

/-- **Randomized Gaussian Johnson–Lindenstrauss tail guarantee (Dasgupta–Gupta form)**: for
`2 ≤ M`, `0 < ε < 1`, points `x : Fin M → EuclideanSpace ℝ (Fin N)`, and target dimension `m : ℕ`
satisfying `4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * log M < m`, the failure probability under
`ProbabilityTheory.jlGaussianMatrixMeasure m N` that
`ProbabilityTheory.gaussianProjectionLinearMap G` distorts any pairwise squared Euclidean
distance outside `[1 - ε, 1 + ε]` is at most `1 - (M : ℝ)⁻¹` (and strictly less than `1`). -/
theorem gaussian_johnsonLindenstrauss_dasgupta_gupta_prob {M : ℕ} (hM : 2 ≤ M) (N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) < (m : ℝ)) :
    (ProbabilityTheory.jlGaussianMatrixMeasure m N).real
        {G | ∃ j k : Fin M,
          ‖ProbabilityTheory.gaussianProjectionLinearMap G (x j) -
              ProbabilityTheory.gaussianProjectionLinearMap G (x k)‖ ^ 2 <
            (1 - ε) * ‖x j - x k‖ ^ 2 ∨
          (1 + ε) * ‖x j - x k‖ ^ 2 <
            ‖ProbabilityTheory.gaussianProjectionLinearMap G (x j) -
              ProbabilityTheory.gaussianProjectionLinearMap G (x k)‖ ^ 2} ≤
      1 - (M : ℝ)⁻¹ ∧
    (ProbabilityTheory.jlGaussianMatrixMeasure m N).real
        {G | ∃ j k : Fin M,
          ‖ProbabilityTheory.gaussianProjectionLinearMap G (x j) -
              ProbabilityTheory.gaussianProjectionLinearMap G (x k)‖ ^ 2 <
            (1 - ε) * ‖x j - x k‖ ^ 2 ∨
          (1 + ε) * ‖x j - x k‖ ^ 2 <
            ‖ProbabilityTheory.gaussianProjectionLinearMap G (x j) -
              ProbabilityTheory.gaussianProjectionLinearMap G (x k)‖ ^ 2} < 1 := by
  have hd_pos : 0 < ε ^ 2 / 2 - ε ^ 3 / 3 := eps_cubic_denom_pos hε0 hε1
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt_one
  have hm_bound : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) < (m : ℝ) := by
    have heq : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) =
        4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) := by ring
    linarith
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos (by positivity) hd_pos) hm_bound
  have hm_ge_one : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos_real)
  have hexp_le : Real.exp (-(m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ ((M : ℝ) ^ 2)⁻¹ := by
    have hmd : 4 * Real.log (M : ℝ) ≤ (m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) :=
      (div_le_iff₀ hd_pos).mp hm_bound.le
    have h1 : -(m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 ≤ -(2 * Real.log (M : ℝ)) := by linarith
    refine (Real.exp_le_exp.mpr h1).trans_eq ?_
    rw [Real.exp_neg,
      show (2 : ℝ) * Real.log (M : ℝ) = ((2 : ℕ) : ℝ) * Real.log (M : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hM_pos]
  have hM_sub : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
  have hprob_le : (ProbabilityTheory.jlGaussianMatrixMeasure m N).real
      {G | ∃ j k : Fin M,
        ‖ProbabilityTheory.gaussianProjectionLinearMap G (x j) -
            ProbabilityTheory.gaussianProjectionLinearMap G (x k)‖ ^ 2 <
          (1 - ε) * ‖x j - x k‖ ^ 2 ∨
        (1 + ε) * ‖x j - x k‖ ^ 2 <
          ‖ProbabilityTheory.gaussianProjectionLinearMap G (x j) -
            ProbabilityTheory.gaussianProjectionLinearMap G (x k)‖ ^ 2} ≤ 1 - (M : ℝ)⁻¹ := by
    calc (ProbabilityTheory.jlGaussianMatrixMeasure m N).real _
        ≤ (M : ℝ) * ((M : ℝ) - 1) * Real.exp (-(m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) :=
          ProbabilityTheory.measureReal_bad_johnsonLindenstrauss_le hm_ge_one hε0.le hε1 x
      _ ≤ (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le hM_sub
      _ = 1 - (M : ℝ)⁻¹ := by field_simp
  refine ⟨hprob_le, lt_of_le_of_lt hprob_le ?_⟩
  have hMinv : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
  linarith

/-- **Johnson–Lindenstrauss Flattening Lemma (Dasgupta–Gupta linear form)**: for any `M, N : ℕ`,
family `x : Fin M → EuclideanSpace ℝ (Fin N)`, distortion `0 < ε < 1`, and target dimension `m : ℕ`
satisfying `4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log M < m`, there exists a linear map
`f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)` preserving all pairwise squared
distances within `1 ± ε`. -/
theorem exists_linearMap_johnsonLindenstrauss_dasgupta_gupta (M N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) < (m : ℝ)) :
    ∃ f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ j k : Fin M,
        (1 - ε) * ‖x j - x k‖ ^ 2 ≤ ‖f (x j) - f (x k)‖ ^ 2 ∧
          ‖f (x j) - f (x k)‖ ^ 2 ≤ (1 + ε) * ‖x j - x k‖ ^ 2 := by
  by_cases hM : 2 ≤ M
  · refine ProbabilityTheory.exists_linearMap_johnsonLindenstrauss hM hε0 hε1 ?_ x
    have heq : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) =
        4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) := by ring
    linarith [hm.le]
  · refine ⟨0, fun j k ↦ ?_⟩
    have hjk : j = k := Fin.ext (by omega)
    subst hjk
    simp

/-- **Johnson–Lindenstrauss Flattening Lemma (Dasgupta–Gupta map form)**: for any `M, N : ℕ`,
family `x : Fin M → EuclideanSpace ℝ (Fin N)`, distortion `0 < ε < 1`, and target dimension `m : ℕ`
satisfying `4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log M < m`, there exists a map
`f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)` preserving all pairwise squared
distances within `1 ± ε`. -/
theorem exists_map_johnsonLindenstrauss_dasgupta_gupta (M N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : 4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) < (m : ℝ)) :
    ∃ f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m),
      ∀ j k : Fin M,
        (1 - ε) * ‖x j - x k‖ ^ 2 ≤ ‖f (x j) - f (x k)‖ ^ 2 ∧
          ‖f (x j) - f (x k)‖ ^ 2 ≤ (1 + ε) * ‖x j - x k‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_johnsonLindenstrauss_dasgupta_gupta M N x hε0 hε1 hm
  exact ⟨φ, hφ⟩

/-- Explicit target dimension `m(ε, M) = ⌈9 * (1 / (ε ^ 2 - 2 * ε ^ 3 / 3)) * log M⌉₊ + 1` in the
Frankl–Maehara formulation of the Johnson–Lindenstrauss flattening lemma. -/
noncomputable def franklMaeharaDim (ε : ℝ) (M : ℕ) : ℕ :=
  ⌈9 * (1 / (ε ^ 2 - 2 * ε ^ 3 / 3)) * Real.log (M : ℝ)⌉₊ + 1

/-- Definitional formula for `franklMaeharaDim`. -/
theorem franklMaeharaDim_def (ε : ℝ) (M : ℕ) :
    franklMaeharaDim ε M = ⌈9 * (1 / (ε ^ 2 - 2 * ε ^ 3 / 3)) * Real.log (M : ℝ)⌉₊ + 1 :=
  rfl

/-- `franklMaeharaDim ε M` is always at least `1`. -/
theorem one_le_franklMaeharaDim (ε : ℝ) (M : ℕ) : 1 ≤ franklMaeharaDim ε M :=
  Nat.le_add_left 1 _

/-- For `0 < ε < 1 / 2` and any `M : ℕ`, `franklMaeharaDim ε M` strictly exceeds the
Dasgupta–Gupta dimension threshold `4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * log M`. -/
theorem dasgupta_gupta_bound_lt_franklMaeharaDim {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (M : ℕ) :
    4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) < (franklMaeharaDim ε M : ℝ) := by
  set d : ℝ := ε ^ 2 / 2 - ε ^ 3 / 3
  have hd : 0 < d := eps_cubic_denom_pos hε0 (by linarith)
  have hlog : 0 ≤ Real.log (M : ℝ) := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hMpos)
  have h9 : 4 * (1 / d) * Real.log (M : ℝ) ≤
      9 * (1 / (ε ^ 2 - 2 * ε ^ 3 / 3)) * Real.log (M : ℝ) := by
    have hdenom : ε ^ 2 - 2 * ε ^ 3 / 3 = 2 * d := by dsimp [d]; ring
    rw [hdenom]
    have hcoef : 4 * (1 / d) ≤ 9 * (1 / (2 * d)) := by
      have hpos : 0 < 1 / d := one_div_pos.mpr hd
      have heq : 9 * (1 / (2 * d)) = (9 / 2 : ℝ) * (1 / d) := by
        field_simp [hd.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hcoef hlog
  have hceil : 9 * (1 / (ε ^ 2 - 2 * ε ^ 3 / 3)) * Real.log (M : ℝ) ≤
      (⌈9 * (1 / (ε ^ 2 - 2 * ε ^ 3 / 3)) * Real.log (M : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  rw [franklMaeharaDim_def]
  push_cast
  linarith

/-- **Johnson–Lindenstrauss Flattening Lemma (Frankl–Maehara form)**: for `0 < ε < 1 / 2` and
`M : ℕ` satisfying `franklMaeharaDim ε M < M`, any `M` vectors
`x : Fin M → EuclideanSpace ℝ (Fin M)` admit a map
`f : Set.range x → EuclideanSpace ℝ (Fin (franklMaeharaDim ε M))` preserving all pairwise squared
Euclidean distances within `1 ± ε`. -/
theorem exists_map_johnsonLindenstrauss_frankl_maehara {ε : ℝ} (hε0 : 0 < ε)
    (hε_half : ε < 1 / 2) {M : ℕ} (hM : franklMaeharaDim ε M < M)
    (x : Fin M → EuclideanSpace ℝ (Fin M)) :
    ∃ f : Set.range x → EuclideanSpace ℝ (Fin (franklMaeharaDim ε M)),
      ∀ j k : Fin M,
        (1 - ε) * ‖x j - x k‖ ^ 2 ≤
            ‖f ⟨x j, ⟨j, rfl⟩⟩ - f ⟨x k, ⟨k, rfl⟩⟩‖ ^ 2 ∧
          ‖f ⟨x j, ⟨j, rfl⟩⟩ - f ⟨x k, ⟨k, rfl⟩⟩‖ ^ 2 ≤
            (1 + ε) * ‖x j - x k‖ ^ 2 := by
  have hM2 : 2 ≤ M := by
    have h1 := one_le_franklMaeharaDim ε M
    omega
  have hbound : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤
      (franklMaeharaDim ε M : ℝ) := by
    have hlt := dasgupta_gupta_bound_lt_franklMaeharaDim hε0 hε_half M
    have heq : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) =
        4 * (1 / (ε ^ 2 / 2 - ε ^ 3 / 3)) * Real.log (M : ℝ) := by ring
    linarith
  obtain ⟨φ, hφ⟩ :=
    ProbabilityTheory.exists_linearMap_johnsonLindenstrauss hM2 hε0 (by linarith) hbound x
  exact ⟨fun y ↦ φ y.1, fun j k ↦ hφ j k⟩

/-- **Johnson–Lindenstrauss Flattening Lemma (original Lipschitz form)**: there exists a universal
constant `C > 0` such that for all `M, N : ℕ`, points `x : Fin M → EuclideanSpace ℝ (Fin N)`, and
`0 < ε < 1`, there exist a target dimension `m : ℕ` with `m ≤ C * (log M / ε ^ 2)`, a positive
scale `r > 0`, a Lipschitz constant `K : ℝ≥0`, and a `K`-Lipschitz map
`f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)` satisfying
`r * (1 - ε) * ‖x j - x k‖ ≤ ‖f (x j) - f (x k)‖ ≤ r * (1 + ε) * ‖x j - x k‖` for all `j, k`. -/
theorem exists_lipschitz_johnsonLindenstrauss :
    ∃ C > (0 : ℝ), ∀ (M N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin N)) {ε : ℝ},
      0 < ε → ε < 1 →
      ∃ (m : ℕ) (r : ℝ) (K : ℝ≥0)
        (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)),
        0 < r ∧ LipschitzWith K f ∧ (m : ℝ) ≤ C * (Real.log (M : ℝ) / ε ^ 2) ∧
        ∀ j k : Fin M,
          r * (1 - ε) * ‖x j - x k‖ ≤ ‖f (x j) - f (x k)‖ ∧
            ‖f (x j) - f (x k)‖ ≤ r * (1 + ε) * ‖x j - x k‖ := by
  refine ⟨26, by positivity, fun M N x {ε} hε0 hε1 ↦ ?_⟩
  by_cases hM : 2 ≤ M
  · set m : ℕ := ⌈24 * (Real.log (M : ℝ) / ε ^ 2)⌉₊
    have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by positivity) hM_ge2)
    have hε_sq_lt : ε ^ 2 < 1 := by nlinarith
    have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hratio_ge : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ hε_sq_pos]
      nlinarith
    have hm_le : (m : ℝ) ≤ 26 * (Real.log (M : ℝ) / ε ^ 2) := by
      have hceil : (m : ℝ) < 24 * (Real.log (M : ℝ) / ε ^ 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hm_dg : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (m : ℝ) := by
      calc 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3)
          ≤ 24 / ε ^ 2 * Real.log (M : ℝ) := four_log_div_cubic_le hM hε0 hε1
        _ = 24 * (Real.log (M : ℝ) / ε ^ 2) := by ring
        _ ≤ (m : ℝ) := Nat.le_ceil _
    obtain ⟨φ, hφ⟩ :=
      ProbabilityTheory.exists_linearMap_johnsonLindenstrauss hM hε0 hε1 hm_dg x
    let φCLM := φ.toContinuousLinearMap
    refine ⟨m, 1, ‖φCLM‖₊, φCLM, zero_lt_one, φCLM.lipschitzWith, hm_le, fun j k ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hφ j k
    set d := ‖x j - x k‖
    set d' := ‖φCLM (x j) - φCLM (x k)‖
    have hd0 : 0 ≤ d := norm_nonneg _
    have hd'0 : 0 ≤ d' := norm_nonneg _
    have h1ε : 0 ≤ 1 - ε := by linarith
    have h1add : 0 ≤ 1 + ε := by linarith
    have hlo_sq : ((1 - ε) * d) ^ 2 ≤ d' ^ 2 := by
      have hsub : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
      calc ((1 - ε) * d) ^ 2 = (1 - ε) ^ 2 * d ^ 2 := by ring
        _ ≤ (1 - ε) * d ^ 2 := mul_le_mul_of_nonneg_right hsub (sq_nonneg d)
        _ ≤ d' ^ 2 := hlo
    have hhi_sq : d' ^ 2 ≤ ((1 + ε) * d) ^ 2 := by
      have hadd : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
      calc d' ^ 2 ≤ (1 + ε) * d ^ 2 := hhi
        _ ≤ (1 + ε) ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right hadd (sq_nonneg d)
        _ = ((1 + ε) * d) ^ 2 := by ring
    rw [one_mul, one_mul]
    exact ⟨by nlinarith [mul_nonneg h1ε hd0], by nlinarith [mul_nonneg h1add hd0]⟩
  · have hlog0 : Real.log (M : ℝ) = 0 := by
      have hM01 : M = 0 ∨ M = 1 := by omega
      rcases hM01 with rfl | rfl <;> simp
    refine ⟨0, 1, 0, 0, zero_lt_one, LipschitzWith.const 0, by simp [hlog0], fun j k ↦ ?_⟩
    have hjk : j = k := Fin.ext (by omega)
    subst hjk
    simp

/-- **Johnson–Lindenstrauss Flattening Lemma (matrix form)**: there exists a universal constant
`C > 0` such that for all `0 < ε < 1`, `M, N : ℕ`, points `x : Fin M → EuclideanSpace ℝ (Fin N)`,
and `m : ℕ` satisfying `(C / ε ^ 2) * log M < m`, there exists a real `m × N` matrix `A` preserving
all pairwise squared Euclidean distances `‖x j - x k‖ ^ 2` within `1 ± ε`. -/
theorem exists_matrix_johnsonLindenstrauss :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ (M N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin N)) {m : ℕ},
        C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
        ∃ A : Matrix (Fin m) (Fin N) ℝ,
          ∀ j k : Fin M,
            (1 - ε) * ‖x j - x k‖ ^ 2 ≤
                ‖WithLp.toLp 2 (A *ᵥ (x j - x k).ofLp)‖ ^ 2 ∧
              ‖WithLp.toLp 2 (A *ᵥ (x j - x k).ofLp)‖ ^ 2 ≤
                (1 + ε) * ‖x j - x k‖ ^ 2 := by
  refine ⟨24, by positivity, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩
  by_cases hM : 2 ≤ M
  · have hm_dg : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (m : ℝ) :=
      (four_log_div_cubic_le hM hε0 hε1).trans hm.le
    obtain ⟨φ, hφ⟩ :=
      ProbabilityTheory.exists_linearMap_johnsonLindenstrauss hM hε0 hε1 hm_dg x
    let A : Matrix (Fin m) (Fin N) ℝ := Matrix.toEuclideanLin.symm φ
    refine ⟨A, fun j k ↦ ?_⟩
    have hA : WithLp.toLp 2 (A *ᵥ (x j - x k).ofLp) = φ (x j) - φ (x k) := by
      change Matrix.toEuclideanLin A (x j - x k) = φ (x j) - φ (x k)
      rw [LinearEquiv.apply_symm_apply, map_sub]
    rw [hA]
    exact hφ j k
  · refine ⟨0, fun j k ↦ ?_⟩
    have hjk : j = k := Fin.ext (by omega)
    subst hjk
    simp

end ClassicalJL

/-! ### 2. Modular Johnson–Lindenstrauss Flattening Problem and Conjecture -/

universe u

section Definitions

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Pairwise modular Johnson–Lindenstrauss `(1 ± ε)` inner-product bounds for a matrix
`B : Matrix (Fin m) (Fin N) A` acting via the left Hilbert `A`-module homomorphism
`matrixModHom B`. -/
def IsModularJLFlatteningMatrix {M N m : ℕ} (ε : ℝ)
    (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) (B : Matrix (Fin m) (Fin N) A) : Prop :=
  ∀ j k : Fin M,
    (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
        modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ∧
      modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ≤
        (1 + ε) • modularInner (x j - x k) (x j - x k)

theorem isModularJLFlatteningMatrix_def {M N m : ℕ} (ε : ℝ)
    (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) (B : Matrix (Fin m) (Fin N) A) :
    IsModularJLFlatteningMatrix ε x B =
      ∀ j k : Fin M,
        (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
            modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ∧
          modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ≤
            (1 + ε) • modularInner (x j - x k) (x j - x k) :=
  rfl

@[simp, grind =]
theorem isModularJLFlatteningMatrix_iff {M N m : ℕ} {ε : ℝ}
    {x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)} {B : Matrix (Fin m) (Fin N) A} :
    IsModularJLFlatteningMatrix ε x B ↔
      ∀ j k : Fin M,
        (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
            modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ∧
          modularInner (matrixModHom B (x j - x k)) (matrixModHom B (x j - x k)) ≤
            (1 + ε) • modularInner (x j - x k) (x j - x k) :=
  Iff.rfl

/-- Pairwise modular Johnson–Lindenstrauss `(1 ± ε)` inner-product bounds for a matrix
`B : Matrix (Fin m) (Fin N) A` acting via left matrix-vector multiplication
`matrixMulVecCLM B`. -/
def IsModularJLFlatteningMatrixMulVec {M N m : ℕ} (ε : ℝ)
    (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) (B : Matrix (Fin m) (Fin N) A) : Prop :=
  ∀ j k : Fin M,
    (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
        modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ∧
      modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ≤
        (1 + ε) • modularInner (x j - x k) (x j - x k)

theorem isModularJLFlatteningMatrixMulVec_def {M N m : ℕ} (ε : ℝ)
    (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) (B : Matrix (Fin m) (Fin N) A) :
    IsModularJLFlatteningMatrixMulVec ε x B =
      ∀ j k : Fin M,
        (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
            modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ∧
          modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ≤
            (1 + ε) • modularInner (x j - x k) (x j - x k) :=
  rfl

@[simp, grind =]
theorem isModularJLFlatteningMatrixMulVec_iff {M N m : ℕ} {ε : ℝ}
    {x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)} {B : Matrix (Fin m) (Fin N) A} :
    IsModularJLFlatteningMatrixMulVec ε x B ↔
      ∀ j k : Fin M,
        (1 - ε) • modularInner (x j - x k) (x j - x k) ≤
            modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ∧
          modularInner (matrixMulVecCLM B (x j - x k)) (matrixMulVecCLM B (x j - x k)) ≤
            (1 + ε) • modularInner (x j - x k) (x j - x k) :=
  Iff.rfl

/-- Every modular `(1 ± ε)` flattening matrix (`0 ≤ ε ≤ 1`) induces classical `(1 ± ε)` squared
norm bounds in the Hilbert `C*`-module norm on `C⋆ᵐᵒᵈ(A, Fin N → A)`. -/
theorem IsModularJLFlatteningMatrix.norm_sq_bounds {M N m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)}
    {B : Matrix (Fin m) (Fin N) A} (hB : IsModularJLFlatteningMatrix ε x B)
    (j k : Fin M) :
    (1 - ε) * ‖x j - x k‖ ^ 2 ≤ ‖matrixModHom B (x j - x k)‖ ^ 2 ∧
      ‖matrixModHom B (x j - x k)‖ ^ 2 ≤ (1 + ε) * ‖x j - x k‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hB j k
  set u := x j - x k
  set v := matrixModHom B u
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h1add : 0 ≤ 1 + ε := by linarith
  have hnonneg_lo : 0 ≤ (1 - ε) • modularInner u u := by
    have hsq : 1 - ε = √(1 - ε) * √(1 - ε) := (Real.mul_self_sqrt h1ε).symm
    rw [hsq, mul_smul, ← modularInner_smul_right_real, ← modularInner_smul_left_real]
    exact modularInner_self_nonneg _
  have hnorm_lo := CStarAlgebra.norm_le_norm_of_le_of_nonneg hlo hnonneg_lo
  have hnorm_hi := CStarAlgebra.norm_le_norm_of_le_of_nonneg hhi (modularInner_self_nonneg v)
  rw [norm_smul, Real.norm_of_nonneg h1ε, ← norm_sq_eq_norm_modularInner_self,
    ← norm_sq_eq_norm_modularInner_self] at hnorm_lo
  rw [norm_smul, Real.norm_of_nonneg h1add, ← norm_sq_eq_norm_modularInner_self,
    ← norm_sq_eq_norm_modularInner_self] at hnorm_hi
  exact ⟨hnorm_lo, hnorm_hi⟩

/-- Zero-row padding preserves `IsModularJLFlatteningMatrix`: if `x` flattens into `m`
coordinates, then `x` also flattens into any target dimension `m' ≥ m`. -/
theorem IsModularJLFlatteningMatrix.mono_dim {M N m m' : ℕ} (hmm' : m ≤ m') {ε : ℝ}
    {x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)} {B : Matrix (Fin m) (Fin N) A}
    (hB : IsModularJLFlatteningMatrix ε x B) :
    ∃ B' : Matrix (Fin m') (Fin N) A, IsModularJLFlatteningMatrix ε x B' := by
  let B' : Matrix (Fin m') (Fin N) A := fun i j ↦ if h : i.1 < m then B ⟨i.1, h⟩ j else 0
  have hinner : ∀ v : C⋆ᵐᵒᵈ(A, Fin N → A),
      modularInner (matrixModHom B' v) (matrixModHom B' v) =
        modularInner (matrixModHom B v) (matrixModHom B v) := by
    intro v
    rw [modularInner_eq_sum, modularInner_eq_sum]
    have hzero : ∀ i : Fin m', ¬ i.1 < m →
        matrixModHom B' v i * star (matrixModHom B' v i) = 0 := by
      intro i hi
      have hcoord : matrixModHom B' v i = 0 := by
        rw [matrixModHom_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [B', hi]
      rw [hcoord, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m' ↦ i.1 < m)]
    have hrest : (∑ i ∈ Finset.univ.filter (fun i : Fin m' ↦ ¬ i.1 < m),
        matrixModHom B' v i * star (matrixModHom B' v i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
    rw [hrest, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k _
      exact ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 hmm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
        Fin.ext rfl⟩
    · intro i hi
      have him : i.1 < m := (Finset.mem_filter.mp hi).2
      have hcoord : matrixModHom B' v i = matrixModHom B v ⟨i.1, him⟩ := by
        rw [matrixModHom_apply, matrixModHom_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [B', him]
      rw [hcoord]
  refine ⟨B', fun j k ↦ ?_⟩
  simpa only [hinner] using hB j k

end Definitions

section RateAndConjecture

/-- A rate function `ψ : ℝ → ℕ → ℝ` is admissible for modular Johnson–Lindenstrauss flattening
over a unital `C*`-algebra `A` if `ψ ε M > 0` for `0 < ε < 1` and `2 ≤ M`, and there exists a
constant `C > 0` such that every `M`-point configuration in `C⋆ᵐᵒᵈ(A, Fin N → A)` flattens into
`C⋆ᵐᵒᵈ(A, Fin m → A)` via `matrixModHom B` whenever `C * ψ ε M < m`. -/
def IsModularJLRateFor (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ψ : ℝ → ℕ → ℝ) : Prop :=
  (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → 0 < ψ ε M) ∧
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
        C * ψ ε M < (m : ℝ) →
        ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B

theorem isModularJLRateFor_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ψ : ℝ → ℕ → ℝ) :
    IsModularJLRateFor A ψ =
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → 0 < ψ ε M) ∧
        ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
            C * ψ ε M < (m : ℝ) →
            ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B) :=
  rfl

/-- Matrix-vector multiplication (`matrixMulVecCLM`) counterpart of `IsModularJLRateFor`. -/
def IsModularJLRateForMulVec (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ψ : ℝ → ℕ → ℝ) : Prop :=
  (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → 0 < ψ ε M) ∧
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
        C * ψ ε M < (m : ℝ) →
        ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrixMulVec ε x B

theorem isModularJLRateForMulVec_def (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ψ : ℝ → ℕ → ℝ) :
    IsModularJLRateForMulVec A ψ =
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {M : ℕ}, 2 ≤ M → 0 < ψ ε M) ∧
        ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
            C * ψ ε M < (m : ℝ) →
            ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrixMulVec ε x B) :=
  rfl

/-- A family of rate functions `φ` indexed by unital `C*`-algebras in `Type u` is globally
admissible for the modular Johnson–Lindenstrauss flattening problem if `IsModularJLRateFor A (φ A)`
holds for every unital `C*`-algebra `A`. -/
def IsModularJLRateFunction
    (φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ) :
    Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    IsModularJLRateFor A (φ A)

theorem isModularJLRateFunction_def
    (φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ) :
    IsModularJLRateFunction φ =
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        IsModularJLRateFor A (φ A) :=
  rfl

/-- A rate function `ψ : ℝ → ℕ → ℝ` is strictly positive and admissible for modular
Johnson–Lindenstrauss flattening over a unital `C*`-algebra `A` if `0 < ψ ε M` for every
`0 < ε < 1` and every `M : ℕ` (matching codomain `(0, ∞)` on `ℕ` in Problem 2.5), and there
exists a constant `C > 0` such that every `M`-point configuration in `C⋆ᵐᵒᵈ(A, Fin N → A)`
flattens into `C⋆ᵐᵒᵈ(A, Fin m → A)` via `matrixModHom B` whenever `C * ψ ε M < m`. -/
def IsPosModularJLRateFor (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ψ : ℝ → ℕ → ℝ) : Prop :=
  (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, 0 < ψ ε M) ∧
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
        C * ψ ε M < (m : ℝ) →
        ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B

theorem isPosModularJLRateFor_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ψ : ℝ → ℕ → ℝ) :
    IsPosModularJLRateFor A ψ =
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, 0 < ψ ε M) ∧
        ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
            C * ψ ε M < (m : ℝ) →
            ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B) :=
  rfl

/-- Every strictly positive admissible rate `IsPosModularJLRateFor A ψ` is in particular an
admissible rate `IsModularJLRateFor A ψ`. -/
theorem IsPosModularJLRateFor.toIsModularJLRateFor {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ψ : ℝ → ℕ → ℝ} (hψ : IsPosModularJLRateFor A ψ) :
    IsModularJLRateFor A ψ :=
  ⟨fun {_} hε0 hε1 {M} _ ↦ hψ.1 hε0 hε1 M, hψ.2⟩

/-- A family of rate functions `φ` indexed by unital `C*`-algebras in `Type u` is globally
strictly positive and admissible for Problem 2.5 if `IsPosModularJLRateFor A (φ A)` holds for
every unital `C*`-algebra `A`. -/
def IsPosModularJLRateFunction
    (φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ) :
    Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    IsPosModularJLRateFor A (φ A)

theorem isPosModularJLRateFunction_def
    (φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ) :
    IsPosModularJLRateFunction φ =
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        IsPosModularJLRateFor A (φ A) :=
  rfl

/-- **Asymptotic optimality of a modular JL rate over `A`** (Problem 2.5): `φ` is strictly
positive and admissible for `A`, and for every strictly positive admissible rate `ψ` for `A`,
there exists a constant `K > 0` such that `φ ε M ≤ K * max 1 (ψ ε M)` for all `0 < ε < 1` and
`M : ℕ` (flooring `ψ ε M` at `1` since the target dimension condition `C * ψ ε M < m` only tests
natural numbers `m : ℕ`). -/
def IsOptimalModularJLRateFor (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : ℝ → ℕ → ℝ) : Prop :=
  IsPosModularJLRateFor A φ ∧
    ∀ ψ : ℝ → ℕ → ℝ, IsPosModularJLRateFor A ψ →
      ∃ K > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, φ ε M ≤ K * max 1 (ψ ε M)

theorem isOptimalModularJLRateFor_def (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : ℝ → ℕ → ℝ) :
    IsOptimalModularJLRateFor A φ =
      (IsPosModularJLRateFor A φ ∧
        ∀ ψ : ℝ → ℕ → ℝ, IsPosModularJLRateFor A ψ →
          ∃ K > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, φ ε M ≤ K * max 1 (ψ ε M)) :=
  rfl

/-- Equivalent `+ 1` form of `IsOptimalModularJLRateFor`: flooring `ψ ε M` at `1` via
`max 1 (ψ ε M)` coincides up to a factor of `2` with `ψ ε M + 1`. -/
theorem isOptimalModularJLRateFor_iff_add_one (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : ℝ → ℕ → ℝ) :
    IsOptimalModularJLRateFor A φ ↔
      IsPosModularJLRateFor A φ ∧
        ∀ ψ : ℝ → ℕ → ℝ, IsPosModularJLRateFor A ψ →
          ∃ K > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, φ ε M ≤ K * (ψ ε M + 1) := by
  refine and_congr_right fun _ ↦
    forall_congr' fun ψ ↦ imp_congr_right fun hψ ↦ ⟨?_, ?_⟩
  · rintro ⟨K, hK, hle⟩
    refine ⟨K, hK, fun {ε} hε0 hε1 M ↦ ?_⟩
    have hψ_pos : 0 < ψ ε M := hψ.1 hε0 hε1 M
    have hmax : max 1 (ψ ε M) ≤ ψ ε M + 1 := max_le (by linarith) (by linarith)
    exact (hle hε0 hε1 M).trans (mul_le_mul_of_nonneg_left hmax hK.le)
  · rintro ⟨K, hK, hle⟩
    refine ⟨2 * K, by positivity, fun {ε} hε0 hε1 M ↦ ?_⟩
    have hadd : ψ ε M + 1 ≤ 2 * max 1 (ψ ε M) := by
      linarith [le_max_left (1 : ℝ) (ψ ε M), le_max_right (1 : ℝ) (ψ ε M)]
    calc φ ε M ≤ K * (ψ ε M + 1) := hle hε0 hε1 M
      _ ≤ K * (2 * max 1 (ψ ε M)) := mul_le_mul_of_nonneg_left hadd hK.le
      _ = (2 * K) * max 1 (ψ ε M) := by ring

/-- **Global asymptotic optimality for Problem 2.5**: `φ` is a globally strictly positive
admissible rate family and dominates (up to an algebra-dependent constant `K > 0` and unit floor)
every other globally strictly positive admissible rate family `ψ`. -/
def IsOptimalModularJLRateFunction
    (φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ) :
    Prop :=
  IsPosModularJLRateFunction.{u} φ ∧
    ∀ (ψ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ),
      IsPosModularJLRateFunction.{u} ψ →
        ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
          ∃ K > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, φ A ε M ≤ K * max 1 (ψ A ε M)

theorem isOptimalModularJLRateFunction_def
    (φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ) :
    IsOptimalModularJLRateFunction.{u} φ =
      (IsPosModularJLRateFunction.{u} φ ∧
        ∀ (ψ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ),
          IsPosModularJLRateFunction.{u} ψ →
            ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
              ∃ K > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ,
                φ A ε M ≤ K * max 1 (ψ A ε M)) :=
  rfl

/-- Pointwise optimality `IsOptimalModularJLRateFor A (φ A)` across all `A` implies global
optimality `IsOptimalModularJLRateFunction φ`. -/
theorem IsOptimalModularJLRateFunction.of_forall
    {φ : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A], ℝ → ℕ → ℝ}
    (h : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
      IsOptimalModularJLRateFor A (φ A)) :
    IsOptimalModularJLRateFunction.{u} φ :=
  ⟨fun A _ _ _ ↦ (h A).1, fun ψ hψ A _ _ _ ↦ (h A).2 (ψ A) (hψ A)⟩

/-- Whenever a unital `C*`-algebra `A` admits at least one strictly positive modular JL rate
`ψ₀`, it admits an optimal strictly positive modular JL rate `φ` (`IsOptimalModularJLRateFor A φ`),
constructed via the pointwise minimal flattening dimension `m*(ε, M)`. -/
theorem exists_optimalModularJLRateFor_of_isPosModularJLRateFor
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ψ₀ : ℝ → ℕ → ℝ} (hψ₀ : IsPosModularJLRateFor A ψ₀) :
    ∃ φ : ℝ → ℕ → ℝ, IsOptimalModularJLRateFor A φ := by
  classical
  let CanFlatten : ℝ → ℕ → ℕ → Prop := fun ε M m ↦
    ∀ (N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)),
      ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B
  have hex_of_rate : ∀ {ψ : ℝ → ℕ → ℝ} {C : ℝ}, 0 < C →
      (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ, 0 < ψ ε M) →
      (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
        C * ψ ε M < (m : ℝ) → ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ M : ℕ,
        ∃ m : ℕ, CanFlatten ε M m ∧ (m : ℝ) ≤ C * ψ ε M + 1 := by
    intro ψ C hC hpos hFlat ε hε0 hε1 M
    let m : ℕ := Nat.floor (C * ψ ε M) + 1
    have hlt : C * ψ ε M < (m : ℝ) := by
      dsimp [m]
      push_cast
      exact Nat.lt_floor_add_one (C * ψ ε M)
    have hle : (m : ℝ) ≤ C * ψ ε M + 1 := by
      dsimp [m]
      push_cast
      have hnn : 0 ≤ C * ψ ε M := mul_nonneg hC.le (hpos hε0 hε1 M).le
      linarith [Nat.floor_le hnn]
    exact ⟨m, fun N x ↦ hFlat hε0 hε1 M N x hlt, hle⟩
  obtain ⟨hψ₀_pos, C₀, hC₀, hFlat₀⟩ := hψ₀
  let optDim : ℝ → ℕ → ℕ := fun ε M ↦
    if h : ∃ m : ℕ, CanFlatten ε M m then Nat.find h else 0
  let φ : ℝ → ℕ → ℝ := fun ε M ↦ max 1 (optDim ε M : ℝ)
  refine ⟨φ, ⟨fun {ε} _ _ M ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    1, zero_lt_one, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · obtain ⟨m₀, hm₀, _⟩ := hex_of_rate hC₀ hψ₀_pos hFlat₀ hε0 hε1 M
    have hopt_spec : CanFlatten ε M (optDim ε M) := by
      dsimp [optDim]
      split_ifs with hex
      · exact Nat.find_spec hex
      · exact (hex ⟨m₀, hm₀⟩).elim
    have hopt_lt : (optDim ε M : ℝ) < (m : ℝ) := by
      have h1 : (optDim ε M : ℝ) ≤ φ ε M := le_max_right 1 _
      linarith
    have hopt_le : optDim ε M ≤ m := Nat.le_of_lt (Nat.cast_lt.mp hopt_lt)
    obtain ⟨B, hB⟩ := hopt_spec N x
    exact hB.mono_dim hopt_le
  · obtain ⟨hψ_pos, C, hC, hFlat⟩ := hψ
    refine ⟨C + 1, by positivity, fun {ε} hε0 hε1 M ↦ ?_⟩
    obtain ⟨m, hm_flat, hm_le⟩ := hex_of_rate hC hψ_pos hFlat hε0 hε1 M
    have hopt_le : optDim ε M ≤ m := by
      dsimp [optDim]
      split_ifs with hex
      · exact Nat.find_min' hex hm_flat
      · exact (hex ⟨m, hm_flat⟩).elim
    have hmax1 : 1 ≤ max 1 (ψ ε M) := le_max_left 1 _
    have hmax2 : ψ ε M ≤ max 1 (ψ ε M) := le_max_right 1 _
    have hopt_real : (optDim ε M : ℝ) ≤ (C + 1) * max 1 (ψ ε M) := by
      have hm_cast : (optDim ε M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hopt_le
      nlinarith
    have hone_real : (1 : ℝ) ≤ (C + 1) * max 1 (ψ ε M) := by nlinarith
    exact max_le hone_real hopt_real

/-- A globally optimal modular JL rate function (`IsOptimalModularJLRateFunction`) exists in
universe `u` if and only if at least one globally strictly positive modular JL rate function
(`IsPosModularJLRateFunction`) exists in universe `u`. -/
theorem exists_optimalModularJLRateFunction_iff :
    (∃ φ, IsOptimalModularJLRateFunction.{u} φ) ↔
      (∃ ψ, IsPosModularJLRateFunction.{u} ψ) := by
  classical
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.1⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  have hpoint : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
      ∃ φA : ℝ → ℕ → ℝ, IsOptimalModularJLRateFor A φA :=
    fun A _ _ _ ↦ exists_optimalModularJLRateFor_of_isPosModularJLRateFor (hψ A)
  refine ⟨fun A _ _ _ ↦ Classical.choose (hpoint A),
    IsOptimalModularJLRateFunction.of_forall fun A _ _ _ ↦ Classical.choose_spec (hpoint A)⟩

/-- **Modular Johnson–Lindenstrauss Flattening Conjecture** for a fixed unital `C*`-algebra `A`
(via the left Hilbert `A`-module homomorphism `matrixModHom` and with the `(1 + ε)` upper bound):
there exists a constant `C > 0` (which may depend on `A`) such that for all `0 < ε < 1`, `M, N : ℕ`,
`x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)`, and `m : ℕ` with `(C / ε ^ 2) * log M < m`, there exists
`B : Matrix (Fin m) (Fin N) A` satisfying `IsModularJLFlatteningMatrix ε x B`. -/
def ModularJohnsonLindenstraussConjectureFor (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
      C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
      ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B

theorem modularJohnsonLindenstraussConjectureFor_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    ModularJohnsonLindenstraussConjectureFor A =
      ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
          C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
          ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrix ε x B :=
  rfl

/-- `ModularJohnsonLindenstraussConjectureFor A` is equivalent to `IsPosModularJLRateFor A` at the
strictly positive logarithmic rate `(ε, M) ↦ log (max M 2) / ε ^ 2`. -/
theorem isPosModularJLRateFor_log_max_two_div_sq_iff (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    IsPosModularJLRateFor A (fun ε M ↦ Real.log (max M 2 : ℝ) / ε ^ 2) ↔
      ModularJohnsonLindenstraussConjectureFor A := by
  constructor
  · rintro ⟨_, C, hC, h⟩
    refine ⟨C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ ?_⟩
    by_cases hM : 2 ≤ M
    · have hmax : max (M : ℝ) 2 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
      refine h hε0 hε1 M N x ?_
      have heq : C * (Real.log (max (M : ℝ) 2) / ε ^ 2) = C / ε ^ 2 * Real.log (M : ℝ) := by
        rw [hmax]
        ring
      rwa [heq]
    · refine ⟨0, fun j k ↦ ?_⟩
      have hjk : j = k := Fin.ext (by omega)
      subst hjk
      simp
  · rintro ⟨C, hC, h⟩
    refine ⟨fun {ε} hε0 _ M ↦ ?_, C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ h hε0 hε1 M N x ?_⟩
    · have h1lt : (1 : ℝ) < max (M : ℝ) 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
      exact div_pos (Real.log_pos h1lt) (sq_pos_of_pos hε0)
    · have hlog_le : Real.log (M : ℝ) ≤ Real.log (max (M : ℝ) 2) := by
        rcases Nat.eq_zero_or_pos M with rfl | hMpos
        · simp only [Nat.cast_zero, Real.log_zero, max_eq_right zero_le_two]
          exact Real.log_nonneg one_le_two
        · exact Real.log_le_log (by exact_mod_cast hMpos) (le_max_left _ _)
      have hdiv_le : C / ε ^ 2 * Real.log (M : ℝ) ≤ C * (Real.log (max (M : ℝ) 2) / ε ^ 2) := by
        have heq : C * (Real.log (max (M : ℝ) 2) / ε ^ 2) =
            C / ε ^ 2 * Real.log (max (M : ℝ) 2) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hlog_le (div_nonneg hC.le (sq_nonneg ε))
      exact lt_of_le_of_lt hdiv_le hm

/-- Matrix-vector multiplication (`matrixMulVecCLM`) formulation of
`ModularJohnsonLindenstraussConjectureFor`. -/
def ModularJohnsonLindenstraussConjectureForMulVec (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
    ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
      C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
      ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrixMulVec ε x B

theorem modularJohnsonLindenstraussConjectureForMulVec_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    ModularJohnsonLindenstraussConjectureForMulVec A =
      ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ (M N : ℕ) (x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)) {m : ℕ},
          C / ε ^ 2 * Real.log (M : ℝ) < (m : ℝ) →
          ∃ B : Matrix (Fin m) (Fin N) A, IsModularJLFlatteningMatrixMulVec ε x B :=
  rfl

/-- Universe-polymorphic **Modular Johnson–Lindenstrauss Flattening Conjecture** across all unital
`C*`-algebras in `Type u`. -/
def ModularJohnsonLindenstraussConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    ModularJohnsonLindenstraussConjectureFor A

theorem modularJohnsonLindenstraussConjecture_def :
    ModularJohnsonLindenstraussConjecture.{u} =
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        ModularJohnsonLindenstraussConjectureFor A :=
  rfl

/-- Restriction of the modular Johnson–Lindenstrauss flattening conjecture to unital `C*`-algebras
satisfying the invariant basis number (`InvariantBasisNumber`) property. -/
def ModularJLConjectureIBN : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [InvariantBasisNumber A],
    ModularJohnsonLindenstraussConjectureFor A

theorem modularJLConjectureIBN_def :
    ModularJLConjectureIBN.{u} =
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [InvariantBasisNumber A], ModularJohnsonLindenstraussConjectureFor A :=
  rfl

/-- `ModularJohnsonLindenstraussConjecture` implies its restriction `ModularJLConjectureIBN` to
unital `C*`-algebras with invariant basis number. -/
theorem ModularJohnsonLindenstraussConjecture.ibn
    (h : ModularJohnsonLindenstraussConjecture.{u}) : ModularJLConjectureIBN.{u} :=
  fun A _ _ _ _ ↦ h A

/-- Restriction of the modular Johnson–Lindenstrauss flattening conjecture to `W*`-algebras
(`WStarAlgebra`, Remark 2.7(i)). -/
def ModularJLConjectureWStar : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [WStarAlgebra A],
    ModularJohnsonLindenstraussConjectureFor A

theorem modularJLConjectureWStar_def :
    ModularJLConjectureWStar.{u} =
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [WStarAlgebra A],
        ModularJohnsonLindenstraussConjectureFor A :=
  rfl

theorem modularJLConjectureWStar_iff :
    ModularJLConjectureWStar.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [WStarAlgebra A],
        ModularJohnsonLindenstraussConjectureFor A :=
  Iff.rfl

/-- `ModularJohnsonLindenstraussConjecture` implies its restriction `ModularJLConjectureWStar` to
`W*`-algebras. -/
theorem ModularJohnsonLindenstraussConjecture.wstar
    (h : ModularJohnsonLindenstraussConjecture.{u}) : ModularJLConjectureWStar.{u} :=
  fun A _ _ _ _ ↦ h A

/-- `ModularJohnsonLindenstraussConjectureFor A` is equivalent to `IsModularJLRateFor A` at the
logarithmic rate `(ε, M) ↦ log M / ε ^ 2`. -/
theorem isModularJLRateFor_log_div_sq_iff (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    IsModularJLRateFor A (fun ε M ↦ Real.log (M : ℝ) / ε ^ 2) ↔
      ModularJohnsonLindenstraussConjectureFor A := by
  constructor
  · rintro ⟨_, C, hC, h⟩
    refine ⟨C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ h hε0 hε1 M N x ?_⟩
    have heq : C * (Real.log (M : ℝ) / ε ^ 2) = C / ε ^ 2 * Real.log (M : ℝ) := by ring
    rwa [heq]
  · rintro ⟨C, hC, h⟩
    refine ⟨fun {ε} hε0 _ {M} hM ↦ ?_, C, hC, fun {ε} hε0 hε1 M N x {m} hm ↦ h hε0 hε1 M N x ?_⟩
    · have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
      exact div_pos (Real.log_pos hM1) (sq_pos_of_pos hε0)
    · have heq : C / ε ^ 2 * Real.log (M : ℝ) = C * (Real.log (M : ℝ) / ε ^ 2) := by ring
      rwa [heq]

/-- `ModularJohnsonLindenstraussConjecture` is equivalent to `IsModularJLRateFunction` at the
algebra-independent logarithmic rate `(_ , ε, M) ↦ log M / ε ^ 2`. -/
theorem isModularJLRateFunction_log_div_sq_iff :
    IsModularJLRateFunction.{u} (fun _ _ _ _ ε M ↦ Real.log (M : ℝ) / ε ^ 2) ↔
      ModularJohnsonLindenstraussConjecture.{u} :=
  forall_congr' fun A ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    isModularJLRateFor_log_div_sq_iff A

section CommEquiv

variable {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Over a commutative unital `C*`-algebra `A`, `IsModularJLFlatteningMatrixMulVec ε x B` agrees
with `IsModularJLFlatteningMatrix ε x B`. -/
theorem isModularJLFlatteningMatrixMulVec_iff_modHom {M N m : ℕ} {ε : ℝ}
    {x : Fin M → C⋆ᵐᵒᵈ(A, Fin N → A)} {B : Matrix (Fin m) (Fin N) A} :
    IsModularJLFlatteningMatrixMulVec ε x B ↔ IsModularJLFlatteningMatrix ε x B := by
  simp only [isModularJLFlatteningMatrixMulVec_iff, isModularJLFlatteningMatrix_iff,
    matrixMulVecCLM_eq_matrixModHom]

/-- Over a commutative unital `C*`-algebra `A`, `IsModularJLRateForMulVec A ψ` agrees with
`IsModularJLRateFor A ψ`. -/
theorem isModularJLRateForMulVec_iff_modHom (ψ : ℝ → ℕ → ℝ) :
    IsModularJLRateForMulVec A ψ ↔ IsModularJLRateFor A ψ := by
  simp only [isModularJLRateForMulVec_def, isModularJLRateFor_def,
    isModularJLFlatteningMatrixMulVec_iff_modHom]

/-- Over a commutative unital `C*`-algebra `A`, `ModularJohnsonLindenstraussConjectureForMulVec A`
agrees with `ModularJohnsonLindenstraussConjectureFor A`. -/
theorem modularJohnsonLindenstraussConjectureForMulVec_iff_modHom :
    ModularJohnsonLindenstraussConjectureForMulVec A ↔
      ModularJohnsonLindenstraussConjectureFor A := by
  simp only [modularJohnsonLindenstraussConjectureForMulVec_def,
    modularJohnsonLindenstraussConjectureFor_def,
    isModularJLFlatteningMatrixMulVec_iff_modHom]

end CommEquiv

end RateAndConjecture

end Papers.arxiv_2208_05223
