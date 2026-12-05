module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.BivariateDiffOperators
public import Papers.arxiv_2205_00495.SPMAveraging

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Multivariate Free Convolution via $\mathcal{SPM}$-Bi-Invariant Random Matrices

This module formalizes Section 4.1 of Adam W. Marcus, *Finite Free Point
Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Deterministic $\mathcal{SPM}$-averaging theorem (`avg_spm_transGenCharPoly`)**: averaging
   $q_{A + Q_1 C R, B + Q_2 D R}$ uniformly over
   $(Q_1, Q_2, R) \in \mathcal{SPM}_{n_1} \times \mathcal{SPM}_{n_2} \times \mathcal{SPM}_k$
   yields $F(\partial_x \partial_y, \partial_x \partial_z)
   G(\partial_x \partial_y, \partial_x \partial_z)\{x^k y^{n_1} z^{n_2}\}$.
2. **Probabilistic multivariate convolution (`IsJointSPMBiInvariant`,
   `expect_transGenCharPoly_add_of_isJointSPMBiInvariant`,
   `expect_transGenCharPoly_add_of_isSPMBiInvariant`, `sharpness_thm_lg_without_indep`)**:
   joint $\mathcal{SPM}$-bi-invariance, closure under independence, the probabilistic convolution
   formula with explicit independence and finite $L^{2k}$ moment hypotheses, and a sharpness
   counterexample on `rademacherMeasure 1 2` showing independence between $C$ and $D$ cannot be
   omitted.

## Main declarations

- `Papers.arxiv_2205_00495.avg_spm_transGenCharPoly`
- `Papers.arxiv_2205_00495.IsJointSPMBiInvariant`,
  `Papers.arxiv_2205_00495.isJointSPMBiInvariant_def`,
  `Papers.arxiv_2205_00495.IsSPMBiInvariant.isJointSPMBiInvariant_of_indepFun`,
  `Papers.arxiv_2205_00495.expect_transGenCharPoly_add_of_isJointSPMBiInvariant`,
  `Papers.arxiv_2205_00495.expect_transGenCharPoly_add_of_isSPMBiInvariant`,
  `Papers.arxiv_2205_00495.sharpness_thm_lg_without_indep`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- `\label{thm:lg}`: `avg_spm_transGenCharPoly`, `IsJointSPMBiInvariant`,
  `expect_transGenCharPoly_add_of_isJointSPMBiInvariant`,
  `expect_transGenCharPoly_add_of_isSPMBiInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Nat

/-! ### 1. Deterministic $\mathcal{SPM}$-Averaging Theorem for $q_{A, B}$ -/

section DeterministicPolynomialAveraging

private theorem descFactorial_add_mul {N c₁ c₂ : ℕ} :
    N.descFactorial (c₁ + c₂) = N.descFactorial c₁ * (N - c₁).descFactorial c₂ := by
  induction c₂ with
  | zero => simp
  | succ c₂ ih =>
      rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]; ring

private theorem choose_div_choose_mul_descFactorial {N c₁ c₂ : ℕ} (h : c₁ + c₂ ≤ N) :
    (((N - c₁).choose c₂ : ℝ) / (N.choose c₂ : ℝ)) *
        (N.descFactorial c₁ : ℝ) * (N.descFactorial c₂ : ℝ) =
      (N.descFactorial (c₁ + c₂) : ℝ) := by
  have h1 : (N.descFactorial c₂ : ℝ) = (c₂ ! : ℝ) * (N.choose c₂ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N c₂
  have h2 : ((N - c₁).descFactorial c₂ : ℝ) = (c₂ ! : ℝ) * ((N - c₁).choose c₂ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (N - c₁) c₂
  have hch : (N.choose c₂ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hadd : (N.descFactorial (c₁ + c₂) : ℝ) =
      (N.descFactorial c₁ : ℝ) * ((N - c₁).descFactorial c₂ : ℝ) := by
    exact_mod_cast descFactorial_add_mul
  rw [h1, h2] at *
  field_simp [hch]; rw [hadd, h2]; ring

private theorem conv_sum_eq_coeff_bivarPolyDiffApply_mul {n₁ n₂ k r s : ℕ}
    (hr : r ≤ n₁) (hs : s ≤ n₂) (hrs : r + s ≤ k) (F G : MvPolynomial (Fin 2) ℝ) :
    (∑ a₂ ∈ Finset.range (r + 1), ∑ b₂ ∈ Finset.range (s + 1),
      (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
        (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
        (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
        (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).coeff
          (fin3Exp (k - (r - a₂ + (s - b₂))) (n₁ - (r - a₂)) (n₂ - (s - b₂))) *
        (bivarPolyDiffApply G (monomialXYZ k n₁ n₂)).coeff
          (fin3Exp (k - (a₂ + b₂)) (n₁ - a₂) (n₂ - b₂))) =
      (bivarPolyDiffApply (F * G) (monomialXYZ k n₁ n₂)).coeff
        (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) := by
  have hswap : (∑ x ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (s + 1),
      F.coeff (fin2Exp x b) * G.coeff (fin2Exp (r - x) (s - b))) =
      ∑ a₂ ∈ Finset.range (r + 1), ∑ b₂ ∈ Finset.range (s + 1),
        F.coeff (fin2Exp (r - a₂) (s - b₂)) * G.coeff (fin2Exp a₂ b₂) := by
    rw [← Finset.sum_range_reflect (fun x ↦ ∑ b ∈ Finset.range (s + 1),
      F.coeff (fin2Exp x b) * G.coeff (fin2Exp (r - x) (s - b))) (r + 1)]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    have ha2 : a₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    rw [← Finset.sum_range_reflect (fun b ↦
      F.coeff (fin2Exp (r - a₂) b) * G.coeff (fin2Exp (r - (r - a₂)) (s - b))) (s + 1)]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    have hb2 : b₂ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
    rw [show r - (r - a₂) = a₂ by omega, show s - (s - b₂) = b₂ by omega]
  rw [coeff_bivarPolyDiffApply_monomialXYZ (F * G) hr hs hrs, coeff_mul_fin2Exp_mvPoly, hswap,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
  have ha2 : a₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
  have hb2 : b₂ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
  rw [coeff_bivarPolyDiffApply_monomialXYZ F (by omega : r - a₂ ≤ n₁) (by omega : s - b₂ ≤ n₂)
      (by omega : r - a₂ + (s - b₂) ≤ k),
    coeff_bivarPolyDiffApply_monomialXYZ G (by omega : a₂ ≤ n₁) (by omega : b₂ ≤ n₂)
      (by omega : a₂ + b₂ ≤ k)]
  have hc1 := choose_div_choose_mul_descFactorial (N := n₁) (by omega : (r - a₂) + a₂ ≤ n₁)
  have hc2 := choose_div_choose_mul_descFactorial (N := n₂) (by omega : (s - b₂) + b₂ ≤ n₂)
  have hck := choose_div_choose_mul_descFactorial (N := k)
    (by omega : (r - a₂ + (s - b₂)) + (a₂ + b₂) ≤ k)
  rw [show r - a₂ + a₂ = r by omega] at hc1
  rw [show s - b₂ + b₂ = s by omega] at hc2
  rw [show r - a₂ + (s - b₂) + (a₂ + b₂) = r + s by omega] at hck
  calc (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
        (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
        (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
        (F.coeff (fin2Exp (r - a₂) (s - b₂)) * (k.descFactorial (r - a₂ + (s - b₂)) : ℝ) *
          (n₁.descFactorial (r - a₂) : ℝ) * (n₂.descFactorial (s - b₂) : ℝ)) *
        (G.coeff (fin2Exp a₂ b₂) * (k.descFactorial (a₂ + b₂) : ℝ) *
          (n₁.descFactorial a₂ : ℝ) * (n₂.descFactorial b₂ : ℝ))
      = F.coeff (fin2Exp (r - a₂) (s - b₂)) * G.coeff (fin2Exp a₂ b₂) *
          ((((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
            (k.descFactorial (r - a₂ + (s - b₂)) : ℝ) * (k.descFactorial (a₂ + b₂) : ℝ)) *
          ((((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
            (n₁.descFactorial (r - a₂) : ℝ) * (n₁.descFactorial a₂ : ℝ)) *
          ((((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
            (n₂.descFactorial (s - b₂) : ℝ) * (n₂.descFactorial b₂ : ℝ)) := by ring
    _ = F.coeff (fin2Exp (r - a₂) (s - b₂)) * G.coeff (fin2Exp a₂ b₂) *
          (k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) * (n₂.descFactorial s : ℝ) := by
        rw [hck, hc1, hc2]

/-- Deterministic $\mathcal{SPM}$-averaging theorem for transformed generalized characteristic
polynomials: for deterministic $A, C \in \mathcal{M}_{n_1, k}(\mathbb{R})$ and
$B, D \in \mathcal{M}_{n_2, k}(\mathbb{R})$ with $q_{A, B} = F(\partial_x \partial_y,
\partial_x \partial_z)\{x^k y^{n_1} z^{n_2}\}$ and $q_{C, D} = G(\partial_x \partial_y,
\partial_x \partial_z)\{x^k y^{n_1} z^{n_2}\}$, averaging $q_{A + Q_1 C R, B + Q_2 D R}$ uniformly
over $(Q_1, Q_2, R) \in \mathcal{SPM}_{n_1} \times \mathcal{SPM}_{n_2} \times \mathcal{SPM}_k$
yields $F(\partial_x \partial_y, \partial_x \partial_z)
G(\partial_x \partial_y, \partial_x \partial_z)\{x^k y^{n_1} z^{n_2}\}$. -/
theorem avg_spm_transGenCharPoly {n₁ n₂ k : ℕ}
    (A C : Matrix (Fin n₁) (Fin k) ℝ) (B D : Matrix (Fin n₂) (Fin k) ℝ)
    (F G : MvPolynomial (Fin 2) ℝ)
    (hAF : transGenCharPoly A B = bivarPolyDiffApply F (monomialXYZ k n₁ n₂))
    (hCG : transGenCharPoly C D = bivarPolyDiffApply G (monomialXYZ k n₁ n₂)) :
    ((Fintype.card (SignedPerm n₁) : ℝ)⁻¹ * (Fintype.card (SignedPerm n₂) : ℝ)⁻¹ *
        (Fintype.card (SignedPerm k) : ℝ)⁻¹) •
      ∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        transGenCharPoly (A + signedPermMatrix g₁ * C * signedPermMatrix h)
          (B + signedPermMatrix g₂ * D * signedPermMatrix h) =
      bivarPolyDiffApply (F * G) (monomialXYZ k n₁ n₂) := by
  classical
  ext m
  by_cases hm : ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      m = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, coeff_transGenCharPoly_minor _ _ hr hs hrs,
      avg_spm_minorSumCoeff A C B D hr hs hrs]
    have hAB : ∀ a₁ b₁, a₁ ≤ n₁ → b₁ ≤ n₂ → a₁ + b₁ ≤ k → minorSumCoeff A B a₁ b₁ =
        (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).coeff
          (fin3Exp (k - (a₁ + b₁)) (n₁ - a₁) (n₂ - b₁)) := fun a₁ b₁ ha hb hab ↦ by
      rw [← hAF, coeff_transGenCharPoly_minor A B ha hb hab]
    have hCD : ∀ a₂ b₂, a₂ ≤ n₁ → b₂ ≤ n₂ → a₂ + b₂ ≤ k → minorSumCoeff C D a₂ b₂ =
        (bivarPolyDiffApply G (monomialXYZ k n₁ n₂)).coeff
          (fin3Exp (k - (a₂ + b₂)) (n₁ - a₂) (n₂ - b₂)) := fun a₂ b₂ ha hb hab ↦ by
      rw [← hCG, coeff_transGenCharPoly_minor C D ha hb hab]
    have hrew : (∑ a₂ ∈ Finset.range (r + 1), ∑ b₂ ∈ Finset.range (s + 1),
        (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
          (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
          (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
          minorSumCoeff A B (r - a₂) (s - b₂) * minorSumCoeff C D a₂ b₂) =
        ∑ a₂ ∈ Finset.range (r + 1), ∑ b₂ ∈ Finset.range (s + 1),
          (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
            (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
            (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
            (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).coeff
              (fin3Exp (k - (r - a₂ + (s - b₂))) (n₁ - (r - a₂)) (n₂ - (s - b₂))) *
            (bivarPolyDiffApply G (monomialXYZ k n₁ n₂)).coeff
              (fin3Exp (k - (a₂ + b₂)) (n₁ - a₂) (n₂ - b₂)) := by
      refine Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
      have ha2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
      have hb2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
      rw [hAB (r - a₂) (s - b₂) (by omega) (by omega) (by omega),
        hCD a₂ b₂ (by omega) (by omega) (by omega)]
    rw [hrew, conv_sum_eq_coeff_bivarPolyDiffApply_mul hr hs hrs F G]
  · have hL : (((Fintype.card (SignedPerm n₁) : ℝ)⁻¹ * (Fintype.card (SignedPerm n₂) : ℝ)⁻¹ *
        (Fintype.card (SignedPerm k) : ℝ)⁻¹) •
        ∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
          transGenCharPoly (A + signedPermMatrix g₁ * C * signedPermMatrix h)
            (B + signedPermMatrix g₂ * D * signedPermMatrix h)).coeff m = 0 := by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_sum]
      have hz : ∀ (g₁ : SignedPerm n₁) (g₂ : SignedPerm n₂) (h : SignedPerm k),
          (transGenCharPoly (A + signedPermMatrix g₁ * C * signedPermMatrix h)
            (B + signedPermMatrix g₂ * D * signedPermMatrix h)).coeff m = 0 := fun g₁ g₂ h ↦
        MvPolynomial.notMem_support_iff.mp (fun hmem ↦ hm (mem_support_transGenCharPoly hmem))
      simp [hz]
    have hR : (bivarPolyDiffApply (F * G) (monomialXYZ k n₁ n₂)).coeff m = 0 :=
      MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_bivarPolyDiffApply_monomialXYZ hmem))
    rw [hL, hR]

end DeterministicPolynomialAveraging

/-! ### 2. Probabilistic Multivariate Convolution and Sharpness -/

section ProbabilisticMultivariateConvolution

/-- A pair of random matrices $(C, D)$ of sizes $n_1 \times k$ and $n_2 \times k$ on $(\Omega, \mu)$
is jointly $\mathcal{SPM}$-bi-invariant if $(Q_1 C R, Q_2 D R)$ has the same joint distribution as
$(C, D)$ for all $(Q_1, Q_2, R) \in \mathcal{SPM}_{n_1} \times \mathcal{SPM}_{n_2} \times
\mathcal{SPM}_k$. -/
def IsJointSPMBiInvariant {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Ω → Matrix (Fin n₁) (Fin k) ℝ) (D : Ω → Matrix (Fin n₂) (Fin k) ℝ) : Prop :=
  ∀ Q₁ ∈ spmSet n₁, ∀ Q₂ ∈ spmSet n₂, ∀ R ∈ spmSet k,
    IdentDistrib (fun ω ↦ (C ω, D ω)) (fun ω ↦ (Q₁ * C ω * R, Q₂ * D ω * R)) μ μ

/-- Definitional unfolding of `IsJointSPMBiInvariant`. -/
theorem isJointSPMBiInvariant_def {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Ω → Matrix (Fin n₁) (Fin k) ℝ) (D : Ω → Matrix (Fin n₂) (Fin k) ℝ) :
    IsJointSPMBiInvariant μ C D ↔
      ∀ Q₁ ∈ spmSet n₁, ∀ Q₂ ∈ spmSet n₂, ∀ R ∈ spmSet k,
        IdentDistrib (fun ω ↦ (C ω, D ω)) (fun ω ↦ (Q₁ * C ω * R, Q₂ * D ω * R)) μ μ :=
  Iff.rfl

private theorem measurable_left_mul_right {m n : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦ Q * M * R := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun b _ ↦
    (Finset.measurable_sum _ fun a _ ↦ measurable_const.mul Matrix.measurable_apply).mul
      measurable_const

/-- Independent $\mathcal{SPM}$-bi-invariant random matrices $(C, D)$ are jointly
$\mathcal{SPM}$-bi-invariant. -/
theorem IsSPMBiInvariant.isJointSPMBiInvariant_of_indepFun {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hCD : IndepFun C D μ) (hC : IsSPMBiInvariant μ C) (hD : IsSPMBiInvariant μ D) :
    IsJointSPMBiInvariant μ C D := by
  intro Q₁ hQ₁ Q₂ hQ₂ R hR
  have h1m : (1 : Matrix (Fin n₁) (Fin n₁) ℝ) ∈ spmSet n₁ := ⟨1, signedPermMatrix_one⟩
  have h2m : (1 : Matrix (Fin n₂) (Fin n₂) ℝ) ∈ spmSet n₂ := ⟨1, signedPermMatrix_one⟩
  have hkm : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ spmSet k := ⟨1, signedPermMatrix_one⟩
  have hC_LR : IdentDistrib C (fun ω ↦ Q₁ * C ω * R) μ μ := by
    have hL1 := (hC Q₁ hQ₁ 1 hkm).1.comp
      (measurable_left_mul_right (1 : Matrix (Fin n₁) (Fin n₁) ℝ) R)
    have hL' : IdentDistrib (fun ω ↦ C ω * R) (fun ω ↦ Q₁ * C ω * R) μ μ := by
      have heq1 : ((fun M : Matrix (Fin n₁) (Fin k) ℝ ↦
          (1 : Matrix (Fin n₁) (Fin n₁) ℝ) * M * R) ∘ C) = fun ω ↦ C ω * R := by
        ext ω i j; simp
      have heq2 : ((fun M : Matrix (Fin n₁) (Fin k) ℝ ↦
          (1 : Matrix (Fin n₁) (Fin n₁) ℝ) * M * R) ∘ fun ω ↦ Q₁ * C ω) =
          fun ω ↦ Q₁ * C ω * R := by
        ext ω i j; simp
      rwa [heq1, heq2] at hL1
    exact (hC 1 h1m R hR).2.trans hL'
  have hD_LR : IdentDistrib D (fun ω ↦ Q₂ * D ω * R) μ μ := by
    have hL1 := (hD Q₂ hQ₂ 1 hkm).1.comp
      (measurable_left_mul_right (1 : Matrix (Fin n₂) (Fin n₂) ℝ) R)
    have hL' : IdentDistrib (fun ω ↦ D ω * R) (fun ω ↦ Q₂ * D ω * R) μ μ := by
      have heq1 : ((fun M : Matrix (Fin n₂) (Fin k) ℝ ↦
          (1 : Matrix (Fin n₂) (Fin n₂) ℝ) * M * R) ∘ D) = fun ω ↦ D ω * R := by
        ext ω i j; simp
      have heq2 : ((fun M : Matrix (Fin n₂) (Fin k) ℝ ↦
          (1 : Matrix (Fin n₂) (Fin n₂) ℝ) * M * R) ∘ fun ω ↦ Q₂ * D ω) =
          fun ω ↦ Q₂ * D ω * R := by
        ext ω i j; simp
      rwa [heq1, heq2] at hL1
    exact (hD 1 h2m R hR).2.trans hL'
  exact IdentDistrib.prodMk hC_LR hD_LR hCD
    (hCD.comp (measurable_left_mul_right Q₁ R) (measurable_left_mul_right Q₂ R))

private theorem holderTriple_div_nat_mv {m a : ℕ} (ha : 1 ≤ a) :
    ENNReal.HolderTriple ((m : ℝ≥0∞) / (a : ℝ≥0∞)) (m : ℝ≥0∞)
      ((m : ℝ≥0∞) / ((a + 1 : ℕ) : ℝ≥0∞)) := by
  refine ⟨?_⟩
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_top : (a : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top a
  have ha1_0 : ((a + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha1_top : ((a + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (a + 1)
  rw [ENNReal.inv_div (.inl ha_top) (.inl ha0), ENNReal.inv_div (.inl ha1_top) (.inl ha1_0),
    ← one_div]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]; ring

private theorem integrable_finset_prod_of_memLp_mv {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ} {m : ℕ}
    (hm : s.card ≤ m) (hf : ∀ i ∈ s, MemLp (f i) (m : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hmem : ∀ (t : Finset ι), t.Nonempty → t.card ≤ m →
        (∀ i ∈ t, MemLp (f i) (m : ℝ≥0∞) μ) →
        MemLp (fun ω ↦ ∏ i ∈ t, f i ω) ((m : ℝ≥0∞) / (t.card : ℝ≥0∞)) μ := by
      intro t; induction t using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a t hat ih =>
        intro _ hcm hft; rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hft a (Finset.mem_singleton_self a)
        · have hcard_ins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem hat
          have hmul := MemLp.fun_mul
            (ih ht (by omega) fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
            (hft a (Finset.mem_insert_self a t)) (hpqr := holderTriple_div_nat_mv ht.card_pos)
          have hcongr : (fun ω ↦ ∏ i ∈ insert a t, f i ω) =
              fun ω ↦ (∏ i ∈ t, f i ω) * f a ω := by
            ext ω; rw [Finset.prod_insert hat, mul_comm]
          rw [hcongr, hcard_ins]; exact hmul
    rw [← memLp_one_iff_integrable]
    refine (hmem s hs hm hf).mono_exponent ?_
    have hs_pos : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    have hs_top : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top s.card
    rw [ENNReal.le_div_iff_mul_le (.inl hs_pos) (.inl hs_top), one_mul]
    exact Nat.cast_le.mpr hm

private theorem integrable_minorSumCoeff {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Matrix (Fin n₁) (Fin k) ℝ} {B : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (r s : ℕ) :
    Integrable (fun ω ↦ minorSumCoeff (A ω) (B ω) r s) μ := by
  classical
  by_cases hcond : r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k
  · rcases hcond with ⟨hr, hs, hrs⟩
    simp only [minorSumCoeff_def]
    refine integrable_finsetSum _ fun I₁ hI₁ ↦ integrable_finsetSum _ fun I₂ hI₂ ↦
      integrable_finsetSum _ fun K hK ↦ ?_
    have h1 := (Finset.mem_powersetCard.mp hI₁).2
    have h2 := (Finset.mem_powersetCard.mp hI₂).2
    have h3 := (Finset.mem_powersetCard.mp hK).2
    subst h1 h2
    have hm : ∀ ω, (stackedMinor (A ω) (B ω) I₁ I₂ K) ^ 2 =
        ∑ π₁ : Equiv.Perm (Fin (I₁.card + I₂.card)),
          ∑ π₂ : Equiv.Perm (Fin (I₁.card + I₂.card)),
            (((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤ) : ℝ)) *
              ∏ x : Fin (I₁.card + I₂.card) ⊕ Fin (I₁.card + I₂.card), Sum.elim
                (fun i ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₁ i) i)
                (fun i ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₂ i) i) x := fun ω ↦ by
      rw [stackedMinor_def, dite_eq_left h3.symm, Matrix.det_apply', sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun π₁ _ ↦ Finset.sum_congr rfl fun π₂ _ ↦ ?_
      have hprod_el :
          (∏ x : Fin (I₁.card + I₂.card) ⊕ Fin (I₁.card + I₂.card), Sum.elim
            (fun i ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₁ i) i)
            (fun i ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₂ i) i) x) =
          (∏ i : Fin (I₁.card + I₂.card), stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₁ i) i) *
          (∏ i : Fin (I₁.card + I₂.card), stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₂ i) i) :=
        Fintype.prod_sumElim
          (fun i ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₁ i) i)
          (fun i ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 (π₂ i) i)
      rw [hprod_el]; exact mul_mul_mul_comm _ _ _ _
    simp_rw [hm]
    refine integrable_finsetSum _ fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦
      Integrable.const_mul (integrable_finset_prod_of_memLp_mv (m := 2 * k)
        (by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega) fun x _ ↦ ?_) _
    have hmem_entry : ∀ i j : Fin (I₁.card + I₂.card),
        MemLp (fun ω ↦ stackedMatrix (A ω) (B ω) I₁ I₂ K rfl rfl h3 i j)
          ((2 * k : ℕ) : ℝ≥0∞) μ := fun i j ↦ by
      simp only [stackedMatrix_apply]
      cases i using Fin.addCases with
      | left a => simpa [Fin.append_left] using hA (I₁.orderEmbOfFin rfl a) (K.orderEmbOfFin h3 j)
      | right b => simpa [Fin.append_right] using hB (I₂.orderEmbOfFin rfl b) (K.orderEmbOfFin h3 j)
    cases x with
    | inl i => simpa only [Sum.elim_inl] using hmem_entry (π₁ i) i
    | inr i => simpa only [Sum.elim_inr] using hmem_entry (π₂ i) i
  · have hzero : (fun ω ↦ minorSumCoeff (A ω) (B ω) r s) = fun _ ↦ 0 := funext fun ω ↦ by
      simp only [minorSumCoeff_def]
      by_cases h1 : r ≤ n₁
      · by_cases h2 : s ≤ n₂
        · have hlt : k < r + s := by omega
          refine Finset.sum_eq_zero fun I₁ _ ↦ Finset.sum_eq_zero fun I₂ _ ↦ ?_
          rw [Finset.powersetCard_eq_empty.mpr (by simpa using hlt), Finset.sum_empty]
        · refine Finset.sum_eq_zero fun I₁ _ ↦ ?_
          rw [Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge h2),
            Finset.sum_empty]
      · rw [Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge h1),
          Finset.sum_empty]
    rw [hzero]; exact integrable_zero Ω ℝ μ

private theorem measurable_stackedMatrix_entry {n₁ n₂ k r s : ℕ}
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) (K : Finset (Fin k))
    (hI₁ : I₁.card = r) (hI₂ : I₂.card = s) (hK : K.card = r + s)
    (i j : Fin (r + s)) :
    Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      stackedMatrix p.1 p.2 I₁ I₂ K hI₁ hI₂ hK i j := by
  simp only [stackedMatrix_apply]
  cases i using Fin.addCases with
  | left a =>
      have hfun : (fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
          Fin.append (fun a ↦ p.1 (I₁.orderEmbOfFin hI₁ a))
            (fun b ↦ p.2 (I₂.orderEmbOfFin hI₂ b))
            (Fin.castAdd s a) (K.orderEmbOfFin hK j)) =
          fun p ↦ p.1 (I₁.orderEmbOfFin hI₁ a) (K.orderEmbOfFin hK j) := by
        ext p; simp [Fin.append_left]
      rw [hfun]; exact Matrix.measurable_apply.comp measurable_fst
  | right b =>
      have hfun : (fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
          Fin.append (fun a ↦ p.1 (I₁.orderEmbOfFin hI₁ a))
            (fun b ↦ p.2 (I₂.orderEmbOfFin hI₂ b))
            (Fin.natAdd r b) (K.orderEmbOfFin hK j)) =
          fun p ↦ p.2 (I₂.orderEmbOfFin hI₂ b) (K.orderEmbOfFin hK j) := by
        ext p; simp [Fin.append_right]
      rw [hfun]; exact Matrix.measurable_apply.comp measurable_snd

private theorem measurable_minorSumCoeff {n₁ n₂ k : ℕ} (r s : ℕ) :
    Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      minorSumCoeff p.1 p.2 r s := by
  classical
  simp only [minorSumCoeff_def]
  refine Finset.measurable_sum _ fun I₁ _ ↦ Finset.measurable_sum _ fun I₂ _ ↦
    Finset.measurable_sum _ fun K _ ↦ ?_
  by_cases hm : I₁.card + I₂.card = K.card
  · simp_rw [stackedMinor_def, dite_eq_left hm, Matrix.det_apply']
    refine (Finset.measurable_sum _ fun π _ ↦ ?_).pow_const 2
    have hterm : Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
        ∏ i : Fin (I₁.card + I₂.card),
          stackedMatrix p.1 p.2 I₁ I₂ K rfl rfl hm.symm (π i) i :=
      Finset.measurable_prod (Finset.univ : Finset (Fin (I₁.card + I₂.card))) fun i _ ↦
        measurable_stackedMatrix_entry I₁ I₂ K rfl rfl hm.symm (π i) i
    simpa only [Units.smul_def, zsmul_eq_mul] using
      hterm.const_mul ((Equiv.Perm.sign π : ℤ) : ℝ)
  · simp_rw [stackedMinor_def, dite_eq_right hm]
    exact measurable_const

private theorem memLp_finset_sum_mv {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s has ih =>
    have hf' : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert has
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem memLp_matrix_mul_const {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} {p : ℝ≥0∞}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) p μ) (i : Fin m) (j : Fin n) :
    MemLp (fun ω ↦ (Q * M ω * R) i j) p μ := by
  simp only [Matrix.mul_apply]
  refine memLp_finset_sum_mv fun b _ ↦ ?_
  exact (memLp_finset_sum_mv fun a _ ↦ (hM a b).const_mul (Q i a)).mul_const (R b j)

private theorem aemeasurable_pair_matrix {m n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Matrix (Fin m) (Fin k) ℝ} {B : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ) :
    AEMeasurable (fun ω ↦ (A ω, B ω)) μ := by
  have h1 : AEMeasurable A μ :=
    (Matrix.measurable_of (Fin m) (Fin k) ℝ).comp_aemeasurable
      (.of_eval fun i ↦ .of_eval fun j ↦ (hA i j).aemeasurable)
  have h2 : AEMeasurable B μ :=
    (Matrix.measurable_of (Fin n) (Fin k) ℝ).comp_aemeasurable
      (.of_eval fun i ↦ .of_eval fun j ↦ (hB i j).aemeasurable)
  exact h1.prodMk h2

private theorem measurable_sumPair_mv {n₁ n₂ k : ℕ} :
    Measurable fun q : (Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ) ×
        (Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ) ↦
      (q.1.1 + q.2.1, q.1.2 + q.2.2) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    exact (Matrix.measurable_apply.comp (measurable_fst.comp measurable_fst)).add
      (Matrix.measurable_apply.comp (measurable_fst.comp measurable_snd))
  · refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    exact (Matrix.measurable_apply.comp (measurable_snd.comp measurable_fst)).add
      (Matrix.measurable_apply.comp (measurable_snd.comp measurable_snd))

private theorem integral_minorSumCoeff_spm_shift_eq {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {A C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {B D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hAB_ae : AEMeasurable (fun ω ↦ (A ω, B ω)) μ)
    (hABCD : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (C ω, D ω)) μ)
    (hCD_inv : IsJointSPMBiInvariant μ C D) (r s : ℕ)
    (g₁ : SignedPerm n₁) (g₂ : SignedPerm n₂) (h : SignedPerm k) :
    (∫ ω, minorSumCoeff (A ω + C ω) (B ω + D ω) r s ∂μ) =
      ∫ ω, minorSumCoeff (A ω + signedPermMatrix g₁ * C ω * signedPermMatrix h)
        (B ω + signedPermMatrix g₂ * D ω * signedPermMatrix h) r s ∂μ := by
  let Q₁ := signedPermMatrix g₁
  let Q₂ := signedPermMatrix g₂
  let R := signedPermMatrix h
  have hCD_g : IdentDistrib (fun ω ↦ (C ω, D ω))
      (fun ω ↦ (Q₁ * C ω * R, Q₂ * D ω * R)) μ μ :=
    hCD_inv Q₁ ⟨g₁, rfl⟩ Q₂ ⟨g₂, rfl⟩ R ⟨h, rfl⟩
  let act : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ →
      Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ :=
    fun p ↦ (Q₁ * p.1 * R, Q₂ * p.2 * R)
  have hmeas_act : Measurable act :=
    ((measurable_left_mul_right Q₁ R).comp measurable_fst).prodMk
      ((measurable_left_mul_right Q₂ R).comp measurable_snd)
  have hABCD_ind : IndepFun (fun ω ↦ (A ω, B ω))
      (fun ω ↦ (Q₁ * C ω * R, Q₂ * D ω * R)) μ :=
    hABCD.comp measurable_id hmeas_act
  have hABCD_g : IdentDistrib (fun ω ↦ ((A ω, B ω), (C ω, D ω)))
      (fun ω ↦ ((A ω, B ω), (Q₁ * C ω * R, Q₂ * D ω * R))) μ μ :=
    (IdentDistrib.refl hAB_ae).prodMk hCD_g hABCD hABCD_ind
  exact (hABCD_g.comp ((measurable_minorSumCoeff r s).comp measurable_sumPair_mv)).integral_eq

private theorem integral_finsetSum_spm_swap {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : SignedPerm n₁ → SignedPerm n₂ → SignedPerm k → Ω → ℝ)
    (hint : ∀ g₁ g₂ h, Integrable (f g₁ g₂ h) μ) :
    (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k, ∫ ω, f g₁ g₂ h ω ∂μ) =
      ∫ ω, ∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k, f g₁ g₂ h ω ∂μ := by
  symm
  have hinner1 : ∀ g₁ g₂, Integrable (fun ω ↦ ∑ h : SignedPerm k, f g₁ g₂ h ω) μ :=
    fun g₁ g₂ ↦ integrable_finsetSum _ fun h _ ↦ hint g₁ g₂ h
  have hinner2 : ∀ g₁,
      Integrable (fun ω ↦ ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k, f g₁ g₂ h ω) μ :=
    fun g₁ ↦ integrable_finsetSum _ fun g₂ _ ↦ hinner1 g₁ g₂
  rw [integral_finsetSum Finset.univ (fun g₁ _ ↦ hinner2 g₁)]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun g₂ _ ↦ hinner1 g₁ g₂)]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  exact integral_finsetSum Finset.univ (fun h _ ↦ hint g₁ g₂ h)

private theorem integral_minorSumCoeff_avg_spm {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {B D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hABCD : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (C ω, D ω)) μ)
    (hCD_inv : IsJointSPMBiInvariant μ C D)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hC_lp : ∀ i j, MemLp (fun ω ↦ C ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hD_lp : ∀ i j, MemLp (fun ω ↦ D ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (r s : ℕ) :
    (∫ ω, minorSumCoeff (A ω + C ω) (B ω + D ω) r s ∂μ) =
      ∫ ω, ((Fintype.card (SignedPerm n₁) : ℝ)⁻¹ *
        (Fintype.card (SignedPerm n₂) : ℝ)⁻¹ * (Fintype.card (SignedPerm k) : ℝ)⁻¹) *
          ∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
            minorSumCoeff (A ω + signedPermMatrix g₁ * C ω * signedPermMatrix h)
              (B ω + signedPermMatrix g₂ * D ω * signedPermMatrix h) r s ∂μ := by
  have h1 : (Fintype.card (SignedPerm n₁) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (Fintype.card (SignedPerm n₂) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3 : (Fintype.card (SignedPerm k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_sum : ((Fintype.card (SignedPerm n₁) : ℝ)⁻¹ *
      (Fintype.card (SignedPerm n₂) : ℝ)⁻¹ * (Fintype.card (SignedPerm k) : ℝ)⁻¹) *
      ((Fintype.card (SignedPerm n₁) : ℝ) *
        (Fintype.card (SignedPerm n₂) : ℝ) * (Fintype.card (SignedPerm k) : ℝ)) = 1 := by
    field_simp [h1, h2, h3]
  have hAB_ae := aemeasurable_pair_matrix hA_lp hB_lp
  have hint_g : ∀ (g₁ : SignedPerm n₁) (g₂ : SignedPerm n₂) (h : SignedPerm k),
      Integrable (fun ω ↦ minorSumCoeff
        (A ω + signedPermMatrix g₁ * C ω * signedPermMatrix h)
        (B ω + signedPermMatrix g₂ * D ω * signedPermMatrix h) r s) μ := fun g₁ g₂ h ↦
    integrable_minorSumCoeff
      (fun i j ↦ (hA_lp i j).add (memLp_matrix_mul_const _ _ hC_lp i j))
      (fun i j ↦ (hB_lp i j).add (memLp_matrix_mul_const _ _ hD_lp i j)) r s
  have hsum_eq :
      (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        ∫ ω, minorSumCoeff (A ω + signedPermMatrix g₁ * C ω * signedPermMatrix h)
          (B ω + signedPermMatrix g₂ * D ω * signedPermMatrix h) r s ∂μ) =
      ((Fintype.card (SignedPerm n₁) : ℝ) * (Fintype.card (SignedPerm n₂) : ℝ) *
        (Fintype.card (SignedPerm k) : ℝ)) *
        ∫ ω, minorSumCoeff (A ω + C ω) (B ω + D ω) r s ∂μ := by
    have hcon : (∑ g₁ : SignedPerm n₁, ∑ g₂ : SignedPerm n₂, ∑ h : SignedPerm k,
        ∫ ω, minorSumCoeff (A ω + signedPermMatrix g₁ * C ω * signedPermMatrix h)
          (B ω + signedPermMatrix g₂ * D ω * signedPermMatrix h) r s ∂μ) =
        ∑ _g₁ : SignedPerm n₁, ∑ _g₂ : SignedPerm n₂, ∑ _h : SignedPerm k,
          ∫ ω, minorSumCoeff (A ω + C ω) (B ω + D ω) r s ∂μ :=
      Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦
        Finset.sum_congr rfl fun h _ ↦
          (integral_minorSumCoeff_spm_shift_eq hAB_ae hABCD hCD_inv r s g₁ g₂ h).symm
    rw [hcon]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [integral_const_mul, ← integral_finsetSum_spm_swap _ hint_g, hsum_eq, ← mul_assoc,
    hc_sum, one_mul]

/-- Probabilistic multivariate free convolution theorem: if $(A, B)$ and $(C, D)$
are independent random matrix pairs with $(C, D)$ jointly $\mathcal{SPM}$-bi-invariant and entries
in $L^{2k}(\mu)$, and $\mathbb{E}[q_{A, B}] = F(\partial_x \partial_y, \partial_x \partial_z)
\{x^k y^{n_1} z^{n_2}\}$ and $\mathbb{E}[q_{C, D}] = G(\partial_x \partial_y,
\partial_x \partial_z)\{x^k y^{n_1} z^{n_2}\}$, then $\mathbb{E}[q_{A + C, B + D}] =
F(\partial_x \partial_y, \partial_x \partial_z)
G(\partial_x \partial_y, \partial_x \partial_z)\{x^k y^{n_1} z^{n_2}\}$. -/
theorem expect_transGenCharPoly_add_of_isJointSPMBiInvariant {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {B D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hABCD : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (C ω, D ω)) μ)
    (hCD_inv : IsJointSPMBiInvariant μ C D)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hC_lp : ∀ i j, MemLp (fun ω ↦ C ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hD_lp : ∀ i j, MemLp (fun ω ↦ D ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    {F G : MvPolynomial (Fin 2) ℝ}
    (hAF : expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω) (B ω)) =
      bivarPolyDiffApply F (monomialXYZ k n₁ n₂))
    (hCG : expectMvPoly μ (fun ω ↦ transGenCharPoly (C ω) (D ω)) =
      bivarPolyDiffApply G (monomialXYZ k n₁ n₂)) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω + C ω) (B ω + D ω)) =
      bivarPolyDiffApply (F * G) (monomialXYZ k n₁ n₂) := by
  classical
  have hsupp_AB : ∀ ω m, m ∉ suppBound k n₁ n₂ →
      (transGenCharPoly (A ω) (B ω)).coeff m = 0 := fun ω m hm ↦
    MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hm (support_transGenCharPoly_subset (A ω) (B ω) hmem))
  have hsupp_CD : ∀ ω m, m ∉ suppBound k n₁ n₂ →
      (transGenCharPoly (C ω) (D ω)).coeff m = 0 := fun ω m hm ↦
    MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hm (support_transGenCharPoly_subset (C ω) (D ω) hmem))
  have hsupp_sum : ∀ ω m, m ∉ suppBound k n₁ n₂ →
      (transGenCharPoly (A ω + C ω) (B ω + D ω)).coeff m = 0 := fun ω m hm ↦
    MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hm (support_transGenCharPoly_subset (A ω + C ω) (B ω + D ω) hmem))
  ext m
  rw [coeff_expectMvPoly_of_support_subset μ hsupp_sum m]
  by_cases hm : ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      m = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
    simp_rw [coeff_transGenCharPoly_minor _ _ hr hs hrs]
    rw [integral_minorSumCoeff_avg_spm hABCD hCD_inv hA_lp hB_lp hC_lp hD_lp r s]
    simp_rw [avg_spm_minorSumCoeff _ _ _ _ hr hs hrs]
    have hint_AB := integrable_minorSumCoeff hA_lp hB_lp
    have hint_CD := integrable_minorSumCoeff hC_lp hD_lp
    have hind_coeff : ∀ a₁ b₁ a₂ b₂,
        IndepFun (fun ω ↦ minorSumCoeff (A ω) (B ω) a₁ b₁)
          (fun ω ↦ minorSumCoeff (C ω) (D ω) a₂ b₂) μ := fun a₁ b₁ a₂ b₂ ↦
      hABCD.comp (measurable_minorSumCoeff a₁ b₁) (measurable_minorSumCoeff a₂ b₂)
    rw [integral_finsetSum _ fun a₂ _ ↦ integrable_finsetSum _ fun b₂ _ ↦ by
      simp_rw [mul_assoc]
      exact (((hind_coeff (r - a₂) (s - b₂) a₂ b₂).integrable_mul
        (hint_AB (r - a₂) (s - b₂)) (hint_CD a₂ b₂)).const_mul _).const_mul _ |>.const_mul _]
    have hterm : ∀ a₂ ∈ Finset.range (r + 1),
        (∫ ω, ∑ b₂ ∈ Finset.range (s + 1),
          (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
            (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
            (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
            minorSumCoeff (A ω) (B ω) (r - a₂) (s - b₂) *
            minorSumCoeff (C ω) (D ω) a₂ b₂ ∂μ) =
        ∑ b₂ ∈ Finset.range (s + 1),
          (((n₁ - (r - a₂)).choose a₂ : ℝ) / (n₁.choose a₂ : ℝ)) *
            (((n₂ - (s - b₂)).choose b₂ : ℝ) / (n₂.choose b₂ : ℝ)) *
            (((k - (r - a₂ + (s - b₂))).choose (a₂ + b₂) : ℝ) / (k.choose (a₂ + b₂) : ℝ)) *
            (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).coeff
              (fin3Exp (k - (r - a₂ + (s - b₂))) (n₁ - (r - a₂)) (n₂ - (s - b₂))) *
            (bivarPolyDiffApply G (monomialXYZ k n₁ n₂)).coeff
              (fin3Exp (k - (a₂ + b₂)) (n₁ - a₂) (n₂ - b₂)) := fun a₂ ha₂ ↦ by
      have ha2 : a₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
      rw [integral_finsetSum _ fun b₂ _ ↦ by
        simp_rw [mul_assoc]
        exact (((hind_coeff (r - a₂) (s - b₂) a₂ b₂).integrable_mul
          (hint_AB (r - a₂) (s - b₂)) (hint_CD a₂ b₂)).const_mul _).const_mul _ |>.const_mul _]
      refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
      have hb2 : b₂ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
      simp_rw [mul_assoc, integral_const_mul]
      rw [(hind_coeff (r - a₂) (s - b₂) a₂ b₂).integral_fun_mul_eq_mul_integral
        (hint_AB (r - a₂) (s - b₂)).aestronglyMeasurable (hint_CD a₂ b₂).aestronglyMeasurable]
      have hAB_c : (∫ ω, minorSumCoeff (A ω) (B ω) (r - a₂) (s - b₂) ∂μ) =
          (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).coeff
            (fin3Exp (k - (r - a₂ + (s - b₂))) (n₁ - (r - a₂)) (n₂ - (s - b₂))) := by
        rw [← hAF, coeff_expectMvPoly_of_support_subset μ hsupp_AB]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (coeff_transGenCharPoly_minor (A ω) (B ω)
          (by omega : r - a₂ ≤ n₁) (by omega : s - b₂ ≤ n₂)
          (by omega : r - a₂ + (s - b₂) ≤ k)).symm
      have hCD_c : (∫ ω, minorSumCoeff (C ω) (D ω) a₂ b₂ ∂μ) =
          (bivarPolyDiffApply G (monomialXYZ k n₁ n₂)).coeff
            (fin3Exp (k - (a₂ + b₂)) (n₁ - a₂) (n₂ - b₂)) := by
        rw [← hCG, coeff_expectMvPoly_of_support_subset μ hsupp_CD]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (coeff_transGenCharPoly_minor (C ω) (D ω)
          (by omega : a₂ ≤ n₁) (by omega : b₂ ≤ n₂) (by omega : a₂ + b₂ ≤ k)).symm
      rw [hAB_c, hCD_c]
    rw [Finset.sum_congr rfl hterm, conv_sum_eq_coeff_bivarPolyDiffApply_mul hr hs hrs F G]
  · have h0 : (fun ω ↦ (transGenCharPoly (A ω + C ω) (B ω + D ω)).coeff m) = fun _ ↦ 0 :=
      funext fun ω ↦ MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_transGenCharPoly hmem))
    rw [h0, integral_zero]
    exact (MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hm (mem_support_bivarPolyDiffApply_monomialXYZ hmem))).symm

/-- Specialization of `expect_transGenCharPoly_add_of_isJointSPMBiInvariant` when $C$ and $D$ are
independent $\mathcal{SPM}$-bi-invariant random matrices. -/
theorem expect_transGenCharPoly_add_of_isSPMBiInvariant {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {B D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hABCD : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (C ω, D ω)) μ)
    (hCD : IndepFun C D μ)
    (hC_inv : IsSPMBiInvariant μ C) (hD_inv : IsSPMBiInvariant μ D)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hC_lp : ∀ i j, MemLp (fun ω ↦ C ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hD_lp : ∀ i j, MemLp (fun ω ↦ D ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    {F G : MvPolynomial (Fin 2) ℝ}
    (hAF : expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω) (B ω)) =
      bivarPolyDiffApply F (monomialXYZ k n₁ n₂))
    (hCG : expectMvPoly μ (fun ω ↦ transGenCharPoly (C ω) (D ω)) =
      bivarPolyDiffApply G (monomialXYZ k n₁ n₂)) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω + C ω) (B ω + D ω)) =
      bivarPolyDiffApply (F * G) (monomialXYZ k n₁ n₂) :=
  expect_transGenCharPoly_add_of_isJointSPMBiInvariant hABCD
    (hC_inv.isJointSPMBiInvariant_of_indepFun hCD hD_inv)
    hA_lp hB_lp hC_lp hD_lp hAF hCG

private theorem minorSumCoeff_1_1_eq_zero_of_eq {k : ℕ} (M : Matrix (Fin 1) (Fin k) ℝ) :
    minorSumCoeff M M 1 1 = 0 := by
  classical
  simp only [minorSumCoeff_def]
  refine Finset.sum_eq_zero fun I₁ hI₁ ↦ Finset.sum_eq_zero fun I₂ hI₂ ↦
    Finset.sum_eq_zero fun K hK ↦ ?_
  have h1 := (Finset.mem_powersetCard.mp hI₁).2
  have h2 := (Finset.mem_powersetCard.mp hI₂).2
  have h3 := (Finset.mem_powersetCard.mp hK).2
  rw [stackedMinor_def, dite_eq_left (by omega)]
  have hrow : (stackedMatrix M M I₁ I₂ K rfl rfl (by omega : I₁.card + I₂.card = K.card).symm)
      (Fin.castAdd I₂.card (⟨0, by omega⟩ : Fin I₁.card)) =
      (stackedMatrix M M I₁ I₂ K rfl rfl (by omega : I₁.card + I₂.card = K.card).symm)
        (Fin.natAdd I₁.card (⟨0, by omega⟩ : Fin I₂.card)) := by
    ext j; simp only [stackedMatrix_apply, Fin.append_left, Fin.append_right]
    have ha : I₁.orderEmbOfFin rfl ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
    have hb : I₂.orderEmbOfFin rfl ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
    rw [ha, hb]
  have hne : Fin.castAdd I₂.card (⟨0, by omega⟩ : Fin I₁.card) ≠
      Fin.natAdd I₁.card (⟨0, by omega⟩ : Fin I₂.card) := by
    intro hcon
    have hval := congrArg Fin.val hcon
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  rw [Matrix.det_zero_of_row_eq hne hrow, zero_pow (by decide)]

private theorem minorSumCoeff_1_2_diag {M : Matrix (Fin 1) (Fin 2) ℝ} :
    minorSumCoeff M M 0 0 = 1 ∧
      minorSumCoeff M M 1 0 = (M 0 0) ^ 2 + (M 0 1) ^ 2 ∧
      minorSumCoeff M M 0 1 = (M 0 0) ^ 2 + (M 0 1) ^ 2 := by
  refine ⟨minorSumCoeff_zero_zero M M, ?_, ?_⟩
  · rw [minorSumCoeff_one_zero, Matrix.trace]
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq]
  · rw [minorSumCoeff_zero_one, Matrix.trace]
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq]

/-- Sharpness of multivariate $\mathcal{SPM}$-bi-invariant convolution without independence between
$C$ and $D$: taking $n_1 = n_2 = 1$, $k = 2$, $A = B = [[1, 0]]$, and $C = D =
\mathrm{rademacherMatrix}$ on `rademacherMeasure 1 2`, both $C$ and $D$ are
$\mathcal{SPM}$-bi-invariant, $(A, B)$ is independent of $(C, D)$, and all moments are finite, yet
$\mathbb{E}[q_{A + C, B + D}] \neq F(\partial_x \partial_y, \partial_x \partial_z)
G(\partial_x \partial_y, \partial_x \partial_z)\{x^2 y z\}$. -/
theorem sharpness_thm_lg_without_indep :
    ∃ (A B C D : RademacherSpace 1 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (F G : MvPolynomial (Fin 2) ℝ),
      IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (C ω, D ω)) (rademacherMeasure 1 2) ∧
      IsSPMBiInvariant (rademacherMeasure 1 2) C ∧
      IsSPMBiInvariant (rademacherMeasure 1 2) D ∧
      (∀ i j p, MemLp (fun ω ↦ A ω i j) (p : ℝ≥0∞) (rademacherMeasure 1 2)) ∧
      (∀ i j p, MemLp (fun ω ↦ B ω i j) (p : ℝ≥0∞) (rademacherMeasure 1 2)) ∧
      (∀ i j p, MemLp (fun ω ↦ C ω i j) (p : ℝ≥0∞) (rademacherMeasure 1 2)) ∧
      (∀ i j p, MemLp (fun ω ↦ D ω i j) (p : ℝ≥0∞) (rademacherMeasure 1 2)) ∧
      expectMvPoly (rademacherMeasure 1 2) (fun ω ↦ transGenCharPoly (A ω) (B ω)) =
        bivarPolyDiffApply F (monomialXYZ 2 1 1) ∧
      expectMvPoly (rademacherMeasure 1 2) (fun ω ↦ transGenCharPoly (C ω) (D ω)) =
        bivarPolyDiffApply G (monomialXYZ 2 1 1) ∧
      expectMvPoly (rademacherMeasure 1 2) (fun ω ↦ transGenCharPoly (A ω + C ω) (B ω + D ω)) ≠
        bivarPolyDiffApply (F * G) (monomialXYZ 2 1 1) := by
  classical
  let A₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let A : RademacherSpace 1 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ A₀
  let C : RademacherSpace 1 2 → Matrix (Fin 1) (Fin 2) ℝ := rademacherMatrix
  let F : MvPolynomial (Fin 2) ℝ := 1 + (1 / 2 : ℝ) • MvPolynomial.X 0 +
    (1 / 2 : ℝ) • MvPolynomial.X 1
  let G : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 0 + MvPolynomial.X 1
  have hsym := isSymmetricUnitVarMatrix_rademacher 1 2
  have hsupp : ∀ (M : Matrix (Fin 1) (Fin 2) ℝ) m, m ∉ suppBound 2 1 1 →
      (transGenCharPoly M M).coeff m = 0 := fun M m hm ↦
    MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hm (support_transGenCharPoly_subset M M hmem))
  have hF_coeff :
      F.coeff (fin2Exp 0 0) = 1 ∧ F.coeff (fin2Exp 1 0) = 1 / 2 ∧
        F.coeff (fin2Exp 0 1) = 1 / 2 ∧ F.coeff (fin2Exp 1 1) = 0 := by
    have h00 : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (fin2Exp 0 0) 1 := by
      simp [fin2Exp_def]
    have h10 : MvPolynomial.X (0 : Fin 2) = MvPolynomial.monomial (fin2Exp 1 0) (1 : ℝ) := by
      simp [fin2Exp_def, MvPolynomial.X]
    have h01 : MvPolynomial.X (1 : Fin 2) = MvPolynomial.monomial (fin2Exp 0 1) (1 : ℝ) := by
      simp [fin2Exp_def, MvPolynomial.X]
    simp only [F, h00, h10, h01, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fin2Exp_inj]
  have hG_coeff :
      G.coeff (fin2Exp 0 0) = 1 ∧ G.coeff (fin2Exp 1 0) = 1 ∧
        G.coeff (fin2Exp 0 1) = 1 ∧ G.coeff (fin2Exp 1 1) = 0 := by
    have h00 : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (fin2Exp 0 0) 1 := by
      simp [fin2Exp_def]
    have h10 : MvPolynomial.X (0 : Fin 2) = MvPolynomial.monomial (fin2Exp 1 0) (1 : ℝ) := by
      simp [fin2Exp_def, MvPolynomial.X]
    have h01 : MvPolynomial.X (1 : Fin 2) = MvPolynomial.monomial (fin2Exp 0 1) (1 : ℝ) := by
      simp [fin2Exp_def, MvPolynomial.X]
    simp only [G, h00, h10, h01, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fin2Exp_inj]
  have hAF : expectMvPoly (rademacherMeasure 1 2) (fun ω ↦ transGenCharPoly (A ω) (A ω)) =
      bivarPolyDiffApply F (monomialXYZ 2 1 1) := by
    ext m
    rw [coeff_expectMvPoly_of_support_subset _ (fun ω ↦ hsupp A₀) m]
    by_cases hm : ∃ r s : ℕ, r ≤ 1 ∧ s ≤ 1 ∧ r + s ≤ 2 ∧
        m = fin3Exp (2 - (r + s)) (1 - r) (1 - s)
    · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
      simp_rw [coeff_transGenCharPoly_minor _ _ hr hs hrs, integral_const, probReal_univ, one_smul]
      rw [coeff_bivarPolyDiffApply_monomialXYZ F hr hs hrs]
      have ⟨h00, h10, h01⟩ := minorSumCoeff_1_2_diag (M := A₀)
      have h11 := minorSumCoeff_1_1_eq_zero_of_eq A₀
      interval_cases r <;> interval_cases s
      · simp [h00, hF_coeff.1]
      · simp [h01, hF_coeff.2.2.1, A₀]
      · simp [h10, hF_coeff.2.1, A₀]
      · simp [h11, hF_coeff.2.2.2]
    · have h0 : (fun ω : RademacherSpace 1 2 ↦ (transGenCharPoly (A ω) (A ω)).coeff m) =
          fun _ ↦ 0 := funext fun _ ↦ MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_transGenCharPoly hmem))
      rw [h0, integral_zero]
      exact (MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_bivarPolyDiffApply_monomialXYZ hmem))).symm
  have hCG : expectMvPoly (rademacherMeasure 1 2) (fun ω ↦ transGenCharPoly (C ω) (C ω)) =
      bivarPolyDiffApply G (monomialXYZ 2 1 1) := by
    ext m
    rw [coeff_expectMvPoly_of_support_subset _ (fun ω ↦ hsupp (C ω)) m]
    by_cases hm : ∃ r s : ℕ, r ≤ 1 ∧ s ≤ 1 ∧ r + s ≤ 2 ∧
        m = fin3Exp (2 - (r + s)) (1 - r) (1 - s)
    · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
      simp_rw [coeff_transGenCharPoly_minor _ _ hr hs hrs]
      rw [coeff_bivarPolyDiffApply_monomialXYZ G hr hs hrs]
      have hsq : ∀ ω : RademacherSpace 1 2, (C ω 0 0) ^ 2 + (C ω 0 1) ^ 2 = 2 := fun ω ↦ by
        simp only [C, rademacherMatrix_apply, rademacherSign_apply]
        cases ω (0, 0) <;> cases ω (0, 1) <;> norm_num
      interval_cases r <;> interval_cases s
      · simp_rw [(minorSumCoeff_1_2_diag (M := C _)).1]
        simp [integral_const, probReal_univ, hG_coeff.1]
      · simp_rw [(minorSumCoeff_1_2_diag (M := C _)).2.2, hsq]
        simp [integral_const, probReal_univ, hG_coeff.2.2.1]
      · simp_rw [(minorSumCoeff_1_2_diag (M := C _)).2.1, hsq]
        simp [integral_const, probReal_univ, hG_coeff.2.1]
      · simp_rw [minorSumCoeff_1_1_eq_zero_of_eq (C _)]
        simp [integral_zero, hG_coeff.2.2.2]
    · have h0 : (fun ω : RademacherSpace 1 2 ↦ (transGenCharPoly (C ω) (C ω)).coeff m) =
          fun _ ↦ 0 := funext fun _ ↦ MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_transGenCharPoly hmem))
      rw [h0, integral_zero]
      exact (MvPolynomial.notMem_support_iff.mp
        (fun hmem ↦ hm (mem_support_bivarPolyDiffApply_monomialXYZ hmem))).symm
  have hneq : expectMvPoly (rademacherMeasure 1 2)
      (fun ω ↦ transGenCharPoly (A ω + C ω) (A ω + C ω)) ≠
      bivarPolyDiffApply (F * G) (monomialXYZ 2 1 1) := by
    intro heq
    have hc := congrArg (fun P : MvPolynomial (Fin 3) ℝ ↦ P.coeff (fin3Exp 0 0 0)) heq
    rw [coeff_expectMvPoly_of_support_subset _ (fun ω ↦ hsupp (A ω + C ω))] at hc
    have hL : (∫ ω, (transGenCharPoly (A ω + C ω) (A ω + C ω)).coeff (fin3Exp 0 0 0)
        ∂rademacherMeasure 1 2) = 0 := by
      have h11 : ∀ ω, (transGenCharPoly (A ω + C ω) (A ω + C ω)).coeff (fin3Exp 0 0 0) = 0 :=
        fun ω ↦ by
          rw [show fin3Exp 0 0 0 = fin3Exp (2 - (1 + 1)) (1 - 1) (1 - 1) by rfl,
            coeff_transGenCharPoly_minor _ _ (by omega) (by omega) (by omega),
            minorSumCoeff_1_1_eq_zero_of_eq]
      simp [h11]
    have hR : (bivarPolyDiffApply (F * G) (monomialXYZ 2 1 1)).coeff (fin3Exp 0 0 0) = 2 := by
      rw [show fin3Exp 0 0 0 = fin3Exp (2 - (1 + 1)) (1 - 1) (1 - 1) by rfl,
        coeff_bivarPolyDiffApply_monomialXYZ (F * G) (by omega) (by omega) (by omega),
        coeff_mul_fin2Exp_mvPoly, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, hF_coeff.1, hF_coeff.2.1, hF_coeff.2.2.1, hF_coeff.2.2.2,
        hG_coeff.1, hG_coeff.2.1, hG_coeff.2.2.1, hG_coeff.2.2.2]
      norm_num
    rw [hL, hR] at hc; norm_num at hc
  have hC_lp' : ∀ i j (p : ℝ≥0∞), MemLp (fun ω ↦ C ω i j) p (rademacherMeasure 1 2) := by
    intro i j p
    have hle : ∀ ω, ‖C ω i j‖ ≤ 1 := fun ω ↦ by
      simp only [C, rademacherMatrix_apply, rademacherSign_apply, Real.norm_eq_abs]
      cases ω (i, j) <;> norm_num
    have htop : MemLp (fun ω ↦ C ω i j) ⊤ (rademacherMeasure 1 2) :=
      MemLp.of_bound (hsym.memLp_entry i j 1).aestronglyMeasurable 1
        (Filter.Eventually.of_forall hle)
    exact htop.mono_exponent le_top
  refine ⟨A, A, C, C, F, G, ?_, hsym.isSPMBiInvariant, hsym.isSPMBiInvariant,
    fun i j p ↦ memLp_const _, fun i j p ↦ memLp_const _,
    hC_lp', hC_lp', hAF, hCG, hneq⟩
  exact indepFun_const_left (A₀, A₀) (fun ω ↦ (C ω, C ω))

end ProbabilisticMultivariateConvolution

end Papers.arxiv_2205_00495
