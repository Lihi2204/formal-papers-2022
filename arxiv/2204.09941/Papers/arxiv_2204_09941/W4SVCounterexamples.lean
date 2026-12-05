module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotada Okawa, Kotaro Fujisawa, Yu
   Yamamoto, Nobutoshi Yasutake, Misa Ogata, Shoichi Yamada, "Singularity-Avoiding
   Multi-Dimensional Root-Finder", arXiv:2204.09941v1, https://arxiv.org/abs/2204.09941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2204_09941.SVD2x2
public import Papers.arxiv_2204_09941.W4SV

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Sharpness Counterexamples for W4SV Convergence Claims

Constructs three explicit, compiling counterexamples on `EuclideanSpace ℝ (Fin 2)` and
`Matrix.FullSVD 2 2` demonstrating the necessity of the regularity hypotheses in Proposition 1
(`\label{prop:w4sv_nonsingular}`) and the escape-only conclusion at singular roots in Theorem 1
from Section 2.3 of Okawa et al., *Singularity-Avoiding Multi-Dimensional Root-Finder*
(`arXiv:2204.09941v1`, compiled source `draft_W4SV_v5.tex`):

1. **`prop1_discontinuous_svd_counterexample`**: on the smooth system
   $F(x_1, x_2) = (3x_1, x_2 + x_2^3)$ with unique root $x^* = 0$ and distinct positive singular
   values $\sigma_-(J(0)) = 1 < 3 = \sigma_+(J(0))$, there exists a valid `Matrix.FullSVD 2 2`
   selector `svd` whose right-singular sign flips along a strictly decreasing $x_2$-orbit, causing
   the W4SV iterates at $\Delta\tau = 1/2$ to fail to converge to $0$ from arbitrarily small
   neighborhoods of $(0, 0)$.
2. **`prop1_equal_singular_values_no_continuous_svd`**: on the smooth system
   $F(x_1, x_2) = (x_1 + \frac{1}{2}(x_1^2 - x_2^2), x_2 - x_1 x_2)$ whose Jacobian at $x^* = 0$
   is $J(0) = I_2$ ($\sigma_-(J(0)) = \sigma_+(J(0)) = 1 > 0$), **no** `Matrix.FullSVD 2 2` selector
   `svd` can have `(svd (J x)).V` continuous at $x^* = 0$.
3. **`thm1_singular_root_convergence_counterexample`**: on the $C^1$ system
   $F(x_1, x_2) = (x_1, g(x_2))$ with $g(y) = y^5 (2 + \cos(20/y))$ ($g(0) = 0$), which has
   unique root $x^* = 0$, exact continuous Jacobian $J$, $\sigma_+(J(x)) \ge 1 > 0$ everywhere, and
   $\det J(0) = 0$, **every** `Matrix.FullSVD 2 2` selector `svd` admits arbitrarily small
   non-convergent period-2 cycles at $\Delta\tau = 1/2$.

## Main declarations

- `Papers.«arxiv-2204.09941».prop1_discontinuous_svd_counterexample`
- `Papers.«arxiv-2204.09941».prop1_equal_singular_values_no_continuous_svd`
- `Papers.«arxiv-2204.09941».thm1_singular_root_convergence_counterexample`
- `Papers.«arxiv-2204.09941».not_w4sv_singular_root_local_convergence`

## Source correspondence

- `draft_W4SV_v5.tex`, Section 2.3 (`\label{ssec:W4}`):
  - Proposition 1 (`\label{prop:w4sv_nonsingular}`, lines 454–483):
    `prop1_discontinuous_svd_counterexample`, `prop1_equal_singular_values_no_continuous_svd`.
  - Theorem 1 (lines 614–646): `thm1_singular_root_convergence_counterexample`,
    `not_w4sv_singular_root_local_convergence`.

## Formalization notes

See `Papers/arxiv-2204.09941/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_09941

open Filter
open scoped Matrix Topology

section CounterexampleHelpers

private def coordProj_ce (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

@[simp] private lemma coordProj_ce_apply (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    coordProj_ce i w = w i := rfl

private lemma hasFDerivAt_coord0_ce (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (coordProj_ce 0) v :=
  (coordProj_ce 0).hasFDerivAt

private lemma hasFDerivAt_coord1_ce (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (coordProj_ce 1) v :=
  (coordProj_ce 1).hasFDerivAt

private lemma hasFDerivAt_fin2_ce {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {df₀ df₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf₀ : HasFDerivAt f₀ df₀ v) (hf₁ : HasFDerivAt f₁ df₁ v)
    (h0 : ∀ w : EuclideanSpace ℝ (Fin 2), df₀ w = M 0 0 * w 0 + M 0 1 * w 1)
    (h1 : ∀ w : EuclideanSpace ℝ (Fin 2), df₁ w = M 1 0 * w 0 + M 1 1 * w 1) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f₀ u, f₁ u])
      (Matrix.toEuclideanLin M).toContinuousLinearMap v := by
  have hpi : HasFDerivAt (fun x ↦ ![f₀ x, f₁ x])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then df₀ else df₁) v := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  refine ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![f₀ v, f₁ v]).comp v hpi).congr_fderiv ?_
  ext w i; fin_cases i
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0 w]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1 w]

end CounterexampleHelpers

/-! ### 1. Proposition 1 Counterexamples -/

section Prop1Counterexamples

private def prop1F (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 * x 0, x 1 + x 1 ^ 3]

private def prop1J (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![3, 1 + 3 * x 1 ^ 2]

private noncomputable def prop1YStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (1 / 2) * p.2, -(1 / 2) * ((p.1 + p.1 ^ 3) / (1 + 3 * p.1 ^ 2)))

private noncomputable def prop1YSeq : ℕ → ℝ × ℝ
  | 0 => (1 / 8, -(1 / 8))
  | k + 1 => prop1YStep (prop1YSeq k)

private lemma prop1YSeq_bounds (k : ℕ) :
    0 < (prop1YSeq k).1 ∧
    (prop1YSeq k).1 ≤ (3 / 4 : ℝ) ^ k * (1 / 8) ∧
    -(prop1YSeq k).1 ≤ (prop1YSeq k).2 ∧
    (prop1YSeq k).2 ≤ -(1 / 2 : ℝ) * (prop1YSeq k).1 ∧
    (prop1YSeq (k + 1)).1 < (prop1YSeq k).1 := by
  induction k with
  | zero =>
    simp only [prop1YSeq, prop1YStep, pow_zero, one_mul]
    norm_num
  | succ k ih =>
    obtain ⟨hy_pos, hy_le, hq_lo, hq_hi, _⟩ := ih
    have hk_pow : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hy_small : (prop1YSeq k).1 ≤ 1 / 8 := by nlinarith
    have hy1_eq : (prop1YSeq (k + 1)).1 = (prop1YSeq k).1 + (1 / 2) * (prop1YSeq k).2 := rfl
    have hq1_eq : (prop1YSeq (k + 1)).2 =
        -(1 / 2) * (((prop1YSeq k).1 + (prop1YSeq k).1 ^ 3) /
          (1 + 3 * (prop1YSeq k).1 ^ 2)) := rfl
    have hy1_lo : (1 / 2 : ℝ) * (prop1YSeq k).1 ≤ (prop1YSeq (k + 1)).1 := by linarith
    have hy1_hi : (prop1YSeq (k + 1)).1 ≤ (3 / 4 : ℝ) * (prop1YSeq k).1 := by linarith
    have hy1_pos : 0 < (prop1YSeq (k + 1)).1 := by linarith
    have hy1_pow : (prop1YSeq (k + 1)).1 ≤ (3 / 4 : ℝ) ^ (k + 1) * (1 / 8) := by
      rw [pow_succ']; nlinarith
    have hden_pos : 0 < 1 + 3 * (prop1YSeq k).1 ^ 2 := by positivity
    have hratio_le : ((prop1YSeq k).1 + (prop1YSeq k).1 ^ 3) /
        (1 + 3 * (prop1YSeq k).1 ^ 2) ≤ (prop1YSeq k).1 := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg (prop1YSeq k).1]
    have hratio_ge : (3 / 4 : ℝ) * (prop1YSeq k).1 ≤
        ((prop1YSeq k).1 + (prop1YSeq k).1 ^ 3) / (1 + 3 * (prop1YSeq k).1 ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [sq_nonneg (prop1YSeq k).1]
    have hq1_lo : -(prop1YSeq (k + 1)).1 ≤ (prop1YSeq (k + 1)).2 := by linarith
    have hq1_hi : (prop1YSeq (k + 1)).2 ≤ -(1 / 2 : ℝ) * (prop1YSeq (k + 1)).1 := by linarith
    have hy2_lt : (prop1YSeq (k + 2)).1 < (prop1YSeq (k + 1)).1 := by
      change (prop1YSeq (k + 1)).1 + (1 / 2) * (prop1YSeq (k + 1)).2 < (prop1YSeq (k + 1)).1
      linarith
    exact ⟨hy1_pos, hy1_pow, hq1_lo, hq1_hi, hy2_lt⟩

private lemma prop1YSeq_strictAnti : StrictAnti (fun k ↦ (prop1YSeq k).1) :=
  strictAnti_nat_of_succ_lt fun k ↦ (prop1YSeq_bounds k).2.2.2.2

private lemma prop1YSeq_diag_inj {k₁ k₂ : ℕ}
    (h : 1 + 3 * (prop1YSeq k₁).1 ^ 2 = 1 + 3 * (prop1YSeq k₂).1 ^ 2) : k₁ = k₂ := by
  have hsq : (prop1YSeq k₁).1 ^ 2 = (prop1YSeq k₂).1 ^ 2 := by linarith
  have hp1 := (prop1YSeq_bounds k₁).1
  have hp2 := (prop1YSeq_bounds k₂).1
  have heq : (prop1YSeq k₁).1 = (prop1YSeq k₂).1 := by nlinarith
  exact prop1YSeq_strictAnti.injective heq

private noncomputable def prop1SVD (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix.FullSVD 2 2 :=
  @ite _ (A 0 0 = 3 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ 1 ≤ A 1 1 ∧ A 1 1 ≤ 3) (Classical.propDecidable _)
    (let s : ℝ := @ite _ (∃ k : ℕ, Odd k ∧ A 1 1 = 1 + 3 * (prop1YSeq k).1 ^ 2)
      (Classical.propDecidable _) (-1) 1
     ⟨Matrix.diagonal ![s, 1], ![3, A 1 1], Matrix.diagonal ![s, 1]⟩)
    (Matrix.canonicalFullSVD A)

private lemma isFullSVD_prop1SVD (A : Matrix (Fin 2) (Fin 2) ℝ) : (prop1SVD A).IsFullSVD A := by
  classical
  by_cases h : A 0 0 = 3 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ 1 ≤ A 1 1 ∧ A 1 1 ≤ 3
  · rw [prop1SVD, ite_eq_left h]
    obtain ⟨h00, h01, h10, h11_lo, h11_hi⟩ := h
    refine ⟨?_, ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      split_ifs <;> norm_num
    · rw [Matrix.mem_orthogonalGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      split_ifs <;> norm_num
    · fin_cases i
      · norm_num
      · change 0 ≤ A 1 1; linarith
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact h11_hi
      · exact absurd hij (by decide)
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_fin_two]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, add_zero, h00]
        split_ifs <;> norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h01]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [prop1SVD, ite_eq_right h]
    exact Matrix.isFullSVD_canonicalFullSVD A

private def prop1SignAt (k : ℕ) : ℝ :=
  if k % 2 = 1 then -1 else 1

private lemma prop1SVD_prop1J_of_eq (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (hy : x 1 = (prop1YSeq k).1) :
    prop1SVD (prop1J x) =
      ⟨Matrix.diagonal ![prop1SignAt k, 1], ![3, 1 + 3 * (prop1YSeq k).1 ^ 2],
        Matrix.diagonal ![prop1SignAt k, 1]⟩ := by
  classical
  have hy_b := prop1YSeq_bounds k
  have hk_pow : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy_le : (prop1YSeq k).1 ≤ 1 / 8 := by nlinarith [hy_b.2.1]
  have hcond : prop1J x 0 0 = 3 ∧ prop1J x 0 1 = 0 ∧ prop1J x 1 0 = 0 ∧
      1 ≤ prop1J x 1 1 ∧ prop1J x 1 1 ≤ 3 := by
    have h00 : prop1J x 0 0 = 3 := rfl
    have h01 : prop1J x 0 1 = 0 := rfl
    have h10 : prop1J x 1 0 = 0 := rfl
    have h11 : prop1J x 1 1 = 1 + 3 * (prop1YSeq k).1 ^ 2 := by
      change 1 + 3 * x 1 ^ 2 = 1 + 3 * (prop1YSeq k).1 ^ 2
      rw [hy]
    rw [h00, h01, h10, h11]
    exact ⟨rfl, rfl, rfl, by nlinarith [sq_nonneg (prop1YSeq k).1],
      by nlinarith [sq_nonneg (prop1YSeq k).1, hy_b.1]⟩
  have hJ11 : prop1J x 1 1 = 1 + 3 * (prop1YSeq k).1 ^ 2 := by
    change 1 + 3 * x 1 ^ 2 = 1 + 3 * (prop1YSeq k).1 ^ 2
    rw [hy]
  have hex_iff : (∃ j : ℕ, Odd j ∧ prop1J x 1 1 = 1 + 3 * (prop1YSeq j).1 ^ 2) ↔ k % 2 = 1 := by
    rw [hJ11, ← Nat.odd_iff]
    constructor
    · rintro ⟨j, hj, heq⟩; rw [prop1YSeq_diag_inj heq]; exact hj
    · intro hk_odd; exact ⟨k, hk_odd, rfl⟩
  have hs_eq :
      (@ite _ (∃ j : ℕ, Odd j ∧ prop1J x 1 1 = 1 + 3 * (prop1YSeq j).1 ^ 2)
        (Classical.propDecidable _) (-1 : ℝ) 1) = prop1SignAt k := by
    dsimp only [prop1SignAt]
    exact if_congr hex_iff rfl rfl
  rw [prop1SVD, ite_eq_left hcond]
  dsimp only
  rw [hs_eq, hJ11]

private lemma prop1_w4svStep_coords (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (hy : z.1 1 = (prop1YSeq k).1) (hq : z.2 1 = (prop1YSeq k).2) :
    let z' := w4svStep prop1F prop1J prop1SVD (1 / 2) z
    z'.1 1 = (prop1YSeq (k + 1)).1 ∧
    z'.2 1 = (prop1YSeq (k + 1)).2 ∧
    z'.1 0 = z.1 0 + (1 / 2) * prop1SignAt k * z.2 0 ∧
    z'.2 0 = -(1 / 2) * prop1SignAt k * z.1 0 := by
  intro z'
  have hSVD := prop1SVD_prop1J_of_eq z.1 k hy
  have hD := isFullSVD_prop1SVD (prop1J z.1)
  have h11_ne : 1 + 3 * (prop1YSeq k).1 ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (w4svStep prop1F prop1J prop1SVD (1 / 2) z).1 1 = (prop1YSeq (k + 1)).1
    rw [w4svStep_fst, w4svX_def, hSVD]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ↓reduceIte, zero_mul, zero_add,
      one_mul]
    change z.1 1 + 1 / 2 * z.2 1 = (prop1YSeq k).1 + 1 / 2 * (prop1YSeq k).2
    rw [hy, hq]
  · change (w4svStep prop1F prop1J prop1SVD (1 / 2) z).2 1 = (prop1YSeq (k + 1)).2
    rw [w4svStep_half_snd, w4svY_eq_hatSigmaInv_mul_transpose hD, hSVD]
    simp only [hatSigmaInv_def, prop1F, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, mul_zero, zero_add, mul_one, h11_ne]
    change -(1 / 2 : ℝ) * ((1 + 3 * (prop1YSeq k).1 ^ 2)⁻¹ * (z.1 1 + z.1 1 ^ 3)) =
      -(1 / 2) * (((prop1YSeq k).1 + (prop1YSeq k).1 ^ 3) / (1 + 3 * (prop1YSeq k).1 ^ 2))
    rw [hy]
    ring
  · change (w4svStep prop1F prop1J prop1SVD (1 / 2) z).1 0 =
      z.1 0 + (1 / 2) * prop1SignAt k * z.2 0
    rw [w4svStep_fst, w4svX_def, hSVD]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.cons_val_zero, zero_ne_one, ↓reduceIte, zero_mul, add_zero]
    change z.1 0 + 1 / 2 * (prop1SignAt k * z.2 0) = z.1 0 + 1 / 2 * prop1SignAt k * z.2 0
    ring
  · change (w4svStep prop1F prop1J prop1SVD (1 / 2) z).2 0 = -(1 / 2) * prop1SignAt k * z.1 0
    rw [w4svStep_half_snd, w4svY_eq_hatSigmaInv_mul_transpose hD, hSVD]
    have h3_ne : (3 : ℝ) ≠ 0 := by norm_num
    simp only [hatSigmaInv_def, prop1F, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.cons_val_zero, zero_ne_one, one_ne_zero,
      ↓reduceIte, zero_mul, mul_zero, add_zero, h3_ne]
    change -(1 / 2 : ℝ) * (3⁻¹ * prop1SignAt k * (3 * z.1 0)) = -(1 / 2) * prop1SignAt k * z.1 0
    ring

/-- Discontinuous right-singular frame counterexample: there exists a smooth two-dimensional
system `F` with exact continuous Jacobian `J`, unique root `0`, and distinct positive singular
values `0 < sigmaMinus (J 0) < sigmaPlus (J 0)` together with a valid `Matrix.FullSVD 2 2`
selector `svd` such that for `Δτ = 1 / 2` and every `δ > 0`, some initial state within `δ` of
`(0, 0)` fails to converge to `0`. -/
theorem prop1_discontinuous_svd_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2),
      F 0 = 0 ∧
      (∀ x, F x = 0 → x = 0) ∧
      (∀ x, HasFDerivAt F (Matrix.toEuclideanLin (J x)).toContinuousLinearMap x) ∧
      Continuous J ∧
      0 < sigmaMinus (J 0) ∧
      sigmaMinus (J 0) < sigmaPlus (J 0) ∧
      (∀ A, (svd A).IsFullSVD A) ∧
      ∀ δ > 0, ∃ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖z₀.1‖ < δ ∧ ‖z₀.2‖ < δ ∧
        ¬ Tendsto (fun n : ℕ ↦ (w4svIter F J svd (1 / 2) z₀ n).1) atTop (𝓝 0) := by
  refine ⟨prop1F, prop1J, prop1SVD, ?_⟩
  have hF0 : prop1F 0 = 0 := by ext i; fin_cases i <;> simp [prop1F]
  have huniq : ∀ x, prop1F x = 0 → x = 0 := by
    intro x hx
    have h0 : 3 * x 0 = 0 := by simpa [prop1F] using congrFun (congrArg WithLp.ofLp hx) 0
    have h1 : x 1 + x 1 ^ 3 = 0 := by simpa [prop1F] using congrFun (congrArg WithLp.ofLp hx) 1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp [hx0, hx1]
  have hFderiv : ∀ x,
      HasFDerivAt prop1F (Matrix.toEuclideanLin (prop1J x)).toContinuousLinearMap x := by
    intro x
    have hf0 := (hasFDerivAt_coord0_ce x).const_mul 3
    have hf1 := (hasFDerivAt_coord1_ce x).add ((hasFDerivAt_coord1_ce x).pow 3)
    refine hasFDerivAt_fin2_ce hf0 hf1 ?_ ?_ <;> intro w
    · simp [prop1J]
    · simp [prop1J]; ring
  have hJcont : Continuous prop1J := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · change Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (3 : ℝ); exact continuous_const
    · change Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ); exact continuous_const
    · change Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ); exact continuous_const
    · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + 3 * x 1 ^ 2
      exact continuous_const.add (continuous_const.mul ((PiLp.continuous_apply 2
        (fun _ : Fin 2 ↦ ℝ) 1).pow 2))
  have hD0 : (prop1SVD (prop1J 0)).IsFullSVD (prop1J 0) := isFullSVD_prop1SVD _
  have hcond0 : prop1J 0 0 0 = 3 ∧ prop1J 0 0 1 = 0 ∧ prop1J 0 1 0 = 0 ∧
      1 ≤ prop1J 0 1 1 ∧ prop1J 0 1 1 ≤ 3 := by
    change (3 : ℝ) = 3 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (1 : ℝ) ≤ 1 + 3 * 0 ^ 2 ∧
      (1 : ℝ) + 3 * 0 ^ 2 ≤ 3
    norm_num
  have hsm0 : sigmaMinus (prop1J 0) = 1 := by
    rw [← fullSVD_s_one_eq hD0, prop1SVD, ite_eq_left hcond0]; simp [prop1J]
  have hsp0 : sigmaPlus (prop1J 0) = 3 := by
    rw [← fullSVD_s_zero_eq hD0, prop1SVD, ite_eq_left hcond0]; rfl
  refine ⟨hF0, huniq, hFderiv, hJcont, by linarith, by linarith, isFullSVD_prop1SVD, ?_⟩
  intro δ hδ
  have hlim_y : Tendsto (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m * (1 / 8)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (1 / 8 : ℝ)
  have hpos_b : 0 < min (δ / 4) (1 / 8) := lt_min (by positivity) (by norm_num)
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hlim_y) (min (δ / 4) (1 / 8)) hpos_b
  have hm_bound : (3 / 4 : ℝ) ^ m * (1 / 8) < min (δ / 4) (1 / 8) := by
    have h0 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  set ε : ℝ := min (δ / 4) (1 / 8)
  set z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![ε, (prop1YSeq m).1], WithLp.toLp 2 ![0, (prop1YSeq m).2])
  have hym_pos := (prop1YSeq_bounds m).1
  have hym_lt : (prop1YSeq m).1 < ε := lt_of_le_of_lt (prop1YSeq_bounds m).2.1 hm_bound
  have hqm_sq : (prop1YSeq m).2 ^ 2 ≤ (prop1YSeq m).1 ^ 2 := by
    have hlo := (prop1YSeq_bounds m).2.2.1
    have hhi := (prop1YSeq_bounds m).2.2.2.1
    nlinarith
  have hz₀_norm1 : ‖z₀.1‖ < δ := by
    have hsq : ‖z₀.1‖ ^ 2 < (δ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [z₀, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hε_le : ε ≤ δ / 4 := min_le_left _ _
      nlinarith [sq_nonneg ε, sq_nonneg (prop1YSeq m).1]
    have hlt := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    linarith
  have hz₀_norm2 : ‖z₀.2‖ < δ := by
    have hsq : ‖z₀.2‖ ^ 2 < (δ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [z₀, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hε_le : ε ≤ δ / 4 := min_le_left _ _
      nlinarith [sq_nonneg ε, sq_nonneg (prop1YSeq m).1, hqm_sq]
    have hlt := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    linarith
  have hyq_iter : ∀ n : ℕ,
      (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ n).1 1 = (prop1YSeq (m + n)).1 ∧
      (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ n).2 1 = (prop1YSeq (m + n)).2 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hsc := prop1_w4svStep_coords (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ k) (m + k)
        ih.1 ih.2
      have hadd : m + (k + 1) = (m + k) + 1 := by omega
      rw [w4svIter_succ, hadd]
      exact ⟨hsc.1, hsc.2.1⟩
  have hstep_coord : ∀ n : ℕ,
      let zn := w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ n
      let zn1 := w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ (n + 1)
      zn1.1 0 = zn.1 0 + (1 / 2) * prop1SignAt (m + n) * zn.2 0 ∧
      zn1.2 0 = -(1 / 2) * prop1SignAt (m + n) * zn.1 0 := by
    intro n
    have hyq := hyq_iter n
    have hsc := prop1_w4svStep_coords (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ n) (m + n)
      hyq.1 hyq.2
    dsimp only
    rw [w4svIter_succ]
    exact ⟨hsc.2.2.1, hsc.2.2.2⟩
  have hsign_flip : ∀ k : ℕ, prop1SignAt (k + 1) * prop1SignAt k = -1 := by
    intro k
    dsimp only [prop1SignAt]
    by_cases hk : k % 2 = 1
    · have hk1 : ¬ (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]
  have hx0_lower : ∀ n : ℕ, ε ≤ (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ n).1 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp [z₀]
      · have h0 := (hstep_coord 0).1
        dsimp only at h0
        rw [h0]
        simp [z₀]
      · have hk1 := (hstep_coord (k + 1)).1
        have hk0 := (hstep_coord k).2
        dsimp only at hk1 hk0
        rw [hk1, hk0]
        have hfl : prop1SignAt (m + (k + 1)) * prop1SignAt (m + k) = -1 := by
          have heq : m + (k + 1) = (m + k) + 1 := by omega
          rw [heq]; exact hsign_flip (m + k)
        have halg :
            (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ (k + 1)).1 0 +
              1 / 2 * prop1SignAt (m + (k + 1)) *
                (-(1 / 2) * prop1SignAt (m + k) *
                  (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ k).1 0) =
            (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ (k + 1)).1 0 -
              (1 / 4) * (prop1SignAt (m + (k + 1)) * prop1SignAt (m + k)) *
                (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ k).1 0 := by ring
        rw [halg, hfl]
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        linarith
  refine ⟨z₀, hz₀_norm1, hz₀_norm2, fun hlim ↦ ?_⟩
  have hnorm_lim := (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (ε / 2) (by positivity)
  have hN_bound := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN_bound
  have hcoord_le : |(w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ N).1 0| ≤
      ‖(w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ N).1‖ :=
    PiLp.norm_apply_le (w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ N).1 (0 : Fin 2)
  have hge := hx0_lower N
  have habs_ge : ε ≤ |(w4svIter prop1F prop1J prop1SVD (1 / 2) z₀ N).1 0| := by
    rw [abs_of_nonneg (le_trans (by positivity) hge)]; exact hge
  linarith

private noncomputable def prop1EqSingF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (1 / 2) * (x 0 ^ 2 - x 1 ^ 2), x 1 - x 0 * x 1]

private def prop1EqSingJ (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + x 0
    | 0, 1 => -x 1
    | 1, 0 => -x 1
    | 1, 1 => 1 - x 0

/-- Equal-singular-value monodromy counterexample: there exists a smooth two-dimensional system `F`
with exact continuous Jacobian `J` and root `0` satisfying `sigmaMinus (J 0) = sigmaPlus (J 0) = 1`
such that no full SVD selector `svd` can make the right-singular frame `(svd (J x)).V` continuous
at `0`. -/
theorem prop1_equal_singular_values_no_continuous_svd :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      F 0 = 0 ∧
      (∀ x, HasFDerivAt F (Matrix.toEuclideanLin (J x)).toContinuousLinearMap x) ∧
      Continuous J ∧
      sigmaMinus (J 0) = 1 ∧
      sigmaPlus (J 0) = 1 ∧
      ∀ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
        (∀ A, (svd A).IsFullSVD A) →
        ¬ ContinuousAt (fun x ↦ (svd (J x)).V) 0 := by
  refine ⟨prop1EqSingF, prop1EqSingJ, ?_⟩
  have hF0 : prop1EqSingF 0 = 0 := by ext i; fin_cases i <;> simp [prop1EqSingF]
  have hFderiv : ∀ x, HasFDerivAt prop1EqSingF
      (Matrix.toEuclideanLin (prop1EqSingJ x)).toContinuousLinearMap x := by
    intro x
    have hx := hasFDerivAt_coord0_ce x
    have hy := hasFDerivAt_coord1_ce x
    have hf0 := hx.add (((hx.pow 2).sub (hy.pow 2)).const_mul (1 / 2))
    have hf1 := hy.sub (hx.mul hy)
    refine hasFDerivAt_fin2_ce hf0 hf1 ?_ ?_ <;> intro w
    · simp [prop1EqSingJ]; ring
    · simp [prop1EqSingJ]; ring
  have hJcont : Continuous prop1EqSingJ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [prop1EqSingJ, Matrix.of_apply]
    · exact continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg
    · exact continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hJ0_eq : prop1EqSingJ 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [prop1EqSingJ]
  have htr_diag : ∀ a b : ℝ, (Matrix.diagonal ![a, b]).trace = a + b := by
    intro a b; simp [Matrix.trace, Fin.sum_univ_two]
  have hdet_diag : ∀ a b : ℝ, (Matrix.diagonal ![a, b]).det = a * b := by
    intro a b; simp
  have hsm0 : sigmaMinus (prop1EqSingJ 0) = 1 := by
    have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hJ0_eq, h1_diag, (sigmaPlus_sigmaMinus_of_isSymm (Matrix.diagonal_transpose _)).2]
    rw [eigenvalueMinus_def, eigenvaluePlus_def, htr_diag, hdet_diag]
    norm_num
  have hsp0 : sigmaPlus (prop1EqSingJ 0) = 1 := by
    have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hJ0_eq, h1_diag, (sigmaPlus_sigmaMinus_of_isSymm (Matrix.diagonal_transpose _)).1]
    rw [eigenvaluePlus_def, eigenvalueMinus_def, htr_diag, hdet_diag]
    norm_num
  refine ⟨hF0, hFderiv, hJcont, hsm0, hsp0, fun svd hsvd hcont ↦ ?_⟩
  have hpos_v10 : ∀ r : ℝ, 0 < r → r < 1 →
      (svd (prop1EqSingJ (WithLp.toLp 2 ![r, 0]))).V 1 0 = 0 := by
    intro r hr0 hr1
    set xr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    set D := svd (prop1EqSingJ xr)
    have hD : D.IsFullSVD (prop1EqSingJ xr) := hsvd _
    have hJr : prop1EqSingJ xr = Matrix.diagonal ![1 + r, 1 - r] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [prop1EqSingJ, xr]
    have hsp_r : sigmaPlus (prop1EqSingJ xr) = 1 + r := by
      rw [hJr, (sigmaPlus_sigmaMinus_of_isSymm (Matrix.diagonal_transpose _)).1]
      rw [eigenvaluePlus_def, eigenvalueMinus_def, htr_diag, hdet_diag]
      have hdisc : (1 + r + (1 - r)) ^ 2 - 4 * ((1 + r) * (1 - r)) = (2 * r) ^ 2 := by ring
      rw [hdisc, Real.sqrt_sq (by linarith)]
      have hev1 : (1 + r + (1 - r) + 2 * r) / 2 = 1 + r := by ring
      have hev2 : (1 + r + (1 - r) - 2 * r) / 2 = 1 - r := by ring
      rw [hev1, hev2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact max_eq_left (by linarith)
    have hgram := mulVec_transpose_mul_self_of_svd_rel
      (fullSVD_mulVec_col_V hD 0) (fullSVD_transpose_mulVec_col_U hD 0)
    rw [fullSVD_s_zero_eq hD, hsp_r, hJr] at hgram
    have h1 := congrFun hgram 1
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul,
      mul_zero, zero_add] at h1
    have hdiff : ((1 + r) ^ 2 - (1 - r) ^ 2) * D.V 1 0 = 0 := by linarith
    have hne : (1 + r) ^ 2 - (1 - r) ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hneg_v00 : ∀ r : ℝ, 0 < r → r < 1 →
      (svd (prop1EqSingJ (WithLp.toLp 2 ![-r, 0]))).V 0 0 = 0 := by
    intro r hr0 hr1
    set xr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r, 0]
    set D := svd (prop1EqSingJ xr)
    have hD : D.IsFullSVD (prop1EqSingJ xr) := hsvd _
    have hJr : prop1EqSingJ xr = Matrix.diagonal ![1 - r, 1 + r] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [prop1EqSingJ, xr]; ring
    have hsp_r : sigmaPlus (prop1EqSingJ xr) = 1 + r := by
      rw [hJr, (sigmaPlus_sigmaMinus_of_isSymm (Matrix.diagonal_transpose _)).1]
      rw [eigenvaluePlus_def, eigenvalueMinus_def, htr_diag, hdet_diag]
      have hdisc : (1 - r + (1 + r)) ^ 2 - 4 * ((1 - r) * (1 + r)) = (2 * r) ^ 2 := by ring
      rw [hdisc, Real.sqrt_sq (by linarith)]
      have hev1 : (1 - r + (1 + r) + 2 * r) / 2 = 1 + r := by ring
      have hev2 : (1 - r + (1 + r) - 2 * r) / 2 = 1 - r := by ring
      rw [hev1, hev2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact max_eq_left (by linarith)
    have hgram := mulVec_transpose_mul_self_of_svd_rel
      (fullSVD_mulVec_col_V hD 0) (fullSVD_transpose_mulVec_col_U hD 0)
    rw [fullSVD_s_zero_eq hD, hsp_r, hJr] at hgram
    have h0 := congrFun hgram 0
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul, add_zero] at h0
    have hdiff : ((1 + r) ^ 2 - (1 - r) ^ 2) * D.V 0 0 = 0 := by linarith
    have hne : (1 + r) ^ 2 - (1 - r) ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have h1_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast
    ring
  have hseq_pos : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 ![(1 : ℝ) / (n + 2), 0]) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1_lim
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ) / (n + 2), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ((1 : ℝ) / ((n : ℝ) + 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq.le
  have hseq_neg : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 ![-((1 : ℝ) / (n + 2)), 0]) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1_lim
    have hsq : ‖(WithLp.toLp 2 ![-((1 : ℝ) / (n + 2)), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ((1 : ℝ) / ((n : ℝ) + 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq.le
  have hV10_zero : (svd (prop1EqSingJ 0)).V 1 0 = 0 := by
    have hcont10 : ContinuousAt (fun x ↦ (svd (prop1EqSingJ x)).V 1 0) 0 :=
      (continuousAt_pi.mp (continuousAt_pi.mp hcont 1) 0)
    have hlim := hcont10.tendsto.comp hseq_pos
    have hev : (fun n : ℕ ↦ (svd (prop1EqSingJ (WithLp.toLp 2 ![(1 : ℝ) / (n + 2), 0]))).V 1 0) =
        fun _ ↦ 0 := by
      ext n
      exact hpos_v10 ((1 : ℝ) / (n + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity])
    change Tendsto (fun n : ℕ ↦
      (svd (prop1EqSingJ (WithLp.toLp 2 ![(1 : ℝ) / (n + 2), 0]))).V 1 0) atTop
      (𝓝 ((svd (prop1EqSingJ 0)).V 1 0)) at hlim
    rw [hev] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hV00_zero : (svd (prop1EqSingJ 0)).V 0 0 = 0 := by
    have hcont00 : ContinuousAt (fun x ↦ (svd (prop1EqSingJ x)).V 0 0) 0 :=
      (continuousAt_pi.mp (continuousAt_pi.mp hcont 0) 0)
    have hlim := hcont00.tendsto.comp hseq_neg
    have hev :
        (fun n : ℕ ↦ (svd (prop1EqSingJ (WithLp.toLp 2 ![-((1 : ℝ) / (n + 2)), 0]))).V 0 0) =
          fun _ ↦ 0 := by
      ext n
      exact hneg_v00 ((1 : ℝ) / (n + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity])
    change Tendsto (fun n : ℕ ↦
      (svd (prop1EqSingJ (WithLp.toLp 2 ![-((1 : ℝ) / (n + 2)), 0]))).V 0 0) atTop
      (𝓝 ((svd (prop1EqSingJ 0)).V 0 0)) at hlim
    rw [hev] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hD0_orth := fullSVD_V_transpose_mul_self (hsvd (prop1EqSingJ 0))
  have hcol0 := congrFun (congrFun hD0_orth 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, hV00_zero, hV10_zero] at hcol0

end Prop1Counterexamples

/-! ### 2. Theorem 1 Singular-Root Convergence Counterexample -/

section Thm1Counterexample

private noncomputable def oscG (y : ℝ) : ℝ :=
  if y = 0 then 0 else y ^ 5 * (2 + Real.cos (20 / y))

private noncomputable def oscGDeriv (y : ℝ) : ℝ :=
  if y = 0 then 0 else 5 * y ^ 4 * (2 + Real.cos (20 / y)) + 20 * y ^ 3 * Real.sin (20 / y)

private lemma oscG_neg (y : ℝ) : oscG (-y) = -oscG y := by
  by_cases hy : y = 0
  · simp [oscG, hy]
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    simp only [oscG, hy, hny, ↓reduceIte, div_neg, Real.cos_neg]
    ring

private lemma oscGDeriv_neg (y : ℝ) : oscGDeriv (-y) = oscGDeriv y := by
  by_cases hy : y = 0
  · simp [oscGDeriv, hy]
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    simp only [oscGDeriv, hy, hny, ↓reduceIte, div_neg, Real.cos_neg, Real.sin_neg]
    ring

private lemma oscG_eq_zero_iff (y : ℝ) : oscG y = 0 ↔ y = 0 := by
  by_cases hy : y = 0
  · simp [oscG, hy]
  · simp only [oscG, hy, ↓reduceIte, mul_eq_zero, pow_eq_zero_iff (by norm_num : 5 ≠ 0)]
    have hpos : 0 < 2 + Real.cos (20 / y) := by linarith [Real.neg_one_le_cos (20 / y)]
    simp [hpos.ne']

private lemma hasDerivAt_oscG (y : ℝ) : HasDerivAt oscG (oscGDeriv y) y := by
  by_cases hy : y = 0
  · subst hy
    simp only [oscGDeriv, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (oscG (0 + t) - oscG 0)‖ ≤ 3 * |t| ^ 4 := by
      intro t
      by_cases ht : t = 0
      · simp [ht, oscG]
      · simp only [zero_add, oscG, ht, ↓reduceIte, smul_eq_mul, Real.norm_eq_abs, sub_zero,
          abs_mul, abs_inv, abs_pow]
        have hcos : |2 + Real.cos (20 / t)| ≤ 3 := by
          rw [abs_le]; refine ⟨by linarith [Real.neg_one_le_cos (20 / t)],
            by linarith [Real.cos_le_one (20 / t)]⟩
        have hpos_t : 0 < |t| := abs_pos.mpr ht
        have hcalc : |t|⁻¹ * (|t| ^ 5 * |2 + Real.cos (20 / t)|) =
            |t| ^ 4 * |2 + Real.cos (20 / t)| := by field_simp [hpos_t.ne']
        rw [hcalc]
        nlinarith [pow_nonneg (abs_nonneg t) 4]
    have hlim : Tendsto (fun t : ℝ ↦ 3 * |t| ^ 4) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ 3 * |t| ^ 4) (𝓝[≠] 0) (𝓝 (3 * |(0 : ℝ)| ^ 4)) :=
        (continuous_const.mul (continuous_abs.pow 4)).continuousWithinAt
      simpa using h0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim)
  · have hq : HasDerivAt (fun t : ℝ ↦ 20 / t) (-20 / y ^ 2) y := by
      have hinv := (hasDerivAt_inv hy).const_mul (20 : ℝ)
      have heq_fn : (fun t : ℝ ↦ 20 * t⁻¹) = (fun t : ℝ ↦ 20 / t) := by
        ext t; exact (div_eq_mul_inv 20 t).symm
      have heq_val : 20 * -(y ^ 2)⁻¹ = -20 / y ^ 2 := by ring
      rwa [heq_fn, heq_val] at hinv
    have hprod : HasDerivAt (fun t : ℝ ↦ t ^ 5 * (2 + Real.cos (20 / t)))
        (5 * y ^ 4 * (2 + Real.cos (20 / y)) + y ^ 5 * (-Real.sin (20 / y) * (-20 / y ^ 2))) y := by
      have hp5 := (hasDerivAt_id y).pow 5
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one] at hp5
      exact hp5.mul ((hq.cos).const_add 2)
    have hev : oscG =ᶠ[𝓝 y] (fun t : ℝ ↦ t ^ 5 * (2 + Real.cos (20 / t))) := by
      filter_upwards [eventually_ne_nhds hy] with t ht
      simp [oscG, ht]
    have hderiv_eq : 5 * y ^ 4 * (2 + Real.cos (20 / y)) +
        y ^ 5 * (-Real.sin (20 / y) * (-20 / y ^ 2)) = oscGDeriv y := by
      simp only [oscGDeriv, hy, ↓reduceIte]
      field_simp [hy]
    rw [← hderiv_eq]
    exact hprod.congr_of_eventuallyEq hev

private lemma continuous_oscGDeriv : Continuous oscGDeriv := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    simp only [ContinuousAt, oscGDeriv, ↓reduceIte]
    have hlim : Tendsto (fun t : ℝ ↦ 15 * |t| ^ 4 + 20 * |t| ^ 3) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ 15 * |t| ^ 4 + 20 * |t| ^ 3) (𝓝 0)
          (𝓝 (15 * |(0 : ℝ)| ^ 4 + 20 * |(0 : ℝ)| ^ 3)) :=
        ((continuous_const.mul (continuous_abs.pow 4)).add
          (continuous_const.mul (continuous_abs.pow 3))).continuousAt
      simpa using h0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
    by_cases ht : t = 0
    · simp [ht, oscGDeriv]
    · simp only [oscGDeriv, ht, ↓reduceIte, Real.norm_eq_abs]
      have h1 : |5 * t ^ 4 * (2 + Real.cos (20 / t))| ≤ 15 * |t| ^ 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_pow]
        have hcos : |2 + Real.cos (20 / t)| ≤ 3 := by
          rw [abs_le]; refine ⟨by linarith [Real.neg_one_le_cos (20 / t)],
            by linarith [Real.cos_le_one (20 / t)]⟩
        nlinarith [pow_nonneg (abs_nonneg t) 4]
      have h2 : |20 * t ^ 3 * Real.sin (20 / t)| ≤ 20 * |t| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_pow]
        nlinarith [Real.abs_sin_le_one (20 / t), pow_nonneg (abs_nonneg t) 3]
      exact (abs_add_le _ _).trans (by linarith)
  · have hcont_expr : ContinuousAt (fun t : ℝ ↦
        5 * t ^ 4 * (2 + Real.cos (20 / t)) + 20 * t ^ 3 * Real.sin (20 / t)) y := by
      have hdiv : ContinuousAt (fun t : ℝ ↦ 20 / t) y := continuousAt_const.div continuousAt_id hy
      exact ((continuousAt_const.mul (continuousAt_id.pow 4)).mul
        (continuousAt_const.add (Real.continuous_cos.continuousAt.comp hdiv))).add
        ((continuousAt_const.mul (continuousAt_id.pow 3)).mul
          (Real.continuous_sin.continuousAt.comp hdiv))
    have hev : oscGDeriv =ᶠ[𝓝 y] (fun t : ℝ ↦ 5 * t ^ 4 * (2 + Real.cos (20 / t)) +
        20 * t ^ 3 * Real.sin (20 / t)) := by
      filter_upwards [eventually_ne_nhds hy] with t ht
      simp [oscGDeriv, ht]
    exact hcont_expr.congr_of_eventuallyEq hev

private noncomputable def thm1CounterF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, oscG (x 1)]

private noncomputable def thm1CounterJ (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, oscGDeriv (x 1)]

/-- Singular-root non-convergence counterexample: there exists a `C¹` two-dimensional system `F`
with exact continuous Jacobian `J`, unique root `0`, `0 < sigmaPlus (J x)` everywhere, and singular
root `(J 0).det = 0`, such that for every full SVD selector `svd` and every `δ > 0`, there is an
initial state within `δ` of `(0, 0)` along whose W4SV orbit at `Δτ = 1 / 2` every step has
nonsingular Jacobian (`(J zn.1).det ≠ 0`) and satisfies coordinate-free non-alignment, yet the
iterates do not converge to `0`. -/
theorem thm1_singular_root_convergence_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      F 0 = 0 ∧
      (∀ x, F x = 0 → x = 0) ∧
      (∀ x, HasFDerivAt F (Matrix.toEuclideanLin (J x)).toContinuousLinearMap x) ∧
      Continuous J ∧
      (∀ x, 0 < sigmaPlus (J x)) ∧
      (J 0).det = 0 ∧
      ∀ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
        (∀ A, (svd A).IsFullSVD A) →
        ∀ δ > 0, ∃ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖z₀.1‖ < δ ∧ ‖z₀.2‖ < δ ∧
          (∀ n : ℕ,
            let zn := w4svIter F J svd (1 / 2) z₀ n
            let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
            let Dn := svd (J zn.1)
            let Dn1 := svd (J zn1.1)
            (J zn.1).det ≠ 0 ∧
            inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) (F zn.1) *
                inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 0)) +
              sigmaPlus (J zn.1) * inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) (F zn.1) *
                inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 1)) ≠ 0) ∧
          ¬ Tendsto (fun n : ℕ ↦ (w4svIter F J svd (1 / 2) z₀ n).1) atTop (𝓝 0) := by
  refine ⟨thm1CounterF, thm1CounterJ, ?_⟩
  have hF0 : thm1CounterF 0 = 0 := by
    ext i; fin_cases i <;> simp [thm1CounterF, oscG]
  have huniq : ∀ x, thm1CounterF x = 0 → x = 0 := by
    intro x hx
    have h0 : x 0 = 0 := by simpa [thm1CounterF] using congrFun (congrArg WithLp.ofLp hx) 0
    have h1 : oscG (x 1) = 0 := by simpa [thm1CounterF] using congrFun (congrArg WithLp.ofLp hx) 1
    have hx1 : x 1 = 0 := (oscG_eq_zero_iff (x 1)).mp h1
    ext i; fin_cases i <;> simp [h0, hx1]
  have hFderiv : ∀ x, HasFDerivAt thm1CounterF
      (Matrix.toEuclideanLin (thm1CounterJ x)).toContinuousLinearMap x := by
    intro x
    have hf0 := hasFDerivAt_coord0_ce x
    have hf1 := (hasDerivAt_oscG (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord1_ce x)
    refine hasFDerivAt_fin2_ce hf0 hf1 ?_ ?_ <;> intro w
    · simp [thm1CounterJ]
    · simp [thm1CounterJ]
  have hJcont : Continuous thm1CounterJ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · change Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ); exact continuous_const
    · change Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ); exact continuous_const
    · change Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ); exact continuous_const
    · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ oscGDeriv (x 1)
      exact continuous_oscGDeriv.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hsp_pos : ∀ x, 0 < sigmaPlus (thm1CounterJ x) := by
    intro x
    have htr : ((thm1CounterJ x)ᵀ * thm1CounterJ x).trace = 1 + oscGDeriv (x 1) ^ 2 := by
      simp [thm1CounterJ, Matrix.trace, Fin.sum_univ_two, sq]
    have hdet_g : ((thm1CounterJ x)ᵀ * thm1CounterJ x).det = oscGDeriv (x 1) ^ 2 := by
      simp [thm1CounterJ, sq]
    have hdisc : ((thm1CounterJ x)ᵀ * thm1CounterJ x).trace ^ 2 -
        4 * ((thm1CounterJ x)ᵀ * thm1CounterJ x).det = (1 - oscGDeriv (x 1) ^ 2) ^ 2 := by
      rw [htr, hdet_g]; ring
    have hsq := sigmaPlus_sq_eq (thm1CounterJ x)
    rw [hdisc, htr] at hsq
    have hge1 : 1 ≤ sigmaPlus (thm1CounterJ x) ^ 2 := by
      have habs := le_abs_self (1 - oscGDeriv (x 1) ^ 2)
      have hsqrt : Real.sqrt ((1 - oscGDeriv (x 1) ^ 2) ^ 2) = |1 - oscGDeriv (x 1) ^ 2| :=
        Real.sqrt_sq_eq_abs _
      rw [hsqrt] at hsq
      nlinarith [sq_nonneg (oscGDeriv (x 1))]
    nlinarith [sigmaPlus_nonneg (thm1CounterJ x)]
  have hJ0_det : (thm1CounterJ 0).det = 0 := by simp [thm1CounterJ, oscGDeriv]
  refine ⟨hF0, huniq, hFderiv, hJcont, hsp_pos, hJ0_det, fun svd hsvd δ hδ ↦ ?_⟩
  let B : ℝ := min (δ / 8) (1 / 8)
  have hB_pos : 0 < B := lt_min (by positivity) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (20 / (2 * Real.pi * B))
  let a : ℝ := 20 / (2 * Real.pi * ((k : ℝ) + 1))
  let b : ℝ := 20 / (3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb_lt_B : b < B := by
    dsimp only [b]
    have hden : 2 * Real.pi * (k : ℝ) < 3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by linarith
    have hk_pos : 0 < (k : ℝ) := by
      have : 0 < 20 / (2 * Real.pi * B) := by positivity
      linarith
    have h1 : 20 / (3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ)) < 20 / (2 * Real.pi * (k : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hden
    have h2 : 20 / (2 * Real.pi * (k : ℝ)) < B := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ (by positivity)).mp hk
      nlinarith
    linarith
  let hfn : ℝ → ℝ := fun y ↦ oscG y + 8 * y * oscGDeriv y
  have hoscG_cont : Continuous oscG :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_oscG y).continuousAt
  have hh_cont : Continuous hfn :=
    hoscG_cont.add ((continuous_const.mul continuous_id).mul continuous_oscGDeriv)
  have hha_pos : 0 < hfn a := by
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have harg : 20 / a = 2 * Real.pi * ((k : ℝ) + 1) := by
      dsimp only [a]; field_simp [ha_ne, Real.pi_ne_zero]
    have hcos : Real.cos (20 / a) = 1 := by
      rw [harg]
      have hmul : 2 * Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hmul, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin (20 / a) = 0 := by
      rw [harg]
      have hmul : 2 * Real.pi * ((k : ℝ) + 1) = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hmul, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    simp only [hfn, oscG, oscGDeriv, ha_ne, ↓reduceIte, hcos, hsin]
    have halg : a ^ 5 * (2 + 1) + 8 * a * (5 * a ^ 4 * (2 + 1) + 20 * a ^ 3 * 0) =
        123 * a ^ 5 := by ring
    rw [halg]
    positivity
  have hhb_neg : hfn b < 0 := by
    have hb_ne : b ≠ 0 := (lt_trans ha_pos hab).ne'
    have harg : 20 / b = 3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by
      dsimp only [b]; field_simp [hb_ne, Real.pi_ne_zero]
    have hcos : Real.cos (20 / b) = 0 := by
      rw [harg]
      have hmul : 3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
          3 * Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.cos_add_nat_mul_two_pi]
      have h32 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h32, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hsin : Real.sin (20 / b) = -1 := by
      rw [harg]
      have hmul : 3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
          3 * Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.sin_add_nat_mul_two_pi]
      have h32 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h32, Real.sin_add_pi, Real.sin_pi_div_two]
    simp only [hfn, oscG, oscGDeriv, hb_ne, ↓reduceIte, hcos, hsin]
    have halg : b ^ 5 * (2 + 0) + 8 * b * (5 * b ^ 4 * (2 + 0) + 20 * b ^ 3 * (-1)) =
        b ^ 4 * (82 * b - 160) := by ring
    rw [halg]
    have hb4 : 0 < b ^ 4 := by positivity
    have hB_le : B ≤ 1 / 8 := min_le_right _ _
    have hlin : 82 * b - 160 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hb4 hlin
  obtain ⟨c, hc_mem, hhc⟩ := intermediate_value_Icc' hab.le hh_cont.continuousOn
    ⟨hhb_neg.le, hha_pos.le⟩
  have hc_pos : 0 < c := lt_of_lt_of_le ha_pos hc_mem.1
  have hc_lt_B : c < B := lt_of_le_of_lt hc_mem.2 hb_lt_B
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hGc_pos : 0 < oscG c := by
    simp only [oscG, hc_ne, ↓reduceIte]
    have hcos_pos : 0 < 2 + Real.cos (20 / c) := by linarith [Real.neg_one_le_cos (20 / c)]
    positivity
  have hrel : oscG c + 8 * c * oscGDeriv c = 0 := hhc
  have hGdc_ne : oscGDeriv c ≠ 0 := by
    intro h0; rw [h0] at hrel; linarith
  have hGdc_abs_lt : |oscGDeriv c| < 1 := by
    simp only [oscGDeriv, hc_ne, ↓reduceIte]
    have h1 : |5 * c ^ 4 * (2 + Real.cos (20 / c))| ≤ 15 * c ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_pow, abs_of_pos hc_pos]
      have hcos : |2 + Real.cos (20 / c)| ≤ 3 := by
        rw [abs_le]; refine ⟨by linarith [Real.neg_one_le_cos (20 / c)],
          by linarith [Real.cos_le_one (20 / c)]⟩
      nlinarith [pow_nonneg hc_pos.le 4]
    have h2 : |20 * c ^ 3 * Real.sin (20 / c)| ≤ 20 * c ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_pow, abs_of_pos hc_pos]
      nlinarith [Real.abs_sin_le_one (20 / c), pow_nonneg hc_pos.le 3]
    have hc_le18 : c ≤ 1 / 8 := le_trans hc_lt_B.le (min_le_right _ _)
    have hc3 : c ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hc_pos.le hc_le18 3
    have hc4 : c ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hc_pos.le hc_le18 4
    exact (abs_add_le _ _).trans_lt (by linarith)
  set xPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
  set xNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -c]
  have hJ_eq : thm1CounterJ xNeg = thm1CounterJ xPos := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [thm1CounterJ, xPos, xNeg, oscGDeriv_neg]
  set D := svd (thm1CounterJ xPos)
  have hD : D.IsFullSVD (thm1CounterJ xPos) := hsvd _
  have htr_c : (Matrix.diagonal ![1, oscGDeriv c]).trace = 1 + oscGDeriv c := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet_c : (Matrix.diagonal ![1, oscGDeriv c]).det = oscGDeriv c := by
    simp
  have hsp_c : sigmaPlus (thm1CounterJ xPos) = 1 := by
    have hJx : thm1CounterJ xPos = Matrix.diagonal ![1, oscGDeriv c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [thm1CounterJ, xPos]
    rw [hJx, (sigmaPlus_sigmaMinus_of_isSymm (Matrix.diagonal_transpose _)).1]
    rw [eigenvaluePlus_def, eigenvalueMinus_def, htr_c, hdet_c]
    have hdisc : (1 + oscGDeriv c) ^ 2 - 4 * oscGDeriv c = (1 - oscGDeriv c) ^ 2 := by ring
    have hpos_1m : 0 ≤ 1 - oscGDeriv c := by linarith [(abs_lt.mp hGdc_abs_lt).2]
    rw [hdisc, Real.sqrt_sq hpos_1m]
    have hev1 : (1 + oscGDeriv c + (1 - oscGDeriv c)) / 2 = 1 := by ring
    have hev2 : (1 + oscGDeriv c - (1 - oscGDeriv c)) / 2 = oscGDeriv c := by ring
    rw [hev1, hev2, abs_of_pos (by norm_num : (0 : ℝ) < 1)]
    exact max_eq_left hGdc_abs_lt.le
  have hsm_c : sigmaMinus (thm1CounterJ xPos) = |oscGDeriv c| := by
    have hJx : thm1CounterJ xPos = Matrix.diagonal ![1, oscGDeriv c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [thm1CounterJ, xPos]
    rw [hJx, (sigmaPlus_sigmaMinus_of_isSymm (Matrix.diagonal_transpose _)).2]
    rw [eigenvalueMinus_def, eigenvaluePlus_def, htr_c, hdet_c]
    have hdisc : (1 + oscGDeriv c) ^ 2 - 4 * oscGDeriv c = (1 - oscGDeriv c) ^ 2 := by ring
    have hpos_1m : 0 ≤ 1 - oscGDeriv c := by linarith [(abs_lt.mp hGdc_abs_lt).2]
    rw [hdisc, Real.sqrt_sq hpos_1m]
    have hev1 : (1 + oscGDeriv c + (1 - oscGDeriv c)) / 2 = 1 := by ring
    have hev2 : (1 + oscGDeriv c - (1 - oscGDeriv c)) / 2 = oscGDeriv c := by ring
    rw [hev1, hev2, abs_of_pos (by norm_num : (0 : ℝ) < 1)]
    exact min_eq_right hGdc_abs_lt.le
  have hs0_D : D.s (0 : Fin 2) = 1 := (fullSVD_s_zero_eq hD).trans hsp_c
  have hs1_D : D.s (1 : Fin 2) = |oscGDeriv c| := (fullSVD_s_one_eq hD).trans hsm_c
  have hV_orth : D.Vᵀ * D.V = 1 := fullSVD_V_transpose_mul_self hD
  have hU_orth : D.Uᵀ * D.U = 1 := fullSVD_U_transpose_mul_self hD
  have hV_col1_sq : D.V 0 1 ^ 2 + D.V 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hV_orth 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      ↓reduceIte] at h
    linear_combination h
  have hU_col1_sq : D.U 0 1 ^ 2 + D.U 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hU_orth 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      ↓reduceIte] at h
    linear_combination h
  have hGdc_sq_ne : 1 - oscGDeriv c ^ 2 ≠ 0 := by
    have hlt := abs_lt.mp hGdc_abs_lt
    have h1 : oscGDeriv c ^ 2 < 1 := by nlinarith
    linarith
  have hV01 : D.V 0 1 = 0 := by
    have hgram := mulVec_transpose_mul_self_of_svd_rel
      (fullSVD_mulVec_col_V hD 1) (fullSVD_transpose_mulVec_col_U hD 1)
    rw [hs1_D, sq_abs] at hgram
    have h0 := congrFun hgram 0
    simp only [thm1CounterJ, xPos, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul,
      add_zero, one_mul] at h0
    have hdiff : (1 - oscGDeriv c ^ 2) * D.V 0 1 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hdiff).resolve_left hGdc_sq_ne
  have hU01 : D.U 0 1 = 0 := by
    have hgram := mulVec_mul_transpose_self_of_svd_rel
      (fullSVD_mulVec_col_V hD 1) (fullSVD_transpose_mulVec_col_U hD 1)
    rw [hs1_D, sq_abs] at hgram
    have h0 := congrFun hgram 0
    simp only [thm1CounterJ, xPos, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul,
      add_zero, one_mul] at h0
    have hdiff : (1 - oscGDeriv c ^ 2) * D.U 0 1 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hdiff).resolve_left hGdc_sq_ne
  have hV11_sq : D.V 1 1 ^ 2 = 1 := by linear_combination hV_col1_sq - D.V 0 1 * hV01
  have hU11_sq : D.U 1 1 ^ 2 = 1 := by linear_combination hU_col1_sq - D.U 0 1 * hU01
  have hU10 : D.U 1 0 = 0 := by
    have h := congrFun (congrFun hU_orth 1) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      one_ne_zero, ↓reduceIte, hU01, zero_mul, zero_add] at h
    have hU11_ne : D.U 1 1 ≠ 0 := by
      intro h0; rw [h0] at hU11_sq; norm_num at hU11_sq
    exact (mul_eq_zero.mp h).resolve_left hU11_ne
  have hsvd_rel_11 : D.U 1 1 * |oscGDeriv c| * D.V 1 1 = oscGDeriv c := by
    have h := congrFun (congrFun hD.2.2.2.2 1) 1
    rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_fin_two] at h
    simp only [thm1CounterJ, xPos, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_ne_zero, ↓reduceIte, hs0_D, hs1_D, hU10, zero_mul, mul_zero, zero_add] at h
    linear_combination -h
  have hYU_11 : D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) = (oscGDeriv c)⁻¹ := by
    have habs_ne : |oscGDeriv c| ≠ 0 := abs_ne_zero.mpr hGdc_ne
    have h1 : D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * oscGDeriv c = 1 := by
      calc D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * oscGDeriv c
          = D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * (D.U 1 1 * |oscGDeriv c| * D.V 1 1) := by
              rw [hsvd_rel_11]
        _ = (|oscGDeriv c|⁻¹ * |oscGDeriv c|) * (D.V 1 1 ^ 2) * (D.U 1 1 ^ 2) := by ring
        _ = 1 * 1 * 1 := by rw [inv_mul_cancel₀ habs_ne, hV11_sq, hU11_sq]
        _ = 1 := by ring
    exact eq_inv_of_mul_eq_one_left h1
  set zPos : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (xPos, WithLp.toLp 2 ![0, -4 * D.V 1 1 * c])
  set zNeg : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (xNeg, WithLp.toLp 2 ![0, 4 * D.V 1 1 * c])
  have hnorm_zPos : ‖zPos.1‖ = c := by
    have hsq : ‖zPos.1‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [zPos, xPos, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).mp hsq
  have hzPos_norm1 : ‖zPos.1‖ < δ := by
    have hB_le : B ≤ δ / 8 := min_le_left _ _
    linarith
  have hzPos_norm2 : ‖zPos.2‖ < δ := by
    have hsq : ‖zPos.2‖ ^ 2 = (4 * c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [zPos, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination (16 * c ^ 2) * hV11_sq
    have hval : ‖zPos.2‖ = 4 * c := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hB_le : B ≤ δ / 8 := min_le_left _ _
    linarith
  have hstep1 : w4svStep thm1CounterF thm1CounterJ svd (1 / 2) zPos = zNeg := by
    ext i
    · fin_cases i
      · simp [w4svStep_fst, w4svX_def, zPos, zNeg, xPos, xNeg, D, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV01]
      · simp only [w4svStep_fst, w4svX_def, zPos, zNeg, xPos, xNeg, PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_one, smul_eq_mul, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, D]
        change c + 1 / 2 * (D.V 1 0 * 0 + D.V 1 1 * (-4 * D.V 1 1 * c)) = -c
        have halg : c + 1 / 2 * (D.V 1 0 * 0 + D.V 1 1 * (-4 * D.V 1 1 * c)) =
            c - 2 * D.V 1 1 ^ 2 * c := by ring
        rw [halg, hV11_sq]; ring
    · fin_cases i
      · rw [w4svStep_half_snd, w4svY_eq_hatSigmaInv_mul_transpose hD]
        simp [hatSigmaInv_def, thm1CounterF, zPos, zNeg, xPos, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, D, hU10]
      · change (w4svStep thm1CounterF thm1CounterJ svd (1 / 2) zPos).2 1 = 4 * D.V 1 1 * c
        rw [w4svStep_half_snd, w4svY_eq_hatSigmaInv_mul_transpose hD]
        have habs_ne : |oscGDeriv c| ≠ 0 := abs_ne_zero.mpr hGdc_ne
        simp only [hatSigmaInv_def, thm1CounterF, zPos, xPos, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          one_ne_zero, ↓reduceIte, zero_mul, mul_zero, zero_add, D, hs1_D, habs_ne]
        change -(1 / 2 : ℝ) * (|oscGDeriv c|⁻¹ * D.U 1 1 * oscG c) = 4 * D.V 1 1 * c
        have hfrac : oscG c * (oscGDeriv c)⁻¹ = -8 * c := by
          rw [mul_inv_eq_iff_eq_mul₀ hGdc_ne]; linarith
        calc -(1 / 2 : ℝ) * (|oscGDeriv c|⁻¹ * D.U 1 1 * oscG c)
            = -(1 / 2) * D.V 1 1 * (D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * oscG c) := by
                have : D.V 1 1 * D.V 1 1 = 1 := by linear_combination hV11_sq
                calc -(1 / 2 : ℝ) * (|oscGDeriv c|⁻¹ * D.U 1 1 * oscG c)
                    = -(1 / 2) * (D.V 1 1 * D.V 1 1) * (|oscGDeriv c|⁻¹ * D.U 1 1 * oscG c) := by
                        rw [this, mul_one]
                  _ = -(1 / 2) * D.V 1 1 * (D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * oscG c) := by
                        ring
          _ = -(1 / 2) * D.V 1 1 * (oscG c * (oscGDeriv c)⁻¹) := by rw [hYU_11]; ring
          _ = -(1 / 2) * D.V 1 1 * (-8 * c) := by rw [hfrac]
          _ = 4 * D.V 1 1 * c := by ring
  have hstep2 : w4svStep thm1CounterF thm1CounterJ svd (1 / 2) zNeg = zPos := by
    have hD_neg : svd (thm1CounterJ zNeg.1) = D := by
      change svd (thm1CounterJ xNeg) = D; rw [hJ_eq]
    have hD_neg_valid : (svd (thm1CounterJ zNeg.1)).IsFullSVD (thm1CounterJ zNeg.1) := by
      rw [hD_neg, hJ_eq]; exact hD
    ext i
    · fin_cases i
      · simp [w4svStep_fst, w4svX_def, zPos, zNeg, xPos, xNeg, hD_neg, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV01]
      · simp only [w4svStep_fst, w4svX_def, zPos, zNeg, xPos, xNeg, PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_one, smul_eq_mul, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD_neg]
        change -c + 1 / 2 * (D.V 1 0 * 0 + D.V 1 1 * (4 * D.V 1 1 * c)) = c
        have halg : -c + 1 / 2 * (D.V 1 0 * 0 + D.V 1 1 * (4 * D.V 1 1 * c)) =
            -c + 2 * D.V 1 1 ^ 2 * c := by ring
        rw [halg, hV11_sq]; ring
    · fin_cases i
      · rw [w4svStep_half_snd, w4svY_eq_hatSigmaInv_mul_transpose hD_neg_valid, hD_neg]
        simp [hatSigmaInv_def, thm1CounterF, zPos, zNeg, xNeg, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hU10]
      · change (w4svStep thm1CounterF thm1CounterJ svd (1 / 2) zNeg).2 1 = -4 * D.V 1 1 * c
        rw [w4svStep_half_snd, w4svY_eq_hatSigmaInv_mul_transpose hD_neg_valid, hD_neg]
        have habs_ne : |oscGDeriv c| ≠ 0 := abs_ne_zero.mpr hGdc_ne
        simp only [hatSigmaInv_def, thm1CounterF, zNeg, xNeg, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          one_ne_zero, ↓reduceIte, zero_mul, mul_zero, zero_add, D, hs1_D, habs_ne, oscG_neg]
        change -(1 / 2 : ℝ) * (|oscGDeriv c|⁻¹ * D.U 1 1 * -oscG c) = -4 * D.V 1 1 * c
        have hfrac : oscG c * (oscGDeriv c)⁻¹ = -8 * c := by
          rw [mul_inv_eq_iff_eq_mul₀ hGdc_ne]; linarith
        calc -(1 / 2 : ℝ) * (|oscGDeriv c|⁻¹ * D.U 1 1 * -oscG c)
            = (1 / 2) * D.V 1 1 * (D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * oscG c) := by
                have : D.V 1 1 * D.V 1 1 = 1 := by linear_combination hV11_sq
                calc -(1 / 2 : ℝ) * (|oscGDeriv c|⁻¹ * D.U 1 1 * -oscG c)
                    = (1 / 2) * (D.V 1 1 * D.V 1 1) * (|oscGDeriv c|⁻¹ * D.U 1 1 * oscG c) := by
                        rw [this]; ring
                  _ = (1 / 2) * D.V 1 1 * (D.V 1 1 * (|oscGDeriv c|⁻¹ * D.U 1 1) * oscG c) := by
                        ring
          _ = (1 / 2) * D.V 1 1 * (oscG c * (oscGDeriv c)⁻¹) := by rw [hYU_11]; ring
          _ = (1 / 2) * D.V 1 1 * (-8 * c) := by rw [hfrac]
          _ = -4 * D.V 1 1 * c := by ring
  have horbit : ∀ n : ℕ,
      w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos n = zPos ∨
      w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos n = zNeg := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rcases ih with hk | hk
      · right; rw [w4svIter_succ, hk, hstep1]
      · left; rw [w4svIter_succ, hk, hstep2]
  have heven_iter : ∀ k : ℕ,
      w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos (2 * k) = zPos := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, w4svIter_succ, w4svIter_succ, ih, hstep1, hstep2]
  have hJ_pos_det : (thm1CounterJ xPos).det ≠ 0 := by
    have hJx : thm1CounterJ xPos = Matrix.diagonal ![1, oscGDeriv c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [thm1CounterJ, xPos]
    rw [hJx, hdet_c]
    exact hGdc_ne
  have hv_orth : inner ℝ (WithLp.toLp 2 (D.V.col 1)) (WithLp.toLp 2 (D.V.col 0)) = 0 := by
    have h := congrFun (congrFun hV_orth 1) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      one_ne_zero, ↓reduceIte] at h
    simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial]
    linarith
  have hv_self : inner ℝ (WithLp.toLp 2 (D.V.col 1)) (WithLp.toLp 2 (D.V.col 1)) = 1 := by
    have h := congrFun (congrFun hV_orth 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
      ↓reduceIte] at h
    simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial]
    linarith
  have hU11_ne : D.U 1 1 ≠ 0 := by
    intro h0; rw [h0] at hU11_sq; norm_num at hU11_sq
  have horbit_props : ∀ n : ℕ,
      let zn := w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos n
      let zn1 := w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos (n + 1)
      let Dn := svd (thm1CounterJ zn.1)
      let Dn1 := svd (thm1CounterJ zn1.1)
      (thm1CounterJ zn.1).det ≠ 0 ∧
      inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) (thm1CounterF zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 0)) +
        sigmaPlus (thm1CounterJ zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) (thm1CounterF zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 1)) ≠ 0 := by
    intro n
    dsimp only
    have hJ_n : thm1CounterJ (w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos n).1 =
        thm1CounterJ xPos := by
      rcases horbit n with hn | hn
      · rw [hn]
      · rw [hn]; exact hJ_eq
    have hJ_n1 : thm1CounterJ (w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos (n + 1)).1 =
        thm1CounterJ xPos := by
      rcases horbit (n + 1) with hn1 | hn1
      · rw [hn1]
      · rw [hn1]; exact hJ_eq
    have hD_n : svd (thm1CounterJ (w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos n).1) = D :=
      congrArg svd hJ_n
    have hD_n1 :
        svd (thm1CounterJ (w4svIter thm1CounterF thm1CounterJ svd (1 / 2) zPos (n + 1)).1) = D :=
      congrArg svd hJ_n1
    refine ⟨by rw [hJ_n]; exact hJ_pos_det, ?_⟩
    rw [hD_n, hD_n1, hJ_n, hsp_c, hv_orth, hv_self, mul_zero, zero_add, one_mul, mul_one]
    rcases horbit n with hn | hn
    · rw [hn]
      have hval : inner ℝ (WithLp.toLp 2 (D.U.col 1)) (thm1CounterF xPos) = oscG c * D.U 1 1 := by
        simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
          conj_trivial, thm1CounterF, xPos, Matrix.cons_val_zero, Matrix.cons_val_one, hU01,
          mul_zero, zero_add]
      rw [hval]
      exact mul_ne_zero hGc_pos.ne' hU11_ne
    · rw [hn]
      have hval : inner ℝ (WithLp.toLp 2 (D.U.col 1)) (thm1CounterF xNeg) =
          -(oscG c) * D.U 1 1 := by
        simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
          conj_trivial, thm1CounterF, xNeg, Matrix.cons_val_zero, Matrix.cons_val_one, hU01,
          oscG_neg, mul_zero, zero_add]
      rw [hval]
      exact mul_ne_zero (neg_ne_zero.mpr hGc_pos.ne') hU11_ne
  refine ⟨zPos, hzPos_norm1, hzPos_norm2, horbit_props, fun hlim ↦ ?_⟩
  have hnorm_lim := tendsto_zero_iff_norm_tendsto_zero.mp hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (c / 2) (by positivity)
  have hN_bound := hN (2 * N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heven_iter N] at hN_bound
  linarith

/-- Direct negation form of `thm1_singular_root_convergence_counterexample`: it is false that
every `C¹` two-dimensional system `F` with continuous Jacobian `J`, unique root `0`,
`0 < sigmaPlus (J x)` everywhere, and singular root `(J 0).det = 0` has local W4SV convergence
at `Δτ = 1 / 2` whenever nonsingular or non-aligned along the orbit. -/
theorem not_w4sv_singular_root_local_convergence :
    ¬ ∀ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      F 0 = 0 →
      (∀ x, F x = 0 → x = 0) →
      (∀ x, HasFDerivAt F (Matrix.toEuclideanLin (J x)).toContinuousLinearMap x) →
      Continuous J →
      (∀ x, 0 < sigmaPlus (J x)) →
      (J 0).det = 0 →
      ∀ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
        (∀ A, (svd A).IsFullSVD A) →
        ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖z₀.1‖ < δ → ‖z₀.2‖ < δ →
          (∀ n : ℕ,
            let zn := w4svIter F J svd (1 / 2) z₀ n
            let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
            let Dn := svd (J zn.1)
            let Dn1 := svd (J zn1.1)
            (J zn.1).det ≠ 0 ∧
            inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) (F zn.1) *
                inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 0)) +
              sigmaPlus (J zn.1) * inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) (F zn.1) *
                inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 1)) ≠ 0) →
          Tendsto (fun n : ℕ ↦ (w4svIter F J svd (1 / 2) z₀ n).1) atTop (𝓝 0) := by
  intro h
  obtain ⟨F, J, hF0, huniq, hFderiv, hJcont, hsp, hdet, hrest⟩ :=
    thm1_singular_root_convergence_counterexample
  obtain ⟨δ, hδ, hz₀⟩ :=
    h F J hF0 huniq hFderiv hJcont hsp hdet
      Matrix.canonicalFullSVD Matrix.isFullSVD_canonicalFullSVD
  obtain ⟨z₀, hz1, hz2, horb, hnot⟩ :=
    hrest Matrix.canonicalFullSVD Matrix.isFullSVD_canonicalFullSVD δ hδ
  exact hnot (hz₀ z₀ hz1 hz2 horb)

end Thm1Counterexample

end Papers.arxiv_2204_09941
