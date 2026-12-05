module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2202_11308.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_11308.GlobalFlows
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Explicit Riccati Solution and Exponential Orthogonalization for Non-Orthogonal Initial Data

Formalization of Remark 2.1 (`\eqref{eq:RED}`, `\eqref{eq:back}`) and Appendix Section 6.2.1
(`\eqref{eq:solution}`) of Jian-Guo Liu and Zibu Liu, *Convergence of Oja's online principal
component flow* (`arXiv:2202.11308`).

## Main declarations

- `riccatiGramSol`, `riccatiGramSol_def`, `riccatiGramSol_zero`, `riccatiGramSol_eq_inv_add`,
  `posDef_riccatiGramSol`, `isUnit_det_riccatiGramSol`, `rank_riccatiGramSol`,
  `riccatiGramSol_inv_eq`, `hasDerivAt_riccatiGramSol`: explicit solution formula
  `P(t) = exp(t A) P₀ (1 + (exp(2 t A) - 1) P₀)⁻¹ exp(t A)` for `\dot P = A P + P A - 2 P A P`,
  positive definiteness, full rank `n`, inverse formula, and differentiability for `t ≥ 0`.
- `riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField`: along any solution `Q` of
  `\dot Q = ojaField A (Q t)` on `[0, t]`, `Q(t) Q(t)ᵀ = riccatiGramSol A (Q₀ Q₀ᵀ) t`.
- `riccatiGramSol_trace_le`, `existsUnique_ojaField_on_Ici_of_isUnit`, `ojaFieldSol`,
  `ojaFieldSol_zero`, `hasDerivAt_ojaFieldSol`, `eqOn_Ici_ojaFieldSol`,
  `ojaFieldSol_mul_transpose`, `isUnit_det_ojaFieldSol`,
  `exists_pos_posSemidef_transpose_mul_self_sub`: uniform trace bound, global forward
  existence/uniqueness on `[0, ∞)` for invertible `Q₀`, and uniform lower bound `Q(t)ᵀ Q(t) ≥ α² I`.
- `hasDerivAt_norm_sq_one_sub_transpose_mul`, `norm_transpose_mul_self_sub_one_le_exp`,
  `tendsto_transpose_mul_self_sub_one_zero`, `tendsto_transpose_mul_self_sub_one_zero_diagonal`:
  Lyapunov identity `(d/dt) ‖I - Q(t)ᵀ Q(t)‖² = -4 tr((I - Q(t)ᵀ Q(t)) Q(t)ᵀ A Q(t) ...)` and
  exponential convergence `‖Q(t)ᵀ Q(t) - I‖ → 0` as `t → ∞`.

## Source correspondence

- Equation `\eqref{eq:RED}` and Remark 2.1 (`\eqref{eq:back}`, Section 2.1 lines 268–279):
  `riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField`, `ojaFieldSol`,
  `tendsto_transpose_mul_self_sub_one_zero`, `tendsto_transpose_mul_self_sub_one_zero_diagonal`.
- Appendix Section 6.2.1 (`\eqref{eq:solution}` and following steps, lines 1198–1221):
  `riccatiGramSol`, `riccatiGramSol_eq_inv_add`, `posDef_riccatiGramSol`,
  `isUnit_det_riccatiGramSol`, `rank_riccatiGramSol`, `riccatiGramSol_inv_eq`,
  `hasDerivAt_riccatiGramSol`, `riccatiGramSol_trace_le`,
  `existsUnique_ojaField_on_Ici_of_isUnit`, `exists_pos_posSemidef_transpose_mul_self_sub`,
  `hasDerivAt_norm_sq_one_sub_transpose_mul`, `norm_transpose_mul_self_sub_one_le_exp`.

## Formalization Notes

None (the intermediate display in Appendix 6.2.1 prints `e^{At} Uᵀ (L⁻¹ + M - Iₙ)⁻¹ U e^{At}`
with `M = U e^{2At} Uᵀ`, swapping `U` and `Uᵀ`; `riccatiGramSol_eq_inv_add` proves the exact
basis-free identity `exp(t A) (P₀⁻¹ + exp(2 t A) - 1)⁻¹ exp(t A)` directly).
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2202_11308

section SpectralAndExpHelpers

variable {n : ℕ}

private lemma unitary_mul_transpose_self {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) : U * Uᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_transpose_mul_self {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) : Uᵀ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hU

private lemma isUnit_of_mem_unitaryGroup {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) : IsUnit U :=
  ⟨⟨U, Uᵀ, unitary_mul_transpose_self hU, unitary_transpose_mul_self hU⟩, rfl⟩

private lemma spectral_eq_orthogonal_conj {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    hM.spectral_theorem

private lemma orthogonal_conj_smul_one {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (c : ℝ) :
    U * Matrix.diagonal (fun _ : Fin n ↦ c) * Uᵀ = c • 1 := by
  rw [show Matrix.diagonal (fun _ : Fin n ↦ c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) from by
      ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_transpose_self hU]

private lemma posSemidef_orthogonal_conj_diagonal_iff {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  have heq : U * Matrix.diagonal d * Uᵀ = U * Matrix.diagonal d * star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [heq, (isUnit_of_mem_unitaryGroup hU).posSemidef_star_right_conjugate_iff,
    Matrix.posSemidef_diagonal_iff]

private lemma exp_smul_eq_orthogonal_conj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (c : ℝ) :
    NormedSpace.exp (c • A) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ Real.exp (c * hA.eigenvalues i)) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hA.eigenvectorUnitary
  have hU := hA.eigenvectorUnitary.2
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv (unitary_mul_transpose_self hU)
  have hcA : c • A = U * Matrix.diagonal (fun i ↦ c * hA.eigenvalues i) * U⁻¹ := by
    conv_lhs => rw [spectral_eq_orthogonal_conj hA]
    rw [hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
  rw [hcA, Matrix.exp_conj U _ (isUnit_of_mem_unitaryGroup hU), Matrix.exp_diagonal, hU_inv]
  congr 3; ext i; simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma exp_two_smul_sub_one_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {t : ℝ} (ht : 0 ≤ t) : (NormedSpace.exp ((2 * t) • A) - 1).PosSemidef := by
  have hU := hA.1.eigenvectorUnitary.2
  have heq : NormedSpace.exp ((2 * t) • A) - 1 =
      (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ Real.exp (2 * t * hA.1.eigenvalues i) - 1) *
        (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [exp_smul_eq_orthogonal_conj hA.1 (2 * t), ← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ),
      ← orthogonal_conj_smul_one hU 1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [heq]
  exact (posSemidef_orthogonal_conj_diagonal_iff hU _).mpr fun i ↦
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by positivity) (hA.eigenvalues_pos i).le))

private lemma one_sub_exp_neg_two_smul_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {t : ℝ} (ht : 0 ≤ t) : (1 - NormedSpace.exp ((-2 * t) • A)).PosSemidef := by
  have hU := hA.1.eigenvectorUnitary.2
  have heq : 1 - NormedSpace.exp ((-2 * t) • A) =
      (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ 1 - Real.exp (-2 * t * hA.1.eigenvalues i)) *
        (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [exp_smul_eq_orthogonal_conj hA.1 (-2 * t), ← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ),
      ← orthogonal_conj_smul_one hU 1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [heq]
  exact (posSemidef_orthogonal_conj_diagonal_iff hU _).mpr fun i ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (hA.eigenvalues_pos i).le))

private lemma inv_eq_orthogonal_conj {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ = (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) *
      (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hM.1.eigenvectorUnitary
  have hU := hM.1.eigenvectorUnitary.2
  refine Matrix.inv_eq_right_inv ?_
  nth_rw 1 [spectral_eq_orthogonal_conj hM.1]
  have hdiag : Matrix.diagonal hM.1.eigenvalues *
      Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, (hM.eigenvalues_pos _).ne']
  calc U * Matrix.diagonal hM.1.eigenvalues * Uᵀ *
        (U * Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᵀ)
      = U * (Matrix.diagonal hM.1.eigenvalues * ((Uᵀ * U) *
          Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹))) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitary_transpose_mul_self hU, Matrix.one_mul, hdiag, Matrix.mul_one,
          unitary_mul_transpose_self hU]

private lemma posSemidef_sub_smul_one_of_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {c : ℝ} (hc : ∀ i, c ≤ hM.eigenvalues i) : (M - c • 1).PosSemidef := by
  have hU := hM.eigenvectorUnitary.2
  have heq : M - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ hM.eigenvalues i - c) *
        (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    conv_lhs => lhs; rw [spectral_eq_orthogonal_conj hM]
    rw [← orthogonal_conj_smul_one hU c, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.diagonal_sub]
  rw [heq]
  exact (posSemidef_orthogonal_conj_diagonal_iff hU _).mpr fun i ↦ sub_nonneg.mpr (hc i)

private lemma posSemidef_smul_one_sub_of_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {c : ℝ} (hc : ∀ i, hM.eigenvalues i ≤ c) : (c • 1 - M).PosSemidef := by
  have hU := hM.eigenvectorUnitary.2
  have heq : c • (1 : Matrix (Fin n) (Fin n) ℝ) - M =
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ c - hM.eigenvalues i) *
        (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    conv_lhs => rhs; rw [spectral_eq_orthogonal_conj hM]
    rw [← orthogonal_conj_smul_one hU c, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.diagonal_sub]
  rw [heq]
  exact (posSemidef_orthogonal_conj_diagonal_iff hU _).mpr fun i ↦ sub_nonneg.mpr (hc i)

private lemma posSemidef_sub_smul_one_inv_of_smul_one_sub {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (_hc : 0 < c) (h : (c • 1 - M).PosSemidef) :
    (M⁻¹ - c⁻¹ • 1).PosSemidef := by
  have hU := hM.1.eigenvectorUnitary.2
  have hsub : c • (1 : Matrix (Fin n) (Fin n) ℝ) - M =
      (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ c - hM.1.eigenvalues i) *
        (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    conv_lhs => rhs; rw [spectral_eq_orthogonal_conj hM.1]
    rw [← orthogonal_conj_smul_one hU c, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.diagonal_sub]
  rw [hsub, posSemidef_orthogonal_conj_diagonal_iff hU] at h
  have hinv_sub : M⁻¹ - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹ - c⁻¹) *
        (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [inv_eq_orthogonal_conj hM, ← orthogonal_conj_smul_one hU c⁻¹, ← Matrix.sub_mul,
      ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hinv_sub, posSemidef_orthogonal_conj_diagonal_iff hU]
  exact fun i ↦ sub_nonneg.mpr (inv_anti₀ (hM.eigenvalues_pos i) (sub_nonneg.mp (h i)))

private lemma posSemidef_smul_one_sub_of_inv_sub_smul_one {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) (h : (M⁻¹ - c • 1).PosSemidef) :
    (c⁻¹ • 1 - M).PosSemidef := by
  have hU := hM.1.eigenvectorUnitary.2
  have hinv_sub : M⁻¹ - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹ - c) *
        (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [inv_eq_orthogonal_conj hM, ← orthogonal_conj_smul_one hU c, ← Matrix.sub_mul,
      ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hinv_sub, posSemidef_orthogonal_conj_diagonal_iff hU] at h
  refine posSemidef_smul_one_sub_of_le hM.1 fun i ↦ ?_
  simpa using inv_anti₀ hc (sub_nonneg.mp (h i))

private lemma posSemidef_trace_add_one_mul_one {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ((1 + M.trace) • 1 - M).PosSemidef := by
  refine posSemidef_smul_one_sub_of_le hM.1 fun i ↦ ?_
  have htr : M.trace = ∑ j : Fin n, hM.1.eigenvalues j := by
    simpa using hM.1.trace_eq_sum_eigenvalues
  have hle : hM.1.eigenvalues i ≤ M.trace :=
    htr ▸ Finset.single_le_sum (fun j _ ↦ (hM.eigenvalues_pos j).le) (Finset.mem_univ i)
  linarith

private lemma exp_smul_add_smul (A : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    NormedSpace.exp (a • A) * NormedSpace.exp (b • A) = NormedSpace.exp ((a + b) • A) := by
  rw [← Matrix.exp_add_of_commute (a • A) (b • A)
    ((Commute.refl A).smul_left a |>.smul_right b), ← add_smul]

private lemma exp_smul_comm_self (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
  (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).unique (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

private lemma transpose_exp_smul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (c : ℝ) :
    (NormedSpace.exp (c • A))ᵀ = NormedSpace.exp (c • A) :=
  ((Matrix.isHermitian_iff_isSymm.mp hA.1).smul c).exp.eq

private lemma hasDerivAt_matrix_of_frob {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_matrix_iff]
  intro r c
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp hf hε] with h hh
  have hle : ‖f h r c - f t r c - (h - t) • f' r c‖ ≤ ‖f h - f t - (h - t) • f'‖ := by
    simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      Matrix.norm_apply_le_frobenius_norm (f h - f t - (h - t) • f') r c
  exact hle.trans hh

private lemma hasDerivAt_exp_smul_right (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  have hf := hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  rw [hasDerivAt_matrix_iff]
  intro r c
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp hf hε] with h hh
  have hle : ‖NormedSpace.exp (h • A) r c - NormedSpace.exp (t • A) r c -
      (h - t) • (NormedSpace.exp (t • A) * A) r c‖ ≤
      ‖NormedSpace.exp (h • A) - NormedSpace.exp (t • A) -
        (h - t) • (NormedSpace.exp (t • A) * A)‖ := by
    simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      Matrix.norm_apply_le_frobenius_norm
        (NormedSpace.exp (h • A) - NormedSpace.exp (t • A) -
          (h - t) • (NormedSpace.exp (t • A) * A)) r c
  exact hle.trans hh

private lemma hasDerivAt_exp_smul_left (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  simpa only [exp_smul_comm_self A t] using hasDerivAt_exp_smul_right A t

private lemma hasDerivAt_matrix_const_add {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} (C : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ C + f s) f' t := by
  rw [hasDerivAt_matrix_iff] at hf ⊢; intro r c; exact (hf r c).const_add (C r c)

private lemma hasDerivAt_matrix_sub_const {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} (C : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s - C) f' t := by
  rw [hasDerivAt_matrix_iff] at hf ⊢; intro r c; exact (hf r c).sub_const (C r c)

end SpectralAndExpHelpers

section ExplicitRiccatiSolution

variable {n : ℕ}

/-- Explicit solution formula for the matrix Riccati differential equation `\dot P = A P + P A -
2 P A P` (`\eqref{eq:solution}`, Appendix Section 6.2.1):
`P(t) = exp(t A) P₀ (1 + (exp(2 t A) - 1) P₀)⁻¹ exp(t A)`. -/
def riccatiGramSol (A P₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A) * P₀ * (1 + (NormedSpace.exp ((2 * t) • A) - 1) * P₀)⁻¹ *
    NormedSpace.exp (t • A)

theorem riccatiGramSol_def (A P₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    riccatiGramSol A P₀ t = NormedSpace.exp (t • A) * P₀ *
      (1 + (NormedSpace.exp ((2 * t) • A) - 1) * P₀)⁻¹ * NormedSpace.exp (t • A) := by rfl

/-- At `t = 0`, `riccatiGramSol A P₀ 0 = P₀`. -/
@[simp]
theorem riccatiGramSol_zero (A P₀ : Matrix (Fin n) (Fin n) ℝ) : riccatiGramSol A P₀ 0 = P₀ := by
  rw [riccatiGramSol_def, zero_smul, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    Matrix.one_mul, sub_self, Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one]

private lemma posDef_inv_add_exp_sub_one {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (P₀⁻¹ + NormedSpace.exp ((2 * t) • A) - 1).PosDef := by
  rw [add_sub_assoc]
  exact hP₀.inv.add_posSemidef (exp_two_smul_sub_one_posSemidef hA ht)

private lemma riccatiGramSol_eq_inv_add_of_isUnit {A P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀ : P₀.PosDef) {t : ℝ} (hK : IsUnit (P₀⁻¹ + NormedSpace.exp ((2 * t) • A) - 1)) :
    riccatiGramSol A P₀ t = NormedSpace.exp (t • A) *
      (P₀⁻¹ + NormedSpace.exp ((2 * t) • A) - 1)⁻¹ * NormedSpace.exp (t • A) := by
  let K : Matrix (Fin n) (Fin n) ℝ := P₀⁻¹ + NormedSpace.exp ((2 * t) • A) - 1
  have hP₀u : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit
  have hKu : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKP₀ : K * P₀ = 1 + (NormedSpace.exp ((2 * t) • A) - 1) * P₀ := by
    rw [show K = P₀⁻¹ + (NormedSpace.exp ((2 * t) • A) - 1) from add_sub_assoc _ _ _,
      Matrix.add_mul, Matrix.nonsing_inv_mul P₀ hP₀u]
  have hinv : P₀ * (1 + (NormedSpace.exp ((2 * t) • A) - 1) * P₀)⁻¹ = K⁻¹ := by
    rw [← hKP₀]
    have hmul : (K * P₀) * (P₀⁻¹ * K⁻¹) = 1 := by
      calc (K * P₀) * (P₀⁻¹ * K⁻¹) = K * (P₀ * P₀⁻¹) * K⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.mul_nonsing_inv P₀ hP₀u, Matrix.mul_one, Matrix.mul_nonsing_inv K hKu]
    rw [Matrix.inv_eq_right_inv hmul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P₀ hP₀u,
      Matrix.one_mul]
  rw [riccatiGramSol_def, Matrix.mul_assoc (NormedSpace.exp (t • A)) P₀, hinv]

/-- Symmetric inverse-sum reformulation of `\eqref{eq:solution}` for `A.PosDef`, `P₀.PosDef`,
and `t ≥ 0`: `riccatiGramSol A P₀ t = exp(t A) (P₀⁻¹ + exp(2 t A) - 1)⁻¹ exp(t A)`. -/
theorem riccatiGramSol_eq_inv_add {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    riccatiGramSol A P₀ t = NormedSpace.exp (t • A) *
      (P₀⁻¹ + NormedSpace.exp ((2 * t) • A) - 1)⁻¹ * NormedSpace.exp (t • A) :=
  riccatiGramSol_eq_inv_add_of_isUnit hP₀ (posDef_inv_add_exp_sub_one hA hP₀ ht).isUnit

/-- For `A.PosDef`, `P₀.PosDef`, and `t ≥ 0`, `riccatiGramSol A P₀ t` is positive definite. -/
theorem posDef_riccatiGramSol {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) : (riccatiGramSol A P₀ t).PosDef := by
  rw [riccatiGramSol_eq_inv_add hA hP₀ ht]
  have hEstar : star (NormedSpace.exp (t • A)) = NormedSpace.exp (t • A) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_exp_smul hA t]
  simpa only [hEstar] using
    (Matrix.isUnit_exp (t • A)).posDef_star_right_conjugate_iff.mpr
      (posDef_inv_add_exp_sub_one hA hP₀ ht).inv

/-- For `A.PosDef`, `P₀.PosDef`, and `t ≥ 0`, `(riccatiGramSol A P₀ t).det` is a unit. -/
theorem isUnit_det_riccatiGramSol {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) : IsUnit (riccatiGramSol A P₀ t).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_riccatiGramSol hA hP₀ ht).isUnit

/-- For `A.PosDef`, `P₀.PosDef`, and `t ≥ 0`, `riccatiGramSol A P₀ t` has full rank `n`. -/
theorem rank_riccatiGramSol {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) : (riccatiGramSol A P₀ t).rank = n :=
  (Matrix.rank_of_isUnit _ (posDef_riccatiGramSol hA hP₀ ht).isUnit).trans (Fintype.card_fin n)

/-- Explicit inverse formula for `riccatiGramSol A P₀ t` (`t ≥ 0`):
`(riccatiGramSol A P₀ t)⁻¹ = 1 + exp(-t A) (P₀⁻¹ - 1) exp(-t A)`. -/
theorem riccatiGramSol_inv_eq {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (riccatiGramSol A P₀ t)⁻¹ =
      1 + NormedSpace.exp (-t • A) * (P₀⁻¹ - 1) * NormedSpace.exp (-t • A) := by
  rw [riccatiGramSol_eq_inv_add hA hP₀ ht]
  let K := P₀⁻¹ + NormedSpace.exp ((2 * t) • A) - 1
  have hKu : IsUnit K.det :=
    (Matrix.isUnit_iff_isUnit_det K).mp (posDef_inv_add_exp_sub_one hA hP₀ ht).isUnit
  have hexp1 : NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := by
    rw [exp_smul_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hexp2 : NormedSpace.exp (-t • A) * NormedSpace.exp ((2 * t) • A) *
      NormedSpace.exp (-t • A) = 1 := by
    rw [exp_smul_add_smul, exp_smul_add_smul, show -t + 2 * t + -t = 0 from by ring, zero_smul,
      NormedSpace.exp_zero]
  have hright : (NormedSpace.exp (t • A) * K⁻¹ * NormedSpace.exp (t • A)) *
      (NormedSpace.exp (-t • A) * K * NormedSpace.exp (-t • A)) = 1 := by
    calc (NormedSpace.exp (t • A) * K⁻¹ * NormedSpace.exp (t • A)) *
          (NormedSpace.exp (-t • A) * K * NormedSpace.exp (-t • A))
        = NormedSpace.exp (t • A) * (K⁻¹ * ((NormedSpace.exp (t • A) *
            NormedSpace.exp (-t • A)) * K)) * NormedSpace.exp (-t • A) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hexp1, Matrix.one_mul, Matrix.nonsing_inv_mul K hKu, Matrix.mul_one, hexp1]
  rw [Matrix.inv_eq_right_inv hright, show K = (P₀⁻¹ - 1) + NormedSpace.exp ((2 * t) • A) from by
    dsimp only [K]; abel, Matrix.mul_add, Matrix.add_mul, hexp2, add_comm]

/-- `riccatiGramSol A P₀` solves the matrix Riccati ODE `\dot P = A P + P A - 2 P A P`
(`\eqref{eq:RED}`) on `[0, ∞)` (two-sided `HasDerivAt` at every `t ≥ 0`). -/
theorem hasDerivAt_riccatiGramSol {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (riccatiGramSol A P₀)
      (A * riccatiGramSol A P₀ t + riccatiGramSol A P₀ t * A -
        (2 : ℝ) • (riccatiGramSol A P₀ t * A * riccatiGramSol A P₀ t)) t := by
  let K : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ P₀⁻¹ + NormedSpace.exp ((2 * s) • A) - 1
  have hKt_posDef : (K t).PosDef := posDef_inv_add_exp_sub_one hA hP₀ ht
  have hK_cont : Continuous K :=
    (continuous_const.add (NormedSpace.exp_continuous.comp
      ((continuous_const.mul continuous_id).smul continuous_const))).sub continuous_const
  have hev : riccatiGramSol A P₀ =ᶠ[𝓝 t]
      fun s ↦ NormedSpace.exp (s • A) * (K s)⁻¹ * NormedSpace.exp (s • A) :=
    (hK_cont.matrix_det.continuousAt.eventually_ne hKt_posDef.det_pos.ne').mono fun s hs ↦
      riccatiGramSol_eq_inv_add_of_isUnit hP₀ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hs))
  have hE1 := hasDerivAt_exp_smul_left A t
  have hE2 := hasDerivAt_exp_smul_right A t
  have hE2t_frob : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (fun s ↦ NormedSpace.exp ((2 * s) • A))
      ((2 : ℝ) • (NormedSpace.exp (t • A) * A * NormedSpace.exp (t • A))) t := by
    have hfun : (fun s : ℝ ↦ NormedSpace.exp ((2 * s) • A)) =
        fun s ↦ NormedSpace.exp (s • ((2 : ℝ) • A)) := by
      funext s; rw [smul_smul, mul_comm s 2]
    rw [hfun]
    refine (hasDerivAt_exp_smul_const ((2 : ℝ) • A) t).congr_deriv ?_
    rw [smul_smul, mul_comm t 2, Matrix.mul_smul, two_mul t, add_smul,
      NormedSpace.exp_add_of_commute (Commute.refl (t • A))]
    conv_lhs =>
      rw [Matrix.mul_assoc,
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).unique
          (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t),
        ← Matrix.mul_assoc]
    rfl
  have hK_deriv_frob := (hE2t_frob.const_add P₀⁻¹).sub_const 1
  obtain ⟨u, hu⟩ := hKt_posDef.isUnit
  have hu_inv : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (K t)⁻¹ := by rw [Matrix.coe_units_inv, hu]
  have hRingInv : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup Matrix.frobeniusNormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (fun s ↦ Ring.inverse (K s))
      (-(K t)⁻¹ * ((2 : ℝ) • (NormedSpace.exp (t • A) * A * NormedSpace.exp (t • A))) *
        (K t)⁻¹) t := by
    have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at hf
    refine (hf.comp_hasDerivAt t hK_deriv_frob).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hu_inv, Matrix.neg_mul]
  have hKinv_deriv : HasDerivAt (fun s ↦ (K s)⁻¹)
      ((-2 : ℝ) • ((K t)⁻¹ * NormedSpace.exp (t • A) * A * NormedSpace.exp (t • A) * (K t)⁻¹))
      t := by
    have hf := hasDerivAt_matrix_of_frob hRingInv
    simpa only [Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul,
      smul_neg, neg_smul, Matrix.mul_assoc] using hf
  have hfull := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hE1 hKinv_deriv) hE2
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [riccatiGramSol_eq_inv_add hA hP₀ ht]
  simp only [K, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, neg_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  abel

end ExplicitRiccatiSolution

section RiccatiRepresentation

variable {n : ℕ}

/-- Along any solution `Q` of `\dot Q = ojaField A (Q t)` on `[0, t]` with symmetric `A`,
the Gram matrix `Q(t) Q(t)ᵀ` is given explicitly by `riccatiGramSol A (Q₀ Q₀ᵀ) t`. -/
theorem riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h0 : Q 0 = Q₀) {t : ℝ} (ht : 0 ≤ t)
    (hQ : ∀ s ∈ Set.Icc 0 t, HasDerivAt Q (ojaField A (Q s)) s) :
    Q t * (Q t)ᵀ = riccatiGramSol A (Q₀ * Q₀ᵀ) t := by
  let P₀ : Matrix (Fin n) (Fin n) ℝ := Q₀ * Q₀ᵀ
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ Q s * (Q s)ᵀ
  let Ep : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp (s • A)
  let Em : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp (-s • A)
  let W : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ Em s * P s * Em s
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ 1 + (NormedSpace.exp ((2 * s) • A) - 1) * P₀
  let D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ W s * M s - P₀
  have hE1 (s : ℝ) : Ep s * Em s = 1 := by
    dsimp only [Ep, Em]
    rw [exp_smul_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hE2 (s : ℝ) : Em s * Ep s = 1 := by
    dsimp only [Ep, Em]
    rw [exp_smul_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hE_neg_deriv_r (s : ℝ) : HasDerivAt Em (-(Em s * A)) s := by
    have hfun : Em = fun u ↦ NormedSpace.exp (u • (-A)) := by
      funext u; simp [Em, smul_neg, neg_smul]
    rw [hfun]
    simpa only [Matrix.mul_neg, smul_neg, neg_smul] using hasDerivAt_exp_smul_right (-A) s
  have hE_neg_deriv_l (s : ℝ) : HasDerivAt Em (-(A * Em s)) s := by
    have h := hE_neg_deriv_r s
    rwa [show Em s * A = A * Em s from exp_smul_comm_self A (-s)] at h
  have hQ_cont : ContinuousOn Q (Set.Icc 0 t) :=
    fun s hs ↦ (hQ s hs).continuousAt.continuousWithinAt
  have hP_cont : ContinuousOn P (Set.Icc 0 t) :=
    hQ_cont.mul (continuous_matrixTranspose.comp_continuousOn hQ_cont)
  have hE_cont : Continuous Em :=
    NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  have hE2_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((2 * s) • A)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.mul continuous_id).smul continuous_const)
  have hW_cont : ContinuousOn W (Set.Icc 0 t) :=
    (hE_cont.continuousOn.mul hP_cont).mul hE_cont.continuousOn
  have hM_cont : Continuous M :=
    continuous_const.add ((hE2_cont.sub continuous_const).mul continuous_const)
  have hD_cont : ContinuousOn D (Set.Icc 0 t) :=
    (hW_cont.mul hM_cont.continuousOn).sub continuousOn_const
  have hD_zero : D 0 = 0 := by simp [D, W, M, P, Em, h0, P₀]
  have hD_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt D ((-2 : ℝ) • (W s * A * NormedSpace.exp ((2 * s) • A) * D s))
        (Set.Ici s) s := fun s hs ↦ by
    have hP_d := riccatiGram_hasDerivAt_of_ojaField hA (hQ s (Set.Ico_subset_Icc_self hs))
    have hW_d : HasDerivAt W ((-2 : ℝ) • (W s * A * NormedSpace.exp ((2 * s) • A) * W s)) s := by
      refine (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hE_neg_deriv_r s) hP_d)
        (hE_neg_deriv_l s)).congr_deriv ?_
      have hcomm : W s * A * NormedSpace.exp ((2 * s) • A) * W s = Em s * P s * A * P s * Em s := by
        have h2s : NormedSpace.exp ((2 * s) • A) = Ep s * Ep s := by
          dsimp only [Ep]; rw [exp_smul_add_smul, ← two_mul]
        calc W s * A * NormedSpace.exp ((2 * s) • A) * W s
            = Em s * P s * (Em s * (A * Ep s)) * (Ep s * Em s) * P s * Em s := by
              rw [h2s]; dsimp only [W]; simp only [Matrix.mul_assoc]
          _ = Em s * P s * (Em s * Ep s * A) * 1 * P s * Em s := by
              rw [hE1 s, ← exp_smul_comm_self A s]
              dsimp only [Ep]; simp only [Matrix.mul_assoc]
          _ = Em s * P s * A * P s * Em s := by rw [hE2 s, Matrix.one_mul, Matrix.mul_one]
      rw [hcomm]
      simp only [P, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.sub_mul, neg_smul, two_smul, Matrix.mul_assoc]
      abel
    have hM_d : HasDerivAt M ((2 : ℝ) • (A * NormedSpace.exp ((2 * s) • A) * P₀)) s := by
      have hfun : (fun u : ℝ ↦ NormedSpace.exp ((2 * u) • A)) =
          fun u ↦ NormedSpace.exp (u • ((2 : ℝ) • A)) := by
        funext u; rw [smul_smul, mul_comm u 2]
      have hexp2 : HasDerivAt (fun u ↦ NormedSpace.exp ((2 * u) • A))
          ((2 : ℝ) • (A * NormedSpace.exp ((2 * s) • A))) s := by
        rw [hfun]
        refine (hasDerivAt_exp_smul_left ((2 : ℝ) • A) s).congr_deriv ?_
        rw [smul_smul, mul_comm s 2, Matrix.smul_mul]
      exact (hasDerivAt_matrix_const_add 1 (hasDerivAt_matrix_mul
        (hasDerivAt_matrix_sub_const 1 hexp2) (hasDerivAt_const s P₀))).congr_deriv (by
          simp only [Matrix.mul_zero, add_zero, Matrix.smul_mul])
    refine (hasDerivAt_matrix_sub_const P₀ (hasDerivAt_matrix_mul hW_d hM_d)).hasDerivWithinAt
      |>.congr_deriv ?_
    simp only [D, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, neg_smul,
      two_smul, Matrix.mul_assoc]
    abel
  have hcoef_cont : ContinuousOn (fun s ↦ 2 * ‖W s * A * NormedSpace.exp ((2 * s) • A)‖)
      (Set.Icc 0 t) :=
    continuousOn_const.mul ((hW_cont.mul continuousOn_const).mul hE2_cont.continuousOn).norm
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoef_cont
  have hD_bound : ∀ s ∈ Set.Ico 0 t,
      ‖(-2 : ℝ) • (W s * A * NormedSpace.exp ((2 * s) • A) * D s)‖ ≤ K * ‖D s‖ := fun s hs ↦ by
    let B : Matrix (Fin n) (Fin n) ℝ := W s * A * NormedSpace.exp ((2 * s) • A)
    have hKs : 2 * ‖B‖ ≤ K := by
      have := hK s (Set.Ico_subset_Icc_self hs); rwa [Real.norm_of_nonneg (by positivity)] at this
    have hmul : ‖B * D s‖ ≤ ‖B‖ * ‖D s‖ := Matrix.frobenius_norm_mul B (D s)
    calc ‖(-2 : ℝ) • (B * D s)‖
        = 2 * ‖B * D s‖ := by rw [norm_smul, Real.norm_of_nonpos (by norm_num)]; ring
      _ ≤ (2 * ‖B‖) * ‖D s‖ := by linarith [hmul]
      _ ≤ K * ‖D s‖ := mul_le_mul_of_nonneg_right hKs (norm_nonneg _)
  have hWM : W t * M t = P₀ :=
    sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hD_cont hD_deriv hD_zero hD_bound t ⟨ht, le_refl t⟩)
  have hMinj : Function.Injective (M t).mulVec := fun v₁ v₂ hv ↦ by
    have hv' : M t *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    have hP₀v : P₀ *ᵥ (v₁ - v₂) = 0 := by
      rw [← hWM, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
    have hMv : M t *ᵥ (v₁ - v₂) =
        (v₁ - v₂) + (NormedSpace.exp ((2 * t) • A) - 1) *ᵥ (P₀ *ᵥ (v₁ - v₂)) := by
      dsimp only [M]; rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hP₀v, Matrix.mulVec_zero, add_zero] at hMv
    exact sub_eq_zero.mp (hMv.symm.trans hv')
  have hMu : IsUnit (M t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hMinj)
  have hWt : W t = P₀ * (M t)⁻¹ := by
    calc W t = W t * (M t * (M t)⁻¹) := by rw [Matrix.mul_nonsing_inv (M t) hMu, Matrix.mul_one]
      _ = (W t * M t) * (M t)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P₀ * (M t)⁻¹ := by rw [hWM]
  calc Q t * (Q t)ᵀ = (Ep t * Em t) * P t * (Em t * Ep t) := by rw [hE1 t, hE2 t]; simp [P]
    _ = Ep t * W t * Ep t := by dsimp only [W]; simp only [Matrix.mul_assoc]
    _ = riccatiGramSol A (Q₀ * Q₀ᵀ) t := by
      rw [hWt, riccatiGramSol_def]; dsimp only [Ep, M, P₀]; simp only [Matrix.mul_assoc]

end RiccatiRepresentation

section GlobalForwardExistence

variable {n : ℕ}

/-- Uniform trace upper bound for `riccatiGramSol A P₀ t` (`t ≥ 0`):
`(riccatiGramSol A P₀ t).trace ≤ n * (1 + P₀.trace)`. -/
theorem riccatiGramSol_trace_le {A P₀ : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hP₀ : P₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (riccatiGramSol A P₀ t).trace ≤ (n : ℝ) * (1 + P₀.trace) := by
  let M₀ : ℝ := 1 + P₀.trace
  have hP₀tr : 0 ≤ P₀.trace := hP₀.posSemidef.trace_nonneg
  have hM₀_ge : 1 ≤ M₀ := by dsimp only [M₀]; linarith
  have hM₀_pos : 0 < M₀ := by positivity
  have hP₀inv : (P₀⁻¹ - M₀⁻¹ • 1).PosSemidef :=
    posSemidef_sub_smul_one_inv_of_smul_one_sub hP₀ hM₀_pos (posSemidef_trace_add_one_mul_one hP₀)
  have hconj : (NormedSpace.exp (-t • A) * (P₀⁻¹ - M₀⁻¹ • 1) *
      NormedSpace.exp (-t • A)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_exp_smul hA (-t)] using
      hP₀inv.conjTranspose_mul_mul_same (NormedSpace.exp (-t • A))
  have htail : ((1 - M₀⁻¹) • (1 - NormedSpace.exp ((-2 * t) • A))).PosSemidef :=
    (one_sub_exp_neg_two_smul_posSemidef hA ht).smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM₀_ge))
  have hPt_inv : ((riccatiGramSol A P₀ t)⁻¹ - M₀⁻¹ • 1).PosSemidef := by
    have heq : (riccatiGramSol A P₀ t)⁻¹ - M₀⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (-t • A) * (P₀⁻¹ - M₀⁻¹ • 1) * NormedSpace.exp (-t • A) +
          (1 - M₀⁻¹) • (1 - NormedSpace.exp ((-2 * t) • A)) := by
      rw [riccatiGramSol_inv_eq hA hP₀ ht]
      have h2t : NormedSpace.exp (-t • A) * NormedSpace.exp (-t • A) =
          NormedSpace.exp ((-2 * t) • A) := by
        rw [exp_smul_add_smul, show -t + -t = -2 * t from by ring]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        smul_sub, sub_smul, one_smul, h2t]
      abel
    rw [heq]; exact hconj.add htail
  have hPt_ub : (M₀ • (1 : Matrix (Fin n) (Fin n) ℝ) - riccatiGramSol A P₀ t).PosSemidef := by
    simpa only [inv_inv] using
      posSemidef_smul_one_sub_of_inv_sub_smul_one (posDef_riccatiGramSol hA hP₀ ht)
        (inv_pos.mpr hM₀_pos) hPt_inv
  have htr : 0 ≤ (M₀ • (1 : Matrix (Fin n) (Fin n) ℝ) - riccatiGramSol A P₀ t).trace :=
    hPt_ub.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm M₀ (n : ℝ)] at htr
  linarith

private lemma posDef_mul_transpose_of_isUnit_det {Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : IsUnit Q₀.det) : (Q₀ * Q₀ᵀ).PosDef := by
  have hQ₀u : IsUnit Q₀ := (Matrix.isUnit_iff_isUnit_det Q₀).mpr hQ₀
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self Q₀ (Matrix.vecMul_injective_iff_isUnit.mpr hQ₀u)

private def ojaSkewCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.of fun r c ↦
        if c < r then M r c else if r < c then -M r c else 0
      map_add' := fun M N ↦ by
        ext r c; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
      map_smul' := fun a M ↦ by
        ext r c; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

private lemma contDiff_ojaField (A : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (ojaField A) := by
  have hfun : ojaField A = fun Q ↦ A * Q - Q * matrixTransposeCLM Q * A * Q +
      Q * ojaSkewCLM n (matrixTransposeCLM Q * A * Q) := by
    funext Q
    have hsk : ojaSkew A Q = ojaSkewCLM n (Qᵀ * A * Q) := by
      ext r c; simp [ojaSkew_apply, ojaSkewCLM]
    simp [ojaField_def, hsk]
  rw [hfun]
  have hT : ContDiff ℝ 1 (matrixTransposeCLM (n := n)) := matrixTransposeCLM.contDiff
  exact ((contDiff_const.mul contDiff_id).sub
    (((contDiff_id.mul hT).mul contDiff_const).mul contDiff_id)).add
    (contDiff_id.mul ((ojaSkewCLM n).contDiff.comp ((hT.mul contDiff_const).mul contDiff_id)))

private def ojaBoundRadius (n : ℕ) (Q₀ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) * (1 + (Q₀ * Q₀ᵀ).trace)) + 1

private lemma frobenius_norm_sq_eq_mul_transpose_trace (Q : Matrix (Fin n) (Fin n) ℝ) :
    ‖Q‖ ^ 2 = (Q * Qᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]

private lemma norm_lt_ojaBoundRadius {Q₀ : Matrix (Fin n) (Fin n) ℝ} :
    ‖Q₀‖ < ojaBoundRadius n Q₀ := by
  dsimp only [ojaBoundRadius]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim Q₀ 0]
  · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have htr : 0 ≤ (Q₀ * Q₀ᵀ).trace := (posSemidef_self_mul_conjTranspose Q₀).trace_nonneg
    have hsq : ‖Q₀‖ ^ 2 ≤ (n : ℝ) * (1 + (Q₀ * Q₀ᵀ).trace) := by
      rw [frobenius_norm_sq_eq_mul_transpose_trace]; nlinarith
    linarith [Real.le_sqrt_of_sq_le hsq]

private def radialCutoff (R : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if ‖Q‖ ≤ R then Q else (R / ‖Q‖) • Q

private lemma radialCutoff_mem_closedBall {R : ℝ} (hR : 0 ≤ R) (Q : Matrix (Fin n) (Fin n) ℝ) :
    radialCutoff R Q ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h : ‖Q‖ ≤ R
  · simp [radialCutoff, h]
  · have hp : 0 < ‖Q‖ := hR.trans_lt (lt_of_not_ge h)
    rw [radialCutoff, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_nonneg hR, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']

private lemma inner_sub_radialCutoff_nonpos {R : ℝ} (hR : 0 ≤ R) {Q Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R) :
    ⟪Q - radialCutoff R Q, Z - radialCutoff R Q⟫_ℝ ≤ 0 := by
  by_cases h : ‖Q‖ ≤ R
  · simp [radialCutoff, h]
  · have hlt := lt_of_not_ge h; have hp := hR.trans_lt hlt
    have hZn : ‖Z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hZ
    rw [show Q - radialCutoff R Q = (1 - R / ‖Q‖) • Q by simp [radialCutoff, h, sub_smul],
      show Z - radialCutoff R Q = Z - (R / ‖Q‖) • Q by simp [radialCutoff, h],
      Matrix.frobenius_inner_smul_left, conj_trivial]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hp).mpr hlt.le)) ?_
    rw [inner_sub_right]
    nth_rw 2 [real_inner_comm]
    rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      show (R / ‖Q‖) * ‖Q‖ ^ 2 = R * ‖Q‖ by field_simp [hp.ne']]
    linarith [(real_inner_le_norm Q Z).trans (mul_le_mul_of_nonneg_left hZn (norm_nonneg Q))]

private lemma lipschitzWith_one_radialCutoff {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialCutoff (n := n) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set px := radialCutoff R x; set py := radialCutoff R y
  have h1 := inner_sub_radialCutoff_nonpos hR (radialCutoff_mem_closedBall hR y) (Q := x)
  have h2 := inner_sub_radialCutoff_nonpos hR (radialCutoff_mem_closedBall hR x) (Q := y)
  have heq : ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ =
      ⟪px - py, px - py⟫_ℝ - ⟪x - y, px - py⟫_ℝ := by
    rw [show py - px = -(px - py) by abel, inner_neg_right, ← inner_neg_left, ← inner_add_left,
      show -(x - px) + (y - py) = (px - py) - (x - y) by abel, inner_sub_left]
  have hsum : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (by linarith : ⟪px - py, px - py⟫_ℝ ≤ _).trans (real_inner_le_norm _ _)
  rcases eq_or_ne ‖px - py‖ 0 with h0 | h0
  · simp [h0]
  · nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)]

private def ojaCutoffField (A Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
  fun Q ↦ ojaField A (radialCutoff (ojaBoundRadius n Q₀) Q)

private lemma lipschitzWith_ojaCutoffField (A Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (ojaCutoffField A Q₀) := by
  let R := ojaBoundRadius n Q₀
  have hR : 0 ≤ R := by dsimp only [R, ojaBoundRadius]; positivity
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall_of_contDiff (contDiff_ojaField A) 0 R
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1 := hK.dist_le_mul _ (radialCutoff_mem_closedBall hR x) _
    (radialCutoff_mem_closedBall hR y)
  have h2 := (lipschitzWith_one_radialCutoff (n := n) hR).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

/-- Canonical global forward solution of `\dot Q = ojaField A (Q t)` on `[0, ∞)` for `A.PosDef`
and invertible `Q₀`, constructed via radial cutoff and `ODE.globalSolution`. -/
def ojaFieldSol (A : Matrix (Fin n) (Fin n) ℝ) (_hA : A.PosDef)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (_hQ₀ : IsUnit Q₀.det) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  ODE.globalSolution (ojaCutoffField A Q₀) (lipschitzWith_ojaCutoffField A Q₀).choose_spec Q₀

/-- At `t = 0`, `ojaFieldSol A hA Q₀ hQ₀ 0 = Q₀`. -/
@[simp]
theorem ojaFieldSol_zero (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    ojaFieldSol A hA Q₀ hQ₀ 0 = Q₀ :=
  ODE.globalSolution_zero _ _ Q₀

private lemma ojaFieldSol_norm_lt_radius (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) {t : ℝ} (ht : 0 ≤ t) :
    ‖ojaFieldSol A hA Q₀ hQ₀ t‖ < ojaBoundRadius n Q₀ := by
  let Q := ojaFieldSol A hA Q₀ hQ₀
  let R := ojaBoundRadius n Q₀
  by_contra hnot
  have hR_le : R ≤ ‖Q t‖ := not_lt.mp hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | R ≤ ‖Q s‖}
  have hQ_cont : Continuous Q := ODE.continuous_globalSolution_apply _ _ Q₀
  let tstar := sInf S
  have htstar_mem : tstar ∈ S :=
    (isClosed_Icc.inter (isClosed_le continuous_const hQ_cont.norm)).csInf_mem
      ⟨t, ⟨⟨ht, le_rfl⟩, hR_le⟩⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hQ0_lt : ‖Q 0‖ < R := by simpa [Q, ojaFieldSol_zero] using norm_lt_ojaBoundRadius (Q₀ := Q₀)
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by linarith [h ▸ htstar_mem.2]
  have hlt_ico : ∀ s ∈ Set.Ico 0 tstar, ‖Q s‖ < R := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
  have hle_icc : ∀ s ∈ Set.Icc 0 tstar, ‖Q s‖ ≤ R := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · have : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      exact le_of_tendsto hQ_cont.norm.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_ico u hu).le)
    · exact (hlt_ico s ⟨hs.1, hlt⟩).le
  have hQ_deriv : ∀ s ∈ Set.Icc 0 tstar, HasDerivAt Q (ojaField A (Q s)) s := fun s hs ↦ by
    have hd := ODE.hasDerivAt_globalSolution (ojaCutoffField A Q₀)
      (lipschitzWith_ojaCutoffField A Q₀).choose_spec Q₀ s
    change HasDerivAt Q (ojaField A (radialCutoff R (Q s))) s at hd
    rwa [show radialCutoff R (Q s) = Q s from by simp [radialCutoff, hle_icc s hs]] at hd
  have hgram := riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField
    (Matrix.isHermitian_iff_isSymm.mp hA.1) (ojaFieldSol_zero A hA Q₀ hQ₀) htstar_pos.le hQ_deriv
  have htr := riccatiGramSol_trace_le hA (posDef_mul_transpose_of_isUnit_det hQ₀) htstar_pos.le
  have hsq : ‖Q tstar‖ ^ 2 ≤ (n : ℝ) * (1 + (Q₀ * Q₀ᵀ).trace) := by
    rw [frobenius_norm_sq_eq_mul_transpose_trace, hgram]; exact htr
  have hle := Real.le_sqrt_of_sq_le hsq
  have hR : ojaBoundRadius n Q₀ ≤ ‖Q tstar‖ := htstar_mem.2
  dsimp only [ojaBoundRadius] at hR
  linarith

/-- `ojaFieldSol A hA Q₀ hQ₀` solves `\dot Q = ojaField A (Q t)` for all `t ≥ 0`. -/
theorem hasDerivAt_ojaFieldSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (ojaFieldSol A hA Q₀ hQ₀) (ojaField A (ojaFieldSol A hA Q₀ hQ₀ t)) t := by
  have hd := ODE.hasDerivAt_globalSolution (ojaCutoffField A Q₀)
    (lipschitzWith_ojaCutoffField A Q₀).choose_spec Q₀ t
  change HasDerivAt (ojaFieldSol A hA Q₀ hQ₀)
    (ojaField A (radialCutoff (ojaBoundRadius n Q₀) (ojaFieldSol A hA Q₀ hQ₀ t))) t at hd
  rwa [show radialCutoff (ojaBoundRadius n Q₀) (ojaFieldSol A hA Q₀ hQ₀ t) =
    ojaFieldSol A hA Q₀ hQ₀ t from by
      simp [radialCutoff, (ojaFieldSol_norm_lt_radius A hA Q₀ hQ₀ ht).le]] at hd

/-- Forward-time uniqueness on `[0, ∞)` for `\dot Q = ojaField A (Q t)` starting at `Q₀` with
`IsUnit Q₀.det` and `A.PosDef`. -/
theorem eqOn_Ici_ojaFieldSol {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaField A (Q t)) t) :
    Set.EqOn Q (ojaFieldSol A hA Q₀ hQ₀) (Set.Ici 0) := by
  let R := ojaBoundRadius n Q₀
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall_of_contDiff (contDiff_ojaField A) 0 R
  have hQ_mem (s : ℝ) (hs : 0 ≤ s) : Q s ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hgram := riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField
      (Matrix.isHermitian_iff_isSymm.mp hA.1) h0 hs (fun u hu ↦ hQ u hu.1)
    have htr := riccatiGramSol_trace_le hA (posDef_mul_transpose_of_isUnit_det hQ₀) hs
    have hsq : ‖Q s‖ ^ 2 ≤ (n : ℝ) * (1 + (Q₀ * Q₀ᵀ).trace) := by
      rw [frobenius_norm_sq_eq_mul_transpose_trace, hgram]; exact htr
    have := Real.le_sqrt_of_sq_le hsq
    dsimp only [R, ojaBoundRadius]; linarith
  have hsol_mem (s : ℝ) (hs : 0 ≤ s) : ojaFieldSol A hA Q₀ hQ₀ s ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ojaFieldSol_norm_lt_radius A hA Q₀ hQ₀ hs).le
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ ojaField A)
    (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := t) (fun _ _ ↦ hK)
    (fun s hs ↦ (hQ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hQ s hs.1).hasDerivWithinAt) (fun s hs ↦ hQ_mem s hs.1)
    (fun s hs ↦ (hasDerivAt_ojaFieldSol A hA Q₀ hQ₀ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_ojaFieldSol A hA Q₀ hQ₀ s hs.1).hasDerivWithinAt)
    (fun s hs ↦ hsol_mem s hs.1) (by simp [h0]) ⟨ht, le_rfl⟩

/-- Global forward existence and uniqueness on `[0, ∞)` of `\dot Q = ojaField A (Q t)` for
`A.PosDef` and invertible `Q₀`. -/
theorem existsUnique_ojaField_on_Ici_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det) :
    (∃ Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Q 0 = Q₀ ∧ ∀ t ≥ 0, HasDerivAt Q (ojaField A (Q t)) t) ∧
    ∀ Q₁ Q₂ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Q₁ 0 = Q₀ → (∀ t ≥ 0, HasDerivAt Q₁ (ojaField A (Q₁ t)) t) →
      Q₂ 0 = Q₀ → (∀ t ≥ 0, HasDerivAt Q₂ (ojaField A (Q₂ t)) t) →
      Set.EqOn Q₁ Q₂ (Set.Ici 0) :=
  ⟨⟨ojaFieldSol A hA Q₀ hQ₀, ojaFieldSol_zero A hA Q₀ hQ₀, hasDerivAt_ojaFieldSol A hA Q₀ hQ₀⟩,
    fun _ _ h10 h1d h20 h2d ↦
      (eqOn_Ici_ojaFieldSol hA hQ₀ h10 h1d).trans (eqOn_Ici_ojaFieldSol hA hQ₀ h20 h2d).symm⟩

/-- Gram matrix of `ojaFieldSol` for `t ≥ 0`: `Q(t) Q(t)ᵀ = riccatiGramSol A (Q₀ Q₀ᵀ) t`. -/
theorem ojaFieldSol_mul_transpose (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) {t : ℝ} (ht : 0 ≤ t) :
    ojaFieldSol A hA Q₀ hQ₀ t * (ojaFieldSol A hA Q₀ hQ₀ t)ᵀ = riccatiGramSol A (Q₀ * Q₀ᵀ) t :=
  riccatiGram_eq_riccatiGramSol_of_hasDerivAt_ojaField
    (Matrix.isHermitian_iff_isSymm.mp hA.1) (ojaFieldSol_zero A hA Q₀ hQ₀) ht
    fun s hs ↦ hasDerivAt_ojaFieldSol A hA Q₀ hQ₀ s hs.1

/-- `ojaFieldSol A hA Q₀ hQ₀ t` remains invertible for all `t ≥ 0`. -/
theorem isUnit_det_ojaFieldSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (ojaFieldSol A hA Q₀ hQ₀ t).det := by
  have hdet_sq : (ojaFieldSol A hA Q₀ hQ₀ t).det * (ojaFieldSol A hA Q₀ hQ₀ t).det =
      (riccatiGramSol A (Q₀ * Q₀ᵀ) t).det := by
    nth_rw 2 [← Matrix.det_transpose (ojaFieldSol A hA Q₀ hQ₀ t)]
    rw [← Matrix.det_mul, ojaFieldSol_mul_transpose A hA Q₀ hQ₀ ht]
  have hu := isUnit_det_riccatiGramSol hA (posDef_mul_transpose_of_isUnit_det hQ₀) ht
  rw [← hdet_sq] at hu
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hu.ne_zero)

/-- Uniform lower singular-value bound (Appendix 6.2.1): there exists `α > 0` such that
`Q(t)ᵀ Q(t) - α² I` is positive semidefinite for all `t ≥ 0`. -/
theorem exists_pos_posSemidef_transpose_mul_self_sub {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det) :
    ∃ α > (0 : ℝ), ∀ t ≥ 0,
      ((ojaFieldSol A hA Q₀ hQ₀ t)ᵀ * ojaFieldSol A hA Q₀ hQ₀ t -
        (α ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let P₀ : Matrix (Fin n) (Fin n) ℝ := Q₀ * Q₀ᵀ
  have hP₀ : P₀.PosDef := posDef_mul_transpose_of_isUnit_det hQ₀
  let M : ℝ := 1 + P₀⁻¹.trace
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ P₀⁻¹.trace := hP₀.inv.posSemidef.trace_nonneg
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by positivity
  refine ⟨Real.sqrt M⁻¹, Real.sqrt_pos.mpr (inv_pos.mpr hM_pos), fun t ht ↦ ?_⟩
  rw [Real.sq_sqrt (inv_pos.mpr hM_pos).le]
  let Q := ojaFieldSol A hA Q₀ hQ₀ t
  have hP₀inv_ub : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - P₀⁻¹).PosSemidef :=
    posSemidef_trace_add_one_mul_one hP₀.inv
  have hconj :
      (NormedSpace.exp (-t • A) * (M • 1 - P₀⁻¹) * NormedSpace.exp (-t • A)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_exp_smul hA (-t)] using
      hP₀inv_ub.conjTranspose_mul_mul_same (NormedSpace.exp (-t • A))
  have htail : ((M - 1) • (1 - NormedSpace.exp ((-2 * t) • A))).PosSemidef :=
    (one_sub_exp_neg_two_smul_posSemidef hA ht).smul (sub_nonneg.mpr hM_ge)
  have hPt_ub : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q * Qᵀ)⁻¹).PosSemidef := by
    have hgram := ojaFieldSol_mul_transpose A hA Q₀ hQ₀ ht
    change Q * Qᵀ = riccatiGramSol A P₀ t at hgram
    have heq : M • (1 : Matrix (Fin n) (Fin n) ℝ) - (riccatiGramSol A P₀ t)⁻¹ =
        (M - 1) • (1 - NormedSpace.exp ((-2 * t) • A)) +
          NormedSpace.exp (-t • A) * (M • 1 - P₀⁻¹) * NormedSpace.exp (-t • A) := by
      rw [riccatiGramSol_inv_eq hA hP₀ ht]
      have h2t : NormedSpace.exp (-t • A) * NormedSpace.exp (-t • A) =
          NormedSpace.exp ((-2 * t) • A) := by
        rw [exp_smul_add_smul, show -t + -t = -2 * t from by ring]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        smul_sub, sub_smul, one_smul, h2t]
      abel
    rw [hgram, heq]; exact htail.add hconj
  have hQt_inv_Q : Qᵀ * (Q * Qᵀ)⁻¹ * Q = 1 := by
    have hQdet : IsUnit Q.det := isUnit_det_ojaFieldSol A hA Q₀ hQ₀ ht
    have hQtdet : IsUnit Qᵀ.det := by simpa [Matrix.det_transpose] using hQdet
    have hinv : (Q * Qᵀ)⁻¹ = Qᵀ⁻¹ * Q⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (Q * Qᵀ) * (Qᵀ⁻¹ * Q⁻¹) = Q * (Qᵀ * Qᵀ⁻¹) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.mul_nonsing_inv Qᵀ hQtdet, Matrix.mul_one, Matrix.mul_nonsing_inv Q hQdet]
    rw [hinv]
    calc Qᵀ * (Qᵀ⁻¹ * Q⁻¹) * Q = (Qᵀ * Qᵀ⁻¹) * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv Qᵀ hQtdet, Matrix.nonsing_inv_mul Q hQdet, Matrix.mul_one]
  have hQconj : (Qᵀ * (M • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q * Qᵀ)⁻¹) * Q).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPt_ub.conjTranspose_mul_mul_same Q
  have hscaled : (M⁻¹ • (Qᵀ * (M • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q * Qᵀ)⁻¹) * Q)).PosSemidef :=
    hQconj.smul (inv_pos.mpr hM_pos).le
  have heq : M⁻¹ • (Qᵀ * (M • (1 : Matrix (Fin n) (Fin n) ℝ) - (Q * Qᵀ)⁻¹) * Q) =
      Qᵀ * Q - M⁻¹ • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hQt_inv_Q, smul_sub, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
  rwa [heq] at hscaled

end GlobalForwardExistence

section ExponentialOrthogonalization

variable {n : ℕ}

/-- Lyapunov derivative identity from Appendix 6.2.1: along any solution `Q` of
`\dot Q = ojaField A (Q t)` with symmetric `A`,
`(d/dt) ‖I - Q(t)ᵀ Q(t)‖² = -4 tr((I - Q(t)ᵀ Q(t)) (Q(t)ᵀ A Q(t)) (I - Q(t)ᵀ Q(t)))`. -/
theorem hasDerivAt_norm_sq_one_sub_transpose_mul
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQ : HasDerivAt Q (ojaField A (Q t)) t) :
    HasDerivAt (fun s ↦ ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (Q s)ᵀ * Q s‖ ^ 2)
      (-4 * ((1 - (Q t)ᵀ * Q t) * ((Q t)ᵀ * A * Q t) * (1 - (Q t)ᵀ * Q t)).trace) t := by
  let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ 1 - (Q s)ᵀ * Q s
  let E' : Matrix (Fin n) (Fin n) ℝ := -((ojaField A (Q t))ᵀ * Q t + (Q t)ᵀ * ojaField A (Q t))
  have hG_d := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hQ) hQ
  have hE_entry (r c : Fin n) : HasDerivAt (fun s ↦ E s r c) (E' r c) t :=
    ((hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℝ) r c)).sub
      (hasDerivAt_matrix_iff.mp hG_d r c)).congr_deriv (by dsimp only [E']; simp)
  have hsum_eq (s : ℝ) : ‖E s‖ ^ 2 = ∑ r : Fin n, ∑ c : Fin n, E s r c * E s r c := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hnorm_d : HasDerivAt (fun s ↦ ‖E s‖ ^ 2) (2 * ⟪E t, E'⟫_ℝ) t := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ (hE_entry r c).fun_mul (hE_entry r c)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall hsum_eq)).congr_deriv ?_
    have hsum_d : (∑ r : Fin n, ∑ c : Fin n, (E' r c * E t r c + E t r c * E' r c)) =
        2 * ∑ r : Fin n, ∑ c : Fin n, E t r c * E' r c := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
        mul_comm (E' r c) (E t r c), ← two_mul]
    rw [Matrix.frobenius_real_inner_eq_sum_mul, hsum_d]
  refine hnorm_d.congr_deriv ?_
  have hEsym : (E t)ᴴ = E t := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [E, Matrix.transpose_sub, Matrix.transpose_mul]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hEsym]
  let Qt := Q t; let M := Qtᵀ * A * Qt; let S := ojaSkew A Qt; let Et := E t
  have hS : Sᵀ = -S := ojaSkew_transpose hA Qt
  have hQtQ : Qtᵀ * Qt = 1 - Et := by simp [Et, E, Qt]
  have hE'_eq : E' = -(M * Et + Et * M + S * Et - Et * S) := by
    have hL : (ojaField A Qt)ᵀ * Qt = M * Et - S + S * Et := by
      rw [ojaField_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hA.eq, hS, Matrix.neg_mul]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
      rw [show Qtᵀ * (A * Qt) = M by simp only [M, Matrix.mul_assoc],
        show Qtᵀ * (A * (Qt * (Qtᵀ * Qt))) = M * (Qtᵀ * Qt) by simp only [M, Matrix.mul_assoc],
        hQtQ]
      simp only [M, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
    have hR : Qtᵀ * ojaField A Qt = Et * M + S - Et * S := by
      rw [ojaField_def]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
      rw [show Qtᵀ * (A * Qt) = M by simp only [M, Matrix.mul_assoc],
        show Qtᵀ * (Qt * M) = (Qtᵀ * Qt) * M by simp only [Matrix.mul_assoc],
        show Qtᵀ * (Qt * ojaSkew A Qt) = (Qtᵀ * Qt) * S by simp only [S, Matrix.mul_assoc], hQtQ]
      simp only [M, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    dsimp only [E', Qt]; rw [hL, hR]; abel
  rw [hE'_eq, Matrix.mul_neg, Matrix.trace_neg]
  have htr1 : (Et * (M * Et + Et * M + S * Et - Et * S)).trace =
      (Et * M * Et).trace + (Et * Et * M).trace + (Et * S * Et).trace - (Et * Et * S).trace := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_assoc]
  have hcM : (Et * Et * M).trace = (Et * M * Et).trace := by
    rw [Matrix.mul_assoc Et Et M, Matrix.trace_mul_comm]
  have hcS : (Et * Et * S).trace = (Et * S * Et).trace := by
    rw [Matrix.mul_assoc Et Et S, Matrix.trace_mul_comm]
  rw [htr1, hcM, hcS]
  change 2 * -((Et * M * Et).trace + (Et * M * Et).trace + (Et * S * Et).trace -
    (Et * S * Et).trace) = -4 * (Et * M * Et).trace
  ring

/-- Exponential orthogonalization rate (`\eqref{eq:back}`, Appendix 6.2.1) for `[NeZero n]`:
if `(Q(t)ᵀ Q(t) - α² I).PosSemidef` for all `t ≥ 0`, then
`‖Q(t)ᵀ Q(t) - 1‖ ≤ ‖Q₀ᵀ Q₀ - 1‖ * exp (-(2 * α² * λ_min(A)) * t)`. -/
theorem norm_transpose_mul_self_sub_one_le_exp [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det)
    {α : ℝ} (hlow : ∀ t ≥ 0,
      ((ojaFieldSol A hA Q₀ hQ₀ t)ᵀ * ojaFieldSol A hA Q₀ hQ₀ t -
        (α ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(ojaFieldSol A hA Q₀ hQ₀ t)ᵀ * ojaFieldSol A hA Q₀ hQ₀ t - 1‖ ≤
      ‖Q₀ᵀ * Q₀ - 1‖ * Real.exp
        (-(2 * α ^ 2 * Finset.univ.inf' Finset.univ_nonempty hA.1.eigenvalues) * t) := by
  let Q := ojaFieldSol A hA Q₀ hQ₀
  let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.1.eigenvalues
  have hlmin_pos : 0 < lmin := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.1.eigenvalues
    rw [show lmin = hA.1.eigenvalues i from hi]; exact hA.eigenvalues_pos i
  have hA_sub : (A - lmin • 1).PosSemidef :=
    posSemidef_sub_smul_one_of_le hA.1 fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let v : ℝ → ℝ := fun s ↦ ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (Q s)ᵀ * Q s‖ ^ 2
  let v' : ℝ → ℝ := fun s ↦
    -4 * ((1 - (Q s)ᵀ * Q s) * ((Q s)ᵀ * A * Q s) * (1 - (Q s)ᵀ * Q s)).trace
  have hv_d : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Set.Ici s) s := fun s hs ↦
    (hasDerivAt_norm_sq_one_sub_transpose_mul (Matrix.isHermitian_iff_isSymm.mp hA.1)
      (hasDerivAt_ojaFieldSol A hA Q₀ hQ₀ s hs)).hasDerivWithinAt
  have hv_cont : ContinuousOn v (Set.Ici (0 : ℝ)) := fun s hs ↦
    (hasDerivAt_norm_sq_one_sub_transpose_mul (Matrix.isHermitian_iff_isSymm.mp hA.1)
      (hasDerivAt_ojaFieldSol A hA Q₀ hQ₀ s hs)).continuousAt.continuousWithinAt
  have hv_le : ∀ s ∈ Set.Ici (0 : ℝ), v' s ≤ -(4 * α ^ 2 * lmin) * v s := fun s hs ↦ by
    let E : Matrix (Fin n) (Fin n) ℝ := 1 - (Q s)ᵀ * Q s
    have hEsym : Eᵀ = E := by simp [E, Matrix.transpose_sub, Matrix.transpose_mul]
    have h1 : 0 ≤ ((Q s * E)ᴴ * (A - lmin • 1) * (Q s * E)).trace :=
      (hA_sub.conjTranspose_mul_mul_same (Q s * E)).trace_nonneg
    have h1eq : (Q s * E)ᴴ * (A - lmin • 1) * (Q s * E) =
        E * ((Q s)ᵀ * A * Q s) * E - lmin • (E * ((Q s)ᵀ * Q s) * E) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hEsym]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [h1eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at h1
    have h2 : 0 ≤ (Eᴴ * ((Q s)ᵀ * Q s - (α ^ 2) • 1) * E).trace :=
      ((hlow s hs).conjTranspose_mul_mul_same E).trace_nonneg
    have h2eq : Eᴴ * ((Q s)ᵀ * Q s - (α ^ 2) • 1) * E =
        E * ((Q s)ᵀ * Q s) * E - (α ^ 2) • (E * E) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hEsym]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [h2eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at h2
    have hv_tr : v s = (E * E).trace := by
      dsimp only [v]
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hEsym]
    have h3 : α ^ 2 * lmin * v s ≤ (E * ((Q s)ᵀ * A * Q s) * E).trace := by
      rw [hv_tr]
      calc α ^ 2 * lmin * (E * E).trace = lmin * (α ^ 2 * (E * E).trace) := by ring
        _ ≤ lmin * (E * ((Q s)ᵀ * Q s) * E).trace := mul_le_mul_of_nonneg_left h2 hlmin_pos.le
        _ ≤ (E * ((Q s)ᵀ * A * Q s) * E).trace := h1
    dsimp only [v']
    change -4 * (E * ((Q s)ᵀ * A * Q s) * E).trace ≤ -(4 * α ^ 2 * lmin) * v s
    linarith
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hv_cont hv_d hv_le ht
  rw [sub_zero, show v 0 = ‖Q₀ᵀ * Q₀ - 1‖ ^ 2 by simp [v, Q, ojaFieldSol_zero, norm_sub_rev],
    show v t = ‖(Q t)ᵀ * Q t - 1‖ ^ 2 by simp [v, norm_sub_rev],
    show Real.exp (-(4 * α ^ 2 * lmin) * t) = (Real.exp (-(2 * α ^ 2 * lmin) * t)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; ring, ← mul_pow] at hcomp
  exact le_of_sq_le_sq hcomp (by positivity)

/-- Global exponential orthogonalization (`\eqref{eq:back}`, Remark 2.1): for every `n : ℕ`,
`A.PosDef`, and invertible `Q₀`, `‖Q(t)ᵀ Q(t) - 1‖ → 0` as `t → ∞`. -/
theorem tendsto_transpose_mul_self_sub_one_zero
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det) :
    Tendsto (fun t ↦ ‖(ojaFieldSol A hA Q₀ hQ₀ t)ᵀ * ojaFieldSol A hA Q₀ hQ₀ t - 1‖)
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun t ↦ ‖(ojaFieldSol A hA Q₀ hQ₀ t)ᵀ * ojaFieldSol A hA Q₀ hQ₀ t - 1‖) =
        fun _ ↦ 0 := by
      funext t; rw [Subsingleton.elim ((ojaFieldSol A hA Q₀ hQ₀ t)ᵀ * _ - 1) 0, norm_zero]
    rw [hzero]; exact tendsto_const_nhds
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨α, hα, hlow⟩ := exists_pos_posSemidef_transpose_mul_self_sub hA hQ₀
    have hlmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty hA.1.eigenvalues := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.1.eigenvalues
      exact hi ▸ hA.eigenvalues_pos i
    let r : ℝ := 2 * α ^ 2 * Finset.univ.inf' Finset.univ_nonempty hA.1.eigenvalues
    have hr : 0 < r := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hα)) hlmin_pos
    have hlim : Tendsto (fun t ↦ ‖Q₀ᵀ * Q₀ - 1‖ * Real.exp (-r * t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_transpose_mul_self_sub_one_le_exp hA hQ₀ hlow ht

/-- Specialization of `tendsto_transpose_mul_self_sub_one_zero` to positive diagonal matrices
`A = diagonal lmb` (`∀ i, 0 < lmb i`). -/
theorem tendsto_transpose_mul_self_sub_one_zero_diagonal
    {lmb : Fin n → ℝ} (hlmb : ∀ i, 0 < lmb i)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det) :
    Tendsto (fun t ↦
      ‖(ojaFieldSol (Matrix.diagonal lmb) (Matrix.PosDef.diagonal hlmb) Q₀ hQ₀ t)ᵀ *
        ojaFieldSol (Matrix.diagonal lmb) (Matrix.PosDef.diagonal hlmb) Q₀ hQ₀ t - 1‖)
      atTop (𝓝 0) :=
  tendsto_transpose_mul_self_sub_one_zero (Matrix.PosDef.diagonal hlmb) hQ₀

end ExponentialOrthogonalization

end Papers.arxiv_2202_11308
