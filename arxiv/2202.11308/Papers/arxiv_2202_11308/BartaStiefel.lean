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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2202_11308.Defs
public import Papers.arxiv_2202_11308.GlobalFlows
public import Papers.arxiv_2202_11308.LandauLifshitzGilbert
public import Papers.arxiv_2202_11308.StiefelManifold
public import Papers.arxiv_2202_11308.WielandtHoffman
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.Instances.Stiefel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lyapunov Dissipation, Bárta–Chill–Fašangová Metric on `O(n)`, and Stiefel LLG Equations

Formalization of Lemma 4.2(i)–(iii), Theorem 4.1,
and Section 4.3 (`\eqref{eq:LLGtildeg}`, `\eqref{eq:LLGg}`) of Jian-Guo Liu and Zibu Liu,
*Convergence of Oja's online principal component flow* (`arXiv:2202.11308`), together with witnesses
for Erratum #1 and Erratum #2.

## Main declarations

- `inner_gradient_neg_weightedRayleighQuotient_ojaFlowField`,
  `hasDerivAt_neg_weightedRayleighQuotient_of_hasDerivAt_ojaFlowField`,
  `hasDerivAt_neg_weightedRayleighQuotient_ojaFlowSol`,
  `deriv_neg_weightedRayleighQuotient_ojaFlowSol_nonpos`,
  `sum_weightedRayleigh_dissipation_eq_zero_iff`,
  `ojaFlowField_eq_zero_iff_offDiag_eq_zero`,
  `ojaFlowField_diagonal_eq_zero_iff_mem_signedPermSet`:
  Lemma 4.2(i)–(iii) Lyapunov dissipation and equilibrium characterization.
- `stiefelWeightedRayleigh`, `contMDiff_stiefelWeightedRayleigh`,
  `stiefelTangentLift`, `stiefelTangentToMatrix_stiefelTangentLift`,
  `contMDiff_stiefelTangentLift`, `contDiff_ojaFlowField`,
  `stiefelOjaField`, `contMDiff_stiefelOjaField`, `stiefelOjaField_eq_zero_iff`,
  `isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh`,
  `stiefelBartaMetric`, `stiefelBartaMetric_mgradient`:
  smooth manifold lift to `TauCeti.stiefel` and Theorem 4.1 on `nonEquilibriaOpens`.
- `erratum1_weightedRayleigh_not_strictLyapunov`:
  $2 \times 2$ witness showing `+weightedRayleighQuotient` is not a strict Lyapunov function.
- `stiefelTangentToMatrix_llgManifoldField_barta`,
  `stiefelTangentToMatrix_llgManifoldField_euclidean`:
  Section 4.3 pushforward identities matching `ojaLLGField` and `brockettLLGField`.
- `erratum2_printed_LLGg_norm_ne`:
  $2 \times 2$ witness refuting the printed squared-norm trace factor in `\eqref{eq:LLGg}`.

## Source correspondence

- Lemma 4.2(i)–(iii) (, `\eqref{eq:Liederivative}`, Appendix 6.2.3):
  `inner_gradient_neg_weightedRayleighQuotient_ojaFlowField`,
  `hasDerivAt_neg_weightedRayleighQuotient_of_hasDerivAt_ojaFlowField`,
  `hasDerivAt_neg_weightedRayleighQuotient_ojaFlowSol`,
  `deriv_neg_weightedRayleighQuotient_ojaFlowSol_nonpos`,
  `sum_weightedRayleigh_dissipation_eq_zero_iff`,
  `ojaFlowField_eq_zero_iff_offDiag_eq_zero`,
  `ojaFlowField_diagonal_eq_zero_iff_mem_signedPermSet`.
- Theorem 4.1 (, `\eqref{def:Rmanifold}`, `\eqref{eq:gradient}`):
  `stiefelWeightedRayleigh`, `contMDiff_stiefelWeightedRayleigh`, `stiefelTangentLift`,
  `stiefelTangentToMatrix_stiefelTangentLift`, `contMDiff_stiefelTangentLift`,
  `contDiff_ojaFlowField`, `stiefelOjaField`, `stiefelOjaField_eq_zero_iff`,
  `isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh`,
  `stiefelBartaMetric`, `stiefelBartaMetric_mgradient`.
- Section 4.3 (`\eqref{eq:LLGOn}`, `\eqref{eq:LLGtildeg}`, `\eqref{eq:LLGg}`):
  `stiefelTangentToMatrix_llgManifoldField_barta`,
  `stiefelTangentToMatrix_llgManifoldField_euclidean`.

## Formalization Notes

- **Erratum #1 (Theorem 4.1, )**: the paper defines
  `\mathcal{E}(Q; A, N) = \mathrm{tr}(N Q^T A Q)` and intends `-\mathcal{E}` as the free energy,
  but Theorem 4.1 writes `\mathcal{E}` instead of `-\mathcal{E}` in `\nabla_{\tilde g} \mathcal{E}`
  `= -F`. In fact `d\mathcal{E}(Q)(F(Q)) > 0` at non-equilibria
  (`erratum1_weightedRayleigh_not_strictLyapunov`); Theorem 4.1 holds with `-\mathcal{E}`
  (`stiefelBartaMetric_mgradient`).
- **Erratum #2 (`\eqref{eq:LLGg}`, Section 4.3)**: the printed formula omits the exponent `2` on
  `Q^T A Q` in `2 \mathrm{tr}((Q^T A Q)^2 N^2 - (Q^T A Q N)^2)`, yielding `-4 ≠ 0` on
  `n = 2`, `lmb = ![2, 1]`, `N = diag ![1, 0]`, `Q = 1` (`erratum2_printed_LLGg_norm_ne`).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set Topology
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2202_11308

section Lemma42

private lemma col_dotProduct_mulVec {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) :
    (Qᵀ * A * Q) k j = Q.col k ⬝ᵥ (A *ᵥ Q.col j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma frobenius_inner_two_nsmul_mul {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    ⟪2 • (A * B * C), D⟫_ℝ = 2 * (Cᵀ * Bᵀ * Aᵀ * D).trace := by
  rw [two_smul, inner_add_left, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  ring

private lemma gradient_neg_weightedRayleighQuotient {n : ℕ} {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (Q : Matrix (Fin n) (Fin n) ℝ) :
    gradient (fun M ↦ -weightedRayleighQuotient A N M) Q = -(2 • (A * Q * N)) := by
  have hg : HasGradientAt (fun M ↦ -weightedRayleighQuotient A N M) (-(2 • (A * Q * N))) Q := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    refine (hasGradientAt_iff_isLittleO_nhds_zero.mp
      (hasGradientAt_weightedRayleighQuotient hA hN Q)).neg_left.congr'
      (Filter.Eventually.of_forall fun y ↦ ?_) Filter.EventuallyEq.rfl
    simp only [inner_neg_left]
    ring
  exact hg.gradient

private lemma inner_neg_two_smul_mul_diagonal_ojaFlowField {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (mu : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ⟪-(2 • (A * Q * Matrix.diagonal mu)), ojaFlowField A Q⟫_ℝ =
      -2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * (Q.col k ⬝ᵥ (A *ᵥ Q.col j)) ^ 2 := by
  set M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * A * Q
  have hM : M.IsSymm := by
    dsimp only [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  have hMsym (a b : Fin n) : M b a = M a b := congr_fun (congr_fun hM.eq a) b
  rw [inner_neg_left, ojaFlowField_def, frobenius_inner_two_nsmul_mul,
    Matrix.diagonal_transpose, hA.eq]
  have hassoc : (Matrix.diagonal mu * Qᵀ * A * (Q * ojaSkew A Q)).trace =
      ∑ k : Fin n, ∑ j : Fin n, mu k * M k j * ojaSkew A Q j k := by
    have hmul : Matrix.diagonal mu * Qᵀ * A * (Q * ojaSkew A Q) =
        Matrix.diagonal mu * M * ojaSkew A Q := by simp only [M, Matrix.mul_assoc]
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
  rw [hassoc]
  have hsplit (k j : Fin n) :
      mu k * M k j * ojaSkew A Q j k =
        (if k < j then mu k * M k j ^ 2 else 0) -
          (if j < k then mu k * M j k ^ 2 else 0) := by
    rw [ojaSkew_apply]
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · simp only [hkj, ↓reduceIte, not_lt_of_gt hkj, sub_zero, ← hMsym k j, sq]; ring
    · simp
    · simp only [not_lt_of_gt hjk, ↓reduceIte, hjk, zero_sub, hMsym j k, sq]; ring
  have h1 : (∑ k : Fin n, ∑ j : Fin n, if k < j then mu k * M k j ^ 2 else 0) =
      ∑ j : Fin n, ∑ k ∈ Finset.Iio j, mu k * M k j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  have h2 : (∑ k : Fin n, ∑ j : Fin n, if j < k then mu k * M j k ^ 2 else 0) =
      ∑ j : Fin n, ∑ k ∈ Finset.Iio j, mu j * M k j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  simp_rw [hsplit, Finset.sum_sub_distrib, h1, h2]
  have hdiff :
      (∑ j : Fin n, ∑ k ∈ Finset.Iio j, mu k * M k j ^ 2 -
        ∑ j : Fin n, ∑ k ∈ Finset.Iio j, mu j * M k j ^ 2) =
      ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * (Q.col k ⬝ᵥ (A *ᵥ Q.col j)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← col_dotProduct_mulVec A Q k j]
    change mu k * M k j ^ 2 - mu j * M k j ^ 2 = (mu k - mu j) * M k j ^ 2
    ring
  rw [hdiff]
  ring

/-- Ambient Frobenius inner product of `∇ (-ℰ)` with `ojaFlowField A Q` (Lemma 4.2(i)):
`⟪∇ (-weightedRayleighQuotient A (diag mu)) Q, ojaFlowField A Q⟫ =
-2 ∑_{k < j} (μ_k - μ_j) (q_k · A q_j)^2`. -/
theorem inner_gradient_neg_weightedRayleighQuotient_ojaFlowField {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (mu : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ⟪gradient (fun M ↦ -weightedRayleighQuotient A (Matrix.diagonal mu) M) Q,
        ojaFlowField A Q⟫_ℝ =
      -2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * (Q.col k ⬝ᵥ (A *ᵥ Q.col j)) ^ 2 := by
  rw [gradient_neg_weightedRayleighQuotient hA (Matrix.isSymm_diagonal mu) Q,
    inner_neg_two_smul_mul_diagonal_ojaFlowField hA mu Q]

/-- Derivative of `-weightedRayleighQuotient A (diag mu) (Q s)` along any solution curve of
`\dot Q = ojaFlowField A Q` (Lemma 4.2(i), `\eqref{eq:Liederivative}`). -/
theorem hasDerivAt_neg_weightedRayleighQuotient_of_hasDerivAt_ojaFlowField {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (mu : Fin n → ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQ : HasDerivAt Q (ojaFlowField A (Q t)) t) :
    HasDerivAt (fun s ↦ -weightedRayleighQuotient A (Matrix.diagonal mu) (Q s))
      (-2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * ((Q t).col k ⬝ᵥ (A *ᵥ (Q t).col j)) ^ 2) t := by
  have hcomp :=
    ((hasFDerivAt_weightedRayleighQuotient hA (Matrix.isSymm_diagonal mu) (Q t)).comp_hasDerivAt
      t hQ).neg
  have hval :
      -(frobeniusInnerCLM (2 • (A * Q t * Matrix.diagonal mu)) (ojaFlowField A (Q t))) =
        -2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
          (mu k - mu j) * ((Q t).col k ⬝ᵥ (A *ᵥ (Q t).col j)) ^ 2 := by
    rw [frobeniusInnerCLM_apply, ← inner_neg_left,
      inner_neg_two_smul_mul_diagonal_ojaFlowField hA mu (Q t)]
  convert hcomp using 1
  · ext s; rfl
  · exact hval.symm

/-- Derivative of `-weightedRayleighQuotient A (diag mu)` along the canonical global solution
`ojaFlowSol A hA Q₀ hQ₀`. -/
theorem hasDerivAt_neg_weightedRayleighQuotient_ojaFlowSol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (mu : Fin n → ℝ)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ -weightedRayleighQuotient A (Matrix.diagonal mu) (ojaFlowSol A hA Q₀ hQ₀ s))
      (-2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) *
          ((ojaFlowSol A hA Q₀ hQ₀ t).col k ⬝ᵥ (A *ᵥ (ojaFlowSol A hA Q₀ hQ₀ t).col j)) ^ 2) t :=
  hasDerivAt_neg_weightedRayleighQuotient_of_hasDerivAt_ojaFlowField hA mu
    (hasDerivAt_ojaFlowSol A hA Q₀ hQ₀ t)

/-- Non-positivity of the Lyapunov derivative along `ojaFlowSol` for `Antitone mu`
(Lemma 4.2(i)). -/
theorem deriv_neg_weightedRayleighQuotient_ojaFlowSol_nonpos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) {mu : Fin n → ℝ} (hmu : Antitone mu)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    deriv (fun s ↦ -weightedRayleighQuotient A (Matrix.diagonal mu)
      (ojaFlowSol A hA Q₀ hQ₀ s)) t ≤ 0 := by
  rw [(hasDerivAt_neg_weightedRayleighQuotient_ojaFlowSol A hA mu Q₀ hQ₀ t).deriv]
  have hsum : 0 ≤ ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
      (mu k - mu j) *
        ((ojaFlowSol A hA Q₀ hQ₀ t).col k ⬝ᵥ (A *ᵥ (ojaFlowSol A hA Q₀ hQ₀ t).col j)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k hk ↦
      mul_nonneg (sub_nonneg.mpr (hmu (Finset.mem_Iio.mp hk).le)) (sq_nonneg _)
  linarith

/-- Equilibrium characterization of the Lyapunov dissipation sum for `Q ∈ O(n)`, `StrictAnti mu`,
and `Function.Injective lmb` (Lemma 4.2(ii)). -/
theorem sum_weightedRayleigh_dissipation_eq_zero_iff {n : ℕ} {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : StrictAnti mu) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * (Q.col k ⬝ᵥ (Matrix.diagonal lmb *ᵥ Q.col j)) ^ 2 = 0 ↔
      Q ∈ signedPermSet n := by
  have hsym : (Qᵀ * Matrix.diagonal lmb * Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isSymm_diagonal lmb).eq, Matrix.mul_assoc]
  rw [mem_signedPermSet_iff_offDiag_eq_zero hlmb hQ]
  have hnonneg_inner (j : Fin n) : ∀ k ∈ Finset.Iio j,
      0 ≤ (mu k - mu j) * (Q.col k ⬝ᵥ (Matrix.diagonal lmb *ᵥ Q.col j)) ^ 2 :=
    fun k hk ↦ mul_nonneg (sub_nonneg.mpr (hmu (Finset.mem_Iio.mp hk)).le) (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg (hnonneg_inner j)]
  constructor
  · intro h k j hkj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hj := (Finset.sum_eq_zero_iff_of_nonneg (hnonneg_inner j)).mp
        (h j (Finset.mem_univ j)) k (Finset.mem_Iio.mpr hlt)
      have hsq := (mul_eq_zero.mp hj).resolve_left (sub_pos.mpr (hmu hlt)).ne'
      rw [col_dotProduct_mulVec]
      exact sq_eq_zero_iff.mp hsq
    · have hk := (Finset.sum_eq_zero_iff_of_nonneg (hnonneg_inner k)).mp
        (h k (Finset.mem_univ k)) j (Finset.mem_Iio.mpr hgt)
      have hsq := (mul_eq_zero.mp hk).resolve_left (sub_pos.mpr (hmu hgt)).ne'
      have hsym_kj :
          (Qᵀ * Matrix.diagonal lmb * Q) k j = (Qᵀ * Matrix.diagonal lmb * Q) j k := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym.eq j) k
      rw [hsym_kj, col_dotProduct_mulVec]
      exact sq_eq_zero_iff.mp hsq
  · intro hoff j _
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← col_dotProduct_mulVec, hoff k j (Finset.mem_Iio.mp hk).ne, zero_pow two_ne_zero, mul_zero]

/-- On `O(n)` with symmetric `A`, `ojaFlowField A Q = 0` iff `Qᵀ A Q` has zero off-diagonal
entries (Lemma 4.2(iii)). -/
theorem ojaFlowField_eq_zero_iff_offDiag_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaFlowField A Q = 0 ↔ ∀ k j : Fin n, k ≠ j → Q.col k ⬝ᵥ (A *ᵥ Q.col j) = 0 := by
  have hsym : (Qᵀ * A * Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  have hskew_iff : ojaFlowField A Q = 0 ↔ ojaSkew A Q = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [ojaFlowField_def, h, Matrix.mul_zero]⟩
    calc ojaSkew A Q = (Qᵀ * Q) * ojaSkew A Q := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul]
      _ = Qᵀ * ojaFlowField A Q := by rw [ojaFlowField_def, Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  rw [hskew_iff]
  constructor
  · intro h0 k j hkj
    rw [← col_dotProduct_mulVec]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hkj0 := congr_fun (congr_fun h0 k) j
      simpa [ojaSkew_apply, not_lt_of_gt hlt, hlt] using hkj0
    · have hjk0 := congr_fun (congr_fun h0 j) k
      simp only [ojaSkew_apply, not_lt_of_gt hgt, ↓reduceIte, hgt, Matrix.zero_apply,
        neg_eq_zero] at hjk0
      exact (congr_fun (congr_fun hsym.eq j) k).trans hjk0
  · intro hoff
    ext r c
    rw [ojaSkew_apply, Matrix.zero_apply]
    split_ifs with h1 h2
    · rw [col_dotProduct_mulVec]; exact hoff r c h1.ne'
    · rw [col_dotProduct_mulVec, hoff r c h2.ne, neg_zero]
    · rfl

/-- For injective `lmb` and `Q ∈ O(n)`, `ojaFlowField (Matrix.diagonal lmb) Q = 0` iff
`Q ∈ signedPermSet n` (Lemma 4.2(iii)). -/
theorem ojaFlowField_diagonal_eq_zero_iff_mem_signedPermSet {n : ℕ} {lmb : Fin n → ℝ}
    (hlmb : Function.Injective lmb) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaFlowField (Matrix.diagonal lmb) Q = 0 ↔ Q ∈ signedPermSet n := by
  rw [ojaFlowField_eq_zero_iff_offDiag_eq_zero (Matrix.isSymm_diagonal lmb) hQ,
    mem_signedPermSet_iff_offDiag_eq_zero hlmb hQ]
  simp_rw [col_dotProduct_mulVec]

end Lemma42

section Theorem41

/-- Weighted Rayleigh quotient lifted to `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n`. -/
def stiefelWeightedRayleigh {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) : ℝ :=
  weightedRayleighQuotient A N (colFrameToMatrix n v.1)

theorem stiefelWeightedRayleigh_def {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    stiefelWeightedRayleigh A N v = weightedRayleighQuotient A N (colFrameToMatrix n v.1) := by rfl

private lemma contDiff_matrix_of_entries {n : ℕ} {r : ℕ∞ω}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ r' c' : Fin n, ContDiff ℝ r fun Q ↦ f Q r' c') :
    ContDiff ℝ r f := by
  have heq : f = fun Q ↦ ∑ r' : Fin n, ∑ c' : Fin n,
      (f Q r' c') • Matrix.single r' c' (1 : ℝ) := by
    funext Q; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c' _ hcj; simp [hcj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro r' _ hri; exact Finset.sum_eq_zero fun c' _ ↦ by simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heq]
  exact ContDiff.sum fun r' _ ↦ ContDiff.sum fun c' _ ↦ (hf r' c').smul contDiff_const

private lemma contDiff_weightedRayleighQuotient {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℝ)
    {r : ℕ∞ω} : ContDiff ℝ r (weightedRayleighQuotient A N) := by
  have heq : weightedRayleighQuotient A N =
      fun Q ↦ ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (N l k * A j i) * (matrixEntryCLM j k Q * matrixEntryCLM i l Q) := by
    funext Q
    simp only [weightedRayleighQuotient_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, matrixEntryCLM_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact ContDiff.sum fun l _ ↦ ContDiff.sum fun i _ ↦
    ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
      contDiff_const.mul ((matrixEntryCLM j k).contDiff.mul (matrixEntryCLM i l).contDiff)

/-- Smoothness of `stiefelWeightedRayleigh A N` on `TauCeti.stiefel` for every `r : ℕ∞ω`. -/
theorem contMDiff_stiefelWeightedRayleigh {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℝ)
    {r : ℕ∞ω} : ContMDiff (stiefelModel n) 𝓘(ℝ) r (stiefelWeightedRayleigh A N) :=
  (contDiff_weightedRayleighQuotient A N).contMDiff.comp
    ((colFrameToMatrix n).toContinuousLinearMap.contDiff.contMDiff.comp
      (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin n)) n))

/-- Riesz-dual lift of a matrix map `V : ℝ^{n×n} → ℝ^{n×n}` to a tangent vector field on
`TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n` under `stiefelEuclideanMetric n`. -/
def stiefelTangentLift (n : ℕ) (V : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) : TangentSpace (stiefelModel n) v :=
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  Riemannian.Tensor.rieszDual (I := stiefelModel n) v
    (LinearMap.toContinuousLinearMap
      ((frobeniusInnerCLM (V (colFrameToMatrix n v.1))).toLinearMap.comp
        (stiefelTangentToMatrix n v).toLinearMap))

theorem stiefelTangentLift_def (n : ℕ)
    (V : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    stiefelTangentLift n V v =
      Riemannian.Tensor.rieszDual (I := stiefelModel n) v
        (LinearMap.toContinuousLinearMap
          ((frobeniusInnerCLM (V (colFrameToMatrix n v.1))).toLinearMap.comp
            (stiefelTangentToMatrix n v).toLinearMap)) := by rfl

/-- When `V (colFrameToMatrix n v.1)` lies in `stiefelTangentSubspace`, pushing forward
`stiefelTangentLift n V v` via `stiefelTangentToMatrix n v` recovers
`V (colFrameToMatrix n v.1)`. -/
theorem stiefelTangentToMatrix_stiefelTangentLift (n : ℕ)
    (V : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (hV : V (colFrameToMatrix n v.1) ∈ stiefelTangentSubspace (colFrameToMatrix n v.1)) :
    stiefelTangentToMatrix n v (stiefelTangentLift n V v) = V (colFrameToMatrix n v.1) := by
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  set Q := colFrameToMatrix n v.1
  set lhs := stiefelTangentToMatrix n v (stiefelTangentLift n V v)
  have hmem : lhs - V Q ∈ stiefelTangentSubspace Q := by
    refine (stiefelTangentSubspace Q).sub_mem ?_ hV
    rw [← range_stiefelTangentToMatrix n v]
    exact LinearMap.mem_range_self _ _
  rw [← range_stiefelTangentToMatrix n v] at hmem
  rcases hmem with ⟨w, hw⟩
  simp only [LinearIsometry.coe_toLinearMap] at hw
  have hinner : ⟪lhs - V Q, stiefelTangentToMatrix n v w⟫_ℝ = 0 := by
    rw [inner_sub_left]
    have h1 : ⟪lhs, stiefelTangentToMatrix n v w⟫_ℝ = ⟪V Q, stiefelTangentToMatrix n v w⟫_ℝ := by
      dsimp only [lhs]
      rw [frobenius_inner_stiefelTangentToMatrix n v]
      dsimp only [stiefelTangentLift]
      rw [Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, frobeniusInnerCLM_apply,
        LinearIsometry.coe_toLinearMap]
    linarith
  rw [hw, inner_self_eq_zero] at hinner
  exact sub_eq_zero.mp hinner

private lemma mvfderiv_colFrame_entry_eq {n : ℕ}
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) (i j : Fin n)
    (w : TangentSpace (stiefelModel n) v) :
    stiefelTangentToMatrix n v w i j =
      mvfderiv (stiefelModel n) (fun u ↦ colFrameToMatrix n u.1 i j) v w := by
  have hsub : MDifferentiableAt (stiefelModel n) 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin n))
      (Subtype.val : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n → _) v :=
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin n)) n (r := 1)).mdifferentiableAt
      one_ne_zero
  let L : (Fin n → EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (matrixEntryCLM i j).comp (colFrameToMatrix n).toContinuousLinearMap
  have heq : (fun u : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      colFrameToMatrix n u.1 i j) = L ∘ Subtype.val := by
    funext u; simp [L]
  rw [heq, L.mvfderiv_comp_apply hsub w, stiefelTangentToMatrix_apply]
  dsimp only [L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, matrixEntryCLM_apply]

/-- Smoothness (`C^r`, `r : ℕ∞`) of `stiefelTangentLift n V` when `V` is `C^r` on matrices. -/
theorem contMDiff_stiefelTangentLift (n : ℕ)
    {V : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {r : ℕ∞}
    (hV : ContDiff ℝ r V) :
    ContMDiff (stiefelModel n) (stiefelModel n).tangent r
      (fun v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        (⟨v, stiefelTangentLift n V v⟩ :
          TangentBundle (stiefelModel n) (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n))) := by
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (stiefelModel n) ∞
      (Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ)
      (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦ TangentSpace (stiefelModel n) w) :=
    Bundle.instIsContMDiffRiemannianBundle (stiefelEuclideanMetric n)
  let _ : IsContMDiffRiemannianBundle (stiefelModel n) (r : ℕ∞ω)
      (Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ)
      (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦ TangentSpace (stiefelModel n) w) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr (le_top : r ≤ ⊤))
  have _ : IsManifold (stiefelModel n) ((r : ℕ∞ω) + 1)
      (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :=
    stiefelEuclidean_isManifold n _
  intro a
  let E := Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ
  refine Riemannian.Tensor.contMDiffAt_rieszDual (I := stiefelModel n) (n := (r : ℕ∞ω))
    a (mem_chart_source _ a) fun k ↦ ?_
  let s := (trivializationAt E (TangentSpace (stiefelModel n)) a).baseSet
  have hs : IsOpen s := (trivializationAt E (TangentSpace (stiefelModel n)) a).open_baseSet
  have ha : a ∈ s := FiberBundle.mem_baseSet_trivializationAt' a
  have hV_mdiff (i j : Fin n) : ContMDiff (stiefelModel n) 𝓘(ℝ) (r : ℕ∞ω)
      (fun y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦ V (colFrameToMatrix n y.1) i j) := by
    have heq : (fun y : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
          V (colFrameToMatrix n y.1) i j) =
        (matrixEntryCLM i j) ∘ V ∘ (colFrameToMatrix n) ∘ Subtype.val := by
      funext y; simp
    rw [heq]
    exact (matrixEntryCLM i j).contDiff.contMDiff.comp
      (hV.contMDiff.comp ((colFrameToMatrix n).toContinuousLinearMap.contDiff.contMDiff.comp
        (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin n)) n)))
  have hframe : ContMDiffOn (stiefelModel n) (stiefelModel n).tangent (r : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := stiefelModel n) a k y))
      s :=
    Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := stiefelModel n) (n := (r : ℕ∞ω)) a k
  have hd_entry (i j : Fin n) : ContMDiffAt (stiefelModel n) 𝓘(ℝ) (r : ℕ∞ω)
      (fun y ↦ mvfderiv (stiefelModel n) (fun u ↦ colFrameToMatrix n u.1 i j) y
        (Riemannian.Tensor.chartLocalFrame (I := stiefelModel n) a k y)) a := by
    have hcoord : ContMDiffOn (stiefelModel n) 𝓘(ℝ) ((r : ℕ∞ω) + 1)
        (fun u : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦ colFrameToMatrix n u.1 i j) s := by
      have heq : (fun u : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
            colFrameToMatrix n u.1 i j) =
          (matrixEntryCLM i j) ∘ (colFrameToMatrix n) ∘ Subtype.val := by
        funext u; simp
      rw [heq]
      exact ((matrixEntryCLM i j).contDiff.contMDiff.comp
        ((colFrameToMatrix n).toContinuousLinearMap.contDiff.contMDiff.comp
          (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin n)) n))).contMDiffOn
    exact (hcoord.contMDiffOn_mvfderiv_apply hs hframe le_rfl).contMDiffAt (hs.mem_nhds ha)
  have hsum : ContMDiffAt (stiefelModel n) 𝓘(ℝ) (r : ℕ∞ω)
      (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        V (colFrameToMatrix n y.1) i j *
          mvfderiv (stiefelModel n) (fun u ↦ colFrameToMatrix n u.1 i j) y
            (Riemannian.Tensor.chartLocalFrame (I := stiefelModel n) a k y)) a :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
      ((hV_mdiff i j a).mul (hd_entry i j))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    frobeniusInnerCLM_apply, LinearIsometry.coe_toLinearMap, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mvfderiv_colFrame_entry_eq]

/-- `ojaFlowField A` is `C^r` (`r : ℕ∞ω`) on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem contDiff_ojaFlowField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r : ℕ∞ω} :
    ContDiff ℝ r (ojaFlowField A) := by
  refine contDiff_matrix_of_entries fun i j ↦ ?_
  have hqAq (a b : Fin n) :
      ContDiff ℝ r fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Qᵀ * A * Q) a b := by
    have heq : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Qᵀ * A * Q) a b) =
        fun Q ↦ ∑ y : Fin n, ∑ x : Fin n,
          A x y * (matrixEntryCLM x a Q * matrixEntryCLM y b Q) := by
      funext Q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, matrixEntryCLM_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [heq]
    exact ContDiff.sum fun y _ ↦ ContDiff.sum fun x _ ↦
      contDiff_const.mul ((matrixEntryCLM x a).contDiff.mul (matrixEntryCLM y b).contDiff)
  have hskew (a b : Fin n) :
      ContDiff ℝ r fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ojaSkew A Q a b := by
    simp only [ojaSkew_apply]
    split_ifs
    · exact hqAq a b
    · exact (hqAq a b).neg
    · exact contDiff_const
  have hprod : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ojaFlowField A Q i j) =
      fun Q ↦ ∑ k : Fin n, matrixEntryCLM i k Q * ojaSkew A Q k j := by
    funext Q; simp [ojaFlowField_def, Matrix.mul_apply]
  rw [hprod]
  exact ContDiff.sum fun k _ ↦ (matrixEntryCLM i k).contDiff.mul (hskew k j)

/-- Smooth lift of `ojaFlowField A` to a tangent vector field on
`TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n`. -/
def stiefelOjaField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) : TangentSpace (stiefelModel n) v :=
  stiefelTangentLift n (ojaFlowField A) v

theorem stiefelOjaField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    stiefelOjaField A v = stiefelTangentLift n (ojaFlowField A) v := by rfl

/-- Regularity (`C^r`, `r : ℕ∞`) of `stiefelOjaField A` on `TauCeti.stiefel`. -/
theorem contMDiff_stiefelOjaField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r : ℕ∞} :
    ContMDiff (stiefelModel n) (stiefelModel n).tangent r
      (fun v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        (⟨v, stiefelOjaField A v⟩ :
          TangentBundle (stiefelModel n) (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n))) :=
  contMDiff_stiefelTangentLift n (contDiff_ojaFlowField A)

/-- For symmetric `A`, `stiefelOjaField A` pushes forward via `stiefelTangentToMatrix` to
`ojaFlowField A (colFrameToMatrix n v.1)`. -/
theorem stiefelTangentToMatrix_stiefelOjaField {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    stiefelTangentToMatrix n v (stiefelOjaField A v) = ojaFlowField A (colFrameToMatrix n v.1) := by
  have hQ : colFrameToMatrix n v.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2
  refine stiefelTangentToMatrix_stiefelTangentLift n (ojaFlowField A) v ?_
  rw [mem_stiefelTangentSubspace_iff_exists_skew hQ]
  exact ⟨ojaSkew A (colFrameToMatrix n v.1),
    by rw [ojaSkew_transpose hA, add_neg_cancel], ojaFlowField_def A _⟩

/-- For symmetric `A`, `stiefelOjaField A v = 0` iff
`ojaFlowField A (colFrameToMatrix n v.1) = 0`. -/
theorem stiefelOjaField_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    stiefelOjaField A v = 0 ↔ ojaFlowField A (colFrameToMatrix n v.1) = 0 := by
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  rw [← stiefelTangentToMatrix_stiefelOjaField hA v]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ (stiefelTangentToMatrix n v).injective (h.trans (map_zero _).symm)⟩

private lemma mvfderiv_stiefelWeightedRayleigh_eq {n : ℕ} {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (w : TangentSpace (stiefelModel n) v) :
    mvfderiv (stiefelModel n) (stiefelWeightedRayleigh A N) v w =
      ⟪gradient (weightedRayleighQuotient A N) (colFrameToMatrix n v.1),
        stiefelTangentToMatrix n v w⟫_ℝ := by
  let _ : RiemannianBundle (fun u : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) u) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  have hsub := TauCeti.Manifold.inner_mgradient (I := stiefelModel n)
    (f := weightedRayleighQuotient A N ∘ colFrameToMatrix n ∘ Subtype.val) (x := v) w
  have heq : stiefelWeightedRayleigh A N =
      weightedRayleighQuotient A N ∘ colFrameToMatrix n ∘ Subtype.val := rfl
  rw [heq, ← hsub, ← frobenius_inner_stiefelTangentToMatrix n v,
    stiefelTangentToMatrix_mgradient_weightedRayleighQuotient hA hN v,
    ← stiefelTangentProj_gradient_weightedRayleighQuotient hA hN]
  have hw : stiefelTangentToMatrix n v w ∈ stiefelTangentSubspace (colFrameToMatrix n v.1) := by
    rw [← range_stiefelTangentToMatrix n v]
    exact LinearMap.mem_range_self _ _
  exact frobenius_inner_stiefelTangentProj_left
    ((mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2) _ hw

/-- On `TauCeti.stiefel`, `-stiefelWeightedRayleigh (diag lmb) (diag mu)` is a strict Lyapunov
function for `stiefelOjaField (diag lmb)` when `StrictAnti mu` and `Function.Injective lmb`
(Lemma 4.2(i)–(iii) lifted to the manifold). -/
theorem isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh {n : ℕ}
    {lmb mu : Fin n → ℝ} (hlmb : Function.Injective lmb) (hmu : StrictAnti mu) :
    IsStrictLyapunovField (stiefelModel n) (stiefelOjaField (Matrix.diagonal lmb))
      (fun v ↦ -stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu) v) := by
  rw [isStrictLyapunovField_iff]
  intro v hv
  have hQ : colFrameToMatrix n v.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2
  have hF_ne : ojaFlowField (Matrix.diagonal lmb) (colFrameToMatrix n v.1) ≠ 0 :=
    mt (stiefelOjaField_eq_zero_iff (Matrix.isSymm_diagonal lmb) v).mpr hv
  have hnot_mem : colFrameToMatrix n v.1 ∉ signedPermSet n :=
    mt (ojaFlowField_diagonal_eq_zero_iff_mem_signedPermSet hlmb hQ).mpr hF_ne
  have hsum_ne : ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
      (mu k - mu j) * ((colFrameToMatrix n v.1).col k ⬝ᵥ
        (Matrix.diagonal lmb *ᵥ (colFrameToMatrix n v.1).col j)) ^ 2 ≠ 0 :=
    mt (sum_weightedRayleigh_dissipation_eq_zero_iff hlmb hmu hQ).mp hnot_mem
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
      (mu k - mu j) * ((colFrameToMatrix n v.1).col k ⬝ᵥ
        (Matrix.diagonal lmb *ᵥ (colFrameToMatrix n v.1).col j)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k hk ↦
      mul_nonneg (sub_nonneg.mpr (hmu (Finset.mem_Iio.mp hk)).le) (sq_nonneg _)
  have hsum_pos := lt_of_le_of_ne hsum_nonneg (Ne.symm hsum_ne)
  have hderiv : mvfderiv (stiefelModel n)
      (fun w ↦ -stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu) w) v
      (stiefelOjaField (Matrix.diagonal lmb) v) =
      -2 * ∑ j : Fin n, ∑ k ∈ Finset.Iio j,
        (mu k - mu j) * ((colFrameToMatrix n v.1).col k ⬝ᵥ
          (Matrix.diagonal lmb *ᵥ (colFrameToMatrix n v.1).col j)) ^ 2 := by
    change mvfderiv (stiefelModel n)
      (-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) v
      (stiefelOjaField (Matrix.diagonal lmb) v) = _
    rw [mvfderiv_neg, neg_apply,
      mvfderiv_stiefelWeightedRayleigh_eq (Matrix.isSymm_diagonal lmb)
        (Matrix.isSymm_diagonal mu),
      stiefelTangentToMatrix_stiefelOjaField (Matrix.isSymm_diagonal lmb),
      ← inner_neg_left, gradient_weightedRayleighQuotient (Matrix.isSymm_diagonal lmb)
        (Matrix.isSymm_diagonal mu),
      inner_neg_two_smul_mul_diagonal_ojaFlowField (Matrix.isSymm_diagonal lmb) mu]
  linarith

/-- Theorem 4.1 (, repaired with free energy `-stiefelWeightedRayleigh`):
explicit smooth Bárta–Chill–Fašangová Riemannian metric `\tilde{g}` on the open
non-equilibrium locus `nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb)) _`. -/
def stiefelBartaMetric {n : ℕ} (lmb mu : Fin n → ℝ) (hlmb : Function.Injective lmb)
    (hmu : StrictAnti mu) :
    Bundle.ContMDiffRiemannianMetric (stiefelModel n) ∞
      (Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ)
      (fun x : nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb))
          (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞))).continuous ↦
        TangentSpace (stiefelModel n) x) :=
  bartaMetric (stiefelModel n) (stiefelEuclideanMetric n)
    (stiefelOjaField (Matrix.diagonal lmb))
    (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞)))
    (-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu))
    ((contMDiff_stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)).neg)
    (isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh hlmb hmu)

theorem stiefelBartaMetric_def {n : ℕ} (lmb mu : Fin n → ℝ) (hlmb : Function.Injective lmb)
    (hmu : StrictAnti mu) :
    stiefelBartaMetric lmb mu hlmb hmu =
      bartaMetric (stiefelModel n) (stiefelEuclideanMetric n)
        (stiefelOjaField (Matrix.diagonal lmb))
        (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞)))
        (-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu))
        ((contMDiff_stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)).neg)
        (isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh hlmb hmu) := by rfl

/-- Theorem 4.1 (, repaired): with respect to `stiefelBartaMetric`, the
Riemannian gradient of `-stiefelWeightedRayleigh` on `nonEquilibriaOpens` is `-stiefelOjaField`. -/
theorem stiefelBartaMetric_mgradient {n : ℕ} (lmb mu : Fin n → ℝ)
    (hlmb : Function.Injective lmb) (hmu : StrictAnti mu)
    (Q : nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb))
      (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞))).continuous) :
    let _ : RiemannianBundle
        (fun x : nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb))
          (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞))).continuous ↦
          TangentSpace (stiefelModel n) x) :=
      ⟨(stiefelBartaMetric lmb mu hlmb hmu).toRiemannianMetric⟩
    TauCeti.Manifold.mgradient (stiefelModel n)
        ((-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) ∘ Subtype.val) Q =
      -(TauCeti.Manifold.tangentSpaceOpenEquiv (I := stiefelModel n) Q).symm
        (stiefelOjaField (Matrix.diagonal lmb) Q.1) :=
  bartaMetric_mgradient (stiefelEuclideanMetric n) (stiefelOjaField (Matrix.diagonal lmb))
    (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞)))
    (-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu))
    ((contMDiff_stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)).neg)
    (isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh hlmb hmu) Q

/-- **Erratum #1 witness (Theorem 4.1, )**: on `n = 2`,
`lmb = ![2, 1]`, `mu = ![1, 0]`, `Q₀ = Matrix.of ![![3/5, -4/5], ![4/5, 3/5]] ∈ O(2)`,
`ojaFlowField (diag lmb) Q₀ ≠ 0`, `⟪∇ E(Q₀), F(Q₀)⟫ = 288/625 > 0`, and on `TauCeti.stiefel`,
`d(stiefelWeightedRayleigh)(v₀)(stiefelOjaField v₀) > 0`, refuting `IsStrictLyapunovField` for
`+stiefelWeightedRayleigh`. -/
theorem erratum1_weightedRayleigh_not_strictLyapunov :
    let lmb : Fin 2 → ℝ := ![2, 1]
    let mu : Fin 2 → ℝ := ![1, 0]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ojaFlowField (Matrix.diagonal lmb) Q₀ ≠ 0 ∧
      0 < ⟪gradient (weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu)) Q₀,
        ojaFlowField (Matrix.diagonal lmb) Q₀⟫_ℝ ∧
      (∃ v₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2,
        colFrameToMatrix 2 v₀.1 = Q₀ ∧
        stiefelOjaField (Matrix.diagonal lmb) v₀ ≠ 0 ∧
        0 < mvfderiv (stiefelModel 2)
          (stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) v₀
          (stiefelOjaField (Matrix.diagonal lmb) v₀)) ∧
      ¬ IsStrictLyapunovField (stiefelModel 2) (stiefelOjaField (Matrix.diagonal lmb))
        (stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) := by
  dsimp only
  let lmb : Fin 2 → ℝ := ![2, 1]
  let mu : Fin 2 → ℝ := ![1, 0]
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdot : Q₀.col 0 ⬝ᵥ (Matrix.diagonal lmb *ᵥ Q₀.col 1) = -12 / 25 := by
    simp [Q₀, lmb, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hFne : ojaFlowField (Matrix.diagonal lmb) Q₀ ≠ 0 := by
    intro h0
    have h01 := (ojaFlowField_eq_zero_iff_offDiag_eq_zero (Matrix.isSymm_diagonal lmb) hQ₀).mp h0
      0 1 (by decide)
    rw [hdot] at h01
    norm_num at h01
  have hgrad_pos :
      0 < ⟪gradient (weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu)) Q₀,
        ojaFlowField (Matrix.diagonal lmb) Q₀⟫_ℝ := by
    have hneg := inner_gradient_neg_weightedRayleighQuotient_ojaFlowField
      (Matrix.isSymm_diagonal lmb) mu Q₀
    rw [gradient_neg_weightedRayleighQuotient (Matrix.isSymm_diagonal lmb)
        (Matrix.isSymm_diagonal mu) Q₀,
      ← gradient_weightedRayleighQuotient (Matrix.isSymm_diagonal lmb)
        (Matrix.isSymm_diagonal mu) Q₀,
      inner_neg_left] at hneg
    have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
    have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [Fin.sum_univ_two, hIio0, hIio1, Finset.sum_empty, Finset.sum_singleton, zero_add, hdot]
      at hneg
    simp only [mu, Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
    linarith
  let v₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨(colFrameToMatrix 2).symm Q₀, (mem_stiefel_colFrameToMatrix_symm_iff Q₀).mpr hQ₀⟩
  have hv₀_eq : colFrameToMatrix 2 v₀.1 = Q₀ := (colFrameToMatrix 2).apply_symm_apply Q₀
  have hv₀_ne : stiefelOjaField (Matrix.diagonal lmb) v₀ ≠ 0 := by
    rw [ne_eq, stiefelOjaField_eq_zero_iff (Matrix.isSymm_diagonal lmb), hv₀_eq]
    exact hFne
  have hmvf_pos : 0 < mvfderiv (stiefelModel 2)
      (stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) v₀
      (stiefelOjaField (Matrix.diagonal lmb) v₀) := by
    rw [mvfderiv_stiefelWeightedRayleigh_eq (Matrix.isSymm_diagonal lmb)
        (Matrix.isSymm_diagonal mu),
      stiefelTangentToMatrix_stiefelOjaField (Matrix.isSymm_diagonal lmb), hv₀_eq]
    exact hgrad_pos
  refine ⟨hQ₀, hFne, hgrad_pos, ⟨v₀, hv₀_eq, hv₀_ne, hmvf_pos⟩, ?_⟩
  intro hL
  rw [isStrictLyapunovField_iff] at hL
  linarith [hL v₀ hv₀_ne]

end Theorem41

section Section43

private lemma mvfderiv_neg_stiefelWeightedRayleigh {n : ℕ} {lmb mu : Fin n → ℝ}
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (X : TangentSpace (stiefelModel n) v) :
    mvfderiv (stiefelModel n)
        (-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) v X =
      -(2 * (Matrix.diagonal mu * (colFrameToMatrix n v.1)ᵀ * Matrix.diagonal lmb *
        stiefelTangentToMatrix n v X).trace) := by
  rw [mvfderiv_neg, neg_apply,
    mvfderiv_stiefelWeightedRayleigh_eq (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu),
    gradient_weightedRayleighQuotient (Matrix.isSymm_diagonal lmb) (Matrix.isSymm_diagonal mu),
    frobenius_inner_two_nsmul_mul, Matrix.diagonal_transpose, (Matrix.isSymm_diagonal lmb).eq]

private lemma bartaMetric_llgManifoldField_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I 1 M₀]
    {r : ℕ∞ω} (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    (hL : IsStrictLyapunovField I F ℰ)
    (Q : nonEquilibriaOpens F hF.continuous) (w : TangentSpace I Q.1) :
    let _ : RiemannianBundle (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x) :=
      ⟨(bartaMetric I g F hF ℰ hℰ hL).toRiemannianMetric⟩
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q
      (llgManifoldField I (ℰ ∘ Subtype.val) Q
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q).symm w)) =
      (-mvfderiv I ℰ Q.1 (F Q.1)) • w + mvfderiv I ℰ Q.1 w • F Q.1 + F Q.1 := by
  dsimp only
  let _ : RiemannianBundle (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x) :=
    ⟨(bartaMetric I g F hF ℰ hℰ hL).toRiemannianMetric⟩
  have hgrad := bartaMetric_mgradient g F hF ℰ hℰ hL Q
  dsimp only at hgrad
  have hnorm :
      ‖TauCeti.Manifold.mgradient I (ℰ ∘ Subtype.val) Q‖ ^ 2 = -mvfderiv I ℰ Q.1 (F Q.1) := by
    rw [hgrad, norm_neg, ← real_inner_self_eq_norm_sq,
      (bartaMetric I g F hF ℰ hℰ hL).inner_riemannianBundle Q,
      bartaMetric_inner_field, ContinuousLinearEquiv.apply_symm_apply]
  have hpair :
      inner ℝ (TauCeti.Manifold.mgradient I (ℰ ∘ Subtype.val) Q)
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q).symm w) =
        mvfderiv I ℰ Q.1 w := by
    rw [hgrad, inner_neg_left,
      (bartaMetric I g F hF ℰ hℰ hL).inner_riemannianBundle Q,
      bartaMetric_inner_field, ContinuousLinearEquiv.apply_symm_apply, neg_neg]
  rw [llgManifoldField_def, llgHamiltonian_def, hnorm, hpair, hgrad]
  simp only [map_sub, map_smul, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  simp only [smul_neg, sub_neg_eq_add]

/-- Pushforward of `llgManifoldField` under `stiefelBartaMetric` and `-stiefelWeightedRayleigh`
recovers `ojaLLGField` (`\eqref{eq:LLGtildeg}`) on `nonEquilibriaOpens`. -/
theorem stiefelTangentToMatrix_llgManifoldField_barta {n : ℕ} {lmb mu : Fin n → ℝ}
    (hlmb : Function.Injective lmb) (hmu : StrictAnti mu)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb))
      (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞))).continuous)
    (hS : (S (colFrameToMatrix n v.1.1))ᵀ = -(S (colFrameToMatrix n v.1.1))) :
    let _ : RiemannianBundle
        (fun x : nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb))
          (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞))).continuous ↦
          TangentSpace (stiefelModel n) x) :=
      ⟨(stiefelBartaMetric lmb mu hlmb hmu).toRiemannianMetric⟩
    stiefelTangentToMatrix n v.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := stiefelModel n) v
          (llgManifoldField (stiefelModel n)
            ((-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)) ∘ Subtype.val)
            v
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := stiefelModel n) v).symm
              (stiefelTangentLift n (fun Q ↦ Q * S Q) v.1)))) =
      ojaLLGField (Matrix.diagonal lmb) (Matrix.diagonal mu) S (colFrameToMatrix n v.1.1) := by
  dsimp only [stiefelBartaMetric]
  let _ : RiemannianBundle
      (fun x : nonEquilibriaOpens (stiefelOjaField (Matrix.diagonal lmb))
        (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞))).continuous ↦
        TangentSpace (stiefelModel n) x) :=
    ⟨(stiefelBartaMetric lmb mu hlmb hmu).toRiemannianMetric⟩
  set Q := colFrameToMatrix n v.1.1
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (mem_orthogonalGroup_colFrameToMatrix_iff v.1.1).mpr v.1.2
  have hQS_mem : Q * S Q ∈ stiefelTangentSubspace Q := by
    rw [mem_stiefelTangentSubspace_iff_exists_skew hQ]
    exact ⟨S Q, by rw [hS, add_neg_cancel], rfl⟩
  have hlift : stiefelTangentLift n (fun Q' ↦ Q' * S Q') v.1 =
      stiefelTangentLift n (fun _ ↦ Q * S Q) v.1 := by
    dsimp only [stiefelTangentLift]
  rw [hlift]
  have hmain := bartaMetric_llgManifoldField_eq (stiefelModel n) (stiefelEuclideanMetric n)
    (stiefelOjaField (Matrix.diagonal lmb))
    (contMDiff_stiefelOjaField (Matrix.diagonal lmb) (r := (⊤ : ℕ∞)))
    (-stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu))
    ((contMDiff_stiefelWeightedRayleigh (Matrix.diagonal lmb) (Matrix.diagonal mu)).neg)
    (isStrictLyapunovField_stiefelOjaField_neg_weightedRayleigh hlmb hmu)
    v (stiefelTangentLift n (fun _ ↦ Q * S Q) v.1)
  dsimp only at hmain
  rw [hmain]
  let _ : RiemannianBundle (fun u : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) u) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  rw [map_add, map_add, map_smul, map_smul,
    stiefelTangentToMatrix_stiefelTangentLift n (fun _ ↦ Q * S Q) v.1 hQS_mem,
    stiefelTangentToMatrix_stiefelOjaField (Matrix.isSymm_diagonal lmb),
    mvfderiv_neg_stiefelWeightedRayleigh,
    mvfderiv_neg_stiefelWeightedRayleigh,
    stiefelTangentToMatrix_stiefelOjaField (Matrix.isSymm_diagonal lmb),
    stiefelTangentToMatrix_stiefelTangentLift n (fun _ ↦ Q * S Q) v.1 hQS_mem,
    ojaLLGField_def]
  simp only [Matrix.mul_assoc, neg_neg, neg_smul, sub_eq_add_neg]
  abel

/-- Pushforward of `llgManifoldField` under `stiefelEuclideanMetric n` and
`-stiefelWeightedRayleigh` recovers `brockettLLGField` (`\eqref{eq:LLGg}`). -/
theorem stiefelTangentToMatrix_llgManifoldField_euclidean {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hN : N.IsSymm)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (hS : (S (colFrameToMatrix n v.1))ᵀ = -(S (colFrameToMatrix n v.1))) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    stiefelTangentToMatrix n v
        (llgManifoldField (stiefelModel n) (-stiefelWeightedRayleigh A N) v
          (stiefelTangentLift n (fun Q ↦ Q * S Q) v)) =
      brockettLLGField A N S (colFrameToMatrix n v.1) := by
  dsimp only
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  set Q := colFrameToMatrix n v.1
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2
  have hQS_mem : Q * S Q ∈ stiefelTangentSubspace Q := by
    rw [mem_stiefelTangentSubspace_iff_exists_skew hQ]
    exact ⟨S Q, by rw [hS, add_neg_cancel], rfl⟩
  have hgrad : stiefelTangentToMatrix n v
      (TauCeti.Manifold.mgradient (stiefelModel n) (-stiefelWeightedRayleigh A N) v) =
      -brockettField A N Q := by
    rw [TauCeti.Manifold.mgradient_neg, map_neg]
    exact congrArg Neg.neg (stiefelTangentToMatrix_mgradient_weightedRayleighQuotient hA hN v)
  have hnorm :
      ‖TauCeti.Manifold.mgradient (stiefelModel n) (-stiefelWeightedRayleigh A N) v‖ ^ 2 =
        ‖brockettField A N Q‖ ^ 2 := by
    rw [← (stiefelTangentToMatrix n v).norm_map, hgrad, norm_neg]
  have hpair :
      inner ℝ (TauCeti.Manifold.mgradient (stiefelModel n) (-stiefelWeightedRayleigh A N) v)
          (stiefelTangentLift n (fun Q' ↦ Q' * S Q') v) =
        -⟪brockettField A N Q, Q * S Q⟫_ℝ := by
    rw [← frobenius_inner_stiefelTangentToMatrix n v, hgrad,
      stiefelTangentToMatrix_stiefelTangentLift n (fun Q' ↦ Q' * S Q') v hQS_mem, inner_neg_left]
  rw [llgManifoldField_def, llgHamiltonian_def, hnorm, hpair, map_sub, map_sub, map_smul,
    map_smul, hgrad, stiefelTangentToMatrix_stiefelTangentLift n (fun Q' ↦ Q' * S Q') v hQS_mem,
    brockettLLGField_def]
  simp only [neg_smul, smul_neg, sub_neg_eq_add]
  abel

/-- **Erratum #2 witness (`\eqref{eq:LLGg}`, Section 4.3)**: on `n = 2`, `lmb = ![2, 1]`,
`N = Matrix.diagonal ![1, 0]`, `Q = 1 ∈ O(2)`, `S = Matrix.of ![![0, 1], ![-1, 0]]`, the printed
trace factor `2 * tr(Q^T A Q N^2 - (Q^T A Q N)^2) = -4 ≠ 0 = ‖brockettField A N Q‖ ^ 2`, and the
printed `\eqref{eq:LLGg}` matrix formula differs from `brockettLLGField A N (fun _ ↦ S) Q`. -/
theorem erratum2_printed_LLGg_norm_ne :
    let lmb : Fin 2 → ℝ := ![2, 1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let printedNorm : ℝ :=
      2 * ((Qᵀ * Matrix.diagonal lmb * Q) * (N * N) -
        (Qᵀ * Matrix.diagonal lmb * Q * N) * (Qᵀ * Matrix.diagonal lmb * Q * N)).trace
    let printedLLG : Matrix (Fin 2) (Fin 2) ℝ :=
      printedNorm • (Q * S) -
        ((N * Qᵀ * Matrix.diagonal lmb * Q * S -
          Qᵀ * Matrix.diagonal lmb * Q * N * S).trace) •
          brockettField (Matrix.diagonal lmb) N Q +
        brockettField (Matrix.diagonal lmb) N Q
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Sᵀ = -S ∧
      printedNorm = -4 ∧
      ‖brockettField (Matrix.diagonal lmb) N Q‖ ^ 2 = 0 ∧
      printedNorm ≠ ‖brockettField (Matrix.diagonal lmb) N Q‖ ^ 2 ∧
      printedLLG ≠ brockettLLGField (Matrix.diagonal lmb) N (fun _ ↦ S) Q := by
  dsimp only
  let lmb : Fin 2 → ℝ := ![2, 1]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := one_mem _
  have hS : Sᵀ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hB : brockettField (Matrix.diagonal lmb) N Q = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, brockettField_def, lmb, N]
  have hnorm0 : ‖brockettField (Matrix.diagonal lmb) N Q‖ ^ 2 = 0 := by
    rw [hB, norm_zero, zero_pow two_ne_zero]
  have hprinted :
      2 * ((Qᵀ * Matrix.diagonal lmb * Q) * (N * N) -
        (Qᵀ * Matrix.diagonal lmb * Q * N) * (Qᵀ * Matrix.diagonal lmb * Q * N)).trace = -4 := by
    simp [Q, lmb, N, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hmat_ne :
      (2 * ((Qᵀ * Matrix.diagonal lmb * Q) * (N * N) -
        (Qᵀ * Matrix.diagonal lmb * Q * N) * (Qᵀ * Matrix.diagonal lmb * Q * N)).trace) •
          (Q * S) -
        ((N * Qᵀ * Matrix.diagonal lmb * Q * S -
          Qᵀ * Matrix.diagonal lmb * Q * N * S).trace) •
          brockettField (Matrix.diagonal lmb) N Q +
        brockettField (Matrix.diagonal lmb) N Q ≠
      brockettLLGField (Matrix.diagonal lmb) N (fun _ ↦ S) Q := by
    rw [hprinted, hB, smul_zero, sub_zero, add_zero, brockettLLGField_def, hB, norm_zero,
      zero_pow two_ne_zero, zero_smul, inner_zero_left, zero_smul, sub_zero, add_zero]
    intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp [Q, S] at h01
  exact ⟨hQ, hS, hprinted, hnorm0, by rw [hprinted, hnorm0]; norm_num, hmat_ne⟩

end Section43

end Papers.arxiv_2202_11308
