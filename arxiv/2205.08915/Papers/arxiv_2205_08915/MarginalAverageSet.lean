module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2205_08915.ChebyshevTypicality
public import Papers.arxiv_2205_08915.UhlmannMajorization

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Geometry of the Marginal Average Set and Uniform Quantum Typicality

This module proves compactness, convexity, maximally mixed inclusion, and affine-span geometry for
the marginal average set $S_n(\rho)$, together with uniform quantum typicality approximation from
Henrik Wilming, *"Correlations in typicality and an affirmative solution to the exact catalytic
entropy conjecture"*, `arXiv:2205.08915v2`.

## Main declarations

* `Papers.arxiv_2205_08915.convex_marginalAverageSet`,
  `Papers.arxiv_2205_08915.isCompact_marginalAverageSet`,
  `Papers.arxiv_2205_08915.isClosed_marginalAverageSet`,
  `Papers.arxiv_2205_08915.quantumMajorizes_subset_marginalAverageSet`,
  `Papers.arxiv_2205_08915.maximallyMixed_mem_marginalAverageSet`
* `Papers.arxiv_2205_08915.marginalAverageSet_maximallyMixed_eq_singleton`,
  `Papers.arxiv_2205_08915.counterexample_lemma4_maximallyMixed_fin2`,
  `Papers.arxiv_2205_08915.exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed`,
  `Papers.arxiv_2205_08915.affineSpan_marginalAverageSet_eq_of_ne_maximallyMixed`
* `Papers.arxiv_2205_08915.dist_le_two_mul_traceDist_of_isHermitian`,
  `Papers.arxiv_2205_08915.exists_n_typicality_marginalAverageSet`,
  `Papers.arxiv_2205_08915.exists_n_typicality_marginalAverageSet_lt`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):

* Unlabelled Lemma 4 (lines 241–248, compactness, convexity, maximally mixed inclusion, and full
  affine dimension of $S_n(\rho)$): `convex_marginalAverageSet`, `isCompact_marginalAverageSet`,
  `isClosed_marginalAverageSet`, `maximallyMixed_mem_marginalAverageSet`,
  `exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed`,
  `affineSpan_marginalAverageSet_eq_of_ne_maximallyMixed`.
* Lemma 5 (`\label{lemma:typ}`, lines 252–277, uniform trace-distance approximation by
  $S_{n_\varepsilon}(\rho)$ when $H(\rho') > H(\rho) + 2\delta$):
  `dist_le_two_mul_traceDist_of_isHermitian`, `exists_n_typicality_marginalAverageSet`,
  `exists_n_typicality_marginalAverageSet_lt`.

## Formalization Notes

* Unlabelled Lemma 4 (lines 241–248 of `arXiv:2205.08915v2`) asserts unconditionally for every
  $\rho$ on $\mathbb{C}^d$ that $S_n(\rho)$ contains an open ball around $I / d$ and has full
  dimension in the set of density matrices. At $\rho = I / d$ ($d \ge 2$, $n \ge 1$),
  $(I / d)^{\otimes n} = I / d^n$ is unitarily invariant so $S_n(I / d) = \{I / d\}$
  (`marginalAverageSet_maximallyMixed_eq_singleton`, `counterexample_lemma4_maximallyMixed_fin2`).
  Assuming $\rho \neq I / d$ restores the relative open ball and full affine span
  (`exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed`,
  `affineSpan_marginalAverageSet_eq_of_ne_maximallyMixed`); downstream steps in the paper have
  $H(\rho) < H(\rho') \le \log_2 d$, forcing $\rho \neq I / d$.
-/

public section
noncomputable section

open Finset Function InformationTheory Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise MatrixOrder

namespace Papers.arxiv_2205_08915

/-! ### 1. Compactness, convexity, and maximally mixed inclusion for `marginalAverageSet` -/

section GeometryOfMarginalAverageSet

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma setOf_quantumMajorizes_eq_convexHull (ρ : Matrix d d ℂ) :
    {σ : Matrix d d ℂ | QuantumMajorizes ρ σ} =
      convexHull ℝ {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} :=
  Set.ext fun σ ↦ quantumMajorizes_def ρ σ

private lemma marginalAverageSet_eq_image (n : ℕ) (ρ : Matrix d d ℂ) :
    marginalAverageSet n ρ = avgMarginal '' ({σ : Matrix (Fin n → d) (Fin n → d) ℂ |
      QuantumMajorizes (tensorPower n ρ) σ} ∩ {σ | σ.IsDensityMatrix}) := by
  ext ρ'
  simp only [mem_marginalAverageSet_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Matrix.isDensityMatrix_iff]
  exact ⟨fun ⟨σ, hmaj, hpsd, htr, hEq⟩ ↦ ⟨σ, ⟨hmaj, hpsd, htr⟩, hEq.symm⟩,
    fun ⟨σ, ⟨hmaj, hpsd, htr⟩, hEq⟩ ↦ ⟨σ, hmaj, hpsd, htr, hEq.symm⟩⟩

private lemma isClosed_setOf_isDensityMatrix {m : Type*} [Fintype m] :
    IsClosed {σ : Matrix m m ℂ | σ.IsDensityMatrix} := by
  have hEq : {σ : Matrix m m ℂ | σ.IsDensityMatrix} =
      {σ : Matrix m m ℂ | σ.PosSemidef} ∩ {σ : Matrix m m ℂ | σ.trace = 1} :=
    Set.ext fun _ ↦ Matrix.isDensityMatrix_iff
  have htr : Continuous (fun σ : Matrix m m ℂ ↦ σ.trace) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  exact hEq ▸ isClosed_setOfPred_posSemidef.inter (isClosed_eq htr continuous_const)

/-- For every `n : ℕ` and matrix `ρ`, `marginalAverageSet n ρ` is convex over `ℝ`. -/
theorem convex_marginalAverageSet (n : ℕ) (ρ : Matrix d d ℂ) :
    Convex ℝ (marginalAverageSet n ρ) := by
  rw [marginalAverageSet_eq_image]
  exact ((convex_setOf_quantumMajorizes (tensorPower n ρ)).inter
    Matrix.convex_setOf_isDensityMatrix).is_linear_image (isLinearMap_avgMarginal n)

/-- The unitary orbit `{τ | UnitarilyEquiv ρ τ}` of any square complex matrix `ρ` is compact. -/
theorem isCompact_setOf_unitarilyEquiv (ρ : Matrix d d ℂ) :
    IsCompact {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} := by
  have hEq : {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ} =
      (fun U : Matrix d d ℂ ↦ U * ρ * star U) ''
        (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
    ext τ; simp only [Set.mem_ofPred_eq, unitarilyEquiv_def, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨U, hU, hτ⟩ ↦ ⟨U, hU, hτ.symm⟩, fun ⟨U, hU, hτ⟩ ↦ ⟨U, hU, hτ.symm⟩⟩
  have hcont : Continuous (fun U : Matrix d d ℂ ↦ U * ρ * star U) :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose
  exact hEq ▸ TauCeti.Matrix.isCompact_unitaryGroup.image hcont

/-- The set `{σ | QuantumMajorizes ρ σ}` of matrices quantum-majorized by `ρ` is compact. -/
theorem isCompact_setOf_quantumMajorizes (ρ : Matrix d d ℂ) :
    IsCompact {σ : Matrix d d ℂ | QuantumMajorizes ρ σ} :=
  setOf_quantumMajorizes_eq_convexHull ρ ▸ IsCompact.convexHull (isCompact_setOf_unitarilyEquiv ρ)

/-- For every `n : ℕ` and matrix `ρ`, `marginalAverageSet n ρ` is compact. -/
theorem isCompact_marginalAverageSet (n : ℕ) (ρ : Matrix d d ℂ) :
    IsCompact (marginalAverageSet n ρ) := by
  rw [marginalAverageSet_eq_image]
  exact ((isCompact_setOf_quantumMajorizes (tensorPower n ρ)).inter_right
    isClosed_setOf_isDensityMatrix).image (continuous_avgMarginal n)

/-- For every `n : ℕ` and matrix `ρ`, `marginalAverageSet n ρ` is closed. -/
theorem isClosed_marginalAverageSet (n : ℕ) (ρ : Matrix d d ℂ) :
    IsClosed (marginalAverageSet n ρ) := (isCompact_marginalAverageSet n ρ).isClosed

/-- The `n`-fold tensor power of a unitary matrix belongs to the multipartite unitary group. -/
theorem tensorPower_mem_unitaryGroup (n : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    tensorPower n U.1 ∈ Matrix.unitaryGroup (Fin n → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPower_def,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  simp only [UnitarilyEquiv.unitary_mul_conjTranspose_self U, Matrix.piKronecker_one]

/-- Unitary equivalence is preserved by `n`-fold tensor powers. -/
theorem UnitarilyEquiv.tensorPower {ρ τ : Matrix d d ℂ} (h : UnitarilyEquiv ρ τ) (n : ℕ) :
    UnitarilyEquiv (Papers.arxiv_2205_08915.tensorPower n ρ)
      (Papers.arxiv_2205_08915.tensorPower n τ) := by
  rw [unitarilyEquiv_def] at h ⊢; rcases h with ⟨U, rfl⟩
  refine ⟨⟨_, tensorPower_mem_unitaryGroup n U⟩, ?_⟩
  simp only [tensorPower_def, Matrix.star_eq_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul]

omit [DecidableEq d] in
private lemma avgMarginal_tensorPower_of_trace_one {n : ℕ} (hn : 0 < n) {τ : Matrix d d ℂ}
    (htr : τ.trace = 1) : avgMarginal (tensorPower n τ) = τ :=
  avgMarginal_of_forall_marginal_eq hn fun _ ↦ by
    rw [tensorPower_def]
    exact Matrix.marginal_piKronecker_of_trace_one (fun _ : Fin n ↦ τ) fun _ _ ↦ htr

/-- For `0 < n` and any density matrix `ρ`, every matrix quantum-majorized by `ρ` belongs to
`marginalAverageSet n ρ`. -/
theorem quantumMajorizes_subset_marginalAverageSet {n : ℕ} (hn : 0 < n) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    {σ : Matrix d d ℂ | QuantumMajorizes ρ σ} ⊆ marginalAverageSet n ρ := by
  rw [setOf_quantumMajorizes_eq_convexHull]
  refine convexHull_min (fun τ hτ ↦ ?_) (convex_marginalAverageSet n ρ)
  rw [mem_marginalAverageSet_iff_of_isDensityMatrix hρ]
  exact ⟨tensorPower n τ, QuantumMajorizes.of_unitarilyEquiv (hτ.tensorPower n),
    (avgMarginal_tensorPower_of_trace_one hn (hτ.isDensityMatrix hρ).trace).symm⟩

private lemma sum_eigenvalues_of_isDensityMatrix {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ j : d, hρ.isHermitian.eigenvalues j = 1 := by
  have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.re_trace, map_sum] at htr; simpa using htr.symm

/-- On a nonempty finite index type `d`, the maximally mixed state `(card d)⁻¹ • 1` is a density
matrix. -/
theorem isDensityMatrix_maximallyMixed [Nonempty d] :
    ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)).IsDensityMatrix := by
  have heq : (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ) =
      (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast; rfl
  exact heq ▸ Matrix.isDensityMatrix_inv_card_smul_one

/-- Every density matrix `ρ` on a nonempty finite index type `d` quantum-majorizes `(card d)⁻¹ • 1`.
-/
theorem quantumMajorizes_maximallyMixed [Nonempty d] {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    QuantumMajorizes ρ ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) := by
  let u : d → ℝ := fun _ ↦ (Fintype.card d : ℝ)⁻¹
  have hu_mem : u ∈ convexHull ℝ
      (Set.range fun π : Equiv.Perm d ↦ hρ.isHermitian.eigenvalues ∘ π) := by
    rw [mem_convexHull_perm_iff_exists_doublyStochastic]
    refine ⟨Matrix.of fun _ _ ↦ (Fintype.card d : ℝ)⁻¹, mem_doublyStochastic_iff_sum.mpr ?_, ?_⟩
    · refine ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
        simp [nsmul_eq_mul]
    · ext i; simp [u, mulVec, dotProduct, ← mul_sum, sum_eigenvalues_of_isDensityMatrix hρ]
  have hdiag : diagConjMap (1 : Matrix.unitaryGroup d ℂ) u =
      (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ) := by
    ext i j; simp [diagConjMap_def, u, Matrix.one_apply]
  exact hdiag ▸ quantumMajorizes_diagConjMap_of_mem_convexHull hρ.isHermitian 1 hu_mem

/-- For `0 < n` and every density matrix `ρ` on a nonempty finite index type `d`, `(card d)⁻¹ • 1`
belongs to `marginalAverageSet n ρ`. -/
theorem maximallyMixed_mem_marginalAverageSet [Nonempty d] {n : ℕ} (hn : 0 < n)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ) ∈ marginalAverageSet n ρ :=
  quantumMajorizes_subset_marginalAverageSet hn hρ (quantumMajorizes_maximallyMixed hρ)

end GeometryOfMarginalAverageSet

/-! ### 2. Singleton collapse at `(card d)⁻¹ • 1` and full affine dimension for non-mixed states -/

/-- The `n`-fold tensor power of a scalar multiple of the identity matrix is `(c ^ n) • 1`. -/
theorem tensorPower_smul_one {d : Type*} [DecidableEq d] (n : ℕ) (c : ℂ) :
    tensorPower n (c • (1 : Matrix d d ℂ)) =
      (c ^ n) • (1 : Matrix (Fin n → d) (Fin n → d) ℂ) := by
  ext σ τ; rw [tensorPower_def, Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, mul_zero]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [Matrix.one_apply_ne hi])

section MaximallyMixedBoundaryAndAffineSpan

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma quantumMajorizes_smul_one_iff {m : Type*} [Fintype m] [DecidableEq m] (c : ℂ)
    (σ : Matrix m m ℂ) :
    QuantumMajorizes (c • (1 : Matrix m m ℂ)) σ ↔ σ = c • (1 : Matrix m m ℂ) := by
  have horbit : {τ : Matrix m m ℂ | UnitarilyEquiv (c • (1 : Matrix m m ℂ)) τ} =
      {c • (1 : Matrix m m ℂ)} := by
    ext τ; simp only [Set.mem_ofPred_eq, unitarilyEquiv_def, Set.mem_singleton_iff]
    refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun hτ ↦ ⟨1, by simp [hτ]⟩⟩
    rw [hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
  rw [quantumMajorizes_def, horbit, convexHull_singleton, Set.mem_singleton_iff]

/-- At `(card d)⁻¹ • 1` on a nonempty finite index type `d` (`0 < n`), `marginalAverageSet`
collapses to the singleton `{(card d)⁻¹ • 1}`. -/
theorem marginalAverageSet_maximallyMixed_eq_singleton [Nonempty d] {n : ℕ} (hn : 0 < n) :
    marginalAverageSet n ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) =
      {(Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)} := by
  set μ : Matrix d d ℂ := (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)
  refine Set.Subset.antisymm (fun ρ' hρ' ↦ ?_) (Set.singleton_subset_iff.mpr
    (maximallyMixed_mem_marginalAverageSet hn isDensityMatrix_maximallyMixed))
  rw [mem_marginalAverageSet_iff] at hρ'; rcases hρ' with ⟨σ, hmaj, _, _, rfl⟩
  have hpow : tensorPower n μ = ((Fintype.card d : ℂ)⁻¹ ^ n) • 1 :=
    tensorPower_smul_one n (Fintype.card d : ℂ)⁻¹
  have hσ : σ = tensorPower n μ := hpow ▸ (quantumMajorizes_smul_one_iff _ σ).mp (hpow ▸ hmaj)
  rw [hσ, avgMarginal_tensorPower_of_trace_one hn isDensityMatrix_maximallyMixed.trace]
  exact Set.mem_singleton μ

private lemma sub_convex_combo_right {m : Type*} (X Y : Matrix m m ℂ) (t : ℝ) :
    (t • X + (1 - t) • Y) - Y = t • (X - Y) := by rw [sub_smul, one_smul, smul_sub]; abel

private lemma exists_convex_combo_traceDist_lt {m : Type*} [Fintype m] [DecidableEq m]
    {X Y : Matrix m m ℂ} (hX : X.IsDensityMatrix) (hY : Y.IsDensityMatrix) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ (t • X + (1 - t) • Y).IsDensityMatrix ∧
      Matrix.traceDist (t • X + (1 - t) • Y) Y < r := by
  set D : ℝ := Matrix.traceDist X Y
  have hD : 0 ≤ D := Matrix.traceDist_nonneg X Y
  set t : ℝ := min (1 / 2) (r / (2 * (D + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_mul : t * (2 * (D + 1)) ≤ r :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (D + 1))).mp (min_le_right _ _)
  have hdens : (t • X + (1 - t) • Y).IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix hX hY ht_pos.le (by linarith) (by ring)
  have hsubC : (t • X + (1 - t) • Y) - Y = (t : ℂ) • (X - Y) :=
    (sub_convex_combo_right X Y t).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) t (X - Y))
  refine ⟨t, ht_pos, hdens, ?_⟩
  rw [traceDist_eq_traceNorm_div_two, hsubC, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht_pos.le, mul_div_assoc, ← traceDist_eq_traceNorm_div_two]
  nlinarith

/-- Concrete `2 × 2` qubit witness showing that at `ρ₀ = 2⁻¹ • 1` (`0 < n`), `marginalAverageSet`
collapses to `{ρ₀}`, contains no positive-radius trace-distance ball of density matrices around
`ρ₀`, and has strictly smaller affine span than the set of all qubit density matrices (refuting
unlabelled Lemma 4 at the maximally mixed state). -/
theorem counterexample_lemma4_maximallyMixed_fin2 {n : ℕ} (hn : 0 < n) :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • 1
    ρ₀.IsDensityMatrix ∧ marginalAverageSet n ρ₀ = {ρ₀} ∧
      (¬ ∃ r > 0, ∀ σ : Matrix (Fin 2) (Fin 2) ℂ,
        σ.IsDensityMatrix → Matrix.traceDist σ ρ₀ < r → σ ∈ marginalAverageSet n ρ₀) ∧
      affineSpan ℝ (marginalAverageSet n ρ₀) ≠
        affineSpan ℝ {σ : Matrix (Fin 2) (Fin 2) ℂ | σ.IsDensityMatrix} := by
  intro ρ₀
  have hρ₀_eq : ρ₀ = (Fintype.card (Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [ρ₀]
  have hρ₀_dens : ρ₀.IsDensityMatrix := hρ₀_eq ▸ isDensityMatrix_maximallyMixed
  have hsing : marginalAverageSet n ρ₀ = {ρ₀} :=
    hρ₀_eq ▸ marginalAverageSet_maximallyMixed_eq_singleton hn
  let pure0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hpure_dens : pure0.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp,
      by simp [pure0, Matrix.trace, Fin.sum_univ_two]⟩
  have hpure_ne : pure0 ≠ ρ₀ := fun h ↦ by
    simpa [pure0, ρ₀] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ RCLike.re (M 0 0)) h
  refine ⟨hρ₀_dens, hsing, ?_, fun hspan ↦ ?_⟩
  · rintro ⟨r, hr, hball⟩
    obtain ⟨t, ht_pos, hσ_dens, hdist_lt⟩ :=
      exists_convex_combo_traceDist_lt hpure_dens hρ₀_dens hr
    have hmem : t • pure0 + (1 - t) • ρ₀ = ρ₀ := by simpa [hsing] using hball _ hσ_dens hdist_lt
    have hsub0 : t • (pure0 - ρ₀) = 0 := by
      rw [← sub_convex_combo_right pure0 ρ₀ t, hmem, sub_self]
    exact hpure_ne (sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left ht_pos.ne'))
  · have hpure_mem : pure0 ∈ affineSpan ℝ {σ : Matrix (Fin 2) (Fin 2) ℂ | σ.IsDensityMatrix} :=
      subset_affineSpan ℝ _ hpure_dens
    rw [← hspan, hsing, AffineSubspace.mem_affineSpan_singleton] at hpure_mem
    exact hpure_ne hpure_mem

private lemma traceDist_diagConjMap {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (v w : m → ℝ) :
    Matrix.traceDist (diagConjMap U v) (diagConjMap U w) =
      (1 / 2 : ℝ) * ∑ i : m, |v i - w i| := by
  have hd : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) -
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ w) =
      Matrix.diagonal (fun i : m ↦ ((v i - w i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiff : diagConjMap U v - diagConjMap U w =
      U.1 * Matrix.diagonal (fun i : m ↦ ((v i - w i : ℝ) : ℂ)) *
        (star U : Matrix.unitaryGroup m ℂ).1 := by
    rw [diagConjMap_def, diagConjMap_def, ← Matrix.sub_mul, ← Matrix.mul_sub, hd, Unitary.coe_star]
  rw [traceDist_eq_traceNorm_div_two, hdiff, Matrix.traceNorm_mul_unitary,
    Matrix.traceNorm_unitary_mul, Matrix.traceNorm_diagonal, div_eq_inv_mul, one_div]
  exact congrArg ((2 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs])

private lemma traceDist_sub_smul_one_of_isHermitian {σ : Matrix d d ℂ} (hσ : σ.IsHermitian)
    (c : ℝ) : Matrix.traceDist σ ((c : ℂ) • (1 : Matrix d d ℂ)) =
      (1 / 2 : ℝ) * ∑ j : d, |hσ.eigenvalues j - c| := by
  let U := hσ.eigenvectorUnitary
  have hσ_eq : diagConjMap U hσ.eigenvalues = σ := by
    have hspec := hσ.spectral_theorem.symm
    rwa [Unitary.conjStarAlgAut_apply, ← diagConjMap_def] at hspec
  have hc_eq : diagConjMap U (fun _ : d ↦ c) = (c : ℂ) • (1 : Matrix d d ℂ) := by
    have hd : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ fun _ : d ↦ c) =
        (c : ℂ) • (1 : Matrix d d ℂ) := by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [diagConjMap_def, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Unitary.mul_star_self_of_mem U.2]
  conv_lhs => rw [← hσ_eq, ← hc_eq]
  exact traceDist_diagConjMap U hσ.eigenvalues fun _ ↦ c

private lemma decSort_prefixSum_gap {N : ℕ} (hN : 2 ≤ N) {x : Fin N → ℝ}
    (hx_sum : ∑ i : Fin N, x i = 1) (hne : ∃ i : Fin N, TauCeti.decSort x i ≠ (N : ℝ)⁻¹) :
    ∃ δ₀ > 0, ∀ k : ℕ, 1 ≤ k → k < N →
      (k : ℝ) * (N : ℝ)⁻¹ + δ₀ ≤ TauCeti.prefixSum k (TauCeti.decSort x) := by
  set a := TauCeti.decSort x
  have ha_anti : Antitone a := TauCeti.decSort_antitone x
  have ha_sum : ∑ i : Fin N, a i = 1 := (TauCeti.sum_decSort x).trans hx_sum
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_unif : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have ha0_gt : (N : ℝ)⁻¹ < a ⟨0, by omega⟩ := by
    by_contra hle
    have hall : ∀ i ∈ (univ : Finset (Fin N)), a i ≤ (N : ℝ)⁻¹ := fun i _ ↦
      (ha_anti (Fin.le_def.mpr (Nat.zero_le i.1))).trans (not_lt.mp hle)
    rcases hne with ⟨i, hi⟩
    exact hi ((sum_eq_sum_iff_of_le hall).mp (ha_sum.trans hsum_unif.symm) i (mem_univ i))
  have ha_last_lt : a ⟨N - 1, by omega⟩ < (N : ℝ)⁻¹ := by
    by_contra hge
    have hall : ∀ i ∈ (univ : Finset (Fin N)), (N : ℝ)⁻¹ ≤ a i := fun i _ ↦
      (not_lt.mp hge).trans (ha_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))
    rcases hne with ⟨i, hi⟩
    exact hi ((sum_eq_sum_iff_of_le hall).mp (hsum_unif.trans ha_sum.symm) i (mem_univ i)).symm
  set δ₀ : ℝ := min (a ⟨0, by omega⟩ - (N : ℝ)⁻¹) ((N : ℝ)⁻¹ - a ⟨N - 1, by omega⟩)
  refine ⟨δ₀, lt_min (sub_pos.mpr ha0_gt) (sub_pos.mpr ha_last_lt), fun k hk1 hkN ↦ ?_⟩
  by_cases hik : (N : ℝ)⁻¹ ≤ a ⟨k - 1, by omega⟩
  · rw [TauCeti.prefixSum_eq_sum_castLE hkN.le a]
    let j₀ : Fin k := ⟨0, hk1⟩
    rw [← add_sum_erase univ (fun j : Fin k ↦ a (Fin.castLE hkN.le j)) (mem_univ j₀)]
    have herase : ((k - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤
        ∑ j ∈ (univ : Finset (Fin k)).erase j₀, a (Fin.castLE hkN.le j) := by
      calc ((k - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹
          = ∑ _j ∈ (univ : Finset (Fin k)).erase j₀, (N : ℝ)⁻¹ := by
            simp [card_erase_of_mem, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (univ : Finset (Fin k)).erase j₀, a (Fin.castLE hkN.le j) :=
            sum_le_sum fun j _ ↦ hik.trans (ha_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2)))
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
    rw [hk_cast, sub_one_mul] at herase
    have hδ0 : δ₀ ≤ a (Fin.castLE hkN.le j₀) - (N : ℝ)⁻¹ := min_le_left _ _
    linarith
  · have hik_lt : a ⟨k - 1, by omega⟩ < (N : ℝ)⁻¹ := not_le.mp hik
    have hpart := (TauCeti.prefixSum_decSort_add_prefixSum_incSort hkN.le x).trans hx_sum
    have hsub_le : N - k ≤ N := Nat.sub_le N k
    have hinc_le : TauCeti.prefixSum (N - k) (TauCeti.incSort x) ≤
        ((N - k : ℕ) : ℝ) * (N : ℝ)⁻¹ - δ₀ := by
      rw [TauCeti.prefixSum_eq_sum_castLE hsub_le (TauCeti.incSort x)]
      let j₀ : Fin (N - k) := ⟨0, by omega⟩
      rw [← add_sum_erase univ
        (fun j : Fin (N - k) ↦ TauCeti.incSort x (Fin.castLE hsub_le j)) (mem_univ j₀)]
      have hj0_eq : TauCeti.incSort x (Fin.castLE hsub_le j₀) = a ⟨N - 1, by omega⟩ := by
        rw [TauCeti.incSort_eq_decSort_rev]
        exact congrArg a (Fin.ext (by simp [j₀, Fin.val_rev]))
      have herase : ∑ j ∈ (univ : Finset (Fin (N - k))).erase j₀,
            TauCeti.incSort x (Fin.castLE hsub_le j) ≤ ((N - k - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ := by
        calc ∑ j ∈ (univ : Finset (Fin (N - k))).erase j₀,
              TauCeti.incSort x (Fin.castLE hsub_le j)
            ≤ ∑ _j ∈ (univ : Finset (Fin (N - k))).erase j₀, (N : ℝ)⁻¹ := sum_le_sum fun j _ ↦ by
              rw [TauCeti.incSort_eq_decSort_rev]
              refine (ha_anti ?_).trans hik_lt.le
              rw [Fin.le_def, Fin.val_rev]; have := j.2; change k - 1 ≤ N - (j.1 + 1); omega
          _ = ((N - k - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ := by simp [card_erase_of_mem, nsmul_eq_mul]
      have hcast : ((N - k - 1 : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N - k)
      rw [hcast, sub_one_mul] at herase
      linarith [min_le_right (a ⟨0, by omega⟩ - (N : ℝ)⁻¹) ((N : ℝ)⁻¹ - a ⟨N - 1, by omega⟩)]
    have hNk_id : (k : ℝ) * (N : ℝ)⁻¹ + ((N - k : ℕ) : ℝ) * (N : ℝ)⁻¹ = 1 := by
      rw [Nat.cast_sub hkN.le, ← add_mul, add_sub_cancel, mul_inv_cancel₀ hN_ne]
    linarith

/-- Whenever `ρ` is a density matrix on a nonempty finite index type `d` distinct from
`(card d)⁻¹ • 1` and `0 < n`, `marginalAverageSet n ρ` contains an open trace-distance ball around
`(card d)⁻¹ • 1` inside the affine hyperplane of unit-trace Hermitian matrices. -/
theorem exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed [Nonempty d]
    {n : ℕ} (hn : 0 < n) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hne : ρ ≠ (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) :
    ∃ r > 0, ∀ σ : Matrix d d ℂ, σ.IsHermitian → σ.trace = 1 →
      Matrix.traceDist σ ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) < r →
      σ.IsDensityMatrix ∧ σ ∈ marginalAverageSet n ρ := by
  let N : ℕ := Fintype.card d
  let e : Fin N ≃ d := (Fintype.equivFin d).symm
  let x_ρ : Fin N → ℝ := hρ.isHermitian.eigenvalues ∘ e
  have hx_sum : ∑ i : Fin N, x_ρ i = 1 :=
    (Equiv.sum_comp e hρ.isHermitian.eigenvalues).trans (sum_eigenvalues_of_isDensityMatrix hρ)
  have ha_ne : ∃ i : Fin N, TauCeti.decSort x_ρ i ≠ (N : ℝ)⁻¹ := by
    by_contra hall
    have hall' : ∀ i : Fin N, TauCeti.decSort x_ρ i = (N : ℝ)⁻¹ := fun i ↦
      not_ne_iff.mp fun h ↦ hall ⟨i, h⟩
    have heig_eq : ∀ j : d, hρ.isHermitian.eigenvalues j = (N : ℝ)⁻¹ := fun j ↦ by
      obtain ⟨π, hπ⟩ := TauCeti.exists_perm_decSort x_ρ
      simpa [x_ρ, hall'] using (congrFun hπ (π.symm (e.symm j))).symm
    have hdiag_eq : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.isHermitian.eigenvalues) =
        (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig_eq, N]
    have hspec := hρ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hdiag_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Unitary.mul_star_self_of_mem hρ.isHermitian.eigenvectorUnitary.2] at hspec
    exact hne hspec
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by have := Fintype.card_pos (α := d); omega
    rcases ha_ne with ⟨i, hi⟩
    have hsum1 : ∑ j : Fin N, TauCeti.decSort x_ρ j = TauCeti.decSort x_ρ i :=
      sum_eq_single i (fun j _ hji ↦ False.elim (hji (Fin.ext (by omega))))
        (fun hmem ↦ False.elim (hmem (mem_univ i)))
    have hai : TauCeti.decSort x_ρ i = 1 :=
      hsum1.symm.trans ((TauCeti.sum_decSort x_ρ).trans hx_sum)
    exact hi (by rw [hai, hN1]; norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨δ₀, hδ₀_pos, hgap⟩ := decSort_prefixSum_gap hN2 hx_sum ha_ne
  set r : ℝ := min ((N : ℝ)⁻¹ / 2) (δ₀ / (2 * (N : ℝ)))
  have hr_pos : 0 < r :=
    lt_min (half_pos (inv_pos.mpr hN_pos)) (div_pos hδ₀_pos (mul_pos zero_lt_two hN_pos))
  refine ⟨r, hr_pos, fun σ hσ_herm hσ_tr hdist ↦ ?_⟩
  have hdist_eq : Matrix.traceDist σ ((Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) =
      (1 / 2 : ℝ) * ∑ j : d, |hσ_herm.eigenvalues j - (N : ℝ)⁻¹| := by
    have hc : (((N : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card d : ℂ)⁻¹ := by push_cast [N]; rfl
    rw [← hc, traceDist_sub_smul_one_of_isHermitian hσ_herm]
  have hsum_abs_lt : ∑ j : d, |hσ_herm.eigenvalues j - (N : ℝ)⁻¹| < 2 * r := by
    rw [hdist_eq] at hdist; linarith
  have heig_bound : ∀ j : d, |hσ_herm.eigenvalues j - (N : ℝ)⁻¹| < 2 * r := fun j ↦
    (single_le_sum (fun i _ ↦ abs_nonneg (hσ_herm.eigenvalues i - (N : ℝ)⁻¹))
      (mem_univ j)).trans_lt hsum_abs_lt
  have hσ_psd : σ.PosSemidef := by
    rw [hσ_herm.posSemidef_iff_eigenvalues_nonneg]; intro j; change 0 ≤ hσ_herm.eigenvalues j
    linarith [(abs_lt.mp (heig_bound j)).1, min_le_left ((N : ℝ)⁻¹ / 2) (δ₀ / (2 * (N : ℝ)))]
  have hσ_dens : σ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hσ_psd, hσ_tr⟩
  let x_σ : Fin N → ℝ := hσ_herm.eigenvalues ∘ e
  have hxσ_sum : ∑ i : Fin N, x_σ i = 1 :=
    (Equiv.sum_comp e hσ_herm.eigenvalues).trans (sum_eigenvalues_of_isDensityMatrix hσ_dens)
  have hb_upper : ∀ i : Fin N, TauCeti.decSort x_σ i ≤ (N : ℝ)⁻¹ + δ₀ / (N : ℝ) := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    have hj : x_σ (Tuple.sortDesc x_σ i) - (N : ℝ)⁻¹ < 2 * r :=
      (abs_lt.mp (heig_bound (e (Tuple.sortDesc x_σ i)))).2
    have hr2 : 2 * r ≤ δ₀ / (N : ℝ) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_eq (by ring)
    linarith
  have hmaj_fin : TauCeti.MajorizedBy x_σ x_ρ := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
    refine ⟨fun k ↦ ?_, hxσ_sum.trans hx_sum.symm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rcases lt_or_ge k N with hk_lt | hk_ge
      · calc TauCeti.prefixSum k (TauCeti.decSort x_σ)
            = ∑ j : Fin k, TauCeti.decSort x_σ (Fin.castLE hk_lt.le j) :=
              TauCeti.prefixSum_eq_sum_castLE hk_lt.le _
          _ ≤ ∑ _j : Fin k, ((N : ℝ)⁻¹ + δ₀ / (N : ℝ)) := sum_le_sum fun _ _ ↦ hb_upper _
          _ = (k : ℝ) * (N : ℝ)⁻¹ + (k : ℝ) * (δ₀ / (N : ℝ)) := by simp [nsmul_eq_mul]
          _ ≤ (k : ℝ) * (N : ℝ)⁻¹ + δ₀ := by
              have hdiv_le : (k : ℝ) * (δ₀ / (N : ℝ)) ≤ (N : ℝ) * (δ₀ / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le)
                  (div_nonneg hδ₀_pos.le hN_pos.le)
              rw [mul_div_cancel₀ _ hN_pos.ne'] at hdiv_le; linarith
          _ ≤ TauCeti.prefixSum k (TauCeti.decSort x_ρ) := hgap k hk_pos hk_lt
      · rw [TauCeti.prefixSum_of_le hk_ge, TauCeti.prefixSum_of_le hk_ge,
          TauCeti.sum_decSort, TauCeti.sum_decSort, hxσ_sum, hx_sum]
  have hcmaj : ClassicalMajorizes hρ.isHermitian.eigenvalues hσ_herm.eigenvalues :=
    (classicalMajorizes_iff_majorizedBy_equiv e.symm).mpr hmaj_fin
  exact ⟨hσ_dens, quantumMajorizes_subset_marginalAverageSet hn hρ
    ((quantumMajorizes_iff_classicalMajorizes_eigenvalues hρ.isHermitian hσ_herm).mpr hcmaj)⟩

/-- Whenever `ρ` is a density matrix on a nonempty finite index type `d` distinct from
`(card d)⁻¹ • 1` and `0 < n`, `marginalAverageSet n ρ` has the same `ℝ`-affine span as the set of
all density matrices on `d`. -/
theorem affineSpan_marginalAverageSet_eq_of_ne_maximallyMixed [Nonempty d]
    {n : ℕ} (hn : 0 < n) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hne : ρ ≠ (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) :
    affineSpan ℝ (marginalAverageSet n ρ) =
      affineSpan ℝ {σ : Matrix d d ℂ | σ.IsDensityMatrix} := by
  refine le_antisymm (affineSpan_mono ℝ (marginalAverageSet_subset_isDensityMatrix hn ρ)) ?_
  rw [affineSpan_le]; intro X hX
  set μ : Matrix d d ℂ := (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)
  have hμ_span : μ ∈ affineSpan ℝ (marginalAverageSet n ρ) :=
    subset_affineSpan ℝ _ (maximallyMixed_mem_marginalAverageSet hn hρ)
  obtain ⟨r, hr, hball⟩ := exists_ball_subset_marginalAverageSet_of_ne_maximallyMixed hn hρ hne
  obtain ⟨t, ht_pos, hσ_dens, hdist_lt⟩ :=
    exists_convex_combo_traceDist_lt hX isDensityMatrix_maximallyMixed hr
  let σ_t : Matrix d d ℂ := t • X + (1 - t) • μ
  have hσ_span : σ_t ∈ affineSpan ℝ (marginalAverageSet n ρ) :=
    subset_affineSpan ℝ _ (hball σ_t hσ_dens.isHermitian hσ_dens.trace hdist_lt).2
  have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (marginalAverageSet n ρ)) t⁻¹
    hσ_span hμ_span hμ_span
  have hrecover : t⁻¹ • (σ_t -ᵥ μ) +ᵥ μ = X := by
    change t⁻¹ • (σ_t - μ) + μ = X
    rw [sub_convex_combo_right X μ t, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul,
      sub_add_cancel]
  rwa [hrecover] at hmem

end MaximallyMixedBoundaryAndAffineSpan

/-! ### 3. Eigenvalue-entropy bridges, sup-norm bound, and uniform quantum typicality -/

section QuantumTypicalityHelpers

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma isProbDist_eigenvalues_of_isDensityMatrix {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    IsProbDist hρ.isHermitian.eigenvalues :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ hρ.posSemidef.eigenvalues_nonneg i, sum_eigenvalues_of_isDensityMatrix hρ⟩

private lemma shannonEntropyBase2_eigenvalues_eq_vonNeumannEntropyTwo {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) : shannonEntropyBase2 hρ.eigenvalues = ρ.vonNeumannEntropyTwo := by
  rw [shannonEntropyBase2_eq_sum_negMulLog, Matrix.vonNeumannEntropyTwo_def,
    hρ.vonNeumannEntropy_eq_sum_negMulLog, div_eq_inv_mul]

/-- For matrices `σ, τ : Matrix d d ℂ` with Hermitian difference `σ - τ`, the entrywise sup-norm
distance `dist σ τ` is at most `2 * Matrix.traceDist σ τ`. -/
theorem dist_le_two_mul_traceDist_of_isHermitian {σ τ : Matrix d d ℂ}
    (h : (σ - τ).IsHermitian) : dist σ τ ≤ 2 * Matrix.traceDist σ τ := by
  have hentry_le (i j : d) : ‖(σ - τ) i j‖ ≤ 2 * Matrix.traceDist σ τ := by
    let U := h.eigenvectorUnitary
    let V : Matrix d d ℂ := U.1
    have htn : ∑ k : d, |h.eigenvalues k| = 2 * Matrix.traceDist σ τ := by
      rw [traceDist_eq_traceNorm_div_two, h.traceNorm_eq_sum_abs_eigenvalues]; ring
    have hentry : (σ - τ) i j =
        ∑ k : d, Complex.ofReal (h.eigenvalues k) * V i k * star (V j k) :=
      h.apply_eq_sum_eigenvalues i j
    rw [← htn, hentry]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_assoc]
    have hprod : ‖V i k‖ * ‖V j k‖ ≤ 1 := by
      nlinarith [norm_nonneg (V i k), norm_nonneg (V j k), norm_entry_le_one_of_unitary U i k,
        norm_entry_le_one_of_unitary U j k]
    exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans_eq (mul_one _)
  rw [dist_eq_norm, Matrix.norm_le_iff (mul_nonneg zero_le_two (Matrix.traceDist_nonneg σ τ))]
  exact hentry_le

omit [Fintype d] in
private lemma tensorPower_diagonal (n : ℕ) (v : d → ℝ) :
    tensorPower n (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v)) =
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ piVec (n := n) v) := by
  ext ω₁ ω₂; rw [tensorPower_def, Matrix.piKronecker_apply]
  by_cases h : ω₁ = ω₂
  · subst h; simp [piVec_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private lemma tensorPower_eq_diagConjMap_piVec (n : ℕ) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    tensorPower n ρ = diagConjMap ⟨tensorPower n hρ.eigenvectorUnitary.1,
        tensorPower_mem_unitaryGroup n hρ.eigenvectorUnitary⟩ (piVec (n := n) hρ.eigenvalues) := by
  have hspec := hρ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec; conv_lhs => rw [hspec]
  rw [diagConjMap_def, ← tensorPower_diagonal n hρ.eigenvalues]
  simp only [tensorPower_def, Matrix.star_eq_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul]

private lemma quantumMajorizes_diagonal_diagConjMap {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) {v w : m → ℝ} (hmaj : ClassicalMajorizes v w) :
    QuantumMajorizes (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v)) (diagConjMap U w) := by
  have himg : diagConjMap U w ∈
      convexHull ℝ (diagConjMap U '' Set.range fun π : Equiv.Perm m ↦ v ∘ π) := by
    rw [← (isLinearMap_diagConjMap U).image_convexHull]
    exact Set.mem_image_of_mem (diagConjMap U) (classicalMajorizes_iff_mem_convexHull_range.mp hmaj)
  rw [quantumMajorizes_def]; refine convexHull_mono ?_ himg; rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
  have hsub : (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v)).submatrix π π =
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (v ∘ π)) := by
    ext i j; simp [Matrix.diagonal_apply, π.injective.eq_iff]
  exact (hsub ▸ UnitarilyEquiv.submatrix_equiv _ π).trans
    ((unitarilyEquiv_def _ _).mpr ⟨U, diagConjMap_def U (v ∘ π)⟩)

end QuantumTypicalityHelpers

/-- Uniform quantum typicality for `marginalAverageSet` (`≤ ε` form, Lemma 5 `\label{lemma:typ}`):
for every finite index type `d`, entropy gap `δ > 0`, and accuracy `ε > 0`, there exists `n > 0`
depending only on `(d, δ, ε)` such that whenever `ρ, ρ' : Matrix d d ℂ` are density matrices with
`ρ.vonNeumannEntropyTwo + 2 * δ < ρ'.vonNeumannEntropyTwo`, some `τ ∈ marginalAverageSet n ρ`
satisfies `Matrix.traceDist ρ' τ ≤ ε` (and `traceDistInf ρ' (marginalAverageSet n ρ) ≤ ε`). -/
theorem exists_n_typicality_marginalAverageSet (d : Type*) [Fintype d] [DecidableEq d]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ {ρ ρ' : Matrix d d ℂ}, ρ.IsDensityMatrix → ρ'.IsDensityMatrix →
      ρ.vonNeumannEntropyTwo + 2 * δ < ρ'.vonNeumannEntropyTwo →
      (∃ τ ∈ marginalAverageSet n ρ, Matrix.traceDist ρ' τ ≤ ε) ∧
        traceDistInf ρ' (marginalAverageSet n ρ) ≤ ε := by
  let k : ℕ := Fintype.card d
  let e : Fin k ≃ d := (Fintype.equivFin d).symm
  obtain ⟨n, hn1, hcheb⟩ := exists_n_chebyshev_majorized_approx k hδ hε
  have hn : 0 < n := by omega
  let e_n : (Fin n → d) ≃ (Fin n → Fin k) := Equiv.arrowCongr (Equiv.refl (Fin n)) e.symm
  refine ⟨n, hn, fun {ρ ρ'} hρ hρ' hgap ↦ ?_⟩
  let p : Fin k → ℝ := hρ.isHermitian.eigenvalues ∘ e
  let p' : Fin k → ℝ := hρ'.isHermitian.eigenvalues ∘ e
  have hp : IsProbDist p := (isProbDist_eigenvalues_of_isDensityMatrix hρ).comp_equiv e
  have hp' : IsProbDist p' := (isProbDist_eigenvalues_of_isDensityMatrix hρ').comp_equiv e
  have hgap_p : shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p' := by
    simpa only [p, p', shannonEntropyBase2_comp_equiv,
      shannonEntropyBase2_eigenvalues_eq_vonNeumannEntropyTwo] using hgap
  obtain ⟨Q, _, hcmaj, hdist⟩ := hcheb hp hp' hgap_p
  have hpi_reidx : ∀ q : d → ℝ, piVec (n := n) (q ∘ e) ∘ e_n = piVec (n := n) q := fun q ↦ by
    ext ω; simp [piVec_apply, e_n]
  have hcmaj_d : ClassicalMajorizes (piVec (n := n) hρ.isHermitian.eigenvalues) (Q ∘ e_n) :=
    hpi_reidx hρ.isHermitian.eigenvalues ▸ (classicalMajorizes_comp_equiv_iff e_n).mpr hcmaj
  let U_ρ : Matrix.unitaryGroup (Fin n → d) ℂ :=
    ⟨tensorPower n hρ.isHermitian.eigenvectorUnitary.1,
      tensorPower_mem_unitaryGroup n hρ.isHermitian.eigenvectorUnitary⟩
  let U_ρ' : Matrix.unitaryGroup (Fin n → d) ℂ :=
    ⟨tensorPower n hρ'.isHermitian.eigenvectorUnitary.1,
      tensorPower_mem_unitaryGroup n hρ'.isHermitian.eigenvectorUnitary⟩
  let σ_n : Matrix (Fin n → d) (Fin n → d) ℂ := diagConjMap U_ρ' (Q ∘ e_n)
  have hueq_ρ : UnitarilyEquiv (tensorPower n ρ)
      (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ piVec (n := n) hρ.isHermitian.eigenvalues)) :=
    ((unitarilyEquiv_def _ _).mpr
      ⟨U_ρ, (tensorPower_eq_diagConjMap_piVec n hρ.isHermitian).trans
        (diagConjMap_def U_ρ (piVec (n := n) hρ.isHermitian.eigenvalues))⟩).symm
  have hqmaj : QuantumMajorizes (tensorPower n ρ) σ_n :=
    QuantumMajorizes.of_unitarilyEquiv_left hueq_ρ
      (quantumMajorizes_diagonal_diagConjMap U_ρ' hcmaj_d)
  let τ : Matrix d d ℂ := avgMarginal σ_n
  have hτ_mem : τ ∈ marginalAverageSet n ρ :=
    (mem_marginalAverageSet_iff_of_isDensityMatrix hρ).mpr ⟨σ_n, hqmaj, rfl⟩
  have hdist_n : Matrix.traceDist (tensorPower n ρ') σ_n ≤ ε := by
    rw [Matrix.traceDist_comm, tensorPower_eq_diagConjMap_piVec n hρ'.isHermitian,
      traceDist_diagConjMap U_ρ' (Q ∘ e_n) (piVec (n := n) hρ'.isHermitian.eigenvalues)]
    have hsum_eq : (∑ ω : Fin n → d, |Q (e_n ω) - piVec (n := n) hρ'.isHermitian.eigenvalues ω|) =
        ∑ ω' : Fin n → Fin k, |Q ω' - piVec (n := n) p' ω'| := by
      rw [← hpi_reidx hρ'.isHermitian.eigenvalues]
      exact Equiv.sum_comp e_n fun ω' ↦ |Q ω' - piVec (n := n) p' ω'|
    change (1 / 2 : ℝ) *
      ∑ ω : Fin n → d, |Q (e_n ω) - piVec (n := n) hρ'.isHermitian.eigenvalues ω| ≤ ε
    rwa [hsum_eq]
  have hdist_τ : Matrix.traceDist ρ' τ ≤ ε := by
    rw [← avgMarginal_tensorPower_of_trace_one hn hρ'.trace]
    exact (traceDist_avgMarginal_le hn (tensorPower n ρ') σ_n).trans hdist_n
  exact ⟨⟨τ, hτ_mem, hdist_τ⟩, (traceDistInf_le_of_mem hτ_mem).trans hdist_τ⟩

/-- Strict-error uniform quantum typicality for `marginalAverageSet` (`< ε` form, Lemma 5
`\label{lemma:typ}`): for every finite index type `d`, entropy gap `δ > 0`, and accuracy `ε > 0`,
there exists `n > 0` depending only on `(d, δ, ε)` such that whenever `ρ, ρ' : Matrix d d ℂ` are
density matrices with `ρ.vonNeumannEntropyTwo + 2 * δ < ρ'.vonNeumannEntropyTwo`, some
`τ ∈ marginalAverageSet n ρ` satisfies `Matrix.traceDist ρ' τ < ε` and
`traceDistInf ρ' (marginalAverageSet n ρ) < ε`. -/
theorem exists_n_typicality_marginalAverageSet_lt (d : Type*) [Fintype d] [DecidableEq d]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ {ρ ρ' : Matrix d d ℂ}, ρ.IsDensityMatrix → ρ'.IsDensityMatrix →
      ρ.vonNeumannEntropyTwo + 2 * δ < ρ'.vonNeumannEntropyTwo →
      (∃ τ ∈ marginalAverageSet n ρ, Matrix.traceDist ρ' τ < ε) ∧
        traceDistInf ρ' (marginalAverageSet n ρ) < ε := by
  obtain ⟨n, hn, htyp⟩ := exists_n_typicality_marginalAverageSet d hδ (half_pos hε)
  refine ⟨n, hn, fun hρ hρ' hgap ↦ ?_⟩
  obtain ⟨⟨τ, hτ, hdist⟩, hinf⟩ := htyp hρ hρ' hgap
  exact ⟨⟨τ, hτ, hdist.trans_lt (half_lt_self hε)⟩, hinf.trans_lt (half_lt_self hε)⟩

end Papers.arxiv_2205_08915

end
