module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.InnerProducts
public import TauCeti.Probability.Moments.Covariance
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

import PaperLib.NumberTheory.GaussSum.CotangentSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Means, Variances, Radius of Gyration, and Cycle-Graph Laplacian Trace

Formalizes Sections 4 and 5 (through the general radius-of-gyration formula) together with the
cycle-graph Laplacian circulant spectral trace identity needed for Section 5 of Cantarella, Deguchi,
Shonkwiler, and Uehara, *Random graph embeddings with general edge potentials*
(`arXiv:2205.09049v1`), under standard Lean axioms:

- Vanishing of means for `O(d)`-invariant probability measures on `VP V d` and `ED E d`.
- Bilinear covariance representation `∫ x, ⟨x, u⟩_A ⟨x, v⟩_A dρ = ⟨u, (A Σ A) v⟩`.
- Kronecker block decomposition `covMatrix = I_d ⊗ₖ Σ` (`vpCovBlock`, `edCovBlock`), positive
  semidefiniteness, and matrix moments `E[X Xᵀ] = (tr Σ) I_d` and `E[Xᵀ X] = d Σ`.
- Equivalence between compatible `O(d)`-invariant measures on `ED E d` and centered
  `O(d)`-invariant measures on `VP V d`, covariance matching under `∂*` and `∂*⁺`, vanishing on
  `ker ∂*` and `ID`, and conjugation identities `∂* Σ_V ∂*ᵀ = Σ_E` and `Σ_V = ∂ᵀ⁺ Σ_E ∂⁺`.
- Expected radius of gyration `gyradius`, trace identity `(1 / |V|) tr covMatrix`, and general
  formula `(d / |V|) tr Σ_V = (d / |V|) tr (∂ᵀ⁺ Σ_E ∂⁺)`.
- Directed cycle graph `cycleGraph e`, connectivity, cyclomatic number `1`, `ker ∂ = span {1}`,
  row-circulant `laplacianMatrix (cycleGraph e)`, and `tr L⁺ = (e ^ 2 - 1) / 12`.

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{lem:physicality implies mean zero}`: `integral_id_eq_zero_of_isOrthInvariantVP`,
  `integral_id_eq_zero_of_isOrthInvariantED`.
- `\label{eq:covariance in general inner product}`: `cov_weightedInner_eq`.
- `\label{prop:covariance structure for VP}` / `\label{prop:covariance structure for ED}`:
  `vpCovBlock`, `edCovBlock`, `covMatrix_eq_kronecker_of_isOrthInvariant{VP,ED}`,
  `posSemidef_{vp,ed}CovBlock`, `integral_vecEquivMatrix_mul_transpose_of_isOrthInvariant{VP,ED}`,
  `integral_transpose_mul_vecEquivMatrix_of_isOrthInvariant{VP,ED}`.
- `\label{prop:matching covariances}`: `exists_vp_measure_of_ed_orthInvariant`,
  `cov_vp_eq_cov_ed_bdyStar`, `cov_ed_eq_cov_vp_moorePenroseInverse`,
  `cov_vp_ker_bdyStar_eq_zero`, `cov_ed_ID_eq_zero`, and `_of_vp` variants.
- `\label{cor:XXt and WWt}`: `covMatrix_ed_eq_bdyStar_mul`, `edCovBlock_eq_bdy_adjoint_mul`,
  `covMatrix_vp_eq_moorePenroseInverse_mul`, `vpCovBlock_eq_moorePenroseInverse_mul`, and `_of_vp`.
- `\label{def:gyradius}`, `\label{thm:gyradius formula}`: `gyradius`,
  `gyradius_eq_sum_vertexPos`, `gyradius_eq_trace_covMatrix`, `gyradius_eq_trace_vpCovBlock`,
  `gyradius_eq_trace_edCovBlock`, `gyradius_eq_trace_edCovBlock_of_vp`.
- Cycle-graph preliminaries: `cycleGraph`,
  `isConnected_cycleGraph`, `cyclomaticNumber_cycleGraph`, `ker_bdy_cycleGraph_eq_span_onesVec`,
  `laplacianMatrix_cycleGraph_eq_rowCirculant`, `trace_moorePenroseInverse_laplacian_cycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09049

open Matrix InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### Mean Zero from `O(d)`-Invariance -/

section MeanZero

private noncomputable def orthNeg (d : ℕ) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨(-1 : Matrix (Fin d) (Fin d) ℝ), by rw [Matrix.mem_unitaryGroup_iff]; simp⟩

private lemma orthAct_orthNeg (ι : Type*) [Fintype ι] [DecidableEq ι] {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d × ι)) :
    orthAct ι (orthNeg d) x = -x := by
  ext ⟨k, i⟩
  rw [orthAct_apply]
  change ((((-1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin) x) (k, i) =
    -x (k, i)
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma integral_id_eq_zero_of_isOrthInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d × ι))}
    (hρ_orth : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ρ.map (orthAct ι Q) = ρ) :
    ∫ x, x ∂ρ = 0 := by
  have hmap : ∫ x, x ∂ρ = -(∫ x, x ∂ρ) := by
    calc
      ∫ x, x ∂ρ = ∫ x, id x ∂(ρ.map (orthAct ι (orthNeg d))) := by rw [hρ_orth (orthNeg d)]; rfl
      _ = ∫ x, orthAct ι (orthNeg d) x ∂ρ :=
          integral_map (orthAct ι (orthNeg d)).continuous.measurable.aemeasurable
            aestronglyMeasurable_id
      _ = ∫ x, -x ∂ρ := by simp_rw [orthAct_orthNeg]
      _ = -(∫ x, x ∂ρ) := integral_neg _
  have htwo : (2 : ℝ) • (∫ x, x ∂ρ) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hmap]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Every `O(d)`-invariant Borel measure (in particular, any probability measure) on `VP V d`
has mean zero. -/
theorem integral_id_eq_zero_of_isOrthInvariantVP {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {ν : Measure (VP V d)} (hν_orth : IsOrthInvariantVP V d ν) :
    ∫ X, X ∂ν = 0 :=
  integral_id_eq_zero_of_isOrthInvariant (isOrthInvariantVP_iff.mp hν_orth)

/-- Every `O(d)`-invariant Borel measure (in particular, any probability measure) on `ED E d`
has mean zero. -/
theorem integral_id_eq_zero_of_isOrthInvariantED {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} (hμ_orth : IsOrthInvariantED E d μ) :
    ∫ W, W ∂μ = 0 :=
  integral_id_eq_zero_of_isOrthInvariant (isOrthInvariantED_iff.mp hμ_orth)

end MeanZero

/-! ### Weighted Covariance Bilinear Formula -/

section WeightedCovariance

/-- For a centered square-integrable probability measure `ρ` on `EuclideanSpace ℝ ι` and a
symmetric matrix `A`, the covariance in the `A`-weighted pairing satisfies
`∫ x, weightedInner A x u * weightedInner A x v ∂ρ = ⟪u, (A * covMatrix ρ * A).toEuclideanLin v⟫_ℝ`.
-/
theorem cov_weightedInner_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ_lp : MemLp id 2 ρ) (hρ_mean : ∫ x, x ∂ρ = 0)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ∫ x, weightedInner A x u * weightedInner A x v ∂ρ =
      ⟪u, (A * TauCeti.covMatrix ρ * A).toEuclideanLin v⟫_ℝ := by
  have hbilin := covarianceBilin_apply hρ_lp (A.toEuclideanLin u) (A.toEuclideanLin v)
  have hcov :=
    TauCeti.covarianceBilin_eq_covMatrix ρ hρ_lp (A.toEuclideanLin u) (A.toEuclideanLin v)
  have hmean_eq : ρ[id] = 0 := hρ_mean
  have hlhs : ∫ x, weightedInner A x u * weightedInner A x v ∂ρ =
      covarianceBilin ρ (A.toEuclideanLin u) (A.toEuclideanLin v) := by
    rw [hbilin, hmean_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [sub_zero, weightedInner_apply, real_inner_comm x]
  have hAdj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin]
    have hT : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.eq
    rw [hT]
  rw [hlhs, hcov, ← LinearMap.adjoint_inner_right A.toEuclideanLin, hAdj]
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

end WeightedCovariance

/-! ### Block Structure of `XX^T` and `WW^T` under `O(d)`-Invariance -/

section BlockStructure

/-- Common per-coordinate vertex covariance block `Σ_V (u, v) = covMatrix ν (0, u) (0, v)` for a
measure `ν` on `VP V d` (`d > 0`). -/
noncomputable def vpCovBlock {V : Type*} {d : ℕ} [NeZero d] (ν : Measure (VP V d)) :
    Matrix V V ℝ :=
  fun u v ↦ TauCeti.covMatrix ν (0, u) (0, v)

/-- Definitional expansion of `vpCovBlock`. -/
theorem vpCovBlock_def {V : Type*} {d : ℕ} [NeZero d] (ν : Measure (VP V d)) :
    vpCovBlock ν = fun u v ↦ TauCeti.covMatrix ν (0, u) (0, v) := by rfl

@[simp]
theorem vpCovBlock_apply {V : Type*} {d : ℕ} [NeZero d] (ν : Measure (VP V d)) (u v : V) :
    vpCovBlock ν u v = TauCeti.covMatrix ν (0, u) (0, v) := by rfl

/-- Common per-coordinate edge covariance block `Σ_E (e₁, e₂) = covMatrix μ (0, e₁) (0, e₂)` for a
measure `μ` on `ED E d` (`d > 0`). -/
noncomputable def edCovBlock {E : Type*} {d : ℕ} [NeZero d] (μ : Measure (ED E d)) :
    Matrix E E ℝ :=
  fun e₁ e₂ ↦ TauCeti.covMatrix μ (0, e₁) (0, e₂)

/-- Definitional expansion of `edCovBlock`. -/
theorem edCovBlock_def {E : Type*} {d : ℕ} [NeZero d] (μ : Measure (ED E d)) :
    edCovBlock μ = fun e₁ e₂ ↦ TauCeti.covMatrix μ (0, e₁) (0, e₂) := by rfl

@[simp]
theorem edCovBlock_apply {E : Type*} {d : ℕ} [NeZero d] (μ : Measure (ED E d)) (e₁ e₂ : E) :
    edCovBlock μ e₁ e₂ = TauCeti.covMatrix μ (0, e₁) (0, e₂) := by rfl

private noncomputable def orthFlip {d : ℕ} (k : Fin d) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨Matrix.diagonal (fun i : Fin d ↦ if i = k then (-1 : ℝ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

private lemma orthAct_orthFlip_single {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (k m : Fin d) (u : ι) :
    orthAct ι (orthFlip k) (EuclideanSpace.single (m, u) 1) =
      if m = k then -EuclideanSpace.single (m, u) 1 else EuclideanSpace.single (m, u) 1 := by
  ext ⟨i, w⟩
  rw [orthAct_apply]
  change ((((orthFlip k : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin)
      (EuclideanSpace.single (m, u) 1)) (i, w) = _
  simp only [orthFlip, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 <;> simp_all [Prod.ext_iff]

private noncomputable def orthSwap {d : ℕ} [NeZero d] (k : Fin d) :
    Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨Matrix.of (fun i j : Fin d ↦ if i = Equiv.swap k 0 j then (1 : ℝ) else 0), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      Matrix.one_apply]
    have hm : ∀ m : Fin d, i = Equiv.swap k 0 m ↔ m = Equiv.swap k 0 i := fun m ↦
      ⟨fun h ↦ by rw [h, Equiv.swap_apply_self k 0 m],
       fun h ↦ by rw [h, Equiv.swap_apply_self k 0 i]⟩
    rw [Finset.sum_eq_single (Equiv.swap k 0 i)]
    · have h0 : Equiv.swap k 0 (Equiv.swap k 0 i) = i := Equiv.swap_apply_self k 0 i
      simp only [h0, ite_true, one_mul]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro m _ hne
      have hni : i ≠ Equiv.swap k 0 m := fun h ↦ hne ((hm m).mp h)
      simp [hni]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩

private lemma orthAct_orthSwap_single_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} [NeZero d] (k : Fin d) (u : ι) :
    orthAct ι (orthSwap k) (EuclideanSpace.single (0, u) 1) =
      EuclideanSpace.single (k, u) 1 := by
  ext ⟨i, w⟩
  rw [orthAct_apply]
  change ((((orthSwap k : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin)
      (EuclideanSpace.single (0, u) 1)) (i, w) = _
  simp only [orthSwap, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, Equiv.swap_apply_right]
  by_cases hik : i = k <;> by_cases hwu : w = u <;> simp [hik, hwu, Prod.ext_iff]

private lemma covMatrix_apply_eq_covarianceBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure ρ] (hρ_lp : MemLp id 2 ρ) (a b : ι) :
    TauCeti.covMatrix ρ a b =
      covarianceBilin ρ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  rw [TauCeti.covarianceBilin_eq_covMatrix ρ hρ_lp]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.inner_apply]

private lemma covarianceBilin_orthAct_self {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d × ι))} [IsFiniteMeasure ρ]
    (hρ_orth : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ρ.map (orthAct ι Q) = ρ)
    (hρ_lp : MemLp id 2 ρ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d × ι)) :
    covarianceBilin ρ (orthAct ι Q x) (orthAct ι Q y) = covarianceBilin ρ x y := by
  have hmap := ProbabilityTheory.covarianceBilin_map hρ_lp
    (orthAct ι Q : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] EuclideanSpace ℝ (Fin d × ι))
    (orthAct ι Q x) (orthAct ι Q y)
  have hcoe : Measure.map (⇑(orthAct ι Q : EuclideanSpace ℝ (Fin d × ι) →L[ℝ]
      EuclideanSpace ℝ (Fin d × ι))) ρ = ρ := hρ_orth Q
  rw [hcoe, LinearIsometryEquiv.adjoint_eq_symm] at hmap
  simpa [-orthAct_symm] using hmap

private lemma covMatrix_eq_kronecker_of_isOrthInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} [NeZero d] {ρ : Measure (EuclideanSpace ℝ (Fin d × ι))} [IsProbabilityMeasure ρ]
    (hρ_orth : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ρ.map (orthAct ι Q) = ρ)
    (hρ_lp : MemLp id 2 ρ) :
    TauCeti.covMatrix ρ =
      (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
        (Matrix.of fun u v : ι ↦ TauCeti.covMatrix ρ (0, u) (0, v)) := by
  ext ⟨k, u⟩ ⟨l, v⟩
  rw [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true, one_mul]
    rw [covMatrix_apply_eq_covarianceBilin hρ_lp, covMatrix_apply_eq_covarianceBilin hρ_lp,
      ← orthAct_orthSwap_single_zero k u, ← orthAct_orthSwap_single_zero k v,
      covarianceBilin_orthAct_self hρ_orth hρ_lp]
  · simp only [hkl, ite_false, zero_mul]
    have hflip := covarianceBilin_orthAct_self hρ_orth hρ_lp (orthFlip k)
      (EuclideanSpace.single (k, u) 1) (EuclideanSpace.single (l, v) 1)
    rw [orthAct_orthFlip_single k k u, orthAct_orthFlip_single k l v] at hflip
    simp only [ite_true, Ne.symm hkl, ite_false, map_neg, neg_apply] at hflip
    rw [covMatrix_apply_eq_covarianceBilin hρ_lp]
    linarith

private lemma posSemidef_covBlock {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d × ι))} [IsFiniteMeasure ρ] (hρ_lp : MemLp id 2 ρ) :
    (Matrix.of fun u v : ι ↦ TauCeti.covMatrix ρ (0, u) (0, v)).PosSemidef :=
  (TauCeti.posSemidef_covMatrix ρ hρ_lp).submatrix (fun u : ι ↦ (0, u))

private lemma integral_matrix_apply {E m n : Type*} [MeasurableSpace E] {ρ : Measure E}
    [Fintype m] [Fintype n]
    {f : E → Matrix m n ℝ} (hf : ∀ i j, Integrable (fun x ↦ f x i j) ρ) (i : m) (j : n) :
    (∫ x, f x ∂ρ) i j = ∫ x, f x i j ∂ρ := by
  classical
  let _instENorm : ContinuousENorm (Matrix m n ℝ) :=
    @ESeminormedAddMonoid.toContinuousENorm (Matrix m n ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)
  have hdecomp : f = fun x ↦ ∑ a : m, ∑ b : n, f x a b • Matrix.single a b (1 : ℝ) := by
    ext x a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hint : ∀ a : m, ∀ b : n,
      Integrable (fun x ↦ f x a b • Matrix.single a b (1 : ℝ)) ρ := fun a b ↦
    (hf a b).smul_const _
  have hsum : ∫ x, f x ∂ρ = ∑ a : m, ∑ b : n, (∫ x, f x a b ∂ρ) • Matrix.single a b (1 : ℝ) := by
    conv_lhs => rw [hdecomp]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint a b]
    exact Finset.sum_congr rfl fun b _ ↦
      integral_smul_const (fun x ↦ f x a b) (Matrix.single a b (1 : ℝ))
  rw [hsum]
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma memLp_coord {ι : Type*} [Fintype ι] {ρ : Measure (EuclideanSpace ℝ ι)}
    (hρ_lp : MemLp id 2 ρ) (a : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x a) 2 ρ := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hρ_lp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)

private lemma integral_coord_mul_eq_covMatrix {ι : Type*} [Fintype ι]
    {ρ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ_lp : MemLp id 2 ρ) (hρ_mean : ∫ x, x ∂ρ = 0) (a b : ι) :
    ∫ x : EuclideanSpace ℝ ι, x a * x b ∂ρ = TauCeti.covMatrix ρ a b := by
  have ha := memLp_coord hρ_lp a
  have hb := memLp_coord hρ_lp b
  have hm : ∀ c : ι, ∫ x : EuclideanSpace ℝ ι, x c ∂ρ = 0 := fun c ↦ by
    rw [← eval_integral_piLp (fun i ↦ (memLp_coord hρ_lp i).integrable one_le_two) c,
      hρ_mean, PiLp.zero_apply]
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance_eq_sub ha hb, hm a, hm b]
  simp

private lemma integral_vecEquivMatrix_mul_transpose_of_isOrthInvariant {ι : Type*}
    [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d × ι))} [IsProbabilityMeasure ρ]
    (hρ_orth : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ρ.map (orthAct ι Q) = ρ)
    (hρ_lp : MemLp id 2 ρ) :
    ∫ X : EuclideanSpace ℝ (Fin d × ι),
        vecEquivMatrix (Fin d) ι X * (vecEquivMatrix (Fin d) ι X)ᵀ ∂ρ =
      (Matrix.trace (Matrix.of fun u v : ι ↦ TauCeti.covMatrix ρ (0, u) (0, v))) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hmean : ∫ X, X ∂ρ = 0 := integral_id_eq_zero_of_isOrthInvariant hρ_orth
  have hint : ∀ k l : Fin d, Integrable (fun X : EuclideanSpace ℝ (Fin d × ι) ↦
      (vecEquivMatrix (Fin d) ι X * (vecEquivMatrix (Fin d) ι X)ᵀ) k l) ρ := fun k l ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vecEquivMatrix_apply]
    exact integrable_finsetSum _ fun u _ ↦
      (memLp_coord hρ_lp (k, u)).integrable_mul (memLp_coord hρ_lp (l, u))
  have hcov := covMatrix_eq_kronecker_of_isOrthInvariant hρ_orth hρ_lp
  ext k l
  rw [integral_matrix_apply hint k l]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vecEquivMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  rw [integral_finsetSum _ fun _ _ ↦ ?_]
  · simp_rw [integral_coord_mul_eq_covMatrix hρ_lp hmean]
    have hterm : ∀ u : ι, TauCeti.covMatrix ρ (k, u) (l, u) =
        (if k = l then (1 : ℝ) else 0) * TauCeti.covMatrix ρ (0, u) (0, u) := fun u ↦ by
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using
        congrFun (congrFun hcov (k, u)) (l, u)
    simp_rw [hterm]
    by_cases hkl : k = l
    · subst hkl; simp [Matrix.trace, Matrix.diag_apply]
    · simp [hkl]
  · exact (memLp_coord hρ_lp _).integrable_mul (memLp_coord hρ_lp _)

private lemma integral_transpose_mul_vecEquivMatrix_of_isOrthInvariant {ι : Type*}
    [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d × ι))} [IsProbabilityMeasure ρ]
    (hρ_orth : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ρ.map (orthAct ι Q) = ρ)
    (hρ_lp : MemLp id 2 ρ) :
    ∫ X : EuclideanSpace ℝ (Fin d × ι),
        (vecEquivMatrix (Fin d) ι X)ᵀ * vecEquivMatrix (Fin d) ι X ∂ρ =
      (d : ℝ) • Matrix.of fun u v : ι ↦ TauCeti.covMatrix ρ (0, u) (0, v) := by
  have hmean : ∫ X, X ∂ρ = 0 := integral_id_eq_zero_of_isOrthInvariant hρ_orth
  have hint : ∀ u v : ι, Integrable (fun X : EuclideanSpace ℝ (Fin d × ι) ↦
      ((vecEquivMatrix (Fin d) ι X)ᵀ * vecEquivMatrix (Fin d) ι X) u v) ρ := fun u v ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vecEquivMatrix_apply]
    exact integrable_finsetSum _ fun k _ ↦
      (memLp_coord hρ_lp (k, u)).integrable_mul (memLp_coord hρ_lp (k, v))
  have hcov := covMatrix_eq_kronecker_of_isOrthInvariant hρ_orth hρ_lp
  ext u v
  rw [integral_matrix_apply hint u v]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vecEquivMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  rw [integral_finsetSum _ fun _ _ ↦ ?_]
  · simp_rw [integral_coord_mul_eq_covMatrix hρ_lp hmean]
    have hterm : ∀ k : Fin d, TauCeti.covMatrix ρ (k, u) (k, v) =
        TauCeti.covMatrix ρ (0, u) (0, v) := fun k ↦ by
      simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun hcov (k, u)) (k, v)
    simp_rw [hterm]
    simp
  · exact (memLp_coord hρ_lp _).integrable_mul (memLp_coord hρ_lp _)

/-- For an `O(d)`-invariant square-integrable probability measure `ν` on `VP V d` (`d > 0`),
`covMatrix ν = 1 ⊗ₖ vpCovBlock ν`. -/
theorem covMatrix_eq_kronecker_of_isOrthInvariantVP {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} [NeZero d] {ν : Measure (VP V d)} [IsProbabilityMeasure ν]
    (hν_orth : IsOrthInvariantVP V d ν) (hν_lp : MemLp id 2 ν) :
    TauCeti.covMatrix ν = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ vpCovBlock ν :=
  covMatrix_eq_kronecker_of_isOrthInvariant (isOrthInvariantVP_iff.mp hν_orth) hν_lp

/-- The coordinate covariance block `vpCovBlock ν` of a square-integrable measure on `VP V d`
(`d > 0`) is positive semidefinite. -/
theorem posSemidef_vpCovBlock {V : Type*} [Fintype V] {d : ℕ} [NeZero d]
    {ν : Measure (VP V d)} [IsFiniteMeasure ν] (hν_lp : MemLp id 2 ν) :
    (vpCovBlock ν).PosSemidef :=
  posSemidef_covBlock hν_lp

/-- Viewing `X : VP V d` as a `d × |V|` matrix via `vecEquivMatrix`, an `O(d)`-invariant
square-integrable probability measure satisfies `∫ X, X Xᵀ ∂ν = (tr (vpCovBlock ν)) • 1`. -/
theorem integral_vecEquivMatrix_mul_transpose_of_isOrthInvariantVP {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] {ν : Measure (VP V d)}
    [IsProbabilityMeasure ν] (hν_orth : IsOrthInvariantVP V d ν) (hν_lp : MemLp id 2 ν) :
    ∫ X : VP V d, vecEquivMatrix (Fin d) V X * (vecEquivMatrix (Fin d) V X)ᵀ ∂ν =
      (Matrix.trace (vpCovBlock ν)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  integral_vecEquivMatrix_mul_transpose_of_isOrthInvariant (isOrthInvariantVP_iff.mp hν_orth) hν_lp

/-- Viewing `X : VP V d` as a `d × |V|` matrix via `vecEquivMatrix`, an `O(d)`-invariant
square-integrable probability measure satisfies `∫ X, Xᵀ X ∂ν = d • vpCovBlock ν`. -/
theorem integral_transpose_mul_vecEquivMatrix_of_isOrthInvariantVP {V : Type*}
    [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] {ν : Measure (VP V d)}
    [IsProbabilityMeasure ν] (hν_orth : IsOrthInvariantVP V d ν) (hν_lp : MemLp id 2 ν) :
    ∫ X : VP V d, (vecEquivMatrix (Fin d) V X)ᵀ * vecEquivMatrix (Fin d) V X ∂ν =
      (d : ℝ) • vpCovBlock ν :=
  integral_transpose_mul_vecEquivMatrix_of_isOrthInvariant (isOrthInvariantVP_iff.mp hν_orth) hν_lp

/-- For an `O(d)`-invariant square-integrable probability measure `μ` on `ED E d` (`d > 0`),
`covMatrix μ = 1 ⊗ₖ edCovBlock μ`. -/
theorem covMatrix_eq_kronecker_of_isOrthInvariantED {E : Type*} [Fintype E] [DecidableEq E]
    {d : ℕ} [NeZero d] {μ : Measure (ED E d)} [IsProbabilityMeasure μ]
    (hμ_orth : IsOrthInvariantED E d μ) (hμ_lp : MemLp id 2 μ) :
    TauCeti.covMatrix μ = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ edCovBlock μ :=
  covMatrix_eq_kronecker_of_isOrthInvariant (isOrthInvariantED_iff.mp hμ_orth) hμ_lp

/-- The coordinate covariance block `edCovBlock μ` of a square-integrable measure on `ED E d`
(`d > 0`) is positive semidefinite. -/
theorem posSemidef_edCovBlock {E : Type*} [Fintype E] {d : ℕ} [NeZero d]
    {μ : Measure (ED E d)} [IsFiniteMeasure μ] (hμ_lp : MemLp id 2 μ) :
    (edCovBlock μ).PosSemidef :=
  posSemidef_covBlock hμ_lp

/-- Viewing `W : ED E d` as a `d × |E|` matrix via `vecEquivMatrix`, an `O(d)`-invariant
square-integrable probability measure satisfies `∫ W, W Wᵀ ∂μ = (tr (edCovBlock μ)) • 1`. -/
theorem integral_vecEquivMatrix_mul_transpose_of_isOrthInvariantED {E : Type*}
    [Fintype E] [DecidableEq E] {d : ℕ} [NeZero d] {μ : Measure (ED E d)}
    [IsProbabilityMeasure μ] (hμ_orth : IsOrthInvariantED E d μ) (hμ_lp : MemLp id 2 μ) :
    ∫ W : ED E d, vecEquivMatrix (Fin d) E W * (vecEquivMatrix (Fin d) E W)ᵀ ∂μ =
      (Matrix.trace (edCovBlock μ)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  integral_vecEquivMatrix_mul_transpose_of_isOrthInvariant (isOrthInvariantED_iff.mp hμ_orth) hμ_lp

/-- Viewing `W : ED E d` as a `d × |E|` matrix via `vecEquivMatrix`, an `O(d)`-invariant
square-integrable probability measure satisfies `∫ W, Wᵀ W ∂μ = d • edCovBlock μ`. -/
theorem integral_transpose_mul_vecEquivMatrix_of_isOrthInvariantED {E : Type*}
    [Fintype E] [DecidableEq E] {d : ℕ} [NeZero d] {μ : Measure (ED E d)}
    [IsProbabilityMeasure μ] (hμ_orth : IsOrthInvariantED E d μ) (hμ_lp : MemLp id 2 μ) :
    ∫ W : ED E d, (vecEquivMatrix (Fin d) E W)ᵀ * vecEquivMatrix (Fin d) E W ∂μ =
      (d : ℝ) • edCovBlock μ :=
  integral_transpose_mul_vecEquivMatrix_of_isOrthInvariant (isOrthInvariantED_iff.mp hμ_orth) hμ_lp

end BlockStructure

/-! ### Matching Covariances and `XX^T` / `WW^T` Conjugation -/

section MatchingCovariances

private lemma memLp_map_linearMap {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : Measure E} (hρ_lp : MemLp id 2 ρ) (L : E →ₗ[ℝ] F) :
    MemLp id 2 (ρ.map L) := by
  have hm : Measurable L := L.continuous_of_finiteDimensional.measurable
  refine (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr ?_
  simpa [Function.comp_def] using L.toContinuousLinearMap.comp_memLp' hρ_lp

private lemma isProb_map_linearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ρ : Measure E} [IsProbabilityMeasure ρ] (L : E →ₗ[ℝ] F) :
    IsProbabilityMeasure (ρ.map L) :=
  (Measure.isProbabilityMeasure_map_iff
    L.continuous_of_finiteDimensional.measurable.aemeasurable).mpr inferInstance

private lemma isOrthInvariantVP_map_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {μG : Measure (ED E d)}
    (hμ_orth : IsOrthInvariantED E d μG) :
    IsOrthInvariantVP V d (μG.map (bdyStar G d).moorePenroseInverse) := by
  rw [isOrthInvariantVP_iff]
  intro Q
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcomm : (orthAct V Q : VP V d → VP V d) ∘ (bdyStar G d).moorePenroseInverse =
      (bdyStar G d).moorePenroseInverse ∘ (orthAct E Q : ED E d → ED E d) :=
    funext fun W ↦ (bdyStar_moorePenroseInverse_orthAct G Q W).symm
  rw [Measure.map_map (orthAct V Q).continuous.measurable hmSp, hcomm,
    ← Measure.map_map hmSp (orthAct E Q).continuous.measurable, isOrthInvariantED_iff.mp hμ_orth Q]

private lemma isOrthInvariantED_map_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {νG : Measure (VP V d)}
    (hν_orth : IsOrthInvariantVP V d νG) :
    IsOrthInvariantED E d (νG.map (bdyStar G d)) := by
  rw [isOrthInvariantED_iff]
  intro Q
  have hmS : Measurable (bdyStar G d) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcomm : (orthAct E Q : ED E d → ED E d) ∘ bdyStar G d =
      bdyStar G d ∘ (orthAct V Q : VP V d → VP V d) :=
    funext fun X ↦ (bdyStar_orthAct G Q X).symm
  rw [Measure.map_map (orthAct E Q).continuous.measurable hmS, hcomm,
    ← Measure.map_map hmS (orthAct V Q).continuous.measurable, isOrthInvariantVP_iff.mp hν_orth Q]

private lemma map_bdyStar_moorePenroseInverse_map_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) {μG : Measure (ED E d)}
    (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0) :
    (μG.map (bdyStar G d).moorePenroseInverse).map (bdyStar G d) = μG := by
  have hmS : Measurable (bdyStar G d) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [Measure.map_map hmS hmSp]
  have hae : (bdyStar G d ∘ (bdyStar G d).moorePenroseInverse) =ᵐ[μG] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun W hW ↦ ?_) hμ_supp
    rintro ⟨X, rfl⟩
    exact hW ((bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply X)
  rw [Measure.map_congr hae, Measure.map_id]

private lemma map_bdyStar_map_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) {νG : Measure (VP V d)}
    (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0) :
    (νG.map (bdyStar G d)).map (bdyStar G d).moorePenroseInverse = νG := by
  have hmS : Measurable (bdyStar G d) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [Measure.map_map hmSp hmS]
  rw [← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d] at hν_supp
  have hae : ((bdyStar G d).moorePenroseInverse ∘ bdyStar G d) =ᵐ[νG] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun X hX ↦ ?_) hν_supp
    rintro ⟨W, rfl⟩
    exact hX ((bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply' W)
  rw [Measure.map_congr hae, Measure.map_id]

private lemma isHermitian_vpInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) : (vpInnerMatrix G d).IsHermitian := by
  rw [vpInnerMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, (isHermitian_augLaplacianMatrix G).eq]

private lemma vpInner_symm {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) (X Y : VP V d) :
    vpInner G d X Y = vpInner G d Y X := by
  rw [vpInner_def, vpInner_def, weightedInner_symm (isHermitian_vpInnerMatrix G d)]

private lemma vpInner_eq_zero_of_mem_centeredSubspace_of_mem_ker_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ}
    {Z X : VP V d} (hZ : Z ∈ centeredSubspace V d) (hX : X ∈ LinearMap.ker (bdyStar G d)) :
    vpInner G d Z X = 0 := by
  have hSadj : (bdyStar G d).adjoint ∘ₗ bdyStar G d =
      ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ laplacianMatrix G).toEuclideanLin := by
    have hAdj : (bdyStar G d).adjoint =
        ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ bdyMatrix G).toEuclideanLin := by
      rw [bdyStar_eq_kronecker, ← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    rw [hAdj, bdyStar_eq_kronecker, toEuclideanLin_kronecker_comp, one_mul, ← laplacianMatrix_def]
  have hZker : ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
      ((1 / (Fintype.card V : ℝ)) • onesMatrix V V)).toEuclideanLin Z = 0 := by
    rw [centeredSubspace_eq_ker_onesMatrix_pullback, LinearMap.mem_ker,
      homPullbackEuclidean_toEuclideanLin, transpose_onesMatrix] at hZ
    rw [Matrix.kronecker_smul, map_smul]
    simp [hZ]
  rw [vpInner_symm, vpInner_apply, vpInnerMatrix_def, augLaplacianMatrix_def, Matrix.kronecker_add,
    map_add, LinearMap.add_apply, hZker, add_zero, ← hSadj, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hX, inner_zero_left]

/-- Converse to `exists_ed_measure_of_centered_orthInvariant`: every `O(d)`-invariant Borel
probability measure `μG` on `ED E d` concentrated on `LinearMap.range (bdyStar G d)` pushes forward
along `(bdyStar G d).moorePenroseInverse` to an `O(d)`-invariant probability measure `νG` on
`VP V d` concentrated on `LinearMap.range (bdyStar G d).moorePenroseInverse`, recovering
`μG = νG.map (bdyStar G d)`. -/
theorem exists_vp_measure_of_ed_orthInvariant {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (μG : Measure (ED E d)) [IsProbabilityMeasure μG]
    (hμ_orth : IsOrthInvariantED E d μG)
    (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0) :
    let νG := μG.map (bdyStar G d).moorePenroseInverse
    IsProbabilityMeasure νG ∧ IsOrthInvariantVP V d νG ∧
      νG (LinearMap.range (bdyStar G d).moorePenroseInverse : Set (VP V d))ᶜ = 0 ∧
      μG = νG.map (bdyStar G d) := by
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  refine ⟨isProb_map_linearMap _, isOrthInvariantVP_map_moorePenroseInverse G hμ_orth, ?_,
    (map_bdyStar_moorePenroseInverse_map_bdyStar G d hμ_supp).symm⟩
  have hclosed : IsClosed (LinearMap.range (bdyStar G d).moorePenroseInverse : Set (VP V d)) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [Measure.map_apply hmSp hclosed.measurableSet.compl]
  have hempty : (bdyStar G d).moorePenroseInverse ⁻¹'
      (LinearMap.range (bdyStar G d).moorePenroseInverse : Set (VP V d))ᶜ = ∅ := by
    ext W; simp
  simp [hempty]

/-- Matching covariances (`μG` to `νG`): on a connected multigraph `G`, if `μG` is concentrated on
`LinearMap.range (bdyStar G d)` and `νG := μG.map (bdyStar G d).moorePenroseInverse`, then for all
centered `X, Y ∈ centeredSubspace V d`,
`∫ Z, vpInner G d Z X * vpInner G d Z Y ∂νG = ∫ W, ⟪W, bdyStar G d X⟫_ℝ * ⟪W, bdyStar G d Y⟫_ℝ ∂μG`.
-/
theorem cov_vp_eq_cov_ed_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {μG : Measure (ED E d)} (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0)
    {X Y : VP V d} (hX : X ∈ centeredSubspace V d) (hY : Y ∈ centeredSubspace V d) :
    ∫ Z, vpInner G d Z X * vpInner G d Z Y ∂(μG.map (bdyStar G d).moorePenroseInverse) =
      ∫ W, ⟪W, bdyStar G d X⟫_ℝ * ⟪W, bdyStar G d Y⟫_ℝ ∂μG := by
  have hS := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcont : Continuous (fun Z : VP V d ↦ vpInner G d Z X * vpInner G d Z Y) := by
    simp_rw [vpInner_apply]; fun_prop
  rw [integral_map hmSp.aemeasurable hcont.aestronglyMeasurable]
  rw [centeredSubspace_eq_orthogonal_ker_bdyStar hconn d] at hX hY
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ_supp] with W hW
  simp only [SetLike.mem_coe, LinearMap.mem_range] at hW
  obtain ⟨Z₀, rfl⟩ := hW
  have hmem : (bdyStar G d).moorePenroseInverse (bdyStar G d Z₀) ∈
      (LinearMap.ker (bdyStar G d))ᗮ := by
    rw [← centeredSubspace_eq_orthogonal_ker_bdyStar hconn d,
      ← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]
    exact ⟨bdyStar G d Z₀, rfl⟩
  rw [← inner_bdyStar_eq_vpInner hconn d hmem hX, ← inner_bdyStar_eq_vpInner hconn d hmem hY,
    hS.apply_apply_apply]

/-- Matching covariances on `LinearMap.range (bdyStar G d)` (`μG` to `νG`): for `W, U ∈ im ∂*`,
`∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂μG = ∫ Z, vpInner G d Z (∂*⁺ W) * vpInner G d Z (∂*⁺ U) ∂νG`. -/
theorem cov_ed_eq_cov_vp_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {μG : Measure (ED E d)} (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0)
    {W U : ED E d} (hW : W ∈ LinearMap.range (bdyStar G d))
    (hU : U ∈ LinearMap.range (bdyStar G d)) :
    ∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂μG =
      ∫ Z, vpInner G d Z ((bdyStar G d).moorePenroseInverse W) *
        vpInner G d Z ((bdyStar G d).moorePenroseInverse U)
          ∂(μG.map (bdyStar G d).moorePenroseInverse) := by
  have hS := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse
  have hX : (bdyStar G d).moorePenroseInverse W ∈ centeredSubspace V d := by
    rw [← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]; exact ⟨W, rfl⟩
  have hY : (bdyStar G d).moorePenroseInverse U ∈ centeredSubspace V d := by
    rw [← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]; exact ⟨U, rfl⟩
  have heq := cov_vp_eq_cov_ed_bdyStar hconn hμ_supp hX hY
  obtain ⟨X₀, rfl⟩ := hW
  obtain ⟨Y₀, rfl⟩ := hU
  rw [hS.apply_apply_apply, hS.apply_apply_apply] at heq
  exact heq.symm

/-- Vanishing vertex covariance on translations (`μG` to `νG`): for `X ∈ ker (bdyStar G d)` and
any `Y : VP V d`,
`∫ Z, vpInner G d Z X * vpInner G d Z Y ∂(μG.map (bdyStar G d).moorePenroseInverse) = 0`. -/
theorem cov_vp_ker_bdyStar_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    (μG : Measure (ED E d)) {X : VP V d} (hX : X ∈ LinearMap.ker (bdyStar G d)) (Y : VP V d) :
    ∫ Z, vpInner G d Z X * vpInner G d Z Y ∂(μG.map (bdyStar G d).moorePenroseInverse) = 0 := by
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcont : Continuous (fun Z : VP V d ↦ vpInner G d Z X * vpInner G d Z Y) := by
    simp_rw [vpInner_apply]; fun_prop
  rw [integral_map hmSp.aemeasurable hcont.aestronglyMeasurable]
  have hae : (fun W : ED E d ↦
      vpInner G d ((bdyStar G d).moorePenroseInverse W) X *
        vpInner G d ((bdyStar G d).moorePenroseInverse W) Y) =ᵐ[μG] fun _ ↦ 0 :=
    .of_forall fun W ↦ by
      have hmem : (bdyStar G d).moorePenroseInverse W ∈ centeredSubspace V d := by
        rw [← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]; exact ⟨W, rfl⟩
      dsimp only
      rw [vpInner_eq_zero_of_mem_centeredSubspace_of_mem_ker_bdyStar G hmem hX, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

/-- Vanishing edge covariance on incompatible displacements (`μG` concentrated on `im ∂*`): for
`W ∈ ID G d` and any `U : ED E d`, `∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂μG = 0`. -/
theorem cov_ed_ID_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {μG : Measure (ED E d)}
    (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0)
    {W : ED E d} (hW : W ∈ ID G d) (U : ED E d) :
    ∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂μG = 0 := by
  have hae : (fun W' : ED E d ↦ ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ) =ᵐ[μG] fun _ ↦ 0 := by
    filter_upwards [ae_iff.mpr hμ_supp] with W' hW'
    simp only [SetLike.mem_coe] at hW'
    rw [ID_def, Submodule.mem_orthogonal] at hW
    simp [hW W' hW']
  rw [integral_congr_ae hae, integral_zero]

/-- Symmetric matching covariances starting from a centered measure `νG` on `VP V d` with
`μG := νG.map (bdyStar G d)`: for `X, Y ∈ centeredSubspace V d`,
`∫ Z, vpInner G d Z X * vpInner G d Z Y ∂νG = ∫ W, ⟪W, bdyStar G d X⟫_ℝ * ⟪W, bdyStar G d Y⟫_ℝ ∂μG`.
-/
theorem cov_vp_eq_cov_ed_bdyStar_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {νG : Measure (VP V d)} (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0)
    {X Y : VP V d} (hX : X ∈ centeredSubspace V d) (hY : Y ∈ centeredSubspace V d) :
    ∫ Z, vpInner G d Z X * vpInner G d Z Y ∂νG =
      ∫ W, ⟪W, bdyStar G d X⟫_ℝ * ⟪W, bdyStar G d Y⟫_ℝ ∂(νG.map (bdyStar G d)) := by
  have hmS : Measurable (bdyStar G d) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcont : Continuous (fun W : ED E d ↦ ⟪W, bdyStar G d X⟫_ℝ * ⟪W, bdyStar G d Y⟫_ℝ) := by
    fun_prop
  rw [integral_map hmS.aemeasurable hcont.aestronglyMeasurable]
  rw [centeredSubspace_eq_orthogonal_ker_bdyStar hconn d] at hX hY
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hν_supp] with Z hZ
  simp only [SetLike.mem_coe] at hZ
  rw [centeredSubspace_eq_orthogonal_ker_bdyStar hconn d] at hZ
  rw [inner_bdyStar_eq_vpInner hconn d hZ hX, inner_bdyStar_eq_vpInner hconn d hZ hY]

/-- Symmetric matching covariances on `LinearMap.range (bdyStar G d)` starting from centered `νG`:
for `W, U ∈ LinearMap.range (bdyStar G d)`,
`∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂(νG.map (bdyStar G d))` equals
`∫ Z, vpInner G d Z (∂*⁺ W) * vpInner G d Z (∂*⁺ U) ∂νG`. -/
theorem cov_ed_eq_cov_vp_moorePenroseInverse_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {νG : Measure (VP V d)} (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0)
    {W U : ED E d} (hW : W ∈ LinearMap.range (bdyStar G d))
    (hU : U ∈ LinearMap.range (bdyStar G d)) :
    ∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂(νG.map (bdyStar G d)) =
      ∫ Z, vpInner G d Z ((bdyStar G d).moorePenroseInverse W) *
        vpInner G d Z ((bdyStar G d).moorePenroseInverse U) ∂νG := by
  have hS := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse
  have hX : (bdyStar G d).moorePenroseInverse W ∈ centeredSubspace V d := by
    rw [← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]; exact ⟨W, rfl⟩
  have hY : (bdyStar G d).moorePenroseInverse U ∈ centeredSubspace V d := by
    rw [← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]; exact ⟨U, rfl⟩
  have heq := cov_vp_eq_cov_ed_bdyStar_of_vp hconn hν_supp hX hY
  obtain ⟨X₀, rfl⟩ := hW
  obtain ⟨Y₀, rfl⟩ := hU
  rw [hS.apply_apply_apply, hS.apply_apply_apply] at heq
  exact heq.symm

/-- Symmetric vanishing vertex covariance on `ker (bdyStar G d)` for centered `νG`. -/
theorem cov_vp_ker_bdyStar_eq_zero_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {νG : Measure (VP V d)}
    (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0)
    {X : VP V d} (hX : X ∈ LinearMap.ker (bdyStar G d)) (Y : VP V d) :
    ∫ Z, vpInner G d Z X * vpInner G d Z Y ∂νG = 0 := by
  have hae : (fun Z : VP V d ↦ vpInner G d Z X * vpInner G d Z Y) =ᵐ[νG] fun _ ↦ 0 := by
    filter_upwards [ae_iff.mpr hν_supp] with Z hZ
    simp only [SetLike.mem_coe] at hZ
    rw [vpInner_eq_zero_of_mem_centeredSubspace_of_mem_ker_bdyStar G hZ hX, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

/-- Symmetric vanishing edge covariance on `ID G d` for `μG := νG.map (bdyStar G d)`. -/
theorem cov_ed_ID_eq_zero_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (νG : Measure (VP V d))
    {W : ED E d} (hW : W ∈ ID G d) (U : ED E d) :
    ∫ W', ⟪W', W⟫_ℝ * ⟪W', U⟫_ℝ ∂(νG.map (bdyStar G d)) = 0 := by
  have hmS : Measurable (bdyStar G d) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hμ_supp : (νG.map (bdyStar G d)) (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 := by
    have hclosed : IsClosed (LinearMap.range (bdyStar G d) : Set (ED E d)) :=
      Submodule.isClosed_of_finiteDimensional _
    rw [Measure.map_apply hmS hclosed.measurableSet.compl]
    have hempty : bdyStar G d ⁻¹' (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = ∅ := by
      ext X; simp
    simp [hempty]
  exact cov_ed_ID_eq_zero G hμ_supp hW U

private lemma covMatrix_map_toEuclideanLin {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Finite ι₂] {ρ : Measure (EuclideanSpace ℝ ι₁)} [IsFiniteMeasure ρ]
    (hρ_lp : MemLp id 2 ρ) (M : Matrix ι₂ ι₁ ℝ) :
    TauCeti.covMatrix (ρ.map M.toEuclideanLin) = M * TauCeti.covMatrix ρ * Mᵀ := by
  have _ : Fintype ι₂ := Fintype.ofFinite ι₂
  classical
  have hM_lp := memLp_map_linearMap hρ_lp M.toEuclideanLin
  have hAdj : M.toEuclideanLin.toContinuousLinearMap.adjoint =
      Mᵀ.toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    change M.toEuclideanLin.adjoint = Mᵀ.toEuclideanLin
    rw [← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin]
  have hadj2 : Mᵀ.toEuclideanLin.adjoint = M.toEuclideanLin := by
    rw [← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin, Matrix.transpose_transpose]
  apply Matrix.toEuclideanLin.injective
  ext1 v
  apply ext_inner_left ℝ
  intro u
  have hcovL := TauCeti.covarianceBilin_eq_covMatrix (ρ.map M.toEuclideanLin) hM_lp u v
  have hmap :=
    ProbabilityTheory.covarianceBilin_map hρ_lp M.toEuclideanLin.toContinuousLinearMap u v
  have hcovR :=
    TauCeti.covarianceBilin_eq_covMatrix ρ hρ_lp (Mᵀ.toEuclideanLin u) (Mᵀ.toEuclideanLin v)
  rw [← hcovL]
  change covarianceBilin (ρ.map M.toEuclideanLin.toContinuousLinearMap) u v = _
  rw [hmap, hAdj]
  change covarianceBilin ρ (Mᵀ.toEuclideanLin u) (Mᵀ.toEuclideanLin v) = _
  rw [hcovR, ← LinearMap.adjoint_inner_right Mᵀ.toEuclideanLin, hadj2]
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_symm_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    Matrix.toEuclideanLin.symm (bdyStar G d) =
      (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (bdyMatrix G)ᵀ := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin.apply_symm_apply, bdyStar_eq_kronecker]

private lemma toEuclideanLin_symm_bdyStar_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    Matrix.toEuclideanLin.symm (bdyStar G d).moorePenroseInverse =
      (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
        Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse := by
  have hAdj : (Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse)ᵀ =
      Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse := by
    apply Matrix.toEuclideanLin.injective
    rw [← transposeViaStar_toEuclideanLin, transposeViaStar_eq_adjoint,
      Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply,
      LinearMap.moorePenroseInverse_adjoint]
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin.apply_symm_apply, moorePenroseInverse_bdyStar_eq,
    ← Matrix.toEuclideanLin.apply_symm_apply (bdy G).moorePenroseInverse,
    homPullbackEuclidean_toEuclideanLin, hAdj]

private lemma block_eq_of_kronecker_conj {ι₁ ι₂ : Type*} [Fintype ι₁] {d : ℕ} [NeZero d]
    {A : Matrix ι₂ ι₁ ℝ} {B₁ : Matrix ι₁ ι₁ ℝ} {B₂ : Matrix ι₂ ι₂ ℝ}
    (h : ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A) * ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ B₁) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A)ᵀ =
      (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ B₂) :
    A * B₁ * Aᵀ = B₂ := by
  have hT : ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A)ᵀ = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Aᵀ := by
    ext ⟨k, i⟩ ⟨l, j⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  rw [hT, kronecker_mul_kronecker, kronecker_mul_kronecker, one_mul, one_mul] at h
  ext i j
  simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h (0, i)) (0, j)

/-- Covariance-matrix conjugation `B * covMatrix νG * Bᵀ = covMatrix μG`
for `B = mat(∂*)` when `μG` is concentrated on `im ∂*` and `νG = ∂*⁺_♯ μG`. -/
theorem covMatrix_ed_eq_bdyStar_mul {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {μG : Measure (ED E d)} [IsProbabilityMeasure μG]
    (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0)
    (hμ_lp : MemLp id 2 μG) :
    let B := Matrix.toEuclideanLin.symm (bdyStar G d)
    let νG := μG.map (bdyStar G d).moorePenroseInverse
    B * TauCeti.covMatrix νG * Bᵀ = TauCeti.covMatrix μG := by
  intro B νG
  have _ := isProb_map_linearMap (ρ := μG) (bdyStar G d).moorePenroseInverse
  have hν_lp : MemLp id 2 νG := memLp_map_linearMap hμ_lp (bdyStar G d).moorePenroseInverse
  have hB : B.toEuclideanLin = bdyStar G d := Matrix.toEuclideanLin.apply_symm_apply _
  have hmap : νG.map B.toEuclideanLin = μG := by
    rw [hB]; exact map_bdyStar_moorePenroseInverse_map_bdyStar G d hμ_supp
  rw [← covMatrix_map_toEuclideanLin hν_lp B, hmap]

/-- Covariance-matrix conjugation `B * covMatrix νG * Bᵀ = covMatrix μG` starting from `νG` on
`VP V d` and `μG := νG.map (bdyStar G d)`. -/
theorem covMatrix_ed_eq_bdyStar_mul_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {νG : Measure (VP V d)} [IsFiniteMeasure νG]
    (hν_lp : MemLp id 2 νG) :
    let B := Matrix.toEuclideanLin.symm (bdyStar G d)
    B * TauCeti.covMatrix νG * Bᵀ = TauCeti.covMatrix (νG.map (bdyStar G d)) := by
  intro B
  have hB : B.toEuclideanLin = bdyStar G d := Matrix.toEuclideanLin.apply_symm_apply _
  rw [← covMatrix_map_toEuclideanLin hν_lp B, hB]

/-- Coordinate-block conjugation `∂ᵀ Σ_V ∂ = Σ_E` when `μG` is
`O(d)`-invariant, concentrated on `im ∂*`, and square-integrable, with `νG = ∂*⁺_♯ μG`. -/
theorem edCovBlock_eq_bdy_adjoint_mul {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} [NeZero d] {μG : Measure (ED E d)}
    [IsProbabilityMeasure μG] (hμ_orth : IsOrthInvariantED E d μG)
    (hμ_supp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0)
    (hμ_lp : MemLp id 2 μG) :
    let νG := μG.map (bdyStar G d).moorePenroseInverse
    (bdyMatrix G)ᵀ * vpCovBlock νG * bdyMatrix G = edCovBlock μG := by
  intro νG
  have _ := isProb_map_linearMap (ρ := μG) (bdyStar G d).moorePenroseInverse
  have hν_orth := isOrthInvariantVP_map_moorePenroseInverse G hμ_orth
  have hν_lp : MemLp id 2 νG := memLp_map_linearMap hμ_lp (bdyStar G d).moorePenroseInverse
  have hcov := covMatrix_ed_eq_bdyStar_mul G hμ_supp hμ_lp
  dsimp only at hcov
  rw [toEuclideanLin_symm_bdyStar, covMatrix_eq_kronecker_of_isOrthInvariantVP hν_orth hν_lp,
    covMatrix_eq_kronecker_of_isOrthInvariantED hμ_orth hμ_lp] at hcov
  simpa using block_eq_of_kronecker_conj hcov

/-- Coordinate-block conjugation `∂ᵀ Σ_V ∂ = Σ_E` starting from `νG` on `VP V d` and
`μG := νG.map (bdyStar G d)`. -/
theorem edCovBlock_eq_bdy_adjoint_mul_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} [NeZero d] {νG : Measure (VP V d)}
    [IsProbabilityMeasure νG] (hν_orth : IsOrthInvariantVP V d νG) (hν_lp : MemLp id 2 νG) :
    (bdyMatrix G)ᵀ * vpCovBlock νG * bdyMatrix G = edCovBlock (νG.map (bdyStar G d)) := by
  have _ := isProb_map_linearMap (ρ := νG) (bdyStar G d)
  have hμ_orth := isOrthInvariantED_map_bdyStar G hν_orth
  have hμ_lp : MemLp id 2 (νG.map (bdyStar G d)) := memLp_map_linearMap hν_lp (bdyStar G d)
  have hcov := covMatrix_ed_eq_bdyStar_mul_of_vp G hν_lp
  dsimp only at hcov
  rw [toEuclideanLin_symm_bdyStar, covMatrix_eq_kronecker_of_isOrthInvariantVP hν_orth hν_lp,
    covMatrix_eq_kronecker_of_isOrthInvariantED hμ_orth hμ_lp] at hcov
  simpa using block_eq_of_kronecker_conj hcov

/-- Pseudoinverse covariance conjugation `covMatrix νG = B⁺ * covMatrix μG * B⁺ᵀ` for `νG =
μG.map (bdyStar G d).moorePenroseInverse`. -/
theorem covMatrix_vp_eq_moorePenroseInverse_mul {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} {μG : Measure (ED E d)} [IsFiniteMeasure μG]
    (hμ_lp : MemLp id 2 μG) :
    let Bp := Matrix.toEuclideanLin.symm (bdyStar G d).moorePenroseInverse
    TauCeti.covMatrix (μG.map (bdyStar G d).moorePenroseInverse) =
      Bp * TauCeti.covMatrix μG * Bpᵀ := by
  intro Bp
  have hBp : Bp.toEuclideanLin = (bdyStar G d).moorePenroseInverse :=
    Matrix.toEuclideanLin.apply_symm_apply _
  rw [← hBp, covMatrix_map_toEuclideanLin hμ_lp Bp]

/-- Pseudoinverse covariance conjugation `covMatrix νG = B⁺ * covMatrix μG * B⁺ᵀ` starting from a
centered measure `νG` on a connected multigraph `G`. -/
theorem covMatrix_vp_eq_moorePenroseInverse_mul_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {νG : Measure (VP V d)} [IsProbabilityMeasure νG]
    (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0) (hν_lp : MemLp id 2 νG) :
    let Bp := Matrix.toEuclideanLin.symm (bdyStar G d).moorePenroseInverse
    TauCeti.covMatrix νG = Bp * TauCeti.covMatrix (νG.map (bdyStar G d)) * Bpᵀ := by
  intro Bp
  have hμ_lp : MemLp id 2 (νG.map (bdyStar G d)) := memLp_map_linearMap hν_lp (bdyStar G d)
  have hcov := covMatrix_vp_eq_moorePenroseInverse_mul G hμ_lp
  dsimp only at hcov
  rwa [map_bdyStar_map_moorePenroseInverse hconn d hν_supp] at hcov

/-- Coordinate-block pseudoinverse conjugation `Σ_V = mat(∂ᵀ⁺) * Σ_E * mat(∂⁺)` for `νG = μG.map
(bdyStar G d).moorePenroseInverse`. -/
theorem vpCovBlock_eq_moorePenroseInverse_mul {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} [NeZero d] {μG : Measure (ED E d)}
    [IsProbabilityMeasure μG] (hμ_orth : IsOrthInvariantED E d μG) (hμ_lp : MemLp id 2 μG) :
    vpCovBlock (μG.map (bdyStar G d).moorePenroseInverse) =
      Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse * edCovBlock μG *
        Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse := by
  have _ := isProb_map_linearMap (ρ := μG) (bdyStar G d).moorePenroseInverse
  have hν_orth := isOrthInvariantVP_map_moorePenroseInverse G hμ_orth
  have hν_lp : MemLp id 2 (μG.map (bdyStar G d).moorePenroseInverse) :=
    memLp_map_linearMap hμ_lp (bdyStar G d).moorePenroseInverse
  have hcov := covMatrix_vp_eq_moorePenroseInverse_mul G hμ_lp
  dsimp only at hcov
  have hAdj : (Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse)ᵀ =
      Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse := by
    apply Matrix.toEuclideanLin.injective
    rw [← transposeViaStar_toEuclideanLin, transposeViaStar_eq_adjoint,
      Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply,
      LinearMap.moorePenroseInverse_adjoint, LinearMap.adjoint_adjoint]
  rw [toEuclideanLin_symm_bdyStar_moorePenroseInverse,
    covMatrix_eq_kronecker_of_isOrthInvariantVP hν_orth hν_lp,
    covMatrix_eq_kronecker_of_isOrthInvariantED hμ_orth hμ_lp] at hcov
  have hblk := block_eq_of_kronecker_conj hcov.symm
  rw [hAdj] at hblk
  exact hblk.symm

/-- Coordinate-block pseudoinverse conjugation `Σ_V = mat(∂ᵀ⁺) * Σ_E * mat(∂⁺)` starting from a
centered measure `νG` on a connected multigraph `G`. -/
theorem vpCovBlock_eq_moorePenroseInverse_mul_of_vp {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ} [NeZero d]
    {νG : Measure (VP V d)} [IsProbabilityMeasure νG] (hν_orth : IsOrthInvariantVP V d νG)
    (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0) (hν_lp : MemLp id 2 νG) :
    vpCovBlock νG =
      Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse *
        edCovBlock (νG.map (bdyStar G d)) *
        Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse := by
  have _ := isProb_map_linearMap (ρ := νG) (bdyStar G d)
  have hμ_orth := isOrthInvariantED_map_bdyStar G hν_orth
  have hμ_lp : MemLp id 2 (νG.map (bdyStar G d)) := memLp_map_linearMap hν_lp (bdyStar G d)
  have hblk := vpCovBlock_eq_moorePenroseInverse_mul G hμ_orth hμ_lp
  rwa [map_bdyStar_map_moorePenroseInverse hconn d hν_supp] at hblk

end MatchingCovariances

/-! ### Expected Radius of Gyration -/

section RadiusOfGyration

/-- Expected radius of gyration `(1 / |V|) * ∫ X, ‖X‖ ^ 2 ∂ν` of a
vertex-position measure `ν` on `VP V d`. -/
noncomputable def gyradius {V : Type*} [Fintype V] {d : ℕ} (ν : Measure (VP V d)) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∫ X : VP V d, ‖X‖ ^ 2 ∂ν

/-- Definitional expansion of `gyradius`. -/
theorem gyradius_def {V : Type*} [Fintype V] {d : ℕ} (ν : Measure (VP V d)) :
    gyradius ν = (1 / (Fintype.card V : ℝ)) * ∫ X : VP V d, ‖X‖ ^ 2 ∂ν := by rfl

/-- Expression of `gyradius ν` via summed squared vertex position norms
`∑ v : V, ‖vertexPos X v‖ ^ 2`. -/
theorem gyradius_eq_sum_vertexPos {V : Type*} [Fintype V] {d : ℕ} (ν : Measure (VP V d)) :
    gyradius ν = (1 / (Fintype.card V : ℝ)) * ∫ X : VP V d, ∑ v : V, ‖vertexPos X v‖ ^ 2 ∂ν := by
  rw [gyradius_def]
  congr 1
  refine integral_congr_ae (.of_forall fun X ↦ ?_)
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [vertexPos_apply]

/-- Trace formula `gyradius ν = (1 / |V|) * (covMatrix ν).trace` for a centered square-integrable
probability measure `ν` on `VP V d`. -/
theorem gyradius_eq_trace_covMatrix {V : Type*} [Fintype V] {d : ℕ}
    {ν : Measure (VP V d)} [IsProbabilityMeasure ν]
    (hν_lp : MemLp id 2 ν) (hν_mean : ∫ X, X ∂ν = 0) :
    gyradius ν = (1 / (Fintype.card V : ℝ)) * (TauCeti.covMatrix ν).trace := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix ν hν_lp 0
  simp only [sub_zero, hν_mean, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at h
  rw [gyradius_def, h]

/-- General radius-of-gyration formula, vertex-block form:
`gyradius ν = (d / |V|) * (vpCovBlock ν).trace`. -/
theorem gyradius_eq_trace_vpCovBlock {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]
    {ν : Measure (VP V d)} [IsProbabilityMeasure ν]
    (hν_orth : IsOrthInvariantVP V d ν) (hν_lp : MemLp id 2 ν) :
    gyradius ν = ((d : ℝ) / (Fintype.card V : ℝ)) * (vpCovBlock ν).trace := by
  have hmean : ∫ X, X ∂ν = 0 := integral_id_eq_zero_of_isOrthInvariantVP hν_orth
  rw [gyradius_eq_trace_covMatrix hν_lp hmean,
    covMatrix_eq_kronecker_of_isOrthInvariantVP hν_orth hν_lp, Matrix.trace_kronecker,
    Matrix.trace_one, Fintype.card_fin]
  ring

/-- General radius-of-gyration formula, edge-block form:
`gyradius (∂*⁺_♯ μG) = (d / |V|) * (mat(∂ᵀ⁺) * edCovBlock μG * mat(∂⁺)).trace`. -/
theorem gyradius_eq_trace_edCovBlock {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) {d : ℕ} [NeZero d]
    {μG : Measure (ED E d)} [IsProbabilityMeasure μG]
    (hμ_orth : IsOrthInvariantED E d μG) (hμ_lp : MemLp id 2 μG) :
    gyradius (μG.map (bdyStar G d).moorePenroseInverse) =
      ((d : ℝ) / (Fintype.card V : ℝ)) *
        (Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse * edCovBlock μG *
          Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse).trace := by
  have _ := isProb_map_linearMap (ρ := μG) (bdyStar G d).moorePenroseInverse
  have hν_orth := isOrthInvariantVP_map_moorePenroseInverse G hμ_orth
  have hν_lp : MemLp id 2 (μG.map (bdyStar G d).moorePenroseInverse) :=
    memLp_map_linearMap hμ_lp (bdyStar G d).moorePenroseInverse
  rw [gyradius_eq_trace_vpCovBlock hν_orth hν_lp,
    vpCovBlock_eq_moorePenroseInverse_mul G hμ_orth hμ_lp]

/-- General radius-of-gyration formula starting from a centered measure `νG` on a connected
multigraph `G` and `μG := νG.map (bdyStar G d)`. -/
theorem gyradius_eq_trace_edCovBlock_of_vp {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected)
    {d : ℕ} [NeZero d] {νG : Measure (VP V d)} [IsProbabilityMeasure νG]
    (hν_orth : IsOrthInvariantVP V d νG)
    (hν_supp : νG (centeredSubspace V d : Set (VP V d))ᶜ = 0) (hν_lp : MemLp id 2 νG) :
    gyradius νG =
      ((d : ℝ) / (Fintype.card V : ℝ)) *
        (Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse *
          edCovBlock (νG.map (bdyStar G d)) *
          Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse).trace := by
  rw [gyradius_eq_trace_vpCovBlock hν_orth hν_lp,
    vpCovBlock_eq_moorePenroseInverse_mul_of_vp hconn hν_orth hν_supp hν_lp]

end RadiusOfGyration

/-! ### Cycle Graph and Circulant Laplacian Pseudoinverse Trace -/

section CycleGraph

/-- Directed `e`-cycle graph on vertex and edge index type `Fin e` (`e ≥ 1`), with edge `k`
oriented from `k` to `k + 1`. -/
def cycleGraph (e : ℕ) [NeZero e] : DirectedMultigraph (Fin e) (Fin e) where
  src k := k
  tgt k := k + 1

@[simp]
theorem cycleGraph_src (e : ℕ) [NeZero e] (k : Fin e) : (cycleGraph e).src k = k := by rfl

@[simp]
theorem cycleGraph_tgt (e : ℕ) [NeZero e] (k : Fin e) : (cycleGraph e).tgt k = k + 1 := by rfl

/-- The directed `e`-cycle graph (`e ≥ 1`) has a connected underlying undirected multigraph. -/
theorem isConnected_cycleGraph (e : ℕ) [NeZero e] : (cycleGraph e).toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨(0 : Fin e), by simp⟩, fun x y _ _ ↦ ?_⟩
  have hreach_nat : ∀ n : ℕ, (cycleGraph e).toGraph.Reachable 0 (Fin.ofNat e n) := by
    intro n
    induction n with
    | zero => exact Graph.Reachable.refl (by simp)
    | succ n ih =>
      refine ih.trans (Graph.IsLink.reachable (e := Fin.ofNat e n) ?_)
      rw [(cycleGraph e).toGraph_isLink]
      refine Or.inl ⟨rfl, ?_⟩
      ext
      rw [cycleGraph_tgt, Fin.val_add, Fin.val_one']
      dsimp [Fin.ofNat]
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have hx : (cycleGraph e).toGraph.Reachable 0 x := by
    have hEq : Fin.ofNat e x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    simpa only [hEq] using hreach_nat x.val
  have hy : (cycleGraph e).toGraph.Reachable 0 y := by
    have hEq : Fin.ofNat e y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
    simpa only [hEq] using hreach_nat y.val
  exact hx.symm.trans hy

/-- The cyclomatic number of the `e`-cycle graph (`e ≥ 1`) equals `1`. -/
theorem cyclomaticNumber_cycleGraph (e : ℕ) [NeZero e] :
    (cycleGraph e).toGraph.cyclomaticNumber = 1 := by
  rw [← finrank_loopSpace_eq_cyclomaticNumber,
    finrank_loopSpace_of_connected (isConnected_cycleGraph e)]
  simp

/-- The loop space `ker (bdy (cycleGraph e))` (`e ≥ 1`) is the 1-dimensional span of
`onesVec (Fin e)`. -/
theorem ker_bdy_cycleGraph_eq_span_onesVec (e : ℕ) [NeZero e] :
    LinearMap.ker (bdy (cycleGraph e)) = Submodule.span ℝ {onesVec (Fin e)} := by
  have hmem : onesVec (Fin e) ∈ LinearMap.ker (bdy (cycleGraph e)) := by
    rw [LinearMap.mem_ker]
    ext v
    rw [bdy_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      bdyMatrix_apply, cycleGraph_src, cycleGraph_tgt, onesVec_apply, mul_one,
      Finset.sum_sub_distrib, PiLp.zero_apply]
    have h1 : (∑ j : Fin e, if j + 1 = v then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (v - 1)]
      · simp
      · intro j _ hj; exact ite_eq_right (fun h ↦ absurd (eq_sub_of_add_eq h) hj)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : (∑ j : Fin e, if j = v then (1 : ℝ) else 0) = 1 := by simp
    rw [h1, h2, sub_self]
  have hle : Submodule.span ℝ {onesVec (Fin e)} ≤ LinearMap.ker (bdy (cycleGraph e)) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_singleton (onesVec_ne_zero (Fin e)), ← loopSpace_def,
    finrank_loopSpace_eq_cyclomaticNumber, cyclomaticNumber_cycleGraph]

private lemma sum_ite_add_eq {e : ℕ} [NeZero e] (c d i j : Fin e) :
    (∑ k : Fin e, (if k + c = i then (1 : ℝ) else 0) * (if k + d = j then 1 else 0)) =
      if j - i = d - c then 1 else 0 := by
  rw [Finset.sum_eq_single (i - c)]
  · have hiff : (i - c) + d = j ↔ j - i = d - c :=
      ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by
        calc (i - c) + d = i + (d - c) := by abel
          _ = i + (j - i) := by rw [← h]
          _ = j := by abel⟩
    simp [hiff]
  · intro k _ hk; have hne : k + c ≠ i := fun h ↦ hk (eq_sub_of_add_eq h); simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The Laplacian matrix of `cycleGraph e` (`e ≥ 1`) is the row-circulant matrix generated by
`2 δ_{k, 0} - δ_{k, 1} - δ_{k, -1}`. -/
theorem laplacianMatrix_cycleGraph_eq_rowCirculant (e : ℕ) [NeZero e] :
    laplacianMatrix (cycleGraph e) =
      Matrix.rowCirculant fun k : Fin e ↦
        (if k = 0 then (2 : ℝ) else 0) - (if k = 1 then 1 else 0) -
          (if k = (-1 : Fin e) then 1 else 0) := by
  ext i j
  rw [laplacianMatrix_def, Matrix.mul_apply, Matrix.rowCirculant_apply]
  simp only [Matrix.transpose_apply, bdyMatrix_apply, cycleGraph_src, cycleGraph_tgt]
  have hexpand : ∀ k : Fin e,
      ((if k + 1 = i then (1 : ℝ) else 0) - (if k = i then 1 else 0)) *
        ((if k + 1 = j then 1 else 0) - (if k = j then 1 else 0)) =
      (if k + 1 = i then (1 : ℝ) else 0) * (if k + 1 = j then 1 else 0) -
        (if k + 1 = i then 1 else 0) * (if k + 0 = j then 1 else 0) -
        (if k + 0 = i then 1 else 0) * (if k + 1 = j then 1 else 0) +
        (if k + 0 = i then 1 else 0) * (if k + 0 = j then 1 else 0) := fun _ ↦ by
    simp only [add_zero]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_add_eq]
  simp only [sub_self, zero_sub, sub_zero]
  split_ifs <;> ring

private lemma pow_fin_val_add {e : ℕ} {w : ℂ} (hw : w ^ e = 1) (a b : Fin e) :
    w ^ ((a + b : Fin e) : ℕ) = w ^ (a : ℕ) * w ^ (b : ℕ) := by
  rw [Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod ((a : ℕ) + (b : ℕ)) e]
  rw [pow_add, pow_mul, hw, one_pow, one_mul]

private lemma pow_fin_val_one {e : ℕ} [NeZero e] {w : ℂ} (hw : w ^ e = 1) :
    w ^ ((1 : Fin e) : ℕ) = w := by
  rw [Fin.val_one']
  conv_rhs => rw [← pow_one w, ← Nat.div_add_mod 1 e, pow_add, pow_mul, hw, one_pow, one_mul]

private lemma pow_fin_val_neg_one {e : ℕ} [NeZero e] {w : ℂ} (hw : w ^ e = 1) :
    w ^ ((-1 : Fin e) : ℕ) = w⁻¹ := by
  have hmul : w ^ ((-1 : Fin e) : ℕ) * w = 1 := by
    conv_lhs => rhs; rw [← pow_fin_val_one hw]
    rw [← pow_fin_val_add hw (-1) 1, neg_add_cancel, Fin.val_zero, pow_zero]
  exact eq_inv_of_mul_eq_one_left hmul

private lemma two_sub_exp_sub_exp_inv {θ : ℝ} :
    (2 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) -
        (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))⁻¹ =
      ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  have hreal : (2 : ℝ) - 2 * Real.cos (2 * θ) = 4 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; have hsc := Real.sin_sq_add_cos_sq θ; linarith
  rw [← Complex.exp_neg, show -(((2 * θ : ℝ) : ℂ) * Complex.I) =
      (((-2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, show -2 * θ = -(2 * θ) by ring,
    Real.cos_neg, Real.sin_neg]
  have hC : ((2 : ℝ) - 2 * Real.cos (2 * θ) : ℂ) = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hreal
  push_cast at hC ⊢
  linear_combination hC

private lemma dftMatrix_unitary (e : ℕ) [NeZero e] :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))
    let U : Matrix (Fin e) (Fin e) ℂ :=
      Matrix.of fun i j ↦ (1 / (Real.sqrt (e : ℝ) : ℂ)) * ζ ^ ((i : ℕ) * (j : ℕ))
    Uᴴ * U = 1 := by
  intro ζ U
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e (NeZero.ne e)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hstar : star ζ = ζ⁻¹ := by
    rw [Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, ← Complex.exp_neg]
    congr 1; ring
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr (NeZero.pos e)
  have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  have hsq : (1 / (Real.sqrt (e : ℝ) : ℂ)) * (1 / (Real.sqrt (e : ℝ) : ℂ)) = 1 / (e : ℂ) := by
    rw [one_div_mul_one_div, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt heR.le,
      Complex.ofReal_natCast]
  have hconj_real : star (1 / (Real.sqrt (e : ℝ) : ℂ)) = 1 / (Real.sqrt (e : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, star_mul,
    hconj_real, star_pow, hstar, Matrix.one_apply]
  have hterm : ∀ i : Fin e,
      (ζ⁻¹) ^ ((i : ℕ) * (j₁ : ℕ)) * (1 / (Real.sqrt (e : ℝ) : ℂ)) *
        ((1 / (Real.sqrt (e : ℝ) : ℂ)) * ζ ^ ((i : ℕ) * (j₂ : ℕ))) =
      (1 / (e : ℂ)) * (ζ ^ ((j₂ - j₁ : Fin e) : ℕ)) ^ (i : ℕ) := fun i ↦ by
    have hpow_diff : (ζ⁻¹) ^ (j₁ : ℕ) * ζ ^ (j₂ : ℕ) = ζ ^ ((j₂ - j₁ : Fin e) : ℕ) := by
      rw [inv_pow]
      have hmul : ζ ^ (j₁ : ℕ) * ζ ^ ((j₂ - j₁ : Fin e) : ℕ) = ζ ^ (j₂ : ℕ) := by
        rw [← pow_fin_val_add hζ.pow_eq_one j₁ (j₂ - j₁), add_sub_cancel]
      exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hζ0)).mpr hmul.symm
    calc
      (ζ⁻¹) ^ ((i : ℕ) * (j₁ : ℕ)) * (1 / (Real.sqrt (e : ℝ) : ℂ)) *
          ((1 / (Real.sqrt (e : ℝ) : ℂ)) * ζ ^ ((i : ℕ) * (j₂ : ℕ)))
        = ((1 / (Real.sqrt (e : ℝ) : ℂ)) * (1 / (Real.sqrt (e : ℝ) : ℂ))) *
            (((ζ⁻¹) ^ (j₁ : ℕ) * ζ ^ (j₂ : ℕ)) ^ (i : ℕ)) := by
          rw [mul_pow, pow_mul, pow_mul]; ring
      _ = (1 / (e : ℂ)) * (ζ ^ ((j₂ - j₁ : Fin e) : ℕ)) ^ (i : ℕ) := by rw [hsq, hpow_diff]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  by_cases hj : j₁ = j₂
  · subst hj; simp [sub_self, heC]
  · have hr_ne : j₂ - j₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
    have hr_pos : ((j₂ - j₁ : Fin e) : ℕ) ≠ 0 := fun h ↦ hr_ne (Fin.ext h)
    have hw_ne : ζ ^ ((j₂ - j₁ : Fin e) : ℕ) ≠ 1 :=
      hζ.pow_ne_one_of_pos_of_lt hr_pos (j₂ - j₁).isLt
    have hw_pow : (ζ ^ ((j₂ - j₁ : Fin e) : ℕ)) ^ e = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hsum_zero : (∑ i : Fin e, (ζ ^ ((j₂ - j₁ : Fin e) : ℕ)) ^ (i : ℕ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ (ζ ^ ((j₂ - j₁ : Fin e) : ℕ)) ^ m)]
      have hgeom := geom_sum_mul (ζ ^ ((j₂ - j₁ : Fin e) : ℕ)) e
      rw [hw_pow, sub_self] at hgeom
      exact mul_right_cancel₀ (sub_ne_zero.mpr hw_ne) (by simpa using hgeom)
    simp [hj, hsum_zero]

private lemma penrose_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUhU : Uᴴ * U = 1) (lam : n → ℝ) :
    (U * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Uᴴ).toEuclideanLin.IsMoorePenroseInverse
      (U * Matrix.diagonal (fun j ↦ ((lam j)⁻¹ : ℂ)) * Uᴴ).toEuclideanLin := by
  let D : Matrix n n ℂ := Matrix.diagonal fun j ↦ (lam j : ℂ)
  let Dp : Matrix n n ℂ := Matrix.diagonal fun j ↦ ((lam j)⁻¹ : ℂ)
  let A := U * D * Uᴴ
  let MC := U * Dp * Uᴴ
  have hDDpD : D * Dp * D = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Dp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      exact_mod_cast mul_inv_mul_cancel (lam i)
    · simp [D, Dp, hij]
  have hDpDDp : Dp * D * Dp = Dp := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Dp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      have h := mul_inv_mul_cancel (lam i)⁻¹
      rw [inv_inv] at h
      exact_mod_cast h
    · simp [D, Dp, hij]
  have hP1 : A * MC * A = A := by
    calc A * MC * A = U * (D * (Uᴴ * U) * Dp * (Uᴴ * U) * D) * Uᴴ := by
          simp only [A, MC, Matrix.mul_assoc]
      _ = U * (D * Dp * D) * Uᴴ := by simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
      _ = A := by rw [hDDpD]
  have hP2 : MC * A * MC = MC := by
    calc MC * A * MC = U * (Dp * (Uᴴ * U) * D * (Uᴴ * U) * Dp) * Uᴴ := by
          simp only [A, MC, Matrix.mul_assoc]
      _ = U * (Dp * D * Dp) * Uᴴ := by simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
      _ = MC := by rw [hDpDDp]
  have hP3 : (A * MC).IsHermitian := by
    have hAMC : A * MC = U * (D * Dp) * Uᴴ := by
      calc A * MC = U * (D * (Uᴴ * U) * Dp) * Uᴴ := by simp only [A, MC, Matrix.mul_assoc]
        _ = U * (D * Dp) * Uᴴ := by simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
    rw [hAMC, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hDh : (Matrix.diagonal fun i : n ↦ (lam i : ℂ) * ((lam i)⁻¹ : ℂ)).IsHermitian := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hDh.eq, Matrix.mul_assoc]
  have hP4 : (MC * A).IsHermitian := by
    have hMCA : MC * A = U * (Dp * D) * Uᴴ := by
      calc MC * A = U * (Dp * (Uᴴ * U) * D) * Uᴴ := by simp only [A, MC, Matrix.mul_assoc]
        _ = U * (Dp * D) * Uᴴ := by simp only [hUhU, Matrix.mul_one, Matrix.mul_assoc]
    rw [hMCA, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hDh : (Matrix.diagonal fun i : n ↦ ((lam i)⁻¹ : ℂ) * (lam i : ℂ)).IsHermitian := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hDh.eq, Matrix.mul_assoc]
  exact Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose hP1 hP2 hP3 hP4

private lemma penrose_map_ringHom {n R S : Type*} [Fintype n]
    [CommRing R] [StarRing R] [CommRing S] [StarRing S] (f : R →+* S)
    (hf : ∀ x : R, f (star x) = star (f x)) {A M : Matrix n n R}
    (h1 : A * M * A = A) (h2 : M * A * M = M)
    (h3 : (A * M).IsHermitian) (h4 : (M * A).IsHermitian) :
    A.map f * M.map f * A.map f = A.map f ∧ M.map f * A.map f * M.map f = M.map f ∧
      (A.map f * M.map f).IsHermitian ∧ (M.map f * A.map f).IsHermitian := by
  classical
  have hmul : ∀ X Y : Matrix n n R, (X * Y).map f = X.map f * Y.map f := fun X Y ↦
    (RingHom.mapMatrix_apply f (X * Y)).symm ▸ RingHom.map_mul (RingHom.mapMatrix f) X Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hmul, ← hmul, h1]
  · rw [← hmul, ← hmul, h2]
  · rw [← hmul]; exact h3.map f hf
  · rw [← hmul]; exact h4.map f hf

private lemma moorePenroseInverse_real_trace_of_complex {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) {MC : Matrix n n ℂ}
    (hMP : (L.map Complex.ofReal).toEuclideanLin.IsMoorePenroseInverse MC.toEuclideanLin) :
    ((Matrix.toEuclideanLin.symm L.toEuclideanLin.moorePenroseInverse).trace : ℂ) = MC.trace := by
  let A := L.map Complex.ofReal
  have hP1 := hMP.comp_comp_self
  have hP2 := hMP.comp_comp_self'
  have hP3 := hMP.isSymmetric_comp
  have hP4 := hMP.isSymmetric_comp'
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
    Matrix.toEuclideanLin.injective.eq_iff, ← Matrix.mul_assoc] at hP1 hP2
  rw [← Matrix.toLpLin_mul_same, Matrix.isSymmetric_toEuclideanLin_iff] at hP3 hP4
  have hA_conj : A.map (starRingEnd ℂ) = A := by ext i j; simp [A]
  obtain ⟨hP1c, hP2c, hP3c, hP4c⟩ :=
    penrose_map_ringHom (starRingEnd ℂ) (fun _ ↦ rfl) hP1 hP2 hP3 hP4
  rw [hA_conj] at hP1c hP2c hP3c hP4c
  have hMC_real_eq : MC.map (starRingEnd ℂ) = MC :=
    Matrix.toEuclideanLin.injective
      ((Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose hP1c hP2c hP3c hP4c).unique hMP)
  let MR : Matrix n n ℝ := MC.map Complex.re
  have hMC_eq_MR : MR.map Complex.ofReal = MC := by
    ext i j
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (congrFun (congrFun hMC_real_eq i) j)).symm
  have hmapR_mul : ∀ X Y : Matrix n n ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
    fun X Y ↦ (RingHom.mapMatrix_apply Complex.ofRealHom (X * Y)).symm ▸
      RingHom.map_mul (RingHom.mapMatrix Complex.ofRealHom) X Y
  have hR1 : L * MR * L = L := Matrix.map_injective Complex.ofReal_injective
    (by simpa only [hmapR_mul, hMC_eq_MR] using hP1)
  have hR2 : MR * L * MR = MR := Matrix.map_injective Complex.ofReal_injective
    (by simpa only [hmapR_mul, hMC_eq_MR] using hP2)
  have hR3 : (L * MR).IsHermitian := by
    rw [← Matrix.isHermitian_map_iff (f := Complex.ofReal) (fun _ ↦ by simp)
        Complex.ofReal_injective, hmapR_mul, hMC_eq_MR]
    exact hP3
  have hR4 : (MR * L).IsHermitian := by
    rw [← Matrix.isHermitian_map_iff (f := Complex.ofReal) (fun _ ↦ by simp)
        Complex.ofReal_injective, hmapR_mul, hMC_eq_MR]
    exact hP4
  have hMR_eq : Matrix.toEuclideanLin.symm L.toEuclideanLin.moorePenroseInverse = MR := by
    have hMP_R := Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose hR1 hR2 hR3 hR4
    have huniq := (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hMP_R
    rw [← huniq, LinearEquiv.symm_apply_apply]
  rw [hMR_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun hMC_eq_MR i) i

/-- Trace of the Moore–Penrose pseudoinverse of the cycle-graph Laplacian:
`tr((laplacian (cycleGraph e))⁺) = (e ^ 2 - 1) / 12` for all `e ≥ 1`. -/
theorem trace_moorePenroseInverse_laplacian_cycleGraph (e : ℕ) [NeZero e] :
    (Matrix.toEuclideanLin.symm (laplacian (cycleGraph e)).moorePenroseInverse).trace =
      ((e : ℝ) ^ 2 - 1) / 12 := by
  let cR : Fin e → ℝ := fun k ↦
    (if k = 0 then (2 : ℝ) else 0) - (if k = 1 then 1 else 0) - (if k = (-1 : Fin e) then 1 else 0)
  let cC : Fin e → ℂ := fun k ↦ (cR k : ℂ)
  let L : Matrix (Fin e) (Fin e) ℝ := laplacianMatrix (cycleGraph e)
  let A : Matrix (Fin e) (Fin e) ℂ := L.map Complex.ofReal
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))
  let U : Matrix (Fin e) (Fin e) ℂ :=
    Matrix.of fun i j ↦ (1 / (Real.sqrt (e : ℝ) : ℂ)) * ζ ^ ((i : ℕ) * (j : ℕ))
  let lam : Fin e → ℝ := fun j ↦ 4 * Real.sin (Real.pi * (j : ℝ) / (e : ℝ)) ^ 2
  let D : Matrix (Fin e) (Fin e) ℂ := Matrix.diagonal fun j ↦ (lam j : ℂ)
  let Dp : Matrix (Fin e) (Fin e) ℂ := Matrix.diagonal fun j ↦ ((lam j)⁻¹ : ℂ)
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e (NeZero.ne e)
  have hUhU : Uᴴ * U = 1 := dftMatrix_unitary e
  have hUUh : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUhU
  have hA_rc : A = Matrix.rowCirculant cC := by
    change L.map Complex.ofReal = Matrix.rowCirculant cC
    rw [show L = Matrix.rowCirculant cR from laplacianMatrix_cycleGraph_eq_rowCirculant e,
      Matrix.map_rowCirculant]
  have hAU : A * U = U * D := by
    ext i j
    let w : ℂ := ζ ^ (j : ℕ)
    have hw_pow : w ^ e = 1 := by
      dsimp only [w]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have heig := congrFun (Matrix.rowCirculant_mulVec_pow hw_pow cC) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    have hpoly : (Matrix.circulantPoly cC).eval w = (lam j : ℂ) := by
      rw [Matrix.eval_circulantPoly]
      have hterm : ∀ k : Fin e, cC k * w ^ (k : ℕ) =
          (if k = 0 then (2 : ℂ) * w ^ (k : ℕ) else 0) -
            (if k = 1 then w ^ (k : ℕ) else 0) -
            (if k = (-1 : Fin e) then w ^ (k : ℕ) else 0) := fun k ↦ by
        simp only [cC, cR]; split_ifs <;> push_cast <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_zero, pow_zero, mul_one,
        pow_fin_val_one hw_pow, pow_fin_val_neg_one hw_pow]
      have hw_exp : w = Complex.exp (((2 * (Real.pi * (j : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
          Complex.I) := by
        dsimp only [w, ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hw_exp]; exact two_sub_exp_sub_exp_inv
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, U, Matrix.of_apply]
    have hsum : ∑ k : Fin e, A i k * ((1 / (Real.sqrt (e : ℝ) : ℂ)) * ζ ^ ((k : ℕ) * (j : ℕ))) =
        (1 / (Real.sqrt (e : ℝ) : ℂ)) * ∑ k : Fin e, Matrix.rowCirculant cC i k * w ^ (k : ℕ) := by
      rw [Finset.mul_sum, hA_rc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [w]; rw [← pow_mul, mul_comm (j : ℕ) (k : ℕ)]; ring
    rw [hsum, heig, hpoly]
    dsimp only [w]; rw [← pow_mul, mul_comm (j : ℕ) (i : ℕ)]; ring
  have hA_eq : A = U * D * Uᴴ := by
    calc A = A * (U * Uᴴ) := by rw [hUUh, Matrix.mul_one]
      _ = (A * U) * Uᴴ := (Matrix.mul_assoc A U Uᴴ).symm
      _ = U * D * Uᴴ := by rw [hAU]
  have hMP_C := penrose_of_unitary_diag hUhU lam
  rw [← hA_eq] at hMP_C
  have htr_C := moorePenroseInverse_real_trace_of_complex L hMP_C
  rw [← laplacian_eq_toEuclideanLin] at htr_C
  have hMC_tr : (U * Dp * Uᴴ).trace = ∑ j : Fin e, ((lam j)⁻¹ : ℂ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm U (Dp * Uᴴ), Matrix.mul_assoc, hUhU,
      Matrix.mul_one, Matrix.trace_diagonal]
  dsimp only [Dp] at hMC_tr
  have htr_R : (Matrix.toEuclideanLin.symm (laplacian (cycleGraph e)).moorePenroseInverse).trace =
      ∑ j : Fin e, (lam j)⁻¹ := by
    apply Complex.ofReal_injective
    rw [htr_C, hMC_tr, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_inv]
  rw [htr_R]
  have hIoo : ∑ j : Fin e, (lam j)⁻¹ =
      ∑ j ∈ Finset.Ioo 0 e, (4 * Real.sin (Real.pi * (j : ℝ) / (e : ℝ)) ^ 2)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (4 * Real.sin (Real.pi * (j : ℝ) / (e : ℝ)) ^ 2)⁻¹),
      ← Finset.sum_erase_add (Finset.range e) _ (Finset.mem_range.mpr (NeZero.pos e))]
    have h0 : (4 * Real.sin (Real.pi * ((0 : ℕ) : ℝ) / (e : ℝ)) ^ 2)⁻¹ = 0 := by simp
    have hset : (Finset.range e).erase 0 = Finset.Ioo 0 e := by
      ext j; simp only [Finset.mem_erase, ne_eq, Finset.mem_range, Finset.mem_Ioo]; omega
    rw [h0, add_zero, hset]
  rw [hIoo]
  have hcot_term : ∀ j ∈ Finset.Ioo 0 e,
      (4 * Real.sin (Real.pi * (j : ℝ) / (e : ℝ)) ^ 2)⁻¹ =
        (1 / 4) * (1 + Real.cot (Real.pi * (j : ℝ) / (e : ℝ)) ^ 2) := fun j hj ↦ by
    rcases Finset.mem_Ioo.mp hj with ⟨hj0, hje⟩
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
    have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (NeZero.pos e)
    have hj_lt : (j : ℝ) < e := Nat.cast_lt.mpr hje
    have harg_pos : 0 < Real.pi * (j : ℝ) / (e : ℝ) := by positivity
    have harg_lt : Real.pi * (j : ℝ) / (e : ℝ) < Real.pi := by
      rw [div_lt_iff₀ he_pos]; nlinarith [Real.pi_pos]
    have hsin : Real.sin (Real.pi * (j : ℝ) / (e : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
    rw [Real.cot_eq_cos_div_sin, div_pow]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ) / (e : ℝ))
    field_simp [hsin]
    linarith
  rw [Finset.sum_congr rfl hcot_term, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul, mul_one, Nat.cast_sub (NeZero.pos e),
    GaussSum.sum_cot_sq_Ioo (NeZero.pos e)]
  simp only [Nat.cast_one]
  ring

end CycleGraph

end Papers.arxiv_2205_09049
