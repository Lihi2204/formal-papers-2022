module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2212_13531.MultilayerBlowup
public import Papers.arxiv_2212_13531.MultilayerCalculus
public import Papers.arxiv_2212_13531.MultilayerDefs
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.OneLayerArchitecture
public import Papers.arxiv_2212_13531.OneLayerBlowup1D
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Neural Tangent Kernel Spectral Divergence and Boundary Block Bounds

This module formalizes Corollary 3.4 (`ntk_theory.tex:608–615`, `corollary_proof.tex`) and the
Section 4.1 (`numerical_results.tex:78–89`) spectral analysis of Arnav Gangal, Luis Kim, and
Sean P. Carney, *Physics informed neural networks for elliptic equations with oscillatory
differential operators*, `arXiv:2212.13531v2` (2023): Frobenius–singular-value–eigenvalue
identities, spectral-radius divergence of the positive semidefinite block `K^\epsilon_{uu}`
(since `ntkUU` is real symmetric PSD, its spectral radius equals its largest eigenvalue
`eigenvalues₀ ⟨0, _⟩`, linked via `tendsto_max_eigenvalue_of_diag_atTop` and
`ml_ntkUU_eigenvalues_sq_blowup` with concrete non-vacuity witness
`ml_ntkUU_eigenvalues_sq_blowup_nonvacuity`), and uniform `ε`-independent eigenvalue bounds on
`ntkBB`. All results are proved under standard Lean axioms.

## Main declarations

- **Frobenius–singular-value–eigenvalue identities & Corollary 3.4 spectral-radius blow-up**:
  `Papers.arxiv_2212_13531.frobenius_norm_sq_eq_sum_sq_singularValues`,
  `frobenius_norm_eq_sqrt_sum_sq_singularValues`, `frobenius_norm_sq_eq_sum_eigenvalues_sq`,
  `exists_perm_singularValues_eq_abs_eigenvalues`, `multiset_singularValues_eq_abs_eigenvalues`,
  `singularValues_eq_eigenvalues₀_of_posSemidef`, `diag_sq_le_sum_eigenvalues_sq`,
  `tendsto_sum_eigenvalues_sq_of_diag_atTop`, `tendsto_max_eigenvalue_of_diag_atTop`,
  `oneLayer_ntkUU_eigenvalues_sq_blowup`, `ml_ntkUU_blowup_of_deriv_domination`,
  `ml_ntkUU_blowup_consistent_sign`, `ml_ntkUU_eigenvalues_sq_blowup`,
  `ml_ntkUU_eigenvalues_sq_blowup_nonvacuity`.
- **Uniform $\epsilon$-independent $K_{bb}$ spectral bounds**:
  `ntkBB_eigenvalues_uniform_bound_of_contDiff`, `oneLayer_ntkBB_eigenvalues_bounded`,
  `ml_ntkBB_eigenvalues_bounded`.

## Source correspondence

- `ntk_theory.tex:608–615` & `corollary_proof.tex` (Corollary 3.4):
  `tendsto_max_eigenvalue_of_diag_atTop`, `ml_ntkUU_eigenvalues_sq_blowup`,
  `ml_ntkUU_eigenvalues_sq_blowup_nonvacuity`.
- `numerical_results.tex:78–89`: `frobenius_norm_eq_sqrt_sum_sq_singularValues`,
  `frobenius_norm_sq_eq_sum_eigenvalues_sq`, `exists_perm_singularValues_eq_abs_eigenvalues`,
  `oneLayer_ntkUU_eigenvalues_sq_blowup`, `ml_ntkUU_eigenvalues_sq_blowup`,
  `oneLayer_ntkBB_eigenvalues_bounded`, `ml_ntkBB_eigenvalues_bounded`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Module Topology
open scoped Matrix.Norms.Frobenius

/-! ### Frobenius Norm, Singular Values, Eigenvalues, and Spectral Divergence -/

section SpectralTheory

/-- The squared Frobenius norm of any real matrix equals the sum of squares of its singular
values. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin (Fintype.card n), (Matrix.toEuclideanLin A).singularValues i ^ 2 := by
  classical
  let b := EuclideanSpace.basisFun n ℝ
  let c := EuclideanSpace.basisFun m ℝ
  have hmat : (Matrix.toEuclideanLin A).toMatrix b.toBasis c.toBasis = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hf := LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin A) b c
  rw [hmat] at hf
  rw [hf, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  have hcard : finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (Matrix.toEuclideanLin A).singularValues j ^ 2),
    hcard, ← Fin.sum_univ_eq_sum_range (fun j ↦ (Matrix.toEuclideanLin A).singularValues j ^ 2)]

/-- The Frobenius norm of any real matrix equals the Euclidean norm of its singular values. -/
theorem frobenius_norm_eq_sqrt_sum_sq_singularValues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ = √(∑ i : Fin (Fintype.card n), (Matrix.toEuclideanLin A).singularValues i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg A), frobenius_norm_sq_eq_sum_sq_singularValues A]

/-- The squared Frobenius norm of a real symmetric (`IsHermitian`) matrix equals the sum of
squares of its eigenvalues. -/
theorem frobenius_norm_sq_eq_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    ‖B‖ ^ 2 = ∑ i : ι, hB.eigenvalues i ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ) B, RCLike.re_to_real,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hB.eq, ← sq,
    hB.trace_pow_eq_sum_eigenvalues_pow 2]
  simp

/-- The singular values of a real symmetric (`IsHermitian`) matrix equal the absolute values of its
eigenvalues arranged in decreasing order via a bijection `Fin (card ι) ≃ ι`. -/
theorem exists_perm_singularValues_eq_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ k : Fin (Fintype.card ι),
      (Matrix.toEuclideanLin B).singularValues k = |hB.eigenvalues (π k)| := by
  let e0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let vals : Fin (Fintype.card ι) → ℝ := fun k ↦ |hB.eigenvalues (e0 k)|
  let π : Fin (Fintype.card ι) ≃ ι := (Tuple.sortDesc vals).trans e0
  have hlin : Matrix.toEuclideanLin B =
      Matrix.toLin hB.eigenvectorBasis.toBasis hB.eigenvectorBasis.toBasis
        (Matrix.diagonal hB.eigenvalues) := by
    refine hB.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    simp [hB.toEuclideanLin_eigenvectorBasis]
  have hanti : Antitone fun k ↦ ‖hB.eigenvalues (π k)‖ := fun i j hij ↦ by
    simp only [Real.norm_eq_abs, π, Equiv.trans_apply]
    convert Tuple.antitone_sortDesc vals hij using 1 <;> rfl
  refine ⟨π, fun k ↦ ?_⟩
  rw [hlin, Matrix.singularValues_toLin_diagonal hB.eigenvectorBasis hB.eigenvalues π hanti k,
    Real.norm_eq_abs]

/-- Multiset version: for a real symmetric matrix `B`, the multiset of singular values coincides
with the multiset of absolute values of its eigenvalues. -/
theorem multiset_singularValues_eq_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    Finset.univ.val.map
        (fun k : Fin (Fintype.card ι) ↦ (Matrix.toEuclideanLin B).singularValues k) =
      Finset.univ.val.map (fun i : ι ↦ |hB.eigenvalues i|) := by
  obtain ⟨π, hπ⟩ := exists_perm_singularValues_eq_abs_eigenvalues hB
  simp_rw [hπ]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.map_val, Multiset.map_map]
  rfl

/-- For a real positive semidefinite matrix, the decreasingly ordered singular values coincide
pointwise with the decreasingly ordered eigenvalues `eigenvalues₀`. -/
theorem singularValues_eq_eigenvalues₀_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (k : Fin (Fintype.card ι)) :
    (Matrix.toEuclideanLin B).singularValues k = hB.isHermitian.eigenvalues₀ k := by
  let e0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hlin : Matrix.toEuclideanLin B =
      Matrix.toLin hB.isHermitian.eigenvectorBasis.toBasis
        hB.isHermitian.eigenvectorBasis.toBasis
        (Matrix.diagonal hB.isHermitian.eigenvalues) := by
    refine hB.isHermitian.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    simp [hB.isHermitian.toEuclideanLin_eigenvectorBasis]
  have heig_eq : ∀ i, hB.isHermitian.eigenvalues (e0 i) = hB.isHermitian.eigenvalues₀ i := by
    intro i; simp [Matrix.IsHermitian.eigenvalues, e0]
  have hanti : Antitone fun i ↦ ‖hB.isHermitian.eigenvalues (e0 i)‖ := fun i j hij ↦ by
    simp only [heig_eq, Real.norm_eq_abs]
    have hi : 0 ≤ hB.isHermitian.eigenvalues₀ i := by
      simpa [heig_eq] using hB.eigenvalues_nonneg (e0 i)
    have hj : 0 ≤ hB.isHermitian.eigenvalues₀ j := by
      simpa [heig_eq] using hB.eigenvalues_nonneg (e0 j)
    rw [abs_of_nonneg hi, abs_of_nonneg hj]
    exact hB.isHermitian.eigenvalues₀_antitone hij
  have hdiag := Matrix.singularValues_toLin_diagonal hB.isHermitian.eigenvectorBasis
    hB.isHermitian.eigenvalues e0 hanti k
  rw [hlin, hdiag, heig_eq, Real.norm_eq_abs, abs_of_nonneg]
  simpa [heig_eq] using hB.eigenvalues_nonneg (e0 k)

/-- Every diagonal entry squared of a real symmetric matrix is bounded above by the sum of squared
eigenvalues. -/
theorem diag_sq_le_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (α : ι) :
    B α α ^ 2 ≤ ∑ i : ι, hB.eigenvalues i ^ 2 := by
  rw [← frobenius_norm_sq_eq_sum_eigenvalues_sq hB]
  have hle : |B α α| ≤ ‖B‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm B α α
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- If a diagonal entry of a sequence of real symmetric matrices diverges to `+∞`, the sum of
squared eigenvalues also diverges to `+∞`. -/
theorem tendsto_sum_eigenvalues_sq_of_diag_atTop {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {L : Filter κ} {B : κ → Matrix ι ι ℝ} (hB : ∀ k, (B k).IsHermitian) (α : ι)
    (hdiag : Tendsto (fun k ↦ B k α α) L atTop) :
    Tendsto (fun k ↦ ∑ i : ι, (hB k).eigenvalues i ^ 2) L atTop :=
  tendsto_atTop_mono (fun k ↦ diag_sq_le_sum_eigenvalues_sq (hB k) α)
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiag)

/-- If a diagonal entry of a sequence of positive semidefinite matrices diverges to `+∞`, the top
eigenvalue `eigenvalues₀ 0` also diverges to `+∞`. -/
theorem tendsto_max_eigenvalue_of_diag_atTop {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {L : Filter κ} {B : κ → Matrix ι ι ℝ} (hB : ∀ k, (B k).PosSemidef) (α : ι)
    (hdiag : Tendsto (fun k ↦ B k α α) L atTop) :
    Tendsto (fun k ↦ (hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) L atTop := by
  have hsum : Tendsto (fun k ↦ ∑ i : ι, (hB k).isHermitian.eigenvalues i ^ 2) L atTop :=
    tendsto_sum_eigenvalues_sq_of_diag_atTop (fun k ↦ (hB k).isHermitian) α hdiag
  have hdiv : Tendsto (fun k ↦ (∑ i : ι, (hB k).isHermitian.eigenvalues i ^ 2) /
      (Fintype.card ι : ℝ)) L atTop :=
    hsum.atTop_div_const (Nat.cast_pos.mpr Fintype.card_pos)
  have hsq_le : ∀ k, (∑ i : ι, (hB k).isHermitian.eigenvalues i ^ 2) / (Fintype.card ι : ℝ) ≤
      ((hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 := fun k ↦ by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    let e0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have hle_i : ∀ i : ι, (hB k).isHermitian.eigenvalues i ^ 2 ≤
        ((hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 := fun i ↦ by
      have hnn := (hB k).eigenvalues_nonneg i
      have hmax : (hB k).isHermitian.eigenvalues i ≤
          (hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        have h0 := (hB k).isHermitian.eigenvalues₀_antitone (Fin.zero_le (e0.symm i))
        simpa [Matrix.IsHermitian.eigenvalues] using h0
      exact pow_le_pow_left₀ hnn hmax 2
    exact (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hsq_top : Tendsto (fun k ↦ ((hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2)
      L atTop := tendsto_atTop_mono hsq_le hdiv
  rw [tendsto_atTop]; intro M
  filter_upwards [hsq_top.eventually_ge_atTop ((max M 0) ^ 2)] with k hk
  have h0 : 0 ≤ (hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    let e0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have hnn := (hB k).eigenvalues_nonneg (e0 ⟨0, Fintype.card_pos⟩)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hnn
  have hmax : max M 0 ≤ (hB k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    nlinarith [le_max_right M 0]
  exact (le_max_left M 0).trans hmax

/-- Single-hidden-layer spectral blow-up: along the monotone sequence `ε_k ↓ 0` from
`oneLayer_ntk_blowup_sequential`, both the sum of squared eigenvalues `∑ (λ_i^{ε_k})^2` and the top
eigenvalue `λ_{max}^{ε_k}` of `ntkUU` diverge to `+∞`. -/
theorem oneLayer_ntkUU_eigenvalues_sq_blowup {d : ℕ} {ι_c : Type*}
    [Fintype ι_c] [DecidableEq ι_c]
    {N_c : ℝ} {a sigma : ℝ → ℝ} {pts_c : ι_c → ℝ}
    {th : ℝ → ℝ → OneLayerParam d → ℝ} {eps0 T C t : ℝ}
    (hNc : 0 < N_c) (hσ : ContDiff ℝ 2 sigma) (hσ_pos : ∀ z : ℝ, 0 < deriv sigma z)
    (ha : ContDiff ℝ 1 a) (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps τ p| ≤ C)
    {l : Fin d} (hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l))
    {α : ι_c} (hα : pts_c α ≠ 0) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ∑ i : ι_c,
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues i ^ 2) atTop atTop ∧
      Tendsto (fun k ↦
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues₀ ⟨0, @Fintype.card_pos _ _ ⟨α⟩⟩) atTop atTop := by
  have _ : Nonempty ι_c := ⟨α⟩
  obtain ⟨epsSeq, hanti, htend, huu, _⟩ := oneLayer_ntk_blowup_sequential (1 : ℝ) (0 : ℝ)
    (Empty.elim : Empty → ℝ) hNc hσ hσ_pos ha ha_per ha_nc heps0 ht hbound hl hα
  exact ⟨epsSeq, hanti, htend,
    tendsto_sum_eigenvalues_sq_of_diag_atTop (fun k ↦ ntkUU_isHermitian _ _ _) α huu,
    tendsto_max_eigenvalue_of_diag_atTop (fun k ↦ ntkUU_posSemidef hNc.le _ _) α huu⟩

private lemma ml_periodic_abs_bd {a : ℝ → ℝ} (ha_c : Continuous a)
    (ha_per : Function.Periodic a 1) : ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ y : ℝ, |a y| ≤ M_a := by
  obtain ⟨z₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) ha_c.abs.continuousOn
  refine ⟨|a z₀|, abs_nonneg _, fun y ↦ ?_⟩
  rw [← show a (Int.fract y) = a y by
    rw [Int.fract]; simpa only [mul_one] using ha_per.sub_int_mul_eq ⌊y⌋]
  exact hmax ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

/-- Multilayer diagonal `ntkUU` blow-up under derivative domination and `x_α ≠ 0`. -/
theorem ml_ntkUU_blowup_of_deriv_domination {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c : Type*} (hd0 : d 0 = 1) {N_c : ℝ} (hNc : 0 < N_c)
    {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (α : ι_c) (hpts : pts_c α ≠ 0)
    (γ : Fin (d (Fin.last Λ)))
    (hdom : Tendsto (fun eps ↦
      |deriv (fun y ↦ mlHiddenEval sigma (th eps t) Λ le_rfl y γ) (pts_c α)| / eps)
      (𝓝[>] 0) atTop) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ntkUU N_c
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
        (th (epsSeq k) t) α α) atTop atTop := by
  have ha_diff : Differentiable ℝ a := ha_c1.differentiable one_ne_zero
  obtain ⟨y₀, hy₀⟩ := exists_deriv_ne_zero_of_nonconstant ha_diff ha_nc
  obtain ⟨epsSeq, hanti, htend, hderiv_a⟩ := exists_strictAnti_tendsto_zero_deriv_eq ha_per hpts y₀
  obtain ⟨M_a, hMa_nn, hMa⟩ := ml_periodic_abs_bd ha_c1.continuous ha_per
  obtain ⟨_, _, M₂, _, _, _, hc2⟩ :=
    exists_uniform_c2_bound_mlHiddenEval hsigma hbd (pts_c α) (pts_c α)
  let c_a := |deriv a y₀|
  have hca_pos : 0 < c_a := abs_pos.mpr hy₀
  let S : ℕ → ℝ := fun k ↦ c_a * (|deriv (fun y ↦
    mlHiddenEval sigma (th (epsSeq k) t) Λ le_rfl y γ) (pts_c α)| / epsSeq k) - M_a * M₂
  have hS_top : Tendsto S atTop atTop :=
    ((hdom.comp htend).const_mul_atTop hca_pos).atTop_add tendsto_const_nhds
  have heps_mem : ∀ᶠ k in atTop, epsSeq k ∈ Set.Ioo 0 eps0 :=
    htend (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds heps0))
  have hlb : ∀ᶠ k in atTop, S k ^ 2 / N_c ≤ ntkUU N_c
      (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
      (th (epsSeq k) t) α α := by
    filter_upwards [heps_mem, hS_top.eventually_ge_atTop 0] with k hk hSk
    let phi : ℝ → ℝ := fun y ↦ mlHiddenEval sigma (th (epsSeq k) t) Λ le_rfl y γ
    have hha : DifferentiableAt ℝ a (pts_c α / epsSeq k) := ha_diff _
    have hop := ellipticOp1D_expanded hha
      ((contDiff_mlHiddenEval hsigma (th (epsSeq k) t) Λ le_rfl γ).differentiable_deriv_two
        (pts_c α))
    have hA : |a (pts_c α / epsSeq k) * deriv (deriv phi) (pts_c α)| ≤ M_a * M₂ := by
      rw [abs_mul]
      exact mul_le_mul (hMa _)
        (hc2 Λ le_rfl (epsSeq k) hk t ht (pts_c α) ⟨le_rfl, le_rfl⟩ γ).2.2
        (abs_nonneg _) hMa_nn
    have hB : c_a * (|deriv phi (pts_c α)| / epsSeq k) ≤
        |(1 / epsSeq k) * deriv a (pts_c α / epsSeq k) * deriv phi (pts_c α)| := by
      rw [abs_mul, abs_mul, one_div, abs_inv, abs_of_pos hk.1, hderiv_a k]
      dsimp only [c_a]; ring_nf; rfl
    have hop_lb : S k ≤ |ellipticOp1D a (epsSeq k) phi (pts_c α)| := by
      rw [hop, abs_neg]
      have htri := abs_sub_abs_le_abs_sub
        ((1 / epsSeq k) * deriv a (pts_c α / epsSeq k) * deriv phi (pts_c α))
        (-(a (pts_c α / epsSeq k) * deriv (deriv phi) (pts_c α)))
      rw [sub_neg_eq_add, add_comm, abs_neg] at htri
      dsimp only [S, phi] at hA hB ⊢; linarith
    have hsq := pow_le_pow_left₀ hSk hop_lb 2
    rw [sq_abs, ← coordDeriv_ellipticOp1D_mlOutWeight hd0 hsigma hha (th (epsSeq k) t) γ
      (x := pts_c α)] at hsq
    exact (div_le_div_of_nonneg_right hsq hNc.le).trans
      (sq_coordDeriv_div_le_ntkUU_diag hNc
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
        (th (epsSeq k) t) α (mlOutWeightParam γ))
  refine ⟨epsSeq, hanti, htend, tendsto_atTop_mono' atTop hlb ?_⟩
  exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hS_top).atTop_div_const hNc

/-- Multilayer diagonal `ntkUU` blow-up under consistent per-layer weight signs. -/
theorem ml_ntkUU_blowup_consistent_sign {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c : Type*}
    (hΛ : 1 ≤ Λ) (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (hd0 : d 0 = 1)
    {N_c : ℝ} (hNc : 0 < N_c) {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma)
    (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (α : ι_c) (hpts : pts_c α ≠ 0)
    (hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ntkUU N_c
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
        (th (epsSeq k) t) α α) atTop atTop := by
  let γ : Fin (d (Fin.last Λ)) := ⟨0, hd_pos (Fin.last Λ)⟩
  obtain ⟨M₀, _, _, hM₀, _, _, hc2⟩ :=
    exists_uniform_c2_bound_mlHiddenEval hsigma hbd (pts_c α) (pts_c α)
  let D_max : ℕ := Finset.univ.sup' Finset.univ_nonempty d
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let R_pre : ℝ := (D_max : ℝ) * C' * M₀ + C'
  have hR_pre : 0 ≤ R_pre := by positivity
  obtain ⟨z₀, _, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -R_pre ≤ R_pre))
    (hsigma.continuous_deriv (by norm_num)).continuousOn
  let c_σ : ℝ := deriv sigma z₀
  have hc_pos : 0 < c_σ := hsigma_pos z₀
  have hc_pre : ∀ eps ∈ Set.Ioo 0 eps0, ∀ (l : Fin Λ) (i : Fin (d l.succ)), c_σ ≤ deriv sigma
      ((∑ j : Fin (d l.castSucc), mlWeight (th eps t) l i j * mlHiddenEval sigma (th eps t)
        l.val (Nat.le_of_lt l.isLt) (pts_c α) j) + mlBias (th eps t) l i) :=
    fun eps heps l i ↦ by
      have hD : (d l.castSucc : ℝ) ≤ (D_max : ℝ) :=
        Nat.cast_le.mpr (Finset.le_sup' d (Finset.mem_univ l.castSucc))
      have hsum : |∑ j : Fin (d l.castSucc), mlWeight (th eps t) l i j *
          mlHiddenEval sigma (th eps t) l.val (Nat.le_of_lt l.isLt) (pts_c α) j| ≤
          (d l.castSucc : ℝ) * C' * M₀ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ ↦ C' * M₀) fun j _ ↦ ?_).trans_eq (by
          simp [mul_assoc])
        rw [abs_mul]
        exact mul_le_mul ((hbd eps heps t ht (.weight l i j)).trans (le_max_left C 0))
          (hc2 l.val (Nat.le_of_lt l.isLt) eps heps t ht (pts_c α) ⟨le_rfl, le_rfl⟩ j).1
          (abs_nonneg _) hC'
      have hbias : |mlBias (th eps t) l i| ≤ C' :=
        (hbd eps heps t ht (.bias l i)).trans (le_max_left C 0)
      exact hz₀_min (abs_le.mp <| (abs_add_le _ _).trans <| (add_le_add hsum hbias).trans <| by
        dsimp only [R_pre]; gcongr)
  have hmin_top : ∀ l : Fin Λ, Tendsto (fun eps ↦ mlMinWeight hd_pos (th eps t) l /
      eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop := fun l ↦ by
    rw [tendsto_atTop]; intro B
    have hall : ∀ᶠ eps in 𝓝[>] 0, ∀ p : Fin (d l.succ) × Fin (d l.castSucc),
        B ≤ |mlWeight (th eps t) l p.1 p.2| / eps ^ (1 / (Λ : ℝ)) :=
      eventually_all.mpr fun p ↦ (hdom l p.1 p.2).eventually_ge_atTop B
    filter_upwards [hall, eventually_mem_nhdsWithin] with eps hB (heps_pos : 0 < eps)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos heps_pos _), le_mlMinWeight_iff]
    exact fun i j ↦ (le_div_iff₀ (Real.rpow_pos_of_pos heps_pos _)).mp (hB (i, j))
  have hprod_top : Tendsto (fun eps ↦
      c_σ ^ Λ * ∏ l : Fin Λ, mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)))
      (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop (pow_pos hc_pos Λ) ?_
    rw [tendsto_atTop]; intro B
    have hall : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ,
        max B 1 ≤ mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)) :=
      eventually_all.mpr fun l ↦ (hmin_top l).eventually_ge_atTop (max B 1)
    filter_upwards [hall] with eps hB
    let l₀ : Fin Λ := ⟨0, hΛ⟩
    have hge1 : ∀ l ∈ (Finset.univ : Finset (Fin Λ)),
        1 ≤ mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)) :=
      fun l _ ↦ (le_max_right B 1).trans (hB l)
    have hprod1 : 1 ≤ ∏ l ∈ (Finset.univ.erase l₀),
        mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)) :=
      Finset.prod_induction _ (fun y ↦ 1 ≤ y) (fun _ _ ha hb ↦ by nlinarith) le_rfl
        fun l hl ↦ hge1 l (Finset.mem_of_mem_erase hl)
    have h0 := (le_max_left B 1).trans (hB l₀)
    have h0pos : 0 ≤ mlMinWeight hd_pos (th eps t) l₀ / eps ^ (1 / (Λ : ℝ)) :=
      le_trans zero_le_one (hge1 l₀ (Finset.mem_univ l₀))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
    nlinarith
  have hderiv_dom : Tendsto (fun eps ↦
      |deriv (fun y ↦ mlHiddenEval sigma (th eps t) Λ le_rfl y γ) (pts_c α)| / eps)
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hprod_top
    filter_upwards [Ioo_mem_nhdsGT heps0, hsign] with eps heps_mem hsign_eps
    have hderiv_lb := deriv_mlHiddenEval_consistent_sign_lb hd_pos (hsigma.of_le (by norm_num))
      hc_pos.le (hc_pre eps heps_mem) hsign_eps γ
    have hpow_eps : ∏ _l : Fin Λ, eps ^ (1 / (Λ : ℝ)) = eps := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul heps_mem.1.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one]
    rw [Finset.prod_div_distrib, hpow_eps, mul_div_assoc']
    exact div_le_div_of_nonneg_right hderiv_lb heps_mem.1.le
  exact ml_ntkUU_blowup_of_deriv_domination hd0 hNc hsigma ha_c1 ha_per ha_nc heps0 hbd ht
    pts_c α hpts γ hderiv_dom

/-- Multilayer spectral blow-up: along `ε_k ↓ 0`, both the sum of squared eigenvalues
`∑ (λ_i^{ε_k})^2` and the top eigenvalue `λ_{max}^{ε_k}` of `ntkUU` diverge to `+∞`. -/
theorem ml_ntkUU_eigenvalues_sq_blowup {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c : Type*} [Fintype ι_c] [DecidableEq ι_c]
    (hΛ : 1 ≤ Λ) (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (hd0 : d 0 = 1)
    {N_c : ℝ} (hNc : 0 < N_c) {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma)
    (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (α : ι_c) (hpts : pts_c α ≠ 0)
    (hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ∑ i : ι_c,
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues i ^ 2) atTop atTop ∧
      Tendsto (fun k ↦
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues₀ ⟨0, @Fintype.card_pos _ _ ⟨α⟩⟩) atTop atTop := by
  have _ : Nonempty ι_c := ⟨α⟩
  obtain ⟨epsSeq, hanti, htend, huu⟩ := ml_ntkUU_blowup_consistent_sign hΛ hd_pos hd0 hNc hsigma
    hsigma_pos ha_c1 ha_per ha_nc heps0 hbd ht pts_c α hpts hsign hdom
  exact ⟨epsSeq, hanti, htend,
    tendsto_sum_eigenvalues_sq_of_diag_atTop (fun k ↦ ntkUU_isHermitian _ _ _) α huu,
    tendsto_max_eigenvalue_of_diag_atTop (fun k ↦ ntkUU_posSemidef hNc.le _ _) α huu⟩

private abbrev specDim : Fin 3 → ℕ := ![1, 2, 1]
private lemma specDim0 : specDim 0 = 1 := rfl

private def specParam : MultiLayerParam 2 specDim → ℝ
  | .weight _ _ _ | .outWeight _ => 1
  | .bias _ _ | .outBias => 0

private lemma specParam_abs_le_one (p : MultiLayerParam 2 specDim) : |specParam p| ≤ 1 := by
  cases p <;> simp [specParam]

private lemma specParam_weight_eq_one (l : Fin 2)
    (i : Fin (specDim l.succ)) (j : Fin (specDim l.castSucc)) : mlWeight specParam l i j = 1 :=
  rfl

private lemma specOscConductivity_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma specOscConductivity_periodic :
    Function.Periodic (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) 1 := fun y ↦ by
  dsimp only
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma specOscConductivity_nonconst : ∃ y₁ y₂ : ℝ,
    (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) y₁ ≠
      (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) y₂ :=
  ⟨0, 1 / 2, by dsimp only; norm_num [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]⟩

private lemma spec_rpow_half_tendsto_zero :
    Tendsto (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  exact (by simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
    (hcont.continuousAt (x := 0)).tendsto :
      Tendsto (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

private lemma spec_inv_rpow_half_tendsto_atTop :
    Tendsto (fun eps : ℝ ↦ (eps ^ (1 / (2 : ℝ)))⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    spec_rpow_half_tendsto_zero (eventually_mem_nhdsWithin.mono fun _ (heps : 0 < _) ↦
      Real.rpow_pos_of_pos heps _))

/-- Concrete non-vacuity witness instantiating `ml_ntkUU_eigenvalues_sq_blowup` (Corollary 3.4)
on a width-2 depth-2 `Real.tanh` network with strictly positive weights, oscillatory conductivity
`a(y) = 2 + cos(2π y)`, and collocation point `x_0 = 1 / 3 ≠ 0`, showing both the sum of
squared eigenvalues and the spectral radius `eigenvalues₀ ⟨0, _⟩` of the PSD block `ntkUU`
diverge to `+∞` along `ε_k ↓ 0`. -/
theorem ml_ntkUU_eigenvalues_sq_blowup_nonvacuity :
    ∃ (d : Fin 3 → ℕ) (hd0 : d 0 = 1) (a : ℝ → ℝ) (pts_c : Fin 1 → ℝ)
      (th : ℝ → ℝ → MultiLayerParam 2 d → ℝ) (epsSeq : ℕ → ℝ),
      d = ![1, 2, 1] ∧ a = (fun y ↦ 2 + Real.cos (2 * Real.pi * y)) ∧ pts_c = ![1 / 3] ∧
      (∀ eps t l i j, mlWeight (th eps t) l i j = 1) ∧
      StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ∑ i : Fin 1,
        (ntkUU_isHermitian (1 : ℝ)
          (fun w m ↦ ellipticOp1D a (epsSeq k) (mlRealize Real.tanh hd0 w) (pts_c m))
          (th (epsSeq k) 0)).eigenvalues i ^ 2) atTop atTop ∧
      Tendsto (fun k ↦
        (ntkUU_isHermitian (1 : ℝ)
          (fun w m ↦ ellipticOp1D a (epsSeq k) (mlRealize Real.tanh hd0 w) (pts_c m))
          (th (epsSeq k) 0)).eigenvalues₀ ⟨0, by decide⟩) atTop atTop := by
  have hd_pos : ∀ l : Fin 3, 0 < specDim l := fun l ↦ by fin_cases l <;> decide
  let a : ℝ → ℝ := fun y ↦ 2 + Real.cos (2 * Real.pi * y)
  let pts_c : Fin 1 → ℝ := ![1 / 3]
  let th : ℝ → ℝ → MultiLayerParam 2 specDim → ℝ := fun _ _ ↦ specParam
  have hsigma_pos : ∀ z : ℝ, 0 < deriv Real.tanh z := fun z ↦ by rw [Real.deriv_tanh]; positivity
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : MultiLayerParam 2 specDim, |th eps t p| ≤ 1 := fun _ _ _ _ p ↦ specParam_abs_le_one p
  have hsign : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ l : Fin 2, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (specDim l.succ)) (j : Fin (specDim l.castSucc)),
        0 < s * mlWeight (th eps 0) l i j := Eventually.of_forall fun eps l ↦ ⟨1, Or.inl rfl,
    fun i j ↦ by
      rw [show mlWeight (th eps 0) l i j = 1 from specParam_weight_eq_one l i j]
      norm_num⟩
  have hdom : ∀ (l : Fin 2) (i : Fin (specDim l.succ)) (j : Fin (specDim l.castSucc)), Tendsto
      (fun eps ↦ |mlWeight (th eps 0) l i j| / eps ^ (1 / (2 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
    intro l i j
    rw [show (fun eps : ℝ ↦ |mlWeight (th eps 0) l i j| / eps ^ (1 / (2 : ℝ))) =
        fun eps : ℝ ↦ (eps ^ (1 / (2 : ℝ)))⁻¹ from funext fun eps ↦ by
      rw [show mlWeight (th eps 0) l i j = 1 from specParam_weight_eq_one l i j, abs_one, one_div]]
    exact spec_inv_rpow_half_tendsto_atTop
  obtain ⟨epsSeq, hanti, heps_tend, hsum, hmax⟩ := ml_ntkUU_eigenvalues_sq_blowup (Λ := 2)
    (by decide) hd_pos specDim0 (by norm_num : (0 : ℝ) < 1) Real.contDiff_tanh hsigma_pos
    specOscConductivity_contDiff specOscConductivity_periodic specOscConductivity_nonconst
    zero_lt_one hbd ⟨le_rfl, zero_le_one⟩ pts_c 0 (by norm_num [pts_c]) hsign hdom
  exact ⟨specDim, specDim0, a, pts_c, th, epsSeq, rfl, rfl, rfl,
    fun _ _ l i j ↦ specParam_weight_eq_one l i j, hanti, heps_tend, hsum, hmax⟩

end SpectralTheory

/-! ### Uniform $\epsilon$-Independent Bounds on the Boundary Block $K^\epsilon_{bb}$ -/

section BoundaryBlockBounds

private lemma continuous_ntkBB_of_contDiff {X ι_b ι_p : Type*}
    [Fintype ι_b] [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) {u : (ι_p → ℝ) → X → ℝ} {pts_b : ι_b → X}
    (hu : ∀ j : ι_b, ContDiff ℝ 1 (fun w ↦ u w (pts_b j))) :
    Continuous (fun w : ι_p → ℝ ↦
      ‖ntkBB N_b lam (fun v j ↦ u v (pts_b j)) w‖) := by
  have hcd_cont : ∀ (j : ι_b) (l : ι_p),
      Continuous (fun w : ι_p → ℝ ↦ coordDeriv (fun v ↦ u v (pts_b j)) w l) := fun j l ↦ by
    have hfun : (fun w : ι_p → ℝ ↦ coordDeriv (fun v ↦ u v (pts_b j)) w l) =
        fun w ↦ fderiv ℝ (fun v ↦ u v (pts_b j)) w (Pi.single l 1) := funext fun w ↦
      coordDeriv_eq_fderiv_single
        (((hu j).differentiable one_ne_zero w).hasFDerivAt) l
    rw [hfun]
    exact ((hu j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hentry : ∀ i j : ι_b,
      Continuous (fun w : ι_p → ℝ ↦ ntkBB N_b lam (fun v m ↦ u v (pts_b m)) w i j) := by
    intro i j
    simp_rw [ntkBB_apply]
    have hsum : Continuous (fun w : ι_p → ℝ ↦ ∑ l : ι_p,
        coordDeriv (fun v ↦ u v (pts_b i)) w l *
          coordDeriv (fun v ↦ u v (pts_b j)) w l) := by
      rw [show (fun w : ι_p → ℝ ↦ ∑ l : ι_p,
          coordDeriv (fun v ↦ u v (pts_b i)) w l *
            coordDeriv (fun v ↦ u v (pts_b j)) w l) =
          ∑ l : ι_p, fun w : ι_p → ℝ ↦
            coordDeriv (fun v ↦ u v (pts_b i)) w l *
              coordDeriv (fun v ↦ u v (pts_b j)) w l from
        funext fun w ↦ by simp only [Finset.sum_apply]]
      exact Finset.sum_induction _ Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const
        fun l _ ↦ (hcd_cont i l).mul (hcd_cont j l)
    exact continuous_const.mul hsum
  have hmat : Continuous (fun w : ι_p → ℝ ↦
      ntkBB N_b lam (fun v j ↦ u v (pts_b j)) w) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hentry i j
  exact continuous_norm.comp hmat

/-- General `ε, t`-independent bound on `‖ntkBB‖_F` and every eigenvalue of `ntkBB` whenever `u`
is `C^1` in parameters and parameters stay uniformly bounded (`|θ(ε, t) p| ≤ C`). -/
theorem ntkBB_eigenvalues_uniform_bound_of_contDiff {X ι_b ι_p : Type*}
    [Fintype ι_b] [DecidableEq ι_b] [Fintype ι_p] [DecidableEq ι_p]
    (N_b lam : ℝ) {u : (ι_p → ℝ) → X → ℝ} {pts_b : ι_b → X}
    (hu : ∀ j : ι_b, ContDiff ℝ 1 (fun w ↦ u w (pts_b j)))
    {eps0 T C : ℝ} {th : ℝ → ℝ → ι_p → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T, ∀ p : ι_p, |th eps t p| ≤ C) :
    ∃ M_bb : ℝ, 0 ≤ M_bb ∧ ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ‖ntkBB N_b lam (fun v j ↦ u v (pts_b j)) (th eps t)‖ ≤ M_bb ∧
        ∀ i : ι_b, |(ntkBB_isHermitian N_b lam (fun v j ↦ u v (pts_b j))
          (th eps t)).eigenvalues i| ≤ M_bb := by
  let C' : ℝ := max C 0
  let box : Set (ι_p → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-C') C'
  have hcomp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : box.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ by simp [C']⟩
  obtain ⟨w₀, _, hw₀_max⟩ := hcomp.exists_isMaxOn hne
    (continuous_ntkBB_of_contDiff N_b lam hu).continuousOn
  refine ⟨‖ntkBB N_b lam (fun v j ↦ u v (pts_b j)) w₀‖, norm_nonneg _, fun eps heps t ht ↦ ?_⟩
  have hmem : th eps t ∈ box := fun p _ ↦
    abs_le.mp ((hbd eps heps t ht p).trans (le_max_left C 0))
  have hnorm_le : ‖ntkBB N_b lam (fun v j ↦ u v (pts_b j)) (th eps t)‖ ≤
      ‖ntkBB N_b lam (fun v j ↦ u v (pts_b j)) w₀‖ := hw₀_max hmem
  refine ⟨hnorm_le, fun i ↦ ?_⟩
  have hB := ntkBB_isHermitian N_b lam (fun v j ↦ u v (pts_b j)) (th eps t)
  have hsq : hB.eigenvalues i ^ 2 ≤ ‖ntkBB N_b lam (fun v j ↦ u v (pts_b j)) w₀‖ ^ 2 := by
    have hsum_le : hB.eigenvalues i ^ 2 ≤ ∑ k : ι_b, hB.eigenvalues k ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [← frobenius_norm_sq_eq_sum_eigenvalues_sq hB] at hsum_le
    exact hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))

/-- Uniform `ε`-independent bound on `‖ntkBB‖_F` and eigenvalues of `ntkBB` for 1-hidden-layer
networks with uniformly bounded parameters. -/
theorem oneLayer_ntkBB_eigenvalues_bounded {d : ℕ} {ι_b : Type*}
    [Fintype ι_b] [DecidableEq ι_b] (N_b lam : ℝ) (pts_b : ι_b → ℝ)
    {sigma : ℝ → ℝ} (hσ : ContDiff ℝ 1 sigma)
    {eps0 T C : ℝ} {th : ℝ → ℝ → OneLayerParam d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps t p| ≤ C) :
    ∃ M_bb : ℝ, 0 ≤ M_bb ∧ ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ‖ntkBB N_b lam (fun v j ↦ oneLayerRealize sigma v (pts_b j)) (th eps t)‖ ≤ M_bb ∧
        ∀ i : ι_b, |(ntkBB_isHermitian N_b lam
          (fun v j ↦ oneLayerRealize sigma v (pts_b j)) (th eps t)).eigenvalues i| ≤ M_bb :=
  ntkBB_eigenvalues_uniform_bound_of_contDiff N_b lam
    (fun j ↦ contDiff_oneLayerRealize_param hσ (pts_b j)) hbd

/-- Uniform `ε`-independent bound on `‖ntkBB‖_F` and eigenvalues of `ntkBB` for multilayer networks
with uniformly bounded parameters. -/
theorem ml_ntkBB_eigenvalues_bounded {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} {ι_b : Type*}
    [Fintype ι_b] [DecidableEq ι_b] (hd0 : d 0 = 1) (N_b lam : ℝ) (pts_b : ι_b → ℝ)
    {sigma : ℝ → ℝ} (hσ : ContDiff ℝ 1 sigma)
    {eps0 T C : ℝ} {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C) :
    ∃ M_bb : ℝ, 0 ≤ M_bb ∧ ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ‖ntkBB N_b lam (fun v j ↦ mlRealize sigma hd0 v (pts_b j)) (th eps t)‖ ≤ M_bb ∧
        ∀ i : ι_b, |(ntkBB_isHermitian N_b lam
          (fun v j ↦ mlRealize sigma hd0 v (pts_b j)) (th eps t)).eigenvalues i| ≤ M_bb :=
  ntkBB_eigenvalues_uniform_bound_of_contDiff N_b lam
    (fun j ↦ contDiff_mlRealize_param hd0 hσ (pts_b j)) hbd

end BoundaryBlockBounds

end Papers.arxiv_2212_13531
