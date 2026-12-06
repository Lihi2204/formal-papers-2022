module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Thomas
   B. Schön, "Surprises in adversarially-trained linear regression", arXiv:2205.12695 (v1),
   https://arxiv.org/abs/2205.12695. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12695.Formulation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Norm Linear Interpolators, Entrywise Minimum, and Subdifferential Optimality

Formalization under standard Lean axioms of the minimum-$\ell_q$, $\ell_1$, and $\ell_2$ linear
interpolators (including existence, uniqueness, and the closed-form Moore–Penrose formula
$X^\top (X X^\top)^{-1} y$), the closed-form Ridge regression predictor
$\hat{\beta}^{\mathrm{ridge}}(\delta) = X^\top (X X^\top + n \delta I_n)^{-1} y$ and its
convergence $\hat{\beta}^{\mathrm{ridge}}(\delta) \to \hat{\beta}^{\mathrm{min}\text{-}\ell_2}$
as $\delta \to 0^+$, the matrix entrywise minimum nonzero magnitude $\gamma_{\min}(X)$,
the sample dual component functions $f_i$ and $g_i$, and the Fermat subdifferential optimality
equivalence on `TauCeti.subdifferential` from Section 3 of Antônio H. Ribeiro, Dave Zachariah, and
Thomas B. Schön, *Surprises in adversarially-trained linear regression* (`arXiv:2205.12695v1`).

## Main declarations

* `Papers.arxiv_2205_12695.IsMinNormInterpolator`,
  `Papers.arxiv_2205_12695.IsMinL1Interpolator`,
  `Papers.arxiv_2205_12695.IsMinL2Interpolator`.
* `Papers.arxiv_2205_12695.exists_isMinNormInterpolator_of_mem_range`,
  `Papers.arxiv_2205_12695.exists_isMinNormInterpolator_of_rank_eq`,
  `Papers.arxiv_2205_12695.exists_isMinL1Interpolator_of_rank_eq`,
  `Papers.arxiv_2205_12695.unique_isMinNormInterpolator_l2`,
  `Papers.arxiv_2205_12695.existsUnique_isMinL2Interpolator_of_rank_eq`,
  `Papers.arxiv_2205_12695.isUnit_det_mul_transpose_of_rank_eq`,
  `Papers.arxiv_2205_12695.isMinL2Interpolator_iff_eq_closedForm`,
  `Papers.arxiv_2205_12695.isUnit_det_mul_transpose_add_smul_one`,
  `Papers.arxiv_2205_12695.ridgeMinimizer`,
  `Papers.arxiv_2205_12695.isMinOn_ridgeRisk_iff_eq_closedForm`,
  `Papers.arxiv_2205_12695.tendsto_ridgeMinimizer_nhds_zero`,
  `Papers.arxiv_2205_12695.tendsto_ridgeMinimizer_nhdsWithin_zero`,
  `Papers.arxiv_2205_12695.empiricalAdvRisk_eq_sq_of_mulVec_eq`.
* `Papers.arxiv_2205_12695.gammaMin`, `Papers.arxiv_2205_12695.advComponentLp`,
  `Papers.arxiv_2205_12695.advComponentL2`, `Papers.arxiv_2205_12695.dotPairing`,
  `Papers.arxiv_2205_12695.zero_mem_subdifferential_iff_isMinOn`.

## Source correspondence

From `main.tex` (`arXiv:2205.12695v1`, Section 3):

* Section 3 (`sec:overparameterized-models`, `sec:minimizer-lp-attacks`, `main.tex` lines
  298–300): `IsMinNormInterpolator`, `IsMinL1Interpolator`, `IsMinL2Interpolator`,
  `exists_isMinL1Interpolator_of_rank_eq`, `existsUnique_isMinL2Interpolator_of_rank_eq`,
  `isMinL2Interpolator_iff_eq_closedForm`, `ridgeMinimizer`,
  `isMinOn_ridgeRisk_iff_eq_closedForm`, `tendsto_ridgeMinimizer_nhds_zero`,
  `tendsto_ridgeMinimizer_nhdsWithin_zero`, `empiricalAdvRisk_eq_sq_of_mulVec_eq`, `gammaMin`.
* Section 3.3–3.4 (`main.tex` lines 417, 429, 456, 463): `advComponentL2`, `advComponentLp`,
  `empiricalAdvRisk_eq_sum_advComponentLp_sq`, `dotPairing`,
  `zero_mem_subdifferential_iff_isMinOn`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2205_12695

/-! ### 1. Minimum-Norm Linear Interpolators and Closed-Form $\ell_2$ Formula -/

section MinNormInterpolators

/-- Predicate stating that $\beta \in \mathbb{R}^m$ is a minimum-$\ell_q$-norm linear interpolator
of $(X, y)$, i.e., $X\beta = y$ and $\|\beta\|_q \le \|\beta'\|_q$ for all $\beta' \in \mathbb{R}^m$
satisfying $X\beta' = y$. -/
@[nolint defsWithUnderscore]
def IsMinNormInterpolator (q : ℝ≥0∞) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : Prop :=
  X *ᵥ β = y ∧ ∀ β' : Fin m → ℝ, X *ᵥ β' = y → ‖WithLp.toLp q β‖ ≤ ‖WithLp.toLp q β'‖

/-- Definitional unfolding of `Papers.arxiv_2205_12695.IsMinNormInterpolator`. -/
lemma isMinNormInterpolator_def (q : ℝ≥0∞) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (β : Fin m → ℝ) :
    IsMinNormInterpolator q X y β ↔
      X *ᵥ β = y ∧ ∀ β' : Fin m → ℝ, X *ᵥ β' = y → ‖WithLp.toLp q β‖ ≤ ‖WithLp.toLp q β'‖ := by
  rfl

/-- Characterization of `Papers.arxiv_2205_12695.IsMinNormInterpolator`. -/
@[simp, grind =]
theorem isMinNormInterpolator_iff (q : ℝ≥0∞) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (β : Fin m → ℝ) :
    IsMinNormInterpolator q X y β ↔
      X *ᵥ β = y ∧ ∀ β' : Fin m → ℝ, X *ᵥ β' = y → ‖WithLp.toLp q β‖ ≤ ‖WithLp.toLp q β'‖ := by
  rfl

/-- Any minimum-$\ell_q$-norm linear interpolator satisfies $X\beta = y$. -/
lemma IsMinNormInterpolator.mulVec_eq {q : ℝ≥0∞} {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {y : Fin n → ℝ} {β : Fin m → ℝ} (h : IsMinNormInterpolator q X y β) :
    X *ᵥ β = y :=
  ((isMinNormInterpolator_iff q X y β).mp h).1

/-- A minimum-$\ell_q$-norm linear interpolator minimizes $\ell_q$-norm over $\{X\beta' = y\}$. -/
lemma IsMinNormInterpolator.norm_le {q : ℝ≥0∞} {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {y : Fin n → ℝ} {β : Fin m → ℝ} (h : IsMinNormInterpolator q X y β) {β' : Fin m → ℝ}
    (hβ' : X *ᵥ β' = y) :
    ‖WithLp.toLp q β‖ ≤ ‖WithLp.toLp q β'‖ :=
  ((isMinNormInterpolator_iff q X y β).mp h).2 β' hβ'

/-- Predicate stating that $\beta \in \mathbb{R}^m$ is a minimum-$\ell_1$-norm linear interpolator
$\hat{\beta}^{\mathrm{min}\text{-}\ell_1}$ of $(X, y)$. -/
@[nolint defsWithUnderscore]
def IsMinL1Interpolator {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : Prop :=
  IsMinNormInterpolator 1 X y β

/-- Characterization of `Papers.arxiv_2205_12695.IsMinL1Interpolator`. -/
@[simp, grind =]
theorem isMinL1Interpolator_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) :
    IsMinL1Interpolator X y β ↔ IsMinNormInterpolator 1 X y β := by
  rfl

/-- Predicate stating that $\beta \in \mathbb{R}^m$ is a minimum-$\ell_2$-norm linear interpolator
$\hat{\beta}^{\mathrm{min}\text{-}\ell_2}$ of $(X, y)$. -/
@[nolint defsWithUnderscore]
def IsMinL2Interpolator {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : Prop :=
  IsMinNormInterpolator 2 X y β

/-- Characterization of `Papers.arxiv_2205_12695.IsMinL2Interpolator`. -/
@[simp, grind =]
theorem isMinL2Interpolator_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) :
    IsMinL2Interpolator X y β ↔ IsMinNormInterpolator 2 X y β := by
  rfl

/-- Existence of a minimum-$\ell_q$-norm linear interpolator whenever $y$ lies in the column space
of $X$. -/
theorem exists_isMinNormInterpolator_of_mem_range (q : ℝ≥0∞) [Fact (1 ≤ q)] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ} (hy : y ∈ LinearMap.range X.mulVecLin) :
    ∃ β : Fin m → ℝ, IsMinNormInterpolator q X y β := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hy
  change X *ᵥ β₀ = y at hβ₀
  let e : WithLp q (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv q ℝ (Fin m → ℝ)
  have hfin : FiniteDimensional ℝ (WithLp q (Fin m → ℝ)) := e.symm.finiteDimensional
  have hprop : ProperSpace (WithLp q (Fin m → ℝ)) := FiniteDimensional.proper ℝ _
  let R : ℝ := ‖WithLp.toLp q β₀‖
  let K : Set (Fin m → ℝ) := e '' Metric.closedBall (0 : WithLp q (Fin m → ℝ)) R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : WithLp q (Fin m → ℝ)) R).image
      e.toLinearMap.continuous_of_finiteDimensional
  let S : Set (Fin m → ℝ) := { β : Fin m → ℝ | X *ᵥ β = y }
  have hS : IsClosed S :=
    isClosed_singleton.preimage X.mulVecLin.continuous_of_finiteDimensional
  have hKS : IsCompact (K ∩ S) := hK.inter_right hS
  have hβ₀_mem : β₀ ∈ K ∩ S :=
    ⟨⟨WithLp.toLp q β₀, mem_closedBall_zero_iff.mpr le_rfl, rfl⟩, hβ₀⟩
  have hf_cont : Continuous (fun β : Fin m → ℝ ↦ ‖WithLp.toLp q β‖) :=
    continuous_norm.comp e.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨βStar, hβStar_mem, hβStar_min⟩ :=
    hKS.exists_isMinOn ⟨β₀, hβ₀_mem⟩ hf_cont.continuousOn
  refine ⟨βStar, (isMinNormInterpolator_iff q X y βStar).mpr ⟨hβStar_mem.2, fun β' hβ' ↦ ?_⟩⟩
  rcases le_or_gt ‖WithLp.toLp q β'‖ R with hle | hgt
  · exact hβStar_min ⟨⟨WithLp.toLp q β', mem_closedBall_zero_iff.mpr hle, rfl⟩, hβ'⟩
  · exact le_trans (hβStar_min hβ₀_mem) hgt.le

/-- Existence of a minimum-$\ell_q$-norm linear interpolator for every response vector $y$ when
$X \in \mathbb{R}^{n \times m}$ has full row rank $\mathrm{rank}(X) = n$. -/
theorem exists_isMinNormInterpolator_of_rank_eq (q : ℝ≥0∞) [Fact (1 ≤ q)] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X.rank = n) (y : Fin n → ℝ) :
    ∃ β : Fin m → ℝ, IsMinNormInterpolator q X y β := by
  have hrange : LinearMap.range X.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hX, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact exists_isMinNormInterpolator_of_mem_range q (hrange ▸ Submodule.mem_top)

/-- Existence of a minimum-$\ell_1$-norm linear interpolator when $\mathrm{rank}(X) = n$. -/
theorem exists_isMinL1Interpolator_of_rank_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X.rank = n) (y : Fin n → ℝ) :
    ∃ β : Fin m → ℝ, IsMinL1Interpolator X y β := by
  simpa only [isMinL1Interpolator_iff] using exists_isMinNormInterpolator_of_rank_eq 1 hX y

/-- Uniqueness of the minimum-$\ell_2$-norm linear interpolator by convexity of $\{X\beta = y\}$
and the parallelogram law. -/
theorem unique_isMinNormInterpolator_l2 {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {β₁ β₂ : Fin m → ℝ} (h₁ : IsMinNormInterpolator 2 X y β₁)
    (h₂ : IsMinNormInterpolator 2 X y β₂) :
    β₁ = β₂ := by
  let u₁ : WithLp 2 (Fin m → ℝ) := WithLp.toLp 2 β₁
  let u₂ : WithLp 2 (Fin m → ℝ) := WithLp.toLp 2 β₂
  have hnorm_eq : ‖u₁‖ = ‖u₂‖ :=
    le_antisymm (h₁.norm_le h₂.mulVec_eq) (h₂.norm_le h₁.mulVec_eq)
  let mid : Fin m → ℝ := (1 / 2 : ℝ) • (β₁ + β₂)
  have hmid : X *ᵥ mid = y := by
    dsimp [mid]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, h₁.mulVec_eq, h₂.mulVec_eq, ← two_smul ℝ y,
      smul_smul]
    norm_num
  have hle : ‖u₁‖ ≤ ‖WithLp.toLp 2 mid‖ := h₁.norm_le hmid
  have hmid_eq : WithLp.toLp 2 mid = (1 / 2 : ℝ) • (u₁ + u₂) := rfl
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle
  have h2le : 2 * ‖u₁‖ ≤ ‖u₁ + u₂‖ := by linarith
  have hsq_le : 4 * (‖u₁‖ * ‖u₁‖) ≤ ‖u₁ + u₂‖ * ‖u₁ + u₂‖ := by
    calc
      4 * (‖u₁‖ * ‖u₁‖) = (2 * ‖u₁‖) * (2 * ‖u₁‖) := by ring
      _ ≤ ‖u₁ + u₂‖ * ‖u₁ + u₂‖ := mul_self_le_mul_self (by positivity) h2le
  have hpara := parallelogram_law_with_norm ℝ u₁ u₂
  rw [← hnorm_eq] at hpara
  have hdiff_sq : ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ 0 := by linarith
  have hdiff_zero : ‖u₁ - u₂‖ = 0 :=
    mul_self_eq_zero.mp (le_antisymm hdiff_sq (mul_self_nonneg _))
  exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero))

/-- Existence and uniqueness of $\hat{\beta}^{\mathrm{min}\text{-}\ell_2}$ when
$\mathrm{rank}(X) = n$. -/
theorem existsUnique_isMinL2Interpolator_of_rank_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X.rank = n) (y : Fin n → ℝ) :
    ∃! β : Fin m → ℝ, IsMinL2Interpolator X y β := by
  obtain ⟨β, hβ⟩ := exists_isMinNormInterpolator_of_rank_eq 2 hX y
  exact ⟨β, (isMinL2Interpolator_iff X y β).mpr hβ, fun β' hβ' ↦
    unique_isMinNormInterpolator_l2 ((isMinL2Interpolator_iff X y β').mp hβ') hβ⟩

/-- When $X \in \mathbb{R}^{n \times m}$ has full row rank $\mathrm{rank}(X) = n$, the row Gram
matrix $X X^\top \in \mathbb{R}^{n \times n}$ has invertible determinant. -/
theorem isUnit_det_mul_transpose_of_rank_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X.rank = n) :
    IsUnit (X * Xᵀ).det := by
  have hrange : LinearMap.range X.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hX, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hinj : Function.Injective (X * Xᵀ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    change (X * Xᵀ) *ᵥ u = 0 at hu
    have hXTu : Xᵀ *ᵥ u = 0 := by
      have hdot0 : dotProduct (Xᵀ *ᵥ u) (Xᵀ *ᵥ u) = 0 := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hu,
          zero_dotProduct]
      rw [dotProduct] at hdot0
      have hsq : ∑ j : Fin m, (Xᵀ *ᵥ u) j ^ 2 = 0 := by
        simpa only [sq] using hdot0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsq
      ext j
      exact sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j))
    have hu_self : dotProduct u u = 0 := by
      have hmem : u ∈ LinearMap.range X.mulVecLin := hrange ▸ Submodule.mem_top
      obtain ⟨β, hβ⟩ := hmem
      change X *ᵥ β = u at hβ
      calc
        dotProduct u u = dotProduct u (X *ᵥ β) := by rw [hβ]
        _ = dotProduct (Xᵀ *ᵥ u) β := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hXTu, zero_dotProduct]
    rw [dotProduct] at hu_self
    have hsq : ∑ i : Fin n, u i ^ 2 = 0 := by simpa only [sq] using hu_self
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsq
    ext i
    exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
  have hbij : Function.Bijective (X * Xᵀ).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj |> fun hsurj ↦ ⟨hinj, hsurj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective (X * Xᵀ).mulVecLin hbij
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
  have hmul : (X * Xᵀ) * B = 1 := by
    ext i j
    have hcol : (X * Xᵀ) *ᵥ (fun k ↦ B k j) = Pi.single j 1 :=
      e.apply_symm_apply (Pi.single j 1)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, B]
      using congrFun hcol i
  exact IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- Closed-form Moore–Penrose characterization of the minimum-$\ell_2$-norm linear interpolator:
when $\mathrm{rank}(X) = n$, $\beta$ satisfies `IsMinL2Interpolator X y β` if and only if
$\beta = X^\top (X X^\top)^{-1} y$. -/
theorem isMinL2Interpolator_iff_eq_closedForm {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X.rank = n) (y : Fin n → ℝ) (β : Fin m → ℝ) :
    IsMinL2Interpolator X y β ↔ β = Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ y) := by
  have hdet := isUnit_det_mul_transpose_of_rank_eq hX
  let βHat : Fin m → ℝ := Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ y)
  have hHat_eq : X *ᵥ βHat = y := by
    dsimp [βHat]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (X * Xᵀ) hdet,
      Matrix.one_mulVec]
  have hHat_min : IsMinNormInterpolator 2 X y βHat := by
    refine (isMinNormInterpolator_iff 2 X y βHat).mpr ⟨hHat_eq, fun β' hβ' ↦ ?_⟩
    let d : Fin m → ℝ := β' - βHat
    have hXd : X *ᵥ d = 0 := by
      dsimp [d]
      rw [Matrix.mulVec_sub, hβ', hHat_eq, sub_self]
    have hdot : dotProduct βHat d = 0 := by
      dsimp [βHat]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hXd,
        zero_dotProduct]
    have hinner : inner ℝ (WithLp.toLp 2 βHat) (WithLp.toLp 2 d) = 0 := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial]
      have hcomm : (∑ j : Fin m, d j * βHat j) = dotProduct βHat d := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, hdot]
    have hsum : WithLp.toLp 2 β' = WithLp.toLp 2 βHat + WithLp.toLp 2 d := by
      ext j
      simp [d]
    have hpyth : ‖WithLp.toLp 2 β'‖ ^ 2 =
        ‖WithLp.toLp 2 βHat‖ ^ 2 + ‖WithLp.toLp 2 d‖ ^ 2 := by
      rw [hsum]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
    have hsq : ‖WithLp.toLp 2 βHat‖ ^ 2 ≤ ‖WithLp.toLp 2 β'‖ ^ 2 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 d‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  rw [isMinL2Interpolator_iff]
  exact ⟨fun h ↦ unique_isMinNormInterpolator_l2 h hHat_min, fun h ↦ h ▸ hHat_min⟩

/-- For any design matrix $X \in \mathbb{R}^{n \times m}$ ($n \ge 1$) and regularization parameter
$\delta > 0$, the regularized Gram matrix $X X^\top + n \delta I_n \in \mathbb{R}^{n \times n}$ has
invertible determinant. -/
theorem isUnit_det_mul_transpose_add_smul_one {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (X * Xᵀ + ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hn_pos : (0 : ℝ) < (n : ℝ) * δ := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    positivity
  let M : Matrix (Fin n) (Fin n) ℝ :=
    X * Xᵀ + ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    change M *ᵥ u = 0 at hu
    have hdot0 : dotProduct u (M *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
    have hgram : dotProduct u ((X * Xᵀ) *ᵥ u) = dotProduct (Xᵀ *ᵥ u) (Xᵀ *ᵥ u) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec]
    have hquad : dotProduct (Xᵀ *ᵥ u) (Xᵀ *ᵥ u) + ((n : ℝ) * δ) * dotProduct u u = 0 := by
      have hexp : dotProduct u (M *ᵥ u) =
          dotProduct (Xᵀ *ᵥ u) (Xᵀ *ᵥ u) + ((n : ℝ) * δ) * dotProduct u u := by
        dsimp [M]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, hgram]
      linarith
    have hnonneg1 : 0 ≤ dotProduct (Xᵀ *ᵥ u) (Xᵀ *ᵥ u) := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hnonneg2 : 0 ≤ dotProduct u u := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hu_self : dotProduct u u = 0 := by nlinarith
    rw [dotProduct] at hu_self
    have hsq : ∑ i : Fin n, u i ^ 2 = 0 := by simpa only [sq] using hu_self
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsq
    ext i
    exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
  have hbij : Function.Bijective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj |> fun hsurj ↦ ⟨hinj, hsurj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.mulVecLin hbij
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
  have hmul : M * B = 1 := by
    ext i j
    have hcol : M *ᵥ (fun k ↦ B k j) = Pi.single j 1 :=
      e.apply_symm_apply (Pi.single j 1)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, B]
      using congrFun hcol i
  exact IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- Closed-form Ridge regression predictor
$\hat{\beta}^{\mathrm{ridge}}(\delta) = X^\top (X X^\top + n \delta I_n)^{-1} y$. -/
@[nolint defsWithUnderscore]
def ridgeMinimizer {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ) :
    Fin m → ℝ :=
  Xᵀ *ᵥ ((X * Xᵀ + ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y)

/-- Definitional unfolding of `Papers.arxiv_2205_12695.ridgeMinimizer`. -/
lemma ridgeMinimizer_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ) :
    ridgeMinimizer X y δ =
      Xᵀ *ᵥ ((X * Xᵀ + ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y) := by
  rfl

/-- Closed-form characterization of the Ridge regression minimizer: for $n \ge 1$ and $\delta > 0$,
$\beta \in \mathbb{R}^m$ globally minimizes $R^{\mathrm{ridge}}(\cdot; \delta)$ if and only if
$\beta = \hat{\beta}^{\mathrm{ridge}}(\delta) = X^\top (X X^\top + n \delta I_n)^{-1} y$. -/
theorem isMinOn_ridgeRisk_iff_eq_closedForm {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) (β : Fin m → ℝ) :
    IsMinOn (ridgeRisk X y δ) Set.univ β ↔ β = ridgeMinimizer X y δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdet := isUnit_det_mul_transpose_add_smul_one X hδ
  let M : Matrix (Fin n) (Fin n) ℝ :=
    X * Xᵀ + ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let u : Fin n → ℝ := M⁻¹ *ᵥ y
  let βHat : Fin m → ℝ := ridgeMinimizer X y δ
  have hMu : M *ᵥ u = y := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hres : y - X *ᵥ βHat = ((n : ℝ) * δ) • u := by
    have hMu_exp : X *ᵥ βHat + ((n : ℝ) * δ) • u = y := by
      calc
        X *ᵥ βHat + ((n : ℝ) * δ) • u =
            (X * Xᵀ) *ᵥ u + (((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u := by
          dsimp [βHat, ridgeMinimizer, u, M]
          rw [Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = M *ᵥ u := by
          dsimp [M]
          rw [Matrix.add_mulVec]
        _ = y := hMu
    exact sub_eq_of_eq_add' hMu_exp.symm
  have hgrad : Xᵀ *ᵥ (y - X *ᵥ βHat) = ((n : ℝ) * δ) • βHat := by
    rw [hres, Matrix.mulVec_smul]
    rfl
  have hdiff : ∀ β' : Fin m → ℝ,
      ridgeRisk X y δ β' - ridgeRisk X y δ βHat =
        (∑ i : Fin n, ((X *ᵥ (β' - βHat)) i) ^ 2) / (n : ℝ) +
          δ * ∑ j : Fin m, ((β' - βHat) j) ^ 2 := by
    intro β'
    let h : Fin m → ℝ := β' - βHat
    have hβ'_eq : β' = βHat + h := by
      ext j
      simp [h]
    have hres_split : y - X *ᵥ β' = (y - X *ᵥ βHat) - X *ᵥ h := by
      rw [hβ'_eq, Matrix.mulVec_add, sub_sub]
    have hsum_res :
        (∑ i : Fin n, |y i - (X *ᵥ β') i| ^ 2) =
          (∑ i : Fin n, |y i - (X *ᵥ βHat) i| ^ 2) -
            2 * dotProduct (y - X *ᵥ βHat) (X *ᵥ h) +
            ∑ i : Fin n, ((X *ᵥ h) i) ^ 2 := by
      simp_rw [sq_abs]
      calc
        (∑ i : Fin n, (y i - (X *ᵥ β') i) ^ 2) =
            ∑ i : Fin n, ((y i - (X *ᵥ βHat) i) ^ 2 -
              2 * (y i - (X *ᵥ βHat) i) * (X *ᵥ h) i + ((X *ᵥ h) i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : y i - (X *ᵥ β') i = (y i - (X *ᵥ βHat) i) - (X *ᵥ h) i :=
            congrFun hres_split i
          rw [hi]
          ring
        _ = (∑ i : Fin n, (y i - (X *ᵥ βHat) i) ^ 2) -
              (∑ i : Fin n, 2 * (y i - (X *ᵥ βHat) i) * (X *ᵥ h) i) +
              (∑ i : Fin n, ((X *ᵥ h) i) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, (y i - (X *ᵥ βHat) i) ^ 2) -
              2 * dotProduct (y - X *ᵥ βHat) (X *ᵥ h) +
              ∑ i : Fin n, ((X *ᵥ h) i) ^ 2 := by
          have hlin : (∑ i : Fin n, 2 * (y i - (X *ᵥ βHat) i) * (X *ᵥ h) i) =
              2 * dotProduct (y - X *ᵥ βHat) (X *ᵥ h) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Pi.sub_apply]
            ring
          rw [hlin]
    have hsum_pen :
        ‖WithLp.toLp 2 β'‖ ^ 2 =
          ‖WithLp.toLp 2 βHat‖ ^ 2 + 2 * dotProduct βHat h + ∑ j : Fin m, (h j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m ↦ ℝ),
        PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m ↦ ℝ)]
      simp only [Real.norm_eq_abs, sq_abs]
      calc
        (∑ j : Fin m, (β' j) ^ 2) =
            ∑ j : Fin m, ((βHat j) ^ 2 + 2 * βHat j * h j + (h j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : β' j = βHat j + h j := congrFun hβ'_eq j
          rw [hj]
          ring
        _ = (∑ j : Fin m, (βHat j) ^ 2) +
              (∑ j : Fin m, 2 * βHat j * h j) +
              (∑ j : Fin m, (h j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ j : Fin m, (βHat j) ^ 2) + 2 * dotProduct βHat h + ∑ j : Fin m, (h j) ^ 2 := by
          have hlin : (∑ j : Fin m, 2 * βHat j * h j) = 2 * dotProduct βHat h := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hlin]
    have hcross : dotProduct (y - X *ᵥ βHat) (X *ᵥ h) = ((n : ℝ) * δ) * dotProduct βHat h := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hgrad, smul_dotProduct,
        smul_eq_mul]
    rw [ridgeRisk_def, ridgeRisk_def, hsum_res, hsum_pen, hcross]
    change _ = (∑ i : Fin n, ((X *ᵥ h) i) ^ 2) / (n : ℝ) + δ * ∑ j : Fin m, (h j) ^ 2
    field_simp
    ring
  constructor
  · intro hmin
    have hle : ridgeRisk X y δ β ≤ ridgeRisk X y δ βHat := hmin (Set.mem_univ βHat)
    have hdiff_le : ridgeRisk X y δ β - ridgeRisk X y δ βHat ≤ 0 := sub_nonpos.mpr hle
    have hterm1_nonneg : 0 ≤ (∑ i : Fin n, ((X *ᵥ (β - βHat)) i) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hn_pos.le
    have hterm2_nonneg : 0 ≤ ∑ j : Fin m, ((β - βHat) j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [hdiff β] at hdiff_le
    have hsum_zero : ∑ j : Fin m, ((β - βHat) j) ^ 2 = 0 := by nlinarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsum_zero
    ext j
    have hj : β j - βHat j = 0 := sq_eq_zero_iff.mp (hsum_zero j (Finset.mem_univ j))
    exact sub_eq_zero.mp hj
  · intro hβ β' _
    have hterm1_nonneg : 0 ≤ (∑ i : Fin n, ((X *ᵥ (β' - βHat)) i) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hn_pos.le
    have hterm2_nonneg : 0 ≤ ∑ j : Fin m, ((β' - βHat) j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hdiff_nonneg : 0 ≤ ridgeRisk X y δ β' - ridgeRisk X y δ βHat := by
      rw [hdiff β']
      nlinarith
    rw [hβ]
    exact sub_nonneg.mp hdiff_nonneg

/-- Convergence of the Ridge regression predictor to the minimum-$\ell_2$-norm interpolator as
$\delta \to 0$ when $\mathrm{rank}(X) = n$:
$\hat{\beta}^{\mathrm{ridge}}(\delta) \to \hat{\beta}^{\mathrm{min}\text{-}\ell_2}$ as
$\delta \to 0$. -/
theorem tendsto_ridgeMinimizer_nhds_zero {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X.rank = n) (y : Fin n → ℝ)
    {βStar : Fin m → ℝ} (hStar : IsMinL2Interpolator X y βStar) :
    Filter.Tendsto (fun δ : ℝ ↦ ridgeMinimizer X y δ) (nhds 0) (nhds βStar) := by
  have hStar_eq : βStar = Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ y) :=
    (isMinL2Interpolator_iff_eq_closedForm hX y βStar).mp hStar
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun δ ↦ X * Xᵀ + ((n : ℝ) * δ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA0 : A 0 = X * Xᵀ := by simp [A]
  have hA_cont : Continuous A :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have hdet0 : (A 0).det ≠ 0 := by
    rw [hA0]
    exact (isUnit_det_mul_transpose_of_rank_eq hX).ne_zero
  have hinv_det_contAt : ContinuousAt (fun δ : ℝ ↦ ((A δ).det)⁻¹) 0 :=
    hA_cont.matrix_det.continuousAt.inv₀ hdet0
  have hadj_cont : Continuous (fun δ : ℝ ↦ (A δ).adjugate) := hA_cont.matrix_adjugate
  have hAinv_eq : (fun δ : ℝ ↦ (A δ)⁻¹) = (fun δ : ℝ ↦ ((A δ).det)⁻¹ • (A δ).adjugate) := by
    ext δ
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hAinv_contAt : ContinuousAt (fun δ : ℝ ↦ (A δ)⁻¹) 0 := by
    rw [hAinv_eq]
    exact hinv_det_contAt.smul hadj_cont.continuousAt
  have hmulVec_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Xᵀ *ᵥ (M *ᵥ y)) := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    fun_prop
  have hcontAt : ContinuousAt (fun δ : ℝ ↦ ridgeMinimizer X y δ) 0 :=
    hmulVec_cont.continuousAt.comp hAinv_contAt
  have hval0 : ridgeMinimizer X y 0 = βStar := by
    rw [ridgeMinimizer_def, hStar_eq]
    change Xᵀ *ᵥ ((A 0)⁻¹ *ᵥ y) = Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ y)
    rw [hA0]
  rw [← hval0]
  exact hcontAt.tendsto

/-- One-sided convergence $\hat{\beta}^{\mathrm{ridge}}(\delta) \to
\hat{\beta}^{\mathrm{min}\text{-}\ell_2}$ as $\delta \to 0^+$ when $\mathrm{rank}(X) = n$. -/
theorem tendsto_ridgeMinimizer_nhdsWithin_zero {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X.rank = n) (y : Fin n → ℝ)
    {βStar : Fin m → ℝ} (hStar : IsMinL2Interpolator X y βStar) :
    Filter.Tendsto (fun δ : ℝ ↦ ridgeMinimizer X y δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds βStar) :=
  (tendsto_ridgeMinimizer_nhds_zero hX y hStar).mono_left nhdsWithin_le_nhds

/-- Along the affine subspace $\{X\beta = y\}$ ($n \ge 1$), the empirical $\ell_p$-adversarial
risk reduces to $\delta^2 \|\beta\|_q^2$. -/
theorem empiricalAdvRisk_eq_sq_of_mulVec_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin m) ℝ}
    {y : Fin n → ℝ} {β : Fin m → ℝ} (hxy : X *ᵥ β = y) {δ : ℝ} (hδ : 0 ≤ δ) :
    ProbabilityTheory.empiricalAdvRisk p X y δ β = δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [dualFormulationAdversarialRisk hpq X y hδ β]
  have hterm : ∀ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2 =
      δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2 := fun i ↦ by
    rw [hxy, sub_self, abs_zero, zero_add, mul_pow]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end MinNormInterpolators

/-! ### 2. Entrywise Minimum Magnitude, Component Functions, and Subdifferentials -/

section ComponentsAndSubdifferential

/-- Smallest nonzero entry in magnitude of $X \in \mathbb{R}^{n \times m}$, defined as
$\min \{|X_{i,j}| : X_{i,j} \ne 0\}$ when $X \ne 0$ and $0$ otherwise. -/
@[nolint defsWithUnderscore]
def gammaMin {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  if h : (Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0).Nonempty then
    (Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0).inf' h
      fun p : Fin n × Fin m ↦ |X p.1 p.2|
  else 0

/-- Definitional unfolding of `Papers.arxiv_2205_12695.gammaMin`. -/
lemma gammaMin_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    gammaMin X =
      if h : (Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0).Nonempty then
        (Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0).inf' h
          fun p : Fin n × Fin m ↦ |X p.1 p.2|
      else 0 := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2205_12695.gammaMin`. -/
theorem gammaMin_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ gammaMin X := by
  rw [gammaMin_def]
  split_ifs with hs
  · exact Finset.le_inf' hs _ fun p _ ↦ abs_nonneg _
  · exact le_rfl

/-- Strict positivity of `Papers.arxiv_2205_12695.gammaMin` for any nonzero matrix. -/
theorem gammaMin_pos_of_ne_zero {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ≠ 0) :
    0 < gammaMin X := by
  have hex : ∃ p : Fin n × Fin m, X p.1 p.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext i j
    exact h (i, j)
  obtain ⟨p₀, hp₀⟩ := hex
  have hs : (Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0).Nonempty :=
    ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
  rw [gammaMin_def, dite_eq_left hs, Finset.lt_inf'_iff]
  intro p hp
  exact abs_pos.mpr (Finset.mem_filter.mp hp).2

/-- Upper bound on `Papers.arxiv_2205_12695.gammaMin` by the magnitude of any nonzero entry. -/
theorem gammaMin_le_abs_of_ne_zero {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {i : Fin n} {j : Fin m} (hij : X i j ≠ 0) :
    gammaMin X ≤ |X i j| := by
  have hp : (i, j) ∈ Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
  have hs : (Finset.univ.filter fun p : Fin n × Fin m ↦ X p.1 p.2 ≠ 0).Nonempty := ⟨(i, j), hp⟩
  rw [gammaMin_def, dite_eq_left hs]
  exact Finset.inf'_le (fun p : Fin n × Fin m ↦ |X p.1 p.2|) hp

/-- Sample dual component function $g_i(\beta) = |y_i - x_i^\top \beta| + \delta \|\beta\|_q$. -/
@[nolint defsWithUnderscore]
def advComponentLp (q : ℝ≥0∞) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) (β : Fin m → ℝ) : ℝ :=
  |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖

/-- Definitional unfolding of `Papers.arxiv_2205_12695.advComponentLp`. -/
lemma advComponentLp_def (q : ℝ≥0∞) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) (β : Fin m → ℝ) :
    advComponentLp q X y δ i β = |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖ := by
  rfl

/-- Sample $\ell_2$ dual component function
$f_i(\beta) = |y_i - x_i^\top \beta| + \delta \|\beta\|_2$. -/
@[nolint defsWithUnderscore]
def advComponentL2 {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ)
    (i : Fin n) (β : Fin m → ℝ) : ℝ :=
  advComponentLp 2 X y δ i β

/-- Definitional unfolding of `Papers.arxiv_2205_12695.advComponentL2`. -/
lemma advComponentL2_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ)
    (i : Fin n) (β : Fin m → ℝ) :
    advComponentL2 X y δ i β = |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp 2 β‖ := by
  rfl

/-- Representation of `ProbabilityTheory.empiricalAdvRisk` as the sample average of squared
component functions $g_i(\beta)^2$. -/
theorem empiricalAdvRisk_eq_sum_advComponentLp_sq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk p X y δ β =
      (∑ i : Fin n, advComponentLp q X y δ i β ^ 2) / (n : ℝ) := by
  rw [dualFormulationAdversarialRisk hpq X y hδ β]
  refine congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [advComponentLp_def]

/-- Standard Euclidean dot-product bilinear pairing on $\mathbb{R}^m$ for subdifferential
calculations via `TauCeti.subdifferential`. -/
@[nolint defsWithUnderscore]
def dotPairing (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ dotProduct u v
      map_add' := fun v₁ v₂ ↦ dotProduct_add u v₁ v₂
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ add_dotProduct u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v ↦ by simp [smul_dotProduct]

@[simp, grind =]
lemma dotPairing_apply {m : ℕ} (u v : Fin m → ℝ) :
    dotPairing m u v = dotProduct u v := by
  rfl

/-- Subdifferential optimality condition: for any real-valued function $h : \mathbb{R}^m \to
\mathbb{R}$, $0 \in \partial h(\beta_0)$ under `TauCeti.subdifferential` if and only if $\beta_0$
is a global minimizer of $h$. -/
theorem zero_mem_subdifferential_iff_isMinOn {m : ℕ} (h : (Fin m → ℝ) → ℝ) (β₀ : Fin m → ℝ) :
    (0 : Fin m → ℝ) ∈ TauCeti.subdifferential (dotPairing m) (fun x ↦ (h x : EReal)) β₀ ↔
      IsMinOn h Set.univ β₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff, isMinOn_iff]
  simp [dotPairing_apply]

end ComponentsAndSubdifferential

end Papers.arxiv_2205_12695

end
