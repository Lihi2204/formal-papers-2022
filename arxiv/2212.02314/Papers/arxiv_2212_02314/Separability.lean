module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.HelstromGame

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Separability of Optimal Gibbs Attacker Strategies

Formalization of the repaired characterization of product-state and convex-mixture separability
for the attacker's optimal Gibbs distortion state in Section 3 of Yinan Hu and Quanyan Zhu,
*Finitely Repeated Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`), proved under
standard Lean axioms.

## Main declarations

- `optimalAttackerAlt_eq_piKronecker_of_multiKroneckerSum`: if `log ρ₁^{⊗ n} - β⁻¹ • P` splits as
  a multi-site Kronecker sum `Matrix.multiKroneckerSum U` plus an identity shift `c • 1`, then
  `optimalAttackerAlt n β ρ₁ P` factors as a tensor product `Matrix.piKronecker α` of positive
  definite single-site density matrices.
- `gibbsDensity_eq_piKronecker_iff`, `optimalAttackerAlt_eq_piKronecker_iff`: exact necessary and
  sufficient Kronecker-sum characterization of tensor-product factorization.
- `IsConvexProductSeparable`, `isConvexProductSeparable_gibbsDensity_diagonal`,
  `isConvexProductSeparable_gibbsDensity_unitary_diagonal`: Gibbs states diagonal in any
  orthonormal product eigenbasis are convex combinations of product density matrices (Werner
  separability), even when they do not factor as a single tensor product.

## Source correspondence

- Section 3, Lemma 1 and Eqs. (15)–(16) (`MAIN_IFAC_draft.tex`, lines 391–412): Lemma 1 and its
  repaired product-state and convex-mixture characterizations.

## Formalization Notes

- Lemma 1 (`MAIN_IFAC_draft.tex`, lines 391–412) asserts that if `ρ₁^{⊗ n} - β_n⁻¹ Π₁^{n*}` has
  product-state eigenvectors, then `ρ₁^{(n)*}` factors as a
  single tensor product `α_{(1)} ⊗ ⋯ ⊗ α_{(n)}`. Under a product eigenbasis, `ρ₁^{(n)*}` is in
  general a classical convex mixture of product states (`IsConvexProductSeparable`) rather than a
  single tensor product, and factors as `⨂ α_i` if and only if the log-Hamiltonian is an additive
  Kronecker sum up to scalar shift (`optimalAttackerAlt_eq_piKronecker_iff`). Compiling
  counterexamples are proved in `Errata.lean` and documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder Kronecker

namespace Papers.arxiv_2212_02314

/-! ### Exact Tensor-Product Factorization of Gibbs States via Kronecker Sums -/

section KroneckerSumFactorization

private lemma piKronecker_real_smul {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ}
    (f : Fin n → ℝ) (A : ∀ _ : Fin n, Matrix m m 𝕜) :
    Matrix.piKronecker (fun i ↦ f i • A i) = (∏ i : Fin n, f i) • Matrix.piKronecker A := by
  ext σ τ
  simp only [Matrix.piKronecker_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul, Finset.prod_mul_distrib, RCLike.ofReal_prod]

private lemma exp_real_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix n n 𝕜)) = Real.exp c • (1 : Matrix n n 𝕜) := by
  have h1 : (c • (1 : Matrix n n 𝕜)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)
  have hc : c • (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ c) (1 : Matrix n n 𝕜) := by
    rw [cfc_const c (1 : Matrix n n 𝕜) Matrix.isHermitian_one.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [← h1.cfc_exp, hc, ← cfc_comp Real.exp (fun _ : ℝ ↦ c) (1 : Matrix n n 𝕜)]
  change cfc (fun _ : ℝ ↦ Real.exp c) (1 : Matrix n n 𝕜) = Real.exp c • 1
  rw [cfc_const (Real.exp c) (1 : Matrix n n 𝕜) Matrix.isHermitian_one.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- If the exponent `cfc Real.log (tensorState n ρ₁) - β⁻¹ • P` decomposes as a multi-site
Kronecker sum `Matrix.multiKroneckerSum U` plus a real scalar multiple of the identity `c • 1`,
then `optimalAttackerAlt n β ρ₁ P` factors as `Matrix.piKronecker α` for positive definite
single-site density matrices `α i`. -/
theorem optimalAttackerAlt_eq_piKronecker_of_multiKroneckerSum [Nonempty m]
    (n : ℕ) (β : ℝ) (ρ₁ : Matrix m m 𝕜) (P : Matrix (Fin n → m) (Fin n → m) 𝕜)
    (U : Fin n → Matrix m m 𝕜) (hU : ∀ i, (U i).IsHermitian) (c : ℝ)
    (hsplit : cfc Real.log (tensorState n ρ₁) - β⁻¹ • P =
      Matrix.multiKroneckerSum U + c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜)) :
    ∃ α : Fin n → Matrix m m 𝕜,
      (∀ i, (α i).IsDensityMatrix ∧ (α i).PosDef) ∧
      optimalAttackerAlt n β ρ₁ P = Matrix.piKronecker α := by
  let α : Fin n → Matrix m m 𝕜 := fun i ↦ Matrix.gibbsDensity (-(U i)) 1
  refine ⟨α, fun i ↦ ⟨(hU i).neg.isDensityMatrix_gibbsDensity 1,
    (hU i).neg.posDef_gibbsDensity 1⟩, ?_⟩
  rw [optimalAttackerAlt_eq_exp_div, hsplit]
  have hcomm : Commute (Matrix.multiKroneckerSum U)
      (c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜)) :=
    (Commute.one_right _).smul_right c
  have hexp : NormedSpace.exp (Matrix.multiKroneckerSum U +
        c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜)) =
      Real.exp c • Matrix.piKronecker (fun i ↦ NormedSpace.exp (U i)) := by
    rw [Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_multiKroneckerSum,
      exp_real_smul_one, mul_smul_comm, mul_one]
  have htr : RCLike.re (NormedSpace.exp (Matrix.multiKroneckerSum U +
        c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜))).trace =
      Real.exp c * ∏ i : Fin n, RCLike.re (NormedSpace.exp (U i)).trace := by
    rw [hexp, Matrix.trace_smul, Matrix.trace_piKronecker, RCLike.real_smul_eq_coe_mul]
    have hprod : (∏ i : Fin n, (NormedSpace.exp (U i)).trace) =
        ((∏ i : Fin n, RCLike.re (NormedSpace.exp (U i)).trace : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (hU i).trace_exp_eq_ofReal_re
    rw [hprod, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [htr, hexp, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ (Real.exp_ne_zero c), one_mul]
  have hα_eq :
      α = fun i ↦ (RCLike.re (NormedSpace.exp (U i)).trace)⁻¹ • NormedSpace.exp (U i) := by
    funext i
    dsimp only [α]
    rw [Matrix.gibbsDensity_def, inv_one, one_smul, neg_neg]
  rw [hα_eq, piKronecker_real_smul, Finset.prod_inv_distrib]

/-- For any Hermitian Hamiltonian `H`, the Gibbs density `Matrix.gibbsDensity H 1` equals a tensor
product `Matrix.piKronecker α` of positive definite single-site density matrices `α i` if and only
if `-H` decomposes as `Matrix.multiKroneckerSum U + c • 1` for Hermitian site operators `U i` and a
real scalar `c`. -/
theorem gibbsDensity_eq_piKronecker_iff [Nonempty m]
    (n : ℕ) {H : Matrix (Fin n → m) (Fin n → m) 𝕜} (hH : H.IsHermitian) :
    (∃ α : Fin n → Matrix m m 𝕜,
      (∀ i, (α i).IsDensityMatrix ∧ (α i).PosDef) ∧
      Matrix.gibbsDensity H 1 = Matrix.piKronecker α) ↔
      ∃ (U : Fin n → Matrix m m 𝕜) (c : ℝ),
        (∀ i, (U i).IsHermitian) ∧
        -H = Matrix.multiKroneckerSum U + c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜) := by
  constructor
  · rintro ⟨α, hα, heq⟩
    have hlog := hH.cfc_log_gibbsDensity 1
    rw [heq, Matrix.PosDef.cfc_log_piKronecker (fun i ↦ (hα i).2),
      inv_one, one_smul] at hlog
    refine ⟨fun i ↦ cfc Real.log (α i),
      Real.log (RCLike.re (NormedSpace.exp (-H)).trace),
      fun i ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _), ?_⟩
    rw [hlog]
    abel
  · rintro ⟨U, c, hU, hsplit⟩
    let α : Fin n → Matrix m m 𝕜 := fun i ↦ Matrix.gibbsDensity (-(U i)) 1
    refine ⟨α, fun i ↦ ⟨(hU i).neg.isDensityMatrix_gibbsDensity 1,
      (hU i).neg.posDef_gibbsDensity 1⟩, ?_⟩
    have hcomm : Commute (Matrix.multiKroneckerSum U)
        (c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜)) :=
      (Commute.one_right _).smul_right c
    have hexp : NormedSpace.exp (-H) =
        Real.exp c • Matrix.piKronecker (fun i ↦ NormedSpace.exp (U i)) := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_multiKroneckerSum,
        exp_real_smul_one, mul_smul_comm, mul_one]
    have htr : RCLike.re (NormedSpace.exp (-H)).trace =
        Real.exp c * ∏ i : Fin n, RCLike.re (NormedSpace.exp (U i)).trace := by
      rw [hexp, Matrix.trace_smul, Matrix.trace_piKronecker, RCLike.real_smul_eq_coe_mul]
      have hprod : (∏ i : Fin n, (NormedSpace.exp (U i)).trace) =
          ((∏ i : Fin n, RCLike.re (NormedSpace.exp (U i)).trace : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_prod]
        exact Finset.prod_congr rfl fun i _ ↦ (hU i).trace_exp_eq_ofReal_re
      rw [hprod, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    rw [Matrix.gibbsDensity_def, inv_one, one_smul, htr, hexp, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ (Real.exp_ne_zero c), one_mul]
    have hα_eq :
        α = fun i ↦ (RCLike.re (NormedSpace.exp (U i)).trace)⁻¹ • NormedSpace.exp (U i) := by
      funext i
      dsimp only [α]
      rw [Matrix.gibbsDensity_def, inv_one, one_smul, neg_neg]
    rw [hα_eq, piKronecker_real_smul, Finset.prod_inv_distrib]

/-- Exact Kronecker-sum characterization of when `optimalAttackerAlt n β ρ₁ P` factors as a tensor
product `Matrix.piKronecker α` of single-site density matrices `α i` (note that since
`optimalAttackerAlt n β ρ₁ P` is positive definite, any tensor-product factors `α i` of density
matrices are automatically positive definite). -/
theorem optimalAttackerAlt_eq_piKronecker_iff [Nonempty m]
    (n : ℕ) (β : ℝ) (ρ₁ : Matrix m m 𝕜)
    {P : Matrix (Fin n → m) (Fin n → m) 𝕜} (hP : P.IsHermitian) :
    (∃ α : Fin n → Matrix m m 𝕜,
      (∀ i, (α i).IsDensityMatrix) ∧
      optimalAttackerAlt n β ρ₁ P = Matrix.piKronecker α) ↔
      ∃ (U : Fin n → Matrix m m 𝕜) (c : ℝ),
        (∀ i, (U i).IsHermitian) ∧
        cfc Real.log (tensorState n ρ₁) - β⁻¹ • P =
          Matrix.multiKroneckerSum U + c • (1 : Matrix (Fin n → m) (Fin n → m) 𝕜) := by
  set H : Matrix (Fin n → m) (Fin n → m) 𝕜 := β⁻¹ • P - cfc Real.log (tensorState n ρ₁)
  have hH : H.IsHermitian :=
    (hP.smul (IsSelfAdjoint.all β⁻¹)).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hneg : -H = cfc Real.log (tensorState n ρ₁) - β⁻¹ • P := neg_sub _ _
  rw [← hneg, optimalAttackerAlt_def, ← gibbsDensity_eq_piKronecker_iff n hH]
  constructor
  · rintro ⟨α, hα_dens, heq⟩
    refine ⟨α, fun i ↦ ⟨hα_dens i, ?_⟩, heq⟩
    have hpd : (Matrix.piKronecker α).PosDef := by
      rw [← heq]
      exact hH.posDef_gibbsDensity 1
    have hmarg : (Matrix.marginal i (Matrix.piKronecker α)).PosDef := hpd.marginal
    rwa [Matrix.marginal_piKronecker_of_trace_one α fun j _ ↦ (hα_dens j).trace] at hmarg
  · rintro ⟨α, hα, heq⟩
    exact ⟨α, fun i ↦ (hα i).1, heq⟩

end KroneckerSumFactorization

/-! ### Convex-Mixture Product Separability for Diagonal Multi-Copy Gibbs States -/

section ConvexProductSeparable

universe u
variable {𝕜 : Type*} {m : Type u} [RCLike 𝕜] [Fintype m]

/-- An $n$-site matrix `σ` is convex-product separable (Werner separability) if it is a finite
convex combination of tensor products `Matrix.piKronecker (α k)` of single-site density matrices. -/
def IsConvexProductSeparable (n : ℕ) (σ : Matrix (Fin n → m) (Fin n → m) 𝕜) : Prop :=
  ∃ (κ : Type u) (_ : Fintype κ) (w : κ → ℝ) (α : κ → Fin n → Matrix m m 𝕜),
    (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
    (∀ k i, (α k i).IsDensityMatrix) ∧
    σ = ∑ k, w k • Matrix.piKronecker (α k)

/-- Definitional unfolding of `IsConvexProductSeparable`. -/
theorem isConvexProductSeparable_def (n : ℕ) (σ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    IsConvexProductSeparable n σ =
      (∃ (κ : Type u) (_ : Fintype κ) (w : κ → ℝ) (α : κ → Fin n → Matrix m m 𝕜),
        (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        (∀ k i, (α k i).IsDensityMatrix) ∧
        σ = ∑ k, w k • Matrix.piKronecker (α k)) := by rfl

variable [DecidableEq m]

/-- Every diagonal $n$-site Gibbs state `Matrix.gibbsDensity (Matrix.diagonal d) 1` (corresponding
to a Hamiltonian diagonal in the computational product basis) is convex-product separable. -/
theorem isConvexProductSeparable_gibbsDensity_diagonal [Nonempty m] (n : ℕ)
    (d : (Fin n → m) → ℝ) :
    IsConvexProductSeparable n
      (Matrix.gibbsDensity (Matrix.diagonal fun ω ↦ (d ω : 𝕜)) 1) := by
  let H : Matrix (Fin n → m) (Fin n → m) 𝕜 := Matrix.diagonal fun ω ↦ (d ω : 𝕜)
  let Z : ℝ := ∑ ω : Fin n → m, Real.exp (-d ω)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun ω _ ↦ Real.exp_pos (-d ω)) Finset.univ_nonempty
  have hexp_diag : NormedSpace.exp (-H) =
      Matrix.diagonal fun ω ↦ (Real.exp (-d ω) : 𝕜) := by
    have hneg_eq : -H = Matrix.diagonal (fun ω ↦ ((-d ω : ℝ) : 𝕜)) := by
      ext σ τ
      by_cases h : σ = τ <;> simp [H, h]
    rw [hneg_eq, Matrix.exp_diagonal]
    exact congrArg Matrix.diagonal
      (funext fun ω ↦ by rw [Pi.exp_def]; exact RCLike.exp_ofReal (-d ω))
  have htr : RCLike.re (NormedSpace.exp (-H)).trace = Z := by
    rw [hexp_diag, Matrix.trace_diagonal, map_sum]
    simp [Z]
  refine ⟨Fin n → m, inferInstance, fun ω ↦ Z⁻¹ * Real.exp (-d ω),
    fun ω i ↦ Matrix.single (ω i) (ω i) (1 : 𝕜),
    fun ω ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hZ_pos.ne'
  · intro ω i
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, by simp⟩
    let E : Matrix m m 𝕜 := Matrix.single (ω i) (ω i) (1 : 𝕜)
    have hE_sq : Eᴴ * E = E := by
      ext a b
      simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases ha : a = ω i <;> by_cases hb : b = ω i
      · subst ha hb; simp
      · subst ha; simp [Ne.symm hb]
      · subst hb; simp [Ne.symm ha]
      · simp [Ne.symm ha]
    change E.PosSemidef
    rw [← hE_sq]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  · rw [Matrix.gibbsDensity_def, inv_one, one_smul, htr, hexp_diag]
    ext σ τ
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.sum_apply,
      Matrix.piKronecker_apply, Matrix.single_apply, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_mul]
    have hprod (ω : Fin n → m) :
        (∏ i : Fin n, (if ω i = σ i ∧ ω i = τ i then (1 : 𝕜) else 0)) =
          if ω = σ ∧ ω = τ then 1 else 0 := by
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have hex : ∃ i : Fin n, ¬(ω i = σ i ∧ ω i = τ i) := by
          by_contra hall
          push Not at hall
          exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hprod]
    by_cases hστ : σ = τ
    · subst hστ
      rw [Finset.sum_eq_single σ (fun ω _ hω ↦ by simp [hω])
        (fun h ↦ absurd (Finset.mem_univ σ) h)]
      simp
    · have hzero : ∀ ω : Fin n → m,
          (Z⁻¹ : 𝕜) * (Real.exp (-d ω) : 𝕜) * (if ω = σ ∧ ω = τ then 1 else 0) = 0 := by
        intro ω
        split_ifs with h
        · exact False.elim (hστ (h.1.symm.trans h.2))
        · ring
      simp [hστ, hzero]

/-- Frame-invariant product-eigenbasis Werner separability: for any local orthonormal bases
`U : Fin n → Matrix.unitaryGroup m 𝕜` and real eigenvalue profile `d : (Fin n → m) → ℝ`, the
Gibbs state of `(⨂ i, U i) * Matrix.diagonal d * (⨂ i, U i)ᴴ` is convex-product separable. -/
theorem isConvexProductSeparable_gibbsDensity_unitary_diagonal [Nonempty m] (n : ℕ)
    (U : Fin n → Matrix.unitaryGroup m 𝕜) (d : (Fin n → m) → ℝ) :
    let Un : Matrix (Fin n → m) (Fin n → m) 𝕜 := Matrix.piKronecker fun i ↦ (U i).1
    IsConvexProductSeparable n
      (Matrix.gibbsDensity (Un * Matrix.diagonal (fun ω ↦ (d ω : 𝕜)) * Unᴴ) 1) := by
  intro Un
  have hU_mul_star (i : Fin n) : (U i).1 * (U i).1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (U i)
  have hU_star_mul (i : Fin n) : (U i).1ᴴ * (U i).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (U i)
  have hUn_mul_star : Un * Unᴴ = 1 := by
    dsimp only [Un]
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : Fin n ↦ (U i).1 * (U i).1ᴴ) = fun _ ↦ 1 from funext hU_mul_star,
      Matrix.piKronecker_one]
  have hUn_star_mul : Unᴴ * Un = 1 := by
    dsimp only [Un]
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : Fin n ↦ (U i).1ᴴ * (U i).1) = fun _ ↦ 1 from funext hU_star_mul,
      Matrix.piKronecker_one]
  set D : Matrix (Fin n → m) (Fin n → m) 𝕜 := Matrix.diagonal fun ω ↦ (d ω : 𝕜)
  have hD : D.IsHermitian := by
    ext σ τ; by_cases h : σ = τ <;> simp [D, h, Ne.symm]
  have hnegD : (-D).IsHermitian := hD.neg
  have hnegConj : (-(Un * D * Unᴴ)).IsHermitian := by
    have hconj : (Un * D * Unᴴ).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hD.eq, Matrix.mul_assoc]
    exact hconj.neg
  have hneg_eq : -(Un * D * Unᴴ) = Un * (-D) * Unᴴ := by simp
  have hinter : (Un * (-D) * Unᴴ) * Un = Un * (-D) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUn_star_mul, Matrix.mul_one]
  have hexp_conj : NormedSpace.exp (-(Un * D * Unᴴ)) = Un * NormedSpace.exp (-D) * Unᴴ := by
    rw [← hnegConj.cfc_exp, ← hnegD.cfc_exp, hneg_eq]
    have hB : (Un * (-D) * Unᴴ).IsHermitian := hneg_eq ▸ hnegConj
    calc cfc Real.exp (Un * (-D) * Unᴴ)
        = cfc Real.exp (Un * (-D) * Unᴴ) * (Un * Unᴴ) := by rw [hUn_mul_star, Matrix.mul_one]
      _ = (cfc Real.exp (Un * (-D) * Unᴴ) * Un) * Unᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Un * cfc Real.exp (-D) * Unᴴ := by rw [hB.cfc_mul_eq_mul_cfc hnegD hinter Real.exp]
  have htr_conj : (NormedSpace.exp (-(Un * D * Unᴴ))).trace = (NormedSpace.exp (-D)).trace := by
    rw [hexp_conj, Matrix.trace_mul_cycle, hUn_star_mul, one_mul]
  have hgibbs_conj : Matrix.gibbsDensity (Un * D * Unᴴ) 1 = Un * Matrix.gibbsDensity D 1 * Unᴴ := by
    rw [Matrix.gibbsDensity_def, Matrix.gibbsDensity_def, inv_one, one_smul, one_smul,
      htr_conj, hexp_conj, ← smul_mul_assoc, ← mul_smul_comm]
  obtain ⟨κ, hκ, w, α, hw0, hw1, hα_dens, hD_gibbs⟩ :=
    isConvexProductSeparable_gibbsDensity_diagonal (𝕜 := 𝕜) n d
  refine ⟨κ, hκ, w, fun k i ↦ (U i).1 * α k i * (U i).1ᴴ, hw0, hw1, fun k i ↦ ?_, ?_⟩
  · refine Matrix.isDensityMatrix_iff.mpr
      ⟨by simpa [Matrix.mul_assoc] using (hα_dens k i).posSemidef.mul_mul_conjTranspose_same _, ?_⟩
    rw [Matrix.trace_mul_cycle, hU_star_mul i, one_mul, (hα_dens k i).trace]
  · rw [hgibbs_conj, hD_gibbs, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    dsimp only [Un]
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]

end ConvexProductSeparable

end Papers.arxiv_2212_02314
