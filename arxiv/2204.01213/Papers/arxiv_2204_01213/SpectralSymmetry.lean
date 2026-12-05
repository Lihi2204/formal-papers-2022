module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Hagemeyer, "Learning Linear
   Symmetries in Data Using Moment Matching", arXiv:2204.01213 (v1),
   https://arxiv.org/abs/2204.01213. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2204_01213.Defs

import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spectral Symmetry Identification: Involutions, Elementary Abelian Groups, and Moment Tests

This module formalizes Sections 4.1 and 4.2 of Colin Hagemeyer, *Learning Linear Symmetries in
Data Using Moment Matching* (`arXiv:2204.01213v1`), proving under standard Lean axioms:

- **Proposition 3** (`prop_involution_of_distinct_eigenvalues`): Every normal finite-order linear
  symmetry `A` of a distribution whose covariance operator `Sigma` has distinct eigenvalues is an
  involution (`A ^ 2 = 1`), and acts by `±1` on each eigenvector of `Sigma`.
- **Corollary 1** (`coro_finiteSymmetryGroup_iso_zmod2`): Every finite group acting faithfully by
  normal finite-order linear symmetries of such a distribution is isomorphic to `(ZMod 2) ^ n`.
- **Proposition 4** (`prop_orthogonal_decomp_sign_diag`, `prop_orthogonal_decomp_standard_coords`):
  In the eigenbasis `V` of `Sigma`, `A` has a diagonal matrix `D` with entries in `{1, -1}` (so
  `M = V * D * Vᵀ` in standard orthonormal coordinates).
- **Proposition 5** (`prop_unfixed_mean_coord_zero`): If `A v_k = -v_k`, the `k`-th eigenbasis
  coordinate of the distribution mean vanishes.
- **Proposition 6** (`prop_unfixed_proj_median_zero`): If `A v_k = -v_k`, the one-dimensional
  projection `x ↦ ⟪v_k, x⟫` is symmetric about `0`, has equal strict-half-line probabilities, and
  has `0` as a median.
- **Proposition 7** (`prop_unfixed_proj_skewness_zero`): If `A v_k = -v_k`, the skewness,
  nonparametric skewness around `0`, and distance skewness around `0` of `x ↦ ⟪v_k, x⟫` all
  vanish.
- **Definition (Section 4.3)** (`IsUnfixedVector`): Eigenvectors of `Sigma` negated by some group
  element.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2204_01213

section SpectralInvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 3 (eigenvector sign action)** (`arXiv:2204.01213v1`, Section 4.1, line 388):
If `A` is a normal finite-order linear symmetry of `μ` and the centered covariance operator
`Sigma` has distinct eigenvalues, then every orthonormal eigenvector `b i` of `Sigma` satisfies
`A (b i) = b i` or `A (b i) = -b i`. -/
theorem eigenvector_pm_one_of_distinct_eigenvalues {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (hdist : Function.Injective ((centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl))
    (i : Fin (Module.finrank ℝ E)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    A (b i) = b i ∨ A (b i) = -b i := by
  intro b
  let ev := (centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl
  let Sigma := (centeredCovarianceOperator μ).toLinearMap
  have hcomm : Commute A Sigma := hA.covOp_commute hμ
  have hSigma_bi : Sigma (b i) = (ev i : ℝ) • b i :=
    (centeredCovarianceOperator_isSymmetric μ).apply_eigenvectorBasis rfl i
  have hSigma_Abi : Sigma (A (b i)) = (ev i : ℝ) • A (b i) := by
    calc
      Sigma (A (b i)) = A (Sigma (b i)) := (LinearMap.congr_fun hcomm.eq (b i)).symm
      _ = A ((ev i : ℝ) • b i) := by rw [hSigma_bi]
      _ = (ev i : ℝ) • A (b i) := map_smul A _ _
  have horth_coord : ∀ j : Fin (Module.finrank ℝ E), j ≠ i → ⟪A (b i), b j⟫ = 0 := by
    intro j hji
    have h1 : ⟪Sigma (A (b i)), b j⟫ = (ev i : ℝ) * ⟪A (b i), b j⟫ := by
      rw [hSigma_Abi, real_inner_smul_left]
    have h2 : ⟪Sigma (A (b i)), b j⟫ = (ev j : ℝ) * ⟪A (b i), b j⟫ := by
      have hSigma_bj : Sigma (b j) = (ev j : ℝ) • b j := by
        exact (centeredCovarianceOperator_isSymmetric μ).apply_eigenvectorBasis rfl j
      calc
        ⟪Sigma (A (b i)), b j⟫ = ⟪A (b i), Sigma (b j)⟫ :=
          centeredCovarianceOperator_isSymmetric μ (A (b i)) (b j)
        _ = ⟪A (b i), (ev j : ℝ) • b j⟫ := by rw [hSigma_bj]
        _ = (ev j : ℝ) * ⟪A (b i), b j⟫ := real_inner_smul_right _ _ _
    have hdiff : ((ev i : ℝ) - (ev j : ℝ)) * ⟪A (b i), b j⟫ = 0 := by linarith
    have hev_ne : (ev i : ℝ) ≠ (ev j : ℝ) := by
      exact_mod_cast fun h => hji (hdist h).symm
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hev_ne)
  have hAbi_eq : A (b i) = ⟪A (b i), b i⟫ • b i := by
    calc
      A (b i) = ∑ j, b.repr (A (b i)) j • b j := (b.sum_repr (A (b i))).symm
      _ = b.repr (A (b i)) i • b i := by
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)
        rw [b.repr_apply_apply, real_inner_comm, horth_coord j hji, zero_smul]
      _ = ⟪A (b i), b i⟫ • b i := by
        rw [b.repr_apply_apply, real_inner_comm]
  set c : ℝ := ⟪A (b i), b i⟫
  have hnorm_sq : c ^ 2 = 1 := by
    have h1 : ⟪A (b i), A (b i)⟫ = ⟪b i, b i⟫ := hA.isOrthogonal (b i) (b i)
    rw [hAbi_eq, real_inner_smul_left, real_inner_smul_right] at h1
    have hbi1 : ⟪b i, b i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    rw [hbi1] at h1
    linarith [sq c]
  rcases sq_eq_one_iff.mp hnorm_sq with hc | hc
  · left
    rw [hAbi_eq, hc, one_smul]
  · right
    rw [hAbi_eq, hc, neg_one_smul]

/-- **Proposition 3** (`arXiv:2204.01213v1`, Section 4.1, line 388): Under Assumption 1 (`A` is
a normal finite-order linear symmetry of `μ`), if the centered covariance operator `Sigma` has
distinct eigenvalues, then `A` is an involution (`A ^ 2 = 1`). -/
theorem prop_involution_of_distinct_eigenvalues {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (hdist : Function.Injective ((centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl)) :
    A ^ 2 = 1 := by
  let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
  apply b.toBasis.ext
  intro i
  rw [b.coe_toBasis, sq, mul_apply_eq_comp]
  change A (A (b i)) = b i
  rcases eigenvector_pm_one_of_distinct_eigenvalues hμ hA hdist i with hpos | hneg
  · rw [hpos, hpos]
  · rw [hneg, map_neg, hneg, neg_neg]

/-- **Corollary 1** (`arXiv:2204.01213v1`, Section 4.1, line 396): Under the hypotheses of
Proposition 3, any finite group `G` acting faithfully by normal finite-order linear symmetries
of `μ` is isomorphic to `(ZMod 2) ^ n` for some `n : ℕ`. -/
theorem coro_finiteSymmetryGroup_iso_zmod2 {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {G : Type*} [Group G] [Finite G]
    (ρ : G →* (E →ₗ[ℝ] E)) (hρ_inj : Function.Injective ρ)
    (hρ_sym : ∀ g : G, IsNormalFiniteOrderSymmetry μ (ρ g))
    (hdist : Function.Injective ((centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl)) :
    ∃ (n : ℕ), Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
  have hg2 : ∀ g : G, g ^ 2 = 1 := by
    intro g
    apply hρ_inj
    rw [map_pow, map_one]
    exact prop_involution_of_distinct_eigenvalues hμ (hρ_sym g) hdist
  have hcomm : ∀ a b : G, a * b = b * a := by
    intro a b
    have h1 : (a * b) * (a * b) = 1 := by simpa [sq] using hg2 (a * b)
    have ha : a * a = 1 := by simpa [sq] using hg2 a
    have hb : b * b = 1 := by simpa [sq] using hg2 b
    have h2 : (a * b) * (b * a) = 1 := by
      calc
        (a * b) * (b * a) = a * (b * b) * a := by group
        _ = a * 1 * a := by rw [hb]
        _ = a * a := by rw [mul_one]
        _ = 1 := ha
    exact mul_left_cancel (h1.trans h2.symm)
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have hx2 : ∀ x : Additive G, (2 : ℕ) • x = 0 := by
    intro x
    change Additive.ofMul (Additive.toMul x ^ 2) = Additive.ofMul 1
    rw [hg2 (Additive.toMul x)]
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule hx2
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite (Additive G) := ‹Finite G›
  let n := Module.finrank (ZMod 2) (Additive G)
  let b := Module.finBasis (ZMod 2) (Additive G)
  refine ⟨n, ⟨?_⟩⟩
  exact
    { toFun := fun g => Multiplicative.ofAdd (b.equivFun (Additive.ofMul g))
      invFun := fun f => Additive.toMul (b.equivFun.symm (Multiplicative.toAdd f))
      left_inv := fun g => congrArg Additive.toMul (b.equivFun.symm_apply_apply (Additive.ofMul g))
      right_inv := fun f =>
        congrArg Multiplicative.ofAdd (b.equivFun.apply_symm_apply (Multiplicative.toAdd f))
      map_mul' := fun a b' => by
        change Multiplicative.ofAdd (b.equivFun (Additive.ofMul (a * b'))) =
          Multiplicative.ofAdd (b.equivFun (Additive.ofMul a)) *
            Multiplicative.ofAdd (b.equivFun (Additive.ofMul b'))
        rw [ofMul_mul, map_add, ofAdd_add] }

/-- **Proposition 4 (eigenbasis diagonal form)** (`arXiv:2204.01213v1`, Section 4.1, line 412):
Under Assumptions 1 and 2, in the orthonormal eigenbasis `b` of the centered covariance operator,
the matrix of `A` is diagonal with entries in `{1, -1}`. -/
theorem prop_orthogonal_decomp_sign_diag {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (hdist : Function.Injective ((centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    ∃ d : Fin (Module.finrank ℝ E) → ℝ,
      (∀ i, d i = 1 ∨ d i = -1) ∧
      LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal d := by
  intro b
  refine ⟨fun i => ⟪A (b i), b i⟫, ?_, ?_⟩
  · intro i
    dsimp only
    rcases eigenvector_pm_one_of_distinct_eigenvalues hμ hA hdist i with hpos | hneg
    · left
      rw [hpos, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · right
      rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  · ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    change (b.repr (A (b j))) i = Matrix.diagonal (fun k => ⟪A (b k), b k⟫) i j
    rw [b.repr_apply_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, real_inner_comm]
    · rw [Matrix.diagonal_apply_ne _ hij]
      rcases eigenvector_pm_one_of_distinct_eigenvalues hμ hA hdist j with hpos | hneg
      · change ⟪b i, A (b j)⟫ = 0
        rw [hpos, b.orthonormal.2 hij]
      · change ⟪b i, A (b j)⟫ = 0
        rw [hneg, inner_neg_right, b.orthonormal.2 hij, neg_zero]

/-- **Proposition 4 (standard coordinates `M = V * D * Vᵀ`)** (`arXiv:2204.01213v1`, Section 4.1,
line 412): For any orthonormal basis `e` of `E`, letting `V` be the orthogonal matrix of covariance
eigenvectors (`V i j = ⟪e i, b j⟫`), the matrix `M` of `A` in `e` satisfies `M = V * D * Vᵀ`
with `D = Matrix.diagonal d` and `d i ∈ {1, -1}`. -/
theorem prop_orthogonal_decomp_standard_coords {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (hdist : Function.Injective ((centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl))
    (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    let V : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun i j => ⟪e i, b j⟫
    ∃ d : Fin (Module.finrank ℝ E) → ℝ,
      (∀ i, d i = 1 ∨ d i = -1) ∧
      LinearMap.toMatrix e.toBasis e.toBasis A = V * Matrix.diagonal d * Vᵀ := by
  intro b V
  obtain ⟨d, hd_sign, hd_diag⟩ := prop_orthogonal_decomp_sign_diag hμ hA hdist
  change LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal d at hd_diag
  refine ⟨d, hd_sign, ?_⟩
  have hV_eq : V = LinearMap.toMatrix b.toBasis e.toBasis LinearMap.id := by
    ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, LinearMap.id_apply]
    change ⟪e i, b j⟫ = (e.repr (b j)) i
    rw [e.repr_apply_apply]
  have hVt_eq : Vᵀ = LinearMap.toMatrix e.toBasis b.toBasis LinearMap.id := by
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      LinearMap.id_apply]
    change ⟪e j, b i⟫ = (b.repr (e j)) i
    rw [b.repr_apply_apply, real_inner_comm]
  rw [hVt_eq, hV_eq, ← hd_diag,
    ← LinearMap.toMatrix_comp b.toBasis b.toBasis e.toBasis LinearMap.id A,
    ← LinearMap.toMatrix_comp e.toBasis b.toBasis e.toBasis (LinearMap.id.comp A) LinearMap.id]
  simp

end SpectralInvolution

section SymmetricDimensions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 5** (`arXiv:2204.01213v1`, Section 4.2, line 427): Under the hypotheses of
Proposition 4, if `μ` has finite first moment and `A (b k) = -b k` for an eigenbasis vector
`b k`, then the `k`-th eigenbasis coordinate `⟪distMean μ, b k⟫` of the distribution mean is `0`. -/
theorem prop_unfixed_mean_coord_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (k : Fin (Module.finrank ℝ E))
    (hneg : A ((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k) =
      -((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    ⟪distMean μ, b k⟫ = 0 := by
  intro b
  have hmean : A (distMean μ) = distMean μ :=
    prop_linearSymmetry_mean_fixed hint hA.isSymmetry
  have horth : ⟪A (distMean μ), A (b k)⟫ = ⟪distMean μ, b k⟫ :=
    hA.isOrthogonal (distMean μ) (b k)
  rw [hmean, hneg, inner_neg_right] at horth
  linarith

/-- Eigenbasis coordinate reformulation of **Proposition 5** (`arXiv:2204.01213v1`, Section 4.2,
line 427): `b.repr (distMean μ) k = 0` whenever `A (b k) = -b k`. -/
theorem prop_unfixed_mean_repr_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (k : Fin (Module.finrank ℝ E))
    (hneg : A ((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k) =
      -((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    b.repr (distMean μ) k = 0 := by
  intro b
  rw [b.repr_apply_apply, real_inner_comm]
  exact prop_unfixed_mean_coord_zero hint hA k hneg

/-- **Proposition 6** (`arXiv:2204.01213v1`, Section 4.2, line 439): If `A` is a normal
finite-order linear symmetry of `μ` and `A (b k) = -b k`, then the pushforward distribution
`ν := μ.map (fun x => ⟪b k, x⟫)` is symmetric about `0` (`ν.map Neg.neg = ν`), satisfies
`μ {x | ⟪b k, x⟫ < 0} = μ {x | ⟪b k, x⟫ > 0}`, and has `0` as a median (`1 / 2 ≤ ν (Set.Iic 0)`
and `1 / 2 ≤ ν (Set.Ici 0)`). -/
theorem prop_unfixed_proj_median_zero {μ : Measure E} [IsProbabilityMeasure μ]
    {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (k : Fin (Module.finrank ℝ E))
    (hneg : A ((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k) =
      -((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    let proj : E → ℝ := fun x => ⟪b k, x⟫
    let ν := μ.map proj
    ν.map Neg.neg = ν ∧
      μ {x | ⟪b k, x⟫ < 0} = μ {x | ⟪b k, x⟫ > 0} ∧
      (1 / 2 ≤ ν (Set.Iic 0) ∧ 1 / 2 ≤ ν (Set.Ici 0)) := by
  intro b proj ν
  have hproj_meas : Measurable proj := (continuous_const.inner continuous_id).measurable
  have hA_meas : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hproj_anti : ∀ x : E, proj (A x) = -proj x := by
    intro x
    have h1 : ⟪A (b k), A x⟫ = ⟪b k, x⟫ := hA.isOrthogonal (b k) x
    rw [hneg, inner_neg_left] at h1
    linarith
  have hsymm : ν.map Neg.neg = ν := by
    have hcomp : Neg.neg ∘ proj = proj ∘ A := by
      ext x
      exact (hproj_anti x).symm
    have hmp : MeasurePreserving A μ μ := (isLinearSymmetry_iff μ A).mp hA.isSymmetry
    calc
      ν.map Neg.neg = (μ.map proj).map Neg.neg := rfl
      _ = μ.map (Neg.neg ∘ proj) := Measure.map_map measurable_neg hproj_meas
      _ = μ.map (proj ∘ A) := by rw [hcomp]
      _ = (μ.map A).map proj := (Measure.map_map hproj_meas hA_meas).symm
      _ = μ.map proj := by rw [hmp.map_eq]
      _ = ν := rfl
  have hprob : μ {x | ⟪b k, x⟫ < 0} = μ {x | ⟪b k, x⟫ > 0} := by
    have hlt : μ {x | ⟪b k, x⟫ < 0} = ν (Set.Iio 0) :=
      (Measure.map_apply hproj_meas measurableSet_Iio).symm
    have hgt : μ {x | ⟪b k, x⟫ > 0} = ν (Set.Ioi 0) :=
      (Measure.map_apply hproj_meas measurableSet_Ioi).symm
    have hpre_neg : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by
      ext y
      simp
    calc
      μ {x | ⟪b k, x⟫ < 0} = ν (Set.Iio 0) := hlt
      _ = (ν.map Neg.neg) (Set.Iio 0) := by rw [hsymm]
      _ = ν (Neg.neg ⁻¹' Set.Iio 0) := Measure.map_apply measurable_neg measurableSet_Iio
      _ = ν (Set.Ioi 0) := by rw [hpre_neg]
      _ = μ {x | ⟪b k, x⟫ > 0} := hgt.symm
  have hici_eq : ν (Set.Ici 0) = ν (Set.Iic 0) := by
    have hpre_ic : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by
      ext y
      simp
    calc
      ν (Set.Ici 0) = ν (Neg.neg ⁻¹' Set.Iic 0) := by rw [hpre_ic]
      _ = (ν.map Neg.neg) (Set.Iic 0) :=
        (Measure.map_apply measurable_neg measurableSet_Iic).symm
      _ = ν (Set.Iic 0) := by rw [hsymm]
  have hhalf : 1 / 2 ≤ ν (Set.Iic 0) := by
    have huniv : (1 : ENNReal) ≤ ν (Set.Iic 0) + ν (Set.Ici 0) := by
      calc
        (1 : ENNReal) = ν Set.univ := measure_univ.symm
        _ = ν (Set.Iic 0 ∪ Set.Ici 0) := by rw [Set.Iic_union_Ici]
        _ ≤ ν (Set.Iic 0) + ν (Set.Ici 0) := measure_union_le _ _
    rw [hici_eq, ← two_mul] at huniv
    calc
      (1 : ENNReal) / 2 = 2⁻¹ * 1 := by rw [one_div, mul_one]
      _ ≤ 2⁻¹ * (2 * ν (Set.Iic 0)) := by gcongr
      _ = ν (Set.Iic 0) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨hsymm, hprob, hhalf, hici_eq ▸ hhalf⟩

/-- **Skewness** (`arXiv:2204.01213v1`, Section 4.2, line 450): Standardized third central moment
`𝔼[(X - 𝔼[X]) ^ 3] / Var(X) ^ (3 / 2)` of a real probability measure `ν`. -/
@[expose] noncomputable def skewness (ν : Measure ℝ) : ℝ :=
  (∫ x, (x - ∫ y, y ∂ν) ^ 3 ∂ν) / (Real.sqrt (Var[id; ν])) ^ 3

theorem skewness_def :
    skewness = fun ν : Measure ℝ =>
      (∫ x, (x - ∫ y, y ∂ν) ^ 3 ∂ν) / (Real.sqrt (Var[id; ν])) ^ 3 :=
  rfl

@[simp]
theorem skewness_apply (ν : Measure ℝ) :
    skewness ν = (∫ x, (x - ∫ y, y ∂ν) ^ 3 ∂ν) / (Real.sqrt (Var[id; ν])) ^ 3 :=
  rfl

/-- **Nonparametric skewness** (`arXiv:2204.01213v1`, Section 4.2, line 450):
`(𝔼[X] - m) / √Var(X)` of a real probability measure `ν` relative to location parameter `m`
(taken as the median `m = 0` in Proposition 7). -/
@[expose] noncomputable def nonparametricSkewness (ν : Measure ℝ) (m : ℝ) : ℝ :=
  ((∫ y, y ∂ν) - m) / Real.sqrt (Var[id; ν])

theorem nonparametricSkewness_def :
    nonparametricSkewness = fun (ν : Measure ℝ) (m : ℝ) =>
      ((∫ y, y ∂ν) - m) / Real.sqrt (Var[id; ν]) :=
  rfl

@[simp]
theorem nonparametricSkewness_apply (ν : Measure ℝ) (m : ℝ) :
    nonparametricSkewness ν m = ((∫ y, y ∂ν) - m) / Real.sqrt (Var[id; ν]) :=
  rfl

/-- **Distance skewness around `0`** (`arXiv:2204.01213v1`, Section 4.2, line 455):
`1 - 𝔼[|X - X'|] / 𝔼[|X + X'|]` for independent copies `X, X' ~ ν`. -/
@[expose] noncomputable def distanceSkewnessZero (ν : Measure ℝ) : ℝ :=
  1 - (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν)) / (∫ p : ℝ × ℝ, |p.1 + p.2| ∂(ν.prod ν))

theorem distanceSkewnessZero_def :
    distanceSkewnessZero = fun ν : Measure ℝ =>
      1 - (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν)) / (∫ p : ℝ × ℝ, |p.1 + p.2| ∂(ν.prod ν)) :=
  rfl

@[simp]
theorem distanceSkewnessZero_apply (ν : Measure ℝ) :
    distanceSkewnessZero ν =
      1 - (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν)) / (∫ p : ℝ × ℝ, |p.1 + p.2| ∂(ν.prod ν)) :=
  rfl

private lemma symmetric_real_measure_integral_id_eq_zero {ν : Measure ℝ}
    (hsym : ν.map Neg.neg = ν) :
    ∫ y, y ∂ν = 0 := by
  have h1 : ∫ y, y ∂ν = -(∫ y, y ∂ν) := by
    calc
      ∫ y, y ∂ν = ∫ y, y ∂(ν.map Neg.neg) := by rw [hsym]
      _ = ∫ y, -y ∂ν := integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
      _ = -(∫ y, y ∂ν) := integral_neg _
  linarith

private lemma symmetric_real_measure_integral_cube_eq_zero {ν : Measure ℝ}
    (hsym : ν.map Neg.neg = ν) :
    ∫ x, x ^ 3 ∂ν = 0 := by
  have h1 : ∫ x, x ^ 3 ∂ν = -(∫ x, x ^ 3 ∂ν) := by
    calc
      ∫ x, x ^ 3 ∂ν = ∫ x, x ^ 3 ∂(ν.map Neg.neg) := by rw [hsym]
      _ = ∫ x, (-x) ^ 3 ∂ν :=
        integral_map measurable_neg.aemeasurable (measurable_id.pow_const 3).aestronglyMeasurable
      _ = ∫ x, -(x ^ 3) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        ring
      _ = -(∫ x, x ^ 3 ∂ν) := integral_neg _
  linarith

private lemma symmetric_real_measure_prod_abs_sub_eq_add {ν : Measure ℝ} [SFinite ν]
    (hsym : ν.map Neg.neg = ν) :
    (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν)) = ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(ν.prod ν) := by
  let swapNeg : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  have hswap_meas : Measurable swapNeg := measurable_id.prodMap measurable_neg
  have hprod_sym : (ν.prod ν).map swapNeg = ν.prod ν := by
    rw [← Measure.map_prod_map (μa := ν) (μc := ν) measurable_id measurable_neg,
      Measure.map_id, hsym]
  have haestr : AEStronglyMeasurable (fun p : ℝ × ℝ => |p.1 - p.2|) ((ν.prod ν).map swapNeg) :=
    ((continuous_fst.sub continuous_snd).abs).aestronglyMeasurable
  calc
    (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν))
        = ∫ p : ℝ × ℝ, |p.1 - p.2| ∂((ν.prod ν).map swapNeg) := by rw [hprod_sym]
    _ = ∫ p : ℝ × ℝ, |p.1 - (-p.2)| ∂(ν.prod ν) :=
      integral_map hswap_meas.aemeasurable haestr
    _ = ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(ν.prod ν) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [sub_neg_eq_add]

private lemma symmetric_real_measure_prod_abs_add_ne_zero {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint : Integrable id ν) (hsym : ν.map Neg.neg = ν)
    (hvar : Var[id; ν] ≠ 0) :
    (∫ p : ℝ × ℝ, |p.1 + p.2| ∂(ν.prod ν)) ≠ 0 := by
  intro hzero
  have hfst : Integrable (fun p : ℝ × ℝ => p.1) (ν.prod ν) :=
    (measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp aestronglyMeasurable_id |>.mpr hint
  have hsnd : Integrable (fun p : ℝ × ℝ => p.2) (ν.prod ν) :=
    (measurePreserving_snd (μ := ν) (ν := ν)).integrable_comp aestronglyMeasurable_id |>.mpr hint
  have hint_abs : Integrable (fun p : ℝ × ℝ => |p.1 + p.2|) (ν.prod ν) := by
    simpa [Real.norm_eq_abs] using (hfst.add hsnd).norm
  have hae_abs : ∀ᵐ p ∂(ν.prod ν), |p.1 + p.2| = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun p => abs_nonneg _)
      hint_abs).mp hzero
  have hae_add : ∀ᵐ p ∂(ν.prod ν), p.1 + p.2 = 0 := by
    filter_upwards [hae_abs] with p hp using abs_eq_zero.mp hp
  have hae_fubini : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, x + y = 0 :=
    Measure.ae_ae_of_ae_prod (p := fun p : ℝ × ℝ => p.1 + p.2 = 0) hae_add
  obtain ⟨x₀, hx₀⟩ := hae_fubini.exists
  have hx₀_neg : ∀ᵐ y ∂ν, x₀ + (-y) = 0 := by
    have hset : MeasurableSet {y : ℝ | x₀ + y = 0} :=
      isClosed_eq (continuous_const.add continuous_id) continuous_const |>.measurableSet
    have h1 : ∀ᵐ y ∂(ν.map Neg.neg), x₀ + y = 0 := by rwa [hsym]
    exact (ae_map_iff measurable_neg.aemeasurable hset).mp h1
  have hae_zero : id =ᵐ[ν] (0 : ℝ → ℝ) := by
    filter_upwards [hx₀, hx₀_neg] with y hy1 hy2
    change y = 0
    linarith
  have hvar0 : Var[id; ν] = 0 := by
    rw [ProbabilityTheory.variance_congr hae_zero, ProbabilityTheory.variance_zero]
  exact hvar hvar0

/-- **Proposition 7** (`arXiv:2204.01213v1`, Section 4.2, line 454): Under the hypotheses of
Proposition 4, if `μ` has finite third moment (`MemLp id 3 μ`), `A (b k) = -b k`, and the
one-dimensional projection `ν := μ.map (fun x => ⟪b k, x⟫)` is non-degenerate (`Var[id; ν] ≠ 0`),
then the skewness, nonparametric skewness around `0`, and distance skewness around `0` of `ν` all
vanish. -/
theorem prop_unfixed_proj_skewness_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ3 : MemLp id 3 μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A)
    (k : Fin (Module.finrank ℝ E))
    (hneg : A ((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k) =
      -((centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k))
    (hvar : Var[id; μ.map (fun x =>
      ⟪(centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl k, x⟫)] ≠ 0) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    let ν := μ.map (fun x => ⟪b k, x⟫)
    skewness ν = 0 ∧ nonparametricSkewness ν 0 = 0 ∧ distanceSkewnessZero ν = 0 := by
  intro b ν
  let proj : E → ℝ := fun x => ⟪b k, x⟫
  have hproj_meas : Measurable proj := (continuous_const.inner continuous_id).measurable
  have hsymm : ν.map Neg.neg = ν := (prop_unfixed_proj_median_zero hA k hneg).1
  have hproj_memLp3 : MemLp proj 3 μ := by
    refine (hμ3.norm.const_mul ‖b k‖).mono' hproj_meas.aestronglyMeasurable ?_
    filter_upwards with x
    simpa [proj, Real.norm_eq_abs] using abs_real_inner_le_norm (b k) x
  have hν_memLp3 : MemLp id 3 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hproj_meas.aemeasurable).mpr hproj_memLp3
  have hν_int : Integrable id ν :=
    memLp_one_iff_integrable.mp (hν_memLp3.mono_exponent (by norm_num))
  have hmean0 : ∫ y, y ∂ν = 0 := symmetric_real_measure_integral_id_eq_zero hsymm
  have hcube0 : ∫ x, x ^ 3 ∂ν = 0 := symmetric_real_measure_integral_cube_eq_zero hsymm
  have hskew : skewness ν = 0 := by
    simp [skewness, hmean0, hcube0]
  have hnonparam : nonparametricSkewness ν 0 = 0 := by
    simp [nonparametricSkewness, hmean0]
  have hdist_skew : distanceSkewnessZero ν = 0 := by
    rw [distanceSkewnessZero_apply, symmetric_real_measure_prod_abs_sub_eq_add hsymm,
      div_self (symmetric_real_measure_prod_abs_add_ne_zero hν_int hsymm hvar), sub_self]
  exact ⟨hskew, hnonparam, hdist_skew⟩

/-- **Definition (Section 4.3)** (`arXiv:2204.01213v1`, line 461): Given a group `G` acting on
`E` and a probability distribution `μ`, a vector `v : E` is an *unfixed vector* if `v` is a
nonzero eigenvector of the centered covariance operator `centeredCovarianceOperator μ` and there
exists `g : G` such that `g • v = -v`. -/
def IsUnfixedVector (μ : Measure E) (G : Type*) [Group G] [MulAction G E] (v : E) : Prop :=
  v ≠ 0 ∧ (∃ lam : ℝ, (centeredCovarianceOperator μ) v = lam • v) ∧ ∃ g : G, g • v = -v

@[simp]
theorem isUnfixedVector_iff (μ : Measure E) (G : Type*) [Group G] [MulAction G E] (v : E) :
    IsUnfixedVector μ G v ↔
      v ≠ 0 ∧ (∃ lam : ℝ, (centeredCovarianceOperator μ) v = lam • v) ∧ ∃ g : G, g • v = -v :=
  Iff.rfl

/-- An orthonormal eigenbasis vector `b k` of `centeredCovarianceOperator μ` is an unfixed vector
for `G` if and only if there exists `g : G` with `g • b k = -b k`. -/
theorem isUnfixedVector_eigenvectorBasis_iff (μ : Measure E) (G : Type*) [Group G]
    [MulAction G E] (k : Fin (Module.finrank ℝ E)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    IsUnfixedVector μ G (b k) ↔ ∃ g : G, g • b k = -b k := by
  intro b
  refine ⟨fun h => h.2.2, fun hg => ⟨b.orthonormal.ne_zero k, ?_, hg⟩⟩
  refine ⟨((centeredCovarianceOperator_isSymmetric μ).eigenvalues rfl k : ℝ), ?_⟩
  exact (centeredCovarianceOperator_isSymmetric μ).apply_eigenvectorBasis rfl k

end SymmetricDimensions

end Papers.arxiv_2204_01213
