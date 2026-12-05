module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Generalized Hanson-Wright
   Inequality for Random Tensors", arXiv:2203.00659, https://arxiv.org/abs/2203.00659. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00659.Defs
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Analysis.Convex.Majorization
import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Ky Fan Norm Inequalities and Quadratic-Form Partition for Random Tensors

This module formalizes, under standard Lean axioms, the tensor Ky Fan `k`-norm inequalities and
the quadratic-form decomposition from Section 2.1 and Section 3.1 of *Generalized Hanson-Wright
Inequality for Random Tensors* (`arXiv:2203.00659v2`, `Gen_HW_E_Prod_v2.tex`), together with the
first probability inequality of Theorem `\ref{thm:GHW Inequality}`.

## Main declarations

* Basic `kyFanNorm` properties: `kyFanNorm_zero_right`, `kyFanNorm_nonneg`, `kyFanNorm_mono`,
  `kyFanNorm_zero`, `kyFanNorm_zeroTensor`, `kyFanNorm_neg`, `kyFanNorm_smul`,
  `kyFanNorm_real_smul`, `tensorSingularValues_identityTensor_le`, `kyFanNorm_one_le`,
  `kyFanNorm_identityTensor_le`, `kyFanNorm_sub_le`.
* Lemma `\ref{lma:Ky Fan k-norm inequality}`: `kyFan_weakMajorization_add`, `kyFanNorm_add_le`,
  `kyFanNorm_sum_le`.
* Lemma `\ref{lma:convexity inequality}`: `tensorSingularValues_pow_of_posSemidef`,
  `kyFanNorm_pow_add_le_of_posSemidef`, `kyFanNorm_pow_add_le_of_posDef`.
* Section 3.1 partition and tail reduction: `tensorQuadForm_eq_sum_diag_add_coupling`,
  `kyFanNorm_tensorPolyEval_le`, `prob_kyFanNorm_tensorPolyEval_ge_le`,
  `prob_kyFanNorm_tensorPolyEval_ge_le_filter`, `prob_kyFanNorm_pow_add_ge_le`,
  `prob_kyFanNorm_tensorPolyEval_ge_split_le_of_posSemidef`,
  `prob_kyFanNorm_tensorPolyEval_ge_split_le`.

* Spectral decomposition, functional calculus, and Ky Fan operator bounds: `tensorSpectralDecomp`,
  `tensorHermitianFunc`, `tensorHermitianFunc_loewner_mono`, `opNorm_toEuclideanLin_le_kyFanNorm`,
  `kyFanNorm_le_mul_opNorm`, `kyFanNorm_eq_zero_iff`, `kyFanNorm_mul_le`, `continuous_kyFanNorm`,
  `measurable_kyFanNorm`.

## Source correspondence

`Gen_HW_E_Prod_v2.tex` (`arXiv:2203.00659v2`):
* Eq. `\eqref{eq:Hermitian Eigen Decom}`: `tensorSpectralDecomp`.
* Eq. `\eqref{eq:Hermitian tensor func}` and Loewner monotonicity (lines 411–416):
  `tensorHermitianFunc`, `tensorHermitianFunc_loewner_mono`.
* Lemma `\ref{lma:Ky Fan k-norm inequality}` (`\eqref{eq1:lma:Ky Fan k-norm inequalitty}`,
  `\eqref{eq2:lma:Ky Fan k-norm inequalitty}`): `kyFan_weakMajorization_add`, `kyFanNorm_add_le`.
* Lemma `\ref{lma:convexity inequality}` (`\eqref{eq1:lma:convexity inequality}`):
  `kyFanNorm_pow_add_le_of_posDef` (and the sharper PSD version
  `kyFanNorm_pow_add_le_of_posSemidef`).
* Eq. `\eqref{eq:quadratic form diag sum and coupling sum}`:
  `tensorQuadForm_eq_sum_diag_add_coupling`.
* Eq. `\eqref{eq:func of Quad decomp1}`: `kyFanNorm_tensorPolyEval_le`.
* Eq. `\eqref{eq:tail prob decomp1}` and Footnote 1: `prob_kyFanNorm_tensorPolyEval_ge_le` and
  `prob_kyFanNorm_tensorPolyEval_ge_le_filter`.
* Eq. `\eqref{eq:tail prob decomp for each j}`: `prob_kyFanNorm_pow_add_ge_le`.
* First inequality of Theorem `\ref{thm:GHW Inequality}` (lines 214–216):
  `prob_kyFanNorm_tensorPolyEval_ge_split_le` and
  `prob_kyFanNorm_tensorPolyEval_ge_split_le_of_posSemidef`.
* Product Ky Fan bound in Eq. `\eqref{eq4:lma:coup part tail bound}` (line 889):
  `kyFanNorm_mul_le`.
-/

public section

namespace Papers.arxiv_2203_00659

open scoped Matrix ComplexOrder

section BasicKyFanNorm

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- The Ky Fan `0`-norm of any tensor vanishes. -/
@[simp]
theorem kyFanNorm_zero_right (A : EinsteinTensor I J ℂ) : kyFanNorm 0 A = 0 := by
  rw [kyFanNorm_def]
  exact LinearMap.kyFanSum_zero_right _

/-- The Ky Fan `k`-norm of a complex tensor is nonnegative. -/
theorem kyFanNorm_nonneg (k : ℕ) (A : EinsteinTensor I J ℂ) : 0 ≤ kyFanNorm k A := by
  rw [kyFanNorm_def]
  exact LinearMap.kyFanSum_nonneg _ _

/-- The Ky Fan `k`-norm is monotone in `k`. -/
theorem kyFanNorm_mono (A : EinsteinTensor I J ℂ) : Monotone (fun k ↦ kyFanNorm k A) := by
  intro k₁ k₂ hk
  dsimp only
  rw [kyFanNorm_def, kyFanNorm_def]
  exact LinearMap.kyFanSum_mono _ hk

/-- The Ky Fan `k`-norm of the zero matrix vanishes. -/
@[simp]
theorem kyFanNorm_zero (k : ℕ) : kyFanNorm k (0 : EinsteinTensor I J ℂ) = 0 := by
  rw [kyFanNorm_def, map_zero]
  exact LinearMap.kyFanSum_zero_left k

/-- The Ky Fan `k`-norm of `zeroTensor` vanishes. -/
@[simp]
theorem kyFanNorm_zeroTensor (k : ℕ) :
    kyFanNorm k (zeroTensor I J : EinsteinTensor I J ℂ) = 0 := by
  rw [zeroTensor_def, kyFanNorm_zero]

/-- Negation preserves the Ky Fan `k`-norm. -/
@[simp]
theorem kyFanNorm_neg (k : ℕ) (A : EinsteinTensor I J ℂ) : kyFanNorm k (-A) = kyFanNorm k A := by
  rw [kyFanNorm_def, kyFanNorm_def, map_neg]
  exact LinearMap.kyFanSum_neg _ k

/-- Complex scalar homogeneity of the Ky Fan `k`-norm. -/
@[simp]
theorem kyFanNorm_smul (k : ℕ) (c : ℂ) (A : EinsteinTensor I J ℂ) :
    kyFanNorm k (c • A) = ‖c‖ * kyFanNorm k A := by
  rw [kyFanNorm_def, kyFanNorm_def, map_smul]
  exact LinearMap.kyFanSum_smul c _ k

/-- Real scalar homogeneity of the Ky Fan `k`-norm. -/
@[simp]
theorem kyFanNorm_real_smul (k : ℕ) (r : ℝ) (A : EinsteinTensor I J ℂ) :
    kyFanNorm k (r • A) = |r| * kyFanNorm k A := by
  have hr : r • A = (r : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hr, kyFanNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Every singular value of `identityTensor I` is at most `1`. -/
theorem tensorSingularValues_identityTensor_le (i : ℕ) :
    tensorSingularValues (identityTensor I : EinsteinTensor I I ℂ) i ≤ 1 := by
  rw [tensorSingularValues_apply, identityTensor_def]
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) i
  simp [Matrix.toLpLin_one]

/-- The Ky Fan `k`-norm of the identity matrix is at most `k`. -/
theorem kyFanNorm_one_le (k : ℕ) :
    kyFanNorm k (1 : EinsteinTensor I I ℂ) ≤ (k : ℝ) := by
  rw [kyFanNorm_eq_sum]
  calc ∑ i ∈ Finset.range k, tensorSingularValues (1 : EinsteinTensor I I ℂ) i
      ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← identityTensor_def]
        exact tensorSingularValues_identityTensor_le i
    _ = (k : ℝ) := by simp

/-- The Ky Fan `k`-norm of `identityTensor I` is at most `k`. -/
theorem kyFanNorm_identityTensor_le (k : ℕ) :
    kyFanNorm k (identityTensor I : EinsteinTensor I I ℂ) ≤ (k : ℝ) := by
  rw [identityTensor_def]
  exact kyFanNorm_one_le k

end BasicKyFanNorm

section Lemma1

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- Lemma `\ref{lma:Ky Fan k-norm inequality}` (`\eqref{eq1:lma:Ky Fan k-norm inequalitty}`):
singular-value weak majorization `σ(A + B) ≺_w σ(A) + σ(B)`. -/
theorem kyFan_weakMajorization_add (A B : EinsteinTensor I J ℂ) (m : ℕ) :
    TauCeti.IsWeaklyMajorizedBy (fun i : Fin m ↦ tensorSingularValues (A + B) i)
      (fun i : Fin m ↦ tensorSingularValues A i + tensorSingularValues B i) := by
  simp only [tensorSingularValues_apply, map_add]
  exact LinearMap.isWeaklyMajorizedBy_singularValues_add A.toEuclideanLin B.toEuclideanLin m

/-- Lemma `\ref{lma:Ky Fan k-norm inequality}` (`\eqref{eq2:lma:Ky Fan k-norm inequalitty}`):
triangle inequality `‖A + B‖_{(k)} ≤ ‖A‖_{(k)} + ‖B‖_{(k)}`. -/
theorem kyFanNorm_add_le (k : ℕ) (A B : EinsteinTensor I J ℂ) :
    kyFanNorm k (A + B) ≤ kyFanNorm k A + kyFanNorm k B := by
  rw [kyFanNorm_def, kyFanNorm_def, kyFanNorm_def, map_add]
  exact LinearMap.kyFanSum_add_le A.toEuclideanLin B.toEuclideanLin k

/-- Triangle inequality for tensor differences: `‖A - B‖_{(k)} ≤ ‖A‖_{(k)} + ‖B‖_{(k)}`. -/
theorem kyFanNorm_sub_le (k : ℕ) (A B : EinsteinTensor I J ℂ) :
    kyFanNorm k (A - B) ≤ kyFanNorm k A + kyFanNorm k B := by
  rw [sub_eq_add_neg]
  exact (kyFanNorm_add_le k A (-B)).trans_eq (by rw [kyFanNorm_neg])

/-- Triangle inequality for finite sums under the Ky Fan `k`-norm. -/
theorem kyFanNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → EinsteinTensor I J ℂ) (k : ℕ) :
    kyFanNorm k (∑ x ∈ s, f x) ≤ ∑ x ∈ s, kyFanNorm k (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (kyFanNorm_add_le k (f x) (∑ y ∈ s, f y)).trans (by gcongr)

end Lemma1

section Lemma2

variable {M : ℕ} {I : Fin M → ℕ}

private lemma toEuclideanLin_pow_apply (A : EinsteinTensor I I ℂ) (hA : A.IsHermitian) :
    ∀ (m : ℕ) (v : EuclideanSpace ℂ (ModeIdx I)) (μ : ℝ),
      A.toEuclideanLin v = (μ : ℂ) • v →
      (A ^ m).toEuclideanLin v = ((μ ^ m : ℝ) : ℂ) • v
  | 0, v, μ, _ => by simp [Matrix.toLpLin_one]
  | m + 1, v, μ, hv => by
    rw [pow_succ]
    change (Matrix.toLpLin 2 2 (A ^ m * A)) v = ((μ ^ (m + 1) : ℝ) : ℂ) • v
    rw [Matrix.toLpLin_mul_same (p := 2), LinearMap.comp_apply]
    change (A ^ m).toEuclideanLin (A.toEuclideanLin v) = ((μ ^ (m + 1) : ℝ) : ℂ) • v
    rw [hv, map_smul, toEuclideanLin_pow_apply A hA m v μ hv, smul_smul, pow_succ']
    push_cast
    rfl

/-- For a positive semidefinite square tensor `A` and `n ≥ 1`, the `i`-th singular value of
`A ^ n` equals `(σ_i(A)) ^ n`. -/
theorem tensorSingularValues_pow_of_posSemidef {A : EinsteinTensor I I ℂ} (hA : A.PosSemidef)
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    tensorSingularValues (A ^ n) i = tensorSingularValues A i ^ n := by
  rw [tensorSingularValues_apply, tensorSingularValues_apply]
  by_cases hi : i < Fintype.card (ModeIdx I)
  · have hAn : (A ^ n).PosSemidef := hA.pow n
    let j : Fin (Fintype.card (ModeIdx I)) := ⟨i, hi⟩
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hpow (r : Fin (Fintype.card (ModeIdx I))) :
        (LinearMap.adjoint (A ^ n).toEuclideanLin ∘ₗ (A ^ n).toEuclideanLin) (b r) =
          (((hA.isHermitian.eigenvalues₀ r ^ n) ^ 2 : ℝ) : ℂ) • b r := by
      have h1 : A.toEuclideanLin (b r) = (hA.isHermitian.eigenvalues₀ r : ℂ) • b r :=
        hT.apply_eigenvectorBasis finrank_euclideanSpace r
      have hn1 : (A ^ n).toEuclideanLin (b r) =
          ((hA.isHermitian.eigenvalues₀ r ^ n : ℝ) : ℂ) • b r :=
        toEuclideanLin_pow_apply A hA.isHermitian n (b r) (hA.isHermitian.eigenvalues₀ r) h1
      rw [LinearMap.comp_apply, hn1, map_smul, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hAn.isHermitian.eq, hn1, smul_smul, ← Complex.ofReal_mul, sq]
    have hanti : Antitone fun r : Fin (Fintype.card (ModeIdx I)) ↦
        (hA.isHermitian.eigenvalues₀ r ^ n) ^ 2 := by
      intro r₁ r₂ hr
      refine pow_le_pow_left₀ (pow_nonneg (hA.eigenvalues₀_nonneg r₂) n) ?_ 2
      exact pow_le_pow_left₀ (hA.eigenvalues₀_nonneg r₂) (hA.isHermitian.eigenvalues₀_antitone hr) n
    have hsq :=
      (A ^ n).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hpow j
    have hsing : (A ^ n).toEuclideanLin.singularValues j = hA.isHermitian.eigenvalues₀ j ^ n :=
      (sq_eq_sq₀ ((A ^ n).toEuclideanLin.singularValues_nonneg _)
        (pow_nonneg (hA.eigenvalues₀_nonneg j) n)).mp hsq
    rw [show (j : ℕ) = i from rfl] at hsing
    rw [hsing, ← Matrix.singularValues_toEuclideanLin_of_posSemidef hA j]
  · have hle : Module.finrank ℂ (EuclideanSpace ℂ (ModeIdx I)) ≤ i := by
      simpa [finrank_euclideanSpace] using not_lt.mp hi
    rw [LinearMap.singularValues_of_finrank_le _ hle, LinearMap.singularValues_of_finrank_le _ hle,
      zero_pow (by omega)]

/-- Lemma `\ref{lma:convexity inequality}` (sharpened to positive semidefinite tensors):
for `A, B` positive semidefinite and `n ≥ 1`,
`‖(A + B)^n‖_{(k)}^(1/n) ≤ ‖A^n‖_{(k)}^(1/n) + ‖B^n‖_{(k)}^(1/n)`. -/
theorem kyFanNorm_pow_add_le_of_posSemidef {A B : EinsteinTensor I I ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (kyFanNorm k ((A + B) ^ n)) ^ (1 / (n : ℝ)) ≤
      (kyFanNorm k (A ^ n)) ^ (1 / (n : ℝ)) + (kyFanNorm k (B ^ n)) ^ (1 / (n : ℝ)) := by
  have hfact : Fact (1 ≤ (n : ENNReal)) := ⟨by exact_mod_cast hn⟩
  let Φ : Seminorm ℝ (Fin k → ℝ) :=
    (normSeminorm ℝ (PiLp (n : ENNReal) fun _ : Fin k ↦ ℝ)).comp
      (WithLp.linearEquiv (n : ENNReal) ℝ (Fin k → ℝ)).symm.toLinearMap
  have hΦ : Φ.IsSymmetricGauge := Seminorm.isSymmetricGauge_piLp (n : ENNReal)
  have hnorm (X : EinsteinTensor I I ℂ) (hX : X.PosSemidef) :
      Φ (fun i : Fin k ↦ tensorSingularValues X i) = (kyFanNorm k (X ^ n)) ^ (1 / (n : ℝ)) := by
    simp only [Φ, Seminorm.comp_apply, coe_normSeminorm, LinearEquiv.coe_coe,
      WithLp.coe_symm_linearEquiv]
    rw [PiLp.norm_eq_of_nat n rfl]
    simp only [Real.norm_eq_abs]
    congr 1
    rw [kyFanNorm_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsing_nn : 0 ≤ tensorSingularValues X i := by
      rw [tensorSingularValues_apply]
      exact LinearMap.singularValues_nonneg _ _
    rw [abs_of_nonneg hsing_nn, ← tensorSingularValues_pow_of_posSemidef hX hn i]
  have hmaj := kyFan_weakMajorization_add A B k
  have hle : Φ (fun i : Fin k ↦ tensorSingularValues (A + B) i) ≤
      Φ (fun i : Fin k ↦ tensorSingularValues A i + tensorSingularValues B i) :=
    hmaj.apply_le hΦ
  have htri : Φ (fun i : Fin k ↦ tensorSingularValues A i + tensorSingularValues B i) ≤
      Φ (fun i : Fin k ↦ tensorSingularValues A i) +
        Φ (fun i : Fin k ↦ tensorSingularValues B i) :=
    map_add_le_add Φ (fun i : Fin k ↦ tensorSingularValues A i)
      (fun i : Fin k ↦ tensorSingularValues B i)
  rw [hnorm (A + B) (hA.add hB)] at hle
  rw [hnorm A hA, hnorm B hB] at htri
  exact hle.trans htri

/-- Lemma `\ref{lma:convexity inequality}` (`\eqref{eq1:lma:convexity inequality}`):
for positive definite tensors `A, B` and `n ≥ 1`,
`‖(A + B)^n‖_{(k)}^(1/n) ≤ ‖A^n‖_{(k)}^(1/n) + ‖B^n‖_{(k)}^(1/n)`. -/
theorem kyFanNorm_pow_add_le_of_posDef {A B : EinsteinTensor I I ℂ} (hA : A.PosDef)
    (hB : B.PosDef) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (kyFanNorm k ((A + B) ^ n)) ^ (1 / (n : ℝ)) ≤
      (kyFanNorm k (A ^ n)) ^ (1 / (n : ℝ)) + (kyFanNorm k (B ^ n)) ^ (1 / (n : ℝ)) :=
  kyFanNorm_pow_add_le_of_posSemidef hA.posSemidef hB.posSemidef hn k

end Lemma2

section Section31PartitionAndBounds

variable {M : ℕ} {I : Fin M → ℕ}

/-- Eq. `\eqref{eq:quadratic form diag sum and coupling sum}`:
partition of `tensorQuadForm X A` into diagonal terms `diagTensorTerm` and off-diagonal
coupling terms `couplingTensorTerm`. -/
theorem tensorQuadForm_eq_sum_diag_add_coupling {n : ℕ}
    (X : Fin n → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ) :
    tensorQuadForm X A = ∑ i : Fin n, diagTensorTerm X A i +
      ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, couplingTensorTerm X A p := by
  classical
  rw [tensorQuadForm_def]
  simp only [diagTensorTerm_def, couplingTensorTerm_def]
  have hprod : (∑ i : Fin n, ∑ j : Fin n, X i * A i j * X j) =
      ∑ p : Fin n × Fin n, X p.1 * A p.1 p.2 * X p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ X p.1 * A p.1 p.2 * X p.2)).symm
  rw [hprod]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n × Fin n)) (fun p ↦ p.1 = p.2)
    (fun p ↦ X p.1 * A p.1 p.2 * X p.2)
  rw [← hsplit]
  congr 1
  · refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp, rfl⟩) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext <;> simp [h, ← hp₁, ← hp₂]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
  · exact Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))
      (fun p ↦ by simp) (fun p ↦ X p.1 * A p.1 p.2 * X p.2)

/-- Eq. `\eqref{eq:func of Quad decomp1}`:
triangle-inequality bound for the Ky Fan `k`-norm of a real polynomial evaluated at `H`. -/
theorem kyFanNorm_tensorPolyEval_le (k : ℕ) {m : ℕ} (a : Fin (m + 1) → ℝ)
    (H : EinsteinTensor I I ℂ) :
    kyFanNorm k (tensorPolyEval a H) ≤
      |a 0| * (k : ℝ) + ∑ j : Fin m, |a j.succ| * kyFanNorm k (H ^ (j.succ : ℕ)) := by
  rw [tensorPolyEval_def, Fin.sum_univ_succ]
  refine (kyFanNorm_add_le k ((a 0 : ℂ) • H ^ 0) _).trans (add_le_add ?_ ?_)
  · rw [pow_zero, kyFanNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (kyFanNorm_one_le k) (abs_nonneg (a 0))
  · refine (kyFanNorm_sum_le Finset.univ _ k).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kyFanNorm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma posSemidef_sum {α : Type*} (s : Finset α)
    (f : α → EinsteinTensor I I ℂ) (hf : ∀ x ∈ s, (f x).PosSemidef) :
    (∑ x ∈ s, f x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- Eq. `\eqref{eq:tail prob decomp1}`:
union bound reducing the polynomial tail event to termwise degree-`j` tail events.
(Measurability of `X` and positivity of `θ` are not needed here, as Mathlib's outer-measure
union bound applies to arbitrary sets.) -/
theorem prob_kyFanNorm_tensorPolyEval_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : Fin (m + 1) → ℝ)
    (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ)
    {Θ : ℝ} {θ : Fin m → ℝ}
    (hΘ : Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j) :
    (P {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun i ↦ X i ω) A))}).toReal ≤
      ∑ j : Fin m, (P {ω | θ j ≤ |a j.succ| *
        kyFanNorm k ((tensorQuadForm (fun i ↦ X i ω) A) ^ (j.succ : ℕ))}).toReal := by
  have hsub :
      {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun i ↦ X i ω) A))} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {ω | θ j ≤ |a j.succ| *
            kyFanNorm k ((tensorQuadForm (fun i ↦ X i ω) A) ^ (j.succ : ℕ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra! hlt
    have hsum_lt :
        ∑ j : Fin m, |a j.succ| *
            kyFanNorm k ((tensorQuadForm (fun i ↦ X i ω) A) ^ (j.succ : ℕ)) <
          ∑ j : Fin m, θ j := by
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hlt j
    have hpoly := kyFanNorm_tensorPolyEval_le k a (tensorQuadForm (fun i ↦ X i ω) A)
    linarith
  have hmeas :
      P {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun i ↦ X i ω) A))} ≤
        ∑ j : Fin m, P {ω | θ j ≤ |a j.succ| *
          kyFanNorm k ((tensorQuadForm (fun i ↦ X i ω) A) ^ (j.succ : ℕ))} :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  rw [← ENNReal.toReal_sum (fun j _ ↦ MeasureTheory.measure_ne_top P _)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ MeasureTheory.measure_ne_top P _)
    hmeas

/-- Eq. `\eqref{eq:tail prob decomp1}` with Footnote 1:
filtered union bound skipping indices `j` where `a j.succ = 0`. -/
theorem prob_kyFanNorm_tensorPolyEval_ge_le_filter {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : Fin (m + 1) → ℝ)
    (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ)
    {Θ : ℝ} {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j)
    (hΘ : Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j) :
    (P {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun i ↦ X i ω) A))}).toReal ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ a j.succ ≠ 0),
        (P {ω | θ j ≤ |a j.succ| *
          kyFanNorm k ((tensorQuadForm (fun i ↦ X i ω) A) ^ (j.succ : ℕ))}).toReal := by
  refine (prob_kyFanNorm_tensorPolyEval_ge_le hm k a X A hΘ).trans_eq ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
  have hempty :
      {ω | θ j ≤ |a j.succ| *
        kyFanNorm k ((tensorQuadForm (fun i ↦ X i ω) A) ^ (j.succ : ℕ))} = ∅ := by
    ext ω
    simp [hj, (hθ j).not_ge]
  rw [hempty]
  simp

/-- Eq. `\eqref{eq:tail prob decomp for each j}`:
splitting the tail probability of `(D + C)^j` using Lemma `\ref{lma:convexity inequality}`. -/
theorem prob_kyFanNorm_pow_add_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {D C : Ω → EinsteinTensor I I ℂ}
    (hD : ∀ ω, (D ω).PosSemidef) (hC : ∀ ω, (C ω).PosSemidef)
    {j k : ℕ} (hj : 1 ≤ j) {aj θj : ℝ} (haj : aj ≠ 0) (hθ : 0 < θj) :
    (P {ω | θj ≤ |aj| * kyFanNorm k ((D ω + C ω) ^ j)}).toReal ≤
      (P {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (D ω ^ j)}).toReal +
        (P {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (C ω ^ j)}).toReal := by
  have haj_pos : 0 < |aj| := abs_pos.mpr haj
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hr_nonneg : 0 ≤ θj / |aj| := div_nonneg hθ.le haj_pos.le
  have hsub :
      {ω | θj ≤ |aj| * kyFanNorm k ((D ω + C ω) ^ j)} ⊆
        {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (D ω ^ j)} ∪
          {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (C ω ^ j)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hdiv : θj / |aj| ≤ kyFanNorm k ((D ω + C ω) ^ j) := by
      rwa [div_le_iff₀ haj_pos, mul_comm]
    have hrpow : (θj / |aj|) ^ (1 / (j : ℝ)) ≤
        (kyFanNorm k ((D ω + C ω) ^ j)) ^ (1 / (j : ℝ)) :=
      Real.rpow_le_rpow hr_nonneg hdiv (one_div_pos.mpr hj_pos).le
    have hconv := kyFanNorm_pow_add_le_of_posSemidef (hD ω) (hC ω) hj k
    have hcomb : (θj / |aj|) ^ (1 / (j : ℝ)) ≤
        (kyFanNorm k (D ω ^ j)) ^ (1 / (j : ℝ)) + (kyFanNorm k (C ω ^ j)) ^ (1 / (j : ℝ)) :=
      hrpow.trans hconv
    have hcases : (1 / 2 : ℝ) * (θj / |aj|) ^ (1 / (j : ℝ)) ≤
        (kyFanNorm k (D ω ^ j)) ^ (1 / (j : ℝ)) ∨
        (1 / 2 : ℝ) * (θj / |aj|) ^ (1 / (j : ℝ)) ≤
          (kyFanNorm k (C ω ^ j)) ^ (1 / (j : ℝ)) := by
      by_contra! hlt
      linarith
    have hpow_lift (X : EinsteinTensor I I ℂ)
        (hX : (1 / 2 : ℝ) * (θj / |aj|) ^ (1 / (j : ℝ)) ≤
          (kyFanNorm k (X ^ j)) ^ (1 / (j : ℝ))) :
        (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (X ^ j) := by
      have h1 : ((1 / 2 : ℝ) * (θj / |aj|) ^ (1 / (j : ℝ))) ^ (j : ℝ) ≤
          ((kyFanNorm k (X ^ j)) ^ (1 / (j : ℝ))) ^ (j : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hr_nonneg _)) hX
          hj_pos.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_nonneg _),
        ← Real.rpow_mul hr_nonneg, one_div_mul_cancel hj_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (kyFanNorm_nonneg k (X ^ j)), one_div_mul_cancel hj_pos.ne',
        Real.rpow_one, Real.rpow_natCast, one_div_pow] at h1
      exact h1
    rcases hcases with h1 | h2
    · exact Or.inl (hpow_lift (D ω) h1)
    · exact Or.inr (hpow_lift (C ω) h2)
  have hmeas :
      P {ω | θj ≤ |aj| * kyFanNorm k ((D ω + C ω) ^ j)} ≤
        P {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (D ω ^ j)} +
          P {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤ kyFanNorm k (C ω ^ j)} :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
  rw [← ENNReal.toReal_add (MeasureTheory.measure_ne_top P _) (MeasureTheory.measure_ne_top P _)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top P _, MeasureTheory.measure_ne_top P _⟩)
    hmeas

/-- General positive-semidefinite version of the first inequality of Theorem
`\ref{thm:GHW Inequality}` (lines 214–216), skipping terms with `a j.succ = 0` per Footnote 1. -/
theorem prob_kyFanNorm_tensorPolyEval_ge_split_le_of_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : Fin (m + 1) → ℝ)
    (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ)
    {Θ : ℝ} {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j)
    (hΘ : Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j)
    (hD : ∀ ω i, (diagTensorTerm (fun r ↦ X r ω) A i).PosSemidef)
    (hC : ∀ ω p, (couplingTensorTerm (fun r ↦ X r ω) A p).PosSemidef) :
    (P {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun i ↦ X i ω) A))}).toReal ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ a j.succ ≠ 0),
        ((P {ω | (1 / (2 : ℝ) ^ (j.succ : ℕ)) * (θ j / |a j.succ|) ≤
            kyFanNorm k ((∑ i : Fin n, diagTensorTerm (fun r ↦ X r ω) A i) ^
              (j.succ : ℕ))}).toReal +
          (P {ω | (1 / (2 : ℝ) ^ (j.succ : ℕ)) * (θ j / |a j.succ|) ≤
            kyFanNorm k ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
              couplingTensorTerm (fun r ↦ X r ω) A p) ^ (j.succ : ℕ))}).toReal) := by
  refine (prob_kyFanNorm_tensorPolyEval_ge_le_filter hm k a X A hθ hΘ).trans ?_
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  let D : Ω → EinsteinTensor I I ℂ := fun ω ↦ ∑ i : Fin n, diagTensorTerm (fun r ↦ X r ω) A i
  let C : Ω → EinsteinTensor I I ℂ :=
    fun ω ↦ ∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 }, couplingTensorTerm (fun r ↦ X r ω) A p
  have hD_psd : ∀ ω, (D ω).PosSemidef := fun ω ↦ posSemidef_sum _ _ fun i _ ↦ hD ω i
  have hC_psd : ∀ ω, (C ω).PosSemidef := fun ω ↦ posSemidef_sum _ _ fun p _ ↦ hC ω p
  have hsplit := prob_kyFanNorm_pow_add_ge_le (P := P) hD_psd hC_psd (j := (j.succ : ℕ)) (k := k)
    (Nat.succ_le_succ (Nat.zero_le (j : ℕ))) hj (hθ j)
  simpa only [D, C, ← tensorQuadForm_eq_sum_diag_add_coupling] using hsplit

/-- First inequality of Theorem `\ref{thm:GHW Inequality}` (lines 214–216):
under positive definiteness of all diagonal terms `D_i` and coupling terms `C_p` and nonzero
coefficients `a j.succ ≠ 0`, the polynomial tail probability splits into sums over diagonal and
coupling power tails. -/
theorem prob_kyFanNorm_tensorPolyEval_ge_split_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : Fin (m + 1) → ℝ) (ha : ∀ j : Fin m, a j.succ ≠ 0)
    (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ)
    {Θ : ℝ} {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j)
    (hΘ : Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j)
    (hD : ∀ ω i, (diagTensorTerm (fun r ↦ X r ω) A i).PosDef)
    (hC : ∀ ω p, (couplingTensorTerm (fun r ↦ X r ω) A p).PosDef) :
    (P {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun i ↦ X i ω) A))}).toReal ≤
      ∑ j : Fin m,
        ((P {ω | (1 / (2 : ℝ) ^ (j.succ : ℕ)) * (θ j / |a j.succ|) ≤
            kyFanNorm k ((∑ i : Fin n, diagTensorTerm (fun r ↦ X r ω) A i) ^
              (j.succ : ℕ))}).toReal +
          (P {ω | (1 / (2 : ℝ) ^ (j.succ : ℕ)) * (θ j / |a j.succ|) ≤
            kyFanNorm k ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
              couplingTensorTerm (fun r ↦ X r ω) A p) ^ (j.succ : ℕ))}).toReal) := by
  have h := prob_kyFanNorm_tensorPolyEval_ge_split_le_of_posSemidef (P := P) hm k a X A hθ hΘ
    (fun ω i ↦ (hD ω i).posSemidef) (fun ω p ↦ (hC ω p).posSemidef)
  simpa [ha] using h

end Section31PartitionAndBounds

section SpectralAndOperatorBounds

variable {M N L : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ}

/-- Eq. `\eqref{eq:Hermitian Eigen Decom}`: spectral unitary diagonalization of a Hermitian
tensor. -/
theorem tensorSpectralDecomp {A : EinsteinTensor I I ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : EinsteinTensor I I ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : EinsteinTensor I I ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

/-- Eq. `\eqref{eq:Hermitian tensor func}`: Hermitian functional calculus `f(H)` on a Hermitian
square tensor `H`. -/
noncomputable def tensorHermitianFunc {A : EinsteinTensor I I ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : EinsteinTensor I I ℂ :=
  hA.cfc f

/-- Definitional expansion of `tensorHermitianFunc`. -/
theorem tensorHermitianFunc_def {A : EinsteinTensor I I ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    tensorHermitianFunc hA f = hA.cfc f := by rfl

/-- Loewner monotonicity of Hermitian functional calculus (lines 411–416):
if `f ≤ g` on the spectrum of `A`, then `g(A) - f(A)` is positive semidefinite. -/
theorem tensorHermitianFunc_loewner_mono {A : EinsteinTensor I I ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ x ∈ spectrum ℝ A, f x ≤ g x) :
    (tensorHermitianFunc hA g - tensorHermitianFunc hA f).PosSemidef := by
  have hdiag : (Matrix.diagonal (fun i ↦
      ((g (hA.eigenvalues i) : ℂ) - (f (hA.eigenvalues i) : ℂ)))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr (by exact_mod_cast hfg _ (hA.eigenvalues_mem_spectrum_real i))
  have hconj := hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : EinsteinTensor I I ℂ)
  rw [tensorHermitianFunc_def, tensorHermitianFunc_def, Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, ← map_sub, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_sub]
  exact hconj

/-- For `1 ≤ k`, the spectral operator norm of `A.toEuclideanLin` is bounded above by
`kyFanNorm k A`. -/
theorem opNorm_toEuclideanLin_le_kyFanNorm {k : ℕ} (hk : 1 ≤ k) (A : EinsteinTensor I J ℂ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ kyFanNorm k A := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, kyFanNorm_eq_sum]
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  rw [← tensorSingularValues_apply A 0]
  exact Finset.single_le_sum (fun i _ ↦ by
    rw [tensorSingularValues_apply]; exact LinearMap.singularValues_nonneg _ _) h0

/-- The Ky Fan `k`-norm is bounded above by `k` times the spectral operator norm. -/
theorem kyFanNorm_le_mul_opNorm (k : ℕ) (A : EinsteinTensor I J ℂ) :
    kyFanNorm k A ≤ (k : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [kyFanNorm_eq_sum]
  calc ∑ i ∈ Finset.range k, tensorSingularValues A i
      ≤ ∑ _i ∈ Finset.range k, ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [tensorSingularValues_apply]
        refine LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg _) (fun x ↦ ?_) i
        exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm x
    _ = (k : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖ := by simp

/-- For `1 ≤ k`, the Ky Fan `k`-norm is definite: `‖A‖_{(k)} = 0` iff `A = 0`. -/
theorem kyFanNorm_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {A : EinsteinTensor I J ℂ} :
    kyFanNorm k A = 0 ↔ A = 0 := by
  constructor
  · intro hA
    have hle : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 0 :=
      (opNorm_toEuclideanLin_le_kyFanNorm hk A).trans_eq hA
    have h0 : A.toEuclideanLin.toContinuousLinearMap = 0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    ext i j
    have hv := congr_arg (fun f ↦ (f (WithLp.toLp 2 (Pi.single j 1))).ofLp i)
      (congr_arg DFunLike.coe h0)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single] using hv
  · rintro rfl
    exact kyFanNorm_zero k

/-- Submultiplicativity of the Ky Fan `k`-norm (line 889):
`‖A * B‖_{(k)} ≤ ‖A‖_{(k)} * ‖B‖_{(k)}`. -/
theorem kyFanNorm_mul_le (k : ℕ) (A : EinsteinTensor I J ℂ) (B : EinsteinTensor J K ℂ) :
    kyFanNorm k (A * B) ≤ kyFanNorm k A * kyFanNorm k B := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hsing (i : ℕ) :
        tensorSingularValues (A * B) i ≤
          ‖A.toEuclideanLin.toContinuousLinearMap‖ * tensorSingularValues B i := by
      rw [tensorSingularValues_apply, tensorSingularValues_apply]
      change (Matrix.toLpLin 2 2 (A * B)).singularValues i ≤ _
      rw [Matrix.toLpLin_mul_same (p := 2)]
      exact LinearMap.singularValues_comp_le A.toEuclideanLin B.toEuclideanLin
        (fun y ↦ A.toEuclideanLin.toContinuousLinearMap.le_opNorm y) i
    calc kyFanNorm k (A * B)
        = ∑ i ∈ Finset.range k, tensorSingularValues (A * B) i := kyFanNorm_eq_sum k (A * B)
      _ ≤ ∑ i ∈ Finset.range k,
          ‖A.toEuclideanLin.toContinuousLinearMap‖ * tensorSingularValues B i :=
          Finset.sum_le_sum fun i _ ↦ hsing i
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * kyFanNorm k B := by
          rw [← Finset.mul_sum, ← kyFanNorm_eq_sum]
      _ ≤ kyFanNorm k A * kyFanNorm k B :=
          mul_le_mul_of_nonneg_right
            (opNorm_toEuclideanLin_le_kyFanNorm hk A) (kyFanNorm_nonneg k B)

/-- The Ky Fan `k`-norm is continuous on `EinsteinTensor I J ℂ`. -/
theorem continuous_kyFanNorm (k : ℕ) :
    Continuous (fun A : EinsteinTensor I J ℂ ↦ kyFanNorm k A) := by
  let L : EinsteinTensor I J ℂ →ₗ[ℝ]
      (EuclideanSpace ℂ (ModeIdx J) →L[ℂ] EuclideanSpace ℂ (ModeIdx I)) :=
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      map_smul' := fun r A ↦ by
        ext x i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec, Complex.real_smul] }
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  refine continuous_iff_continuousAt.mpr fun A ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Filter.Eventually.of_forall fun B ↦ ?_
    simpa [Real.dist_eq] using hε
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL' : ∀ᶠ B in nhds A, dist (L B) (L A) < ε / (k : ℝ) :=
      Metric.tendsto_nhds.mp hL.continuousAt (ε / (k : ℝ)) (div_pos hε hkpos)
    refine hL'.mono fun B hAB ↦ ?_
    have hdiff : |kyFanNorm k B - kyFanNorm k A| ≤ kyFanNorm k (B - A) := by
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · have h1 := kyFanNorm_add_le k (B - A) A
        simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h1
      · have h1 := kyFanNorm_add_le k (A - B) B
        rw [sub_add_cancel] at h1
        rw [show A - B = -(B - A) from (neg_sub B A).symm, kyFanNorm_neg] at h1
        exact sub_le_iff_le_add.mpr h1
    have hfin : kyFanNorm k (B - A) < ε := by
      have hdist : ‖L (B - A)‖ < ε / (k : ℝ) := by
        rwa [map_sub, ← dist_eq_norm]
      have h1 := (kyFanNorm_le_mul_opNorm k (B - A)).trans_lt (mul_lt_mul_of_pos_left hdist hkpos)
      simpa [mul_div_cancel₀ ε hkpos.ne'] using h1
    rw [Real.dist_eq]
    exact hdiff.trans_lt hfin

/-- The Ky Fan `k`-norm is Borel measurable on `EinsteinTensor I J ℂ`. -/
theorem measurable_kyFanNorm [MeasurableSpace (EinsteinTensor I J ℂ)]
    [BorelSpace (EinsteinTensor I J ℂ)] (k : ℕ) :
    Measurable (fun A : EinsteinTensor I J ℂ ↦ kyFanNorm k A) :=
  (continuous_kyFanNorm k).measurable

end SpectralAndOperatorBounds

end Papers.arxiv_2203_00659
