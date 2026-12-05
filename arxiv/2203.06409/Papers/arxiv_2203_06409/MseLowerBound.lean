module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng
   Mu, Xiaojun Jing, Derrick Wing Kwan Ng, "Optimal Precoding Design for Monostatic ISAC
   Systems: MSE Lower Bound and DoF Completion", arXiv:2203.06409 (v1),
   https://arxiv.org/abs/2203.06409. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EigenvalueMajorization.TraceInverse
public import Papers.arxiv_2203_06409.DoFCompletion
public import Papers.arxiv_2203_06409.SystemModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sensing MSE Lower Bound, Water-Filling Optimality, and Rank-Deficiency Gap

Formalization of Section III (A MSE Lower Bound, Eqs. 13-18, Theorem 1, Corollary 1) together with
water-filling optimality for Problem (12) and the DoF-completed lower bound of Section IV (Eq. 22)
from Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun Jing, and Derrick Wing Kwan Ng,
"Optimal Precoding Design for Monostatic ISAC Systems: MSE Lower Bound and DoF Completion"
(`arXiv:2203.06409v1`).

## Main declarations

* **Sorted spectrum and MSE lower bound (Theorem 1, Eq. 13)**: `sortedEig`, `mseLowerBoundTerm`,
  `normalizedMse_ge_sum_sortedEig`, `sensingMse_ge_sum_sortedEig`,
  `normalizedMse_eq_lowerBound_iff`, `eq_conj_diagonal_of_normalizedMse_eq_of_strictAnti`.
* **Water-filling KKT optimality (Section II Eq. 12 & Section III Eq. 14)**:
  `waterFillingEig`, `waterFillingPrecoder`, `waterFilling_sum_inv_le`,
  `waterFillingPrecoder_optimal`.
* **Rank-deficient MSE lower bound (Eq. 15 & Corollary 1 Eq. 16)**: `rank_precoderCov_eq`,
  `rank_precoderCov_le`, `sortedEig_eq_zero_of_rank_le`, `rankDeficient_normalizedMse_ge`,
  `rankDeficient_sensingMse_ge`, `rankDeficient_normalizedMse_eq_iff`, and
  `rankDeficient_mse_strict_pos_gap`.
* **Asymptotic high-power limits (Eqs. 17-18) and DoF-completed bound (Eq. 22)**:
  `tendsto_fullRank_lowerBound_zero`, `tendsto_rankDeficient_lowerBound`, and
  `augmented_sensingMse_ge_sum_sortedEig`.

## Source correspondence

Corresponds to Section II Eq. (12), Section III (`arXiv:2203.06409v1`, Eqs. 13-18), and Section IV
Eq. (22):
* Problem (12) & Eq. (14): `waterFillingEig`, `waterFillingPrecoder`,
  `waterFilling_sum_inv_le`, `waterFillingPrecoder_optimal`.
* Theorem 1 (Eq. 13): `normalizedMse_ge_sum_sortedEig`,
  `sensingMse_ge_sum_sortedEig`, `normalizedMse_eq_lowerBound_iff`,
  `eq_conj_diagonal_of_normalizedMse_eq_of_strictAnti`.
* Eq. (15): `rank_precoderCov_eq`, `rank_precoderCov_le`.
* Corollary 1 (Eq. 16): `sortedEig_eq_zero_of_rank_le`,
  `rankDeficient_normalizedMse_ge`, `rankDeficient_sensingMse_ge`,
  `rankDeficient_normalizedMse_eq_iff`, `rankDeficient_mse_strict_pos_gap`.
* Eqs. (17)-(18): `tendsto_fullRank_lowerBound_zero`, `tendsto_rankDeficient_lowerBound`.
* Eq. (22): `augmented_sensingMse_ge_sum_sortedEig`.

Note on normalization and domain generality: Eqs. (13), (16), and (22) in the preprint write
`E(R_P)` without the receive-antenna factor `N_R` of Eq. (11) (`E(R_P) = N_R * normalizedMse`),
working with the normalized per-receive-antenna MSE; both the normalized and `N_R`-scaled bounds are
proved here. Moreover, Theorem 1 and Corollary 1 are proved for general `R_P.PosSemidef` (and
`R_P.rank ≤ K`) with exact simultaneous diagonalization equivalence and uniqueness under simple
spectrum (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2203_06409

open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

/-! ### 1. Descending Eigenvalues and Theorem 1 MSE Lower Bound -/

section MseLowerBoundTheorem

/-- The `i`-th largest real eigenvalue `σ_i(M)` of a complex Hermitian `N_T × N_T` matrix `M`,
indexed by `i : Fin N_T` in nonincreasing order. -/
@[expose] noncomputable def sortedEig {N_T : Nat}
    (M : Matrix (Fin N_T) (Fin N_T) Complex) (hM : M.IsHermitian) (i : Fin N_T) : Real :=
  hM.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm)

/-- Definitional expansion of `sortedEig`. -/
theorem sortedEig_def {N_T : Nat}
    (M : Matrix (Fin N_T) (Fin N_T) Complex) (hM : M.IsHermitian) (i : Fin N_T) :
    sortedEig M hM i = hM.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm) :=
  rfl

/-- `sortedEig M hM` is antitone (nonincreasing) in `i : Fin N_T`. -/
theorem sortedEig_antitone {N_T : Nat}
    (M : Matrix (Fin N_T) (Fin N_T) Complex) (hM : M.IsHermitian) :
    Antitone (sortedEig M hM) := fun _ _ hij ↦
  hM.eigenvalues₀_antitone hij

/-- Every descending eigenvalue of a positive-semidefinite matrix is nonnegative. -/
theorem sortedEig_nonneg {N_T : Nat}
    {M : Matrix (Fin N_T) (Fin N_T) Complex} (hM : M.PosSemidef) (i : Fin N_T) :
    0 ≤ sortedEig M hM.isHermitian i :=
  hM.eigenvalues₀_nonneg _

/-- Every descending eigenvalue of a positive-definite matrix is strictly positive. -/
theorem sortedEig_pos {N_T : Nat}
    {M : Matrix (Fin N_T) (Fin N_T) Complex} (hM : M.PosDef) (i : Fin N_T) :
    0 < sortedEig M hM.isHermitian i := by
  simpa [sortedEig] using hM.eigenvalues_pos
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_T)))
      (i.cast (Fintype.card_fin N_T).symm))

/-- Individual spectral lower-bound summand `(δ_S⁻² σ_P + σ_{g_T}⁻¹)⁻¹`. -/
@[expose] noncomputable def mseLowerBoundTerm (δ_S σ_P σ_gT : Real) : Real :=
  ((δ_S ^ 2)⁻¹ * σ_P + σ_gT⁻¹)⁻¹

/-- Definitional expansion of `mseLowerBoundTerm`. -/
theorem mseLowerBoundTerm_def (δ_S σ_P σ_gT : Real) :
    mseLowerBoundTerm δ_S σ_P σ_gT = ((δ_S ^ 2)⁻¹ * σ_P + σ_gT⁻¹)⁻¹ :=
  rfl

/-- When the precoder eigenvalue `σ_P = 0` and `σ_gT ≠ 0`, `mseLowerBoundTerm δ_S 0 σ_gT = σ_gT`.
-/
@[simp]
theorem mseLowerBoundTerm_zero_left (δ_S σ_gT : Real) :
    mseLowerBoundTerm δ_S 0 σ_gT = σ_gT := by
  simp [mseLowerBoundTerm]

private noncomputable def unitaryOfOrthonormalBasis {n : Nat}
    (b : OrthonormalBasis (Fin n) Complex (EuclideanSpace Complex (Fin n))) :
    Matrix.unitaryGroup (Fin n) Complex :=
  ⟨(EuclideanSpace.basisFun (Fin n) Complex).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun (Fin n) Complex).toMatrix_orthonormalBasis_mem_unitary b⟩

private lemma conj_diagonal_iff {n : Nat} (U : Matrix.unitaryGroup (Fin n) Complex)
    (A D : Matrix (Fin n) (Fin n) Complex) :
    star (U : Matrix (Fin n) (Fin n) Complex) * A * (U : Matrix (Fin n) (Fin n) Complex) = D ↔
      A = (U : Matrix (Fin n) (Fin n) Complex) * D * star (U : Matrix (Fin n) (Fin n) Complex) := by
  have h1 : star (U : Matrix (Fin n) (Fin n) Complex) * (U : Matrix (Fin n) (Fin n) Complex) = 1 :=
    Unitary.coe_star_mul_self U
  have h2 : (U : Matrix (Fin n) (Fin n) Complex) * star (U : Matrix (Fin n) (Fin n) Complex) = 1 :=
    Unitary.coe_mul_star_self U
  exact ⟨fun h ↦ by rw [← h, ← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one],
    fun h ↦ by rw [h, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]⟩

private lemma eq_conj_diagonal_of_orthonormalBasis {n : Nat} {A : Matrix (Fin n) (Fin n) Complex}
    (b : OrthonormalBasis (Fin n) Complex (EuclideanSpace Complex (Fin n))) (d : Fin n → Real)
    (hb : ∀ j : Fin n, A *ᵥ ⇑(b j) = (d j : Complex) • ⇑(b j)) :
    A = (unitaryOfOrthonormalBasis b : Matrix (Fin n) (Fin n) Complex) *
        Matrix.diagonal (fun j ↦ (d j : Complex)) *
        star (unitaryOfOrthonormalBasis b : Matrix (Fin n) (Fin n) Complex) := by
  let U := unitaryOfOrthonormalBasis b
  refine (conj_diagonal_iff U A _).mp ?_
  have hU_mul : ∀ j : Fin n, (U : Matrix (Fin n) (Fin n) Complex) *ᵥ Pi.single j 1 = ⇑(b j) :=
    fun j ↦ by ext i; rw [Matrix.mulVec_single_one]; rfl
  have hU_star : ∀ j : Fin n, star (U : Matrix (Fin n) (Fin n) Complex) *ᵥ ⇑(b j) = Pi.single j 1 :=
    fun j ↦ by rw [← hU_mul j, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  apply Matrix.toEuclideanLin.injective <|
    (EuclideanSpace.basisFun (Fin n) Complex).toBasis.ext fun j ↦ ?_
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, ← Matrix.mulVec_mulVec, hU_mul, hb, Matrix.diagonal_mulVec_single,
    Matrix.mulVec_smul, hU_star, WithLp.toLp_smul, PiLp.toLp_single]
  apply PiLp.ext fun i ↦ ?_
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma exists_unitary_sortedEig {N_T : Nat}
    {M : Matrix (Fin N_T) (Fin N_T) Complex} (hM : M.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin N_T) Complex,
      M = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
          Matrix.diagonal (fun i ↦ (sortedEig M hM i : Complex)) *
          star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
  let σ : Fin N_T ≃ Fin N_T := (Fin.castOrderIso (Fintype.card_fin N_T).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_T))))
  let b := hM.eigenvectorBasis.reindex σ.symm
  have hb : ∀ i : Fin N_T, M *ᵥ ⇑(b i) = (sortedEig M hM i : Complex) • ⇑(b i) := by
    intro i; dsimp only [b, σ, sortedEig]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
      RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hM.mulVec_eigenvectorBasis,
      hM.eigenvalues_apply_equivOfCardEq]
    rfl
  exact ⟨unitaryOfOrthonormalBasis b, eq_conj_diagonal_of_orthonormalBasis b _ hb⟩

private lemma eigenvalues₀_eq_of_eq_conj_diagonal {n : Nat} {M : Matrix (Fin n) (Fin n) Complex}
    (hM : M.IsHermitian) (μ : Fin (Fintype.card (Fin n)) → Real) (hμ : Antitone μ)
    (U : Matrix.unitaryGroup (Fin n) Complex)
    (hU : M = (U : Matrix (Fin n) (Fin n) Complex) *
      Matrix.diagonal (fun i : Fin n ↦ (μ (i.cast (Fintype.card_fin n).symm) : Complex)) *
      star (U : Matrix (Fin n) (Fin n) Complex)) : hM.eigenvalues₀ = μ := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  have hcp : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ (e i) : Complex)) := by
    change M.charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ (i.cast (Fintype.card_fin n).symm) : Complex))
    rw [hU, Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      Matrix.charpoly_diagonal]
  have hroots : M.charpoly.roots = Multiset.map (Complex.ofReal ∘ (μ ∘ e)) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots' : M.charpoly.roots = Multiset.map (Complex.ofReal ∘ μ) Finset.univ.val := by
    have huniv : (Finset.univ : Finset (Fin n)).val.map e =
        (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val := by simp
    rw [hroots, ← huniv, Multiset.map_map]; rfl
  have hsort1 : (M.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn μ := by
    simp_rw [hroots', Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      Complex.ofReal_re, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hμ.sortedGE_ofFn)
  have hsort2 : (M.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn hM.eigenvalues₀ := by
    simpa using hM.sort_roots_charpoly_eq_eigenvalues₀
  exact List.ofFn_inj.mp (hsort2.symm.trans hsort1)

private lemma smul_conj_diagonal {n : Nat} (c : Complex) (U : Matrix.unitaryGroup (Fin n) Complex)
    (d : Fin n → Complex) :
    c • ((U : Matrix (Fin n) (Fin n) Complex) * Matrix.diagonal d *
      star (U : Matrix (Fin n) (Fin n) Complex)) =
      (U : Matrix (Fin n) (Fin n) Complex) * Matrix.diagonal (fun i ↦ c * d i) *
        star (U : Matrix (Fin n) (Fin n) Complex) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma sortedEig_smul_nonneg {N_T : Nat} {c : Real} (hc : 0 ≤ c)
    {M : Matrix (Fin N_T) (Fin N_T) Complex} (hM : M.IsHermitian)
    (hA : (((c : Real) : Complex) • M).IsHermitian) (i : Fin N_T) :
    sortedEig (((c : Real) : Complex) • M) hA i = c * sortedEig M hM i := by
  obtain ⟨U, hUM⟩ := exists_unitary_sortedEig hM
  let μ : Fin (Fintype.card (Fin N_T)) → Real := fun k ↦ c * hM.eigenvalues₀ k
  have hμ : Antitone μ := fun _ _ hkl ↦ mul_le_mul_of_nonneg_left (hM.eigenvalues₀_antitone hkl) hc
  have hUA : ((c : Real) : Complex) • M = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
      Matrix.diagonal (fun j : Fin N_T ↦ (μ (j.cast (Fintype.card_fin N_T).symm) : Complex)) *
      star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
    conv_lhs => rw [hUM]
    rw [smul_conj_diagonal]
    congr 2; ext j
    simp [μ, sortedEig, Complex.ofReal_mul]
  exact congr_fun (eigenvalues₀_eq_of_eq_conj_diagonal hA μ hμ U hUA) _

private lemma smul_precoderCov_posSemidef {N_T : Nat}
    {R_P : Matrix (Fin N_T) (Fin N_T) Complex} (hRP : R_P.PosSemidef) (δ_S : Real) :
    ((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P)).PosSemidef := by
  refine hRP.smul ?_
  rw [← Complex.ofReal_inv, Complex.nonneg_iff]
  exact ⟨inv_nonneg.mpr (sq_nonneg δ_S), rfl⟩

private lemma smul_precoderCov_eigenvalues₀ {N_T : Nat}
    {R_P : Matrix (Fin N_T) (Fin N_T) Complex} (hRP : R_P.PosSemidef) (δ_S : Real) (i : Fin N_T) :
    (smul_precoderCov_posSemidef hRP δ_S).1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm) =
      (δ_S ^ 2)⁻¹ * sortedEig R_P hRP.isHermitian i := by
  have hc_nn : 0 ≤ (δ_S ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg δ_S)
  have h_inv_eq : (((δ_S ^ 2 : Real)⁻¹ : Complex)) = (((δ_S ^ 2)⁻¹ : Real) : Complex) :=
    (Complex.ofReal_inv (δ_S ^ 2)).symm
  simpa only [sortedEig, h_inv_eq] using
    sortedEig_smul_nonneg hc_nn hRP.isHermitian
      (by simpa only [h_inv_eq] using (smul_precoderCov_posSemidef hRP δ_S).isHermitian) i

/-- **Theorem 1 (Normalized sensing MSE lower bound):** for any positive-semidefinite transmit
precoder covariance `R_P` and positive-definite target covariance `R_{g_T}`, the normalized sensing
MSE is lower-bounded by `∑ i, (δ_S⁻² σ_{i,P} + σ_{i,g_T}⁻¹)⁻¹`. -/
theorem normalizedMse_ge_sum_sortedEig {N_T : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRgT : R_gT.PosDef) {δ_S : Real} (_hδ : δ_S ≠ 0) :
    ∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
          (sortedEig R_gT hRgT.isHermitian i) ≤
      normalizedMse R_P R_gT δ_S := by
  have hA := smul_precoderCov_posSemidef hRP δ_S
  have hBound := hA.trace_add_inv_ge_sum_eigenvalues₀ hRgT
  have hterm : ∀ i : Fin N_T,
      mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
        (sortedEig R_gT hRgT.isHermitian i) =
        (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm) +
          (hRgT.1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm))⁻¹)⁻¹ := by
    intro i
    rw [mseLowerBoundTerm_def, smul_precoderCov_eigenvalues₀ hRP δ_S i]
    rfl
  simp_rw [hterm]
  exact hBound

/-- **Theorem 1 (`N_R`-scaled sensing MSE lower bound):** for `N_R` receive antennas,
`sensingMse N_R R_P R_{g_T} δ_S ≥ N_R * ∑ i, (δ_S⁻² σ_{i,P} + σ_{i,g_T}⁻¹)⁻¹`. -/
theorem sensingMse_ge_sum_sortedEig (N_R : Nat) {N_T : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (N_R : Real) * ∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
          (sortedEig R_gT hRgT.isHermitian i) ≤
      sensingMse N_R R_P R_gT δ_S := by
  rw [sensingMse_eq_mul_normalizedMse]
  exact mul_le_mul_of_nonneg_left (normalizedMse_ge_sum_sortedEig hRP hRgT hδ) (Nat.cast_nonneg N_R)

/-- **Theorem 1 equality characterization:** equality holds in the MSE lower bound if and only if
there exists a unitary matrix `U` simultaneously diagonalizing `R_P` and `R_{g_T}` in descending
eigenvalue order (`U_P = U_{g_T}`). -/
theorem normalizedMse_eq_lowerBound_iff {N_T : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (normalizedMse R_P R_gT δ_S =
      ∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
          (sortedEig R_gT hRgT.isHermitian i)) ↔
      ∃ U : Matrix.unitaryGroup (Fin N_T) Complex,
        R_P = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
            Matrix.diagonal (fun i ↦ (sortedEig R_P hRP.isHermitian i : Complex)) *
            star (U : Matrix (Fin N_T) (Fin N_T) Complex) ∧
        R_gT = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
            Matrix.diagonal (fun i ↦ (sortedEig R_gT hRgT.isHermitian i : Complex)) *
            star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
  have hA := smul_precoderCov_posSemidef hRP δ_S
  have h_inv_eq : (((δ_S ^ 2 : Real)⁻¹ : Complex)) = (((δ_S ^ 2)⁻¹ : Real) : Complex) :=
    (Complex.ofReal_inv (δ_S ^ 2)).symm
  have heig := smul_precoderCov_eigenvalues₀ hRP δ_S
  have hiff := hA.trace_add_inv_eq_iff hRgT
  have hlhs_iff :
      (normalizedMse R_P R_gT δ_S =
        ∑ i : Fin N_T,
          mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
            (sortedEig R_gT hRgT.isHermitian i)) ↔
        (Complex.re (((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P) + R_gT⁻¹)⁻¹.trace) =
          ∑ i : Fin N_T,
            (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm) +
              (hRgT.1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm))⁻¹)⁻¹) := by
    simp only [normalizedMse_def, mseLowerBoundTerm_def, heig, sortedEig_def]
  rw [hlhs_iff, hiff]
  refine ⟨fun ⟨U, hUA, hUR⟩ ↦ ⟨U, ?_, hUR⟩, fun ⟨U, hUP, hUR⟩ ↦ ⟨U, ?_, hUR⟩⟩
  · have h1 := congrArg (fun M ↦ ((δ_S ^ 2 : Real) : Complex) • M) hUA
    have hmul_c : ((δ_S ^ 2 : Real) : Complex) * ((δ_S ^ 2 : Real)⁻¹ : Complex) = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ))
    rw [smul_smul, hmul_c, one_smul, smul_conj_diagonal] at h1
    refine h1.trans ?_
    congr 3; ext i
    rw [heig i, Complex.ofReal_mul, ← h_inv_eq, ← mul_assoc, hmul_c, one_mul]
  · conv_lhs => rw [hUP]
    rw [smul_conj_diagonal]
    congr 3; ext i
    rw [heig i, Complex.ofReal_mul, h_inv_eq]

/-- **Theorem 1 uniqueness under distinct target eigenvalues:** if `R_{g_T}` has strictly
decreasing eigenvalues and `U` diagonalizes `R_{g_T}` in descending order, then equality in the
MSE lower bound uniquely determines `R_P = U * diag(σ_{1,P}, ..., σ_{N_T,P}) * Uᴴ`. -/
theorem eq_conj_diagonal_of_normalizedMse_eq_of_strictAnti {N_T : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0)
    (hstrict : StrictAnti (sortedEig R_gT hRgT.isHermitian))
    (heq : normalizedMse R_P R_gT δ_S =
      ∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
          (sortedEig R_gT hRgT.isHermitian i))
    (U : Matrix.unitaryGroup (Fin N_T) Complex)
    (hU : R_gT = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
        Matrix.diagonal (fun i ↦ (sortedEig R_gT hRgT.isHermitian i : Complex)) *
        star (U : Matrix (Fin N_T) (Fin N_T) Complex)) :
    R_P = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
        Matrix.diagonal (fun i ↦ (sortedEig R_P hRP.isHermitian i : Complex)) *
        star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
  have hA := smul_precoderCov_posSemidef hRP δ_S
  have h_inv_eq : (((δ_S ^ 2 : Real)⁻¹ : Complex)) = (((δ_S ^ 2)⁻¹ : Real) : Complex) :=
    (Complex.ofReal_inv (δ_S ^ 2)).symm
  have heig := smul_precoderCov_eigenvalues₀ hRP δ_S
  have hstrict₀ : StrictAnti hRgT.1.eigenvalues₀ := by
    intro a b hab
    have hlt : a.cast (Fintype.card_fin N_T) < b.cast (Fintype.card_fin N_T) := hab
    have h1 := hstrict hlt
    have ha : (a.cast (Fintype.card_fin N_T)).cast (Fintype.card_fin N_T).symm = a := Fin.ext rfl
    have hb : (b.cast (Fintype.card_fin N_T)).cast (Fintype.card_fin N_T).symm = b := Fin.ext rfl
    simpa only [sortedEig, ha, hb] using h1
  have heq' : Complex.re (((((δ_S ^ 2 : Real)⁻¹ : Complex) • R_P) + R_gT⁻¹)⁻¹.trace) =
      ∑ i : Fin N_T,
        (hA.1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm) +
          (hRgT.1.eigenvalues₀ (i.cast (Fintype.card_fin N_T).symm))⁻¹)⁻¹ := by
    simpa only [normalizedMse_def, mseLowerBoundTerm_def, heig, sortedEig_def] using heq
  have hUA := hA.eq_conj_diagonal_of_trace_add_inv_eq_of_strictAnti hRgT hstrict₀ heq' U hU
  have h1 := congrArg (fun M ↦ ((δ_S ^ 2 : Real) : Complex) • M) hUA
  have hmul_c : ((δ_S ^ 2 : Real) : Complex) * ((δ_S ^ 2 : Real)⁻¹ : Complex) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ))
  rw [smul_smul, hmul_c, one_smul, smul_conj_diagonal] at h1
  refine h1.trans ?_
  congr 3; ext i
  rw [heig i, Complex.ofReal_mul, ← h_inv_eq, ← mul_assoc, hmul_c, one_mul]

end MseLowerBoundTheorem

/-! ### 2. Water-Filling Optimal Eigenvalues and Precoder (Eq. 14) -/

section WaterFillingOptimality

/-- Water-filling optimal precoder eigenvalue `σ*_i = [δ_S (ν - δ_S / σ_{i,g_T})]^+` with water
level `ν = 1 / √λ` (Eq. 14). -/
@[expose] noncomputable def waterFillingEig (δ_S ν σ_gT : Real) : Real :=
  max 0 (δ_S * (ν - δ_S / σ_gT))

/-- Definitional expansion of `waterFillingEig`. -/
theorem waterFillingEig_def (δ_S ν σ_gT : Real) :
    waterFillingEig δ_S ν σ_gT = max 0 (δ_S * (ν - δ_S / σ_gT)) :=
  rfl

/-- Every water-filling eigenvalue is nonnegative. -/
theorem waterFillingEig_nonneg (δ_S ν σ_gT : Real) :
    0 ≤ waterFillingEig δ_S ν σ_gT :=
  le_max_left 0 _

/-- When `0 < δ_S`, `0 < σ_gT`, and `σ_gT` is antitone, the water-filling eigenvalues
`waterFillingEig δ_S ν (σ_gT i)` are antitone in `i`. -/
theorem waterFillingEig_antitone {N_T : Nat} {δ_S ν : Real} (hδ : 0 < δ_S)
    {σ_gT : Fin N_T → Real} (hσ_pos : ∀ i, 0 < σ_gT i) (hσ_anti : Antitone σ_gT) :
    Antitone (fun i ↦ waterFillingEig δ_S ν (σ_gT i)) := by
  intro i j hij
  refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ hδ.le)
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left hδ.le (hσ_pos j) (hσ_anti hij)) ν

private lemma waterFilling_pointwise_kkt {δ_S ν σ_gT x : Real}
    (hδ : 0 < δ_S) (hν : 0 < ν) (hg : 0 < σ_gT) (hx : 0 ≤ x) :
    mseLowerBoundTerm δ_S (waterFillingEig δ_S ν σ_gT) σ_gT ≤
      mseLowerBoundTerm δ_S x σ_gT + ν⁻¹ ^ 2 * (x - waterFillingEig δ_S ν σ_gT) := by
  let xs := waterFillingEig δ_S ν σ_gT
  have hxs_nn : 0 ≤ xs := waterFillingEig_nonneg δ_S ν σ_gT
  have hden_x : 0 < (δ_S ^ 2)⁻¹ * x + σ_gT⁻¹ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.mpr (sq_nonneg δ_S)) hx) (inv_pos.mpr hg)
  have hden_xs : 0 < (δ_S ^ 2)⁻¹ * xs + σ_gT⁻¹ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.mpr (sq_nonneg δ_S)) hxs_nn) (inv_pos.mpr hg)
  let fx := mseLowerBoundTerm δ_S x σ_gT
  let fxs := mseLowerBoundTerm δ_S xs σ_gT
  have hfx_pos : 0 < fx := inv_pos.mpr hden_x
  have hfxs_pos : 0 < fxs := inv_pos.mpr hden_xs
  have hdiff : fx - fxs = -((δ_S ^ 2)⁻¹ * (x - xs)) * fx * fxs := by
    have h1 : fx * fxs * ((δ_S ^ 2)⁻¹ * xs + σ_gT⁻¹ - ((δ_S ^ 2)⁻¹ * x + σ_gT⁻¹)) = fx - fxs := by
      rw [mul_sub, mul_assoc fx fxs]
      have ha : fxs * ((δ_S ^ 2)⁻¹ * xs + σ_gT⁻¹) = 1 := inv_mul_cancel₀ hden_xs.ne'
      have hb : fx * ((δ_S ^ 2)⁻¹ * x + σ_gT⁻¹) = 1 := inv_mul_cancel₀ hden_x.ne'
      rw [ha, mul_one, mul_comm fx fxs, mul_assoc fxs fx, hb, mul_one]
    calc fx - fxs
        = fx * fxs * ((δ_S ^ 2)⁻¹ * xs + σ_gT⁻¹ - ((δ_S ^ 2)⁻¹ * x + σ_gT⁻¹)) := h1.symm
      _ = -((δ_S ^ 2)⁻¹ * (x - xs)) * fx * fxs := by ring
  have hid : fx - fxs + ν⁻¹ ^ 2 * (x - xs) =
      (x - xs) * (ν⁻¹ ^ 2 - (δ_S ^ 2)⁻¹ * fxs ^ 2) +
        (δ_S ^ 2)⁻¹ ^ 2 * (x - xs) ^ 2 * fx * fxs ^ 2 := by
    have hfx_eq : fxs + (fx - fxs) = fx := by ring
    have h1 : fx - fxs + ν⁻¹ ^ 2 * (x - xs) =
        -((δ_S ^ 2)⁻¹ * (x - xs)) * (fxs + (fx - fxs)) * fxs + ν⁻¹ ^ 2 * (x - xs) := by
      rw [hfx_eq, hdiff]
    rw [h1, hdiff]
    ring
  have hterm2 : 0 ≤ (δ_S ^ 2)⁻¹ ^ 2 * (x - xs) ^ 2 * fx * fxs ^ 2 := by positivity
  have hterm1 : 0 ≤ (x - xs) * (ν⁻¹ ^ 2 - (δ_S ^ 2)⁻¹ * fxs ^ 2) := by
    rcases le_or_gt 0 (δ_S * (ν - δ_S / σ_gT)) with hact | hinact
    · have hxs_eq : xs = δ_S * (ν - δ_S / σ_gT) := max_eq_right hact
      have hden_eq : (δ_S ^ 2)⁻¹ * xs + σ_gT⁻¹ = ν / δ_S := by
        rw [hxs_eq]; field_simp [hδ.ne', hg.ne']; ring
      have hfxs_eq : fxs = δ_S / ν := by
        dsimp only [fxs, mseLowerBoundTerm]; rw [hden_eq, inv_div]
      have hzero : ν⁻¹ ^ 2 - (δ_S ^ 2)⁻¹ * fxs ^ 2 = 0 := by
        rw [hfxs_eq]; field_simp [hδ.ne', hν.ne']; ring
      rw [hzero, mul_zero]
    · have hxs_eq : xs = 0 := max_eq_left hinact.le
      have hfxs_eq : fxs = σ_gT := by
        dsimp only [fxs]; rw [hxs_eq]; exact mseLowerBoundTerm_zero_left _ _
      have hnu_lt : ν < δ_S / σ_gT := by
        have h1 : ν - δ_S / σ_gT < 0 :=
          (mul_neg_iff.mp hinact).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt.mpr hδ.le))
        linarith
      have hσ_lt : σ_gT < δ_S / ν := by
        rw [lt_div_iff₀ hν]
        have := (lt_div_iff₀ hg).mp hnu_lt
        linarith
      have hsq_lt : (δ_S ^ 2)⁻¹ * σ_gT ^ 2 ≤ ν⁻¹ ^ 2 := by
        have h1 : σ_gT ^ 2 ≤ (δ_S / ν) ^ 2 := pow_le_pow_left₀ hg.le hσ_lt.le 2
        have h2 : (δ_S ^ 2)⁻¹ * σ_gT ^ 2 ≤ (δ_S ^ 2)⁻¹ * (δ_S / ν) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg δ_S))
        have h3 : (δ_S ^ 2)⁻¹ * (δ_S / ν) ^ 2 = ν⁻¹ ^ 2 := by
          field_simp [hδ.ne', hν.ne']
        linarith
      refine mul_nonneg (by linarith) ?_
      rw [hfxs_eq]; linarith
  change fxs ≤ fx + ν⁻¹ ^ 2 * (x - xs)
  linarith

/-- **Water-filling KKT optimality:** for `0 < δ_S`, water level `ν > 0`, and positive target
eigenvalues `σ_{g_T}`, the water-filling eigenvalues `σ*_i = waterFillingEig δ_S ν (σ_{g_T} i)`
minimize `∑ i, (δ_S⁻² σ_i + σ_{i,g_T}⁻¹)⁻¹` over all nonnegative eigenvalue allocations
`σ : Fin N_T → Real` satisfying `∑ i, σ i ≤ ∑ i, σ*_i`. -/
theorem waterFilling_sum_inv_le {N_T : Nat} {δ_S ν : Real} (hδ : 0 < δ_S) (hν : 0 < ν)
    {σ_gT σ : Fin N_T → Real} (hg : ∀ i, 0 < σ_gT i) (hσ : ∀ i, 0 ≤ σ i)
    (hbudget : ∑ i : Fin N_T, σ i ≤ ∑ i : Fin N_T, waterFillingEig δ_S ν (σ_gT i)) :
    ∑ i : Fin N_T, mseLowerBoundTerm δ_S (waterFillingEig δ_S ν (σ_gT i)) (σ_gT i) ≤
      ∑ i : Fin N_T, mseLowerBoundTerm δ_S (σ i) (σ_gT i) := by
  have hsum : ∑ i : Fin N_T, mseLowerBoundTerm δ_S (waterFillingEig δ_S ν (σ_gT i)) (σ_gT i) ≤
      ∑ i : Fin N_T,
        (mseLowerBoundTerm δ_S (σ i) (σ_gT i) +
          ν⁻¹ ^ 2 * (σ i - waterFillingEig δ_S ν (σ_gT i))) :=
    Finset.sum_le_sum fun i _ ↦ waterFilling_pointwise_kkt hδ hν (hg i) (hσ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hnonpos : ν⁻¹ ^ 2 * (∑ i, σ i - ∑ i, waterFillingEig δ_S ν (σ_gT i)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hbudget)
  linarith

/-- Unconstrained sensing-optimal precoder `P* = U * diag(√σ*_1, ..., √σ*_{N_T})` (Eq. 14). -/
noncomputable def waterFillingPrecoder {N_T : Nat}
    (U : Matrix.unitaryGroup (Fin N_T) Complex) (σ_star : Fin N_T → Real) :
    Matrix (Fin N_T) (Fin N_T) Complex :=
  (U : Matrix (Fin N_T) (Fin N_T) Complex) *
    Matrix.diagonal (fun i ↦ ((Real.sqrt (σ_star i) : Real) : Complex))

/-- **Global optimality of the water-filling precoder for Problem (12):** when `U` diagonalizes
`R_{g_T}` in descending eigenvalue order and `σ*_i = waterFillingEig δ_S ν (sortedEig R_{g_T} i)`
with total power `P_T = ∑ i, σ*_i`, the precoder `P* = waterFillingPrecoder U σ*` achieves
`Re(Tr(P* P*ᴴ)) = P_T`, attains equality in Theorem 1, and globally minimizes both `normalizedMse`
and `sensingMse` over all positive-semidefinite covariances `R_P` with `Re(Tr(R_P)) ≤ P_T`. -/
theorem waterFillingPrecoder_optimal (N_R : Nat) {N_T : Nat}
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hRgT : R_gT.PosDef)
    {δ_S ν : Real} (hδ : 0 < δ_S) (hν : 0 < ν)
    (U : Matrix.unitaryGroup (Fin N_T) Complex)
    (hU : R_gT = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
        Matrix.diagonal (fun i ↦ (sortedEig R_gT hRgT.isHermitian i : Complex)) *
        star (U : Matrix (Fin N_T) (Fin N_T) Complex)) :
    let σ_star : Fin N_T → Real :=
      fun i ↦ waterFillingEig δ_S ν (sortedEig R_gT hRgT.isHermitian i)
    let P_star := waterFillingPrecoder U σ_star
    precoderCov P_star = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
        Matrix.diagonal (fun i ↦ (σ_star i : Complex)) *
        star (U : Matrix (Fin N_T) (Fin N_T) Complex) ∧
      Complex.re ((precoderCov P_star).trace) = ∑ i : Fin N_T, σ_star i ∧
      normalizedMse (precoderCov P_star) R_gT δ_S =
        ∑ i : Fin N_T, mseLowerBoundTerm δ_S (σ_star i) (sortedEig R_gT hRgT.isHermitian i) ∧
      ∀ {R_P : Matrix (Fin N_T) (Fin N_T) Complex}, R_P.PosSemidef →
        Complex.re R_P.trace ≤ ∑ i : Fin N_T, σ_star i →
          normalizedMse (precoderCov P_star) R_gT δ_S ≤ normalizedMse R_P R_gT δ_S ∧
          sensingMse N_R (precoderCov P_star) R_gT δ_S ≤ sensingMse N_R R_P R_gT δ_S := by
  intro σ_star P_star
  have hcov : precoderCov P_star = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
      Matrix.diagonal (fun i ↦ (σ_star i : Complex)) *
      star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
    rw [precoderCov_def]
    dsimp only [P_star, waterFillingPrecoder]
    rw [Matrix.conjTranspose_mul]
    have hdiag :
        Matrix.diagonal (fun i : Fin N_T ↦ ((Real.sqrt (σ_star i) : Real) : Complex)) *
          (Matrix.diagonal (fun i : Fin N_T ↦ ((Real.sqrt (σ_star i) : Real) : Complex)))ᴴ =
          Matrix.diagonal (fun i ↦ (σ_star i : Complex)) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          ↓reduceIte, Complex.star_def]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1
          exact Real.mul_self_sqrt (waterFillingEig_nonneg _ _ _)
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
    calc (U : Matrix (Fin N_T) (Fin N_T) Complex) *
          Matrix.diagonal (fun i ↦ ((Real.sqrt (σ_star i) : Real) : Complex)) *
          ((Matrix.diagonal (fun i ↦ ((Real.sqrt (σ_star i) : Real) : Complex)))ᴴ *
            (U : Matrix (Fin N_T) (Fin N_T) Complex)ᴴ)
        = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
            (Matrix.diagonal (fun i ↦ ((Real.sqrt (σ_star i) : Real) : Complex)) *
              (Matrix.diagonal
                (fun i ↦ ((Real.sqrt (σ_star i) : Real) : Complex)))ᴴ) *
            star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
              simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
      _ = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
            Matrix.diagonal (fun i ↦ (σ_star i : Complex)) *
            star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by rw [hdiag]
  have htr : Complex.re ((precoderCov P_star).trace) = ∑ i : Fin N_T, σ_star i := by
    rw [hcov, Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hσ_anti : Antitone σ_star :=
    waterFillingEig_antitone hδ (sortedEig_pos hRgT) (sortedEig_antitone R_gT hRgT.isHermitian)
  have heig_star : sortedEig (precoderCov P_star) (posSemidef_precoderCov P_star).isHermitian =
      σ_star := by
    ext i
    exact congr_fun (eigenvalues₀_eq_of_eq_conj_diagonal
      (posSemidef_precoderCov P_star).isHermitian
      (fun k ↦ σ_star (k.cast (Fintype.card_fin N_T)))
      (fun _ _ h ↦ hσ_anti h) U (by
        refine hcov.trans ?_; congr 2)) _
  have hmse_eq : normalizedMse (precoderCov P_star) R_gT δ_S =
      ∑ i : Fin N_T, mseLowerBoundTerm δ_S (σ_star i) (sortedEig R_gT hRgT.isHermitian i) := by
    have h1 := (normalizedMse_eq_lowerBound_iff
      (posSemidef_precoderCov P_star) hRgT hδ.ne').mpr ⟨U, by rw [heig_star]; exact hcov, hU⟩
    rw [heig_star] at h1; exact h1
  refine ⟨hcov, htr, hmse_eq, fun {R_P} hRP hbudget ↦ ?_⟩
  have hsum_RP : ∑ i : Fin N_T, sortedEig R_P hRP.isHermitian i = Complex.re R_P.trace := by
    have htr_eq : Complex.re R_P.trace = ∑ i, hRP.isHermitian.eigenvalues i := by
      simpa [Matrix.trace] using congrArg Complex.re hRP.isHermitian.trace_eq_sum_eigenvalues
    rw [htr_eq]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_T)))
    refine Finset.sum_bij (fun i _ ↦ e (i.cast (Fintype.card_fin N_T).symm))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj (Fin.cast_injective _ (e.injective h))))
      (fun j _ ↦ ⟨(e.symm j).cast (Fintype.card_fin N_T), Finset.mem_univ _, by
        ext; simp⟩)
      (fun i _ ↦ (hRP.isHermitian.eigenvalues_apply_equivOfCardEq _).symm)
  have hopt_norm : normalizedMse (precoderCov P_star) R_gT δ_S ≤ normalizedMse R_P R_gT δ_S := by
    rw [hmse_eq]
    exact (waterFilling_sum_inv_le hδ hν (sortedEig_pos hRgT) (sortedEig_nonneg hRP)
      (hsum_RP.trans_le hbudget)).trans (normalizedMse_ge_sum_sortedEig hRP hRgT hδ.ne')
  refine ⟨hopt_norm, ?_⟩
  rw [sensingMse_eq_mul_normalizedMse, sensingMse_eq_mul_normalizedMse]
  exact mul_le_mul_of_nonneg_left hopt_norm (Nat.cast_nonneg N_R)

end WaterFillingOptimality

/-! ### 3. Rank-Deficient MSE Lower Bound (Eq. 15 & Corollary 1) -/

section RankDeficiencyLowerBound

/-- Exact rank identity `rank(R_P) = rank(P * Pᴴ) = rank(P)` (Eq. 15). -/
theorem rank_precoderCov_eq {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex) :
    (precoderCov P).rank = P.rank :=
  Matrix.rank_self_mul_conjTranspose P

/-- Upper bound `rank(R_P) ≤ min K N_T` when re-using a `K`-user communication precoder (Eq. 15).
-/
theorem rank_precoderCov_le {N_T K : Nat} (P : Matrix (Fin N_T) (Fin K) Complex) :
    (precoderCov P).rank ≤ min K N_T := by
  rw [rank_precoderCov_eq]
  exact le_min (Matrix.rank_le_width P) (Matrix.rank_le_height P)

/-- If `R_P` is positive semidefinite of rank at most `K`, then its descending eigenvalues at all
indices `i ≥ K` vanish (`σ_{i,P} = 0` for `K < i ≤ N_T`). -/
theorem sortedEig_eq_zero_of_rank_le {N_T K : Nat}
    {R_P : Matrix (Fin N_T) (Fin N_T) Complex} (hRP : R_P.PosSemidef)
    (hRank : R_P.rank ≤ K) {i : Fin N_T} (hi : K ≤ i.val) :
    sortedEig R_P hRP.isHermitian i = 0 := by
  classical
  by_contra hne
  have hpos_i : 0 < sortedEig R_P hRP.isHermitian i :=
    lt_of_le_of_ne (sortedEig_nonneg hRP i) (Ne.symm hne)
  have hpos_le : ∀ j : Fin N_T, j.val ≤ i.val → sortedEig R_P hRP.isHermitian j ≠ 0 := by
    intro j hj
    exact (lt_of_lt_of_le hpos_i (sortedEig_antitone R_P hRP.isHermitian hj)).ne'
  let S : Finset (Fin (Fintype.card (Fin N_T))) :=
    Finset.univ.filter fun k ↦ hRP.isHermitian.eigenvalues₀ k ≠ 0
  have hsub :
      (Finset.univ.filter fun j : Fin N_T ↦ j.val ≤ i.val).map
        ⟨fun j : Fin N_T ↦ j.cast (Fintype.card_fin N_T).symm, Fin.cast_injective _⟩ ⊆ S := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpos_le j (Finset.mem_filter.mp hj).2⟩
  have hcard_le : i.val + 1 ≤ R_P.rank := by
    have h1 : (Finset.univ.filter fun j : Fin N_T ↦ j.val ≤ i.val).card = i.val + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin N_T ↦ j.val ≤ i.val).card =
          (Finset.univ : Finset (Fin (i.val + 1))).card :=
        Finset.card_bij (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun r _ ↦ ⟨⟨r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.isLt⟩, Fin.ext rfl⟩)
      simpa using hbij
    have h2 : S.card = R_P.rank := by
      rw [hRP.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_T)))
      refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
      · rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hRP.isHermitian.eigenvalues_apply_equivOfCardEq k]
        exact hk.2
      · rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h_eq := hRP.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j)
        rw [e.apply_symm_apply] at h_eq
        rw [← h_eq]
        exact hj.2
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_map, h1, h2] at h3
    exact h3
  omega

private lemma sum_split_rank_term {N_T K : Nat} (hK : K ≤ N_T)
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRank : R_P.rank ≤ K) (hRgT : R_gT.PosDef) (δ_S : Real) :
    (∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian i)
          (sortedEig R_gT hRgT.isHermitian i)) =
      (∑ k : Fin K,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian (k.castLE hK))
          (sortedEig R_gT hRgT.isHermitian (k.castLE hK))) +
        ∑ r : Fin (N_T - K),
          sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩ := by
  let e : Fin K ⊕ Fin (N_T - K) ≃ Fin N_T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hK))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have he : e (Sum.inr r) = ⟨K + r.val, by omega⟩ := by
    ext; simp [e, finSumFinEquiv]
  rw [he, sortedEig_eq_zero_of_rank_le hRP hRank (by simp), mseLowerBoundTerm_zero_left]

/-- **Corollary 1 (Normalized rank-deficient MSE lower bound):** when `rank(R_P) ≤ K` with
`K ≤ N_T`, the `N_T - K` zero eigenvalues of `R_P` contribute the irreducible tail
`∑_{i = K + 1}^{N_T} σ_{i,g_T}` to the normalized sensing MSE lower bound. -/
theorem rankDeficient_normalizedMse_ge {N_T K : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRank : R_P.rank ≤ K) (hK : K ≤ N_T)
    (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (∑ k : Fin K,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian (k.castLE hK))
          (sortedEig R_gT hRgT.isHermitian (k.castLE hK))) +
      (∑ r : Fin (N_T - K),
        sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩) ≤
      normalizedMse R_P R_gT δ_S := by
  rw [← sum_split_rank_term hK hRP hRank hRgT δ_S]
  exact normalizedMse_ge_sum_sortedEig hRP hRgT hδ

/-- **Corollary 1 (`N_R`-scaled rank-deficient MSE lower bound).** -/
theorem rankDeficient_sensingMse_ge (N_R : Nat) {N_T K : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRank : R_P.rank ≤ K) (hK : K ≤ N_T)
    (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (N_R : Real) *
      ((∑ k : Fin K,
          mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian (k.castLE hK))
            (sortedEig R_gT hRgT.isHermitian (k.castLE hK))) +
        ∑ r : Fin (N_T - K),
          sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩) ≤
      sensingMse N_R R_P R_gT δ_S := by
  rw [sensingMse_eq_mul_normalizedMse]
  exact mul_le_mul_of_nonneg_left (rankDeficient_normalizedMse_ge hRP hRank hK hRgT hδ)
    (Nat.cast_nonneg N_R)

/-- **Corollary 1 equality characterization (`U_P = U_{g_T}`).** -/
theorem rankDeficient_normalizedMse_eq_iff {N_T K : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRank : R_P.rank ≤ K) (hK : K ≤ N_T)
    (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) :
    (normalizedMse R_P R_gT δ_S =
      (∑ k : Fin K,
          mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian (k.castLE hK))
            (sortedEig R_gT hRgT.isHermitian (k.castLE hK))) +
        ∑ r : Fin (N_T - K),
          sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩) ↔
      ∃ U : Matrix.unitaryGroup (Fin N_T) Complex,
        R_P = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
            Matrix.diagonal (fun i ↦ (sortedEig R_P hRP.isHermitian i : Complex)) *
            star (U : Matrix (Fin N_T) (Fin N_T) Complex) ∧
        R_gT = (U : Matrix (Fin N_T) (Fin N_T) Complex) *
            Matrix.diagonal (fun i ↦ (sortedEig R_gT hRgT.isHermitian i : Complex)) *
            star (U : Matrix (Fin N_T) (Fin N_T) Complex) := by
  rw [← sum_split_rank_term hK hRP hRank hRgT δ_S]
  exact normalizedMse_eq_lowerBound_iff hRP hRgT hδ

/-- **Strict positive MSE floor for rank-deficient precoders (`1 ≤ K < N_T`):** when `0 < K < N_T`
and `R_P.rank ≤ K`, the irreducible target-eigenvalue tail `∑_{i = K + 1}^{N_T} σ_{i,g_T}` is
strictly positive, and `normalizedMse R_P R_{g_T} δ_S` (as well as `sensingMse`) stays strictly
above this floor for every finite-power precoder. -/
theorem rankDeficient_mse_strict_pos_gap (N_R : Nat) {N_T K : Nat}
    {R_P R_gT : Matrix (Fin N_T) (Fin N_T) Complex}
    (hRP : R_P.PosSemidef) (hRank : R_P.rank ≤ K) (hKpos : 0 < K) (hK : K < N_T)
    (hRgT : R_gT.PosDef) {δ_S : Real} (hδ : δ_S ≠ 0) (hNR : 0 < N_R) :
    let tailFloor : Real := ∑ r : Fin (N_T - K),
      sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩
    0 < tailFloor ∧
      tailFloor < normalizedMse R_P R_gT δ_S ∧
      (N_R : Real) * tailFloor < sensingMse N_R R_P R_gT δ_S := by
  intro tailFloor
  have hsub : 0 < N_T - K := Nat.sub_pos_of_lt hK
  have : Nonempty (Fin (N_T - K)) := ⟨⟨0, hsub⟩⟩
  have htail_pos : 0 < tailFloor :=
    Finset.sum_pos (fun r _ ↦ sortedEig_pos hRgT _) Finset.univ_nonempty
  have hnorm_gt : tailFloor < normalizedMse R_P R_gT δ_S := by
    have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
    have hhead_pos : 0 < ∑ k : Fin K,
        mseLowerBoundTerm δ_S (sortedEig R_P hRP.isHermitian (k.castLE hK.le))
          (sortedEig R_gT hRgT.isHermitian (k.castLE hK.le)) := by
      refine Finset.sum_pos (fun k _ ↦ inv_pos.mpr ?_) Finset.univ_nonempty
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg δ_S)) (sortedEig_nonneg hRP _))
        (inv_pos.mpr (sortedEig_pos hRgT _))
    have h0 := rankDeficient_normalizedMse_ge hRP hRank hK.le hRgT hδ
    dsimp only [tailFloor] at *; linarith
  refine ⟨htail_pos, hnorm_gt, ?_⟩
  rw [sensingMse_eq_mul_normalizedMse]
  exact mul_lt_mul_of_pos_left hnorm_gt (Nat.cast_pos.mpr hNR)

end RankDeficiencyLowerBound

/-! ### 4. Asymptotic High-Power Limits (Eqs. 17-18) and DoF-Completed Bound (Eq. 22) -/

section AsymptoticLowerBoundsAndDoF

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → Real → Real} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h0 : (0 : Real) = 0 + 0 := (add_zero 0).symm
    rw [h0]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_mseLowerBoundTerm_zero {δ_S σ_gT : Real} (hδ : δ_S ≠ 0) (_hg : 0 < σ_gT)
    {u : Real → Real} (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t ↦ mseLowerBoundTerm δ_S (u t) σ_gT) Filter.atTop (nhds 0) := by
  have hc : 0 < (δ_S ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hδ)
  have hden : Filter.Tendsto (fun t ↦ (δ_S ^ 2)⁻¹ * u t + σ_gT⁻¹) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (hu.const_mul_atTop hc) tendsto_const_nhds
  exact hden.inv_tendsto_atTop

/-- **Full-rank high-power limit (Eq. 17):** when all `N_T` eigenvalues `σ_{i,P}(t)` grow without
bound as `t → ∞`, the full-rank MSE lower bound converges to `0`. -/
theorem tendsto_fullRank_lowerBound_zero {N_T : Nat}
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hRgT : R_gT.PosDef)
    {δ_S : Real} (hδ : δ_S ≠ 0) {σ : Real → Fin N_T → Real}
    (hσ : ∀ i : Fin N_T, Filter.Tendsto (fun t ↦ σ t i) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun t ↦ ∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (σ t i) (sortedEig R_gT hRgT.isHermitian i))
      Filter.atTop (nhds 0) :=
  tendsto_sum_finset Finset.univ fun i _ ↦
    tendsto_mseLowerBoundTerm_zero hδ (sortedEig_pos hRgT i) (hσ i)

/-- **Rank-deficient high-power limit (Eq. 18):** when `K ≤ N_T` and the `K` active eigenvalues
`σ_{k,P}(t)` grow without bound while the remaining `N_T - K` eigenvalues vanish, the MSE lower
bound converges to `∑_{i = K + 1}^{N_T} σ_{i,g_T}` (strictly positive when `K < N_T`). -/
theorem tendsto_rankDeficient_lowerBound {N_T K : Nat} (hK : K ≤ N_T)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hRgT : R_gT.PosDef)
    {δ_S : Real} (hδ : δ_S ≠ 0) {σ : Real → Fin K → Real}
    (hσ : ∀ k : Fin K, Filter.Tendsto (fun t ↦ σ t k) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun t ↦
        (∑ k : Fin K,
            mseLowerBoundTerm δ_S (σ t k) (sortedEig R_gT hRgT.isHermitian (k.castLE hK))) +
          ∑ r : Fin (N_T - K),
            sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩)
      Filter.atTop
      (nhds (∑ r : Fin (N_T - K),
        sortedEig R_gT hRgT.isHermitian ⟨K + r.val, by omega⟩)) := by
  have hhead : Filter.Tendsto
      (fun t ↦ ∑ k : Fin K,
        mseLowerBoundTerm δ_S (σ t k) (sortedEig R_gT hRgT.isHermitian (k.castLE hK)))
      Filter.atTop (nhds 0) :=
    tendsto_sum_finset Finset.univ fun k _ ↦
      tendsto_mseLowerBoundTerm_zero hδ (sortedEig_pos hRgT _) (hσ k)
  simpa using hhead.add tendsto_const_nhds

/-- **DoF-completed sensing MSE lower bound (Section IV, Eq. 22):** for an augmented precoder
`P̂ = [P  P_A]` with covariance `R_{P̂} = P * Pᴴ + P_A * P_Aᴴ`, the augmented sensing MSE is
lower-bounded by `N_R * ∑_{i = 1}^{N_T} (δ_S⁻² σ_{i,P̂} + σ_{i,g_T}⁻¹)⁻¹`. -/
theorem augmented_sensingMse_ge_sum_sortedEig (N_R : Nat) {N_T K : Nat}
    (P : Matrix (Fin N_T) (Fin K) Complex)
    (P_A : Matrix (Fin N_T) (Fin (N_T - K)) Complex)
    {R_gT : Matrix (Fin N_T) (Fin N_T) Complex} (hRgT : R_gT.PosDef)
    {δ_S : Real} (hδ : δ_S ≠ 0) :
    let hRPhat := augmentedPrecoder_posSemidef P P_A
    (N_R : Real) * ∑ i : Fin N_T,
        mseLowerBoundTerm δ_S (sortedEig (P * Pᴴ + P_A * P_Aᴴ) hRPhat.isHermitian i)
          (sortedEig R_gT hRgT.isHermitian i) ≤
      augmentedMse N_R (P * Pᴴ + P_A * P_Aᴴ) R_gT δ_S := by
  intro hRPhat
  have heq : augmentedMse N_R (P * Pᴴ + P_A * P_Aᴴ) R_gT δ_S =
      sensingMse N_R (P * Pᴴ + P_A * P_Aᴴ) R_gT δ_S := by
    rw [sensingMse_eq_mul_normalizedMse, augmentedMse_def, normalizedMse_def]
  rw [heq]
  exact sensingMse_ge_sum_sortedEig N_R hRPhat hRgT hδ

end AsymptoticLowerBoundsAndDoF

end Papers.arxiv_2203_06409

end
