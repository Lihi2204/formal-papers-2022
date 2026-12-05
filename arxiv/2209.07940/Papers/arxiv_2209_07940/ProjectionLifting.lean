module

public import Papers.arxiv_2209_07940.PlayerAlgebra
public import Papers.arxiv_2209_07940.SpectralBound

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, "Connes implies Tsirelson:
   a simple proof", arXiv:2209.07940, https://arxiv.org/abs/2209.07940. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Ultraproduct Projection and Representation Lifting

Formalizes Proposition `\ref{LIFTING-PROBLEM}` (Section 3, `Ingredients.tex`) of Alexander Frei's
*"Connes implies Tsirelson: a simple proof"* (`arXiv:2209.07940`): the Kim--Paulsen--Schafhauser
lifting theorem from the tracial matrix ultraproduct $M^\omega = \ell^\infty(M) / c_\omega$ to
$\ell^\infty(M)$ for positive contractions, pairwise-orthogonal projections, complete PVMs, and
both non-unital and unital $*$-homomorphisms out of $C^*(\mathbb{Z}/m)$ and $C^*(X \mid m)$.

## Main declarations

- `Papers.«arxiv-2209.07940».exists_posContraction_lift_of_ultraproduct`: lifting any positive
  contraction from $M^\omega$ to $\ell^\infty(M)$.
- `Papers.«arxiv-2209.07940».exists_orthoProj_lift_of_ultraproduct`: lifting any finite family of
  pairwise-orthogonal $*$-projections from $M^\omega$ to $\ell^\infty(M)$.
- `Papers.«arxiv-2209.07940».exists_completePVM_lift_of_ultraproduct`: lifting any complete PVM
  from $M^\omega$ to $\ell^\infty(M)$.
- `Papers.«arxiv-2209.07940».exists_cyclicPVMAlgebra_nonUnital_lift_of_ultraproduct`,
  `Papers.«arxiv-2209.07940».exists_cyclicPVMAlgebra_lift_of_ultraproduct`: lifting non-unital and
  unital $*$-homomorphisms $C^*(\mathbb{Z}/m) \to M^\omega$ to $\ell^\infty(M)$.
- `Papers.«arxiv-2209.07940».exists_playerAlgebra_nonUnital_lift_of_ultraproduct`,
  `Papers.«arxiv-2209.07940».exists_playerAlgebra_lift_of_ultraproduct`: lifting non-unital and
  unital $*$-homomorphisms $C^*(X \mid m) \to M^\omega$ to $\ell^\infty(M)$.

## Source correspondence

- `Ingredients.tex`, Section 3, Proposition `\ref{LIFTING-PROBLEM}`.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators CStarAlgebra ComplexOrder Matrix Topology

namespace Papers.arxiv_2209_07940

open CStarAlgebra

section PositiveContractionLift

private def clampUnitMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  let hS := isHermitian_symmPart x
  unitaryDiag (hS.eigenvectorUnitary : Matrix n n ℂ) (fun i ↦ max 0 (min (hS.eigenvalues i) 1))

private lemma clampUnitMatrix_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : 0 ≤ clampUnitMatrix x :=
  unitaryDiag_nonneg (Matrix.mem_unitaryGroup_iff'.mp (isHermitian_symmPart x).eigenvectorUnitary.2)
    fun _ ↦ le_max_left _ _

private lemma clampUnitMatrix_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : clampUnitMatrix x ≤ 1 :=
  unitaryDiag_le_one
    (Matrix.mem_unitaryGroup_iff'.mp (isHermitian_symmPart x).eigenvectorUnitary.2)
    (Matrix.mem_unitaryGroup_iff.mp (isHermitian_symmPart x).eigenvectorUnitary.2)
    fun _ ↦ max_le zero_le_one (min_le_right _ _)

private lemma norm_clampUnitMatrix_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : ‖clampUnitMatrix x‖ ≤ 1 :=
  cstarMatrix_norm_le_one_of_nonneg_of_le_one (clampUnitMatrix_nonneg x)
    (clampUnitMatrix_le_one x)

private lemma normalizedTrace_re_eq {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) ℂ) :
    (CStarMatrix.normalizedTrace k M).re =
      (k : ℝ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace.re := by
  rw [CStarMatrix.normalizedTrace_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]

private lemma matrixUltraproductQuotHom_eq_zero_iff (ω : Ultrafilter ℕ) (a : MatrixSeqAlgebra) :
    matrixUltraproductQuotHom ω a = 0 ↔ a ∈ tracialNullIdeal ω := by
  change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (tracialNullIdeal ω) a = 0 ↔
    a ∈ tracialNullIdeal ω
  rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := tracialNullIdeal ω)

private lemma normalizedTrace_clampUnitMatrix_diff_le {k : ℕ} [NeZero k]
    {A B : CStarMatrix (Fin k) (Fin k) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (CStarMatrix.normalizedTrace k
      (star (A - clampUnitMatrix A) * (A - clampUnitMatrix A))).re ≤
    (CStarMatrix.normalizedTrace k
      (star (A + B - 1) * (A + B - 1))).re := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsaA : IsSelfAdjoint A :=
    (CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero.mp hA).1
  let hS := isHermitian_symmPart A
  let U : Matrix (Fin k) (Fin k) ℂ := hS.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
  have ha_symm : symmPart A = A := symmPart_eq_of_isSelfAdjoint hsaA
  have hS_eq : CStarMatrix.ofMatrix.symm A = CStarMatrix.ofMatrix.symm (symmPart A) := by
    rw [ha_symm]
  have hA_diag : A = unitaryDiag U hS.eigenvalues := by
    calc A = CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (symmPart A)) := by
          rw [← hS_eq, Equiv.apply_symm_apply]
      _ = unitaryDiag U hS.eigenvalues := unitaryDiag_spectral_eq hS
  have hlhs_eq :
      (CStarMatrix.normalizedTrace k
        (star (A - clampUnitMatrix A) * (A - clampUnitMatrix A))).re =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (hS.eigenvalues i - max 0 (min (hS.eigenvalues i) 1)) ^ 2 := by
    have hclamp : clampUnitMatrix A =
        unitaryDiag U (fun i ↦ max 0 (min (hS.eigenvalues i) 1)) := rfl
    have hsub : A - clampUnitMatrix A =
        unitaryDiag U (fun i ↦ hS.eigenvalues i - max 0 (min (hS.eigenvalues i) 1)) := by
      conv_lhs =>
        rw [hclamp]
        arg 1
        rw [hA_diag]
      rw [unitaryDiag_sub]
    have hprod : star (A - clampUnitMatrix A) * (A - clampUnitMatrix A) =
        unitaryDiag U (fun i ↦ (hS.eigenvalues i - max 0 (min (hS.eigenvalues i) 1)) ^ 2) := by
      rw [hsub, unitaryDiag_star, unitaryDiag_mul hUl]
      congr 1
      funext i
      ring
    rw [hprod, normalizedTrace_re_eq]
    congr 1
    have hdiag_eq :
        (CStarMatrix.ofMatrix.symm
          (unitaryDiag U (fun r ↦
            (hS.eigenvalues r - max 0 (min (hS.eigenvalues r) 1)) ^ 2))).trace =
        (Matrix.diagonal (fun r ↦
          (((hS.eigenvalues r - max 0 (min (hS.eigenvalues r) 1)) ^ 2 : ℝ) : ℂ))).trace := by
      rw [ofMatrix_symm_unitaryDiag]
      rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc _ Uᴴ U, hUl,
        Matrix.mul_one]
    rw [hdiag_eq, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  let E : Matrix (Fin k) (Fin k) ℂ := CStarMatrix.ofMatrix.symm (A + B - 1)
  let F : Matrix (Fin k) (Fin k) ℂ := Uᴴ * E * U
  have hrhs_eq :
      (CStarMatrix.normalizedTrace k (star (A + B - 1) * (A + B - 1))).re =
      (k : ℝ)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, ‖F j i‖ ^ 2 := by
    have hE2 : CStarMatrix.ofMatrix.symm (star (A + B - 1) * (A + B - 1)) =
        U * (Fᴴ * F) * Uᴴ := by
      have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2
      have hFh : Fᴴ = Uᴴ * Eᴴ * U := by
        simp only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      change Eᴴ * E = U * (Fᴴ * F) * Uᴴ
      rw [hFh]
      calc Eᴴ * E
          = (U * Uᴴ) * Eᴴ * (U * Uᴴ) * E * (U * Uᴴ) := by
              rw [hUr, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        _ = U * (Uᴴ * Eᴴ * U * (Uᴴ * E * U)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
    have htr_F :
        (CStarMatrix.ofMatrix.symm (star (A + B - 1) * (A + B - 1))).trace = (Fᴴ * F).trace := by
      rw [hE2, Matrix.mul_assoc U (Fᴴ * F) Uᴴ]
      rw [Matrix.trace_mul_comm U ((Fᴴ * F) * Uᴴ), Matrix.mul_assoc (Fᴴ * F) Uᴴ U, hUl,
        Matrix.mul_one]
    rw [normalizedTrace_re_eq, htr_F]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs_eq, hrhs_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hk0.le)
  have hlam0 : 0 ≤ hS.eigenvalues i := by
    let u : Fin k → ℂ := ⇑(hS.eigenvectorBasis i)
    have hq : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, star (u r) * A r s * u s :=
      CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hA u
    have hsum : (∑ r : Fin k, ∑ s : Fin k, star (u r) * A r s * u s) =
        dotProduct (star u) ((CStarMatrix.ofMatrix.symm (symmPart A)) *ᵥ u) := by
      rw [← hS_eq]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rfl
    rw [hsum] at hq
    rw [hS.eigenvalues_eq i]
    exact (Complex.nonneg_iff.mp hq).1
  have hterm_le : (hS.eigenvalues i - max 0 (min (hS.eigenvalues i) 1)) ^ 2 ≤ ‖F i i‖ ^ 2 := by
    by_cases hle1 : hS.eigenvalues i ≤ 1
    · have hmin : max 0 (min (hS.eigenvalues i) 1) = hS.eigenvalues i := by
        rw [min_eq_left hle1, max_eq_right hlam0]
      rw [hmin, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · push Not at hle1
      have hmin : max 0 (min (hS.eigenvalues i) 1) = 1 := by
        rw [min_eq_right hle1.le]
        norm_num
      rw [hmin]
      let u : Fin k → ℂ := ⇑(hS.eigenvectorBasis i)
      have hucol : U *ᵥ Pi.single i (1 : ℂ) = u := hS.eigenvectorUnitary_mulVec i
      have hB_nn : 0 ≤ dotProduct (star u) ((CStarMatrix.ofMatrix.symm B) *ᵥ u) := by
        have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hB u
        have hsum : (∑ r : Fin k, ∑ s : Fin k, star (u r) * B r s * u s) =
            dotProduct (star u) ((CStarMatrix.ofMatrix.symm B) *ᵥ u) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          rfl
        rwa [← hsum]
      have hdot1 : dotProduct (star u) u = 1 := by
        rw [← hucol, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUl,
          Matrix.vecMul_one]
        simp [dotProduct, Pi.single_apply]
      have hFii : F i i = dotProduct (star u) (E *ᵥ u) := by
        have hucol_coord : ∀ r : Fin k, U r i = u r := fun r ↦ by
          simpa [Matrix.mulVec_single, mul_one] using congrFun hucol r
        simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, hucol_coord,
          dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rfl
      have hF_re : hS.eigenvalues i - 1 ≤ (F i i).re := by
        have hE_split : E = CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B - 1 := rfl
        rw [hFii, hE_split, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_add, hdot1]
        have hB_re : 0 ≤ (dotProduct (star u) ((CStarMatrix.ofMatrix.symm B) *ᵥ u)).re :=
          (Complex.nonneg_iff.mp hB_nn).1
        have hA_re : (dotProduct (star u) ((CStarMatrix.ofMatrix.symm A) *ᵥ u)).re =
            hS.eigenvalues i := by
          rw [hS_eq]
          exact (hS.eigenvalues_eq i).symm
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re, hA_re]
        linarith
      have hpos : 0 ≤ hS.eigenvalues i - 1 := by linarith
      have habs : (hS.eigenvalues i - 1) ^ 2 ≤ (F i i).re ^ 2 :=
        sq_le_sq₀ hpos (hpos.trans hF_re) |>.mpr hF_re
      calc (hS.eigenvalues i - 1) ^ 2
          ≤ (F i i).re ^ 2 := habs
        _ ≤ (F i i).re ^ 2 + (F i i).im ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖F i i‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  exact hterm_le.trans (Finset.single_le_sum (f := fun j : Fin k ↦ ‖F j i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma norm_unitaryDiag_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    {d : n → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) :
    ‖unitaryDiag U d‖ ≤ 1 := by
  have h0 : 0 ≤ unitaryDiag U d := unitaryDiag_nonneg hUl hd0
  have h1 : unitaryDiag U d ≤ 1 := unitaryDiag_le_one hUl hUr hd1
  exact cstarMatrix_norm_le_one_of_nonneg_of_le_one h0 h1

/-- Every positive contraction $q \in M^\omega$ ($0 \le q \le 1$) lifts to a positive contraction
$a \in \ell^\infty(M)$ ($0 \le a \le 1$, $\|a\| \le 1$) with $\pi(a) = q$. -/
theorem exists_posContraction_lift_of_ultraproduct (ω : Ultrafilter ℕ)
    {q : MatrixTracialUltraproduct ω} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ a : MatrixSeqAlgebra,
      0 ≤ a ∧ a ≤ 1 ∧ ‖a‖ ≤ 1 ∧ matrixUltraproductQuotHom ω a = q := by
  obtain ⟨r, hr⟩ := matrixTracialUltraproduct_eq_star_mul_self_of_nonneg hq0
  obtain ⟨y, hy⟩ := matrixUltraproductQuotHom_surjective ω r
  let p₁ : MatrixSeqAlgebra := star y * y
  have hp₁_nn : 0 ≤ p₁ := star_mul_self_nonneg y
  have hp₁_q : matrixUltraproductQuotHom ω p₁ = q := by
    rw [map_mul, map_star, hy, ← hr]
  obtain ⟨z, hz⟩ := matrixTracialUltraproduct_eq_star_mul_self_of_nonneg (sub_nonneg.mpr hq1)
  obtain ⟨w, hw⟩ := matrixUltraproductQuotHom_surjective ω z
  let p₂ : MatrixSeqAlgebra := star w * w
  have hp₂_nn : 0 ≤ p₂ := star_mul_self_nonneg w
  have hp₂_q : matrixUltraproductQuotHom ω p₂ = 1 - q := by
    rw [map_mul, map_star, hw, ← hz]
  let a : MatrixSeqAlgebra :=
    MatrixSeqAlgebra.mk (fun n ↦ clampUnitMatrix (p₁.coord n))
      ⟨1, fun _ ↦ norm_clampUnitMatrix_le_one _⟩
  let s : MatrixSeqAlgebra :=
    MatrixSeqAlgebra.mk (fun n ↦
      let hS := isHermitian_symmPart (p₁.coord n)
      unitaryDiag (hS.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (fun i ↦ Real.sqrt (max 0 (min (hS.eigenvalues i) 1))))
      ⟨1, fun n ↦
        let hS := isHermitian_symmPart (p₁.coord n)
        norm_unitaryDiag_le_one
          (Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2)
          (Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2)
          (fun _ ↦ Real.sqrt_nonneg _)
          (fun _ ↦ Real.sqrt_le_one.mpr (max_le zero_le_one (min_le_right _ _)))⟩
  have ha_sq : a = star s * s := by
    refine MatrixSeqAlgebra.ext fun n ↦ ?_
    rw [MatrixSeqAlgebra.coord_mul, MatrixSeqAlgebra.coord_star,
      MatrixSeqAlgebra.coord_mk, MatrixSeqAlgebra.coord_mk]
    let hS := isHermitian_symmPart (p₁.coord n)
    have hUl : (hS.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ *
        hS.eigenvectorUnitary = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
    rw [clampUnitMatrix, unitaryDiag_star, unitaryDiag_mul hUl]
    congr 1
    funext i
    exact (Real.mul_self_sqrt (le_max_left _ _)).symm
  have ha_nn : 0 ≤ a := ha_sq ▸ star_mul_self_nonneg s
  have ha_norm : ‖a‖ ≤ 1 :=
    MatrixSeqAlgebra.norm_le_of_forall_le zero_le_one fun n ↦ by
      rw [MatrixSeqAlgebra.coord_mk]
      exact norm_clampUnitMatrix_le_one (p₁.coord n)
  let t : MatrixSeqAlgebra :=
    MatrixSeqAlgebra.mk (fun n ↦
      let hS := isHermitian_symmPart (p₁.coord n)
      unitaryDiag (hS.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (fun i ↦ Real.sqrt (1 - max 0 (min (hS.eigenvalues i) 1))))
      ⟨1, fun n ↦
        let hS := isHermitian_symmPart (p₁.coord n)
        norm_unitaryDiag_le_one
          (Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2)
          (Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2)
          (fun _ ↦ Real.sqrt_nonneg _)
          (fun _ ↦ Real.sqrt_le_one.mpr (sub_le_self 1 (le_max_left _ _)))⟩
  have ha_one_sub : 1 - a = star t * t := by
    refine MatrixSeqAlgebra.ext fun n ↦ ?_
    rw [MatrixSeqAlgebra.coord_sub, MatrixSeqAlgebra.coord_one, MatrixSeqAlgebra.coord_mul,
      MatrixSeqAlgebra.coord_star, MatrixSeqAlgebra.coord_mk, MatrixSeqAlgebra.coord_mk]
    let hS := isHermitian_symmPart (p₁.coord n)
    have hUl : (hS.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ *
        hS.eigenvectorUnitary = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
    have hUr : (hS.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        (hS.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2
    rw [clampUnitMatrix, ← unitaryDiag_one hUr, unitaryDiag_sub, unitaryDiag_star,
      unitaryDiag_mul hUl]
    congr 1
    funext i
    exact (Real.mul_self_sqrt (sub_nonneg.mpr (max_le zero_le_one (min_le_right _ _)))).symm
  have ha_le1 : a ≤ 1 := sub_nonneg.mp (ha_one_sub ▸ star_mul_self_nonneg t)
  have hE_null : p₁ + p₂ - 1 ∈ tracialNullIdeal ω := by
    rw [← matrixUltraproductQuotHom_eq_zero_iff]
    rw [map_sub, map_add, map_one, hp₁_q, hp₂_q]
    abel
  have hdiff_null : p₁ - a ∈ tracialNullIdeal ω := by
    rw [mem_tracialNullIdeal_iff]
    rw [mem_tracialNullIdeal_iff] at hE_null
    have ht1 : Tendsto (fun n : ℕ ↦
        (CStarMatrix.normalizedTrace (n + 1)
          (star ((p₁ - a).coord n) * (p₁ - a).coord n)).re) ω
        (𝓝 (seqUltrafilterTrace ω (star (p₁ - a) * (p₁ - a))).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_seqUltrafilterTrace ω (star (p₁ - a) * (p₁ - a)))
    have ht2 : Tendsto (fun n : ℕ ↦
        (CStarMatrix.normalizedTrace (n + 1)
          (star ((p₁ + p₂ - 1).coord n) * (p₁ + p₂ - 1).coord n)).re) ω
        (𝓝 (seqUltrafilterTrace ω (star (p₁ + p₂ - 1) * (p₁ + p₂ - 1))).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_seqUltrafilterTrace ω (star (p₁ + p₂ - 1) * (p₁ + p₂ - 1)))
    have hre_le : (seqUltrafilterTrace ω (star (p₁ - a) * (p₁ - a))).re ≤
        (seqUltrafilterTrace ω (star (p₁ + p₂ - 1) * (p₁ + p₂ - 1))).re := by
      refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n ↦ ?_)
      simp only [MatrixSeqAlgebra.coord_sub, MatrixSeqAlgebra.coord_add, MatrixSeqAlgebra.coord_one,
        a, MatrixSeqAlgebra.coord_mk]
      exact normalizedTrace_clampUnitMatrix_diff_le (p₁.nonneg_coord hp₁_nn n)
        (p₂.nonneg_coord hp₂_nn n)
    rw [hE_null, Complex.zero_re] at hre_le
    have hnn := (seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg (p₁ - a))
    obtain ⟨hre_nn, him_eq⟩ := Complex.nonneg_iff.mp hnn
    exact Complex.ext (le_antisymm hre_le hre_nn) him_eq.symm
  have ha_q : matrixUltraproductQuotHom ω a = q := by
    rw [← hp₁_q, eq_comm, ← sub_eq_zero, ← map_sub]
    exact (matrixUltraproductQuotHom_eq_zero_iff ω (p₁ - a)).mpr hdiff_null
  exact ⟨a, ha_nn, ha_le1, ha_norm, ha_q⟩

end PositiveContractionLift

section OrthogonalProjectionLift

private lemma isStarProjection_one_sub {A : Type*} [Ring A] [StarRing A]
    {q : A} (hq : IsStarProjection q) :
    IsStarProjection (1 - q) ∧ (1 - q) * q = 0 ∧ q * (1 - q) = 0 :=
  ⟨⟨by change (1 - q) * (1 - q) = 1 - q
       rw [sub_mul, one_mul, mul_sub, mul_one, hq.isIdempotentElem.eq]
       abel,
    by change star (1 - q) = 1 - q
       rw [star_sub, star_one, hq.isSelfAdjoint.star_eq]⟩,
   by rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self],
   by rw [mul_sub, mul_one, hq.isIdempotentElem.eq, sub_self]⟩

private lemma ofMatrix_symm_zero (n : Type*) :
    CStarMatrix.ofMatrix.symm (0 : CStarMatrix n n ℂ) = 0 := by
  ext i j
  rfl

private lemma matrixSpectralProj_ortho_of_cut {n : Type*} [Fintype n] [DecidableEq n]
    {P Q b : CStarMatrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * (1 - Q) = 0) :
    P * matrixSpectralProj ((1 - Q) * b * (1 - Q)) = 0 := by
  let M : CStarMatrix n n ℂ := (1 - Q) * b * (1 - Q)
  have h1Q : star (1 - Q) = 1 - Q := by
    rw [star_sub, star_one, hQ.isSelfAdjoint.star_eq]
  have hQP : (1 - Q) * P = 0 := by
    have h := congrArg star hPQ
    rw [star_mul, star_zero, hP.isSelfAdjoint.star_eq, h1Q] at h
    exact h
  have hPM_raw : P * M = 0 := by
    simp only [M, ← mul_assoc, hPQ, zero_mul]
  have hMP_raw : M * P = 0 := by
    simp only [M, mul_assoc, hQP, mul_zero]
  have hPM_symm : P * symmPart M = 0 := by
    rw [symmPart_def, mul_smul_comm, mul_add, hPM_raw, zero_add]
    have hPstarM : P * star M = 0 := by
      have h := congrArg star hMP_raw
      simpa [star_mul, hP.isSelfAdjoint.star_eq] using h
    rw [hPstarM, smul_zero]
  let hS := isHermitian_symmPart M
  let U : Matrix n n ℂ := hS.eigenvectorUnitary
  have hU_mul : (CStarMatrix.ofMatrix.symm (symmPart M)) * U =
      U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) := by
    have hspec : CStarMatrix.ofMatrix.symm (symmPart M) =
        U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * Uᴴ :=
      hS.spectral_theorem
    have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
    calc (CStarMatrix.ofMatrix.symm (symmPart M)) * U
        = (U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * Uᴴ) * U :=
            congrArg (· * U) hspec
      _ = U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) := by
            rw [hUl, Matrix.mul_one]
  have hPU_diag : (CStarMatrix.ofMatrix.symm P * U) *
      Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) = 0 := by
    have h0 : CStarMatrix.ofMatrix.symm P * CStarMatrix.ofMatrix.symm (symmPart M) = 0 := by
      rw [← CStarMatrix.ofMatrix_symm_mul, hPM_symm, ofMatrix_symm_zero]
    calc (CStarMatrix.ofMatrix.symm P * U) * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ))
        = CStarMatrix.ofMatrix.symm P * (CStarMatrix.ofMatrix.symm (symmPart M) * U) := by
          rw [hU_mul, Matrix.mul_assoc]
      _ = (CStarMatrix.ofMatrix.symm P * CStarMatrix.ofMatrix.symm (symmPart M)) * U := by
          rw [← Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  let d : n → ℝ := fun i ↦
    if (1 / 2 : ℝ) ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ 1 then 1 else 0
  have hPU_d : (CStarMatrix.ofMatrix.symm P * U) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) = 0 := by
    ext r i
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hi : (1 / 2 : ℝ) ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ 1
    · have hd1 : d i = 1 := ite_eq_left hi
      have hlam_ne : (hS.eigenvalues i : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [hi.1])
      have hpri : (CStarMatrix.ofMatrix.symm P * U) r i * (hS.eigenvalues i : ℂ) = 0 := by
        have := congrFun (congrFun hPU_diag r) i
        simpa [Matrix.mul_diagonal] using this
      rw [hd1, Complex.ofReal_one, mul_one]
      exact (mul_eq_zero.mp hpri).resolve_right hlam_ne
    · have hd0 : d i = 0 := ite_eq_right hi
      rw [hd0, Complex.ofReal_zero, mul_zero]
  have hMproj : CStarMatrix.ofMatrix.symm (matrixSpectralProj M) =
      U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ :=
    rfl
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_zero, hMproj]
  calc CStarMatrix.ofMatrix.symm P * (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)
      = ((CStarMatrix.ofMatrix.symm P * U) * Matrix.diagonal (fun i ↦ (d i : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hPU_d, Matrix.zero_mul]

private lemma cut_nonneg_and_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {Q b : CStarMatrix n n ℂ} (hQ : IsStarProjection Q) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ (1 - Q) * b * (1 - Q) ∧ (1 - Q) * b * (1 - Q) ≤ 1 := by
  have h1Q : star (1 - Q) = 1 - Q := by
    rw [star_sub, star_one, hQ.isSelfAdjoint.star_eq]
  obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb0
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hb1)
  refine ⟨?_, ?_⟩
  · have heq : (1 - Q) * (star r * r) * (1 - Q) = star (r * (1 - Q)) * (r * (1 - Q)) := by
      simp only [star_mul, h1Q, mul_assoc]
    rw [heq]
    exact star_mul_self_nonneg _
  · rw [← sub_nonneg]
    have h1Q_sq : (1 - Q) * (1 - Q) = 1 - Q := (isStarProjection_one_sub hQ).1.isIdempotentElem.eq
    have heq : 1 - (1 - Q) * (star r * r) * (1 - Q) =
        star Q * Q + star (s * (1 - Q)) * (s * (1 - Q)) := by
      have hmul_sub : (1 - Q) * (1 - star r * r) * (1 - Q) =
          (1 - Q) - (1 - Q) * (star r * r) * (1 - Q) := by
        calc (1 - Q) * (1 - star r * r) * (1 - Q)
            = ((1 - Q) * 1 - (1 - Q) * (star r * r)) * (1 - Q) := by
              congr 1
              rw [mul_sub]
          _ = ((1 - Q) - (1 - Q) * (star r * r)) * (1 - Q) := by rw [mul_one]
          _ = (1 - Q) * (1 - Q) - (1 - Q) * (star r * r) * (1 - Q) := by rw [sub_mul]
          _ = (1 - Q) - (1 - Q) * (star r * r) * (1 - Q) := by rw [h1Q_sq]
      rw [hs] at hmul_sub
      have hss : (1 - Q) * (star s * s) * (1 - Q) =
          star (s * (1 - Q)) * (s * (1 - Q)) := by
        simp only [star_mul, h1Q, mul_assoc]
      have hQQ : star Q * Q = Q := by
        rw [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq]
      rw [← hss, hmul_sub, hQQ]
      abel
    rw [heq]
    exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

private def cutProjStep (Q b : MatrixSeqAlgebra) : MatrixSeqAlgebra :=
  MatrixSeqAlgebra.mk
    (fun n ↦ matrixSpectralProj ((1 - Q.coord n) * b.coord n * (1 - Q.coord n)))
    ⟨1, fun _ ↦ norm_matrixSpectralProj_le_one _⟩

private lemma isStarProjection_cutProjStep (Q b : MatrixSeqAlgebra) :
    IsStarProjection (cutProjStep Q b) := by
  refine ⟨?_, ?_⟩
  · refine MatrixSeqAlgebra.ext fun n ↦ ?_
    change (cutProjStep Q b).coord n * (cutProjStep Q b).coord n = (cutProjStep Q b).coord n
    rw [cutProjStep, MatrixSeqAlgebra.coord_mk]
    exact (isStarProjection_matrixSpectralProj _).isIdempotentElem.eq
  · refine MatrixSeqAlgebra.ext fun n ↦ ?_
    change star ((cutProjStep Q b).coord n) = (cutProjStep Q b).coord n
    rw [cutProjStep, MatrixSeqAlgebra.coord_mk]
    exact (isStarProjection_matrixSpectralProj _).isSelfAdjoint.star_eq

private lemma coord_cut_sub_proj_re_le {Q b : MatrixSeqAlgebra}
    (hQ : IsStarProjection Q) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    let cut : MatrixSeqAlgebra := (1 - Q) * b * (1 - Q)
    let P : MatrixSeqAlgebra := cutProjStep Q b
    (CStarMatrix.normalizedTrace (n + 1)
      (star ((cut - P).coord n) * (cut - P).coord n)).re ≤
    (4 : ℝ) * (CStarMatrix.normalizedTrace (n + 1)
      (star ((cut ^ 2 - cut).coord n) * (cut ^ 2 - cut).coord n)).re := by
  intro cut P
  have hQn : IsStarProjection (Q.coord n) :=
    ⟨by change Q.coord n * Q.coord n = Q.coord n
        rw [← MatrixSeqAlgebra.coord_mul, hQ.isIdempotentElem.eq],
     by change star (Q.coord n) = Q.coord n
        rw [← MatrixSeqAlgebra.coord_star, hQ.isSelfAdjoint.star_eq]⟩
  have hbn1 : b.coord n ≤ 1 := by
    have h1b : 0 ≤ (1 - b).coord n := (1 - b).nonneg_coord (sub_nonneg.mpr hb1) n
    rw [MatrixSeqAlgebra.coord_sub, MatrixSeqAlgebra.coord_one] at h1b
    exact sub_nonneg.mp h1b
  obtain ⟨hcn0, hcn1⟩ :=
    cut_nonneg_and_le_one hQn (b.nonneg_coord hb0 n) hbn1
  have hcn_norm : ‖cut.coord n‖ ≤ 1 := cstarMatrix_norm_le_one_of_nonneg_of_le_one hcn0 hcn1
  have h2 := matrixSpectralProj_stateL2Norm_le hcn0 hcn_norm
    (CStarMatrix.normalizedTrace (n + 1))
  have hsq2 : stateL2Norm (CStarMatrix.normalizedTrace (n + 1))
        (cut.coord n - matrixSpectralProj (cut.coord n)) ^ 2 ≤
      (2 * stateL2Norm (CStarMatrix.normalizedTrace (n + 1))
        (cut.coord n ^ 2 - cut.coord n)) ^ 2 :=
    pow_le_pow_left₀ (stateL2Norm_nonneg _ _) h2 2
  rw [stateL2Norm_sq, mul_pow, stateL2Norm_sq] at hsq2
  norm_num only at hsq2
  have hP_n : P.coord n = matrixSpectralProj (cut.coord n) := rfl
  have hsq_n : (cut ^ 2 - cut).coord n = cut.coord n ^ 2 - cut.coord n := by
    rw [sq, sq, MatrixSeqAlgebra.coord_sub, MatrixSeqAlgebra.coord_mul]
  rw [MatrixSeqAlgebra.coord_sub, hP_n, hsq_n]
  exact hsq2

private lemma seqUltrafilterTrace_sub_cutProjStep_eq_zero (ω : Ultrafilter ℕ)
    {Q b : MatrixSeqAlgebra} (hQ : IsStarProjection Q) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcut_proj : matrixUltraproductQuotHom ω ((1 - Q) * b * (1 - Q)) *
        matrixUltraproductQuotHom ω ((1 - Q) * b * (1 - Q)) =
      matrixUltraproductQuotHom ω ((1 - Q) * b * (1 - Q))) :
    matrixUltraproductQuotHom ω (cutProjStep Q b) =
      matrixUltraproductQuotHom ω ((1 - Q) * b * (1 - Q)) := by
  let cut : MatrixSeqAlgebra := (1 - Q) * b * (1 - Q)
  let P : MatrixSeqAlgebra := cutProjStep Q b
  have hcut_sq_null : cut ^ 2 - cut ∈ tracialNullIdeal ω := by
    rw [← matrixUltraproductQuotHom_eq_zero_iff]
    rw [map_sub, sq, map_mul, hcut_proj, sub_self]
  rw [mem_tracialNullIdeal_iff] at hcut_sq_null
  have hdiff_null : cut - P ∈ tracialNullIdeal ω := by
    rw [mem_tracialNullIdeal_iff]
    let x₁ : MatrixSeqAlgebra := star (cut - P) * (cut - P)
    let x₂ : MatrixSeqAlgebra := star (cut ^ 2 - cut) * (cut ^ 2 - cut)
    have ht1 : Tendsto (fun n : ℕ ↦ (CStarMatrix.normalizedTrace (n + 1) (x₁.coord n)).re) ω
        (𝓝 (seqUltrafilterTrace ω x₁).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_seqUltrafilterTrace ω x₁)
    have ht2 : Tendsto (fun n : ℕ ↦
        (4 : ℝ) * (CStarMatrix.normalizedTrace (n + 1) (x₂.coord n)).re) ω
        (𝓝 ((4 : ℝ) * (seqUltrafilterTrace ω x₂).re)) :=
      (Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_seqUltrafilterTrace ω x₂)).const_mul 4
    have hre_le : (seqUltrafilterTrace ω x₁).re ≤ 4 * (seqUltrafilterTrace ω x₂).re := by
      refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n ↦ ?_)
      have hx1 : x₁.coord n = star ((cut - P).coord n) * (cut - P).coord n := by
        simp only [x₁, MatrixSeqAlgebra.coord_mul, MatrixSeqAlgebra.coord_star]
      have hx2 : x₂.coord n = star ((cut ^ 2 - cut).coord n) * (cut ^ 2 - cut).coord n := by
        simp only [x₂, MatrixSeqAlgebra.coord_mul, MatrixSeqAlgebra.coord_star]
      dsimp only
      rw [hx1, hx2]
      exact coord_cut_sub_proj_re_le hQ hb0 hb1 n
    rw [hcut_sq_null, Complex.zero_re, mul_zero] at hre_le
    have hnn := (seqUltrafilterTrace ω).map_nonneg (star_mul_self_nonneg (cut - P))
    obtain ⟨hre_nn, him_eq⟩ := Complex.nonneg_iff.mp hnn
    exact Complex.ext (le_antisymm hre_le hre_nn) him_eq.symm
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact (matrixUltraproductQuotHom_eq_zero_iff ω (cut - P)).mpr hdiff_null

private def orthoLiftStateFrom (Q₀ : MatrixSeqAlgebra) (m : ℕ) (a : Fin m → MatrixSeqAlgebra) :
    ℕ → MatrixSeqAlgebra × MatrixSeqAlgebra
  | 0 =>
      (Q₀, if h0 : 0 < m then cutProjStep Q₀ (a ⟨0, h0⟩) else 0)
  | k + 1 =>
      let prev := orthoLiftStateFrom Q₀ m a k
      let Qnext := prev.1 + prev.2
      (Qnext, if hk : k + 1 < m then cutProjStep Qnext (a ⟨k + 1, hk⟩) else 0)

private lemma orthoLiftStateFrom_fst_zero (Q₀ : MatrixSeqAlgebra) (m : ℕ)
    (a : Fin m → MatrixSeqAlgebra) :
    (orthoLiftStateFrom Q₀ m a 0).1 = Q₀ :=
  rfl

private lemma orthoLiftStateFrom_fst_succ (Q₀ : MatrixSeqAlgebra) (m : ℕ)
    (a : Fin m → MatrixSeqAlgebra) (k : ℕ) :
    (orthoLiftStateFrom Q₀ m a (k + 1)).1 =
      (orthoLiftStateFrom Q₀ m a k).1 + (orthoLiftStateFrom Q₀ m a k).2 :=
  rfl

private lemma orthoLiftStateFrom_snd_eq (Q₀ : MatrixSeqAlgebra) (m : ℕ)
    (a : Fin m → MatrixSeqAlgebra) (k : ℕ) :
    (orthoLiftStateFrom Q₀ m a k).2 =
      if hk : k < m then cutProjStep (orthoLiftStateFrom Q₀ m a k).1 (a ⟨k, hk⟩) else 0 := by
  cases k <;> rfl

private lemma isStarProjection_zero_self : IsStarProjection (0 : MatrixSeqAlgebra) :=
  ⟨mul_zero (0 : MatrixSeqAlgebra), @star_zero MatrixSeqAlgebra _ _⟩

private lemma isStarProjection_orthoLiftStateFrom {Q₀ : MatrixSeqAlgebra}
    (hQ₀ : IsStarProjection Q₀) (m : ℕ) (a : Fin m → MatrixSeqAlgebra) (k : ℕ) :
    IsStarProjection (orthoLiftStateFrom Q₀ m a k).1 ∧
      IsStarProjection (orthoLiftStateFrom Q₀ m a k).2 ∧
      (orthoLiftStateFrom Q₀ m a k).1 * (orthoLiftStateFrom Q₀ m a k).2 = 0 ∧
      (orthoLiftStateFrom Q₀ m a k).2 * (orthoLiftStateFrom Q₀ m a k).1 = 0 := by
  have hstep : ∀ Q : MatrixSeqAlgebra, IsStarProjection Q → ∀ r : ℕ,
      let p := if hr : r < m then cutProjStep Q (a ⟨r, hr⟩) else 0
      IsStarProjection p ∧ Q * p = 0 ∧ p * Q = 0 := by
    intro Q hQ r p
    by_cases hr : r < m
    · have hp_eq : p = cutProjStep Q (a ⟨r, hr⟩) := dite_eq_left hr
      have hp : IsStarProjection p := hp_eq ▸ isStarProjection_cutProjStep Q (a ⟨r, hr⟩)
      have hQp : Q * p = 0 := by
        rw [hp_eq]
        refine MatrixSeqAlgebra.ext fun n ↦ ?_
        have hcut_eq : (cutProjStep Q (a ⟨r, hr⟩)).coord n =
            matrixSpectralProj ((1 - Q.coord n) * (a ⟨r, hr⟩).coord n * (1 - Q.coord n)) := rfl
        rw [MatrixSeqAlgebra.coord_mul, MatrixSeqAlgebra.coord_zero, hcut_eq]
        have hQn : IsStarProjection (Q.coord n) :=
          ⟨by change Q.coord n * Q.coord n = Q.coord n
              rw [← MatrixSeqAlgebra.coord_mul, hQ.isIdempotentElem.eq],
           by change star (Q.coord n) = Q.coord n
              rw [← MatrixSeqAlgebra.coord_star, hQ.isSelfAdjoint.star_eq]⟩
        have hQ1Q : Q.coord n * (1 - Q.coord n) = 0 := by
          rw [mul_sub, mul_one, hQn.isIdempotentElem.eq, sub_self]
        exact matrixSpectralProj_ortho_of_cut hQn hQn hQ1Q
      have hpQ : p * Q = 0 := by
        have h := congrArg star hQp
        simpa [star_mul, hQ.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] using h
      exact ⟨hp, hQp, hpQ⟩
    · have hp_eq : p = 0 := dite_eq_right hr
      rw [hp_eq]
      exact ⟨isStarProjection_zero_self, mul_zero Q, zero_mul Q⟩
  induction k with
  | zero =>
    have h0 := hstep Q₀ hQ₀ 0
    exact ⟨hQ₀, h0.1, h0.2.1, h0.2.2⟩
  | succ k ih =>
    rcases ih with ⟨hQk, hpk, hQp, hpQ⟩
    have hQnext : IsStarProjection (orthoLiftStateFrom Q₀ m a (k + 1)).1 := by
      rw [orthoLiftStateFrom_fst_succ]
      refine ⟨?_, ?_⟩
      · change ((orthoLiftStateFrom Q₀ m a k).1 + (orthoLiftStateFrom Q₀ m a k).2) *
            ((orthoLiftStateFrom Q₀ m a k).1 + (orthoLiftStateFrom Q₀ m a k).2) =
          (orthoLiftStateFrom Q₀ m a k).1 + (orthoLiftStateFrom Q₀ m a k).2
        rw [add_mul, mul_add, mul_add, hQk.isIdempotentElem.eq, hpk.isIdempotentElem.eq, hQp, hpQ,
          add_zero, zero_add]
      · change star ((orthoLiftStateFrom Q₀ m a k).1 + (orthoLiftStateFrom Q₀ m a k).2) =
          (orthoLiftStateFrom Q₀ m a k).1 + (orthoLiftStateFrom Q₀ m a k).2
        rw [star_add, hQk.isSelfAdjoint.star_eq, hpk.isSelfAdjoint.star_eq]
    have hs := hstep (orthoLiftStateFrom Q₀ m a (k + 1)).1 hQnext (k + 1)
    exact ⟨hQnext, hs.1, hs.2.1, hs.2.2⟩

private lemma orthoLiftStateFrom_fst_mul_q0 {Q₀ : MatrixSeqAlgebra} (hQ₀ : IsStarProjection Q₀)
    (m : ℕ) (a : Fin m → MatrixSeqAlgebra) (k : ℕ) :
    (orthoLiftStateFrom Q₀ m a k).1 * Q₀ = Q₀ ∧
      Q₀ * (orthoLiftStateFrom Q₀ m a k).1 = Q₀ := by
  induction k with
  | zero => exact ⟨hQ₀.isIdempotentElem.eq, hQ₀.isIdempotentElem.eq⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    have hpk_q0 : (orthoLiftStateFrom Q₀ m a k).2 * Q₀ = 0 := by
      calc (orthoLiftStateFrom Q₀ m a k).2 * Q₀
          = (orthoLiftStateFrom Q₀ m a k).2 * ((orthoLiftStateFrom Q₀ m a k).1 * Q₀) := by rw [h1]
        _ = ((orthoLiftStateFrom Q₀ m a k).2 * (orthoLiftStateFrom Q₀ m a k).1) * Q₀ := by
            rw [mul_assoc]
        _ = 0 := by rw [(isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.2.2, zero_mul]
    have hq0_pk : Q₀ * (orthoLiftStateFrom Q₀ m a k).2 = 0 := by
      calc Q₀ * (orthoLiftStateFrom Q₀ m a k).2
          = (Q₀ * (orthoLiftStateFrom Q₀ m a k).1) * (orthoLiftStateFrom Q₀ m a k).2 := by rw [h2]
        _ = Q₀ * ((orthoLiftStateFrom Q₀ m a k).1 * (orthoLiftStateFrom Q₀ m a k).2) := by
            rw [mul_assoc]
        _ = 0 := by rw [(isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.2.1, mul_zero]
    rw [orthoLiftStateFrom_fst_succ, add_mul, mul_add, h1, h2, hpk_q0, hq0_pk, add_zero]
    exact ⟨rfl, rfl⟩

private lemma orthoLiftStateFrom_snd_ortho_q0 {Q₀ : MatrixSeqAlgebra} (hQ₀ : IsStarProjection Q₀)
    (m : ℕ) (a : Fin m → MatrixSeqAlgebra) (k : ℕ) :
    Q₀ * (orthoLiftStateFrom Q₀ m a k).2 = 0 ∧
      (orthoLiftStateFrom Q₀ m a k).2 * Q₀ = 0 := by
  obtain ⟨h1, h2⟩ := orthoLiftStateFrom_fst_mul_q0 hQ₀ m a k
  refine ⟨?_, ?_⟩
  · calc Q₀ * (orthoLiftStateFrom Q₀ m a k).2
        = (Q₀ * (orthoLiftStateFrom Q₀ m a k).1) * (orthoLiftStateFrom Q₀ m a k).2 := by rw [h2]
      _ = Q₀ * ((orthoLiftStateFrom Q₀ m a k).1 * (orthoLiftStateFrom Q₀ m a k).2) := by
          rw [mul_assoc]
      _ = 0 := by rw [(isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.2.1, mul_zero]
  · calc (orthoLiftStateFrom Q₀ m a k).2 * Q₀
        = (orthoLiftStateFrom Q₀ m a k).2 * ((orthoLiftStateFrom Q₀ m a k).1 * Q₀) := by rw [h1]
      _ = ((orthoLiftStateFrom Q₀ m a k).2 * (orthoLiftStateFrom Q₀ m a k).1) * Q₀ := by
          rw [mul_assoc]
      _ = 0 := by rw [(isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.2.2, zero_mul]

private lemma orthoLiftStateFrom_fst_mul_snd_of_lt {Q₀ : MatrixSeqAlgebra}
    (hQ₀ : IsStarProjection Q₀) (m : ℕ) (a : Fin m → MatrixSeqAlgebra)
    {j k : ℕ} (hjk : j < k) :
    (orthoLiftStateFrom Q₀ m a k).1 * (orthoLiftStateFrom Q₀ m a j).2 =
        (orthoLiftStateFrom Q₀ m a j).2 ∧
      (orthoLiftStateFrom Q₀ m a j).2 * (orthoLiftStateFrom Q₀ m a k).1 =
        (orthoLiftStateFrom Q₀ m a j).2 := by
  induction k with
  | zero => exact (Nat.not_lt_zero j hjk).elim
  | succ k ih =>
    rw [orthoLiftStateFrom_fst_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · obtain ⟨h1, h2⟩ := ih hlt
      have hjk_orth : (orthoLiftStateFrom Q₀ m a k).2 * (orthoLiftStateFrom Q₀ m a j).2 = 0 := by
        calc (orthoLiftStateFrom Q₀ m a k).2 * (orthoLiftStateFrom Q₀ m a j).2
            = (orthoLiftStateFrom Q₀ m a k).2 *
                ((orthoLiftStateFrom Q₀ m a k).1 * (orthoLiftStateFrom Q₀ m a j).2) := by rw [h1]
          _ = ((orthoLiftStateFrom Q₀ m a k).2 * (orthoLiftStateFrom Q₀ m a k).1) *
                (orthoLiftStateFrom Q₀ m a j).2 := by rw [mul_assoc]
          _ = 0 := by
              rw [(isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.2.2, zero_mul]
      have hkj_orth : (orthoLiftStateFrom Q₀ m a j).2 * (orthoLiftStateFrom Q₀ m a k).2 = 0 := by
        have h := congrArg star hjk_orth
        simpa [star_mul, (isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.1.isSelfAdjoint.star_eq,
          (isStarProjection_orthoLiftStateFrom hQ₀ m a j).2.1.isSelfAdjoint.star_eq] using h
      exact ⟨by rw [add_mul, h1, hjk_orth, add_zero],
             by rw [mul_add, h2, hkj_orth, add_zero]⟩
    · have hQp := (isStarProjection_orthoLiftStateFrom hQ₀ m a j).2.2.1
      have hpQ := (isStarProjection_orthoLiftStateFrom hQ₀ m a j).2.2.2
      have hpp := (isStarProjection_orthoLiftStateFrom hQ₀ m a j).2.1.isIdempotentElem.eq
      exact ⟨by rw [add_mul, hQp, hpp, zero_add], by rw [mul_add, hpQ, hpp, zero_add]⟩

private lemma orthoLiftStateFrom_snd_mul_of_lt {Q₀ : MatrixSeqAlgebra}
    (hQ₀ : IsStarProjection Q₀) (m : ℕ) (a : Fin m → MatrixSeqAlgebra)
    {j k : ℕ} (hjk : j < k) :
    (orthoLiftStateFrom Q₀ m a j).2 * (orthoLiftStateFrom Q₀ m a k).2 = 0 := by
  obtain ⟨_, h2⟩ := orthoLiftStateFrom_fst_mul_snd_of_lt hQ₀ m a hjk
  calc (orthoLiftStateFrom Q₀ m a j).2 * (orthoLiftStateFrom Q₀ m a k).2
      = ((orthoLiftStateFrom Q₀ m a j).2 * (orthoLiftStateFrom Q₀ m a k).1) *
          (orthoLiftStateFrom Q₀ m a k).2 := by rw [h2]
    _ = (orthoLiftStateFrom Q₀ m a j).2 *
          ((orthoLiftStateFrom Q₀ m a k).1 * (orthoLiftStateFrom Q₀ m a k).2) := by rw [mul_assoc]
    _ = 0 := by rw [(isStarProjection_orthoLiftStateFrom hQ₀ m a k).2.2.1, mul_zero]

private lemma orthoLiftStateFrom_fst_eq_sum (Q₀ : MatrixSeqAlgebra) (m : ℕ)
    (a : Fin m → MatrixSeqAlgebra) (k : ℕ) :
    (orthoLiftStateFrom Q₀ m a k).1 = Q₀ + ∑ j : Fin k, (orthoLiftStateFrom Q₀ m a j.1).2 := by
  induction k with
  | zero => simp [orthoLiftStateFrom_fst_zero]
  | succ k ih =>
    rw [orthoLiftStateFrom_fst_succ, ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

private lemma exists_orthoProj_lift_from (ω : Ultrafilter ℕ) {Q₀ : MatrixSeqAlgebra}
    (hQ₀ : IsStarProjection Q₀) (m : ℕ) {q : Fin m → MatrixTracialUltraproduct ω}
    (hq_proj : ∀ j : Fin m, IsStarProjection (q j))
    (hq_orth : ∀ i j : Fin m, i ≠ j → q i * q j = 0)
    (hq_Q₀ : ∀ j : Fin m, matrixUltraproductQuotHom ω Q₀ * q j = 0) :
    ∃ p : Fin m → MatrixSeqAlgebra,
      (∀ j : Fin m, IsStarProjection (p j)) ∧
      (∀ i j : Fin m, i ≠ j → p i * p j = 0) ∧
      (∀ j : Fin m, Q₀ * p j = 0 ∧ p j * Q₀ = 0) ∧
      (∀ j : Fin m, matrixUltraproductQuotHom ω (p j) = q j) := by
  have ha_ex : ∀ j : Fin m, ∃ a : MatrixSeqAlgebra,
      0 ≤ a ∧ a ≤ 1 ∧ ‖a‖ ≤ 1 ∧ matrixUltraproductQuotHom ω a = q j := fun j ↦ by
    have hqj := hq_proj j
    have hq0 : 0 ≤ q j := by
      have hsq : star (q j) * q j = q j := by
        rw [hqj.isSelfAdjoint.star_eq, hqj.isIdempotentElem.eq]
      exact hsq ▸ star_mul_self_nonneg (q j)
    have hq1 : q j ≤ 1 := by
      rw [← sub_nonneg]
      have hsq : star (1 - q j) * (1 - q j) = 1 - q j := by
        rw [star_sub, star_one, hqj.isSelfAdjoint.star_eq, sub_mul, one_mul, mul_sub, mul_one,
          hqj.isIdempotentElem.eq]
        abel
      exact hsq ▸ star_mul_self_nonneg (1 - q j)
    exact exists_posContraction_lift_of_ultraproduct ω hq0 hq1
  choose a ha0 ha1 _ ha_q using ha_ex
  let π := matrixUltraproductQuotHom ω
  have hquot_k : ∀ k : ℕ, (hk : k ≤ m) →
      π (orthoLiftStateFrom Q₀ m a k).1 =
        π Q₀ + ∑ j : Fin k, q ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [orthoLiftStateFrom_fst_zero, π]
    | succ k ih =>
      intro hk
      have hkm : k < m := Nat.lt_of_succ_le hk
      have ihk := ih hkm.le
      have hp_eq : (orthoLiftStateFrom Q₀ m a k).2 =
          cutProjStep (orthoLiftStateFrom Q₀ m a k).1 (a ⟨k, hkm⟩) := by
        rw [orthoLiftStateFrom_snd_eq]
        exact dite_eq_left hkm
      have hQk_sa : star (π (orthoLiftStateFrom Q₀ m a k).1) =
          π (orthoLiftStateFrom Q₀ m a k).1 := by
        rw [← map_star, (isStarProjection_orthoLiftStateFrom hQ₀ m a k).1.isSelfAdjoint.star_eq]
      have hQk_qk : π (orthoLiftStateFrom Q₀ m a k).1 * q ⟨k, hkm⟩ = 0 := by
        rw [ihk, add_mul, hq_Q₀ ⟨k, hkm⟩, zero_add, Finset.sum_mul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        exact hq_orth ⟨j.1, lt_of_lt_of_le j.2 hkm.le⟩ ⟨k, hkm⟩
          (Fin.ne_of_val_ne (Nat.ne_of_lt j.2))
      have hqk_Qk : q ⟨k, hkm⟩ * π (orthoLiftStateFrom Q₀ m a k).1 = 0 := by
        have h := congrArg star hQk_qk
        simpa [star_mul, hQk_sa, (hq_proj ⟨k, hkm⟩).isSelfAdjoint.star_eq] using h
      have hcut_eq : π ((1 - (orthoLiftStateFrom Q₀ m a k).1) * a ⟨k, hkm⟩ *
          (1 - (orthoLiftStateFrom Q₀ m a k).1)) = q ⟨k, hkm⟩ := by
        rw [map_mul, map_mul, map_sub, map_one, ha_q ⟨k, hkm⟩]
        rw [sub_mul, one_mul, hQk_qk, sub_zero, mul_sub, mul_one, hqk_Qk, sub_zero]
      have hcut_proj : π ((1 - (orthoLiftStateFrom Q₀ m a k).1) * a ⟨k, hkm⟩ *
            (1 - (orthoLiftStateFrom Q₀ m a k).1)) *
          π ((1 - (orthoLiftStateFrom Q₀ m a k).1) * a ⟨k, hkm⟩ *
            (1 - (orthoLiftStateFrom Q₀ m a k).1)) =
          π ((1 - (orthoLiftStateFrom Q₀ m a k).1) * a ⟨k, hkm⟩ *
            (1 - (orthoLiftStateFrom Q₀ m a k).1)) := by
        rw [hcut_eq, (hq_proj ⟨k, hkm⟩).isIdempotentElem.eq]
      have hpk_q : π (orthoLiftStateFrom Q₀ m a k).2 = q ⟨k, hkm⟩ := by
        rw [hp_eq]
        exact (seqUltrafilterTrace_sub_cutProjStep_eq_zero ω
          (isStarProjection_orthoLiftStateFrom hQ₀ m a k).1 (ha0 ⟨k, hkm⟩) (ha1 ⟨k, hkm⟩)
          hcut_proj).trans hcut_eq
      rw [orthoLiftStateFrom_fst_succ, map_add, ihk, hpk_q, Fin.sum_univ_castSucc, add_assoc]
      rfl
  let p : Fin m → MatrixSeqAlgebra := fun j ↦ (orthoLiftStateFrom Q₀ m a j.1).2
  refine ⟨p, fun j ↦ (isStarProjection_orthoLiftStateFrom hQ₀ m a j.1).2.1, fun i j hij ↦ ?_,
    fun j ↦ orthoLiftStateFrom_snd_ortho_q0 hQ₀ m a j.1, fun j ↦ ?_⟩
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact orthoLiftStateFrom_snd_mul_of_lt hQ₀ m a hlt
    · exact False.elim (hij (Fin.ext heq))
    · have h := congrArg star (orthoLiftStateFrom_snd_mul_of_lt hQ₀ m a hgt)
      simpa [p, star_mul,
        (isStarProjection_orthoLiftStateFrom hQ₀ m a i.1).2.1.isSelfAdjoint.star_eq,
        (isStarProjection_orthoLiftStateFrom hQ₀ m a j.1).2.1.isSelfAdjoint.star_eq] using h
  · have hkm : j.1 < m := j.2
    have hpj_eq : p j = cutProjStep (orthoLiftStateFrom Q₀ m a j.1).1 (a j) := by
      dsimp only [p]
      rw [orthoLiftStateFrom_snd_eq]
      exact dite_eq_left hkm
    have hQj_sa : star (π (orthoLiftStateFrom Q₀ m a j.1).1) =
        π (orthoLiftStateFrom Q₀ m a j.1).1 := by
      rw [← map_star, (isStarProjection_orthoLiftStateFrom hQ₀ m a j.1).1.isSelfAdjoint.star_eq]
    have hQj_qj : π (orthoLiftStateFrom Q₀ m a j.1).1 * q j = 0 := by
      rw [hquot_k j.1 hkm.le, add_mul, hq_Q₀ j, zero_add, Finset.sum_mul]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      exact hq_orth ⟨r.1, lt_of_lt_of_le r.2 hkm.le⟩ j
        (Fin.ne_of_val_ne (Nat.ne_of_lt r.2))
    have hqj_Qj : q j * π (orthoLiftStateFrom Q₀ m a j.1).1 = 0 := by
      have h := congrArg star hQj_qj
      simpa [star_mul, hQj_sa, (hq_proj j).isSelfAdjoint.star_eq] using h
    have hcut_eq : π ((1 - (orthoLiftStateFrom Q₀ m a j.1).1) * a j *
        (1 - (orthoLiftStateFrom Q₀ m a j.1).1)) = q j := by
      rw [map_mul, map_mul, map_sub, map_one, ha_q j,
        sub_mul, one_mul, hQj_qj, sub_zero, mul_sub, mul_one, hqj_Qj, sub_zero]
    have hcut_proj : π ((1 - (orthoLiftStateFrom Q₀ m a j.1).1) * a j *
          (1 - (orthoLiftStateFrom Q₀ m a j.1).1)) *
        π ((1 - (orthoLiftStateFrom Q₀ m a j.1).1) * a j *
          (1 - (orthoLiftStateFrom Q₀ m a j.1).1)) =
        π ((1 - (orthoLiftStateFrom Q₀ m a j.1).1) * a j *
          (1 - (orthoLiftStateFrom Q₀ m a j.1).1)) := by
      rw [hcut_eq, (hq_proj j).isIdempotentElem.eq]
    rw [hpj_eq]
    exact (seqUltrafilterTrace_sub_cutProjStep_eq_zero ω
      (isStarProjection_orthoLiftStateFrom hQ₀ m a j.1).1 (ha0 j) (ha1 j) hcut_proj).trans hcut_eq

/-- Every finite family $(q_0, \dots, q_{m-1})$ of pairwise-orthogonal $*$-projections in
$M^\omega$ lifts to a family $(p_0, \dots, p_{m-1})$ of pairwise-orthogonal $*$-projections in
$\ell^\infty(M)$ with $\pi(p_j) = q_j$ for every $j \in \mathrm{Fin}\, m$. -/
theorem exists_orthoProj_lift_of_ultraproduct (ω : Ultrafilter ℕ) (m : ℕ)
    {q : Fin m → MatrixTracialUltraproduct ω}
    (hq_proj : ∀ j : Fin m, IsStarProjection (q j))
    (hq_orth : ∀ i j : Fin m, i ≠ j → q i * q j = 0) :
    ∃ p : Fin m → MatrixSeqAlgebra,
      (∀ j : Fin m, IsStarProjection (p j)) ∧
      (∀ i j : Fin m, i ≠ j → p i * p j = 0) ∧
      (∀ j : Fin m, matrixUltraproductQuotHom ω (p j) = q j) := by
  obtain ⟨p, hp_proj, hp_orth, _, hp_lift⟩ :=
    exists_orthoProj_lift_from ω isStarProjection_zero_self m hq_proj hq_orth (fun _ ↦ by simp)
  exact ⟨p, hp_proj, hp_orth, hp_lift⟩

private lemma exists_cornerCompletePVM_lift_of_ultraproduct (ω : Ultrafilter ℕ) (m : ℕ) [NeZero m]
    {P₀ : MatrixSeqAlgebra} (hP₀ : IsStarProjection P₀)
    {q : Fin m → MatrixTracialUltraproduct ω}
    (hq_proj : ∀ j : Fin m, IsStarProjection (q j))
    (hq_orth : ∀ i j : Fin m, i ≠ j → q i * q j = 0)
    (hq_sum : ∑ j : Fin m, q j = matrixUltraproductQuotHom ω P₀) :
    ∃ p : Fin m → MatrixSeqAlgebra,
      (∀ j : Fin m, IsStarProjection (p j)) ∧
      (∀ i j : Fin m, i ≠ j → p i * p j = 0) ∧
      (∑ j : Fin m, p j = P₀) ∧
      (∀ j : Fin m, matrixUltraproductQuotHom ω (p j) = q j) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hQ₀, _, _⟩ := isStarProjection_one_sub hP₀
  have hq_Q₀ : ∀ j : Fin m, matrixUltraproductQuotHom ω (1 - P₀) * q j = 0 := fun j ↦ by
    rw [map_sub, map_one, sub_mul, one_mul, ← hq_sum, Finset.sum_mul,
      Finset.sum_eq_single j (fun i _ hij ↦ hq_orth i j hij)
        (fun hj ↦ False.elim (hj (Finset.mem_univ j))),
      (hq_proj j).isIdempotentElem.eq, sub_self]
  obtain ⟨p₀, hp₀_proj, hp₀_orth, hp₀_Q₀, hp₀_lift⟩ :=
    exists_orthoProj_lift_from ω hQ₀ m hq_proj hq_orth hq_Q₀
  let S : MatrixSeqAlgebra := ∑ j : Fin m, p₀ j
  have hS_mul : ∀ j : Fin m, S * p₀ j = p₀ j ∧ p₀ j * S = p₀ j := fun j ↦ by
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_mul, Finset.sum_eq_single j (fun i _ hij ↦ hp₀_orth i j hij)
        (fun hj ↦ False.elim (hj (Finset.mem_univ j))), (hp₀_proj j).isIdempotentElem.eq]
    · rw [Finset.mul_sum, Finset.sum_eq_single j (fun i _ hij ↦ hp₀_orth j i hij.symm)
        (fun hj ↦ False.elim (hj (Finset.mem_univ j))), (hp₀_proj j).isIdempotentElem.eq]
  have hS_proj : IsStarProjection S := by
    refine ⟨?_, ?_⟩
    · change S * S = S
      dsimp only [S]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (hS_mul j).2
    · change star S = S
      dsimp only [S]
      rw [star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hp₀_proj j).isSelfAdjoint.star_eq
  have hS_P₀ : S * P₀ = S ∧ P₀ * S = S := by
    have h1 : (1 - P₀) * S = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ (hp₀_Q₀ j).1
    have h2 : S * (1 - P₀) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ ↦ (hp₀_Q₀ j).2
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact ⟨h2.symm, h1.symm⟩
  let R : MatrixSeqAlgebra := P₀ - S
  have hR_proj : IsStarProjection R := by
    refine ⟨?_, ?_⟩
    · change (P₀ - S) * (P₀ - S) = P₀ - S
      rw [sub_mul, mul_sub, mul_sub, hP₀.isIdempotentElem.eq, hS_P₀.1, hS_P₀.2,
        hS_proj.isIdempotentElem.eq]
      abel
    · change star (P₀ - S) = P₀ - S
      rw [star_sub, hP₀.isSelfAdjoint.star_eq, hS_proj.isSelfAdjoint.star_eq]
  have hR_S : R * S = 0 ∧ S * R = 0 :=
    ⟨by rw [sub_mul, hS_P₀.2, hS_proj.isIdempotentElem.eq, sub_self],
     by rw [mul_sub, hS_P₀.1, hS_proj.isIdempotentElem.eq, sub_self]⟩
  have hp₀_R : ∀ j : Fin m, p₀ j * R = 0 ∧ R * p₀ j = 0 := fun j ↦
    ⟨by calc p₀ j * R = (p₀ j * S) * R := by rw [(hS_mul j).2]
          _ = p₀ j * (S * R) := by rw [mul_assoc]
          _ = 0 := by rw [hR_S.2, mul_zero],
     by calc R * p₀ j = R * (S * p₀ j) := by rw [(hS_mul j).1]
          _ = (R * S) * p₀ j := by rw [← mul_assoc]
          _ = 0 := by rw [hR_S.1, zero_mul]⟩
  have hR_null : matrixUltraproductQuotHom ω R = 0 := by
    rw [map_sub, map_sum]
    have hsum : ∑ j : Fin m, matrixUltraproductQuotHom ω (p₀ j) = ∑ j : Fin m, q j :=
      Finset.sum_congr rfl fun j _ ↦ hp₀_lift j
    rw [hsum, hq_sum, sub_self]
  let j0 : Fin m := ⟨0, hm_pos⟩
  let p : Fin m → MatrixSeqAlgebra := fun j ↦ if j = j0 then p₀ j + R else p₀ j
  refine ⟨p, fun j ↦ ?_, fun i j hij ↦ ?_, ?_, fun j ↦ ?_⟩
  · dsimp only [p]
    by_cases hj : j = j0
    · rw [ite_eq_left hj]
      refine ⟨?_, ?_⟩
      · change (p₀ j + R) * (p₀ j + R) = p₀ j + R
        rw [add_mul, mul_add, mul_add, (hp₀_proj j).isIdempotentElem.eq,
          hR_proj.isIdempotentElem.eq, (hp₀_R j).1, (hp₀_R j).2, add_zero, zero_add]
      · change star (p₀ j + R) = p₀ j + R
        rw [star_add, (hp₀_proj j).isSelfAdjoint.star_eq, hR_proj.isSelfAdjoint.star_eq]
    · rw [ite_eq_right hj]
      exact hp₀_proj j
  · dsimp only [p]
    by_cases hi : i = j0
    · have hj : j ≠ j0 := fun hj0 ↦ hij (hi.trans hj0.symm)
      rw [ite_eq_left hi, ite_eq_right hj, add_mul, hp₀_orth i j hij, (hp₀_R j).2, add_zero]
    · rw [ite_eq_right hi]
      by_cases hj : j = j0
      · rw [ite_eq_left hj, mul_add, hp₀_orth i j hij, (hp₀_R i).1, add_zero]
      · rw [ite_eq_right hj, hp₀_orth i j hij]
  · have hsplit : (∑ j : Fin m, p j) = S + R := by
      dsimp only [p]
      rw [← Finset.sum_erase_add Finset.univ (fun j : Fin m ↦ if j = j0 then p₀ j + R else p₀ j)
        (Finset.mem_univ j0), ite_eq_left rfl]
      have herase :
          ∑ x ∈ Finset.univ.erase j0, (if x = j0 then p₀ x + R else p₀ x) =
          ∑ x ∈ Finset.univ.erase j0, p₀ x :=
        Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
      rw [herase, ← add_assoc, Finset.sum_erase_add Finset.univ p₀ (Finset.mem_univ j0)]
    rw [hsplit]
    change S + (P₀ - S) = P₀
    abel
  · dsimp only [p]
    by_cases hj : j = j0
    · rw [ite_eq_left hj, map_add, hp₀_lift j, hR_null, add_zero]
    · rw [ite_eq_right hj, hp₀_lift j]

/-- Every complete PVM $(q_0, \dots, q_{m-1})$ in $M^\omega$ lifts to a complete PVM
$(p_0, \dots, p_{m-1})$ in $\ell^\infty(M)$ with $\pi(p_j) = q_j$ for every
$j \in \mathrm{Fin}\, m$. -/
theorem exists_completePVM_lift_of_ultraproduct (ω : Ultrafilter ℕ) (m : ℕ) [NeZero m]
    {q : Fin m → MatrixTracialUltraproduct ω} (hq : IsCompletePVM q) :
    ∃ p : Fin m → MatrixSeqAlgebra,
      IsCompletePVM p ∧ ∀ j : Fin m, matrixUltraproductQuotHom ω (p j) = q j := by
  have h1 : IsStarProjection (1 : MatrixSeqAlgebra) := ⟨mul_one _, star_one _⟩
  obtain ⟨p, hp_proj, hp_orth, hp_sum, hp_lift⟩ :=
    exists_cornerCompletePVM_lift_of_ultraproduct ω m h1 hq.1 hq.2.1 (by rw [hq.2.2, map_one])
  exact ⟨p, ⟨hp_proj, hp_orth, hp_sum⟩, hp_lift⟩

end OrthogonalProjectionLift

section AlgebraRepresentationLift

/-- Every (not necessarily unital) $*$-algebra homomorphism
$\varphi : C^*(\mathbb{Z}/m) \to_{\star\mathrm{na}} M^\omega$ lifts to a $*$-algebra
homomorphism $\tilde{\varphi} : C^*(\mathbb{Z}/m) \to_{\star\mathrm{na}} \ell^\infty(M)$ such
that $\pi \circ \tilde{\varphi} = \varphi$. -/
theorem exists_cyclicPVMAlgebra_nonUnital_lift_of_ultraproduct (ω : Ultrafilter ℕ) (m : ℕ)
    [NeZero m] (φ : CyclicPVMAlgebra m →⋆ₙₐ[ℂ] MatrixTracialUltraproduct ω) :
    ∃ φtilde : CyclicPVMAlgebra m →⋆ₙₐ[ℂ] MatrixSeqAlgebra,
      (matrixUltraproductQuotHom ω).toNonUnitalStarAlgHom.comp φtilde = φ := by
  have hq_proj : ∀ j : Fin m, IsStarProjection (φ (cyclicPVM m j)) := fun j ↦
    ⟨by change φ (cyclicPVM m j) * φ (cyclicPVM m j) = φ (cyclicPVM m j)
        rw [← map_mul, cyclicPVM_mul_self],
     by change star (φ (cyclicPVM m j)) = φ (cyclicPVM m j)
        rw [← map_star, star_cyclicPVM]⟩
  have hq_orth : ∀ i j : Fin m, i ≠ j → φ (cyclicPVM m i) * φ (cyclicPVM m j) = 0 :=
    fun i j hij ↦ by rw [← map_mul, cyclicPVM_mul_of_ne m hij, map_zero]
  obtain ⟨p, hp_proj, hp_orth, hp_lift⟩ :=
    exists_orthoProj_lift_of_ultraproduct ω m hq_proj hq_orth
  let φtilde : CyclicPVMAlgebra m →⋆ₙₐ[ℂ] MatrixSeqAlgebra :=
    { toFun := fun x ↦ ∑ a : Fin m, cyclicPVMEquivPi m x a • p a
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [map_smul, smul_smul, Finset.smul_sum]
      map_mul' := fun x y ↦ by
        simp only [map_mul, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · rw [(hp_proj b).isIdempotentElem.eq, mul_comm]
        · intro a _ hab
          rw [hp_orth b a hab.symm, smul_zero]
        · intro hb
          exact False.elim (hb (Finset.mem_univ b))
      map_star' := fun x ↦ by
        simp only [map_star, Pi.star_apply, star_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [star_smul, (hp_proj a).isSelfAdjoint.star_eq] }
  refine ⟨φtilde, NonUnitalStarAlgHom.ext fun x ↦ ?_⟩
  change matrixUltraproductQuotHom ω (∑ a : Fin m, cyclicPVMEquivPi m x a • p a) = φ x
  rw [map_sum]
  have hx : x = ∑ a : Fin m, cyclicPVMEquivPi m x a • cyclicPVM m a := by
    rw [← cyclicPVMEquivPi_symm_apply, (cyclicPVMEquivPi m).symm_apply_apply]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, map_smul, hp_lift a]

/-- Every unital $*$-algebra homomorphism
$\varphi : C^*(\mathbb{Z}/m) \to_{\star\mathrm{alg}} M^\omega$ lifts to a unital $*$-algebra
homomorphism $\tilde{\varphi} : C^*(\mathbb{Z}/m) \to_{\star\mathrm{alg}} \ell^\infty(M)$ such
that $\pi \circ \tilde{\varphi} = \varphi$. -/
theorem exists_cyclicPVMAlgebra_lift_of_ultraproduct (ω : Ultrafilter ℕ) (m : ℕ) [NeZero m]
    (φ : CyclicPVMAlgebra m →⋆ₐ[ℂ] MatrixTracialUltraproduct ω) :
    ∃ φtilde : CyclicPVMAlgebra m →⋆ₐ[ℂ] MatrixSeqAlgebra,
      (matrixUltraproductQuotHom ω).comp φtilde = φ := by
  have hq : IsCompletePVM (fun j : Fin m ↦ φ (cyclicPVM m j)) :=
    isCompletePVM_map φ (isCompletePVM_cyclicPVM m)
  obtain ⟨p, hp, hp_lift⟩ := exists_completePVM_lift_of_ultraproduct ω m hq
  refine ⟨cyclicPVMLift m ⟨p, hp⟩, cyclicPVMHom_ext m fun j ↦ ?_⟩
  change matrixUltraproductQuotHom ω (cyclicPVMLift m ⟨p, hp⟩ (cyclicPVM m j)) = φ (cyclicPVM m j)
  rw [cyclicPVMLift_apply, hp_lift j]

/-- Every (not necessarily unital) $*$-algebra homomorphism
$\varphi : C^*(X \mid m) \to_{\star\mathrm{na}} M^\omega$ lifts to a $*$-algebra homomorphism
$\tilde{\varphi} : C^*(X \mid m) \to_{\star\mathrm{na}} \ell^\infty(M)$ such that
$\pi \circ \tilde{\varphi} = \varphi$. -/
theorem exists_playerAlgebra_nonUnital_lift_of_ultraproduct (ω : Ultrafilter ℕ) (X : Type*)
    (m : ℕ) [NeZero m] (φ : PlayerAlgebra X m →⋆ₙₐ[ℂ] MatrixTracialUltraproduct ω) :
    ∃ φtilde : PlayerAlgebra X m →⋆ₙₐ[ℂ] MatrixSeqAlgebra,
      (matrixUltraproductQuotHom ω).toNonUnitalStarAlgHom.comp φtilde = φ := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let j0 : Fin m := ⟨0, hm_pos⟩
  have hq₀_proj : IsStarProjection (φ 1) :=
    ⟨by change φ 1 * φ 1 = φ 1; rw [← map_mul, mul_one],
     by change star (φ 1) = φ 1; rw [← map_star, star_one]⟩
  obtain ⟨p1, hp1_proj, _, hp1_lift⟩ :=
    exists_orthoProj_lift_of_ultraproduct ω 1 (q := fun _ ↦ φ 1)
      (fun _ ↦ hq₀_proj) (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))
  let P₀ : MatrixSeqAlgebra := p1 ⟨0, Nat.zero_lt_one⟩
  have hP₀ : IsStarProjection P₀ := hp1_proj ⟨0, Nat.zero_lt_one⟩
  have hP₀_lift : matrixUltraproductQuotHom ω P₀ = φ 1 := hp1_lift ⟨0, Nat.zero_lt_one⟩
  have hp_ex : ∀ x : X, ∃ px : Fin m → MatrixSeqAlgebra,
      (∀ a : Fin m, IsStarProjection (px a)) ∧
      (∀ a b : Fin m, a ≠ b → px a * px b = 0) ∧
      (∑ a : Fin m, px a = P₀) ∧
      (∀ a : Fin m, matrixUltraproductQuotHom ω (px a) = φ (playerGen x a)) := fun x ↦
    exists_cornerCompletePVM_lift_of_ultraproduct ω m hP₀
      (fun a ↦ ⟨by change φ (playerGen x a) * φ (playerGen x a) = φ (playerGen x a)
                   rw [← map_mul, playerGen_mul_self],
                by change star (φ (playerGen x a)) = φ (playerGen x a)
                   rw [← map_star, star_playerGen]⟩)
      (fun a b hab ↦ by rw [← map_mul, playerGen_mul_of_ne x hab, map_zero])
      (by rw [← map_sum, sum_playerGen, hP₀_lift])
  choose p hp_proj hp_orth hp_sum hp_lift using hp_ex
  have hp_P₀ : ∀ (x : X) (a : Fin m), P₀ * p x a = p x a ∧ p x a * P₀ = p x a := fun x a ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hp_sum x, Finset.sum_mul, Finset.sum_eq_single a (fun b _ hba ↦ hp_orth x b a hba)
        (fun ha ↦ False.elim (ha (Finset.mem_univ a))), (hp_proj x a).isIdempotentElem.eq]
    · rw [← hp_sum x, Finset.mul_sum, Finset.sum_eq_single a
        (fun b _ hba ↦ hp_orth x a b hba.symm)
        (fun ha ↦ False.elim (ha (Finset.mem_univ a))), (hp_proj x a).isIdempotentElem.eq]
  obtain ⟨h1P₀, h1P₀_P₀, hP₀_1P₀⟩ := isStarProjection_one_sub hP₀
  have hp_1P₀ : ∀ (x : X) (a : Fin m), p x a * (1 - P₀) = 0 ∧ (1 - P₀) * p x a = 0 :=
    fun x a ↦ ⟨by rw [mul_sub, mul_one, (hp_P₀ x a).2, sub_self],
      by rw [sub_mul, one_mul, (hp_P₀ x a).1, sub_self]⟩
  let ptilde : X → Fin m → MatrixSeqAlgebra := fun x a ↦
    if a = j0 then p x a + (1 - P₀) else p x a
  have hptilde : ∀ x : X, IsCompletePVM (ptilde x) := fun x ↦ by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · dsimp only [ptilde]
      by_cases ha : a = j0
      · rw [ite_eq_left ha]
        refine ⟨?_, ?_⟩
        · change (p x a + (1 - P₀)) * (p x a + (1 - P₀)) = p x a + (1 - P₀)
          rw [add_mul, mul_add, mul_add, (hp_proj x a).isIdempotentElem.eq,
            h1P₀.isIdempotentElem.eq, (hp_1P₀ x a).1, (hp_1P₀ x a).2, add_zero, zero_add]
        · change star (p x a + (1 - P₀)) = p x a + (1 - P₀)
          rw [star_add, (hp_proj x a).isSelfAdjoint.star_eq, h1P₀.isSelfAdjoint.star_eq]
      · rw [ite_eq_right ha]
        exact hp_proj x a
    · dsimp only [ptilde]
      by_cases ha : a = j0
      · have hb : b ≠ j0 := fun hb0 ↦ hab (ha.trans hb0.symm)
        rw [ite_eq_left ha, ite_eq_right hb, add_mul, hp_orth x a b hab, (hp_1P₀ x b).2, add_zero]
      · rw [ite_eq_right ha]
        by_cases hb : b = j0
        · rw [ite_eq_left hb, mul_add, hp_orth x a b hab, (hp_1P₀ x a).1, add_zero]
        · rw [ite_eq_right hb, hp_orth x a b hab]
    · have hsplit : (∑ a : Fin m, ptilde x a) = (∑ a : Fin m, p x a) + (1 - P₀) := by
        dsimp only [ptilde]
        rw [← Finset.sum_erase_add Finset.univ
          (fun a : Fin m ↦ if a = j0 then p x a + (1 - P₀) else p x a)
          (Finset.mem_univ j0), ite_eq_left rfl]
        have herase :
            ∑ a ∈ Finset.univ.erase j0, (if a = j0 then p x a + (1 - P₀) else p x a) =
            ∑ a ∈ Finset.univ.erase j0, p x a :=
          Finset.sum_congr rfl fun a ha ↦ ite_eq_right (Finset.ne_of_mem_erase ha)
        rw [herase, ← add_assoc, Finset.sum_erase_add Finset.univ (p x) (Finset.mem_univ j0)]
      rw [hsplit, hp_sum x]
      abel
  have hptilde_P₀ : ∀ (x : X) (a : Fin m),
      P₀ * ptilde x a = p x a ∧ ptilde x a * P₀ = p x a := fun x a ↦ by
    dsimp only [ptilde]
    by_cases ha : a = j0
    · rw [ite_eq_left ha, mul_add, add_mul, (hp_P₀ x a).1, (hp_P₀ x a).2, hP₀_1P₀, h1P₀_P₀,
        add_zero]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right ha]
      exact hp_P₀ x a
  let Φ : PlayerAlgebra X m →⋆ₐ[ℂ] MatrixSeqAlgebra := playerAlgebraLift X m ⟨ptilde, hptilde⟩
  have hΦ_cont : Continuous Φ :=
    AddMonoidHomClass.continuous_of_bound Φ 1 fun u ↦
      (NonUnitalStarAlgHom.norm_apply_le Φ.toNonUnitalStarAlgHom u).trans (by rw [one_mul])
  have hP₀_comm : ∀ u : PlayerAlgebra X m, P₀ * Φ u = Φ u * P₀ := by
    let Z : StarSubalgebra ℂ (PlayerAlgebra X m) :=
      { carrier := { u | P₀ * Φ u = Φ u * P₀ }
        add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
          change P₀ * Φ (u₁ + u₂) = Φ (u₁ + u₂) * P₀
          rw [map_add, mul_add, add_mul, h₁, h₂]
        zero_mem' := by simp
        mul_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
          change P₀ * Φ (u₁ * u₂) = Φ (u₁ * u₂) * P₀
          rw [map_mul, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
        algebraMap_mem' := fun c ↦ by
          change P₀ * Φ (algebraMap ℂ (PlayerAlgebra X m) c) =
            Φ (algebraMap ℂ (PlayerAlgebra X m) c) * P₀
          rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
            mul_one, one_mul]
        star_mem' := fun {u} hu ↦ by
          change P₀ * Φ (star u) = Φ (star u) * P₀
          have h := congrArg star hu
          simpa [star_mul, map_star, hP₀.isSelfAdjoint.star_eq] using h.symm }
    have hle : StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) ≤ Z := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨x, a, rfl⟩
      change P₀ * Φ (playerGen x a) = Φ (playerGen x a) * P₀
      rw [playerAlgebraLift_apply, (hptilde_P₀ x a).1, (hptilde_P₀ x a).2]
    have hclosed : IsClosed (Z : Set (PlayerAlgebra X m)) :=
      isClosed_eq (continuous_const.mul hΦ_cont) (hΦ_cont.mul continuous_const)
    intro u
    have hu : u ∈ (Z : Set (PlayerAlgebra X m)) :=
      hclosed.closure_eq ▸ closure_mono hle ((dense_adjoin_playerGen X m) u)
    exact hu
  let φtilde : PlayerAlgebra X m →⋆ₙₐ[ℂ] MatrixSeqAlgebra :=
    { toFun := fun u ↦ P₀ * Φ u
      map_zero' := by simp
      map_add' := fun u v ↦ by rw [map_add, mul_add]
      map_smul' := fun c u ↦ by rw [map_smul, mul_smul_comm]; rfl
      map_mul' := fun u v ↦ by
        rw [map_mul]
        calc P₀ * (Φ u * Φ v) = (P₀ * P₀) * (Φ u * Φ v) := by rw [hP₀.isIdempotentElem.eq]
          _ = P₀ * ((P₀ * Φ u) * Φ v) := by simp only [mul_assoc]
          _ = P₀ * ((Φ u * P₀) * Φ v) := by rw [hP₀_comm u]
          _ = (P₀ * Φ u) * (P₀ * Φ v) := by simp only [mul_assoc]
      map_star' := fun u ↦ by
        rw [star_mul, hP₀.isSelfAdjoint.star_eq, ← map_star, ← hP₀_comm (star u)] }
  refine ⟨φtilde, NonUnitalStarAlgHom.ext fun u ↦ ?_⟩
  let ψ : PlayerAlgebra X m →⋆ₙₐ[ℂ] MatrixTracialUltraproduct ω :=
    (matrixUltraproductQuotHom ω).toNonUnitalStarAlgHom.comp φtilde
  change ψ u = φ u
  have hψ_cont : Continuous ψ :=
    AddMonoidHomClass.continuous_of_bound ψ 1 fun v ↦
      (NonUnitalStarAlgHom.norm_apply_le ψ v).trans (by rw [one_mul])
  have hφ_cont : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun v ↦
      (NonUnitalStarAlgHom.norm_apply_le φ v).trans (by rw [one_mul])
  let S : StarSubalgebra ℂ (PlayerAlgebra X m) :=
    { carrier := { v | ψ v = φ v }
      add_mem' := fun {v₁ v₂} h₁ h₂ ↦ by
        change ψ (v₁ + v₂) = φ (v₁ + v₂)
        rw [map_add, map_add, h₁, h₂]
      zero_mem' := by simp
      mul_mem' := fun {v₁ v₂} h₁ h₂ ↦ by
        change ψ (v₁ * v₂) = φ (v₁ * v₂)
        rw [map_mul, map_mul, h₁, h₂]
      algebraMap_mem' := fun c ↦ by
        change ψ (algebraMap ℂ (PlayerAlgebra X m) c) = φ (algebraMap ℂ (PlayerAlgebra X m) c)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul]
        congr 1
        change matrixUltraproductQuotHom ω (P₀ * Φ 1) = φ 1
        rw [map_one, mul_one, hP₀_lift]
      star_mem' := fun {v} hv ↦ by
        change ψ (star v) = φ (star v)
        rw [map_star, map_star, hv] }
  have hle : StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) ≤ S := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨x, a, rfl⟩
    change matrixUltraproductQuotHom ω (P₀ * Φ (playerGen x a)) = φ (playerGen x a)
    rw [playerAlgebraLift_apply, (hptilde_P₀ x a).1, hp_lift x a]
  have hclosed : IsClosed (S : Set (PlayerAlgebra X m)) := isClosed_eq hψ_cont hφ_cont
  have hu : u ∈ (S : Set (PlayerAlgebra X m)) :=
    hclosed.closure_eq ▸ closure_mono hle ((dense_adjoin_playerGen X m) u)
  exact hu

/-- Every unital $*$-algebra homomorphism
$\varphi : C^*(X \mid m) \to_{\star\mathrm{alg}} M^\omega$ lifts to a unital $*$-algebra
homomorphism $\tilde{\varphi} : C^*(X \mid m) \to_{\star\mathrm{alg}} \ell^\infty(M)$ such that
$\pi \circ \tilde{\varphi} = \varphi$. -/
theorem exists_playerAlgebra_lift_of_ultraproduct (ω : Ultrafilter ℕ) (X : Type*)
    (m : ℕ) [NeZero m] (φ : PlayerAlgebra X m →⋆ₐ[ℂ] MatrixTracialUltraproduct ω) :
    ∃ φtilde : PlayerAlgebra X m →⋆ₐ[ℂ] MatrixSeqAlgebra,
      (matrixUltraproductQuotHom ω).comp φtilde = φ := by
  have hp_ex : ∀ x : X, ∃ px : Fin m → MatrixSeqAlgebra,
      IsCompletePVM px ∧ ∀ j : Fin m, matrixUltraproductQuotHom ω (px j) = φ (playerGen x j) :=
    fun x ↦ exists_completePVM_lift_of_ultraproduct ω m
      (isCompletePVM_map φ (isCompletePVM_playerGen x))
  choose p hp hp_lift using hp_ex
  refine ⟨playerAlgebraLift X m ⟨p, hp⟩, playerAlgebraHom_ext fun x j ↦ ?_⟩
  change matrixUltraproductQuotHom ω (playerAlgebraLift X m ⟨p, hp⟩ (playerGen x j)) =
    φ (playerGen x j)
  rw [playerAlgebraLift_apply, hp_lift x j]

end AlgebraRepresentationLift

end Papers.arxiv_2209_07940

end
