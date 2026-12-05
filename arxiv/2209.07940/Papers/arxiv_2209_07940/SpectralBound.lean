module

public import Papers.arxiv_2209_07940.MatrixUltraproduct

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
# Optimal Spectral-Projection $L^2$-Distance Bound

Formalizes Lemma `\ref{2-NORM-BOUND}` (Section 3, `Ingredients.tex`) of Alexander Frei's
*"Connes implies Tsirelson: a simple proof"* (`arXiv:2209.07940`): for any positive matrix
contraction $a \in M_n(\mathbb{C})$ and its spectral projection $p(a) = 1_{[1/2, 1]}(a)$,
$$\|a - p(a)\|_\phi \le 2 \|a^2 - a\|_\phi$$
holds uniformly over all positive linear functionals (in particular all states) $\phi$, and the
factor $2$ is optimal for every state (in particular every faithful state), witnessed by
$a = \frac{1}{2} \cdot 1$.

## Main declarations

- `Papers.«arxiv-2209.07940».stateL2NormSq`, `Papers.«arxiv-2209.07940».stateL2Norm`: state
  $L^2$-seminorm $\|x\|_\phi = (\mathrm{Re}\,\phi(x^* x))^{1/2}$ for positive linear functionals
  $\phi$.
- `Papers.«arxiv-2209.07940».matrixSpectralProj`: spectral projection $1_{[1/2, 1]}(a)$ on
  $M_n(\mathbb{C})$.
- `Papers.«arxiv-2209.07940».isStarProjection_matrixSpectralProj`: $p(a)$ is a $*$-projection.
- `Papers.«arxiv-2209.07940».matrixSpectralProj_stateL2Norm_le`: optimal $L^2$-bound
  $\|a - p(a)\|_\phi \le 2 \|a^2 - a\|_\phi$ uniformly over positive contractions and positive
  linear functionals.
- `Papers.«arxiv-2209.07940».matrixSpectralProj_stateL2Norm_optimal`,
  `Papers.«arxiv-2209.07940».not_exists_strictly_better_spectralProj_bound`: optimality of the
  constant $2$ for every state at $a = \frac{1}{2} \cdot 1$.

## Source correspondence

- `Ingredients.tex`, Section 3, Lemma `\ref{2-NORM-BOUND}`.
-/

@[expose] public noncomputable section

open scoped BigOperators CStarAlgebra ComplexOrder Matrix

namespace Papers.arxiv_2209_07940

open CStarAlgebra

section StateL2AndSpectralProjection

/-- Squared state $L^2$-seminorm $\|x\|_\phi^2 = \mathrm{Re}\,\phi(x^* x)$ associated with a
positive linear functional $\phi : A \to_p \mathbb{C}$. -/
def stateL2NormSq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (φ : A →ₚ[ℂ] ℂ) (x : A) : ℝ :=
  (φ (star x * x)).re

/-- State $L^2$-seminorm $\|x\|_\phi = (\mathrm{Re}\,\phi(x^* x))^{1/2}$ associated with a
positive linear functional $\phi : A \to_p \mathbb{C}$. -/
def stateL2Norm {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (φ : A →ₚ[ℂ] ℂ) (x : A) : ℝ :=
  Real.sqrt (stateL2NormSq φ x)

lemma stateL2NormSq_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ stateL2NormSq φ x :=
  (Complex.nonneg_iff.mp (φ.map_nonneg (star_mul_self_nonneg x))).1

lemma stateL2Norm_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (φ : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ stateL2Norm φ x :=
  Real.sqrt_nonneg _

lemma stateL2Norm_sq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (x : A) : stateL2Norm φ x ^ 2 = stateL2NormSq φ x :=
  Real.sq_sqrt (stateL2NormSq_nonneg φ x)

/-- Hermitian symmetrization $\frac{1}{2}(x + x^*)$ of a matrix $x \in M_n(\mathbb{C})$. -/
def symmPart {n : Type*} (x : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (x + star x)

lemma symmPart_def {n : Type*} (x : CStarMatrix n n ℂ) :
    symmPart x = ((1 / 2 : ℝ) : ℂ) • (x + star x) := rfl

lemma isSelfAdjoint_symmPart {n : Type*} (x : CStarMatrix n n ℂ) :
    IsSelfAdjoint (symmPart x) := by
  rw [IsSelfAdjoint, symmPart, star_smul, star_add, star_star, add_comm]
  simp

lemma symmPart_eq_of_isSelfAdjoint {n : Type*} {x : CStarMatrix n n ℂ}
    (hx : IsSelfAdjoint x) : symmPart x = x := by
  rw [symmPart, hx.star_eq, ← two_smul ℂ x, smul_smul]
  norm_num

lemma symmPart_eq_of_nonneg {n : Type*} [Fintype n] {x : CStarMatrix n n ℂ} (hx : 0 ≤ x) :
    symmPart x = x :=
  symmPart_eq_of_isSelfAdjoint
    (CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero.mp hx).1

lemma isHermitian_of_isSelfAdjoint {n : Type*}
    {x : CStarMatrix n n ℂ} (hx : IsSelfAdjoint x) :
    (CStarMatrix.ofMatrix.symm x).IsHermitian := by
  rw [Matrix.IsHermitian, ← CStarMatrix.ofMatrix_symm_star, hx.star_eq]

lemma isHermitian_symmPart {n : Type*} (x : CStarMatrix n n ℂ) :
    (CStarMatrix.ofMatrix.symm (symmPart x)).IsHermitian :=
  isHermitian_of_isSelfAdjoint (isSelfAdjoint_symmPart x)

/-- Unitary conjugation $U \mathrm{diag}(d) U^*$ viewed in `CStarMatrix n n ℂ`. -/
def unitaryDiag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) : CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)

lemma unitaryDiag_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) :
    unitaryDiag U d = CStarMatrix.ofMatrix (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) := rfl

lemma ofMatrix_symm_unitaryDiag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) :
    CStarMatrix.ofMatrix.symm (unitaryDiag U d) =
      U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
  simp only [unitaryDiag, Equiv.symm_apply_apply]

lemma unitaryDiag_sub {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d₁ d₂ : n → ℝ) :
    unitaryDiag U d₁ - unitaryDiag U d₂ = unitaryDiag U (fun i ↦ d₁ i - d₂ i) := by
  have hdiag : Matrix.diagonal (fun i ↦ ((d₁ i - d₂ i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) - Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [unitaryDiag, unitaryDiag, unitaryDiag]
  change CStarMatrix.ofMatrix ((U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ) -
      (U * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Uᴴ)) =
    CStarMatrix.ofMatrix (U * Matrix.diagonal (fun i ↦ ((d₁ i - d₂ i : ℝ) : ℂ)) * Uᴴ)
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]

private lemma unitaryDiag_smul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (c : ℝ) (d : n → ℝ) :
    ((c : ℝ) : ℂ) • unitaryDiag U d = unitaryDiag U (fun i ↦ c * d i) := by
  have hdiag : Matrix.diagonal (fun i ↦ ((c * d i : ℝ) : ℂ)) =
      ((c : ℝ) : ℂ) • Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [unitaryDiag, unitaryDiag]
  change CStarMatrix.ofMatrix (((c : ℝ) : ℂ) •
      (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)) =
    CStarMatrix.ofMatrix (U * Matrix.diagonal (fun i ↦ ((c * d i : ℝ) : ℂ)) * Uᴴ)
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

lemma unitaryDiag_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (d₁ d₂ : n → ℝ) :
    unitaryDiag U d₁ * unitaryDiag U d₂ = unitaryDiag U (fun i ↦ d₁ i * d₂ i) := by
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [unitaryDiag, CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply]
  have hdiag : Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((d₁ i * d₂ i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    push_cast
    rfl
  calc (U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Matrix.diagonal (fun i ↦ (d₂ i : ℂ))) *
          Uᴴ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ ((d₁ i * d₂ i : ℝ) : ℂ)) * Uᴴ := by
        rw [hdiag]

lemma unitaryDiag_star {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) :
    star (unitaryDiag U d) = unitaryDiag U d := by
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [unitaryDiag, CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hdiag : (Matrix.diagonal (fun i ↦ (d i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  rw [hdiag, Matrix.mul_assoc]

lemma unitaryDiag_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) :
    unitaryDiag U (fun _ ↦ 1) = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [unitaryDiag, Equiv.symm_apply_apply, Complex.ofReal_one, Matrix.diagonal_one,
    Matrix.mul_one, hU]
  rfl

lemma unitaryDiag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ unitaryDiag U d := by
  let S := unitaryDiag U (fun i ↦ Real.sqrt (d i))
  have hsq : star S * S = unitaryDiag U d := by
    rw [unitaryDiag_star, unitaryDiag_mul hU]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hd i)
  rw [← hsq]
  exact star_mul_self_nonneg S

lemma unitaryDiag_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    {d : n → ℝ} (hd : ∀ i, d i ≤ 1) :
    unitaryDiag U d ≤ 1 := by
  rw [← sub_nonneg, ← unitaryDiag_one hUr, unitaryDiag_sub]
  exact unitaryDiag_nonneg hUl fun i ↦ sub_nonneg.mpr (hd i)

lemma unitaryDiag_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    CStarMatrix.ofMatrix A =
      unitaryDiag (hA.eigenvectorUnitary : Matrix n n ℂ) hA.eigenvalues := by
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [unitaryDiag, Equiv.symm_apply_apply]
  exact hA.spectral_theorem

private lemma eigenvalues_symmPart_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {a : CStarMatrix n n ℂ} (ha : 0 ≤ a) (i : n) :
    0 ≤ (isHermitian_symmPart a).eigenvalues i := by
  let hS := isHermitian_symmPart a
  let S := CStarMatrix.ofMatrix.symm (symmPart a)
  let u : n → ℂ := ⇑(hS.eigenvectorBasis i)
  have hS_eq : S = CStarMatrix.ofMatrix.symm a := by
    simp only [S, symmPart_eq_of_nonneg ha]
  have hq : 0 ≤ ∑ r : n, ∑ s : n, star (u r) * a r s * u s :=
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha u
  have hsum : (∑ r : n, ∑ s : n, star (u r) * a r s * u s) =
      dotProduct (star u) (S *ᵥ u) := by
    rw [hS_eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rfl
  rw [hsum] at hq
  have heig : hS.eigenvalues i = RCLike.re (dotProduct (star u) (S *ᵥ u)) :=
    hS.eigenvalues_eq i
  rw [heig]
  exact (Complex.nonneg_iff.mp hq).1

private lemma eigenvalues_symmPart_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {a : CStarMatrix n n ℂ} (ha : a ≤ 1) (i : n) :
    (isHermitian_symmPart a).eigenvalues i ≤ 1 := by
  let hS := isHermitian_symmPart a
  let S := CStarMatrix.ofMatrix.symm (symmPart a)
  let u : n → ℂ := ⇑(hS.eigenvectorBasis i)
  have hsa_sub : IsSelfAdjoint (1 - a) :=
    (CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero.mp (sub_nonneg.mpr ha)).1
  have hsa : IsSelfAdjoint a := by
    rw [IsSelfAdjoint]
    have h := congrArg (1 - ·) hsa_sub.star_eq
    simpa [star_sub, star_one] using h
  have hS_eq : S = CStarMatrix.ofMatrix.symm a := by
    simp only [S, symmPart_eq_of_isSelfAdjoint hsa]
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha
  have hq : 0 ≤ ∑ r : n, ∑ s : n, star (u r) * (1 - a) r s * u s :=
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp h1a u
  have hsum : (∑ r : n, ∑ s : n, star (u r) * (1 - a) r s * u s) =
      dotProduct (star u) ((1 - S) *ᵥ u) := by
    rw [hS_eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rfl
  have hdot1 : dotProduct (star u) u = 1 := by
    have hucol : (hS.eigenvectorUnitary : Matrix n n ℂ) *ᵥ Pi.single i (1 : ℂ) = u :=
      hS.eigenvectorUnitary_mulVec i
    have hUl : (hS.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hS.eigenvectorUnitary = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
    rw [← hucol, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUl,
      Matrix.vecMul_one]
    simp [dotProduct, Pi.single_apply]
  have hsplit : dotProduct (star u) ((1 - S) *ᵥ u) = 1 - dotProduct (star u) (S *ᵥ u) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hdot1]
  rw [hsum, hsplit] at hq
  have hre : 0 ≤ 1 - hS.eigenvalues i := by
    have hq_re := (Complex.nonneg_iff.mp hq).1
    have heig : hS.eigenvalues i = (dotProduct (star u) (S *ᵥ u)).re := hS.eigenvalues_eq i
    rw [Complex.sub_re, Complex.one_re, ← heig] at hq_re
    exact hq_re
  linarith

lemma cstarMatrix_le_one_of_nonneg_of_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {a : CStarMatrix n n ℂ} (ha : 0 ≤ a) (hnorm : ‖a‖ ≤ 1) : a ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg a ha).mp hnorm

lemma cstarMatrix_norm_le_one_of_nonneg_of_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {a : CStarMatrix n n ℂ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : ‖a‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg a ha).mpr ha1

/-- Spectral projection $p(a) = 1_{[1/2, 1]}(a)$ on the interval $[1/2, 1] \subset \mathbb{R}$
for a matrix $a \in M_n(\mathbb{C})$ (applied to its Hermitian part $\frac{1}{2}(a + a^*)$). -/
def matrixSpectralProj {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  let hS := isHermitian_symmPart x
  unitaryDiag (hS.eigenvectorUnitary : Matrix n n ℂ)
    (fun i ↦ if (1 / 2 : ℝ) ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ 1 then 1 else 0)

/-- The spectral projection `matrixSpectralProj x` is a $*$-projection in $M_n(\mathbb{C})$. -/
theorem isStarProjection_matrixSpectralProj {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : IsStarProjection (matrixSpectralProj x) := by
  let hS := isHermitian_symmPart x
  let U : Matrix n n ℂ := hS.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
  refine ⟨?_, ?_⟩
  · change matrixSpectralProj x * matrixSpectralProj x = matrixSpectralProj x
    rw [matrixSpectralProj, unitaryDiag_mul hUl]
    congr 1
    funext i
    split_ifs <;> ring
  · change star (matrixSpectralProj x) = matrixSpectralProj x
    exact unitaryDiag_star _ _

lemma norm_matrixSpectralProj_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (x : CStarMatrix n n ℂ) : ‖matrixSpectralProj x‖ ≤ 1 := by
  have hp := isStarProjection_matrixSpectralProj x
  refine cstarMatrix_norm_le_one_of_nonneg_of_le_one ?_ ?_
  · have hsq : star (matrixSpectralProj x) * matrixSpectralProj x = matrixSpectralProj x := by
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    exact hsq ▸ star_mul_self_nonneg _
  · let hS := isHermitian_symmPart x
    exact unitaryDiag_le_one
      (Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2)
      (Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2)
      fun i ↦ by split_ifs <;> norm_num

private lemma real_spectral_proj_sq_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let c : ℝ := if (1 / 2 : ℝ) ≤ x ∧ x ≤ 1 then 1 else 0
    0 ≤ 4 * (x ^ 2 - x) ^ 2 - (x - c) ^ 2 := by
  intro c
  by_cases hxh : (1 / 2 : ℝ) ≤ x
  · have hc : c = 1 := ite_eq_left ⟨hxh, hx1⟩
    rw [hc]
    have hfac : 4 * (x ^ 2 - x) ^ 2 - (x - 1) ^ 2 = (1 - x) ^ 2 * (4 * x ^ 2 - 1) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) (by nlinarith)
  · have hc : c = 0 := ite_eq_right (fun h ↦ hxh h.1)
    rw [hc]
    have hfac : 4 * (x ^ 2 - x) ^ 2 - (x - 0) ^ 2 = x ^ 2 * (4 * (1 - x) ^ 2 - 1) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) (by nlinarith)

/-- For every positive matrix contraction $a \in M_n(\mathbb{C})$ ($0 \le a$, $\|a\| \le 1$) and
every positive linear functional $\phi$ on $M_n(\mathbb{C})$, the spectral projection
$p(a) = 1_{[1/2, 1]}(a)$ satisfies $\|a - p(a)\|_\phi \le 2 \|a^2 - a\|_\phi$. -/
theorem matrixSpectralProj_stateL2Norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {a : CStarMatrix n n ℂ} (ha_nonneg : 0 ≤ a) (ha_norm : ‖a‖ ≤ 1)
    (φ : CStarMatrix n n ℂ →ₚ[ℂ] ℂ) :
    stateL2Norm φ (a - matrixSpectralProj a) ≤ 2 * stateL2Norm φ (a ^ 2 - a) := by
  have ha1 : a ≤ 1 := cstarMatrix_le_one_of_nonneg_of_norm_le_one ha_nonneg ha_norm
  have hsa : IsSelfAdjoint a :=
    (CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero.mp ha_nonneg).1
  let hS := isHermitian_symmPart a
  let U : Matrix n n ℂ := hS.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
  have ha_symm : symmPart a = a := symmPart_eq_of_isSelfAdjoint hsa
  have hS_eq : CStarMatrix.ofMatrix.symm a = CStarMatrix.ofMatrix.symm (symmPart a) := by
    rw [ha_symm]
  have ha_diag : a = unitaryDiag U hS.eigenvalues := by
    calc a = CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (symmPart a)) := by
          rw [← hS_eq, Equiv.apply_symm_apply]
      _ = unitaryDiag U hS.eigenvalues := unitaryDiag_spectral_eq hS
  let χ : n → ℝ := fun i ↦ if (1 / 2 : ℝ) ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ 1 then 1 else 0
  have hp_diag : matrixSpectralProj a = unitaryDiag U χ := rfl
  have hsub_diag : a - matrixSpectralProj a = unitaryDiag U (fun i ↦ hS.eigenvalues i - χ i) := by
    conv_lhs =>
      rw [hp_diag]
      rw [ha_diag]
    rw [unitaryDiag_sub]
  have hsq_diag : a ^ 2 - a = unitaryDiag U (fun i ↦ hS.eigenvalues i ^ 2 - hS.eigenvalues i) := by
    conv_lhs => rw [ha_diag]
    rw [sq, unitaryDiag_mul hUl, unitaryDiag_sub]
    congr 1
    funext i
    ring
  have hdom : star (a - matrixSpectralProj a) * (a - matrixSpectralProj a) ≤
      (4 : ℂ) • (star (a ^ 2 - a) * (a ^ 2 - a)) := by
    rw [← sub_nonneg]
    conv_rhs =>
      rw [hsub_diag, hsq_diag]
    rw [unitaryDiag_star, unitaryDiag_mul hUl, unitaryDiag_star, unitaryDiag_mul hUl]
    have h4 : ((4 : ℝ) : ℂ) •
        unitaryDiag U (fun i ↦ (hS.eigenvalues i ^ 2 - hS.eigenvalues i) *
          (hS.eigenvalues i ^ 2 - hS.eigenvalues i)) =
        unitaryDiag U (fun i ↦ 4 * (hS.eigenvalues i ^ 2 - hS.eigenvalues i) ^ 2) := by
      rw [unitaryDiag_smul]
      congr 1
      funext i
      ring
    change 0 ≤ ((4 : ℝ) : ℂ) • _ - _
    rw [h4, unitaryDiag_sub]
    refine unitaryDiag_nonneg hUl fun i ↦ ?_
    have h0 := eigenvalues_symmPart_nonneg ha_nonneg i
    have h1 := eigenvalues_symmPart_le_one ha1 i
    simpa only [sq] using real_spectral_proj_sq_bound h0 h1
  have hmono : stateL2NormSq φ (a - matrixSpectralProj a) ≤
      4 * stateL2NormSq φ (a ^ 2 - a) := by
    have hφ_nn : 0 ≤ φ ((4 : ℂ) • (star (a ^ 2 - a) * (a ^ 2 - a)) -
        star (a - matrixSpectralProj a) * (a - matrixSpectralProj a)) :=
      φ.map_nonneg (sub_nonneg.mpr hdom)
    rw [map_sub, map_smul, smul_eq_mul] at hφ_nn
    have hre := (Complex.nonneg_iff.mp hφ_nn).1
    have hre4 : ((4 : ℂ) * φ (star (a ^ 2 - a) * (a ^ 2 - a))).re =
        4 * (φ (star (a ^ 2 - a) * (a ^ 2 - a))).re := by
      change (((4 : ℝ) : ℂ) * φ (star (a ^ 2 - a) * (a ^ 2 - a))).re =
        4 * (φ (star (a ^ 2 - a) * (a ^ 2 - a))).re
      rw [Complex.re_ofReal_mul]
    rw [Complex.sub_re, hre4] at hre
    exact sub_nonneg.mp hre
  have hsq_le : stateL2Norm φ (a - matrixSpectralProj a) ^ 2 ≤
      (2 * stateL2Norm φ (a ^ 2 - a)) ^ 2 := by
    rw [stateL2Norm_sq, mul_pow, stateL2Norm_sq]
    norm_num
    exact hmono
  exact (sq_le_sq₀ (stateL2Norm_nonneg _ _)
    (mul_nonneg zero_le_two (stateL2Norm_nonneg _ _))).mp hsq_le

lemma matrixSpectralProj_half_one (n : Type*) [Fintype n] [DecidableEq n] :
    matrixSpectralProj (((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)) = 1 := by
  let a : CStarMatrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)
  let hS := isHermitian_symmPart a
  let U : Matrix n n ℂ := hS.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2
  have ha_sa : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hS_eq : CStarMatrix.ofMatrix.symm (symmPart a) =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [symmPart_eq_of_isSelfAdjoint ha_sa]
    rfl
  have heig : ∀ i : n, hS.eigenvalues i = 1 / 2 := fun i ↦ by
    let u : n → ℂ := ⇑(hS.eigenvectorBasis i)
    have hdot1 : dotProduct (star u) u = 1 := by
      have hucol : U *ᵥ Pi.single i (1 : ℂ) = u := hS.eigenvectorUnitary_mulVec i
      rw [← hucol, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUl,
        Matrix.vecMul_one]
      simp [dotProduct, Pi.single_apply]
    have hSu : CStarMatrix.ofMatrix.symm (symmPart a) *ᵥ u = ((1 / 2 : ℝ) : ℂ) • u := by
      rw [hS_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hS.eigenvalues_eq i, hSu, dotProduct_smul, hdot1, smul_eq_mul, mul_one,
      RCLike.re_to_complex, Complex.ofReal_re]
  have hdiag : (fun i ↦ if (1 / 2 : ℝ) ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ 1 then
      (1 : ℝ) else 0) = fun _ ↦ 1 := by
    funext i
    rw [heig i]
    norm_num
  change unitaryDiag U (fun i ↦ if (1 / 2 : ℝ) ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ 1 then
    (1 : ℝ) else 0) = 1
  rw [hdiag, unitaryDiag_one hUr]

/-- Optimality of the constant $2$ in the spectral-projection $L^2$-bound for every state $\phi$ on
$M_n(\mathbb{C})$ (with $n$ nonempty, hence in particular every faithful state), witnessed by
$a = \frac{1}{2} \cdot 1$. -/
theorem matrixSpectralProj_stateL2Norm_optimal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {φ : CStarMatrix n n ℂ →ₚ[ℂ] ℂ} (hφ : φ 1 = 1) :
    let a : CStarMatrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)
    0 ≤ a ∧ ‖a‖ ≤ 1 ∧
      stateL2Norm φ (a - matrixSpectralProj a) = 2 * stateL2Norm φ (a ^ 2 - a) ∧
      0 < stateL2Norm φ (a ^ 2 - a) := by
  intro a
  have ha_nonneg : 0 ≤ a := by
    let r : CStarMatrix n n ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)
    have hsq : star r * r = a := by
      simp only [r, a, star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def,
        Complex.conj_ofReal]
      congr 1
      exact_mod_cast (by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)] :
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2)
    exact hsq ▸ star_mul_self_nonneg r
  have ha_norm : ‖a‖ ≤ 1 := by
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hp : matrixSpectralProj a = 1 := matrixSpectralProj_half_one n
  have h1 : stateL2NormSq φ (a - matrixSpectralProj a) = 1 / 4 := by
    rw [stateL2NormSq, hp]
    have hsub : a - (1 : CStarMatrix n n ℂ) =
        -(((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)) := by
      dsimp only [a]
      nth_rw 2 [← one_smul ℂ (1 : CStarMatrix n n ℂ)]
      rw [← sub_smul]
      norm_num
    have hmul : star (-(((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ))) *
        (-(((1 / 2 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ))) =
        (((1 / 4 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)) := by
      simp only [star_neg, star_smul, star_one, neg_mul_neg, smul_mul_smul_comm, mul_one]
      norm_num
    rw [hsub, hmul, map_smul, hφ, smul_eq_mul, mul_one, Complex.ofReal_re]
  have h2 : stateL2NormSq φ (a ^ 2 - a) = 1 / 16 := by
    rw [stateL2NormSq]
    have hsub : a ^ 2 - a = -(((1 / 4 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)) := by
      dsimp only [a]
      rw [sq, smul_mul_smul_comm, mul_one, ← sub_smul]
      norm_num
    have hmul : star (-(((1 / 4 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ))) *
        (-(((1 / 4 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ))) =
        (((1 / 16 : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)) := by
      simp only [star_neg, star_smul, star_one, neg_mul_neg, smul_mul_smul_comm, mul_one]
      norm_num
    rw [hsub, hmul, map_smul, hφ, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hs1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨ha_nonneg, ha_norm, ?_, ?_⟩
  · rw [stateL2Norm, stateL2Norm, h1, h2, hs1, hs2]
    norm_num
  · rw [stateL2Norm, h2, hs2]
    norm_num

/-- No constant $c < 2$ satisfies $\|a - p(a)\|_\phi \le c \|a^2 - a\|_\phi$ uniformly over
positive matrix contractions $a$ for any state $\phi$. -/
theorem not_exists_strictly_better_spectralProj_bound
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {φ : CStarMatrix n n ℂ →ₚ[ℂ] ℂ} (hφ : φ 1 = 1) :
    ¬ ∃ c : ℝ, c < 2 ∧
      ∀ a : CStarMatrix n n ℂ, 0 ≤ a → ‖a‖ ≤ 1 →
        stateL2Norm φ (a - matrixSpectralProj a) ≤ c * stateL2Norm φ (a ^ 2 - a) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨ha0, han, heq, hpos⟩ := matrixSpectralProj_stateL2Norm_optimal hφ
  have hle := hbound _ ha0 han
  rw [heq] at hle
  nlinarith

end StateL2AndSpectralProjection

end Papers.arxiv_2209_07940

end
