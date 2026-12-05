module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Barion, M. J. H. Anthonissen, J. H. M.
   ten Thije Boonkkamp, W. L. IJzerman, "Alternative computation of the Seidel aberration
   coefficients using the Lie algebraic method", arXiv:2206.05189 (v1),
   https://arxiv.org/abs/2206.05189, DOI: https://doi.org/10.1364/JOSAA.465900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CanonicalPoissonPolynomial
public import Papers.arxiv_2206_05189.ClassicalOptics

/-!
# Lie Algebraic Formulation of Geometrical Optics in Phase Space

Formalizes Sections 3 and 4 (`\label{sec::LieTools}` and `\label{sec::LieForm}`) of Barion et al.,
`arXiv:2206.05189v1`:
- Free-propagation Hamiltonian generators $h_0 = -n$, $h_2(\mathbf{p}) =
  \lvert\mathbf{p}\rvert^2 / (2n)$, and $h_4(\mathbf{p}) = (\lvert\mathbf{p}\rvert^2)^2 / (8n^3)$,
  commutativity $[h_2, h_4] = 0$, and the Gaussian propagation symplectic matrix
  $\mathcal{M}_{\mathrm{G}} = \exp(-d[h_2, \cdot])$ (Eqs. `\ref{eq::hamExpansion}`--
  `\ref{eq::matrixPropagation}`).
- Gaussian refraction generator $g_2(\mathbf{q}, \mathbf{p}) =
  \beta(n - n')\lvert\mathbf{q}\rvert^2$ and its symplectic matrix representation
  (Eqs. `\ref{eq::gaussRefr}` and `\ref{eq::matrixRefraction}`).
- General rotationally symmetric quartic generator $g_4(\mathbf{q}, \mathbf{p})$
  (Eq. `\ref{eq::poly4general}`), its Poisson brackets $[g_4, \mathbf{q}]$ and
  $[g_4, \mathbf{p}]$ (Eq. `\ref{eq::g4Action}`), and the unique fourth-order refraction
  generator coefficients $(A, B, C, D, E, F)$ matching Eq. (`\ref{eq::primed}`) up to third
  order (Eqs. `\ref{eq::thirdOrderRefraction}` and `\ref{eq::poly4Coeff}`).

## Main declarations

- `Papers.arxiv_2206_05189.OpticsPoly` and `opticsBracket`.
- `Papers.arxiv_2206_05189.freePropGen0`, `freePropGen2`, `freePropGen4`,
  `opticsBracket_freePropGen2_freePropGen4`, and `gaussianPropMatrix`.
- `Papers.arxiv_2206_05189.gaussRefrGen` and `gaussianRefrMatrix`.
- `Papers.arxiv_2206_05189.rotQuarticPoly`, `opticsBracket_rotQuarticPoly_qCoord`,
  `opticsBracket_rotQuarticPoly_pCoord`, and `rotQuarticPoly_injective`.
- `Papers.arxiv_2206_05189.refrQuarticPoly` and `refrQuarticPoly_matches_refractionThirdOrder`.

## Source correspondence

- `MAIN.tex`, Sections 3 and 4 (`\label{sec::LieTools}` and
  `\label{sec::LieForm}`), Eqs. (`\ref{eq::poissBracket1}`)--(`\ref{eq::poly4Coeff}`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2206_05189

open MvPolynomial

/-- Polynomial ring $\mathbb{R}[q_1, q_2, p_1, p_2]$ on 4D optical phase space. -/
abbrev OpticsPoly := MvPolynomial (Fin 2 ⊕ Fin 2) ℝ

/-- Canonical 4D optical Poisson bracket $[f, g] = \sum_{i=1}^2
(\partial_{q_i} f\,\partial_{p_i} g - \partial_{p_i} f\,\partial_{q_i} g)$
(Eq. `\ref{eq::poissBracket1}`). -/
noncomputable def opticsBracket : OpticsPoly →ₗ[ℝ] OpticsPoly →ₗ[ℝ] OpticsPoly :=
  canonicalPoissonBracket (Fin 2) ℝ

theorem opticsBracket_def : opticsBracket = canonicalPoissonBracket (Fin 2) ℝ := by
  unfold opticsBracket; rfl

theorem opticsBracket_apply (f g : OpticsPoly) :
    opticsBracket f g =
      pderiv (Sum.inl 0) f * pderiv (Sum.inr 0) g -
        pderiv (Sum.inr 0) f * pderiv (Sum.inl 0) g +
      (pderiv (Sum.inl 1) f * pderiv (Sum.inr 1) g -
        pderiv (Sum.inr 1) f * pderiv (Sum.inl 1) g) := by
  rw [opticsBracket_def, canonicalPoissonBracket_apply, Fin.sum_univ_two]

private lemma pderiv_qCoord_self (i : Fin 2) : pderiv (Sum.inl i) (qCoord i) = 1 := by
  rw [qCoord_def, pderiv_X_self]

private lemma pderiv_qCoord_of_ne {i j : Fin 2} (h : j ≠ i) :
    pderiv (Sum.inl i) (qCoord j) = 0 := by
  rw [qCoord_def]
  exact pderiv_X_of_ne (by simpa using h)

private lemma pderiv_inl_pCoord (i j : Fin 2) :
    pderiv (Sum.inl i) (pCoord j) = 0 := by
  rw [pCoord_def]
  exact pderiv_X_of_ne (by simp)

private lemma pderiv_pCoord_self (i : Fin 2) : pderiv (Sum.inr i) (pCoord i) = 1 := by
  rw [pCoord_def, pderiv_X_self]

private lemma pderiv_pCoord_of_ne {i j : Fin 2} (h : j ≠ i) :
    pderiv (Sum.inr i) (pCoord j) = 0 := by
  rw [pCoord_def]
  exact pderiv_X_of_ne (by simpa using h)

private lemma pderiv_inr_qCoord (i j : Fin 2) :
    pderiv (Sum.inr i) (qCoord j) = 0 := by
  rw [qCoord_def]
  exact pderiv_X_of_ne (by simp)

private lemma pderiv_inl_qNormSq (i : Fin 2) :
    pderiv (Sum.inl i) qNormSq = C 2 * qCoord i := by
  rw [qNormSq_def, map_add, pderiv_pow, pderiv_pow]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [Nat.cast_ofNat, mul_one, mul_zero, add_zero, map_ofNat]
    ring
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Nat.cast_ofNat, mul_one, mul_zero, zero_add, map_ofNat]
    ring

private lemma pderiv_inr_qNormSq (i : Fin 2) :
    pderiv (Sum.inr i) qNormSq = 0 := by
  rw [qNormSq_def, map_add, pderiv_pow, pderiv_pow, pderiv_inr_qCoord, pderiv_inr_qCoord]
  simp

private lemma pderiv_inl_pNormSq (i : Fin 2) :
    pderiv (Sum.inl i) pNormSq = 0 := by
  rw [pNormSq_def, map_add, pderiv_pow, pderiv_pow, pderiv_inl_pCoord, pderiv_inl_pCoord]
  simp

private lemma pderiv_inr_pNormSq (i : Fin 2) :
    pderiv (Sum.inr i) pNormSq = C 2 * pCoord i := by
  rw [pNormSq_def, map_add, pderiv_pow, pderiv_pow]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [Nat.cast_ofNat, mul_one, mul_zero, add_zero, map_ofNat]
    ring
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Nat.cast_ofNat, mul_one, mul_zero, zero_add, map_ofNat]
    ring

private lemma pderiv_inl_pqInner (i : Fin 2) :
    pderiv (Sum.inl i) pqInner = pCoord i := by
  rw [pqInner_def, map_add, pderiv_mul, pderiv_mul, pderiv_inl_pCoord, pderiv_inl_pCoord]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp

private lemma pderiv_inr_pqInner (i : Fin 2) :
    pderiv (Sum.inr i) pqInner = qCoord i := by
  rw [pqInner_def, map_add, pderiv_mul, pderiv_mul, pderiv_inr_qCoord, pderiv_inr_qCoord]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp

/-- Zeroth-degree free-propagation Hamiltonian term $h_0 = -n$ (Eq. `\ref{eq::hamExpansion}`). -/
noncomputable def freePropGen0 (n : ℝ) : OpticsPoly :=
  C (-n)

/-- Second-degree free-propagation Hamiltonian generator $h_2(\mathbf{p}) =
\lvert\mathbf{p}\rvert^2 / (2n)$ (Eq. `\ref{eq::hamExpansion}`). -/
noncomputable def freePropGen2 (n : ℝ) : OpticsPoly :=
  C (1 / (2 * n)) * pNormSq

/-- Fourth-degree free-propagation Hamiltonian generator $h_4(\mathbf{p}) =
(\lvert\mathbf{p}\rvert^2)^2 / (8n^3)$ (Eq. `\ref{eq::hamExpansion}`). -/
noncomputable def freePropGen4 (n : ℝ) : OpticsPoly :=
  C (1 / (8 * n ^ 3)) * pNormSq ^ 2

theorem freePropGen4_def (n : ℝ) :
    freePropGen4 n = C (1 / (8 * n ^ 3)) * pNormSq ^ 2 := by
  unfold freePropGen4; rfl

theorem isHomogeneous_freePropGen2 (n : ℝ) : (freePropGen2 n).IsHomogeneous 2 :=
  (isHomogeneous_C _ _).mul isHomogeneous_pNormSq

theorem isHomogeneous_freePropGen4 (n : ℝ) : (freePropGen4 n).IsHomogeneous 4 :=
  (isHomogeneous_C _ _).mul (isHomogeneous_pNormSq.pow 2)

/-- Commutativity $[h_2(\mathbf{p}), h_4(\mathbf{p})] = 0$ of the free-propagation generators
(Eq. `\ref{eq::transit}`). -/
theorem opticsBracket_freePropGen2_freePropGen4 (n : ℝ) :
    opticsBracket (freePropGen2 n) (freePropGen4 n) = 0 := by
  rw [opticsBracket_apply, freePropGen2, freePropGen4]
  simp only [pderiv_C_mul, pderiv_pow, pderiv_inl_pNormSq, mul_zero, zero_mul, sub_zero, add_zero]

theorem opticsBracket_freePropGen2_qCoord (n : ℝ) (i : Fin 2) :
    opticsBracket (freePropGen2 n) (qCoord i) = -C (1 / n) * pCoord i := by
  rw [opticsBracket_apply, freePropGen2]
  simp only [pderiv_C_mul, pderiv_inl_pNormSq, pderiv_inr_pNormSq, pderiv_inr_qCoord, mul_zero,
    zero_sub, neg_mul]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_one, mul_zero, neg_zero, add_zero]
    congr 1
    rw [← mul_assoc, ← map_mul (C : ℝ →+* OpticsPoly)]
    congr 1; ring
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_one, mul_zero, neg_zero, zero_add]
    congr 1
    rw [← mul_assoc, ← map_mul (C : ℝ →+* OpticsPoly)]
    congr 1; ring

theorem opticsBracket_freePropGen2_pCoord (n : ℝ) (i : Fin 2) :
    opticsBracket (freePropGen2 n) (pCoord i) = 0 := by
  rw [opticsBracket_apply, freePropGen2]
  simp [pderiv_inl_pNormSq, pderiv_inl_pCoord]

/-- Gaussian free-propagation Lie transformation $\exp(-d[h_2, \cdot])$ acting on $(\mathbf{q},
\mathbf{p})$ (Eqs. `\ref{eq::gaussianPropagation}` and `\ref{eq::matrixPropagation}`). -/
theorem lieExpTrunc_freePropGen2 {N : ℕ} (hN : 1 ≤ N) (n d : ℝ) (i : Fin 2) :
    lieExpTrunc (Fin 2) ℝ N (-d • freePropGen2 n) (qCoord i) =
      qCoord i + C (d / n) * pCoord i ∧
    lieExpTrunc (Fin 2) ℝ N (-d • freePropGen2 n) (pCoord i) = pCoord i := by
  have h1q : canonicalPoissonBracket (Fin 2) ℝ (-d • freePropGen2 n) (qCoord i) =
      C (d / n) * pCoord i := by
    rw [neg_smul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      ← opticsBracket_def, opticsBracket_freePropGen2_qCoord, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
    simp only [mul_neg, neg_mul, neg_neg]
    rw [← mul_assoc, ← map_mul (C : ℝ →+* OpticsPoly)]
    congr 2; ring
  have h1p : canonicalPoissonBracket (Fin 2) ℝ (-d • freePropGen2 n) (pCoord i) = 0 := by
    rw [neg_smul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      ← opticsBracket_def, opticsBracket_freePropGen2_pCoord, smul_zero, neg_zero]
  have h2q : poissonAdIterate (Fin 2) ℝ (-d • freePropGen2 n) 2 (qCoord i) = 0 := by
    rw [poissonAdIterate_succ, poissonAdIterate_succ, poissonAdIterate_zero, h1q,
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, h1p, smul_zero]
  have h2p : poissonAdIterate (Fin 2) ℝ (-d • freePropGen2 n) 2 (pCoord i) = 0 := by
    rw [poissonAdIterate_succ, poissonAdIterate_succ, poissonAdIterate_zero, h1p, map_zero]
  rw [lieExpTrunc_eq_add_of_ad_sq_eq_zero (Fin 2) ℝ hN h2q,
    lieExpTrunc_eq_add_of_ad_sq_eq_zero (Fin 2) ℝ hN h2p, h1q, h1p, add_zero]
  exact ⟨rfl, rfl⟩

/-- Symplectic $4 \times 4$ matrix representing Gaussian free propagation over distance $d$ in a
medium of refractive index $n$ (Eq. `\ref{eq::matrixPropagation}`). -/
noncomputable def gaussianPropMatrix (n d : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 1 ((d / n) • 1) 0 1

theorem gaussianPropMatrix_def (n d : ℝ) :
    gaussianPropMatrix n d = Matrix.fromBlocks 1 ((d / n) • 1) 0 1 := by
  unfold gaussianPropMatrix; rfl

theorem gaussianPropMatrix_mem_symplecticGroup (n d : ℝ) :
    gaussianPropMatrix n d ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [gaussianPropMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]

@[simp]
theorem gaussianPropMatrix_zero (n : ℝ) :
    gaussianPropMatrix n 0 = 1 := by
  simp [gaussianPropMatrix, Matrix.fromBlocks_one]

theorem gaussianPropMatrix_mul (n d₁ d₂ : ℝ) :
    gaussianPropMatrix n d₂ * gaussianPropMatrix n d₁ = gaussianPropMatrix n (d₁ + d₂) := by
  simp only [gaussianPropMatrix, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  rw [← add_smul, add_div, add_comm]

/-- Quadratic Gaussian refraction generator $g_2(\mathbf{q}, \mathbf{p}) =
\beta(n - n')\lvert\mathbf{q}\rvert^2$ (Eq. `\ref{eq::gaussRefr}`). -/
noncomputable def gaussRefrGen (β n n' : ℝ) : OpticsPoly :=
  C (β * (n - n')) * qNormSq

theorem gaussRefrGen_def (β n n' : ℝ) :
    gaussRefrGen β n n' = C (β * (n - n')) * qNormSq := by
  unfold gaussRefrGen; rfl

theorem isHomogeneous_gaussRefrGen (β n n' : ℝ) : (gaussRefrGen β n n').IsHomogeneous 2 :=
  (isHomogeneous_C _ _).mul isHomogeneous_qNormSq

theorem opticsBracket_gaussRefrGen_qCoord (β n n' : ℝ) (i : Fin 2) :
    opticsBracket (gaussRefrGen β n n') (qCoord i) = 0 := by
  rw [opticsBracket_apply, gaussRefrGen]
  simp [pderiv_inr_qNormSq, pderiv_inr_qCoord]

theorem opticsBracket_gaussRefrGen_pCoord (β n n' : ℝ) (i : Fin 2) :
    opticsBracket (gaussRefrGen β n n') (pCoord i) = C (2 * β * (n - n')) * qCoord i := by
  rw [opticsBracket_apply, gaussRefrGen]
  simp only [pderiv_C_mul, pderiv_inl_qNormSq, pderiv_inr_qNormSq, pderiv_inl_pCoord]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_one, mul_zero, sub_zero, add_zero]
    rw [← mul_assoc, ← map_mul]
    congr 2; ring
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_one, mul_zero, sub_zero, zero_add]
    rw [← mul_assoc, ← map_mul]
    congr 2; ring

/-- Gaussian refraction Lie transformation $\exp([g_2, \cdot])$ acting on $(\mathbf{q}, \mathbf{p})$
(Eq. `\ref{eq::matrixRefraction}`). -/
theorem lieExpTrunc_gaussRefrGen {N : ℕ} (hN : 1 ≤ N) (β n n' : ℝ) (i : Fin 2) :
    lieExpTrunc (Fin 2) ℝ N (gaussRefrGen β n n') (qCoord i) = qCoord i ∧
    lieExpTrunc (Fin 2) ℝ N (gaussRefrGen β n n') (pCoord i) =
      pCoord i + C (2 * β * (n - n')) * qCoord i := by
  have h1q : canonicalPoissonBracket (Fin 2) ℝ (gaussRefrGen β n n') (qCoord i) = 0 :=
    opticsBracket_gaussRefrGen_qCoord β n n' i
  have h1p : canonicalPoissonBracket (Fin 2) ℝ (gaussRefrGen β n n') (pCoord i) =
      C (2 * β * (n - n')) * qCoord i :=
    opticsBracket_gaussRefrGen_pCoord β n n' i
  have h2q : poissonAdIterate (Fin 2) ℝ (gaussRefrGen β n n') 2 (qCoord i) = 0 := by
    rw [poissonAdIterate_succ, poissonAdIterate_succ, poissonAdIterate_zero, h1q, map_zero]
  have h2p : poissonAdIterate (Fin 2) ℝ (gaussRefrGen β n n') 2 (pCoord i) = 0 := by
    rw [poissonAdIterate_succ, poissonAdIterate_succ, poissonAdIterate_zero, h1p,
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, h1q, smul_zero]
  rw [lieExpTrunc_eq_add_of_ad_sq_eq_zero (Fin 2) ℝ hN h2q,
    lieExpTrunc_eq_add_of_ad_sq_eq_zero (Fin 2) ℝ hN h2p, h1q, h1p, add_zero]
  exact ⟨rfl, rfl⟩

/-- Symplectic $4 \times 4$ matrix representing Gaussian refraction at a spherical surface of
curvature $2\beta$ between media $n$ and $n'$ (Eq. `\ref{eq::matrixRefraction}`). -/
noncomputable def gaussianRefrMatrix (β n n' : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 1 0 ((2 * β * (n - n')) • 1) 1

theorem gaussianRefrMatrix_def (β n n' : ℝ) :
    gaussianRefrMatrix β n n' = Matrix.fromBlocks 1 0 ((2 * β * (n - n')) • 1) 1 := by
  unfold gaussianRefrMatrix; rfl

theorem gaussianRefrMatrix_mem_symplecticGroup (β n n' : ℝ) :
    gaussianRefrMatrix β n n' ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [gaussianRefrMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, by simp, by simp⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]

/-- General rotationally symmetric homogeneous quartic polynomial $g_4(\mathbf{q}, \mathbf{p})$
parametrized by $(A, B, C, D, E, F)$ (Eq. `\ref{eq::poly4general}`). -/
noncomputable def rotQuarticPoly (A B C_ D E F : ℝ) : OpticsPoly :=
  C A * pNormSq ^ 2 +
    C B * (pqInner * pNormSq) +
    C C_ * pqInner ^ 2 +
    C D * (pNormSq * qNormSq) +
    C E * (pqInner * qNormSq) +
    C F * qNormSq ^ 2

theorem rotQuarticPoly_def (A B C_ D E F : ℝ) :
    rotQuarticPoly A B C_ D E F =
      C A * pNormSq ^ 2 +
        C B * (pqInner * pNormSq) +
        C C_ * pqInner ^ 2 +
        C D * (pNormSq * qNormSq) +
        C E * (pqInner * qNormSq) +
        C F * qNormSq ^ 2 := by
  unfold rotQuarticPoly; rfl

theorem isHomogeneous_rotQuarticPoly (A B C_ D E F : ℝ) :
    (rotQuarticPoly A B C_ D E F).IsHomogeneous 4 := by
  rw [rotQuarticPoly_def]
  simpa [add_assoc] using
    (((((isHomogeneous_C _ A).mul (isHomogeneous_pNormSq.pow 2)).add
      ((isHomogeneous_C _ B).mul (isHomogeneous_pqInner.mul isHomogeneous_pNormSq))).add
      ((isHomogeneous_C _ C_).mul (isHomogeneous_pqInner.pow 2))).add
      ((isHomogeneous_C _ D).mul (isHomogeneous_pNormSq.mul isHomogeneous_qNormSq))).add
      (((isHomogeneous_C _ E).mul (isHomogeneous_pqInner.mul isHomogeneous_qNormSq)).add
        ((isHomogeneous_C _ F).mul (isHomogeneous_qNormSq.pow 2)))

/-- Uniqueness of the rotationally symmetric quartic basis representation: if
`rotQuarticPoly A B C D E F = 0` over `ℝ`, then all six coefficients vanish. -/
theorem rotQuarticPoly_eq_zero_iff (A B C_ D E F : ℝ) :
    rotQuarticPoly A B C_ D E F = 0 ↔
      A = 0 ∧ B = 0 ∧ C_ = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  constructor
  · intro h
    have heval : ∀ (q0 q1 p0 p1 : ℝ),
        eval (Sum.elim ![q0, q1] ![p0, p1]) (rotQuarticPoly A B C_ D E F) = 0 := by
      intro q0 q1 p0 p1
      rw [h, map_zero]
    have hval : ∀ (q0 q1 p0 p1 : ℝ),
        A * (p0 ^ 2 + p1 ^ 2) ^ 2 +
          B * ((p0 * q0 + p1 * q1) * (p0 ^ 2 + p1 ^ 2)) +
          C_ * (p0 * q0 + p1 * q1) ^ 2 +
          D * ((p0 ^ 2 + p1 ^ 2) * (q0 ^ 2 + q1 ^ 2)) +
          E * ((p0 * q0 + p1 * q1) * (q0 ^ 2 + q1 ^ 2)) +
          F * (q0 ^ 2 + q1 ^ 2) ^ 2 = 0 := by
      intro q0 q1 p0 p1
      have h0 := heval q0 q1 p0 p1
      simpa only [rotQuarticPoly, qNormSq_def, pNormSq_def, pqInner_def, qCoord_def, pCoord_def,
        map_add, map_mul, map_pow, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one] using h0
    have hA : A = 0 := by
      have h1 := hval 0 0 1 0
      linarith
    have hF : F = 0 := by
      have h1 := hval 1 0 0 0
      linarith
    have hD : D = 0 := by
      have h1 := hval 1 0 0 1
      rw [hA, hF] at h1
      linarith
    have h11 : B + C_ + E = 0 := by
      have h1 := hval 1 0 1 0
      rw [hA, hD, hF] at h1
      linarith
    have h1m1 : -B + C_ - E = 0 := by
      have h1 := hval 1 0 (-1) 0
      rw [hA, hD, hF] at h1
      linarith
    have hC : C_ = 0 := by linarith
    have h21 : 2 * B + 8 * E = 0 := by
      have h1 := hval 2 0 1 0
      rw [hA, hC, hD, hF] at h1
      linarith
    have hB : B = 0 := by linarith
    have hE : E = 0 := by linarith
    exact ⟨hA, hB, hC, hD, hE, hF⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [rotQuarticPoly]

private lemma pderiv_inl_rotQuarticPoly (A B C_ D E F : ℝ) (i : Fin 2) :
    pderiv (Sum.inl i) (rotQuarticPoly A B C_ D E F) =
      C B * (pNormSq * pCoord i) +
        C (2 * C_) * (pqInner * pCoord i) +
        C (2 * D) * (pNormSq * qCoord i) +
        C E * (C 2 * (pqInner * qCoord i) + qNormSq * pCoord i) +
        C (4 * F) * (qNormSq * qCoord i) := by
  rw [rotQuarticPoly_def]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_inl_pNormSq,
    pderiv_inl_qNormSq, pderiv_inl_pqInner, map_mul, map_ofNat]
  ring

private lemma pderiv_inr_rotQuarticPoly (A B C_ D E F : ℝ) (i : Fin 2) :
    pderiv (Sum.inr i) (rotQuarticPoly A B C_ D E F) =
      C (4 * A) * (pNormSq * pCoord i) +
        C B * (C 2 * (pqInner * pCoord i) + pNormSq * qCoord i) +
        C (2 * C_) * (pqInner * qCoord i) +
        C (2 * D) * (qNormSq * pCoord i) +
        C E * (qNormSq * qCoord i) := by
  rw [rotQuarticPoly_def]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_inr_pNormSq,
    pderiv_inr_qNormSq, pderiv_inr_pqInner, map_mul, map_ofNat]
  ring

/-- Exact Poisson bracket $[g_4, q_i] = -\partial g_4 / \partial p_i$ for a general rotationally
symmetric quartic generator $g_4$ (first component of Eq. `\ref{eq::g4Action}`). -/
theorem opticsBracket_rotQuarticPoly_qCoord (A B C_ D E F : ℝ) (i : Fin 2) :
    opticsBracket (rotQuarticPoly A B C_ D E F) (qCoord i) =
      -C (4 * A) * (pNormSq * pCoord i) -
        C B * (C 2 * (pqInner * pCoord i) + pNormSq * qCoord i) -
        C (2 * C_) * (pqInner * qCoord i) -
        C (2 * D) * (qNormSq * pCoord i) -
        C E * (qNormSq * qCoord i) := by
  rw [opticsBracket_apply]
  simp only [pderiv_inr_qCoord, mul_zero, zero_sub]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_one, mul_zero, neg_zero, add_zero]
    rw [pderiv_inr_rotQuarticPoly]
    ring
  · rw [pderiv_qCoord_self, pderiv_qCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_one, mul_zero, neg_zero, zero_add]
    rw [pderiv_inr_rotQuarticPoly]
    ring

/-- Exact Poisson bracket $[g_4, p_i] = \partial g_4 / \partial q_i$ for a general rotationally
symmetric quartic generator $g_4$ (second component of Eq. `\ref{eq::g4Action}`). -/
theorem opticsBracket_rotQuarticPoly_pCoord (A B C_ D E F : ℝ) (i : Fin 2) :
    opticsBracket (rotQuarticPoly A B C_ D E F) (pCoord i) =
      C B * (pNormSq * pCoord i) +
        C (2 * C_) * (pqInner * pCoord i) +
        C (2 * D) * (pNormSq * qCoord i) +
        C E * (C 2 * (pqInner * qCoord i) + qNormSq * pCoord i) +
        C (4 * F) * (qNormSq * qCoord i) := by
  rw [opticsBracket_apply]
  simp only [pderiv_inl_pCoord, mul_zero, sub_zero]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_one, mul_zero, add_zero]
    rw [pderiv_inl_rotQuarticPoly]
  · rw [pderiv_pCoord_self, pderiv_pCoord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_one, mul_zero, zero_add]
    rw [pderiv_inl_rotQuarticPoly]

/-- Fourth-order refraction generator $g_4$ for a rotationally symmetric surface
$\zeta(\mathbf{q}) = \beta\lvert\mathbf{q}\rvert^2 + \delta(\lvert\mathbf{q}\rvert^2)^2$
between media of refractive indices $n$ and $n'$ (Eq. `\ref{eq::poly4Coeff}`). -/
noncomputable def refrQuarticPoly (n n' β δ : ℝ) : OpticsPoly :=
  rotQuarticPoly 0 0 0
    ((β / 2) * (1 / n' - 1 / n))
    (2 * β ^ 2 * (1 - n' / n))
    (δ * (n - n') - 2 * β ^ 3 * (n - n') ^ 2 / n)

theorem refrQuarticPoly_def (n n' β δ : ℝ) :
    refrQuarticPoly n n' β δ =
      rotQuarticPoly 0 0 0
        ((β / 2) * (1 / n' - 1 / n))
        (2 * β ^ 2 * (1 - n' / n))
        (δ * (n - n') - 2 * β ^ 3 * (n - n') ^ 2 / n) := by
  unfold refrQuarticPoly; rfl

/-- Matching the Lie composition $\exp([g_2, \cdot])\exp([g_4, \cdot])\mathbf{w}$ up to third
order (`\ref{eq::thirdOrderRefraction}`) with the classical refraction expansion
(`\ref{eq::primed}`) via the argument-substitution property (`\ref{eq::jumpingIntoArgs}`). -/
theorem refrQuarticPoly_matches_refractionThirdOrder {n n' β δ : ℝ}
    (hn : n ≠ 0) (hn' : n' ≠ 0) (i : Fin 2) :
    let g2 := gaussRefrGen β n n'
    let g4 := refrQuarticPoly n n' β δ
    let actG2 : OpticsPoly →ₐ[ℝ] OpticsPoly := aeval (fun w ↦ match w with
      | Sum.inl j => lieExpTrunc (Fin 2) ℝ 1 g2 (qCoord j)
      | Sum.inr j => lieExpTrunc (Fin 2) ℝ 1 g2 (pCoord j))
    actG2 (qCoord i + opticsBracket g4 (qCoord i)) = refractionThirdOrderQ n n' β i ∧
      actG2 (pCoord i + opticsBracket g4 (pCoord i)) = refractionThirdOrderP n n' β δ i := by
  intro g2 g4 actG2
  have hactC : ∀ r : ℝ, actG2 (C r) = C r := fun r ↦ aeval_C _ r
  have hactQ : ∀ j : Fin 2, actG2 (qCoord j) = qCoord j := by
    intro j
    conv_lhs => rw [qCoord_def, aeval_X]
    exact (lieExpTrunc_gaussRefrGen le_rfl β n n' j).1
  have hactP : ∀ j : Fin 2, actG2 (pCoord j) = pCoord j + C (2 * β * (n - n')) * qCoord j := by
    intro j
    conv_lhs => rw [pCoord_def, aeval_X]
    exact (lieExpTrunc_gaussRefrGen le_rfl β n n' j).2
  have hact_qSq : actG2 qNormSq = qNormSq := by
    simp only [qNormSq_def, map_add, map_pow, hactQ]
  have hact_pSq : actG2 pNormSq =
      pNormSq + C (4 * β * (n - n')) * pqInner + C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq := by
    simp only [pNormSq_def, map_add, map_pow, hactP, pqInner_def, qNormSq_def, map_mul, map_ofNat]
    ring
  have hact_pq : actG2 pqInner = pqInner + C (2 * β * (n - n')) * qNormSq := by
    simp only [pqInner_def, map_add, map_mul, hactP, hactQ, qNormSq_def, map_ofNat]
    ring
  have hq_qp : -(2 * ((β / 2) * (1 / n' - 1 / n))) = β * (1 / n - 1 / n') := by
    field_simp [hn, hn']; ring
  have hq_qq : -(2 * ((β / 2) * (1 / n' - 1 / n)) * (2 * β * (n - n'))) -
      2 * β ^ 2 * (1 - n' / n) = 2 * β ^ 2 * (1 - n / n') := by
    field_simp [hn, hn']; ring
  have hp_pq : β * (1 / n - 1 / n') = -(2 * ((β / 2) * (1 / n' - 1 / n))) := by
    field_simp [hn, hn']; ring
  have hp_dotq : 4 * β ^ 2 * (1 - n / n') =
      -(2 * ((β / 2) * (1 / n' - 1 / n)) * (4 * β * (n - n')) +
        (2 * β ^ 2 * (1 - n' / n)) * 2) := by
    field_simp [hn, hn']; ring
  have hp_qq : 2 * ((β / 2) * (1 / n' - 1 / n)) * (4 * β ^ 2 * (n - n') ^ 2) +
      (2 * β ^ 2 * (1 - n' / n)) * (2 * (2 * β * (n - n')) + 2 * β * (n - n')) +
      4 * (δ * (n - n') - 2 * β ^ 3 * (n - n') ^ 2 / n) =
      4 * (n - n') * (δ + β ^ 3 * (n - n') / n') := by
    field_simp [hn, hn']; ring
  refine ⟨?_, ?_⟩
  · dsimp [g4]
    rw [refrQuarticPoly_def, opticsBracket_rotQuarticPoly_qCoord, refractionThirdOrderQ_def,
      ← hq_qp, ← hq_qq]
    simp only [map_add, map_sub, map_mul, map_neg, hactC, hactQ, hactP, hact_qSq,
      map_zero, zero_mul, mul_zero, sub_zero]
    ring
  · dsimp [g4]
    rw [refrQuarticPoly_def, opticsBracket_rotQuarticPoly_pCoord, refractionThirdOrderP_def,
      hp_pq, hp_dotq, ← hp_qq]
    simp only [map_add, map_sub, map_mul, map_neg, hactC, hactQ, hactP, hact_qSq, hact_pSq, hact_pq,
      map_zero, zero_mul, mul_zero, zero_add]
    ring

end Papers.arxiv_2206_05189
