module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716, https://arxiv.org/abs/2210.16716. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices


/-!
# Lagrangian Duality and Composite-Channel Eigenvalue Decomposition for Problem `(P1)`

Formalizes the Lagrangian, dual problem `(D1)`, weak duality, and composite-matrix subspace
decomposition of Sections IV and IV-A of Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit
Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication, and Powering"*
(`arXiv:2210.16716v1`):

1. **Lagrangian, Composite Matrix `D`, Dual Function, and Weak Duality (Section IV &
   \eqref{dualfunc_p})**:
   - `compositeMatrix`:
     `D = ν I_M - λ H_EH^H H_EH - z_1 Ȧ^H Ȧ - z_2 Ȧ^H A - z_2^† A^H Ȧ - z_3 A^H A`,
     with `isHermitian_compositeMatrix` and `trace_compositeMatrix_mul_re`.
   - `p1Lagrangian`, `p1Lagrangian_eq_rate_add_constraints`, `p1DualFunc`, `p1DualDomain`,
     `p1DualOptVal`, `rate_le_p1Lagrangian_of_mem_p1SchurFeasible`, and `weak_duality_p1`.
2. **Composite-Matrix EVD Subspace Decomposition (Section IV-A & \eqref{D})**:
   - `posEigFinset`, `compositeRank`, `compositeNullity`, `posEigEquiv`, `nullEigEquiv`,
     `compositeQNonnull`, `compositeQNull`, `compositeSigmaNonnull`,
     `compositeSigmaNonnullInvSqrt`, and `compositeSigmaNonnullSqrt`.
   - Orthonormality (`conjTranspose_compositeQNonnull_mul_self`,
     `conjTranspose_compositeQNull_mul_self`), mutual orthogonality
     (`conjTranspose_compositeQNonnull_mul_compositeQNull`,
     `conjTranspose_compositeQNull_mul_compositeQNonnull`), eigenbasis completeness
     (`compositeQNonnull_outer_add_compositeQNull_outer`), spectral factorization
     `eq_compositeQNonnull_mul_sigma_mul_conjTranspose`, and nullspace annihilation
     `mul_compositeQNull_eq_zero_of_range_le`.

## Main declarations

- `Papers.arxiv_2210_16716.compositeMatrix`,
  `Papers.arxiv_2210_16716.isHermitian_compositeMatrix`,
  `Papers.arxiv_2210_16716.trace_compositeMatrix_mul_re`,
  `Papers.arxiv_2210_16716.p1Lagrangian`,
  `Papers.arxiv_2210_16716.p1Lagrangian_eq_rate_add_constraints`,
  `Papers.arxiv_2210_16716.p1DualFunc`, `Papers.arxiv_2210_16716.p1DualDomain`,
  `Papers.arxiv_2210_16716.p1DualOptVal`, `Papers.arxiv_2210_16716.weak_duality_p1`.
- `Papers.arxiv_2210_16716.posEigFinset`, `Papers.arxiv_2210_16716.compositeRank`,
  `Papers.arxiv_2210_16716.compositeNullity`, `Papers.arxiv_2210_16716.compositeQNonnull`,
  `Papers.arxiv_2210_16716.compositeQNull`, `Papers.arxiv_2210_16716.compositeSigmaNonnull`,
  `Papers.arxiv_2210_16716.compositeSigmaNonnullInvSqrt`,
  `Papers.arxiv_2210_16716.compositeSigmaNonnullSqrt`,
  `Papers.arxiv_2210_16716.eq_compositeQNonnull_mul_sigma_mul_conjTranspose`,
  `Papers.arxiv_2210_16716.mul_compositeQNull_eq_zero_of_range_le`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Sections IV and
IV-A):
- Section IV (`\eqref{dualfunc_p}`, `(D1)`): `compositeMatrix`, `p1Lagrangian`, `p1DualFunc`,
  `p1DualDomain`, `p1DualOptVal`, `weak_duality_p1`.
- Section IV-A (`\eqref{D}`–`\eqref{S_11}`): `compositeQNonnull`, `compositeQNull`,
  `compositeSigmaNonnull`, `eq_compositeQNonnull_mul_sigma_mul_conjTranspose`,
  `mul_compositeQNull_eq_zero_of_range_le`.

## Formalization Notes

None in the Lagrangian formulation or composite-matrix decomposition (see `DualSubgradients.lean`
and `README.md` (`## Formalization Notes`) for the Section IV-B subgradient imaginary-unit sign
typo).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### Section IV: Lagrangian, Composite Matrix `D`, Dual Function, and Weak Duality -/

section LagrangianAndDual

/-- Composite channel-and-sensing dual matrix `D`:
`D = ν I_M - λ H_EH^H H_EH - z_1 Ȧ^H Ȧ - z_2 Ȧ^H A - z_2^† A^H Ȧ - z_3 A^H A`
where `Z = [[z_1, z_2], [z_2^†, z_3]]`. -/
noncomputable def compositeMatrix {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ)
    (lam nu : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  (nu : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
    (lam : ℂ) • (H_EHᴴ * H_EH) -
    Z 0 0 • (Adotᴴ * Adot) -
    Z 0 1 • (Adotᴴ * A) -
    star (Z 0 1) • (Aᴴ * Adot) -
    Z 1 1 • (Aᴴ * A)

private lemma isHermitian_gram_self {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℂ) :
    (Bᴴ * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma re_eq_of_isHermitian_diag {n : Type*}
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    ((A i i).re : ℂ) = A i i := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def]
  exact hA.apply i i

private lemma re_conj_mul_add_mul_conj (z w : ℂ) :
    (z * w + star z * star w).re = (star z * (2 * star w)).re := by
  have h1 : (z * w).re = (star z * star w).re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_mul, mul_comm]
  have h2 : star z * (2 * star w) = ((2 : ℝ) : ℂ) * (star z * star w) := by
    push_cast
    ring
  rw [Complex.add_re, h1, h2, Complex.re_ofReal_mul]
  ring

/-- `compositeMatrix` is Hermitian whenever `Z` is Hermitian (in particular `Z.PosSemidef`). -/
theorem isHermitian_compositeMatrix {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (lam nu : ℝ)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsHermitian) :
    (compositeMatrix NS H_EH theta lam nu Z).IsHermitian := by
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  have hZ00 : star (Z 0 0) = Z 0 0 := hZ.apply 0 0
  have hZ11 : star (Z 1 1) = Z 1 1 := hZ.apply 1 1
  have hcross : (Z 0 1 • (Adotᴴ * A) + star (Z 0 1) • (Aᴴ * Adot))ᴴ =
      Z 0 1 • (Adotᴴ * A) + star (Z 0 1) • (Aᴴ * Adot) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_star, add_comm]
  have hrew : compositeMatrix NS H_EH theta lam nu Z =
      ((nu : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - (lam : ℂ) • (H_EHᴴ * H_EH) -
        Z 0 0 • (Adotᴴ * Adot) - Z 1 1 • (Aᴴ * A)) -
      (Z 0 1 • (Adotᴴ * A) + star (Z 0 1) • (Aᴴ * Adot)) := by
    dsimp only [compositeMatrix, A, Adot]
    abel
  simp only [Matrix.IsHermitian, hrew, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (isHermitian_gram_self H_EH).eq, (isHermitian_gram_self Adot).eq,
    (isHermitian_gram_self A).eq, hcross]
  simp only [RCLike.star_def, Complex.conj_ofReal, hZ00, hZ11]

/-- Real trace expansion `Re tr(D S)` for Hermitian `Z` and Hermitian `S`. -/
theorem trace_compositeMatrix_mul_re {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (lam nu : ℝ)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsHermitian)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    let A := targetResponse NS M theta
    let Adot := targetResponseDeriv NS M theta
    ((compositeMatrix NS H_EH theta lam nu Z * S).trace).re =
      nu * (S.trace).re -
      lam * ((H_EHᴴ * H_EH * S).trace).re -
      (Z 0 0).re * ((Adotᴴ * Adot * S).trace).re -
      (Z 1 1).re * ((Aᴴ * A * S).trace).re -
      (star (Z 0 1) * (2 * (Aᴴ * Adot * S).trace)).re := by
  intro A Adot
  have hZ00 : ((Z 0 0).re : ℂ) = Z 0 0 := re_eq_of_isHermitian_diag hZ 0
  have hZ11 : ((Z 1 1).re : ℂ) = Z 1 1 := re_eq_of_isHermitian_diag hZ 1
  have hconj_tr : star ((Adotᴴ * A * S).trace) = (Aᴴ * Adot * S).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.eq]
    exact (Matrix.trace_mul_comm S (Aᴴ * Adot)).trans (by rw [Matrix.mul_assoc])
  have hexp : compositeMatrix NS H_EH theta lam nu Z * S =
      (nu : ℂ) • S - (lam : ℂ) • (H_EHᴴ * H_EH * S) -
      Z 0 0 • (Adotᴴ * Adot * S) - Z 0 1 • (Adotᴴ * A * S) -
      star (Z 0 1) • (Aᴴ * Adot * S) - Z 1 1 • (Aᴴ * A * S) := by
    dsimp only [compositeMatrix, A, Adot]
    simp only [Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc]
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re]
  rw [← hZ00, ← hZ11]
  simp only [Complex.re_ofReal_mul, Complex.ofReal_re]
  have hcross := re_conj_mul_add_mul_conj (Z 0 1) ((Adotᴴ * A * S).trace)
  rw [hconj_tr, Complex.add_re] at hcross
  linarith

/-- Lagrangian `L(S, λ, ν, Z)` of Problem `(P1)`:
`R(S) - Re tr(D S) - λ Γ_EH + ν P - Re(z_1) / Γ_{S,1}`. -/
noncomputable def p1Lagrangian {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (lam nu : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let D := compositeMatrix NS H_EH theta lam nu Z
  let invGammaS1 := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  achievableRate H_ID sigmaIDSq S - ((D * S).trace).re -
    lam * GammaEH + nu * P - (Z 0 0).re * invGammaS1

lemma p1Lagrangian_def {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (lam nu : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S lam nu Z =
      let D := compositeMatrix NS H_EH theta lam nu Z
      let invGammaS1 := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
      achievableRate H_ID sigmaIDSq S - ((D * S).trace).re -
        lam * GammaEH + nu * P - (Z 0 0).re * invGammaS1 := rfl

/-- Exact primal-constraint form of `p1Lagrangian` for Hermitian `Z` and Hermitian `S`:
`L(S, λ, ν, Z) = R(S) + λ (E(S) - Γ_EH) + ν (P - tr(S)) + ⟨Z, M_schur(S)⟩`. -/
theorem p1Lagrangian_eq_rate_add_constraints {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian)
    {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsHermitian) :
    let invGammaS1 := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
    p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S lam nu Z =
      achievableRate H_ID sigmaIDSq S +
      lam * (harvestedEnergy H_EH S - GammaEH) +
      nu * (P - (S.trace).re) +
      Matrix.hermTraceInner Z (schurCrbMatrix (NS := NS) theta invGammaS1 S) := by
  intro invGammaS1
  dsimp only [p1Lagrangian]
  rw [trace_compositeMatrix_mul_re NS H_EH theta lam nu hZ hS,
    harvestedEnergy_eq_re_trace_gram, Matrix.hermTraceInner_def]
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  have hZ10 : Z 1 0 = star (Z 0 1) := (hZ.apply 1 0).symm
  have hZ00 : ((Z 0 0).re : ℂ) = Z 0 0 := re_eq_of_isHermitian_diag hZ 0
  have hZ11 : ((Z 1 1).re : ℂ) = Z 1 1 := re_eq_of_isHermitian_diag hZ 1
  have hconj_tr : star ((Adotᴴ * A * S).trace) = (Aᴴ * Adot * S).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.eq]
    exact (Matrix.trace_mul_comm S (Aᴴ * Adot)).trans (by rw [Matrix.mul_assoc])
  have hzm : ((Z * schurCrbMatrix (NS := NS) theta invGammaS1 S).trace).re =
      (Z 0 0).re * (((Adotᴴ * Adot * S).trace).re - invGammaS1) +
      (Z 1 1).re * ((Aᴴ * A * S).trace).re +
      (star (Z 0 1) * (2 * (Aᴴ * Adot * S).trace)).re := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, schurCrbMatrix_apply,
      ↓reduceIte, one_ne_zero, hZ10, hconj_tr, A, Adot]
    have h00_mul : Z 0 0 * ↑((Adotᴴ * Adot * S).trace.re - invGammaS1) =
        (((Z 0 0).re * ((Adotᴴ * Adot * S).trace.re - invGammaS1) : ℝ) : ℂ) := by
      conv_lhs => rw [← hZ00]
      rw [← Complex.ofReal_mul]
    have h11_mul : Z 1 1 * ↑(Aᴴ * A * S).trace.re =
        (((Z 1 1).re * (Aᴴ * A * S).trace.re : ℝ) : ℂ) := by
      conv_lhs => rw [← hZ11]
      rw [← Complex.ofReal_mul]
    have hcross := re_conj_mul_add_mul_conj (Z 0 1) ((Adotᴴ * A * S).trace)
    rw [hconj_tr] at hcross
    have hre_split : (Z 0 0 * ↑((Adotᴴ * Adot * S).trace.re - invGammaS1) +
        Z 0 1 * (Adotᴴ * A * S).trace +
        (star (Z 0 1) * (Aᴴ * Adot * S).trace + Z 1 1 * ↑(Aᴴ * A * S).trace.re)).re =
        (Z 0 0 * ↑((Adotᴴ * Adot * S).trace.re - invGammaS1)).re +
        (Z 1 1 * ↑(Aᴴ * A * S).trace.re).re +
        (Z 0 1 * (Adotᴴ * A * S).trace + star (Z 0 1) * (Aᴴ * Adot * S).trace).re := by
      simp only [Complex.add_re]
      ring
    rw [hre_split, h00_mul, h11_mul, Complex.ofReal_re, Complex.ofReal_re, hcross]
  rw [hzm]
  dsimp only [A, Adot]
  ring

/-- Dual function `g(λ, ν, Z) = max_{S ⪰ 0} L(S, λ, ν, Z)`. -/
noncomputable def p1DualFunc {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    (lam nu : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  sSup ((fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
    GammaEH GammaS S lam nu Z) '' {S | S.PosSemidef})

/-- Dual feasible domain of Problem `(D1)`: `λ ≥ 0`, `ν ≥ 0`, `Z ⪰ 0`, `D ⪰ 0`,
and `R(H_ID^H) ⊆ R(D)`. -/
def p1DualDomain {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) : Set (ℝ × ℝ × Matrix (Fin 2) (Fin 2) ℂ) :=
  {d | 0 ≤ d.1 ∧ 0 ≤ d.2.1 ∧ d.2.2.PosSemidef ∧
    (compositeMatrix NS H_EH theta d.1 d.2.1 d.2.2).PosSemidef ∧
    LinearMap.range H_IDᴴ.mulVecLin ≤
      LinearMap.range (compositeMatrix NS H_EH theta d.1 d.2.1 d.2.2).mulVecLin}

/-- Dual optimal value `min_{(λ, ν, Z) ∈ D1} g(λ, ν, Z)` of Problem `(D1)`. -/
noncomputable def p1DualOptVal {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ) : ℝ :=
  sInf ((fun d : ℝ × ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦
    p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      d.1 d.2.1 d.2.2) '' p1DualDomain NS H_ID H_EH theta)

/-- Pointwise Lagrangian weak duality for Problem `(P1)`: for every Schur-feasible `S` and every
`λ ≥ 0`, `ν ≥ 0`, `Z ⪰ 0`, `R(S) ≤ L(S, λ, ν, Z)`. -/
theorem rate_le_p1Lagrangian_of_mem_p1SchurFeasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.PosSemidef) :
    achievableRate H_ID sigmaIDSq S ≤
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S lam nu Z := by
  rcases hS with ⟨hS_psd, hE, hLMI, htr⟩
  rw [p1Lagrangian_eq_rate_add_constraints NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
    GammaEH GammaS hS_psd.isHermitian hZ.isHermitian]
  have h1 : 0 ≤ lam * (harvestedEnergy H_EH S - GammaEH) := mul_nonneg hlam (sub_nonneg.mpr hE)
  have h2 : 0 ≤ nu * (P - (S.trace).re) := mul_nonneg hnu (sub_nonneg.mpr htr)
  have h3 : 0 ≤ Matrix.hermTraceInner Z
      (schurCrbMatrix (NS := NS) theta
        (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) S) :=
    hZ.hermTraceInner_nonneg hLMI
  linarith

/-- Weak duality between Problem `(P1)` and Dual Problem `(D1)`:
for every `S ∈ p1Feasible` and `(λ, ν, Z)` with `λ ≥ 0`, `ν ≥ 0`, `Z ⪰ 0` where `L(·, λ, ν, Z)` is
bounded above, `R(S) ≤ g(λ, ν, Z)`. -/
theorem weak_duality_p1 {NID NEH M L : ℕ} (NS : ℕ) (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ} (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS)
    {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.PosSemidef)
    (hbdd : BddAbove ((fun S' ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S' lam nu Z) '' {S' | S'.PosSemidef})) :
    achievableRate H_ID sigmaIDSq S ≤
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS lam nu Z := by
  have hS_schur : S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    (p1Feasible_iff_p1SchurFeasible NS hNS hL H_EH hcos halpha hsigmaS hGammaS hS.2.2.1).mp hS
  refine (rate_le_p1Lagrangian_of_mem_p1SchurFeasible NS H_ID H_EH theta alpha L sigmaSSq
    sigmaIDSq P GammaEH GammaS hS_schur hlam hnu hZ).trans ?_
  exact le_csSup hbdd ⟨S, hS.1, rfl⟩

end LagrangianAndDual

/-! ### Section IV-A: Composite-Matrix Eigenvalue Subspace Decomposition -/

section CompositeSubspace

/-- Finset of indices `i : Fin M` with strictly positive eigenvalues `0 < λ_i(D)`. -/
noncomputable def posEigFinset {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Finset (Fin M) :=
  Finset.univ.filter (fun i ↦ 0 < hD.eigenvalues i)

/-- Positive-eigenvalue rank `r_p = rank(D)` of a Hermitian matrix `D`. -/
noncomputable def compositeRank {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) : ℕ :=
  (posEigFinset hD).card

/-- Zero-eigenvalue nullity `M - r_p` of a Hermitian matrix `D`. -/
noncomputable def compositeNullity {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i ↦ i ∉ posEigFinset hD)).card

/-- Equivalence `Fin r_p ≃ {i // i ∈ posEigFinset hD}`. -/
noncomputable def posEigEquiv {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Fin (compositeRank hD) ≃ {i : Fin M // i ∈ posEigFinset hD} :=
  (posEigFinset hD).equivFin.symm

/-- Equivalence `Fin (M - r_p) ≃ {i // i ∉ posEigFinset hD}`. -/
noncomputable def nullEigEquiv {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Fin (compositeNullity hD) ≃ {i : Fin M // i ∉ posEigFinset hD} :=
  (Finset.univ.filter (fun i ↦ i ∉ posEigFinset hD)).equivFin.symm.trans
    (Equiv.subtypeEquivRight fun i ↦ by simp)

/-- Orthonormal eigenvector matrix `Q^{\overline{null}} ∈ ℂ^{M × r_p}` of the positive eigenvalues
of `D`. -/
noncomputable def compositeQNonnull {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Matrix (Fin M) (Fin (compositeRank hD)) ℂ :=
  fun r k ↦ (hD.eigenvectorBasis (posEigEquiv hD k).1).ofLp r

lemma compositeQNonnull_def {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    compositeQNonnull hD = fun r k ↦ (hD.eigenvectorBasis (posEigEquiv hD k).1).ofLp r := rfl

@[simp, grind =]
lemma compositeQNonnull_apply {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian)
    (r : Fin M) (k : Fin (compositeRank hD)) :
    compositeQNonnull hD r k = (hD.eigenvectorBasis (posEigEquiv hD k).1).ofLp r := rfl

/-- Orthonormal eigenvector matrix `Q^{null} ∈ ℂ^{M × (M - r_p)}` of the nonpositive (zero for
`D ⪰ 0`) eigenvalues of `D`. -/
noncomputable def compositeQNull {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Matrix (Fin M) (Fin (compositeNullity hD)) ℂ :=
  fun r l ↦ (hD.eigenvectorBasis (nullEigEquiv hD l).1).ofLp r

lemma compositeQNull_def {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    compositeQNull hD = fun r l ↦ (hD.eigenvectorBasis (nullEigEquiv hD l).1).ofLp r := rfl

@[simp, grind =]
lemma compositeQNull_apply {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian)
    (r : Fin M) (l : Fin (compositeNullity hD)) :
    compositeQNull hD r l = (hD.eigenvectorBasis (nullEigEquiv hD l).1).ofLp r := rfl

/-- Diagonal matrix `Σ^{\overline{null}} = diag(σ_{p,1}, ..., σ_{p,r_p}) ≻ 0` of positive
eigenvalues of `D`. -/
noncomputable def compositeSigmaNonnull {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
  Matrix.diagonal fun k ↦ (hD.eigenvalues (posEigEquiv hD k).1 : ℂ)

lemma compositeSigmaNonnull_def {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    compositeSigmaNonnull hD =
      Matrix.diagonal fun k ↦ (hD.eigenvalues (posEigEquiv hD k).1 : ℂ) := rfl

@[simp, grind =]
lemma compositeSigmaNonnull_apply {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian)
    (i j : Fin (compositeRank hD)) :
    compositeSigmaNonnull hD i j =
      if i = j then (hD.eigenvalues (posEigEquiv hD i).1 : ℂ) else 0 := by
  simp [compositeSigmaNonnull, Matrix.diagonal_apply]

/-- Inverse square-root `(Σ^{\overline{null}})^{-1/2}` of the positive-eigenvalue diagonal matrix
of `D`. -/
noncomputable def compositeSigmaNonnullInvSqrt {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
  Matrix.diagonal fun k ↦ ((1 / Real.sqrt (hD.eigenvalues (posEigEquiv hD k).1) : ℝ) : ℂ)

lemma compositeSigmaNonnullInvSqrt_def {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    compositeSigmaNonnullInvSqrt hD =
      Matrix.diagonal fun k ↦ ((1 / Real.sqrt (hD.eigenvalues (posEigEquiv hD k).1) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
lemma compositeSigmaNonnullInvSqrt_apply {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) (i j : Fin (compositeRank hD)) :
    compositeSigmaNonnullInvSqrt hD i j =
      if i = j then ((1 / Real.sqrt (hD.eigenvalues (posEigEquiv hD i).1) : ℝ) : ℂ) else 0 := by
  simp [compositeSigmaNonnullInvSqrt, Matrix.diagonal_apply]

/-- Square-root `(Σ^{\overline{null}})^{1/2}`. -/
noncomputable def compositeSigmaNonnullSqrt {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
  Matrix.diagonal fun k ↦ ((Real.sqrt (hD.eigenvalues (posEigEquiv hD k).1) : ℝ) : ℂ)

lemma compositeSigmaNonnullSqrt_def {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    compositeSigmaNonnullSqrt hD =
      Matrix.diagonal fun k ↦ ((Real.sqrt (hD.eigenvalues (posEigEquiv hD k).1) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma compositeSigmaNonnullSqrt_apply {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) (i j : Fin (compositeRank hD)) :
    compositeSigmaNonnullSqrt hD i j =
      if i = j then ((Real.sqrt (hD.eigenvalues (posEigEquiv hD i).1) : ℝ) : ℂ) else 0 := by
  simp [compositeSigmaNonnullSqrt, Matrix.diagonal_apply]

/-- Orthonormality of the eigenbasis of a Hermitian matrix in coordinate form. -/
theorem inner_eigenvectorBasis_eq_ite {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) (i j : Fin M) :
    (∑ r : Fin M, star ((hD.eigenvectorBasis i).ofLp r) * (hD.eigenvectorBasis j).ofLp r) =
      if i = j then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp hD.eigenvectorBasis.orthonormal i j
  simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using horth

/-- Orthonormality `(Q^{\overline{null}})^H Q^{\overline{null}} = I_{r_p}`. -/
theorem conjTranspose_compositeQNonnull_mul_self {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    (compositeQNonnull hD)ᴴ * compositeQNonnull hD = 1 := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compositeQNonnull,
    inner_eigenvectorBasis_eq_ite, Matrix.one_apply]
  have hiff : (posEigEquiv hD k₁).1 = (posEigEquiv hD k₂).1 ↔ k₁ = k₂ := by
    constructor
    · intro h; exact (posEigEquiv hD).injective (Subtype.ext h)
    · intro h; rw [h]
  by_cases hk : k₁ = k₂
  · simp [hk]
  · have hne : (posEigEquiv hD k₁).1 ≠ (posEigEquiv hD k₂).1 := fun h ↦ hk (hiff.mp h)
    simp [hk, hne]

/-- Orthonormality `(Q^{null})^H Q^{null} = I_{M - r_p}`. -/
theorem conjTranspose_compositeQNull_mul_self {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    (compositeQNull hD)ᴴ * compositeQNull hD = 1 := by
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compositeQNull,
    inner_eigenvectorBasis_eq_ite, Matrix.one_apply]
  have hiff : (nullEigEquiv hD l₁).1 = (nullEigEquiv hD l₂).1 ↔ l₁ = l₂ := by
    constructor
    · intro h; exact (nullEigEquiv hD).injective (Subtype.ext h)
    · intro h; rw [h]
  by_cases hl : l₁ = l₂
  · simp [hl]
  · have hne : (nullEigEquiv hD l₁).1 ≠ (nullEigEquiv hD l₂).1 := fun h ↦ hl (hiff.mp h)
    simp [hl, hne]

/-- Mutual orthogonality `(Q^{\overline{null}})^H Q^{null} = 0`. -/
theorem conjTranspose_compositeQNonnull_mul_compositeQNull {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    (compositeQNonnull hD)ᴴ * compositeQNull hD = 0 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compositeQNonnull, compositeQNull,
    inner_eigenvectorBasis_eq_ite, Matrix.zero_apply]
  have hne : (posEigEquiv hD k).1 ≠ (nullEigEquiv hD l).1 := by
    intro h
    exact (nullEigEquiv hD l).2 (h ▸ (posEigEquiv hD k).2)
  simp [hne]

/-- Mutual orthogonality `(Q^{null})^H Q^{\overline{null}} = 0`. -/
theorem conjTranspose_compositeQNull_mul_compositeQNonnull {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    (compositeQNull hD)ᴴ * compositeQNonnull hD = 0 := by
  rw [← Matrix.conjTranspose_conjTranspose (compositeQNonnull hD),
    ← Matrix.conjTranspose_mul, conjTranspose_compositeQNonnull_mul_compositeQNull,
    Matrix.conjTranspose_zero]

/-- Completeness of the eigenbasis split:
`Q^{\overline{null}} (Q^{\overline{null}})^H + Q^{null} (Q^{null})^H = I_M`. -/
theorem compositeQNonnull_outer_add_compositeQNull_outer {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    compositeQNonnull hD * (compositeQNonnull hD)ᴴ +
      compositeQNull hD * (compositeQNull hD)ᴴ = 1 := by
  have hU_right : (hD.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
      (hD.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.property
  ext r c
  have hrc := congrFun (congrFun hU_right r) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply] at hrc
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    compositeQNonnull, compositeQNull]
  rw [← hrc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ posEigFinset hD)]
  congr 1
  · refine Finset.sum_bij (fun k _ ↦ (posEigEquiv hD k).1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (posEigEquiv hD k).2⟩)
      (fun k₁ _ k₂ _ h ↦ (posEigEquiv hD).injective (Subtype.ext h))
      (fun i hi ↦ ⟨(posEigEquiv hD).symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,
        by simp⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun l _ ↦ (nullEigEquiv hD l).1)
      (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nullEigEquiv hD l).2⟩)
      (fun l₁ _ l₂ _ h ↦ (nullEigEquiv hD).injective (Subtype.ext h))
      (fun i hi ↦ ⟨(nullEigEquiv hD).symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,
        by simp⟩)
      (fun _ _ ↦ rfl)

/-- Spectral factorization `D = Q^{\overline{null}} Σ^{\overline{null}} (Q^{\overline{null}})^H`
for any positive-semidefinite matrix `D ⪰ 0`. -/
theorem eq_compositeQNonnull_mul_sigma_mul_conjTranspose {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.PosSemidef) :
    D = compositeQNonnull hD.isHermitian * compositeSigmaNonnull hD.isHermitian *
      (compositeQNonnull hD.isHermitian)ᴴ := by
  have hspec := hD.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  ext r c
  have hrc := congrFun (congrFun hspec r) c
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero] at hrc
  have hdiag : (∑ x : Fin M, (∑ x_1 : Fin M,
      (if x_1 = x then (hD.isHermitian.eigenvectorBasis x_1).ofLp r *
        (hD.isHermitian.eigenvalues x_1 : ℂ) else 0)) *
      (star (hD.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)) x c) =
      ∑ x : Fin M, (hD.isHermitian.eigenvectorBasis x).ofLp r *
        (hD.isHermitian.eigenvalues x : ℂ) * star ((hD.isHermitian.eigenvectorBasis x).ofLp c) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte, Matrix.star_apply, RCLike.star_def,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hrc' := hrc.trans hdiag
  rw [hrc', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ i ∈ posEigFinset hD.isHermitian)]
  have hzero_sum : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ posEigFinset hD.isHermitian),
      (hD.isHermitian.eigenvectorBasis i).ofLp r *
        (hD.isHermitian.eigenvalues i : ℂ) *
        star ((hD.isHermitian.eigenvectorBasis i).ofLp c)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ¬ (0 < hD.isHermitian.eigenvalues i) := by
      simpa [posEigFinset] using hi
    have heig0 : hD.isHermitian.eigenvalues i = 0 :=
      le_antisymm (not_lt.mp hnot) (hD.eigenvalues_nonneg i)
    simp [heig0]
  rw [hzero_sum, add_zero]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compositeQNonnull, compositeSigmaNonnull,
    Matrix.diagonal_apply, mul_ite, mul_zero]
  symm
  refine Finset.sum_bij (fun k _ ↦ (posEigEquiv hD.isHermitian k).1)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (posEigEquiv hD.isHermitian k).2⟩)
    (fun k₁ _ k₂ _ h ↦ (posEigEquiv hD.isHermitian).injective (Subtype.ext h))
    (fun i hi ↦ ⟨(posEigEquiv hD.isHermitian).symm ⟨i, (Finset.mem_filter.mp hi).2⟩,
      Finset.mem_univ _, by simp⟩)
    (fun k _ ↦ ?_)
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp

/-- Adjoint identity `star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y)` for complex matrices. -/
theorem dotProduct_mulVec_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) (y : Fin m → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Nullspace annihilation from `R(H_ID^H) ⊆ R(D)`: `H_ID * Q^{null} = 0`. -/
theorem mul_compositeQNull_eq_zero_of_range_le {NID M : ℕ}
    {H_ID : Matrix (Fin NID) (Fin M) ℂ} {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.PosSemidef)
    (hrange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin) :
    H_ID * compositeQNull hD.isHermitian = 0 := by
  ext i l
  let idx : Fin M := (nullEigEquiv hD.isHermitian l).1
  have hnot : ¬ (0 < hD.isHermitian.eigenvalues idx) := by
    have hmem := (nullEigEquiv hD.isHermitian l).2
    simpa [posEigFinset, idx] using hmem
  have heig0 : hD.isHermitian.eigenvalues idx = 0 :=
    le_antisymm (not_lt.mp hnot) (hD.eigenvalues_nonneg idx)
  let q : Fin M → ℂ := ⇑(hD.isHermitian.eigenvectorBasis idx)
  have hDq : D *ᵥ q = 0 := by
    rw [hD.isHermitian.mulVec_eigenvectorBasis idx, heig0]
    simp
  let u : Fin NID → ℂ := H_ID *ᵥ q
  have hu_norm : star u ⬝ᵥ u = 0 := by
    obtain ⟨x, hx⟩ := hrange ⟨u, rfl⟩
    change D *ᵥ x = H_IDᴴ *ᵥ u at hx
    have h1 : star u ⬝ᵥ u = star q ⬝ᵥ (H_IDᴴ *ᵥ u) :=
      dotProduct_mulVec_conjTranspose H_ID q u
    have h2 : star q ⬝ᵥ (D *ᵥ x) = star (D *ᵥ q) ⬝ᵥ x := by
      rw [dotProduct_mulVec_conjTranspose, hD.isHermitian.eq]
    rw [h1, ← hx, h2, hDq, star_zero, zero_dotProduct]
  have hui : u i = 0 := by
    have hsum : (∑ r : Fin NID, Complex.normSq (u r)) = 0 := by
      have hre : (star u ⬝ᵥ u).re = 0 := by rw [hu_norm, Complex.zero_re]
      simpa [dotProduct, Complex.normSq_apply] using hre
    have hle : Complex.normSq (u i) ≤ ∑ r : Fin NID, Complex.normSq (u r) :=
      Finset.single_le_sum (fun r _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans_eq hsum) (Complex.normSq_nonneg _))
  simpa [u, q, idx, Matrix.mul_apply, Matrix.mulVec, dotProduct, compositeQNull] using hui

end CompositeSubspace

end Papers.arxiv_2210_16716
