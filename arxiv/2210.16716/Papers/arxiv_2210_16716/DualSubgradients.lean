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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.DualSubspace
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.SystemModel

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Subgradients for Solving Dual Problem `(D1)`

Formalizes Section IV-B of Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit Optimization for
Multi-functional MIMO Systems Integrating Sensing, Communication, and Powering"*
(`arXiv:2210.16716v1`):

1. **Minimum Hermitian Eigenvalue Attainment (`Matrix.IsHermitian.minEigenvalue`)**:
   - `exists_unit_eigenvector_minEigenvalue`: existence of a unit eigenvector `q` attaining
     `Matrix.IsHermitian.minEigenvalue`.
2. **Sharp Subgradients for Dual Problem `(D1)` (Section IV-B)**:
   - `dualFuncSubgrad` & `dualFunc_subgrad_ineq`: subgradient of the convex dual function
     `g(λ, ν, Z)` at `(λ₀, ν₀, Z₀)`.
   - `negMinEigDSubgrad` & `negMinEigD_subgrad_ineq`: subgradient of `-λ_min(D(λ, ν, Z))` for the
     LMI constraint `D ⪰ 0`.
   - `negMinEigZSubgrad` & `negMinEigZ_subgrad_ineq`: subgradient of `-λ_min(Z)` for the LMI
     constraint `Z ⪰ 0`.

## Main declarations

- `Papers.arxiv_2210_16716.exists_unit_eigenvector_minEigenvalue`.
- `Papers.arxiv_2210_16716.dualFuncSubgrad`, `Papers.arxiv_2210_16716.dualFunc_subgrad_ineq`,
  `Papers.arxiv_2210_16716.negMinEigDSubgrad`,
  `Papers.arxiv_2210_16716.negMinEigD_subgrad_ineq`,
  `Papers.arxiv_2210_16716.negMinEigZSubgrad`,
  `Papers.arxiv_2210_16716.negMinEigZ_subgrad_ineq`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Section IV-B):
- Subgradient of `g(λ, ν, Z)` (lines 291–295): `dualFuncSubgrad`, `dualFunc_subgrad_ineq`.
- Subgradient of `-λ_min(D)` (lines 296–300): `negMinEigDSubgrad`, `negMinEigD_subgrad_ineq`.
- Subgradient of `-λ_min(Z)` (lines 301–305): `negMinEigZSubgrad`, `negMinEigZ_subgrad_ineq`.

## Formalization Notes

- **Section IV-B, lines 294, 299, and 304 (`ISACSWIPT.tex`)**: in the fourth (`z_2`) entry of each
  subgradient vector, the source writes `+ j tr(Ȧ^H A S^* - A^H Ȧ S^*)` (and `+ j q_1^H (Ȧ^H A -
  A^H Ȧ) q_1`, `- j (q_{2,1}^† q_{2,2} - q_{2,2}^† q_{2,1})`). Because `w - w^† = 2 j Im(w)`
  already carries an imaginary factor `j`, multiplying by `j` makes the fourth coordinate purely
  real (`2 (Re w - Im w)`) instead of the conjugate Wirtinger gradient `2 w^†` needed for
  `Re(Δz_2^† g_4) = 2 Re(Δz_2 w)`. `dualFuncSubgrad`, `negMinEigDSubgrad`, and
  `negMinEigZSubgrad` formalize the exact complex entries `2 tr(A^H Ȧ S^*)`,
  `2 q_1^H A^H Ȧ q_1`, and `-2 q_{2,2}^† q_{2,1}`; the counterexample for purely imaginary
  perturbations `Δz_2 = j δ` is established in `WitnessesAndErrata.lean` and `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

section Subgradients

private lemma re_eq_of_isHermitian_diag' {n : Type*}
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    ((A i i).re : ℂ) = A i i := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def]
  exact hA.apply i i

private lemma re_conj_mul_add_mul_conj' (z w : ℂ) :
    (z * w + star z * star w).re = (star z * (2 * star w)).re := by
  have h1 : (z * w).re = (star z * star w).re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_mul, mul_comm]
  have h2 : star z * (2 * star w) = ((2 : ℝ) : ℂ) * (star z * star w) := by
    push_cast
    ring
  rw [Complex.add_re, h1, h2, Complex.re_ofReal_mul]
  ring

private lemma re_mul_conj_self (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  have him : (z * star z).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
  exact Complex.ext (re_mul_conj_self z) (by rw [him, Complex.ofReal_im])

/-- Existence of a unit eigenvector `q` attaining `Matrix.IsHermitian.minEigenvalue`. -/
theorem exists_unit_eigenvector_minEigenvalue {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ∃ q : Fin n → ℂ,
      star q ⬝ᵥ q = 1 ∧
      A *ᵥ q = ((hA.minEigenvalue : ℝ) : ℂ) • q ∧
      (star q ⬝ᵥ (A *ᵥ q)).re = hA.minEigenvalue := by
  intro _
  obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let q : Fin n → ℂ := ⇑(hA.eigenvectorBasis i₀)
  have hnorm : star q ⬝ᵥ q = 1 := by
    dsimp only [q, dotProduct]
    simpa using inner_eigenvectorBasis_eq_ite hA i₀ i₀
  have heig : A *ᵥ q = ((hA.minEigenvalue : ℝ) : ℂ) • q := by
    rw [hA.mulVec_eigenvectorBasis i₀]
    change ((hA.eigenvalues i₀ : ℝ) : ℂ) • q = ((hA.minEigenvalue : ℝ) : ℂ) • q
    rw [hi₀]
  have hre : (star q ⬝ᵥ (A *ᵥ q)).re = hA.minEigenvalue := by
    rw [heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one, Complex.ofReal_re]
  exact ⟨q, hnorm, heig, hre⟩

private lemma minEigenvalue_le_re_dotProduct {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {u : Fin n → ℂ} (hu : star u ⬝ᵥ u = 1) :
    hA.minEigenvalue ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 u
  have hnorm_sq : ‖x‖ ^ 2 = 1 := by
    have hre : (star u ⬝ᵥ u).re = 1 := by rw [hu, Complex.one_re]
    rw [EuclideanSpace.norm_sq_eq]
    simpa [x, dotProduct, Complex.normSq_apply, Complex.sq_norm] using hre
  have hinner : inner ℂ x (A.toEuclideanLin x) = star u ⬝ᵥ (A *ᵥ u) := by
    rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hray := hA.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [hnorm_sq, mul_one, hinner, RCLike.re_to_complex] at hray
  exact hray

/-- Sharp subgradient 5-tuple of the dual function `g(λ, ν, Z)`:
`(tr(H_EH^H H_EH S^*) - Γ_EH, P - tr(S^*), tr(Ȧ^H Ȧ S^*) - 1/Γ_{S,1}, 2 tr(A^H Ȧ S^*),
tr(A^H A S^*))`. -/
noncomputable def dualFuncSubgrad {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P GammaEH GammaS : ℝ) (S_star : Matrix (Fin M) (Fin M) ℂ) :
    ℝ × ℝ × ℝ × ℂ × ℝ :=
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  let invGammaS1 := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  (((H_EHᴴ * H_EH * S_star).trace).re - GammaEH,
    P - (S_star.trace).re,
    ((Adotᴴ * Adot * S_star).trace).re - invGammaS1,
    2 * (Aᴴ * Adot * S_star).trace,
    ((Aᴴ * A * S_star).trace).re)

/-- Subgradient inequality for the convex dual function `g(λ, ν, Z)` at `(λ₀, ν₀, Z₀)`. -/
theorem dualFunc_subgrad_ineq {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {lam₀ nu₀ : ℝ} {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀.IsHermitian)
    {S_star : Matrix (Fin M) (Fin M) ℂ} (hS_star : S_star.PosSemidef)
    (hmax : IsMaxOn (fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam₀ nu₀ Z₀) {S | S.PosSemidef} S_star)
    {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsHermitian)
    (hbdd : BddAbove ((fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam nu Z) '' {S | S.PosSemidef})) :
    let g := p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS;
    let sub := dualFuncSubgrad NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S_star;
    g lam₀ nu₀ Z₀ +
      (lam - lam₀) * sub.1 +
      (nu - nu₀) * sub.2.1 +
      ((Z 0 0).re - (Z₀ 0 0).re) * sub.2.2.1 +
      (star (Z 0 1 - Z₀ 0 1) * sub.2.2.2.1).re +
      ((Z 1 1).re - (Z₀ 1 1).re) * sub.2.2.2.2 ≤ g lam nu Z := by
  intro g sub
  have hg₀ : g lam₀ nu₀ Z₀ =
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        S_star lam₀ nu₀ Z₀ := by
    refine le_antisymm ?_
      (le_csSup ⟨_, fun y ⟨S, hS, hEq⟩ ↦ by rw [← hEq]; exact hmax hS⟩ ⟨S_star, hS_star, rfl⟩)
    refine csSup_le ⟨_, ⟨S_star, hS_star, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact hmax hS
  have hg_le : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      S_star lam nu Z ≤ g lam nu Z :=
    le_csSup hbdd ⟨S_star, hS_star, rfl⟩
  have hdiff : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      S_star lam nu Z -
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        S_star lam₀ nu₀ Z₀ =
      (lam - lam₀) * sub.1 + (nu - nu₀) * sub.2.1 +
      ((Z 0 0).re - (Z₀ 0 0).re) * sub.2.2.1 +
      (star (Z 0 1 - Z₀ 0 1) * sub.2.2.2.1).re +
      ((Z 1 1).re - (Z₀ 1 1).re) * sub.2.2.2.2 := by
    rw [p1Lagrangian_def, p1Lagrangian_def]
    dsimp only [sub, dualFuncSubgrad]
    rw [trace_compositeMatrix_mul_re NS H_EH theta lam nu hZ hS_star.isHermitian,
      trace_compositeMatrix_mul_re NS H_EH theta lam₀ nu₀ hZ₀ hS_star.isHermitian]
    have hstar_re : (star (Z 0 1 - Z₀ 0 1) * (2 * ((targetResponse NS M theta)ᴴ *
        targetResponseDeriv NS M theta * S_star).trace)).re =
        (star (Z 0 1) * (2 * ((targetResponse NS M theta)ᴴ *
          targetResponseDeriv NS M theta * S_star).trace)).re -
        (star (Z₀ 0 1) * (2 * ((targetResponse NS M theta)ᴴ *
          targetResponseDeriv NS M theta * S_star).trace)).re := by
      rw [star_sub, sub_mul, Complex.sub_re]
    rw [hstar_re]
    ring
  linarith

/-- Sharp subgradient 5-tuple of `-λ_min(D)` at `(λ₀, ν₀, Z₀)`:
`(q_1^H H_EH^H H_EH q_1, -1, q_1^H Ȧ^H Ȧ q_1, 2 q_1^H A^H Ȧ q_1, q_1^H A^H A q_1)`. -/
noncomputable def negMinEigDSubgrad {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (q₁ : Fin M → ℂ) :
    ℝ × ℝ × ℝ × ℂ × ℝ :=
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  ((star q₁ ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ q₁)).re,
    -1,
    (star q₁ ⬝ᵥ ((Adotᴴ * Adot) *ᵥ q₁)).re,
    2 * (star q₁ ⬝ᵥ ((Aᴴ * Adot) *ᵥ q₁)),
    (star q₁ ⬝ᵥ ((Aᴴ * A) *ᵥ q₁)).re)

/-- Subgradient inequality for `-λ_min(D(λ, ν, Z))` at `(λ₀, ν₀, Z₀)`. -/
theorem negMinEigD_subgrad_ineq {NEH M : ℕ} (hM : 0 < M) (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ)
    {lam₀ nu₀ : ℝ} {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀.IsHermitian)
    {q₁ : Fin M → ℂ} (hq₁_norm : star q₁ ⬝ᵥ q₁ = 1)
    (hq₁_eig :
      let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      (star q₁ ⬝ᵥ (compositeMatrix NS H_EH theta lam₀ nu₀ Z₀ *ᵥ q₁)).re =
        (isHermitian_compositeMatrix NS H_EH theta lam₀ nu₀ hZ₀).minEigenvalue)
    {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsHermitian) :
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let hD₀ := isHermitian_compositeMatrix NS H_EH theta lam₀ nu₀ hZ₀;
    let hD := isHermitian_compositeMatrix NS H_EH theta lam nu hZ;
    let sub := negMinEigDSubgrad NS H_EH theta q₁;
    - hD₀.minEigenvalue +
      (lam - lam₀) * sub.1 +
      (nu - nu₀) * sub.2.1 +
      ((Z 0 0).re - (Z₀ 0 0).re) * sub.2.2.1 +
      (star (Z 0 1 - Z₀ 0 1) * sub.2.2.2.1).re +
      ((Z 1 1).re - (Z₀ 1 1).re) * sub.2.2.2.2 ≤ - hD.minEigenvalue := by
  intro _ hD₀ hD sub
  let Q₁ : Matrix (Fin M) (Fin M) ℂ := Matrix.vecMulVec q₁ (star q₁)
  have hQ₁_herm : Q₁.IsHermitian := by
    ext i j; simp [Q₁, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hquad_eq : ∀ (l n : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ),
      star q₁ ⬝ᵥ (compositeMatrix NS H_EH theta l n W *ᵥ q₁) =
        (compositeMatrix NS H_EH theta l n W * Q₁).trace := by
    intro l n W
    rw [Matrix.trace_mul_comm _ Q₁, trace_vecMulVec_mul]
  have htr_Q₁ : (Q₁.trace).re = 1 := by
    dsimp only [Q₁]
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hq₁_norm, Complex.one_re]
  have hB_eq : ∀ B : Matrix (Fin M) (Fin M) ℂ, (B * Q₁).trace = star q₁ ⬝ᵥ (B *ᵥ q₁) := by
    intro B; rw [Matrix.trace_mul_comm B Q₁, trace_vecMulVec_mul]
  have hray := minEigenvalue_le_re_dotProduct hD hq₁_norm
  have hdiff : (star q₁ ⬝ᵥ (compositeMatrix NS H_EH theta lam₀ nu₀ Z₀ *ᵥ q₁)).re -
      (star q₁ ⬝ᵥ (compositeMatrix NS H_EH theta lam nu Z *ᵥ q₁)).re =
      (lam - lam₀) * sub.1 + (nu - nu₀) * sub.2.1 +
      ((Z 0 0).re - (Z₀ 0 0).re) * sub.2.2.1 +
      (star (Z 0 1 - Z₀ 0 1) * sub.2.2.2.1).re +
      ((Z 1 1).re - (Z₀ 1 1).re) * sub.2.2.2.2 := by
    rw [hquad_eq, hquad_eq,
      trace_compositeMatrix_mul_re NS H_EH theta lam₀ nu₀ hZ₀ hQ₁_herm,
      trace_compositeMatrix_mul_re NS H_EH theta lam nu hZ hQ₁_herm,
      htr_Q₁, hB_eq, hB_eq, hB_eq, hB_eq]
    dsimp only [sub, negMinEigDSubgrad]
    have hstar_re : (star (Z 0 1 - Z₀ 0 1) * (2 * (star q₁ ⬝ᵥ
        (((targetResponse NS M theta)ᴴ * targetResponseDeriv NS M theta) *ᵥ q₁)))).re =
        (star (Z 0 1) * (2 * (star q₁ ⬝ᵥ
          (((targetResponse NS M theta)ᴴ * targetResponseDeriv NS M theta) *ᵥ q₁)))).re -
        (star (Z₀ 0 1) * (2 * (star q₁ ⬝ᵥ
          (((targetResponse NS M theta)ᴴ * targetResponseDeriv NS M theta) *ᵥ q₁)))).re := by
      rw [star_sub, sub_mul, Complex.sub_re]
    rw [hstar_re]
    ring
  linarith

/-- Sharp subgradient 5-tuple of `-λ_min(Z)` at `(λ₀, ν₀, Z₀)`:
`(0, 0, -|q_{2,1}|^2, -2 q_{2,2}^† q_{2,1}, -|q_{2,2}|^2)`. -/
noncomputable def negMinEigZSubgrad (q₂ : Fin 2 → ℂ) :
    ℝ × ℝ × ℝ × ℂ × ℝ :=
  (0,
    0,
    -Complex.normSq (q₂ 0),
    -2 * star (q₂ 1) * q₂ 0,
    -Complex.normSq (q₂ 1))

/-- Subgradient inequality for `-λ_min(Z)` at `(λ₀, ν₀, Z₀)`. -/
theorem negMinEigZ_subgrad_ineq
    {lam₀ nu₀ : ℝ} {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀.IsHermitian)
    {q₂ : Fin 2 → ℂ} (hq₂_norm : star q₂ ⬝ᵥ q₂ = 1)
    (hq₂_eig : (star q₂ ⬝ᵥ (Z₀ *ᵥ q₂)).re = hZ₀.minEigenvalue)
    {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsHermitian) :
    let sub := negMinEigZSubgrad q₂;
    - hZ₀.minEigenvalue +
      (lam - lam₀) * sub.1 +
      (nu - nu₀) * sub.2.1 +
      ((Z 0 0).re - (Z₀ 0 0).re) * sub.2.2.1 +
      (star (Z 0 1 - Z₀ 0 1) * sub.2.2.2.1).re +
      ((Z 1 1).re - (Z₀ 1 1).re) * sub.2.2.2.2 ≤ - hZ.minEigenvalue := by
  intro sub
  have hquad_herm : ∀ {W : Matrix (Fin 2) (Fin 2) ℂ}, W.IsHermitian →
      (star q₂ ⬝ᵥ (W *ᵥ q₂)).re =
        (W 0 0).re * Complex.normSq (q₂ 0) +
        (W 1 1).re * Complex.normSq (q₂ 1) +
        (star (W 0 1) * (2 * star (q₂ 1) * q₂ 0)).re := by
    intro W hW
    have hW10 : W 1 0 = star (W 0 1) := (hW.apply 1 0).symm
    have hW00 : ((W 0 0).re : ℂ) = W 0 0 := re_eq_of_isHermitian_diag' hW 0
    have hW11 : ((W 1 1).re : ℂ) = W 1 1 := re_eq_of_isHermitian_diag' hW 1
    have hexp : star q₂ ⬝ᵥ (W *ᵥ q₂) =
        W 0 0 * (q₂ 0 * star (q₂ 0)) + W 1 1 * (q₂ 1 * star (q₂ 1)) +
        (W 0 1 * (star (q₂ 0) * q₂ 1) + star (W 0 1) * (star (q₂ 1) * q₂ 0)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hW10]
      ring
    have h00_mul : W 0 0 * (q₂ 0 * star (q₂ 0)) =
        (((W 0 0).re * Complex.normSq (q₂ 0) : ℝ) : ℂ) := by
      conv_lhs => rw [← hW00, mul_star_self_eq_normSq (q₂ 0), ← Complex.ofReal_mul]
    have h11_mul : W 1 1 * (q₂ 1 * star (q₂ 1)) =
        (((W 1 1).re * Complex.normSq (q₂ 1) : ℝ) : ℂ) := by
      conv_lhs => rw [← hW11, mul_star_self_eq_normSq (q₂ 1), ← Complex.ofReal_mul]
    have hcross : (W 0 1 * (star (q₂ 0) * q₂ 1) + star (W 0 1) * (star (q₂ 1) * q₂ 0)).re =
        (star (W 0 1) * (2 * star (q₂ 1) * q₂ 0)).re := by
      have hconj : star (star (q₂ 0) * q₂ 1) = star (q₂ 1) * q₂ 0 := by
        rw [star_mul, star_star, mul_comm]
      have hc := re_conj_mul_add_mul_conj' (W 0 1) (star (q₂ 0) * q₂ 1)
      rw [hconj] at hc
      have hassoc : star (W 0 1) * (2 * (star (q₂ 1) * q₂ 0)) =
          star (W 0 1) * (2 * star (q₂ 1) * q₂ 0) := by ring
      rwa [hassoc] at hc
    rw [hexp, Complex.add_re, Complex.add_re, h00_mul, h11_mul, Complex.ofReal_re,
      Complex.ofReal_re, hcross]
  have hray := minEigenvalue_le_re_dotProduct hZ hq₂_norm
  rw [hquad_herm hZ₀] at hq₂_eig
  rw [hquad_herm hZ] at hray
  dsimp only [sub, negMinEigZSubgrad]
  have hstar : star (Z 0 1 - Z₀ 0 1) * (-2 * star (q₂ 1) * q₂ 0) =
      -(star (Z 0 1) * (2 * star (q₂ 1) * q₂ 0) - star (Z₀ 0 1) * (2 * star (q₂ 1) * q₂ 0)) := by
    rw [star_sub]
    ring
  rw [hstar, Complex.neg_re, Complex.sub_re]
  linarith

end Subgradients

end Papers.arxiv_2210_16716
