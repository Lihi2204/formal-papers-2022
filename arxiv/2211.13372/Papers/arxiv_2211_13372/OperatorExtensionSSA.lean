module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v3), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13372.StrongSubadditivity

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Operator Extension of Strong Subadditivity and Purification Marginal Rank-Deficiency

This module formalizes Kim's operator extension of strong subadditivity (Corollary 1) from Lin,
Kim, and Hsieh (*Lett. Math. Phys.* 113, 68 (2023), `arXiv:2211.13372v3`, Section 2, lines
261–282):

$$\mathrm{Tr}_{BC}\!\left(\rho_{ABC}(\log \rho_{ABC} + \log \rho_B - \log \rho_{AB} -
\log \rho_{BC})\right) \geq 0$$

for every $\rho_{ABC} \in \mathcal{S}(\mathcal{H}_A \otimes \mathcal{H}_B \otimes
\mathcal{H}_C)_{++}$, together with the four-party pure-state logarithm mirror identities across
the `ABC : D` and `AB : CD` cuts, the $M_A^\dagger M_A$-tested trace inequalities, and the
rank-deficiency of unperturbed purification `CD`-marginals whenever $\dim \mathcal{H}_C \geq 2$.

## Main declarations

- `Papers.arxiv_2211_13372.purification_cfc_log_marginalD_mulVec_eq`: four-party pure-state
  logarithm mirror identity across the `ABC : D` cut.
- `Papers.arxiv_2211_13372.purification_cfc_log_marginalCD_mulVec_eq`: four-party pure-state
  logarithm mirror identity across the `AB : CD` cut on `(A × B) × (C × D)`.
- `Papers.arxiv_2211_13372.purification_kronAssocLeft_cfc_log_marginalCD_mulVec_eq`:
  reassociated `AB : CD` logarithm mirror identity directly on `((A × B) × C) × D`.
- `Papers.arxiv_2211_13372.re_trace_mul_operator_extension_ssa_nonneg`: real-trace nonnegativity
  after testing with $M_A^\dagger M_A$, proved via depolarizing regularization on
  $\mathcal{H}_C \otimes \mathcal{H}_D$.
- `Papers.arxiv_2211_13372.operator_extension_ssa`: Kim's operator extension of strong
  subadditivity on $\mathcal{H}_A$.
- `Papers.arxiv_2211_13372.trace_mul_operator_extension_ssa_nonneg`: scalar-order nonnegativity
  of $\mathrm{Tr}_A(M_A^\dagger M_A \,\mathrm{Tr}_{BC}(\dots))$ in `𝕜` under `ComplexOrder`.
- `Papers.arxiv_2211_13372.purification_marginalCD_not_posDef`: general rank-deficiency of
  unperturbed purification `CD`-marginals when `2 ≤ Fintype.card C`.
- `Papers.arxiv_2211_13372.purification_marginalCD_not_posDef_fin_two` and
  `Papers.arxiv_2211_13372.exists_purification_fin_two_marginalCD_not_posDef`: concrete
  three-qubit counterexample and canonical purification witness on `Fin 2`.

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v3`, lines 261–282):
  - Corollary 1 (`\label{corollary:operator_extension_ssa}`, Eq. (12), lines 261–267):
    `operator_extension_ssa`.
  - Pure-state logarithm mirror identities $\log \rho_D |\rho\rangle = \log \rho_{ABC} |\rho\rangle$
    and $\log \rho_{CD} |\rho\rangle = \log \rho_{AB} |\rho\rangle$ (line 277):
    `purification_cfc_log_marginalD_mulVec_eq`, `purification_cfc_log_marginalCD_mulVec_eq`, and
    `purification_kronAssocLeft_cfc_log_marginalCD_mulVec_eq`.
  - Tested trace inequality Eq. (15) (lines 273–281): `re_trace_mul_operator_extension_ssa_nonneg`
    and `trace_mul_operator_extension_ssa_nonneg`.
  - Rank-deficiency of unperturbed $\rho_{CD}$ when $\dim \mathcal{H}_C \geq 2$ (lines 269–272):
    `purification_marginalCD_not_posDef`, `purification_marginalCD_not_posDef_fin_two`, and
    `exists_purification_fin_two_marginalCD_not_posDef`.

## Formalization Notes

- In `main_arxiv3.tex` (`arXiv:2211.13372v3`, lines 269–272, proof
  of Corollary 1), applying Theorem 1 directly to the unperturbed marginal
  $\rho_{CD}$ of a purification $|\rho\rangle_{ABCD}$ of $\rho_{ABC} \in \mathcal{S}(\mathcal{H}_A
  \otimes \mathcal{H}_B \otimes \mathcal{H}_C)_{++}$ would require $\rho_{CD} \in
  \mathcal{S}(\mathcal{H}_C \otimes \mathcal{H}_D)_{++}$. As shown in
  `purification_marginalCD_not_posDef` and `purification_marginalCD_not_posDef_fin_two`,
  $\mathrm{rank}(\rho_{CD}) \leq \dim(\mathcal{H}_A \otimes \mathcal{H}_B)$ whereas
  $\dim \mathcal{H}_D \geq \dim(\mathcal{H}_A \otimes \mathcal{H}_B \otimes \mathcal{H}_C)$, so
  $\rho_{CD}$ is rank-deficient whenever $\dim \mathcal{H}_C \geq 2$. Corollary 1 itself holds
  unchanged via the strictly positive definite depolarized family
  $\sigma_\varepsilon = (1 - \varepsilon)\rho_{CD} + \varepsilon (\dim \mathcal{H}_{CD})^{-1}
  I_{CD} \to \rho_{CD}$ as $\varepsilon \to 0^+$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Filter Matrix Topology
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Four-Party Purification Mirror Identities for Matrix Logarithms -/

section MirrorIdentities

private lemma sum_ite_const_zero {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (P : Prop)
    [Decidable P] (f : ι → R) :
    (∑ i ∈ s, if P then f i else 0) = if P then ∑ i ∈ s, f i else 0 := by
  split_ifs <;> simp

private lemma ite_and_zero {R : Type*} [Zero R] (P Q : Prop) [Decidable P] [Decidable Q] (x : R) :
    (if P ∧ Q then x else 0) = if P then (if Q then x else 0) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Four-party pure-state logarithm mirror identity across the `ABC : D` bipartition: for any
finite index types `A`, `B`, `C`, `D`, scalar field `𝕜` satisfying `[RCLike 𝕜]`, and vector
`ψ : ((A × B) × C) × D → 𝕜` with pure-state matrix `τ = vecMulVec ψ (star ψ)`,
$$(I_{ABC} \otimes \log \tau_D)\,\psi = (\log \tau_{ABC} \otimes I_D)\,\psi.$$ -/
theorem purification_cfc_log_marginalD_mulVec_eq
    {𝕜 A B C D : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ : ((A × B) × C) × D → 𝕜) :
    (((1 : Matrix ((A × B) × C) ((A × B) × C) 𝕜) ⊗ₖ
        cfc Real.log (vecMulVec ψ (star ψ)).partialTraceLeft) *ᵥ ψ) =
      ((cfc Real.log (vecMulVec ψ (star ψ)).partialTraceRight ⊗ₖ
        (1 : Matrix D D 𝕜)) *ᵥ ψ) :=
  one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec Real.log ψ

/-- Four-party pure-state logarithm mirror identity across the `AB : CD` bipartition: for any
finite index types `A`, `B`, `C`, `D`, scalar field `𝕜` satisfying `[RCLike 𝕜]`, and vector
`ψ' : (A × B) × (C × D) → 𝕜` with pure-state matrix `τ' = vecMulVec ψ' (star ψ')`,
$$(I_{AB} \otimes \log \tau'_{CD})\,\psi' = (\log \tau'_{AB} \otimes I_{CD})\,\psi'.$$ -/
theorem purification_cfc_log_marginalCD_mulVec_eq
    {𝕜 A B C D : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ' : (A × B) × (C × D) → 𝕜) :
    (((1 : Matrix (A × B) (A × B) 𝕜) ⊗ₖ
        cfc Real.log (vecMulVec ψ' (star ψ')).partialTraceLeft) *ᵥ ψ') =
      ((cfc Real.log (vecMulVec ψ' (star ψ')).partialTraceRight ⊗ₖ
        (1 : Matrix (C × D) (C × D) 𝕜)) *ᵥ ψ') :=
  one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec Real.log ψ'

/-- Reassociated four-party pure-state logarithm mirror identity across the `AB : CD` cut on
`((A × B) × C) × D`: for any finite index types `A`, `B`, `C`, `D`, scalar field `𝕜` satisfying
`[RCLike 𝕜]`, and vector `ψ : ((A × B) × C) × D → 𝕜` with `τ = vecMulVec ψ (star ψ)` and
`CD`-marginal `τ_CD = Matrix.partialTraceLeft (τ.submatrix e e)` along
`e = (Equiv.prodAssoc (A × B) C D).symm`, applying `kronAssocLeft 1 (cfc Real.log τ_CD)` to `ψ`
equals applying `(cfc Real.log (marginalAB τ.partialTraceRight) ⊗ₖ 1) ⊗ₖ 1` to `ψ`. -/
theorem purification_kronAssocLeft_cfc_log_marginalCD_mulVec_eq
    {𝕜 A B C D : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ : ((A × B) × C) × D → 𝕜) :
    (kronAssocLeft (1 : Matrix (A × B) (A × B) 𝕜)
        (cfc Real.log (Matrix.partialTraceLeft
          ((vecMulVec ψ (star ψ)).submatrix
            (Equiv.prodAssoc (A × B) C D).symm
            (Equiv.prodAssoc (A × B) C D).symm))) *ᵥ ψ) =
      (((cfc Real.log (marginalAB (vecMulVec ψ (star ψ)).partialTraceRight) ⊗ₖ
          (1 : Matrix C C 𝕜)) ⊗ₖ (1 : Matrix D D 𝕜)) *ᵥ ψ) := by
  let e : ((A × B) × (C × D)) ≃ (((A × B) × C) × D) := (Equiv.prodAssoc (A × B) C D).symm
  let ψ' : (A × B) × (C × D) → 𝕜 := fun q ↦ ψ (e q)
  have hL : (vecMulVec ψ' (star ψ')).partialTraceLeft =
      Matrix.partialTraceLeft ((vecMulVec ψ (star ψ)).submatrix e e) := by
    ext cd₁ cd₂; simp [ψ', e, Matrix.partialTraceLeft_apply, vecMulVec_apply]
  have hR : (vecMulVec ψ' (star ψ')).partialTraceRight =
      marginalAB (vecMulVec ψ (star ψ)).partialTraceRight := by
    ext ab₁ ab₂
    simp [ψ', e, marginalAB_apply, Matrix.partialTraceRight_apply, vecMulVec_apply,
      Fintype.sum_prod_type]
  have hmir := purification_cfc_log_marginalCD_mulVec_eq ψ'
  rw [hL, hR] at hmir
  ext ⟨⟨ab, c⟩, d⟩
  have hpt := congr_fun hmir (ab, (c, d))
  simp only [Matrix.mulVec, dotProduct, kronAssocLeft_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ψ', e, Equiv.prodAssoc_symm_apply] at hpt ⊢
  exact hpt

end MirrorIdentities

/-! ### Algebraic, Functional-Calculus, and Continuity Helpers -/

section Helpers

private def ssaRegFactor {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (F G : ℝ → ℝ) (ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜) :
    Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
  cfc G ρ +
    ((1 : Matrix A A 𝕜) ⊗ₖ cfc Real.log (marginalB ρ)) ⊗ₖ (1 : Matrix C C 𝕜) -
    (cfc F (marginalAB ρ) ⊗ₖ (1 : Matrix C C 𝕜)) -
    kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log (marginalBC ρ))

private lemma sum_hermitian_mul_star_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {W P : Matrix m m 𝕜} (hW : W.IsHermitian) (hWW : W * W = P) (x y : m) :
    (∑ d : m, W x d * star (W y d)) = P x y := by
  calc ∑ d : m, W x d * star (W y d)
      = ∑ d : m, W x d * Wᴴ d y := rfl
    _ = (W * W) x y := by rw [hW.eq, Matrix.mul_apply]
    _ = P x y := by rw [hWW]

private lemma isStrictDensityMatrix_convex_local {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {P : Matrix m m 𝕜} (hP : P.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictDensityMatrix ((1 - ε) • P + ε • ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜))) := by
  have hu : IsStrictDensityMatrix ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)) :=
    isStrictDensityMatrix_inv_card_smul_one
  refine isStrictDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [add_comm]
    exact (hu.posDef.smul hε.1).add_posSemidef (hP.posSemidef.smul (sub_nonneg.mpr hε.2.le))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP.trace, hu.trace,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, mul_one,
      ← RCLike.ofReal_add]
    norm_num

private lemma cfc_log_affine_local {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.IsHermitian) (a b : ℝ) :
    cfc Real.log (a • P + b • (1 : Matrix n n 𝕜)) =
      cfc (fun t : ℝ ↦ Real.log (a * t + b)) P := by
  have hP_sa : IsSelfAdjoint P := isHermitian_iff_isSelfAdjoint.mp hP
  have haff : a • P + b • (1 : Matrix n n 𝕜) = cfc (fun t : ℝ ↦ a * t + b) P := by
    have hadd := cfc_add (f := fun t : ℝ ↦ a * t) (g := fun _ : ℝ ↦ b) P
      (P.finite_real_spectrum.continuousOn _) (P.finite_real_spectrum.continuousOn _)
    rw [cfc_const_mul a (fun t : ℝ ↦ t) P, cfc_id' ℝ P hP_sa, cfc_const b P,
      Algebra.algebraMap_eq_smul_one] at hadd
    exact hadd.symm
  rw [haff, ← cfc_comp (g := Real.log) (f := fun t : ℝ ↦ a * t + b) P
    (hg := (P.finite_real_spectrum.image _).continuousOn _)
    (hf := P.finite_real_spectrum.continuousOn _)]
  rfl

private lemma partialTraceRight_sub_local {R m n : Type*} [AddCommGroup R] [Fintype n]
    (Y Z : Matrix (m × n) (m × n) R) :
    Matrix.partialTraceRight (Y - Z) =
      Matrix.partialTraceRight Y - Matrix.partialTraceRight Z := by
  ext i j; simp [Matrix.partialTraceRight_apply, Finset.sum_sub_distrib]

private lemma sum4_swap {α β R : Type*} [AddCommMonoid R] [Fintype α] [Fintype β]
    (f : α → β → α → β → R) :
    (∑ a, ∑ b, ∑ a', ∑ b', f a b a' b') = ∑ a', ∑ b', ∑ a, ∑ b, f a b a' b' := by
  calc (∑ a, ∑ b, ∑ a', ∑ b', f a b a' b')
      = ∑ a, ∑ a', ∑ b, ∑ b', f a b a' b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ b, ∑ b', f a b a' b' := Finset.sum_comm
    _ = ∑ a', ∑ a, ∑ b', ∑ b, f a b a' b' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a', ∑ b', ∑ a, ∑ b, f a b a' b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_star_dotProduct_mulVec_eq_trace {𝕜 A Q : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype A] [Fintype Q] (M : Matrix A A 𝕜) (W : Matrix A Q 𝕜) (T : Matrix Q Q 𝕜) :
    (∑ a : A, star (fun q ↦ (M * W) a q) ⬝ᵥ (T *ᵥ fun q ↦ (M * W) a q)) =
      (Mᴴ * M * (W * Tᵀ * Wᴴ)).trace := by
  let Z : Matrix A Q 𝕜 := M * W
  have hZ : (∑ a : A, star (fun q ↦ Z a q) ⬝ᵥ (T *ᵥ fun q ↦ Z a q)) = (Z * Tᵀ * Zᴴ).trace := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [mul_comm (star (Z a q₁))]
    congr 1
    exact Finset.sum_congr rfl fun q₂ _ ↦ mul_comm _ _
  rw [hZ]
  calc (Z * Tᵀ * Zᴴ).trace
      = ((M * (W * Tᵀ * Wᴴ)) * Mᴴ).trace := by simp only [Z, conjTranspose_mul, Matrix.mul_assoc]
    _ = (Mᴴ * (M * (W * Tᵀ * Wᴴ))).trace := Matrix.trace_mul_comm _ Mᴴ
    _ = (Mᴴ * M * (W * Tᵀ * Wᴴ)).trace := by simp only [Matrix.mul_assoc]

private lemma wbcd_conj_one_kronecker {𝕜 A B C D : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D]
    (W : Matrix ((A × B) × C) D 𝕜) (K : Matrix D D 𝕜) :
    let W_bcd : Matrix A ((B × C) × D) 𝕜 := Matrix.of fun a q ↦ W ((a, q.1.1), q.1.2) q.2
    W_bcd * ((1 : Matrix (B × C) (B × C) 𝕜) ⊗ₖ Kᵀ)ᵀ * W_bcdᴴ =
      Matrix.partialTraceRight (Matrix.partialTraceRight (W * K * Wᴴ)) := by
  intro W_bcd
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.partialTraceRight_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, W_bcd]

private lemma wbcd_conj_kronAssocLeft_one {𝕜 A B C D : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (W : Matrix ((A × B) × C) D 𝕜) (X_B : Matrix B B 𝕜) :
    let W_bcd : Matrix A ((B × C) × D) 𝕜 := Matrix.of fun a q ↦ W ((a, q.1.1), q.1.2) q.2
    W_bcd * (kronAssocLeft X_B (1 : Matrix (C × D) (C × D) 𝕜))ᵀ * W_bcdᴴ =
      Matrix.partialTraceRight (Matrix.partialTraceRight
        ((W * Wᴴ) * (((1 : Matrix A A 𝕜) ⊗ₖ X_B) ⊗ₖ (1 : Matrix C C 𝕜)))) := by
  intro W_bcd
  rw [Matrix.partialTraceRight_mul_kronecker_one]
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kronAssocLeft_apply, kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.partialTraceRight_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    ite_and_zero, sum_ite_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, W_bcd]
  calc (∑ b₁ : B, ∑ c₁ : C, ∑ d₁ : D,
          (∑ b₂ : B, W ((a₁, b₂), c₁) d₁ * X_B b₁ b₂) * star (W ((a₂, b₁), c₁) d₁))
      = ∑ b₁ : B, ∑ c₁ : C, ∑ b₂ : B, ∑ d₁ : D,
          (W ((a₁, b₂), c₁) d₁ * X_B b₁ b₂) * star (W ((a₂, b₁), c₁) d₁) := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ b₁ : B, ∑ b₂ : B, ∑ c₁ : C, ∑ d₁ : D,
          (W ((a₁, b₂), c₁) d₁ * X_B b₁ b₂) * star (W ((a₂, b₁), c₁) d₁) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b₁ : B, ∑ b₂ : B,
          (∑ c₁ : C, ∑ d₁ : D, W ((a₁, b₁), c₁) d₁ * star (W ((a₂, b₂), c₁) d₁)) *
            X_B b₂ b₁ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma wbcd_conj_one_kronAssocLeft {𝕜 A B C D : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype B] [DecidableEq B] [Fintype C] [Fintype D]
    (W : Matrix ((A × B) × C) D 𝕜) (X_CD : Matrix (C × D) (C × D) 𝕜) :
    let W_bcd : Matrix A ((B × C) × D) 𝕜 := Matrix.of fun a q ↦ W ((a, q.1.1), q.1.2) q.2
    let V : Matrix (A × B) (C × D) 𝕜 := Matrix.of fun ab cd ↦ W (ab, cd.1) cd.2
    W_bcd * (kronAssocLeft (1 : Matrix B B 𝕜) X_CD)ᵀ * W_bcdᴴ =
      Matrix.partialTraceRight (V * X_CDᵀ * Vᴴ) := by
  intro W_bcd V
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kronAssocLeft_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.partialTraceRight_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, W_bcd, V]

private lemma wbcd_conj_kronecker_one {𝕜 A B C D : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq D]
    (W : Matrix ((A × B) × C) D 𝕜) (X_BC : Matrix (B × C) (B × C) 𝕜) :
    let W_bcd : Matrix A ((B × C) × D) 𝕜 := Matrix.of fun a q ↦ W ((a, q.1.1), q.1.2) q.2
    W_bcd * (X_BC ⊗ₖ (1 : Matrix D D 𝕜))ᵀ * W_bcdᴴ =
      Matrix.partialTraceRight (Matrix.partialTraceRight
        ((W * Wᴴ) * kronAssocLeft (1 : Matrix A A 𝕜) X_BC)) := by
  intro W_bcd
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kroneckerMap_apply, kronAssocLeft_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.partialTraceRight_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    sum_ite_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W_bcd]
  calc (∑ b₁ : B, ∑ c₁ : C, ∑ d₁ : D,
          (∑ b₂ : B, ∑ c₂ : C, W ((a₁, b₂), c₂) d₁ * X_BC (b₁, c₁) (b₂, c₂)) *
            star (W ((a₂, b₁), c₁) d₁))
      = ∑ b₂ : B, ∑ c₂ : C, ∑ b₁ : B, ∑ c₁ : C, ∑ d₁ : D,
          (W ((a₁, b₂), c₂) d₁ * X_BC (b₁, c₁) (b₂, c₂)) * star (W ((a₂, b₁), c₁) d₁) := by
        rw [← sum4_swap]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b₁ : B, ∑ c₁ : C, ∑ b₂ : B, ∑ c₂ : C,
          (∑ d₁ : D, W ((a₁, b₁), c₁) d₁ * star (W ((a₂, b₂), c₂) d₁)) *
            X_BC (b₂, c₂) (b₁, c₁) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma wbcd_conj_regularized_eq {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    (Fε Gε : ℝ → ℝ) :
    let W := CFC.sqrt ρ
    let ψ : (((A × B) × C) × ((A × B) × C)) → 𝕜 := fun p ↦ W p.1 p.2
    let eCD := (Equiv.prodAssoc (A × B) C ((A × B) × C)).symm
    let τ_CD := Matrix.partialTraceLeft ((vecMulVec ψ (star ψ)).submatrix eCD eCD)
    let W_bcd : Matrix A ((B × C) × ((A × B) × C)) 𝕜 :=
      Matrix.of fun a q ↦ W ((a, q.1.1), q.1.2) q.2
    W_bcd *
        (0 - ((cfc Real.log (marginalBC ρ) ⊗ₖ (1 : Matrix ((A × B) × C) ((A × B) × C) 𝕜)) -
          kronAssocLeft (cfc Real.log (marginalB ρ))
            (1 : Matrix (C × ((A × B) × C)) (C × ((A × B) × C)) 𝕜) +
          kronAssocLeft (1 : Matrix B B 𝕜) (cfc Fε τ_CD) -
          ((1 : Matrix (B × C) (B × C) 𝕜) ⊗ₖ (cfc Gε ρ)ᵀ)))ᵀ *
        W_bcdᴴ =
      Matrix.partialTraceRight (Matrix.partialTraceRight (ρ * ssaRegFactor Fε Gε ρ)) := by
  intro W ψ eCD τ_CD W_bcd
  let D := (A × B) × C
  have hW_herm : W.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ))
  have hWW : W * W = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posDef.posSemidef.nonneg
  have hWW' : W * Wᴴ = ρ := by rw [hW_herm.eq, hWW]
  have hτCD_herm : τ_CD.IsHermitian :=
    ((posSemidef_vecMulVec_self_star ψ).submatrix eCD).partialTraceLeft.isHermitian
  let V : Matrix (A × B) (C × D) 𝕜 := Matrix.of fun ab cd ↦ W (ab, cd.1) cd.2
  have hVV : V * Vᴴ = marginalAB ρ := by
    ext ab ab'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, marginalAB_apply,
      Fintype.sum_prod_type, V]
    exact Finset.sum_congr rfl fun c _ ↦ sum_hermitian_mul_star_eq hW_herm hWW (ab, c) (ab', c)
  have hVTV : Vᴴ * V = τ_CDᵀ := by
    ext cd cd'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.transpose_apply, τ_CD, Matrix.partialTraceLeft_apply, Matrix.submatrix_apply, eCD,
      Equiv.prodAssoc_symm_apply, vecMulVec_apply, Pi.star_apply, ψ, V]
    exact Finset.sum_congr rfl fun ab _ ↦ mul_comm _ _
  have hinter_CD : cfc Fε (marginalAB ρ) * V = V * (cfc Fε τ_CD)ᵀ := by
    have hrel : marginalAB ρ * V = V * τ_CDᵀ := by rw [← hVV, ← hVTV, Matrix.mul_assoc]
    rw [← cfc_transpose_of_isHermitian hτCD_herm Fε]
    exact hρ.marginalAB.isDensityMatrix.isHermitian.cfc_mul_eq_mul_cfc
      (by rw [← hVTV]; exact (posSemidef_conjTranspose_mul_self V).isHermitian) hrel Fε
  have hW_comm_G : W * cfc Gε ρ = cfc Gε ρ * W :=
    (hρ.posDef.isHermitian.cfc_mul_eq_mul_cfc hρ.posDef.isHermitian
      (by rw [← hWW, Matrix.mul_assoc]) Gε).symm
  have hneg_simp :
      ((0 : Matrix ((B × C) × D) ((B × C) × D) 𝕜) -
        ((cfc Real.log (marginalBC ρ) ⊗ₖ (1 : Matrix D D 𝕜)) -
          kronAssocLeft (cfc Real.log (marginalB ρ)) (1 : Matrix (C × D) (C × D) 𝕜) +
          kronAssocLeft (1 : Matrix B B 𝕜) (cfc Fε τ_CD) -
          ((1 : Matrix (B × C) (B × C) 𝕜) ⊗ₖ (cfc Gε ρ)ᵀ))) =
      ((1 : Matrix (B × C) (B × C) 𝕜) ⊗ₖ (cfc Gε ρ)ᵀ) +
        kronAssocLeft (cfc Real.log (marginalB ρ)) (1 : Matrix (C × D) (C × D) 𝕜) -
        kronAssocLeft (1 : Matrix B B 𝕜) (cfc Fε τ_CD) -
        (cfc Real.log (marginalBC ρ) ⊗ₖ (1 : Matrix D D 𝕜)) := by abel
  have ht1 :
      W_bcd * ((1 : Matrix (B × C) (B × C) 𝕜) ⊗ₖ (cfc Gε ρ)ᵀ)ᵀ * W_bcdᴴ =
        Matrix.partialTraceRight (Matrix.partialTraceRight (ρ * cfc Gε ρ)) := by
    have hcomm_ρG : cfc Gε ρ * ρ = ρ * cfc Gε ρ := by
      rw [hρ.posDef.isHermitian.cfc_mul Gε, hρ.posDef.isHermitian.mul_cfc Gε]
      exact cfc_congr fun _ _ ↦ mul_comm _ _
    have hWGW : W * cfc Gε ρ * Wᴴ = ρ * cfc Gε ρ := by
      rw [hW_herm.eq, hW_comm_G, Matrix.mul_assoc, hWW, hcomm_ρG]
    simpa only [hWGW] using wbcd_conj_one_kronecker W (cfc Gε ρ)
  have ht2 :
      W_bcd * (kronAssocLeft (cfc Real.log (marginalB ρ))
          (1 : Matrix (C × D) (C × D) 𝕜))ᵀ * W_bcdᴴ =
        Matrix.partialTraceRight (Matrix.partialTraceRight
          (ρ * (((1 : Matrix A A 𝕜) ⊗ₖ cfc Real.log (marginalB ρ)) ⊗ₖ
            (1 : Matrix C C 𝕜)))) := by
    simpa only [hWW'] using wbcd_conj_kronAssocLeft_one W (cfc Real.log (marginalB ρ))
  have ht3 :
      W_bcd * (kronAssocLeft (1 : Matrix B B 𝕜) (cfc Fε τ_CD))ᵀ * W_bcdᴴ =
        Matrix.partialTraceRight (Matrix.partialTraceRight
          (ρ * (cfc Fε (marginalAB ρ) ⊗ₖ (1 : Matrix C C 𝕜)))) := by
    have hAB_h := hρ.marginalAB.isDensityMatrix.isHermitian
    have hcomm_AB : cfc Fε (marginalAB ρ) * marginalAB ρ =
        marginalAB ρ * cfc Fε (marginalAB ρ) := by
      rw [hAB_h.cfc_mul Fε, hAB_h.mul_cfc Fε]; exact cfc_congr fun _ _ ↦ mul_comm _ _
    have hV_prod : V * (cfc Fε τ_CD)ᵀ * Vᴴ = marginalAB ρ * cfc Fε (marginalAB ρ) := by
      rw [← hinter_CD, Matrix.mul_assoc, hVV, hcomm_AB]
    rw [Matrix.partialTraceRight_mul_kronecker_one, ← marginalAB_def, ← hV_prod]
    exact wbcd_conj_one_kronAssocLeft W (cfc Fε τ_CD)
  have ht4 :
      W_bcd * (cfc Real.log (marginalBC ρ) ⊗ₖ (1 : Matrix D D 𝕜))ᵀ * W_bcdᴴ =
        Matrix.partialTraceRight (Matrix.partialTraceRight
          (ρ * kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log (marginalBC ρ)))) := by
    simpa only [hWW'] using wbcd_conj_kronecker_one W (cfc Real.log (marginalBC ρ))
  rw [hneg_simp]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, ht1, ht2, ht3, ht4, ssaRegFactor,
    partialTraceRight_sub_local, Matrix.partialTraceRight_add]

private lemma isHermitian_transpose_local {𝕜 m : Type*} [RCLike 𝕜]
    {M : Matrix m m 𝕜} (hM : M.IsHermitian) : Mᵀ.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congr_fun₂ hM j i

private lemma isHermitian_operator_extension_ssa {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    (Matrix.partialTraceRight
      (Matrix.partialTraceRight (ρ * ssaRegFactor Real.log Real.log ρ))).IsHermitian := by
  have heq := wbcd_conj_regularized_eq hρ Real.log Real.log
  dsimp only at heq
  rw [← heq]
  let D := (A × B) × C
  let τ_CD : Matrix (C × D) (C × D) 𝕜 := Matrix.partialTraceLeft
    ((vecMulVec (fun p : ((A × B) × C) × D ↦ CFC.sqrt ρ p.1 p.2)
      (star fun p : ((A × B) × C) × D ↦ CFC.sqrt ρ p.1 p.2)).submatrix
        (Equiv.prodAssoc (A × B) C D).symm (Equiv.prodAssoc (A × B) C D).symm)
  have hBC : (cfc Real.log (marginalBC ρ) ⊗ₖ (1 : Matrix D D 𝕜)).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker,
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (marginalBC ρ))).eq,
      isHermitian_one.eq]
  have hB : (kronAssocLeft (cfc Real.log (marginalB ρ))
      (1 : Matrix (C × D) (C × D) 𝕜)).IsHermitian :=
    isHermitian_kronAssocLeft
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (marginalB ρ))) isHermitian_one
  have hCD : (kronAssocLeft (1 : Matrix B B 𝕜) (cfc Real.log τ_CD)).IsHermitian :=
    isHermitian_kronAssocLeft isHermitian_one
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log τ_CD))
  have hD : ((1 : Matrix (B × C) (B × C) 𝕜) ⊗ₖ (cfc Real.log ρ)ᵀ).IsHermitian := by
    have htr := isHermitian_transpose_local
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log ρ))
    rw [IsHermitian, conjTranspose_kronecker, isHermitian_one.eq, htr.eq]
  have hT := isHermitian_transpose_local (isHermitian_zero.sub (((hBC.sub hB).add hCD).sub hD))
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hT.eq, Matrix.mul_assoc]

private lemma tendsto_log_affine (c t : ℝ) :
    Tendsto (fun ε : ℝ ↦ if 0 < t then Real.log ((1 - ε) * t + ε * c) else Real.log t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log t)) := by
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    have hlin : Continuous (fun ε : ℝ ↦ (1 - ε) * t + ε * c) := by fun_prop
    have ht0 : Tendsto (fun ε : ℝ ↦ (1 - ε) * t + ε * c) (𝓝 0) (𝓝 t) := by
      simpa using hlin.tendsto 0
    exact ((Real.continuousAt_log ht.ne').tendsto.comp ht0).mono_left nhdsWithin_le_nhds
  · simp only [ht, ↓reduceIte]; exact tendsto_const_nhds

private lemma continuous_partialTraceRight_local {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] :
    Continuous (Matrix.partialTraceRight : Matrix (m × n) (m × n) 𝕜 → Matrix m m 𝕜) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.partialTraceRight_apply]; fun_prop

end Helpers

/-! ### Operator Extension of Strong Subadditivity -/

section OperatorExtensionSSA

/-- Real-trace nonnegativity for the operator extension of strong subadditivity tested against
`Mᴴ * M`: for any strictly positive definite tripartite density matrix `ρ` on `(A × B) × C` over an
`RCLike` scalar field `𝕜` and any operator `M : Matrix A A 𝕜` on subsystem `A`,
$$\mathrm{Re}\,\mathrm{Tr}_A\!\left(M_A^\dagger M_A\,\mathrm{Tr}_{BC}\!\left(\rho_{ABC}
(\log \rho_{ABC} + \log \rho_B - \log \rho_{AB} - \log \rho_{BC})\right)\right) \geq 0.$$ -/
theorem re_trace_mul_operator_extension_ssa_nonneg {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    (M : Matrix A A 𝕜) :
    0 ≤ RCLike.re ((Mᴴ * M * Matrix.partialTraceRight (Matrix.partialTraceRight
      (ρ * (cfc Real.log ρ +
        ((1 : Matrix A A 𝕜) ⊗ₖ cfc Real.log (marginalB ρ)) ⊗ₖ (1 : Matrix C C 𝕜) -
        (cfc Real.log (marginalAB ρ) ⊗ₖ (1 : Matrix C C 𝕜)) -
        kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log (marginalBC ρ)))))).trace) := by
  let D := (A × B) × C
  have hneD : Nonempty D := hρ.nonempty
  have : Nonempty C := ⟨hneD.some.2⟩
  set W : Matrix ((A × B) × C) D 𝕜 := CFC.sqrt ρ
  have hW_herm : W.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ))
  have hWW : W * W = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posDef.posSemidef.nonneg
  let ψ : (((A × B) × C) × D) → 𝕜 := fun p ↦ W p.1 p.2
  set τ : Matrix (((A × B) × C) × D) (((A × B) × C) × D) 𝕜 := vecMulVec ψ (star ψ)
  let eCD : ((A × B) × (C × D)) ≃ (((A × B) × C) × D) := (Equiv.prodAssoc (A × B) C D).symm
  set τ_CD : Matrix (C × D) (C × D) 𝕜 := Matrix.partialTraceLeft (τ.submatrix eCD eCD)
  set τ_D : Matrix D D 𝕜 := Matrix.partialTraceLeft τ
  have hτ_dm : τ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_self_star ψ, ?_⟩
    rw [← Matrix.trace_partialTraceRight (m := (A × B) × C) (n := D)]
    have hR : τ.partialTraceRight = ρ := by
      ext x y; simp only [τ, Matrix.partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, ψ]
      exact sum_hermitian_mul_star_eq hW_herm hWW x y
    rw [hR, hρ.trace]
  have hτCD_dm : τ_CD.IsDensityMatrix :=
    isDensityMatrix_partialTraceLeft ((Matrix.isDensityMatrix_submatrix_equiv eCD).mpr hτ_dm)
  have hτD_eq : τ_D = ρᵀ := by
    ext d d'
    simp only [τ_D, τ, Matrix.partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply,
      Matrix.transpose_apply, ψ]
    calc ∑ x : (A × B) × C, W x d * star (W x d')
        = ∑ x : (A × B) × C, W d' x * W x d := Finset.sum_congr rfl fun x _ ↦ by
          have hxd' : star (W x d') = W d' x := by
            simpa [Matrix.conjTranspose_apply] using congr_fun₂ hW_herm d' x
          rw [hxd', mul_comm]
      _ = (W * W) d' d := by rw [Matrix.mul_apply]
      _ = ρ d' d := by rw [hWW]
  have hτD_herm : τ_D.IsHermitian :=
    hτD_eq ▸ isHermitian_transpose_local hρ.posDef.isHermitian
  set cCD : ℝ := (Fintype.card (C × D) : ℝ)⁻¹
  set cD : ℝ := (Fintype.card D : ℝ)⁻¹
  let σ_reg : ℝ → Matrix (C × D) (C × D) 𝕜 :=
    fun ε ↦ (1 - ε) • τ_CD + ε • (cCD • (1 : Matrix (C × D) (C × D) 𝕜))
  have hσ_ptL : ∀ ε : ℝ,
      Matrix.partialTraceLeft (σ_reg ε) = (1 - ε) • τ_D + (ε * cD) • (1 : Matrix D D 𝕜) := by
    intro ε
    have hpt1 : Matrix.partialTraceLeft τ_CD = τ_D := by
      ext d d'
      simp only [τ_CD, τ_D, Matrix.partialTraceLeft_apply, Matrix.submatrix_apply, eCD,
        Equiv.prodAssoc_symm_apply]
      rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    have hpt2 : Matrix.partialTraceLeft (cCD • (1 : Matrix (C × D) (C × D) 𝕜)) =
        cD • (1 : Matrix D D 𝕜) := by
      rw [Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_one]
      ext d d'
      by_cases hd : d = d'
      · subst hd
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, cCD, cD, Fintype.card_prod,
          Nat.cast_mul, RCLike.real_smul_eq_coe_mul, smul_eq_mul, mul_one]
        have hC_ne : (Fintype.card C : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        push_cast; field_simp [hC_ne]
      · simp [hd]
    dsimp only [σ_reg]
    rw [Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_smul,
      hpt1, hpt2, smul_smul]
  let F_aff : ℝ → ℝ → ℝ := fun ε t ↦ Real.log ((1 - ε) * t + ε * cCD)
  let G_aff : ℝ → ℝ → ℝ := fun ε t ↦ Real.log ((1 - ε) * t + ε * cD)
  let evalTrace : Matrix ((A × B) × C) ((A × B) × C) 𝕜 → ℝ := fun Z ↦
    RCLike.re ((Mᴴ * M * Matrix.partialTraceRight (Matrix.partialTraceRight (ρ * Z))).trace)
  have hε_ineq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ evalTrace (ssaRegFactor (F_aff ε) (G_aff ε) ρ) := by
    intro ε hε
    have hlog_σ : cfc Real.log (σ_reg ε) = cfc (F_aff ε) τ_CD := by
      dsimp only [σ_reg, F_aff]; rw [smul_smul]
      exact cfc_log_affine_local hτCD_dm.isHermitian (1 - ε) (ε * cCD)
    have hlog_σD : cfc Real.log (Matrix.partialTraceLeft (σ_reg ε)) = (cfc (G_aff ε) ρ)ᵀ := by
      rw [hσ_ptL ε, cfc_log_affine_local hτD_herm (1 - ε) (ε * cD), hτD_eq,
        cfc_transpose_of_isHermitian hρ.posDef.isHermitian (G_aff ε)]
    have hwm_two := operator_weak_monotonicity_two_state hρ.marginalBC
      (isStrictDensityMatrix_convex_local hτCD_dm hε)
    rw [partialTraceRight_marginalBC ρ, hlog_σ, hlog_σD] at hwm_two
    have hpsd_neg := Matrix.le_iff.mp hwm_two
    let W_bcd : Matrix A ((B × C) × D) 𝕜 := Matrix.of fun a q ↦ W ((a, q.1.1), q.1.2) q.2
    let φ : A → ((B × C) × D) → 𝕜 := fun a q ↦ (M * W_bcd) a q
    have hsum_nonneg : 0 ≤ ∑ a : A, RCLike.re (star (φ a) ⬝ᵥ ((0 - _) *ᵥ φ a)) :=
      Finset.sum_nonneg fun a _ ↦ hpsd_neg.re_dotProduct_nonneg (φ a)
    rw [← map_sum, sum_star_dotProduct_mulVec_eq_trace M W_bcd,
      wbcd_conj_regularized_eq hρ (F_aff ε) (G_aff ε)] at hsum_nonneg
    exact hsum_nonneg
  let G : ℝ → ℝ → ℝ := fun ε t ↦ if 0 < t then G_aff ε t else Real.log t
  let F : ℝ → ℝ → ℝ := fun ε t ↦ if 0 < t then F_aff ε t else Real.log t
  have hG_mat := TauCeti.tendsto_matrix_cfc_fun (tendsto_log_affine cD) ρ
  have hF_mat := TauCeti.tendsto_matrix_cfc_fun (tendsto_log_affine cCD) (marginalAB ρ)
  have hcont_eval : Continuous evalTrace := by
    refine RCLike.continuous_re.comp (Continuous.matrix_trace ?_)
    exact continuous_const.mul (continuous_partialTraceRight_local.comp
      (continuous_partialTraceRight_local.comp (continuous_const.mul continuous_id)))
  have hcont_kronC : Continuous
      (fun X : Matrix (A × B) (A × B) 𝕜 ↦ X ⊗ₖ (1 : Matrix C C 𝕜)) := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_; simp only [kroneckerMap_apply]; fun_prop
  have htend_Y : Tendsto (fun ε ↦ ssaRegFactor (F ε) (G ε) ρ) (𝓝[>] (0 : ℝ))
      (𝓝 (ssaRegFactor Real.log Real.log ρ)) :=
    (((hG_mat.add tendsto_const_nhds).sub (hcont_kronC.tendsto _ |>.comp hF_mat)).sub
      tendsto_const_nhds)
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      evalTrace (ssaRegFactor (F ε) (G ε) ρ) = evalTrace (ssaRegFactor (F_aff ε) (G_aff ε) ρ) ∧
        0 ≤ evalTrace (ssaRegFactor (F_aff ε) (G_aff ε) ρ) := by
    refine eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ⟨?_, hε_ineq ε hε⟩
    congr 1; dsimp only [ssaRegFactor]
    have hG_eq : cfc (G ε) ρ = cfc (G_aff ε) ρ := cfc_congr fun t ht ↦ by
      simp [G, (isStrictlyPositive_iff_posDef.2 hρ.posDef).spectrum_pos ht]
    have hF_eq : cfc (F ε) (marginalAB ρ) = cfc (F_aff ε) (marginalAB ρ) := cfc_congr fun t ht ↦ by
      simp [F, (isStrictlyPositive_iff_posDef.2 hρ.marginalAB.posDef).spectrum_pos ht]
    rw [hG_eq, hF_eq]
  change 0 ≤ evalTrace (ssaRegFactor Real.log Real.log ρ)
  refine ge_of_tendsto (hcont_eval.tendsto _ |>.comp htend_Y) (hev_eq.mono fun ε h ↦ ?_)
  dsimp only [Function.comp_apply]; linarith [h.1, h.2]

/-- Operator extension of strong subadditivity: for every strictly positive definite tripartite
density matrix `ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜` over an `RCLike` scalar field `𝕜`,
$$\mathrm{Tr}_{BC}\!\left(\rho_{ABC}(\log \rho_{ABC} + \log \rho_B - \log \rho_{AB} -
\log \rho_{BC})\right) \geq 0$$
in the Loewner order on `Matrix A A 𝕜`. -/
theorem operator_extension_ssa {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    0 ≤ Matrix.partialTraceRight (Matrix.partialTraceRight
      (ρ * (cfc Real.log ρ +
        ((1 : Matrix A A 𝕜) ⊗ₖ cfc Real.log (marginalB ρ)) ⊗ₖ (1 : Matrix C C 𝕜) -
        (cfc Real.log (marginalAB ρ) ⊗ₖ (1 : Matrix C C 𝕜)) -
        kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log (marginalBC ρ))))) := by
  set S : Matrix A A 𝕜 :=
    Matrix.partialTraceRight (Matrix.partialTraceRight (ρ * ssaRegFactor Real.log Real.log ρ))
  have hS_herm : S.IsHermitian := isHermitian_operator_extension_ssa hρ
  change 0 ≤ S
  rw [Matrix.le_iff, sub_zero]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun v ↦ ?_
  rcases isEmpty_or_nonempty A with hA | hne
  · have hv : star v ⬝ᵥ S *ᵥ v = 0 := by simp [dotProduct]
    rw [hv]
  · let a₀ : A := hne.some
    let M : Matrix A A 𝕜 := Matrix.of fun i j ↦ if i = a₀ then star (v j) else 0
    have hMM_mat : Mᴴ * M = Matrix.of fun j k ↦ v j * star (v k) := by
      ext j k; simp [M, Matrix.mul_apply]
    have htr_eq : (Mᴴ * M * S).trace = star v ⬝ᵥ S *ᵥ v := by
      rw [hMM_mat]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hre : 0 ≤ RCLike.re (star v ⬝ᵥ S *ᵥ v) := by
      rw [← htr_eq]; exact re_trace_mul_operator_extension_ssa_nonneg hρ M
    have hstar_self : star (star v ⬝ᵥ S *ᵥ v) = star v ⬝ᵥ S *ᵥ v := by
      calc star (star v ⬝ᵥ S *ᵥ v)
          = star (S *ᵥ v) ⬝ᵥ v := by rw [star_dotProduct, star_star]
        _ = star v ⬝ᵥ S *ᵥ v := by rw [Matrix.star_mulVec, hS_herm.eq, Matrix.dotProduct_mulVec]
    have him : RCLike.im (star v ⬝ᵥ S *ᵥ v) = 0 := by
      have him_eq := congrArg RCLike.im hstar_self
      rw [← starRingEnd_apply, RCLike.conj_im] at him_eq
      linarith
    exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

/-- Scalar-order trace nonnegativity for the operator extension of strong subadditivity tested
against `Mᴴ * M`: for any strictly positive definite tripartite density matrix `ρ` on `(A × B) × C`
over an `RCLike` scalar field `𝕜` and any operator `M : Matrix A A 𝕜`, the trace
$$\mathrm{Tr}_A\!\left(M_A^\dagger M_A\,\mathrm{Tr}_{BC}\!\left(\rho_{ABC}
(\log \rho_{ABC} + \log \rho_B - \log \rho_{AB} - \log \rho_{BC})\right)\right)$$
is nonnegative in `𝕜` under `ComplexOrder` (in particular, real and nonnegative). -/
theorem trace_mul_operator_extension_ssa_nonneg {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    (M : Matrix A A 𝕜) :
    0 ≤ (Mᴴ * M * Matrix.partialTraceRight (Matrix.partialTraceRight
      (ρ * (cfc Real.log ρ +
        ((1 : Matrix A A 𝕜) ⊗ₖ cfc Real.log (marginalB ρ)) ⊗ₖ (1 : Matrix C C 𝕜) -
        (cfc Real.log (marginalAB ρ) ⊗ₖ (1 : Matrix C C 𝕜)) -
        kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log (marginalBC ρ)))))).trace := by
  set S : Matrix A A 𝕜 :=
    Matrix.partialTraceRight (Matrix.partialTraceRight (ρ * ssaRegFactor Real.log Real.log ρ))
  have hS : S.PosSemidef := by
    have hle := Matrix.le_iff.mp (operator_extension_ssa hρ)
    rwa [sub_zero] at hle
  have hconj : (M * S * Mᴴ).PosSemidef := by simpa using hS.conjTranspose_mul_mul_same Mᴴ
  have hnn := hconj.trace_nonneg
  change 0 ≤ (Mᴴ * M * S).trace
  rwa [Matrix.trace_mul_comm (M * S) Mᴴ, ← Matrix.mul_assoc] at hnn

end OperatorExtensionSSA

/-! ### Rank-Deficiency of Unperturbed Purification Marginals -/

section RankDeficiency

private lemma card_le_of_mul_conjTranspose_posDef {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] {M : Matrix m n 𝕜} (hpd : (M * Mᴴ).PosDef) :
    Fintype.card m ≤ Fintype.card n := by
  classical
  have hsurj : Function.Surjective (Matrix.mulVecLin M) := fun v ↦ by
    refine ⟨Matrix.mulVecLin (Mᴴ * (M * Mᴴ)⁻¹) v, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
      Matrix.mulVecLin_one, LinearMap.id_apply]
  have hfin := LinearMap.finrank_range_le (Matrix.mulVecLin M)
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hfin

/-- Rank-deficiency of unperturbed purification `CD`-marginals: for any strictly positive definite
tripartite density matrix `ρ` on `(A × B) × C` over an `RCLike` scalar field `𝕜` with
`2 ≤ Fintype.card C`, any finite purifying index type `D`, and any vector
`ψ : ((A × B) × C) × D → 𝕜` satisfying `(vecMulVec ψ (star ψ)).partialTraceRight = ρ`, the
`CD`-marginal of `vecMulVec ψ (star ψ)` is not positive definite (`¬ PosDef`). -/
theorem purification_marginalCD_not_posDef {𝕜 A B C D : Type*} [RCLike 𝕜]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    (hC : 2 ≤ Fintype.card C)
    {ψ : ((A × B) × C) × D → 𝕜} (hψ : (vecMulVec ψ (star ψ)).partialTraceRight = ρ) :
    ¬ (Matrix.partialTraceLeft
        ((vecMulVec ψ (star ψ)).submatrix
          (Equiv.prodAssoc (A × B) C D).symm (Equiv.prodAssoc (A × B) C D).symm)).PosDef := by
  intro hCD_pd
  have hAB_pos : 0 < Fintype.card (A × B) := Fintype.card_pos_iff.mpr ⟨hρ.nonempty.some.1⟩
  let W : Matrix ((A × B) × C) D 𝕜 := Matrix.of fun x d ↦ ψ (x, d)
  have hWW : W * Wᴴ = ρ := by
    rw [← hψ]; ext x y; simp [W, Matrix.partialTraceRight_apply, Matrix.mul_apply, vecMulVec_apply]
  have hcard_D : Fintype.card ((A × B) × C) ≤ Fintype.card D :=
    card_le_of_mul_conjTranspose_posDef (hWW.symm ▸ hρ.posDef)
  let U : Matrix (C × D) (A × B) 𝕜 := Matrix.of fun cd ab ↦ ψ ((ab, cd.1), cd.2)
  have hUU : U * Uᴴ = Matrix.partialTraceLeft
      ((vecMulVec ψ (star ψ)).submatrix
        (Equiv.prodAssoc (A × B) C D).symm (Equiv.prodAssoc (A × B) C D).symm) := by
    ext cd cd'; simp [U, Matrix.partialTraceLeft_apply, Matrix.mul_apply, vecMulVec_apply]
  have hcard_CD : Fintype.card (C × D) ≤ Fintype.card (A × B) :=
    card_le_of_mul_conjTranspose_posDef (hUU.symm ▸ hCD_pd)
  rw [Fintype.card_prod] at hcard_D hcard_CD
  nlinarith

/-- Concrete three-qubit rank-deficiency witness on `Fin 2`: the maximally mixed three-qubit state
`ρ₀ = (card ((Fin 2 × Fin 2) × Fin 2))⁻¹ • 1` over `ℂ` is a strictly positive definite density
matrix, and for every finite purifying index type `D` and purification vector
`ψ : (((Fin 2 × Fin 2) × Fin 2) × D) → ℂ` with `(vecMulVec ψ (star ψ)).partialTraceRight = ρ₀`,
the resulting `CD`-marginal fails to be positive definite. -/
theorem purification_marginalCD_not_posDef_fin_two.{u} :
    let ρ₀ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      (Fintype.card ((Fin 2 × Fin 2) × Fin 2) : ℝ)⁻¹ • 1
    IsStrictDensityMatrix ρ₀ ∧
      ∀ (D : Type u) [Fintype D] (ψ : (((Fin 2 × Fin 2) × Fin 2) × D) → ℂ),
        (vecMulVec ψ (star ψ)).partialTraceRight = ρ₀ →
        ¬ (Matrix.partialTraceLeft
            ((vecMulVec ψ (star ψ)).submatrix
              (Equiv.prodAssoc (Fin 2 × Fin 2) (Fin 2) D).symm
              (Equiv.prodAssoc (Fin 2 × Fin 2) (Fin 2) D).symm)).PosDef := by
  intro ρ₀
  have hρ₀ : IsStrictDensityMatrix ρ₀ := isStrictDensityMatrix_inv_card_smul_one
  refine ⟨hρ₀, ?_⟩
  intro D instD ψ hψ
  exact purification_marginalCD_not_posDef hρ₀ (by simp) hψ

/-- Explicit inhabited canonical purification on three qubits (`Fin 2`): the maximally mixed
three-qubit state `ρ₀` admits a concrete canonical purification vector `ψ` on
`D = (Fin 2 × Fin 2) × Fin 2` satisfying `(vecMulVec ψ (star ψ)).partialTraceRight = ρ₀` whose
`CD`-marginal is not positive definite. -/
theorem exists_purification_fin_two_marginalCD_not_posDef :
    let e := (Equiv.prodAssoc (Fin 2 × Fin 2) (Fin 2) ((Fin 2 × Fin 2) × Fin 2)).symm
    let ρ₀ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      (Fintype.card ((Fin 2 × Fin 2) × Fin 2) : ℝ)⁻¹ • 1
    ∃ ψ : (((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)) → ℂ,
      IsStrictDensityMatrix ρ₀ ∧
        (vecMulVec ψ (star ψ)).partialTraceRight = ρ₀ ∧
        ¬ (Matrix.partialTraceLeft ((vecMulVec ψ (star ψ)).submatrix e e)).PosDef := by
  intro e ρ₀
  have hmain := purification_marginalCD_not_posDef_fin_two.{0}
  dsimp only at hmain
  let ψ : (((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)) → ℂ :=
    fun p ↦ CFC.sqrt ρ₀ p.1 p.2
  have hψ : (vecMulVec ψ (star ψ)).partialTraceRight = ρ₀ := by
    have hsum := sum_hermitian_mul_star_eq
      (isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ₀)))
      (CFC.sqrt_mul_sqrt_self ρ₀ hmain.1.posDef.posSemidef.nonneg)
    ext x y
    simp only [Matrix.partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, ψ]
    exact hsum x y
  exact ⟨ψ, hmain.1, hψ, hmain.2 ((Fin 2 × Fin 2) × Fin 2) ψ hψ⟩

end RankDeficiency

end Papers.arxiv_2211_13372
