module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Choi matrices revisited",
   arXiv:2206.09324 (v1), https://arxiv.org/abs/2206.09324, DOI:
   https://doi.org/10.1063/5.0107646. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09324.TensorBridges

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Schmidt Rank, Positive Rank-One Operators, and Bipartite Ket-Bra Characterizations

Linearity and rank theory for bipartite ket-bra operators $|\Psi\rangle\langle\Phi|$, positive
rank-one spectral decompositions in $M_n(M_n(\mathbb{C}))$, Schmidt-rank (`TensorProduct.tmulRank`)
identities for bipartite state vectors $|\tilde{s}\rangle$ and basis expansions, and the equivalence
of nonsingular conjugation Choi matrices $C_{\mathrm{Ad}_s}$ with positive rank-one matrices of full
Schmidt rank and bipartite basis ket-bra sums.

## Main declarations

- `Papers.«arxiv-2206.09324».bipartiteKetBra_add_left`,
  `Papers.«arxiv-2206.09324».bipartiteKetBra_smul_left`,
  `Papers.«arxiv-2206.09324».bipartiteKetBra_smul_right`,
  `Papers.«arxiv-2206.09324».bipartiteKetBra_sum_tmul_self`: sesquilinearity and tensor-sum
  identities for `bipartiteKetBra`.
- `Papers.«arxiv-2206.09324».finrank_range_bipartiteEnd_eq_rank`,
  `Papers.«arxiv-2206.09324».range_bipartiteEnd_bipartiteKetBra_self`,
  `Papers.«arxiv-2206.09324».rank_bipartiteKetBra_self_eq_one_of_ne_zero`,
  `Papers.«arxiv-2206.09324».exists_bipartiteKetBra_of_nonneg_of_rank_eq_one`: range and rank of
  `bipartiteEnd` and positive rank-one ket-bra factorization.
- `Papers.«arxiv-2206.09324».tmulRank_smul_of_ne_zero`,
  `Papers.«arxiv-2206.09324».tmulRank_tildeVec_eq_rank`,
  `Papers.«arxiv-2206.09324».tmulRank_tildeVec_eq_card_iff_isUnit`,
  `Papers.«arxiv-2206.09324».existsUnique_tmul_expansion_of_basis`,
  `Papers.«arxiv-2206.09324».tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent`: Schmidt-rank
  characterizations for $|\tilde{s}\rangle$ and basis tensor expansions.
- `Papers.«arxiv-2206.09324».choiMatrix_adMap_schmidt_tfae`,
  `Papers.«arxiv-2206.09324».exists_isUnit_choiMatrix_adMap_iff_exists_basis_ketBra`: equivalence
  between nonsingular conjugation Choi matrices, positive rank-one full-Schmidt-rank operators, and
  bipartite basis ket-bra decompositions.

## Source correspondence

Cites `main.tex`:
- `\label{k}`, `\label{kkk}` (lines 162–177, 250–258, 284–290):
  `bipartiteKetBra_sum_tmul_self`, `finrank_range_bipartiteEnd_eq_rank`,
  `range_bipartiteEnd_bipartiteKetBra_self`, `rank_bipartiteKetBra_self_eq_one_of_ne_zero`,
  `exists_bipartiteKetBra_of_nonneg_of_rank_eq_one`, `tmulRank_smul_of_ne_zero`,
  `tmulRank_tildeVec_eq_rank`, `tmulRank_tildeVec_eq_card_iff_isUnit`,
  `existsUnique_tmul_expansion_of_basis`, `tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent`,
  `choiMatrix_adMap_schmidt_tfae`, `exists_isUnit_choiMatrix_adMap_iff_exists_basis_ketBra`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct
open CStarMatrix

namespace Papers.arxiv_2206_09324

/-! ### 1. Linearity and rank API for `bipartiteKetBra` and `bipartiteEnd` -/

section BipartiteKetBraRank
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left additivity of `bipartiteKetBra`. -/
@[simp, grind =] theorem bipartiteKetBra_add_left (Ψ₁ Ψ₂ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra (Ψ₁ + Ψ₂) Φ = bipartiteKetBra Ψ₁ Φ + bipartiteKetBra Ψ₂ Φ := by
  ext i j k l; simp [bipartiteKetBra_apply, add_mul]

/-- Right additivity of `bipartiteKetBra`. -/
@[simp, grind =] theorem bipartiteKetBra_add_right (Ψ Φ₁ Φ₂ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra Ψ (Φ₁ + Φ₂) = bipartiteKetBra Ψ Φ₁ + bipartiteKetBra Ψ Φ₂ := by
  ext i j k l; simp [bipartiteKetBra_apply, mul_add]

/-- Complex linearity of `bipartiteKetBra` in its first argument. -/
@[simp, grind =] theorem bipartiteKetBra_smul_left (c : ℂ) (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra (c • Ψ) Φ = c • bipartiteKetBra Ψ Φ := by
  ext i j k l; simp [bipartiteKetBra_apply, mul_assoc]

/-- Conjugate-linearity of `bipartiteKetBra` in its second argument. -/
@[simp, grind =] theorem bipartiteKetBra_smul_right (c : ℂ) (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra Ψ (c • Φ) = star c • bipartiteKetBra Ψ Φ := by
  ext i j k l; simp [bipartiteKetBra_apply, mul_left_comm]

/-- Vanishing of `bipartiteKetBra` when its first argument is zero. -/
@[simp, grind =] theorem bipartiteKetBra_zero_left (Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra (0 : (n → ℂ) ⊗[ℂ] (n → ℂ)) Φ = 0 := by
  ext i j k l; simp [bipartiteKetBra_apply]

/-- Vanishing of `bipartiteKetBra` when its second argument is zero. -/
@[simp, grind =] theorem bipartiteKetBra_zero_right (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra Ψ (0 : (n → ℂ) ⊗[ℂ] (n → ℂ)) = 0 := by
  ext i j k l; simp [bipartiteKetBra_apply]

/-- Finite-sum linearity of `bipartiteKetBra` in its first argument. -/
@[simp, grind =] theorem bipartiteKetBra_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → (n → ℂ) ⊗[ℂ] (n → ℂ)) (Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra (∑ i ∈ s, f i) Φ = ∑ i ∈ s, bipartiteKetBra (f i) Φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bipartiteKetBra_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum additivity of `bipartiteKetBra` in its second argument. -/
@[simp, grind =] theorem bipartiteKetBra_sum_right {ι : Type*} (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ))
    (s : Finset ι) (g : ι → (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra Ψ (∑ j ∈ s, g j) = ∑ j ∈ s, bipartiteKetBra Ψ (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bipartiteKetBra_add_right, ih, Finset.sum_insert ha]

/-- Expansion of $|\sum_i \xi_i \otimes \eta_i\rangle\langle\sum_j \xi_j \otimes \eta_j|$ as a
double sum of elementary block tensor products $|\xi_i\rangle\langle\xi_j| \otimes
|\eta_i\rangle\langle\eta_j|$. -/
theorem bipartiteKetBra_sum_tmul_self {ι : Type*} [Fintype ι] (ξ η : ι → (n → ℂ)) :
    bipartiteKetBra (∑ i : ι, ξ i ⊗ₜ[ℂ] η i) (∑ j : ι, ξ j ⊗ₜ[ℂ] η j) =
      ∑ i : ι, ∑ j : ι, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) := by
  rw [bipartiteKetBra_sum_left]
  simp [bipartiteKetBra_sum_right, bipartiteKetBra_tmul_tmul]

/-- The $\mathbb{C}$-dimension of the range of `bipartiteEnd S` equals the matrix rank of the
block-flattened matrix associated to $S$. -/
theorem finrank_range_bipartiteEnd_eq_rank (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    Module.finrank ℂ (LinearMap.range (bipartiteEnd S)) =
      (ofMatrix.symm (blockNonUnitalStarAlgEquiv S)).rank := by
  rw [bipartiteEnd_def, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (bipartiteCoordEquiv n)),
    LinearEquiv.finrank_map_eq]
  rfl

/-- The range of `bipartiteEnd` on the symmetric rank-one operator $|\Psi\rangle\langle\Psi|$ is
the $\mathbb{C}$-span of $\Psi$. -/
theorem range_bipartiteEnd_bipartiteKetBra_self (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    LinearMap.range (bipartiteEnd (bipartiteKetBra Ψ Ψ)) = Submodule.span ℂ {Ψ} := by
  apply le_antisymm
  · rintro _ ⟨Ω, rfl⟩
    rw [bipartiteEnd_bipartiteKetBra]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Ψ)
  · rw [Submodule.span_singleton_le_iff_mem]
    by_cases hΨ : Ψ = 0
    · subst hΨ; exact zero_mem _
    · let w : n × n → ℂ := bipartiteCoordEquiv n Ψ
      have hw : w ≠ 0 := fun h ↦ hΨ ((bipartiteCoordEquiv n).map_eq_zero_iff.mp h)
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hw
      let c : ℂ := ∑ p : n × n, star (w p) * w p
      have hc : c ≠ 0 := by
        have hcr : c = ((∑ p : n × n, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
          simp only [c, Complex.ofReal_sum, Complex.ofReal_pow]
          exact Finset.sum_congr rfl fun p _ ↦ Complex.conj_mul' (w p)
        have hpos : 0 < ∑ p : n × n, ‖w p‖ ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp₀))
            (Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖w p‖) (Finset.mem_univ p₀))
        rw [hcr]
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      refine ⟨c⁻¹ • Ψ, ?_⟩
      rw [map_smul, bipartiteEnd_bipartiteKetBra, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- For every nonzero $\Psi \in \mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$, the flattened
matrix of $|\Psi\rangle\langle\Psi|$ has rank $1$. -/
theorem rank_bipartiteKetBra_self_eq_one_of_ne_zero {Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)} (hΨ : Ψ ≠ 0) :
    (ofMatrix.symm (blockNonUnitalStarAlgEquiv (bipartiteKetBra Ψ Ψ))).rank = 1 := by
  rw [← finrank_range_bipartiteEnd_eq_rank, range_bipartiteEnd_bipartiteKetBra_self,
    finrank_span_singleton hΨ]

/-! ### 2. Spectral decomposition of positive rank-one bipartite matrices -/

/-- Every positive bipartite block matrix $S \in M_n(M_n(\mathbb{C}))$ of flattened matrix rank $1$
has the form $S = |\Psi\rangle\langle\Psi|$ for a nonzero vector $\Psi$ in the range of
`bipartiteEnd S`. -/
theorem exists_bipartiteKetBra_of_nonneg_of_rank_eq_one
    {S : CStarMatrix n n (CStarMatrix n n ℂ)} (hpos : 0 ≤ S)
    (hrank : (ofMatrix.symm (blockNonUnitalStarAlgEquiv S)).rank = 1) :
    ∃ Ψ ∈ LinearMap.range (bipartiteEnd S), Ψ ≠ 0 ∧ S = bipartiteKetBra Ψ Ψ := by
  let A : CStarMatrix (n × n) (n × n) ℂ := blockNonUnitalStarAlgEquiv S
  have hA_pos : 0 ≤ A := (blockNonUnitalStarAlgEquiv_nonneg_iff S).mpr hpos
  have hA_sa : IsSelfAdjoint A := .of_nonneg hA_pos
  have hfinrank : Module.finrank ℂ (LinearMap.range (ofMatrix.symm A).mulVecLin) = 1 := hrank
  obtain ⟨⟨w, _⟩, hw_ne', hw_span⟩ := (finrank_eq_one_iff' (K := ℂ)).mp hfinrank
  have hw_ne : w ≠ 0 := fun h ↦ hw_ne' (Subtype.ext h)
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hw_ne
  have hcol : ∀ q : n × n, ∃ c : ℂ, ∀ p : n × n, A p q = c * w p := fun q ↦ by
    obtain ⟨c, hc⟩ := hw_span ⟨(ofMatrix.symm A).mulVecLin (Pi.single q 1), ⟨Pi.single q 1, rfl⟩⟩
    refine ⟨c, fun p ↦ ?_⟩
    have hp := congrFun (congrArg Subtype.val hc) p
    simpa [Matrix.mulVec_single] using hp.symm
  choose c hc using hcol
  have hsa_entry : ∀ p q : n × n, star (c p) * star (w q) = c q * w p := fun p q ↦ by
    have h1 : star (A q p) = A p q := by
      simpa [star_apply] using congrArg (fun M ↦ M p q) hA_sa.star_eq
    rw [hc p q, hc q p, star_mul, mul_comm] at h1
    exact h1
  let α : ℂ := star (c p₀) / w p₀
  have hc_eq : ∀ q : n × n, c q = α * star (w q) := fun q ↦ by
    have h := hsa_entry p₀ q
    calc c q = c q * w p₀ / w p₀ := (mul_div_cancel_right₀ (c q) hp₀).symm
      _ = star (c p₀) * star (w q) / w p₀ := by rw [← h]
      _ = α * star (w q) := by rw [div_mul_eq_mul_div, mul_div_right_comm]
  have hA_eq : A = α • ketBra w w := by
    ext p q
    rw [hc q p, hc_eq q, CStarMatrix.smul_apply, ketBra_apply, smul_eq_mul]
    ring
  have hα_ne : α ≠ 0 := by
    intro hα
    have hA0 : A = 0 := by rw [hA_eq, hα, zero_smul]
    have hr0 : (ofMatrix.symm A).rank = 0 := by
      rw [hA0]
      exact Matrix.rank_zero
    exact one_ne_zero (hrank.symm.trans hr0)
  let r : ℝ := ∑ p : n × n, ‖w p‖ ^ 2
  have hr_pos : 0 < r :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp₀))
      (Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖w p‖) (Finset.mem_univ p₀))
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hquad : 0 ≤ α * ((r ^ 2 : ℝ) : ℂ) := by
    have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hA_pos w
    have hsum : (∑ p : n × n, ∑ q : n × n, star (w p) * A p q * w q) = α * ((r ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((r : ℝ) : ℂ) = ∑ p : n × n, star (w p) * w p := by
        simp only [r, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun p _ ↦ (Complex.conj_mul' (w p)).symm
      rw [Complex.ofReal_pow, hnorm, sq]
      simp only [hA_eq, CStarMatrix.smul_apply, ketBra_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rwa [hsum] at hq
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hquad
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
  have hα_im : α.im = 0 := (mul_eq_zero.mp him.symm).resolve_right hr2_pos.ne'
  have hα_re_nonneg : 0 ≤ α.re := nonneg_of_mul_nonneg_left hre hr2_pos
  have hα_real : ((α.re : ℝ) : ℂ) = α := Complex.ext rfl hα_im.symm
  have hα_re_ne : α.re ≠ 0 := fun h0 ↦ hα_ne (by rw [← hα_real, h0, Complex.ofReal_zero])
  have hα_re_pos : 0 < α.re := lt_of_le_of_ne hα_re_nonneg hα_re_ne.symm
  let s_re : ℝ := Real.sqrt α.re
  have hs_ne : (s_re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_re_pos).ne'
  let Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ) := (bipartiteCoordEquiv n).symm ((s_re : ℂ) • w)
  have hΨ_ne : Ψ ≠ 0 :=
    (bipartiteCoordEquiv n).symm.map_ne_zero_iff.mpr (smul_ne_zero hs_ne hw_ne)
  have hS_eq : S = bipartiteKetBra Ψ Ψ := by
    apply EquivLike.injective blockNonUnitalStarAlgEquiv
    rw [blockNonUnitalStarAlgEquiv_bipartiteKetBra, LinearEquiv.apply_symm_apply,
      ketBra_smul_left, ketBra_smul_right, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hα_re_nonneg, hα_real, ← hA_eq]
  refine ⟨Ψ, ?_, hΨ_ne, hS_eq⟩
  rw [hS_eq, range_bipartiteEnd_bipartiteKetBra_self]
  exact Submodule.mem_span_singleton_self Ψ

end BipartiteKetBraRank

/-! ### 3. Schmidt rank (`TensorProduct.tmulRank`) and bipartite basis expansions -/

/-- Nonzero scalar multiplication preserves the Schmidt rank (`TensorProduct.tmulRank`) of any
bipartite tensor in $(\mathbb{C}^n) \otimes_{\mathbb{C}} (\mathbb{C}^n)$. -/
theorem tmulRank_smul_of_ne_zero {n : Type*} {c : ℂ} (hc : c ≠ 0)
    (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (c • Ψ) =
      TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) Ψ := by
  have hle : ∀ (a : ℂ) (Ω : (n → ℂ) ⊗[ℂ] (n → ℂ)),
      TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (a • Ω) ≤
        TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) Ω := fun a Ω ↦ by
    obtain ⟨x, y, hxy⟩ :=
      (TensorProduct.tmulRank_le_iff (R := ℂ) (V₁ := n → ℂ) (V₂ := n → ℂ) (T := Ω)).mp le_rfl
    refine (TensorProduct.tmulRank_le_iff (R := ℂ) (V₁ := n → ℂ) (V₂ := n → ℂ)).mpr
      ⟨fun k ↦ a • x k, y, ?_⟩
    conv_rhs => rw [← hxy, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (TensorProduct.smul_tmul' a (x k) (y k))
  refine le_antisymm (hle c Ψ) ?_
  have hinv := hle c⁻¹ (c • Ψ)
  rwa [inv_smul_smul₀ hc] at hinv

private lemma dualEvalLeft_sum_tmul {n ι : Type*} (s : Finset ι)
    (ξ η : ι → (n → ℂ)) (φ : Module.Dual ℂ (n → ℂ)) :
    TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) (∑ i ∈ s, ξ i ⊗ₜ[ℂ] η i) φ =
      ∑ i ∈ s, φ (ξ i) • η i := by
  rw [TensorProduct.dualEvalLeft_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (TensorProduct.dualEvalLeft_def (ξ i ⊗ₜ[ℂ] η i) φ).symm.trans
      (TensorProduct.dualEvalLeft_tmul (ξ i) (η i) φ)

section TildeVecRank
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Schmidt rank of $|\tilde{s}\rangle$ equals the matrix rank of $s \in M_n(\mathbb{C})$. -/
theorem tmulRank_tildeVec_eq_rank (s : CStarMatrix n n ℂ) :
    TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (tildeVec s) = (ofMatrix.symm s).rank := by
  rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft,
    ← Matrix.rank_conjTranspose (ofMatrix.symm s)]
  have hrange :
      LinearMap.range (TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) (tildeVec s)) =
        LinearMap.range (ofMatrix.symm s).conjTranspose.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      refine ⟨fun i ↦ φ (Pi.single i 1), ?_⟩
      rw [tildeVec_eq_sum_single_tmul_conjTranspose, dualEvalLeft_sum_tmul]
      have hvec : (fun i : n ↦ φ (Pi.single i 1)) = ∑ i : n, φ (Pi.single i 1) • Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hvec, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    · rintro _ ⟨x, rfl⟩
      let φ : Module.Dual ℂ (n → ℂ) := ∑ j : n, x j • LinearMap.proj j
      refine ⟨φ, ?_⟩
      rw [tildeVec_eq_sum_single_tmul_conjTranspose, dualEvalLeft_sum_tmul]
      have hφ : ∀ i : n, φ (Pi.single i 1) = x i := fun i ↦ by
        simp [φ, Pi.single_apply, eq_comm]
      have hx : x = ∑ i : n, x i • Pi.single i 1 := by ext k; simp [Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ i, map_smul]; rfl
  rw [hrange]
  rfl

/-- The vector $|\tilde{s}\rangle$ has full Schmidt rank $|n|$ if and only if $s$ is invertible in
$M_n(\mathbb{C})$. -/
theorem tmulRank_tildeVec_eq_card_iff_isUnit (s : CStarMatrix n n ℂ) :
    TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (tildeVec s) = Fintype.card n ↔ IsUnit s := by
  rw [tmulRank_tildeVec_eq_rank, ← Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_det_ne_zero]

end TildeVecRank

section BasisExpansion
variable {n : Type*} [Fintype n]

/-- For every $\mathbb{C}$-basis $\xi$ of $\mathbb{C}^n$, every bipartite vector $\Psi \in
\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$ admits a unique expansion
$\Psi = \sum_i \xi_i \otimes \eta_i$. -/
theorem existsUnique_tmul_expansion_of_basis
    (ξ : Module.Basis n ℂ (n → ℂ)) (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    ∃! η : n → (n → ℂ), Ψ = ∑ i : n, ξ i ⊗ₜ[ℂ] η i := by
  classical
  have hcoord : ∀ i j : n, ξ.coord i (ξ j) = if j = i then 1 else 0 := fun i j ↦ by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have heval : ∀ (η : n → (n → ℂ)) (k : n),
      TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) (∑ i : n, ξ i ⊗ₜ[ℂ] η i) (ξ.coord k) = η k :=
    fun η k ↦ by
      rw [dualEvalLeft_sum_tmul, Fintype.sum_eq_single k fun j hj ↦ by simp [hcoord k j, hj]]
      simp [hcoord k k]
  refine ⟨fun i ↦ TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) Ψ (ξ.coord i), ?_, fun η hη ↦ ?_⟩
  · induction Ψ using TensorProduct.inductionOn with
    | tmul u v =>
      have hterm : ∀ i : n,
          ξ i ⊗ₜ[ℂ] TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) (u ⊗ₜ[ℂ] v) (ξ.coord i) =
            (ξ.repr u i • ξ i) ⊗ₜ[ℂ] v := fun i ↦ by
        rw [TensorProduct.dualEvalLeft_tmul, Module.Basis.coord_apply, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
      simp_rw [hterm, ← TensorProduct.sum_tmul, ξ.sum_repr]
    | add x y hx hy =>
      have hadd : ∀ i : n,
          ξ i ⊗ₜ[ℂ] TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) (x + y) (ξ.coord i) =
            ξ i ⊗ₜ[ℂ] TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) x (ξ.coord i) +
              ξ i ⊗ₜ[ℂ] TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) y (ξ.coord i) := fun i ↦ by
        rw [TensorProduct.dualEvalLeft_add, LinearMap.add_apply, TensorProduct.tmul_add]
      simp_rw [hadd, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  · funext k
    rw [← heval η k, ← hη]

/-- Given a $\mathbb{C}$-basis $\xi$ of $\mathbb{C}^n$ and a family $\eta : n \to \mathbb{C}^n$,
the bipartite tensor $\sum_i \xi_i \otimes \eta_i$ has full Schmidt rank $|n|$ if and only if
$\eta$ is $\mathbb{C}$-linearly independent. -/
theorem tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent
    (ξ : Module.Basis n ℂ (n → ℂ)) (η : n → (n → ℂ)) :
    TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (∑ i : n, ξ i ⊗ₜ[ℂ] η i) = Fintype.card n ↔
      LinearIndependent ℂ η := by
  classical
  rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft]
  have hrange :
      LinearMap.range (TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) (∑ i : n, ξ i ⊗ₜ[ℂ] η i)) =
        Submodule.span ℂ (Set.range η) := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      rw [dualEvalLeft_sum_tmul]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨ξ.coord k, ?_⟩
      rw [dualEvalLeft_sum_tmul, Fintype.sum_eq_single k fun j hj ↦ ?_]
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self, hj]
  rw [hrange, linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

end BasisExpansion

/-! ### 4. Equivalence of nonsingular conjugation Choi matrices and basis ket-bra sums -/

section ChoiAdMapSchmidt
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma forall_basis_exists_ketBra_of_isUnit {s : CStarMatrix n n ℂ} (hs : IsUnit s)
    (ξ : Module.Basis n ℂ (n → ℂ)) :
    ∃ η : Module.Basis n ℂ (n → ℂ),
      choiMatrix (adMap s) =
        ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) := by
  rcases isEmpty_or_nonempty n with h_empty | _
  · exact ⟨ξ, by ext i; exact IsEmpty.elim h_empty i⟩
  · obtain ⟨η₀, hη₀⟩ := (existsUnique_tmul_expansion_of_basis ξ (tildeVec s)).exists
    have hrank : TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (∑ i : n, ξ i ⊗ₜ[ℂ] η₀ i) =
        Fintype.card n := by
      rw [← hη₀, tmulRank_tildeVec_eq_card_iff_isUnit]
      exact hs
    have hli : LinearIndependent ℂ η₀ :=
      (tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent ξ η₀).mp hrank
    let η : Module.Basis n ℂ (n → ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (Module.finrank_fintype_fun_eq_card ℂ).symm
    have hη : (η : n → (n → ℂ)) = η₀ :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli (Module.finrank_fintype_fun_eq_card ℂ).symm
    refine ⟨η, ?_⟩
    rw [choiMatrix_adMap, hη₀, ← hη, bipartiteKetBra_sum_tmul_self]

private lemma exists_isUnit_choiMatrix_adMap_of_basis_ketBra
    {S : CStarMatrix n n (CStarMatrix n n ℂ)} (ξ η : Module.Basis n ℂ (n → ℂ))
    (hS : S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j))) :
    ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ S = choiMatrix (adMap s) := by
  obtain ⟨s, hs_eq⟩ := exists_tildeVec_eq (∑ i : n, ξ i ⊗ₜ[ℂ] η i)
  have hs_unit : IsUnit s := by
    rw [← tmulRank_tildeVec_eq_card_iff_isUnit, hs_eq,
      tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent]
    exact η.linearIndependent
  refine ⟨s, hs_unit, ?_⟩
  rw [hS, ← bipartiteKetBra_sum_tmul_self, ← hs_eq, choiMatrix_adMap]

/-- Equivalence of four characterizations of a bipartite block matrix $S \in M_n(M_n(\mathbb{C}))$
on a nonempty finite index type $n$:
1. $S = C_{\mathrm{Ad}_s}$ for some invertible $s \in M_n(\mathbb{C})$;
2. $S \ge 0$, the flattened matrix of $S$ has rank $1$, and every nonzero vector in the range of
   `bipartiteEnd S` has full Schmidt rank $|n|$;
3. for every $\mathbb{C}$-basis $\xi$ of $\mathbb{C}^n$, there exists a $\mathbb{C}$-basis $\eta$
   of $\mathbb{C}^n$ with $S = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes
   |\eta_i\rangle\langle\eta_j|$;
4. there exist $\mathbb{C}$-bases $\xi, \eta$ of $\mathbb{C}^n$ with
   $S = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes |\eta_i\rangle\langle\eta_j|$. -/
theorem choiMatrix_adMap_schmidt_tfae [Nonempty n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    List.TFAE
      [ ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ S = choiMatrix (adMap s),
        0 ≤ S ∧ (ofMatrix.symm (blockNonUnitalStarAlgEquiv S)).rank = 1 ∧
          ∀ Ψ ∈ LinearMap.range (bipartiteEnd S), Ψ ≠ 0 →
            TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) Ψ = Fintype.card n,
        ∀ ξ : Module.Basis n ℂ (n → ℂ), ∃ η : Module.Basis n ℂ (n → ℂ),
          S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)),
        ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
          S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨s, hs, rfl⟩
    rw [choiMatrix_adMap]
    have hrank_tilde :
        TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) (tildeVec s) = Fintype.card n :=
      (tmulRank_tildeVec_eq_card_iff_isUnit s).mpr hs
    have hne_tilde : tildeVec s ≠ 0 := by
      intro h0
      rw [h0, TensorProduct.tmulRank_eq_zero_iff.mpr rfl] at hrank_tilde
      exact Fintype.card_ne_zero hrank_tilde.symm
    refine ⟨bipartiteKetBra_self_nonneg _, rank_bipartiteKetBra_self_eq_one_of_ne_zero hne_tilde,
      fun Ψ hΨ_mem hΨ_ne ↦ ?_⟩
    rw [range_bipartiteEnd_bipartiteKetBra_self, Submodule.mem_span_singleton] at hΨ_mem
    obtain ⟨c, rfl⟩ := hΨ_mem
    have hc : c ≠ 0 := fun hc0 ↦ hΨ_ne (by simp [hc0])
    rw [tmulRank_smul_of_ne_zero hc, hrank_tilde]
  tfae_have 2 → 3 := by
    rintro ⟨hpos, hrank, hfull⟩ ξ
    obtain ⟨Ψ, hΨ_mem, hΨ_ne, hS_eq⟩ := exists_bipartiteKetBra_of_nonneg_of_rank_eq_one hpos hrank
    have hΨ_rank : TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ) Ψ = Fintype.card n :=
      hfull Ψ hΨ_mem hΨ_ne
    obtain ⟨η₀, hη₀⟩ := (existsUnique_tmul_expansion_of_basis ξ Ψ).exists
    rw [hη₀] at hΨ_rank
    have hli : LinearIndependent ℂ η₀ :=
      (tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent ξ η₀).mp hΨ_rank
    let η : Module.Basis n ℂ (n → ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (Module.finrank_fintype_fun_eq_card ℂ).symm
    have hη : (η : n → (n → ℂ)) = η₀ :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli (Module.finrank_fintype_fun_eq_card ℂ).symm
    refine ⟨η, ?_⟩
    rw [hS_eq, hη₀, ← hη, bipartiteKetBra_sum_tmul_self]
  tfae_have 3 → 4 := fun h3 ↦ ⟨Pi.basisFun ℂ n, h3 (Pi.basisFun ℂ n)⟩
  tfae_have 4 → 1 := by
    rintro ⟨ξ, η, hS⟩
    exact exists_isUnit_choiMatrix_adMap_of_basis_ketBra ξ η hS
  tfae_finish

/-- A bipartite block matrix $S \in M_n(M_n(\mathbb{C}))$ has the form $S = C_{\mathrm{Ad}_s}$ for
an invertible $s \in M_n(\mathbb{C})$ if and only if there exist $\mathbb{C}$-bases $\xi, \eta$ of
$\mathbb{C}^n$ such that $S = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes
|\eta_i\rangle\langle\eta_j|$. -/
theorem exists_isUnit_choiMatrix_adMap_iff_exists_basis_ketBra
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    (∃ s : CStarMatrix n n ℂ, IsUnit s ∧ S = choiMatrix (adMap s)) ↔
      ∃ (ξ η : Module.Basis n ℂ (n → ℂ)),
        S = ∑ i : n, ∑ j : n, tensorProd (ketBra (ξ i) (ξ j)) (ketBra (η i) (η j)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Pi.basisFun ℂ n, forall_basis_exists_ketBra_of_isUnit hs (Pi.basisFun ℂ n)⟩
  · rintro ⟨ξ, η, hS⟩
    exact exists_isUnit_choiMatrix_adMap_of_basis_ketBra ξ η hS

end ChoiAdMapSchmidt

end Papers.arxiv_2206_09324
