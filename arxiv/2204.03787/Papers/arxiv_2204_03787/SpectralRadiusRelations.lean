module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.Spectrum
public import Papers.arxiv_2204_03787.WeylEquality

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Spectral Radius Relations and Eigenvalue Bounds for $RD_\alpha(G)$

This module establishes extremal eigenvalue and spectral-radius relations comparing the
generalized reciprocal distance matrix $RD_\alpha(G) = \alpha RT(G) + (1 - \alpha) RD(G)$ with the
reciprocal distance matrix $RD(G)$, the reciprocal distance signless Laplacian matrix $RQ(G)$, and
the vertex reciprocal transmissions $RT(G)$ of a finite simple graph, under standard Lean axioms.

## Main declarations

- **Extremal Rayleigh eigenvalue and spectral-radius bounds**:
  `genReciprocalDistEigenvalues_last_le_mul_minReciprocalTransmission`,
  `mul_maxReciprocalTransmission_le_genReciprocalDistSpectralRadius`.
- **Two-sided Weyl eigenvalue bounds via `RT(G)` and `RD(G)`**:
  `mul_minReciprocalTransmission_add_le_genReciprocalDistEigenvalues`,
  `genReciprocalDistEigenvalues_le_mul_maxReciprocalTransmission_add`.
- **Symmetric convexity and `RQ(G)`/`RD(G)`/`RTr_1(G)` spectral-radius relations**:
  `reciprocalSignlessLapSpectralRadius_le_genReciprocalDistSpectralRadius_add`,
  `le_genReciprocalDistSpectralRadius_of_le_half`,
  `genReciprocalDistSpectralRadius_le_of_le_half`,
  `genReciprocalDistSpectralRadius_bounds_of_le_half`,
  `Connected.eq_genReciprocalDistSpectralRadius_of_le_half_iff`,
  `Connected.genReciprocalDistSpectralRadius_eq_of_le_half_iff`,
  `le_genReciprocalDistSpectralRadius_of_half_le`,
  `genReciprocalDistSpectralRadius_le_of_half_le`,
  `genReciprocalDistSpectralRadius_bounds_of_half_le`,
  `Connected.eq_genReciprocalDistSpectralRadius_of_half_le_iff`,
  `Connected.genReciprocalDistSpectralRadius_eq_of_half_le_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 3
(Lines 393–432):
- Proposition 3.7 (Lines 393–405):
  `genReciprocalDistEigenvalues_last_le_mul_minReciprocalTransmission`,
  `mul_maxReciprocalTransmission_le_genReciprocalDistSpectralRadius`.
- Weyl eigenvalue bounds in terms of $RTr_n$, $RTr_1$, and $\lambda_k(RD(G))$ (Lines 407–410):
  `mul_minReciprocalTransmission_add_le_genReciprocalDistEigenvalues`,
  `genReciprocalDistEigenvalues_le_mul_maxReciprocalTransmission_add`.
- Equation (10) (Lines 412–415):
  `reciprocalSignlessLapSpectralRadius_le_genReciprocalDistSpectralRadius_add`.
- Proposition 3.8(i)–(ii) (Lines 419–432):
  `le_genReciprocalDistSpectralRadius_of_le_half`,
  `genReciprocalDistSpectralRadius_le_of_le_half`,
  `genReciprocalDistSpectralRadius_bounds_of_le_half`,
  `Connected.eq_genReciprocalDistSpectralRadius_of_le_half_iff`,
  `Connected.genReciprocalDistSpectralRadius_eq_of_le_half_iff`,
  `le_genReciprocalDistSpectralRadius_of_half_le`,
  `genReciprocalDistSpectralRadius_le_of_half_le`,
  `genReciprocalDistSpectralRadius_bounds_of_half_le`,
  `Connected.eq_genReciprocalDistSpectralRadius_of_half_le_iff`,
  `Connected.genReciprocalDistSpectralRadius_eq_of_half_le_iff`.

## Formalization Notes

None in Lines 393–432.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. Matrix Spectral Helpers and Extremal Transmission Bounds -/

section Helpers

private lemma isSymm_minEigenvalue_eq_last {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {A : Matrix U U ℝ} (hS : A.IsSymm) :
    hS.minEigenvalue =
      (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀
        ⟨Fintype.card U - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hS
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card U))
  rw [Matrix.IsSymm.minEigenvalue_def, show
    @Matrix.IsHermitian.eigenvalues _ _ _ _ A (Classical.decEq U) hH =
      @Matrix.IsHermitian.eigenvalues _ _ _ _ A ‹DecidableEq U› hH by
      have hd : Classical.decEq U = ‹DecidableEq U› := Subsingleton.elim _ _; subst hd; rfl]
  refine IsLeast.csInf_eq ⟨⟨eqv ⟨Fintype.card U - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, eqv]
  · rintro _ ⟨j, rfl⟩
    exact hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt (eqv.symm j).isLt))

private lemma isHermitian_eigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB; rfl

private lemma isHermitian_eigenvalues₀_smul_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hcA : (c • A).IsHermitian) (k : Fin (Fintype.card V)) :
    hcA.eigenvalues₀ k = c * hA.eigenvalues₀ k := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hcT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hcA
  have heq : hcT.eigenvalues finrank_euclideanSpace = fun i ↦ c * hA.eigenvalues₀ i := by
    refine hcT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
      (hT.eigenvectorBasis finrank_euclideanSpace)
      (fun a b hab ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hab) hc) fun i ↦ ?_
    rw [map_smul, LinearMap.smul_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace i,
      smul_smul]
    rfl
  exact congrFun heq k

private lemma reciprocalDistSpectralRadius_eq_eigenvalues_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    reciprocalDistSpectralRadius G =
      (isHermitian_reciprocalDistMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [reciprocalDistSpectralRadius_eq_maxEigenvalue,
    (isSymm_reciprocalDistMatrix G).maxEigenvalue_eq_eigenvalues₀_zero]

private lemma reciprocalSignlessLapSpectralRadius_eq_eigenvalues_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    reciprocalSignlessLapSpectralRadius G =
      (isHermitian_reciprocalSignlessLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [reciprocalSignlessLapSpectralRadius_eq_maxEigenvalue,
    (isSymm_reciprocalSignlessLapMatrix G).maxEigenvalue_eq_eigenvalues₀_zero]

private lemma eigenvalues₀_smul_reciprocalDist_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (hH : (c • reciprocalDistMatrix G).IsHermitian) :
    hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = c * reciprocalDistSpectralRadius G := by
  rw [isHermitian_eigenvalues₀_smul_of_nonneg (isHermitian_reciprocalDistMatrix G) hc,
    reciprocalDistSpectralRadius_eq_eigenvalues_zero]

private lemma eigenvalues₀_smul_reciprocalTrans_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (hH : (c • reciprocalTransMatrix G).IsHermitian) :
    hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = c * maxReciprocalTransmission G := by
  rw [isHermitian_eigenvalues₀_smul_of_nonneg (isHermitian_reciprocalTransMatrix G) hc,
    ← sortedReciprocalTransmission_def, sortedReciprocalTransmission_zero_eq_max]

private lemma eigenvalues₀_smul_reciprocalSignlessLap_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (hH : (c • reciprocalSignlessLapMatrix G).IsHermitian) :
    hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = c * reciprocalSignlessLapSpectralRadius G := by
  rw [isHermitian_eigenvalues₀_smul_of_nonneg (isHermitian_reciprocalSignlessLapMatrix G) hc,
    reciprocalSignlessLapSpectralRadius_eq_eigenvalues_zero]

private lemma nontrivial_of_not_isReciprocalTransmissionRegularGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hreg : ¬ IsReciprocalTransmissionRegularGraph G) : Nontrivial V := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hreg ((isReciprocalTransmissionRegularGraph_iff G).mpr
    ⟨0, fun v ↦ reciprocalTransmission_eq_zero_of_subsingleton G v⟩)

private lemma forall_ne_zero_of_mulVec_eq_genReciprocalDistSpectralRadius {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : V → ℝ} (hx0 : x ≠ 0)
    (heig : genReciprocalDistMatrix γ G *ᵥ x = genReciprocalDistSpectralRadius γ G • x)
    (v : V) : x v ≠ 0 := by
  have hirr := Connected.isIrreducible_genReciprocalDistMatrix hG hγ0 hγ1
  obtain ⟨c, hcx⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul
    (Connected.genReciprocalDistPerronVec_pos hG hγ0 hγ1)
    (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hγ0 hγ1) heig
  rw [hcx]
  have hc : c ≠ 0 := fun hc0 ↦ hx0 (by rw [hcx, hc0, zero_smul])
  exact mul_ne_zero hc (Connected.genReciprocalDistPerronVec_pos hG hγ0 hγ1 v).ne'

private lemma isReciprocalTransmissionRegularGraph_of_reciprocalTransMatrix_mulVec
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ v, x v ≠ 0) {r : ℝ} (heig : reciprocalTransMatrix G *ᵥ x = r • x) :
    IsReciprocalTransmissionRegularGraph G := by
  rw [isReciprocalTransmissionRegularGraph_iff]
  refine ⟨r, fun v ↦ ?_⟩
  have hv := congrFun heig v
  rw [reciprocalTransMatrix_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hv
  exact mul_right_cancel₀ (hx v) hv

private lemma isReciprocalTransmissionRegularGraph_of_rq_rd_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, x v ≠ 0) {r₁ r₂ : ℝ}
    (hRQ : reciprocalSignlessLapMatrix G *ᵥ x = r₁ • x)
    (hRD : reciprocalDistMatrix G *ᵥ x = r₂ • x) :
    IsReciprocalTransmissionRegularGraph G := by
  refine isReciprocalTransmissionRegularGraph_of_reciprocalTransMatrix_mulVec hx (r := r₁ - r₂) ?_
  have hmat : reciprocalTransMatrix G =
      reciprocalSignlessLapMatrix G - reciprocalDistMatrix G := by
    rw [reciprocalSignlessLapMatrix_def, add_sub_cancel_right]
  rw [hmat, Matrix.sub_mulVec, hRQ, hRD, sub_smul]

end Helpers

section EigenvalueBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The smallest eigenvalue of `genReciprocalDistMatrix α G` is at most
`α * minReciprocalTransmission G`. -/
theorem genReciprocalDistEigenvalues_last_le_mul_minReciprocalTransmission [Nonempty V]
    (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistEigenvalues α G
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      α * minReciprocalTransmission G := by
  obtain ⟨u, hu⟩ := exists_eq_minReciprocalTransmission G
  let x : V → ℝ := Pi.single u 1
  have hx1 : x ⬝ᵥ x = 1 := by simp [x]
  have hquad : x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) = α * minReciprocalTransmission G := by
    simp [x, dotProduct, Matrix.mulVec, Pi.single_apply, genReciprocalDistMatrix_apply_self, hu]
  have hray := (isSymm_genReciprocalDistMatrix α G).minEigenvalue_mul_dotProduct_le x
  rw [hx1, mul_one, hquad, isSymm_minEigenvalue_eq_last] at hray
  rwa [genReciprocalDistEigenvalues_def]

/-- For `0 ≤ α ≤ 1`, `α * maxReciprocalTransmission G` is at most
`genReciprocalDistSpectralRadius α G`. -/
theorem mul_maxReciprocalTransmission_le_genReciprocalDistSpectralRadius [Nonempty V]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V) :
    α * maxReciprocalTransmission G ≤ genReciprocalDistSpectralRadius α G := by
  obtain ⟨u, hu⟩ := exists_eq_maxReciprocalTransmission G
  let x : V → ℝ := Pi.single u 1
  have hx1 : x ⬝ᵥ x = 1 := by simp [x]
  have hquad : x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) = α * maxReciprocalTransmission G := by
    simp [x, dotProduct, Matrix.mulVec, Pi.single_apply, genReciprocalDistMatrix_apply_self, hu]
  simpa only [hquad] using le_genReciprocalDistSpectralRadius_of_unit hα0 hα1 G hx1

private lemma eigenvalues₀_scaled_dist_eq {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    (hA : (c • reciprocalDistMatrix G).IsHermitian) (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = c * genReciprocalDistEigenvalues 0 G k := by
  rw [isHermitian_eigenvalues₀_smul_of_nonneg (isHermitian_reciprocalDistMatrix G) hc,
    genReciprocalDistEigenvalues_def]
  congr 1
  exact congrFun (isHermitian_eigenvalues₀_congr (genReciprocalDistMatrix_zero G).symm _ _) k

/-- For `0 ≤ α ≤ 1` and every index `k`, the `k`-th eigenvalue of `genReciprocalDistMatrix α G`
is bounded below by
`α * minReciprocalTransmission G + (1 - α) * genReciprocalDistEigenvalues 0 G k`. -/
theorem mul_minReciprocalTransmission_add_le_genReciprocalDistEigenvalues [Nonempty V]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V) (k : Fin (Fintype.card V)) :
    α * minReciprocalTransmission G + (1 - α) * genReciprocalDistEigenvalues 0 G k ≤
      genReciprocalDistEigenvalues α G k := by
  have hA : ((1 - α) • reciprocalDistMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalDistMatrix G).smul (1 - α))
  have hB : (α • reciprocalTransMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalTransMatrix G).smul α)
  have hweyl := isHermitian_le_eigenvalues₀_add_last hA hB k
  have hsum : (1 - α) • reciprocalDistMatrix G + α • reciprocalTransMatrix G =
      genReciprocalDistMatrix α G := by
    rw [genReciprocalDistMatrix_def, add_comm]
  have hAB : (hA.add hB).eigenvalues₀ k = genReciprocalDistEigenvalues α G k := by
    rw [genReciprocalDistEigenvalues_def]
    exact congrFun (isHermitian_eigenvalues₀_congr hsum _ _) k
  have hAk := eigenvalues₀_scaled_dist_eq (sub_nonneg.mpr hα1) hA k
  have hBlast : hB.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      α * minReciprocalTransmission G := by
    rw [isHermitian_eigenvalues₀_smul_of_nonneg (isHermitian_reciprocalTransMatrix G) hα0,
      ← sortedReciprocalTransmission_def, sortedReciprocalTransmission_last_eq_min]
  linarith

/-- For `0 ≤ α ≤ 1` and every index `k`, the `k`-th eigenvalue of `genReciprocalDistMatrix α G`
is bounded above by
`α * maxReciprocalTransmission G + (1 - α) * genReciprocalDistEigenvalues 0 G k`. -/
theorem genReciprocalDistEigenvalues_le_mul_maxReciprocalTransmission_add [Nonempty V]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V) (k : Fin (Fintype.card V)) :
    genReciprocalDistEigenvalues α G k ≤
      α * maxReciprocalTransmission G + (1 - α) * genReciprocalDistEigenvalues 0 G k := by
  have hA : ((1 - α) • reciprocalDistMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalDistMatrix G).smul (1 - α))
  have hB : (α • reciprocalTransMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalTransMatrix G).smul α)
  have hweyl := isHermitian_eigenvalues₀_add_zero_le hA hB k
  have hsum : (1 - α) • reciprocalDistMatrix G + α • reciprocalTransMatrix G =
      genReciprocalDistMatrix α G := by
    rw [genReciprocalDistMatrix_def, add_comm]
  have hAB : (hA.add hB).eigenvalues₀ k = genReciprocalDistEigenvalues α G k := by
    rw [genReciprocalDistEigenvalues_def]
    exact congrFun (isHermitian_eigenvalues₀_congr hsum _ _) k
  have hAk := eigenvalues₀_scaled_dist_eq (sub_nonneg.mpr hα1) hA k
  have hB0 := eigenvalues₀_smul_reciprocalTrans_zero G hα0 hB
  linarith

end EigenvalueBounds

/-! ### 2. Convexity and Spectral Radius Relations Involving `RQ(G)`, `RD(G)`, and `RTr_1(G)` -/

section SpectralRadiusRelations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subadditivity of the generalized reciprocal distance spectral radius with respect to
`α` and `1 - α`: for `0 ≤ α ≤ 1`,
`reciprocalSignlessLapSpectralRadius G ≤
  genReciprocalDistSpectralRadius α G + genReciprocalDistSpectralRadius (1 - α) G`. -/
theorem reciprocalSignlessLapSpectralRadius_le_genReciprocalDistSpectralRadius_add
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V) :
    reciprocalSignlessLapSpectralRadius G ≤
      genReciprocalDistSpectralRadius α G + genReciprocalDistSpectralRadius (1 - α) G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [reciprocalSignlessLapSpectralRadius_def, Matrix.realSpectralRadius_isEmpty]
    simp
  · have hweyl := isHermitian_eigenvalues₀_add_zero_le
      (isHermitian_genReciprocalDistMatrix α G)
      (isHermitian_genReciprocalDistMatrix (1 - α) G) ⟨0, Fintype.card_pos⟩
    have hsum : ((isHermitian_genReciprocalDistMatrix α G).add
        (isHermitian_genReciprocalDistMatrix (1 - α) G)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        reciprocalSignlessLapSpectralRadius G := by
      rw [reciprocalSignlessLapSpectralRadius_eq_eigenvalues_zero]
      exact congrFun (isHermitian_eigenvalues₀_congr
        (genReciprocalDistMatrix_add_sub_one α G) _ _) ⟨0, Fintype.card_pos⟩
    rw [hsum, ← genReciprocalDistEigenvalues_def, ← genReciprocalDistEigenvalues_def,
      ← genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
      ← genReciprocalDistSpectralRadius_eq_eigenvalues_zero (sub_nonneg.mpr hα1) (by linarith)]
      at hweyl
    exact hweyl

private lemma genReciprocalDistMatrix_add_smul_trans (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistMatrix α G + (1 - 2 * α) • reciprocalTransMatrix G =
      (1 - α) • reciprocalSignlessLapMatrix G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      genReciprocalDistMatrix_apply_self, reciprocalTransMatrix_apply_self,
      reciprocalSignlessLapMatrix_apply_self]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      genReciprocalDistMatrix_apply_ne α G huv, reciprocalTransMatrix_apply_ne G huv,
      reciprocalSignlessLapMatrix_apply_ne G huv]
    ring

private lemma smul_signlessLap_add_smul_dist (α : ℝ) (G : SimpleGraph V) :
    α • reciprocalSignlessLapMatrix G + (1 - 2 * α) • reciprocalDistMatrix G =
      genReciprocalDistMatrix α G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      reciprocalSignlessLapMatrix_apply_self, reciprocalDistMatrix_apply_self,
      genReciprocalDistMatrix_apply_self]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      reciprocalSignlessLapMatrix_apply_ne G huv, reciprocalDistMatrix_apply,
      genReciprocalDistMatrix_apply_ne α G huv]
    ring

private lemma genReciprocalDistMatrix_add_smul_dist (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistMatrix α G + (2 * α - 1) • reciprocalDistMatrix G =
      α • reciprocalSignlessLapMatrix G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      genReciprocalDistMatrix_apply_self, reciprocalDistMatrix_apply_self,
      reciprocalSignlessLapMatrix_apply_self]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      genReciprocalDistMatrix_apply_ne α G huv, reciprocalDistMatrix_apply,
      reciprocalSignlessLapMatrix_apply_ne G huv]
    ring

private lemma smul_signlessLap_add_smul_trans (α : ℝ) (G : SimpleGraph V) :
    (1 - α) • reciprocalSignlessLapMatrix G + (2 * α - 1) • reciprocalTransMatrix G =
      genReciprocalDistMatrix α G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      reciprocalSignlessLapMatrix_apply_self, reciprocalTransMatrix_apply_self,
      genReciprocalDistMatrix_apply_self]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      reciprocalSignlessLapMatrix_apply_ne G huv, reciprocalTransMatrix_apply_ne G huv,
      genReciprocalDistMatrix_apply_ne α G huv]
    ring

private lemma eigenvalues₀_add_smul_trans_zero [Nonempty V] {α : ℝ} (hα1 : α ≤ 1)
    (G : SimpleGraph V) (hA : (genReciprocalDistMatrix α G).IsHermitian)
    (hB : ((1 - 2 * α) • reciprocalTransMatrix G).IsHermitian) :
    (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (1 - α) * reciprocalSignlessLapSpectralRadius G := by
  have hC : ((1 - α) • reciprocalSignlessLapMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalSignlessLapMatrix G).smul (1 - α))
  rw [congrFun (isHermitian_eigenvalues₀_congr
      (genReciprocalDistMatrix_add_smul_trans α G) _ hC) ⟨0, Fintype.card_pos⟩,
    eigenvalues₀_smul_reciprocalSignlessLap_zero G (sub_nonneg.mpr hα1) hC]

private lemma eigenvalues₀_smul_signlessLap_add_smul_dist_zero [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (G : SimpleGraph V) (hA : (α • reciprocalSignlessLapMatrix G).IsHermitian)
    (hB : ((1 - 2 * α) • reciprocalDistMatrix G).IsHermitian) :
    (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = genReciprocalDistSpectralRadius α G := by
  rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
    genReciprocalDistEigenvalues_def]
  exact congrFun (isHermitian_eigenvalues₀_congr
    (smul_signlessLap_add_smul_dist α G) _ _) ⟨0, Fintype.card_pos⟩

private lemma eigenvalues₀_add_smul_dist_zero [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (G : SimpleGraph V) (hA : (genReciprocalDistMatrix α G).IsHermitian)
    (hB : ((2 * α - 1) • reciprocalDistMatrix G).IsHermitian) :
    (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      α * reciprocalSignlessLapSpectralRadius G := by
  have hC : (α • reciprocalSignlessLapMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalSignlessLapMatrix G).smul α)
  rw [congrFun (isHermitian_eigenvalues₀_congr
      (genReciprocalDistMatrix_add_smul_dist α G) _ hC) ⟨0, Fintype.card_pos⟩,
    eigenvalues₀_smul_reciprocalSignlessLap_zero G hα0 hC]

private lemma eigenvalues₀_smul_signlessLap_add_smul_trans_zero [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (G : SimpleGraph V)
    (hA : ((1 - α) • reciprocalSignlessLapMatrix G).IsHermitian)
    (hB : ((2 * α - 1) • reciprocalTransMatrix G).IsHermitian) :
    (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = genReciprocalDistSpectralRadius α G := by
  rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
    genReciprocalDistEigenvalues_def]
  exact congrFun (isHermitian_eigenvalues₀_congr
    (smul_signlessLap_add_smul_trans α G) _ _) ⟨0, Fintype.card_pos⟩

/-- Lower bound on `genReciprocalDistSpectralRadius α G` for `0 ≤ α ≤ 1 / 2`:
`(1 - α) * ρ(RQ(G)) + (2 * α - 1) * RTr_1(G) ≤ ρ(RD_α(G))`. -/
theorem le_genReciprocalDistSpectralRadius_of_le_half [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (hα_half : α ≤ 1 / 2) (G : SimpleGraph V) :
    (1 - α) * reciprocalSignlessLapSpectralRadius G + (2 * α - 1) * maxReciprocalTransmission G ≤
      genReciprocalDistSpectralRadius α G := by
  have hα1 : α ≤ 1 := by linarith
  have hA := isHermitian_genReciprocalDistMatrix α G
  have hB : ((1 - 2 * α) • reciprocalTransMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalTransMatrix G).smul (1 - 2 * α))
  have hweyl := isHermitian_eigenvalues₀_add_zero_le hA hB ⟨0, Fintype.card_pos⟩
  have hAB := eigenvalues₀_add_smul_trans_zero hα1 G hA hB
  have hA0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = genReciprocalDistSpectralRadius α G := by
    rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
      genReciprocalDistEigenvalues_def]
  have hB0 := eigenvalues₀_smul_reciprocalTrans_zero G (by linarith) hB
  linarith

/-- Upper bound on `genReciprocalDistSpectralRadius α G` for `0 ≤ α ≤ 1 / 2`:
`ρ(RD_α(G)) ≤ α * ρ(RQ(G)) + (1 - 2 * α) * ρ(RD(G))`. -/
theorem genReciprocalDistSpectralRadius_le_of_le_half {α : ℝ} (hα0 : 0 ≤ α)
    (hα_half : α ≤ 1 / 2) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G ≤
      α * reciprocalSignlessLapSpectralRadius G +
        (1 - 2 * α) * reciprocalDistSpectralRadius G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [reciprocalSignlessLapSpectralRadius_def, reciprocalDistSpectralRadius_def,
      Matrix.realSpectralRadius_isEmpty]
  · have hα1 : α ≤ 1 := by linarith
    have hA : (α • reciprocalSignlessLapMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalSignlessLapMatrix G).smul α)
    have hB : ((1 - 2 * α) • reciprocalDistMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalDistMatrix G).smul (1 - 2 * α))
    have hweyl := isHermitian_eigenvalues₀_add_zero_le hA hB ⟨0, Fintype.card_pos⟩
    have hAB := eigenvalues₀_smul_signlessLap_add_smul_dist_zero hα0 hα1 G hA hB
    have hA0 := eigenvalues₀_smul_reciprocalSignlessLap_zero G hα0 hA
    have hB0 := eigenvalues₀_smul_reciprocalDist_zero G (by linarith) hB
    linarith

/-- Two-sided spectral-radius bounds on `genReciprocalDistSpectralRadius α G` for `0 ≤ α ≤ 1 / 2`.
-/
theorem genReciprocalDistSpectralRadius_bounds_of_le_half [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (hα_half : α ≤ 1 / 2) (G : SimpleGraph V) :
    (1 - α) * reciprocalSignlessLapSpectralRadius G + (2 * α - 1) * maxReciprocalTransmission G ≤
        genReciprocalDistSpectralRadius α G ∧
      genReciprocalDistSpectralRadius α G ≤
        α * reciprocalSignlessLapSpectralRadius G +
          (1 - 2 * α) * reciprocalDistSpectralRadius G :=
  ⟨le_genReciprocalDistSpectralRadius_of_le_half hα0 hα_half G,
    genReciprocalDistSpectralRadius_le_of_le_half hα0 hα_half G⟩

/-- For a connected graph that is not reciprocal transmission regular and `0 ≤ α ≤ 1 / 2`, lower
equality `(1 - α) * ρ(RQ(G)) + (2 * α - 1) * RTr_1(G) = ρ(RD_α(G))` holds if and only if
`α = 1 / 2`. -/
theorem Connected.eq_genReciprocalDistSpectralRadius_of_le_half_iff [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) (hreg : ¬ IsReciprocalTransmissionRegularGraph G)
    {α : ℝ} (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2) :
    (1 - α) * reciprocalSignlessLapSpectralRadius G + (2 * α - 1) * maxReciprocalTransmission G =
        genReciprocalDistSpectralRadius α G ↔ α = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · by_contra hne
    have hlt_half : α < 1 / 2 := lt_of_le_of_ne hα_half hne
    have hα1 : α < 1 := by linarith
    have : Nontrivial V := nontrivial_of_not_isReciprocalTransmissionRegularGraph hreg
    have hA := isHermitian_genReciprocalDistMatrix α G
    have hB : ((1 - 2 * α) • reciprocalTransMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalTransMatrix G).smul (1 - 2 * α))
    have hAB := eigenvalues₀_add_smul_trans_zero hα1.le G hA hB
    have hA0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        genReciprocalDistSpectralRadius α G := by
      rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1.le,
        genReciprocalDistEigenvalues_def]
    have hB0 := eigenvalues₀_smul_reciprocalTrans_zero G (by linarith) hB
    have hweyl_eq : (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      linarith
    obtain ⟨x, hx0, -, hxA, hxB⟩ :=
      (isHermitian_eigenvalues₀_add_eq_iff hA hB (by dsimp; omega)).mp hweyl_eq
    rw [hA0] at hxA
    rw [hB0, Matrix.smul_mulVec, mul_smul] at hxB
    have hx_nz : ∀ v, x v ≠ 0 :=
      forall_ne_zero_of_mulVec_eq_genReciprocalDistSpectralRadius hG hα0 hα1 hx0 hxA
    have hxRT : reciprocalTransMatrix G *ᵥ x = maxReciprocalTransmission G • x :=
      smul_right_injective (V → ℝ) (by linarith) hxB
    exact hreg (isReciprocalTransmissionRegularGraph_of_reciprocalTransMatrix_mulVec hx_nz hxRT)
  · subst hhalf
    rw [genReciprocalDistSpectralRadius_half]
    ring

/-- For a connected graph that is not reciprocal transmission regular and `0 ≤ α ≤ 1 / 2`, upper
equality `ρ(RD_α(G)) = α * ρ(RQ(G)) + (1 - 2 * α) * ρ(RD(G))` holds if and only if
`α = 0` or `α = 1 / 2`. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_of_le_half_iff {G : SimpleGraph V}
    (hG : G.Connected) (hreg : ¬ IsReciprocalTransmissionRegularGraph G) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_half : α ≤ 1 / 2) :
    genReciprocalDistSpectralRadius α G =
        α * reciprocalSignlessLapSpectralRadius G +
          (1 - 2 * α) * reciprocalDistSpectralRadius G ↔
      α = 0 ∨ α = 1 / 2 := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hcase ↦ ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hnot.1)
    have hlt_half : α < 1 / 2 := lt_of_le_of_ne hα_half hnot.2
    have hα1 : α ≤ 1 := by linarith
    have : Nontrivial V := nontrivial_of_not_isReciprocalTransmissionRegularGraph hreg
    have hA : (α • reciprocalSignlessLapMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalSignlessLapMatrix G).smul α)
    have hB : ((1 - 2 * α) • reciprocalDistMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalDistMatrix G).smul (1 - 2 * α))
    have hAB := eigenvalues₀_smul_signlessLap_add_smul_dist_zero hα0 hα1 G hA hB
    have hA0 := eigenvalues₀_smul_reciprocalSignlessLap_zero G hα0 hA
    have hB0 := eigenvalues₀_smul_reciprocalDist_zero G (by linarith) hB
    have hweyl_eq : (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      linarith
    obtain ⟨x, hx0, -, hxA, hxB⟩ :=
      (isHermitian_eigenvalues₀_add_eq_iff hA hB (by dsimp; omega)).mp hweyl_eq
    rw [hA0, Matrix.smul_mulVec, mul_smul] at hxA
    rw [hB0, Matrix.smul_mulVec, mul_smul] at hxB
    have hxRQ : reciprocalSignlessLapMatrix G *ᵥ x =
        reciprocalSignlessLapSpectralRadius G • x :=
      smul_right_injective (V → ℝ) hα_pos.ne' hxA
    have hxRD : reciprocalDistMatrix G *ᵥ x = reciprocalDistSpectralRadius G • x :=
      smul_right_injective (V → ℝ) (by linarith) hxB
    have hxRD0 : genReciprocalDistMatrix 0 G *ᵥ x = genReciprocalDistSpectralRadius 0 G • x := by
      rwa [genReciprocalDistMatrix_zero, genReciprocalDistSpectralRadius_zero]
    have hx_nz : ∀ v, x v ≠ 0 :=
      forall_ne_zero_of_mulVec_eq_genReciprocalDistSpectralRadius hG le_rfl zero_lt_one hx0 hxRD0
    exact hreg (isReciprocalTransmissionRegularGraph_of_rq_rd_mulVec hx_nz hxRQ hxRD)
  · rcases hcase with rfl | rfl
    · simp
    · rw [genReciprocalDistSpectralRadius_half]; ring

/-- Lower bound on `genReciprocalDistSpectralRadius α G` for `1 / 2 ≤ α ≤ 1`:
`α * ρ(RQ(G)) + (1 - 2 * α) * ρ(RD(G)) ≤ ρ(RD_α(G))`. -/
theorem le_genReciprocalDistSpectralRadius_of_half_le {α : ℝ} (hα_half : 1 / 2 ≤ α)
    (hα1 : α ≤ 1) (G : SimpleGraph V) :
    α * reciprocalSignlessLapSpectralRadius G + (1 - 2 * α) * reciprocalDistSpectralRadius G ≤
      genReciprocalDistSpectralRadius α G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [reciprocalSignlessLapSpectralRadius_def, reciprocalDistSpectralRadius_def,
      Matrix.realSpectralRadius_isEmpty]
  · have hα0 : 0 ≤ α := by linarith
    have hA := isHermitian_genReciprocalDistMatrix α G
    have hB : ((2 * α - 1) • reciprocalDistMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalDistMatrix G).smul (2 * α - 1))
    have hweyl := isHermitian_eigenvalues₀_add_zero_le hA hB ⟨0, Fintype.card_pos⟩
    have hAB := eigenvalues₀_add_smul_dist_zero hα0 G hA hB
    have hA0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = genReciprocalDistSpectralRadius α G := by
      rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
        genReciprocalDistEigenvalues_def]
    have hB0 := eigenvalues₀_smul_reciprocalDist_zero G (by linarith) hB
    linarith

/-- Upper bound on `genReciprocalDistSpectralRadius α G` for `1 / 2 ≤ α ≤ 1`:
`ρ(RD_α(G)) ≤ (1 - α) * ρ(RQ(G)) + (2 * α - 1) * RTr_1(G)`. -/
theorem genReciprocalDistSpectralRadius_le_of_half_le [Nonempty V] {α : ℝ}
    (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G ≤
      (1 - α) * reciprocalSignlessLapSpectralRadius G +
        (2 * α - 1) * maxReciprocalTransmission G := by
  have hα0 : 0 ≤ α := by linarith
  have hA : ((1 - α) • reciprocalSignlessLapMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalSignlessLapMatrix G).smul (1 - α))
  have hB : ((2 * α - 1) • reciprocalTransMatrix G).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalTransMatrix G).smul (2 * α - 1))
  have hweyl := isHermitian_eigenvalues₀_add_zero_le hA hB ⟨0, Fintype.card_pos⟩
  have hAB := eigenvalues₀_smul_signlessLap_add_smul_trans_zero hα0 hα1 G hA hB
  have hA0 := eigenvalues₀_smul_reciprocalSignlessLap_zero G (sub_nonneg.mpr hα1) hA
  have hB0 := eigenvalues₀_smul_reciprocalTrans_zero G (by linarith) hB
  linarith

/-- Two-sided spectral-radius bounds on `genReciprocalDistSpectralRadius α G` for `1 / 2 ≤ α ≤ 1`.
-/
theorem genReciprocalDistSpectralRadius_bounds_of_half_le [Nonempty V] {α : ℝ}
    (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) (G : SimpleGraph V) :
    α * reciprocalSignlessLapSpectralRadius G + (1 - 2 * α) * reciprocalDistSpectralRadius G ≤
        genReciprocalDistSpectralRadius α G ∧
      genReciprocalDistSpectralRadius α G ≤
        (1 - α) * reciprocalSignlessLapSpectralRadius G +
          (2 * α - 1) * maxReciprocalTransmission G :=
  ⟨le_genReciprocalDistSpectralRadius_of_half_le hα_half hα1 G,
    genReciprocalDistSpectralRadius_le_of_half_le hα_half hα1 G⟩

/-- For a connected graph that is not reciprocal transmission regular and `1 / 2 ≤ α ≤ 1`, lower
equality `α * ρ(RQ(G)) + (1 - 2 * α) * ρ(RD(G)) = ρ(RD_α(G))` holds if and only if
`α = 1 / 2`. -/
theorem Connected.eq_genReciprocalDistSpectralRadius_of_half_le_iff {G : SimpleGraph V}
    (hG : G.Connected) (hreg : ¬ IsReciprocalTransmissionRegularGraph G) {α : ℝ}
    (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) :
    α * reciprocalSignlessLapSpectralRadius G + (1 - 2 * α) * reciprocalDistSpectralRadius G =
        genReciprocalDistSpectralRadius α G ↔ α = 1 / 2 := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · by_contra hne
    have hgt_half : 1 / 2 < α := lt_of_le_of_ne hα_half (Ne.symm hne)
    have hα0 : 0 ≤ α := by linarith
    have : Nontrivial V := nontrivial_of_not_isReciprocalTransmissionRegularGraph hreg
    have hA := isHermitian_genReciprocalDistMatrix α G
    have hB : ((2 * α - 1) • reciprocalDistMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalDistMatrix G).smul (2 * α - 1))
    have hAB := eigenvalues₀_add_smul_dist_zero hα0 G hA hB
    have hA0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = genReciprocalDistSpectralRadius α G := by
      rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
        genReciprocalDistEigenvalues_def]
    have hB0 := eigenvalues₀_smul_reciprocalDist_zero G (by linarith) hB
    have hweyl_eq : (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      linarith
    obtain ⟨x, hx0, hxAB, -, hxB⟩ :=
      (isHermitian_eigenvalues₀_add_eq_iff hA hB (by dsimp; omega)).mp hweyl_eq
    rw [hAB, genReciprocalDistMatrix_add_smul_dist, Matrix.smul_mulVec, mul_smul] at hxAB
    rw [hB0, Matrix.smul_mulVec, mul_smul] at hxB
    have hxRQ : reciprocalSignlessLapMatrix G *ᵥ x =
        reciprocalSignlessLapSpectralRadius G • x :=
      smul_right_injective (V → ℝ) (by linarith) hxAB
    have hxRD : reciprocalDistMatrix G *ᵥ x = reciprocalDistSpectralRadius G • x :=
      smul_right_injective (V → ℝ) (by linarith) hxB
    have hxRD0 : genReciprocalDistMatrix 0 G *ᵥ x = genReciprocalDistSpectralRadius 0 G • x := by
      rwa [genReciprocalDistMatrix_zero, genReciprocalDistSpectralRadius_zero]
    have hx_nz : ∀ v, x v ≠ 0 :=
      forall_ne_zero_of_mulVec_eq_genReciprocalDistSpectralRadius hG le_rfl zero_lt_one hx0 hxRD0
    exact hreg (isReciprocalTransmissionRegularGraph_of_rq_rd_mulVec hx_nz hxRQ hxRD)
  · subst hhalf
    rw [genReciprocalDistSpectralRadius_half]
    ring

/-- For a connected graph that is not reciprocal transmission regular and `1 / 2 ≤ α ≤ 1`, upper
equality `ρ(RD_α(G)) = (1 - α) * ρ(RQ(G)) + (2 * α - 1) * RTr_1(G)` holds if and only if
`α = 1 / 2` or `α = 1`. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_of_half_le_iff [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) (hreg : ¬ IsReciprocalTransmissionRegularGraph G)
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G =
        (1 - α) * reciprocalSignlessLapSpectralRadius G +
          (2 * α - 1) * maxReciprocalTransmission G ↔
      α = 1 / 2 ∨ α = 1 := by
  refine ⟨fun heq ↦ ?_, fun hcase ↦ ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have hgt_half : 1 / 2 < α := lt_of_le_of_ne hα_half (Ne.symm hnot.1)
    have hlt_one : α < 1 := lt_of_le_of_ne hα1 hnot.2
    have hα0 : 0 ≤ α := by linarith
    have : Nontrivial V := nontrivial_of_not_isReciprocalTransmissionRegularGraph hreg
    have hA : ((1 - α) • reciprocalSignlessLapMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalSignlessLapMatrix G).smul (1 - α))
    have hB : ((2 * α - 1) • reciprocalTransMatrix G).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((isSymm_reciprocalTransMatrix G).smul (2 * α - 1))
    have hAB := eigenvalues₀_smul_signlessLap_add_smul_trans_zero hα0 hα1 G hA hB
    have hA0 := eigenvalues₀_smul_reciprocalSignlessLap_zero G (sub_nonneg.mpr hα1) hA
    have hB0 := eigenvalues₀_smul_reciprocalTrans_zero G (by linarith) hB
    have hweyl_eq : (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      linarith
    obtain ⟨x, hx0, hxAB, -, hxB⟩ :=
      (isHermitian_eigenvalues₀_add_eq_iff hA hB (by dsimp; omega)).mp hweyl_eq
    rw [hAB, smul_signlessLap_add_smul_trans] at hxAB
    rw [hB0, Matrix.smul_mulVec, mul_smul] at hxB
    have hx_nz : ∀ v, x v ≠ 0 :=
      forall_ne_zero_of_mulVec_eq_genReciprocalDistSpectralRadius hG hα0 hlt_one hx0 hxAB
    have hxRT : reciprocalTransMatrix G *ᵥ x = maxReciprocalTransmission G • x :=
      smul_right_injective (V → ℝ) (by linarith) hxB
    exact hreg (isReciprocalTransmissionRegularGraph_of_reciprocalTransMatrix_mulVec hx_nz hxRT)
  · rcases hcase with rfl | rfl
    · rw [genReciprocalDistSpectralRadius_half]; ring
    · rw [genReciprocalDistSpectralRadius_one]; ring

end SpectralRadiusRelations

end Papers.arxiv_2204_03787
