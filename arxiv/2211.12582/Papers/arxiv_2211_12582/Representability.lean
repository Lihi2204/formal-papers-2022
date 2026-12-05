module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iliyas Noman, Yuan Yao, "Spectral
   conditions for spherical 2-distance sets", arXiv:2211.12582,
   https://arxiv.org/abs/2211.12582, DOI: https://doi.org/10.1016/j.disc.2025.114795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12582.Defs
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euclidean and Spherical Representability Conditions

Formalization of Sections 2 and 3 (`paper.tex`, lines 30--155) of Noman and Yao,
*Spectral Conditions for Spherical Two-Distance Sets* (`arXiv:2211.12582`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2211.12582».areCongruent_isSpherical`,
  `Papers.«arxiv-2211.12582».isSpherical_image_smul`: congruence and nonzero-scaling invariance
  of sphericity.
* `Papers.«arxiv-2211.12582».schoenberg_embedding_iff`,
  `Papers.«arxiv-2211.12582».schoenberg_congruence_unique`: Schoenberg's Euclidean embedding
  criterion and congruence rigidity (Lemma 2.5).
* `Papers.«arxiv-2211.12582».pinnedMatrixB'_posSemidef_iff_cond1`,
  `Papers.«arxiv-2211.12582».isRepresentableWithRatio_iff_pinnedMatrixB'`,
  `Papers.«arxiv-2211.12582».isRepresentableWithRatio_iff_cond1_cond2`: pinned-matrix and
  symmetric characterizations of representability (Proposition 3.2).
* `Papers.«arxiv-2211.12582».pinnedNullspaceSubmodule`,
  `Papers.«arxiv-2211.12582».ker_pinnedMatrixB'_eq`,
  `Papers.«arxiv-2211.12582».disjoint_span_single_pinnedNullspace`,
  `Papers.«arxiv-2211.12582».rank_pinnedMatrixB'_eq`: nullspace and rank of `B'_G`
  (Corollary 3.3).
* `Papers.«arxiv-2211.12582».einhorn_schoenberg`: Einhorn--Schoenberg representability theorem
  (Theorem 2.4).
* `Papers.«arxiv-2211.12582».isSphericallyRepresentableWithRatio_iff_cond3_cond4`,
  `Papers.«arxiv-2211.12582».detPencilPoly_eq_zero_iff_det_eq_zero_of_cond2Bar`,
  `Papers.«arxiv-2211.12582».cond3_iff_cond3Prime_of_cond2`: spherical representability
  conditions `(3)` and `(4)` and reduction to `(3')` (Lemmas 3.4 and 3.5).
-/

namespace Papers.arxiv_2211_12582

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace

public section

/-! ### Section 1: Congruence and Scaling Preservation of Sphericity -/

private lemma norm_sub_linearCombination_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (a : ι → E) (u : E) :
    2 * ‖u - ∑ i ∈ s, w i • a i‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s,
        w i * w j * (‖u - a i‖ ^ 2 + ‖u - a j‖ ^ 2 - ‖a i - a j‖ ^ 2) := by
  have hsub : u - ∑ i ∈ s, w i • a i = ∑ i ∈ s, w i • (u - a i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [hsub, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpol : 2 * ⟪u - a i, u - a j⟫_ℝ =
      ‖u - a i‖ ^ 2 + ‖u - a j‖ ^ 2 - ‖a i - a j‖ ^ 2 := by
    have h := norm_sub_sq_real (u - a i) (u - a j)
    rw [show (u - a i) - (u - a j) = a j - a i by abel, norm_sub_rev] at h
    linarith
  have hm : 2 * (w i * (w j * ⟪u - a i, u - a j⟫_ℝ)) =
      w i * w j * (2 * ⟪u - a i, u - a j⟫_ℝ) := by ring
  rw [hm, hpol]

/-- Sphericity in Euclidean spaces is preserved by congruence of subsets (across possibly
different ambient dimensions). -/
theorem areCongruent_isSpherical {d₁ d₂ : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin d₁))} {S₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hc : S₁.AreCongruent S₂) (hsph : S₁.IsSpherical) : S₂.IsSpherical := by
  rcases (Set.areCongruent_def S₁ S₂).mp hc with ⟨e, he⟩
  by_cases hne : S₁.Nonempty
  · rcases (Set.isSpherical_iff_exists_inAffineSpan hne).mp hsph with ⟨c₁, t, hc₁, hsph₁⟩
    rw [Set.isSphericalOn_def] at hsph₁
    have hc₁' : c₁ ∈ affineSpan ℝ (Set.range (Subtype.val : S₁ → EuclideanSpace ℝ (Fin d₁))) := by
      simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hc₁
    rcases eq_affineCombination_of_mem_affineSpan hc₁' with ⟨F, w, hw, hc₁_eq⟩
    rw [Finset.affineCombination_eq_linear_combination F Subtype.val w hw] at hc₁_eq
    let c₂ : EuclideanSpace ℝ (Fin d₂) := ∑ i ∈ F, w i • (e i : EuclideanSpace ℝ (Fin d₂))
    refine (Set.isSpherical_def S₂).mpr ⟨c₂, t, ?_⟩
    rw [Set.isSphericalOn_def]
    intro y hy
    let x : S₁ := e.symm ⟨y, hy⟩
    have hy_eq : y = (e x : EuclideanSpace ℝ (Fin d₂)) := by simp [x]
    have h2 : 2 * ‖y - c₂‖ ^ 2 = 2 * ‖(x : EuclideanSpace ℝ (Fin d₁)) - c₁‖ ^ 2 := by
      rw [hy_eq, hc₁_eq]
      rw [norm_sub_linearCombination_sq F w hw (fun i : S₁ ↦ (e i : EuclideanSpace ℝ (Fin d₂)))
        (e x)]
      rw [norm_sub_linearCombination_sq F w hw (fun i : S₁ ↦ (i : EuclideanSpace ℝ (Fin d₁))) x]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hxi : ‖(e x : EuclideanSpace ℝ (Fin d₂)) - (e i : EuclideanSpace ℝ (Fin d₂))‖ =
          ‖(x : EuclideanSpace ℝ (Fin d₁)) - (i : EuclideanSpace ℝ (Fin d₁))‖ := by
        simpa only [dist_eq_norm] using (he.dist_eq x i).symm
      have hxj : ‖(e x : EuclideanSpace ℝ (Fin d₂)) - (e j : EuclideanSpace ℝ (Fin d₂))‖ =
          ‖(x : EuclideanSpace ℝ (Fin d₁)) - (j : EuclideanSpace ℝ (Fin d₁))‖ := by
        simpa only [dist_eq_norm] using (he.dist_eq x j).symm
      have hij : ‖(e i : EuclideanSpace ℝ (Fin d₂)) - (e j : EuclideanSpace ℝ (Fin d₂))‖ =
          ‖(i : EuclideanSpace ℝ (Fin d₁)) - (j : EuclideanSpace ℝ (Fin d₁))‖ := by
        simpa only [dist_eq_norm] using (he.dist_eq i j).symm
      rw [hxi, hxj, hij]
    rw [hsph₁ x.1 x.2] at h2
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hS₂ : S₂ = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
      have hx : (e.symm ⟨y, hy⟩).1 ∈ S₁ := (e.symm ⟨y, hy⟩).2
      exact (hne ▸ hx : (e.symm ⟨y, hy⟩).1 ∈ (∅ : Set (EuclideanSpace ℝ (Fin d₁))))
    rw [hS₂]
    exact (Set.isSpherical_def _).mpr ⟨0, 0, Set.isSphericalOn_empty 0 0⟩

/-- Sphericity is invariant under scalar dilation. -/
theorem isSpherical_image_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c : ℝ} (hsph : S.IsSpherical) : ((c • ·) '' S).IsSpherical := by
  rcases (Set.isSpherical_def S).mp hsph with ⟨c₀, t, hsph⟩
  rw [Set.isSphericalOn_def] at hsph
  refine (Set.isSpherical_def _).mpr ⟨c • c₀, c ^ 2 * t, ?_⟩
  rw [Set.isSphericalOn_def]
  rintro _ ⟨x, hx, rfl⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsph x hx]

/-! ### Section 2: Schoenberg's Embedding Lemma -/

private lemma schoenbergMatrix_realization_eq {m d : ℕ}
    (p : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) • schoenbergMatrix (fun i j ↦ dist (p i) (p j)) =
      (Matrix.of fun (r : Fin d) (j : Fin m) ↦ (p j.succ - p 0) r)ᵀ *
        (Matrix.of fun (r : Fin d) (j : Fin m) ↦ (p j.succ - p 0) r) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, schoenbergMatrix_apply, Matrix.mul_apply]
  simp only [transpose_apply, of_apply]
  have hinner : ∑ r : Fin d, (p i.succ - p 0) r * (p j.succ - p 0) r =
      ⟪p i.succ - p 0, p j.succ - p 0⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]
  rw [hinner]
  have hpol : 2 * ⟪p i.succ - p 0, p j.succ - p 0⟫_ℝ =
      ‖p i.succ - p 0‖ ^ 2 + ‖p j.succ - p 0‖ ^ 2 - ‖p i.succ - p j.succ‖ ^ 2 := by
    have h := norm_sub_sq_real (p i.succ - p 0) (p j.succ - p 0)
    rw [show (p i.succ - p 0) - (p j.succ - p 0) = p i.succ - p j.succ by abel] at h
    linarith
  have hdist : ∀ a b : Fin (m + 1), dist (p a) (p b) ^ 2 = ‖p a - p b‖ ^ 2 :=
    fun a b ↦ by rw [dist_eq_norm]
  rw [hdist 0 i.succ, hdist 0 j.succ, hdist i.succ j.succ, norm_sub_rev (p 0) (p i.succ),
    norm_sub_rev (p 0) (p j.succ)]
  linarith

private lemma smul_posSemidef_iff {n : Type*} {c : ℝ} (hc : 0 < c)
    (B : Matrix n n ℝ) : (c • B).PosSemidef ↔ B.PosSemidef := by
  constructor
  · intro hB
    have h : (c⁻¹ • (c • B)).PosSemidef := hB.smul (inv_nonneg.mpr hc.le)
    simpa [smul_smul, hc.ne'] using h
  · intro hB
    exact hB.smul hc.le

private lemma smul_rank_eq {m n : Type*} [Fintype n] {c : ℝ} (hc : c ≠ 0)
    (B : Matrix m n ℝ) : (c • B).rank = B.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero hc)

/-- **Schoenberg (1935)**: A symmetric nonnegative distance table with zero diagonal is realizable
by `m + 1` points in `ℝ^d` if and only if its `m × m` Schoenberg matrix is positive semidefinite
of rank at most `d`. -/
theorem schoenberg_embedding_iff {m d : ℕ} {distTable : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hnonneg : ∀ i j, 0 ≤ distTable i j) (hsymm : ∀ i j, distTable i j = distTable j i)
    (hdiag : ∀ i, distTable i i = 0) :
    (∃ p : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
        ∀ i j, dist (p i) (p j) = distTable i j) ↔
      (schoenbergMatrix distTable).PosSemidef ∧ (schoenbergMatrix distTable).rank ≤ d := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := hhalf_pos.ne'
  rw [← smul_posSemidef_iff hhalf_pos, ← smul_rank_eq hhalf_ne]
  rw [show ((1 / 2 : ℝ) • schoenbergMatrix distTable).rank ≤ d ↔
      ((1 / 2 : ℝ) • schoenbergMatrix distTable).rank ≤ Fintype.card (Fin d) by
    rw [Fintype.card_fin]]
  rw [Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self (m := Fin d)]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨Matrix.of fun (r : Fin d) (j : Fin m) ↦ (p j.succ - p 0) r, ?_⟩
    have hcongr : schoenbergMatrix distTable =
        schoenbergMatrix (fun i j ↦ dist (p i) (p j)) := by
      ext i j; simp [hp]
    rw [hcongr, schoenbergMatrix_realization_eq p, conjTranspose_eq_transpose_of_trivial]
  · rintro ⟨A, hA⟩
    let p : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
      Fin.cases 0 (fun j ↦ WithLp.toLp 2 (fun r : Fin d ↦ A r j))
    refine ⟨p, fun i j ↦ ?_⟩
    have hgram : ∀ a b : Fin m,
        ⟪p a.succ, p b.succ⟫_ℝ = (1 / 2 : ℝ) * schoenbergMatrix distTable a b := by
      intro a b
      have hinner : ⟪p a.succ, p b.succ⟫_ℝ = (Aᴴ * A) a b := by
        rw [PiLp.inner_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [p, mul_comm]
      rw [hinner, ← hA, Matrix.smul_apply, smul_eq_mul]
    have hsq : dist (p i) (p j) ^ 2 = distTable i j ^ 2 := by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [p, hdiag 0]
      · have hg := hgram j' j'
        rw [schoenbergMatrix_apply, hdiag j'.succ, real_inner_self_eq_norm_sq] at hg
        have hp0 : p 0 = 0 := by simp [p]
        rw [hp0, dist_zero_left]
        linarith
      · have hg := hgram i' i'
        rw [schoenbergMatrix_apply, hdiag i'.succ, real_inner_self_eq_norm_sq] at hg
        have hp0 : p 0 = 0 := by simp [p]
        rw [hp0, dist_zero_right, hsymm i'.succ 0]
        linarith
      · have hgii := hgram i' i'
        have hgjj := hgram j' j'
        have hgij := hgram i' j'
        rw [schoenbergMatrix_apply, hdiag i'.succ] at hgii
        rw [schoenbergMatrix_apply, hdiag j'.succ] at hgjj
        rw [schoenbergMatrix_apply] at hgij
        rw [real_inner_self_eq_norm_sq] at hgii hgjj
        rw [dist_eq_norm, norm_sub_sq_real]
        linarith
    exact (sq_eq_sq₀ dist_nonneg (hnonneg i j)).mp hsq

/-- Congruence uniqueness in Schoenberg's lemma: two distance-preserving families in `ℝ^d` are
related by an ambient affine isometry equivalence. -/
theorem schoenberg_congruence_unique {ι : Type*} [Nonempty ι] {d : ℕ}
    (p q : ι → EuclideanSpace ℝ (Fin d)) (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), ∀ i, f (p i) = q i := by
  let i₀ : ι := Classical.arbitrary ι
  have hinner : ∀ i j, ⟪p i - p i₀, p j - p i₀⟫_ℝ = ⟪q i - q i₀, q j - q i₀⟫_ℝ := by
    intro i j
    have hp := norm_sub_sq_real (p i - p i₀) (p j - p i₀)
    have hq := norm_sub_sq_real (q i - q i₀) (q j - q i₀)
    have hdp : ‖(p i - p i₀) - (p j - p i₀)‖ = dist (p i) (p j) := by
      rw [show (p i - p i₀) - (p j - p i₀) = p i - p j by abel, ← dist_eq_norm]
    have hdq : ‖(q i - q i₀) - (q j - q i₀)‖ = dist (q i) (q j) := by
      rw [show (q i - q i₀) - (q j - q i₀) = q i - q j by abel, ← dist_eq_norm]
    rw [hdp, ← dist_eq_norm, ← dist_eq_norm] at hp
    rw [hdq, ← dist_eq_norm, ← dist_eq_norm] at hq
    rw [h i j, h i i₀, h j i₀] at hp
    linarith
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner
  let f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineIsometryEquiv.vaddConst ℝ (p i₀)).symm.trans
      (e.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (q i₀)))
  refine ⟨f, fun i ↦ ?_⟩
  change AffineIsometryEquiv.vaddConst ℝ (q i₀)
      (e.toAffineIsometryEquiv ((AffineIsometryEquiv.vaddConst ℝ (p i₀)).symm (p i))) = q i
  simp only [AffineIsometryEquiv.coe_vaddConst_symm, vsub_eq_sub,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_vaddConst,
    vadd_eq_add]
  rw [he i]
  abel

/-! ### Section 3: Proposition 3.2 and Pinned-Matrix Bridges -/

private lemma pinRightMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (v : V → ℝ) (i : V) :
    (pinRightMatrix v₀ *ᵥ v) i = v i - if i = v₀ then ∑ j : V, v j else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [pinRightMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with hi
  · subst hi; simp
  · simp

private lemma pinRightMatrix_mulVec_mem {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (v : V → ℝ) : pinRightMatrix v₀ *ᵥ v ∈ onesOrthSubmodule V := by
  rw [mem_onesOrthSubmodule_iff]
  simp only [pinRightMatrix_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self]

private lemma pinRightMatrix_mulVec_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) {w : V → ℝ} (hw : w ∈ onesOrthSubmodule V) :
    pinRightMatrix v₀ *ᵥ w = w := by
  ext i
  rw [pinRightMatrix_mulVec_apply, (mem_onesOrthSubmodule_iff w).mp hw]
  simp

private lemma pinRightMatrix_mulVec_single {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) : pinRightMatrix v₀ *ᵥ Pi.single v₀ (1 : ℝ) = 0 := by
  ext i
  rw [pinRightMatrix_mulVec_apply]
  simp [Pi.single_apply]

private lemma pinnedMatrixB'_dotProduct_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) (v : V → ℝ) :
    v ⬝ᵥ (pinnedMatrixB' G v₀ k *ᵥ v) =
      (pinRightMatrix v₀ *ᵥ v) ⬝ᵥ (distMatrixB G k *ᵥ (pinRightMatrix v₀ *ᵥ v)) := by
  rw [pinnedMatrixB'_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- Positive semidefiniteness of the pinned matrix `B'_G(v₀, k)` is equivalent to
Condition `(1)`. -/
theorem pinnedMatrixB'_posSemidef_iff_cond1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    (pinnedMatrixB' G v₀ k).PosSemidef ↔ Cond1 G k := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, cond1_def]
  simp only [star_trivial, isHermitian_pinnedMatrixB', true_and]
  constructor
  · intro h w hw
    have hp := h w
    rwa [pinnedMatrixB'_dotProduct_eq, pinRightMatrix_mulVec_eq_self v₀ hw] at hp
  · intro h v
    rw [pinnedMatrixB'_dotProduct_eq]
    exact h _ (pinRightMatrix_mulVec_mem v₀ v)

private noncomputable def graphDistTable {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) (u v : V) : ℝ :=
  if u = v then 0 else if G.Adj u v then k else 1

private lemma graphDistTable_nonneg {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℝ} (hk : 0 ≤ k) (u v : V) : 0 ≤ graphDistTable G k u v := by
  dsimp [graphDistTable]
  split_ifs <;> linarith

private lemma graphDistTable_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) (u v : V) : graphDistTable G k u v = graphDistTable G k v u := by
  dsimp [graphDistTable]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu, adj_comm]

private lemma graphDistTable_diag {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) (u : V) : graphDistTable G k u u = 0 := by
  simp [graphDistTable]

private lemma pinnedMatrixB'_apply_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) (a b : V) :
    pinnedMatrixB' G v₀ k a b =
      -distMatrixB G k v₀ a - distMatrixB G k v₀ b + distMatrixB G k a b := by
  rw [pinnedMatrixB'_def, Matrix.mul_apply]
  have hr : ∀ x : V, ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a x =
      distMatrixB G k a x - distMatrixB G k v₀ x := by
    intro x
    rw [Matrix.mul_apply]
    have hsplit : ∑ y : V, (pinRightMatrix v₀)ᵀ a y * distMatrixB G k y x =
        ∑ y : V, ((if y = a then distMatrixB G k y x else 0) -
          (if y = v₀ then distMatrixB G k y x else 0)) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [transpose_apply, pinRightMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hcol : ∑ x : V, ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a x * pinRightMatrix v₀ x b =
      ∑ x : V, ((if x = b then ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a x else 0) -
        (if x = v₀ then ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a x else 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [pinRightMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero]
  have hb_sum : ∑ x : V, (if x = b then ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a x else 0) =
      ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a b := by
    simp [Finset.sum_ite_eq']
  have hv₀_sum : ∑ x : V, (if x = v₀ then ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a x else 0) =
      ((pinRightMatrix v₀)ᵀ * distMatrixB G k) a v₀ := by
    simp [Finset.sum_ite_eq']
  rw [hcol, Finset.sum_sub_distrib, hb_sum, hv₀_sum, hr b, hr v₀, distMatrixB_apply G k v₀ v₀]
  simp only [ite_true]
  have hsym_a : distMatrixB G k a v₀ = distMatrixB G k v₀ a := by
    have htr := congrFun (congrFun (distMatrixB_transpose G k) v₀) a
    simpa only [transpose_apply] using htr
  rw [hsym_a]
  ring

private lemma schoenbergMatrix_graphDistTable_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ)
    (e : Fin ((Fintype.card V - 1) + 1) ≃ V) (he : e 0 = v₀)
    (i j : Fin (Fintype.card V - 1)) :
    schoenbergMatrix (fun a b : Fin ((Fintype.card V - 1) + 1) ↦ graphDistTable G k (e a) (e b))
        i j =
      pinnedMatrixB' G v₀ k (e i.succ) (e j.succ) := by
  rw [schoenbergMatrix_apply, he, pinnedMatrixB'_apply_ne G v₀ k (e i.succ) (e j.succ)]
  have hsq_eq : ∀ x y : V, -distMatrixB G k x y = graphDistTable G k x y ^ 2 := by
    intro x y
    rw [distMatrixB_apply]
    dsimp [graphDistTable]
    by_cases hxy : x = y
    · simp [hxy]
    · by_cases hadj : G.Adj x y
      · simp [hxy, hadj]
      · simp [hxy, hadj]
  rw [show -distMatrixB G k v₀ (e i.succ) - distMatrixB G k v₀ (e j.succ) +
        distMatrixB G k (e i.succ) (e j.succ) =
      (-distMatrixB G k v₀ (e i.succ)) + (-distMatrixB G k v₀ (e j.succ)) -
        (-distMatrixB G k (e i.succ) (e j.succ)) by ring,
    hsq_eq v₀ (e i.succ), hsq_eq v₀ (e j.succ), hsq_eq (e i.succ) (e j.succ)]

private lemma pinnedMatrixB'_apply_v₀_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) (j : V) :
    pinnedMatrixB' G v₀ k v₀ j = 0 := by
  have h0 : (pinnedMatrixB' G v₀ k *ᵥ Pi.single v₀ (1 : ℝ)) j = 0 := by
    rw [pinnedMatrixB'_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      pinRightMatrix_mulVec_single, mulVec_zero, mulVec_zero, Pi.zero_apply]
  rw [← pinnedMatrixB'_transpose, transpose_apply]
  have hcol : (pinnedMatrixB' G v₀ k *ᵥ Pi.single v₀ (1 : ℝ)) j = pinnedMatrixB' G v₀ k j v₀ := by
    rw [Matrix.mulVec_single_one, col_apply]
  linarith

private lemma pinnedMatrixB'_apply_v₀_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) (i : V) :
    pinnedMatrixB' G v₀ k i v₀ = 0 := by
  rw [← pinnedMatrixB'_transpose, transpose_apply, pinnedMatrixB'_apply_v₀_left]

private lemma exists_fin_equiv_zero_eq {V : Type*} [Fintype V]
    (v₀ : V) (hcard : Fintype.card V = (Fintype.card V - 1) + 1) :
    ∃ e : Fin ((Fintype.card V - 1) + 1) ≃ V, e 0 = v₀ := by
  classical
  let e₀ : Fin ((Fintype.card V - 1) + 1) ≃ V :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin V).symm
  refine ⟨e₀.trans (Equiv.swap (e₀ 0) v₀), ?_⟩
  simp

private lemma schoenberg_posSemidef_and_rank_iff_pinnedMatrixB' {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ)
    (e : Fin ((Fintype.card V - 1) + 1) ≃ V) (he : e 0 = v₀) :
    let T : Fin ((Fintype.card V - 1) + 1) → Fin ((Fintype.card V - 1) + 1) → ℝ :=
      fun a b ↦ graphDistTable G k (e a) (e b)
    ((schoenbergMatrix T).PosSemidef ↔ (pinnedMatrixB' G v₀ k).PosSemidef) ∧
      (schoenbergMatrix T).rank = (pinnedMatrixB' G v₀ k).rank := by
  intro T
  let eqv : Fin 1 ⊕ Fin (Fintype.card V - 1) ≃ V :=
    (finSumFinEquiv (m := 1) (n := Fintype.card V - 1)).trans
      ((Fin.castOrderIso (add_comm 1 (Fintype.card V - 1))).toEquiv.trans e)
  have heqv_inl : eqv (Sum.inl 0) = v₀ := by
    change e (Fin.cast (add_comm 1 (Fintype.card V - 1)) (finSumFinEquiv (Sum.inl 0))) = v₀
    convert he using 2
    ext; simp [finSumFinEquiv_apply_left]
  have heqv_inr : ∀ i : Fin (Fintype.card V - 1), eqv (Sum.inr i) = e i.succ := by
    intro i
    change e (Fin.cast (add_comm 1 (Fintype.card V - 1)) (finSumFinEquiv (Sum.inr i))) = e i.succ
    congr 1
    ext
    simp [finSumFinEquiv_apply_right]
  let B' : Matrix (Fin 1 ⊕ Fin (Fintype.card V - 1))
      (Fin 1 ⊕ Fin (Fintype.card V - 1)) ℝ :=
    (pinnedMatrixB' G v₀ k).submatrix eqv eqv
  have hB'_psd : B'.PosSemidef ↔ (pinnedMatrixB' G v₀ k).PosSemidef := by
    constructor
    · intro h
      have h' := h.submatrix eqv.symm
      convert h' using 1
      ext i j; simp [B']
    · intro h
      exact h.submatrix eqv
  have hB'_rank : B'.rank = (pinnedMatrixB' G v₀ k).rank :=
    Matrix.rank_submatrix (pinnedMatrixB' G v₀ k) eqv eqv
  have hblock : B' = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (schoenbergMatrix T) := by
    ext i j
    rcases i with i₀ | i <;> rcases j with j₀ | j
    · fin_cases i₀; fin_cases j₀
      simp [B', heqv_inl, pinnedMatrixB'_apply_v₀_left]
    · fin_cases i₀
      simp [B', heqv_inl, pinnedMatrixB'_apply_v₀_left]
    · fin_cases j₀
      simp [B', heqv_inl, pinnedMatrixB'_apply_v₀_right]
    · simp only [B', submatrix_apply, heqv_inr, Matrix.fromBlocks_apply₂₂]
      exact (schoenbergMatrix_graphDistTable_apply G v₀ k e he i j).symm
  have hsymS : (schoenbergMatrix T).IsSymm := by
    ext i j
    simp only [transpose_apply, schoenbergMatrix_apply, T, graphDistTable_symm]
    ring
  have hpsd_block : B'.PosSemidef ↔ (schoenbergMatrix T).PosSemidef := by
    rw [hblock, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · intro ⟨_, hB⟩
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymS, fun x ↦ ?_⟩
      simpa [Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr] using hB (Sum.elim 0 x)
    · intro hS
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hS
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [Matrix.isHermitian_iff_isSymm]
        exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero rfl hsymS
      · have hdot : x ⬝ᵥ
            (fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (schoenbergMatrix T) *ᵥ x) =
            (x ∘ Sum.inr) ⬝ᵥ (schoenbergMatrix T *ᵥ (x ∘ Sum.inr)) := by
          rw [dotProduct, Fintype.sum_sum_type]
          simp [Matrix.fromBlocks_mulVec, dotProduct]
        rw [star_trivial, hdot]
        simpa only [star_trivial] using hS.2 (x ∘ Sum.inr)
  have hrank_block : B'.rank = (schoenbergMatrix T).rank := by
    rw [hblock, Matrix.rank_fromBlocks_zero, Matrix.rank_zero, zero_add]
  exact ⟨hpsd_block.symm.trans hB'_psd, hrank_block.symm.trans hB'_rank⟩

private lemma one_add_allOnesMatrix_posDef (m : ℕ) :
    (1 + allOnesMatrix (Fin m)).PosDef := by
  refine Matrix.PosDef.add_posSemidef Matrix.PosDef.one ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_allOnesMatrix (Fin m), fun x ↦ ?_⟩
  rw [star_trivial, allOnesMatrix_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : x ⬝ᵥ onesVec (Fin m) = ∑ i : Fin m, x i := by simp [dotProduct]
  rw [hdot]
  exact mul_self_nonneg _

private lemma rank_schoenberg_const_eq {m : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (schoenbergMatrix (fun a b : Fin (m + 1) ↦ if a = b then (0 : ℝ) else c)).rank = m := by
  have hmul : schoenbergMatrix (fun a b : Fin (m + 1) ↦ if a = b then (0 : ℝ) else c) =
      c ^ 2 • (1 + allOnesMatrix (Fin m)) := by
    ext i j
    rw [schoenbergMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      allOnesMatrix_apply, smul_eq_mul]
    simp only [(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.succ_inj]
    split_ifs <;> ring
  rw [hmul, smul_rank_eq (pow_ne_zero 2 hc)]
  exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr
    (one_add_allOnesMatrix_posDef m).mulVec_injective).trans (Fintype.card_fin m)

private lemma exists_adj_and_nonadj_of_rank_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} {n : ℕ} {k : ℝ}
    (hk : 1 < k) (hn : n + 2 ≤ Fintype.card V) (hrank : (pinnedMatrixB' G v₀ k).rank ≤ n) :
    (∃ u v : V, G.Adj u v) ∧ (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) := by
  have hcard : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  obtain ⟨e, he⟩ := exists_fin_equiv_zero_eq v₀ hcard
  have hrk := (schoenberg_posSemidef_and_rank_iff_pinnedMatrixB' G v₀ k e he).2
  constructor
  · by_contra hno
    push Not at hno
    have hT : (fun a b : Fin ((Fintype.card V - 1) + 1) ↦ graphDistTable G k (e a) (e b)) =
        fun a b ↦ if a = b then 0 else 1 := funext fun a ↦ funext fun b ↦ by
      dsimp [graphDistTable]
      by_cases hab : a = b <;> simp [hab, e.injective.ne, hno]
    rw [hT, rank_schoenberg_const_eq one_ne_zero] at hrk
    omega
  · by_contra hno
    push Not at hno
    have hT : (fun a b : Fin ((Fintype.card V - 1) + 1) ↦ graphDistTable G k (e a) (e b)) =
        fun a b ↦ if a = b then 0 else k := funext fun a ↦ funext fun b ↦ by
      dsimp [graphDistTable]
      by_cases hab : a = b
      · simp [hab]
      · have hne : e a ≠ e b := e.injective.ne hab
        have hadj : G.Adj (e a) (e b) := hno (e a) (e b) hne
        simp [hab, hne, hadj]
    rw [hT, rank_schoenberg_const_eq (by linarith)] at hrk
    omega

private lemma dist_smul_iso_eq_graphDistTable {V : Type*} {d : ℕ} {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] {S : Set (EuclideanSpace ℝ (Fin d))}
    {hS : S.IsTwoDistanceSet} {k : ℝ} (hr : distanceRatio hS = k)
    (iso : G ≃g associatedGraph hS) (u v : V) :
    dist ((shorterDistance hS)⁻¹ • (iso u : EuclideanSpace ℝ (Fin d)))
        ((shorterDistance hS)⁻¹ • (iso v : EuclideanSpace ℝ (Fin d))) =
      graphDistTable G k u v := by
  have hc : 0 < (shorterDistance hS)⁻¹ := inv_pos.mpr (shorterDistance_pos hS)
  have hspos : shorterDistance hS ≠ 0 := (shorterDistance_pos hS).ne'
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
  dsimp [graphDistTable]
  by_cases huv : u = v
  · simp [huv]
  · have hne_iso : iso u ≠ iso v := fun h ↦ huv (iso.injective h)
    by_cases hadj : G.Adj u v
    · have hadj' : (associatedGraph hS).Adj (iso u) (iso v) := (iso.map_rel_iff).mpr hadj
      rw [associatedGraph_adj] at hadj'
      simp only [huv, ↓reduceIte, hadj, hadj', ← hr, distanceRatio_def]
      field_simp [hspos]
    · have hnadj' : ¬ (associatedGraph hS).Adj (iso u) (iso v) :=
        fun h ↦ hadj ((iso.map_rel_iff).mp h)
      have hdist := dist_eq_shorterDistance_of_not_adj hS hne_iso hnadj'
      simp only [huv, ↓reduceIte, hadj, hdist]
      field_simp [hspos]

private lemma isRepresentableWithRatio_of_pinnedMatrixB'_core {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (n : ℕ)
    (k : ℝ) (hk : 1 < k) (hpsdB : (pinnedMatrixB' G v₀ k).PosSemidef)
    (hrankB : (pinnedMatrixB' G v₀ k).rank ≤ n)
    (hedge : ∃ u v : V, G.Adj u v) (hnedge : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) :
    IsRepresentableWithRatio G n k := by
  have hcard : Fintype.card V = (Fintype.card V - 1) + 1 := by
    have : 0 < Fintype.card V := Fintype.card_pos; omega
  obtain ⟨e, he⟩ := exists_fin_equiv_zero_eq v₀ hcard
  let T : Fin ((Fintype.card V - 1) + 1) → Fin ((Fintype.card V - 1) + 1) → ℝ :=
    fun a b ↦ graphDistTable G k (e a) (e b)
  obtain ⟨hpsd, hrank⟩ := schoenberg_posSemidef_and_rank_iff_pinnedMatrixB' G v₀ k e he
  have hnonneg : ∀ a b, 0 ≤ T a b := fun a b ↦ graphDistTable_nonneg G (by linarith) (e a) (e b)
  have hsymm : ∀ a b, T a b = T b a := fun a b ↦ graphDistTable_symm G k (e a) (e b)
  have hdiag : ∀ a, T a a = 0 := fun a ↦ graphDistTable_diag G k (e a)
  obtain ⟨p, hp⟩ := (schoenberg_embedding_iff hnonneg hsymm hdiag).mpr
    ⟨hpsd.mpr hpsdB, hrank.symm ▸ hrankB⟩
  have hinj : Function.Injective p := fun a b h ↦ by
    by_contra hab
    have hd := hp a b
    rw [h, _root_.dist_self] at hd
    have hne : e a ≠ e b := fun h' ↦ hab (e.injective h')
    dsimp [T, graphDistTable] at hd
    simp only [hne, ↓reduceIte] at hd
    split_ifs at hd <;> linarith
  let S : Set (EuclideanSpace ℝ (Fin n)) := Set.range p
  rcases hedge with ⟨u₁, v₁, hadj₁⟩
  rcases hnedge with ⟨u₂, v₂, hne₂, hnadj₂⟩
  have hd1 : dist (p (e.symm u₂)) (p (e.symm v₂)) = 1 := by
    rw [hp]; simp [T, graphDistTable, hne₂, hnadj₂]
  have hdk : dist (p (e.symm u₁)) (p (e.symm v₁)) = k := by
    rw [hp]; simp [T, graphDistTable, hadj₁.ne, hadj₁]
  have hS : S.IsTwoDistanceSet := by
    rw [Set.isTwoDistanceSet_def]
    refine ⟨1, k ^ 2, zero_lt_one, by nlinarith, ?_,
      ⟨p (e.symm u₂), ⟨_, rfl⟩, p (e.symm v₂), ⟨_, rfl⟩, ?_⟩,
      ⟨p (e.symm u₁), ⟨_, rfl⟩, p (e.symm v₁), ⟨_, rfl⟩, ?_⟩⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      have hne : e a ≠ e b := fun h' ↦ hab (congrArg p (e.injective h'))
      rw [← dist_eq_norm, hp a b]
      dsimp [T, graphDistTable]
      simp only [hne, ↓reduceIte]
      split_ifs <;> [right; left] <;> ring
    · rw [← dist_eq_norm, hd1]; ring
    · rw [← dist_eq_norm, hdk]
  have hD : S.distances = {k, 1} := by
    ext r
    simp only [Set.mem_distances_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, rfl⟩
      have hne : e a ≠ e b := fun h' ↦ hab (congrArg p (e.injective h'))
      rw [hp a b]; dsimp [T, graphDistTable]; simp only [hne, ↓reduceIte]
      split_ifs <;> [left; right] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, fun h ↦ hadj₁.ne (e.symm.injective (hinj h)), hdk⟩
      · exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, fun h ↦ hne₂ (e.symm.injective (hinj h)), hd1⟩
  obtain ⟨hs, hl⟩ := shorterDistance_and_longerDistance_eq_of_distances_eq hS hk hD
  have hratio : distanceRatio hS = k := by rw [distanceRatio_def, hl, hs, div_one]
  let f : V ≃ S := e.symm.trans (Equiv.ofInjective p hinj)
  have hf_adj : ∀ u v : V, (associatedGraph hS).Adj (f u) (f v) ↔ G.Adj u v := fun u v ↦ by
    rw [associatedGraph_adj, hl]
    change dist (p (e.symm u)) (p (e.symm v)) = k ↔ G.Adj u v
    rw [hp]; dsimp [T, graphDistTable]; simp only [Equiv.apply_symm_apply]
    split_ifs with huv hadj
    · exact ⟨fun h ↦ by linarith, fun h ↦ absurd huv h.ne⟩
    · exact ⟨fun _ ↦ hadj, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by linarith, fun h ↦ absurd h hadj⟩
  exact (isRepresentableWithRatio_def G n k).mpr
    ⟨hk, S, hS, hratio, ⟨{ toEquiv := f, map_rel_iff' := fun {u v} ↦ hf_adj u v }⟩⟩

/-- Pinned-matrix characterization of Euclidean two-distance representability in general ambient
dimension `n` with `n + 2 ≤ |V|`: a graph `G` is representable in `ℝ^n` with ratio `k` if and
only if `1 < k`, `B'_G(v₀, k) ⪰ 0`, and `rank B'_G(v₀, k) ≤ n`.

Note: the cardinality bound `n + 2 ≤ Fintype.card V` rules out degenerate graphs `G = ⊥` or
`G = ⊤` on at most `n + 1` vertices, which realize only a single nonzero distance and hence are
not two-distance sets even though `B'_G(v₀, k) ⪰ 0` and `rank B'_G ≤ n`. -/
theorem isRepresentableWithRatio_iff_pinnedMatrixB' {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) {n : ℕ}
    (hn : n + 2 ≤ Fintype.card V) (k : ℝ) :
    IsRepresentableWithRatio G n k ↔
      1 < k ∧ (pinnedMatrixB' G v₀ k).PosSemidef ∧ (pinnedMatrixB' G v₀ k).rank ≤ n := by
  have hcard : Fintype.card V = (Fintype.card V - 1) + 1 := by
    have : 0 < Fintype.card V := Fintype.card_pos; omega
  obtain ⟨e, he⟩ := exists_fin_equiv_zero_eq v₀ hcard
  let T : Fin ((Fintype.card V - 1) + 1) → Fin ((Fintype.card V - 1) + 1) → ℝ :=
    fun a b ↦ graphDistTable G k (e a) (e b)
  obtain ⟨hpsd, hrank⟩ := schoenberg_posSemidef_and_rank_iff_pinnedMatrixB' G v₀ k e he
  constructor
  · intro hrep
    rcases (isRepresentableWithRatio_def G n k).mp hrep with ⟨hk, S, hS, hr, ⟨iso⟩⟩
    refine ⟨hk, ?_⟩
    have hnonneg : ∀ a b, 0 ≤ T a b := fun a b ↦ graphDistTable_nonneg G (by linarith) (e a) (e b)
    have hsymm : ∀ a b, T a b = T b a := fun a b ↦ graphDistTable_symm G k (e a) (e b)
    have hdiag : ∀ a, T a a = 0 := fun a ↦ graphDistTable_diag G k (e a)
    have hschoen := (schoenberg_embedding_iff hnonneg hsymm hdiag).mp
      ⟨fun a ↦ (shorterDistance hS)⁻¹ • (iso (e a) : EuclideanSpace ℝ (Fin n)),
        fun a b ↦ dist_smul_iso_eq_graphDistTable hr iso (e a) (e b)⟩
    exact ⟨hpsd.mp hschoen.1, hrank ▸ hschoen.2⟩
  · rintro ⟨hk, hpsdB, hrankB⟩
    obtain ⟨hedge, hnedge⟩ := exists_adj_and_nonadj_of_rank_le G hk hn hrankB
    exact isRepresentableWithRatio_of_pinnedMatrixB'_core G v₀ n k hk hpsdB hrankB hedge hnedge

/-! ### Section 4: Nullspace and Rank of `B'_G` (Corollary 3.3) -/

/-- The subspace of vectors `w ∈ 1⊥` such that `B_G(k) w ∈ ℝ · 1`. -/
def pinnedNullspaceSubmodule {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {w ∈ onesOrthSubmodule V | ∃ γ : ℝ, distMatrixB G k *ᵥ w = γ • onesVec V}
  add_mem' {u v} hu hv := ⟨(onesOrthSubmodule V).add_mem hu.1 hv.1,
    by rcases hu.2 with ⟨γ₁, hγ₁⟩; rcases hv.2 with ⟨γ₂, hγ₂⟩
       exact ⟨γ₁ + γ₂, by rw [Matrix.mulVec_add, hγ₁, hγ₂, add_smul]⟩⟩
  zero_mem' := ⟨(onesOrthSubmodule V).zero_mem, 0, by simp⟩
  smul_mem' c {v} hv := ⟨(onesOrthSubmodule V).smul_mem c hv.1,
    by rcases hv.2 with ⟨γ, hγ⟩; exact ⟨c * γ, by rw [Matrix.mulVec_smul, hγ, smul_smul]⟩⟩

theorem pinnedNullspaceSubmodule_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) :
    (pinnedNullspaceSubmodule G k : Set (V → ℝ)) =
      {w ∈ onesOrthSubmodule V | ∃ γ : ℝ, distMatrixB G k *ᵥ w = γ • onesVec V} := by rfl

@[simp]
theorem mem_pinnedNullspaceSubmodule_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) (w : V → ℝ) :
    w ∈ pinnedNullspaceSubmodule G k ↔
      w ∈ onesOrthSubmodule V ∧ ∃ γ : ℝ, distMatrixB G k *ᵥ w = γ • onesVec V := by rfl

/-- Nullspace decomposition of `B'_G(v₀, k)`: `ker B'_G(v₀, k) = span{e_{v₀}} ⊔ S`, where `S` is
`pinnedNullspaceSubmodule G k`. -/
theorem ker_pinnedMatrixB'_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    LinearMap.ker (pinnedMatrixB' G v₀ k).mulVecLin =
      Submodule.span ℝ {Pi.single v₀ (1 : ℝ)} ⊔ pinnedNullspaceSubmodule G k := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_sup,
    Submodule.mem_span_singleton, mem_pinnedNullspaceSubmodule_iff]
  constructor
  · intro hv
    have hpin : (pinRightMatrix v₀)ᵀ *ᵥ (distMatrixB G k *ᵥ (pinRightMatrix v₀ *ᵥ v)) = 0 := by
      rwa [pinnedMatrixB'_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hv
    let w := pinRightMatrix v₀ *ᵥ v
    have hw_orth : w ∈ onesOrthSubmodule V := pinRightMatrix_mulVec_mem v₀ v
    let γ : ℝ := (distMatrixB G k *ᵥ w) v₀
    have hw_mul : distMatrixB G k *ᵥ w = γ • onesVec V := by
      ext i
      have hi := congrFun hpin i
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hi
      have h1 : ∑ j : V, (pinRightMatrix v₀)ᵀ i j * (distMatrixB G k *ᵥ w) j =
          ∑ j : V, ((if i = j then (distMatrixB G k *ᵥ w) j else 0) -
            (if v₀ = j then (distMatrixB G k *ᵥ w) j else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [transpose_apply, pinRightMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
            eq_comm]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq] at hi
      simp only [Finset.mem_univ, ↓reduceIte] at hi
      simp [γ, sub_eq_zero.mp hi]
    refine ⟨(∑ j : V, v j) • Pi.single v₀ (1 : ℝ), ⟨_, rfl⟩, w, ⟨hw_orth, γ, hw_mul⟩, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, w,
      pinRightMatrix_mulVec_apply]
    split_ifs with hi <;> [subst hi; skip] <;> simp
  · rintro ⟨_, ⟨α, rfl⟩, w, ⟨hw_orth, γ, hw_mul⟩, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, pinnedMatrixB'_def, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, pinRightMatrix_mulVec_single, mulVec_zero, mulVec_zero,
      smul_zero, zero_add, ← mulVec_mulVec, ← mulVec_mulVec,
      pinRightMatrix_mulVec_eq_self v₀ hw_orth, hw_mul]
    ext i
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ j : V, (pinRightMatrix v₀)ᵀ i j * (γ • onesVec V) j =
        ∑ j : V, ((if i = j then γ else 0) - (if v₀ = j then γ else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [transpose_apply, pinRightMatrix_apply, Pi.smul_apply, onesVec_apply,
          smul_eq_mul, mul_one, sub_mul, ite_mul, one_mul, zero_mul, eq_comm]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp

/-- The span of `e_{v₀}` is disjoint from `pinnedNullspaceSubmodule G k`. -/
theorem disjoint_span_single_pinnedNullspace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    Disjoint (Submodule.span ℝ {Pi.single v₀ (1 : ℝ)}) (pinnedNullspaceSubmodule G k) := by
  rw [Submodule.disjoint_def]
  intro w hw₁ hw₂
  rcases Submodule.mem_span_singleton.mp hw₁ with ⟨α, rfl⟩
  rw [mem_pinnedNullspaceSubmodule_iff, mem_onesOrthSubmodule_iff] at hw₂
  have hα : α = 0 := by simpa [Pi.single_apply] using hw₂.1
  simp [hα]

/-- Rank formula for `B'_G(v₀, k)`: `rank B'_G(v₀, k) = (|V| - 1) - dim S`. -/
theorem rank_pinnedMatrixB'_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    (pinnedMatrixB' G v₀ k).rank =
      (Fintype.card V - 1) - Module.finrank ℝ (pinnedNullspaceSubmodule G k) := by
  have hrk := (pinnedMatrixB' G v₀ k).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrk
  have hrank : (pinnedMatrixB' G v₀ k).rank =
      Module.finrank ℝ (LinearMap.range (pinnedMatrixB' G v₀ k).mulVecLin) := rfl
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {(Pi.single v₀ (1 : ℝ) : V → ℝ)}) (pinnedNullspaceSubmodule G k)
  have hne : (Pi.single v₀ (1 : ℝ) : V → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 v₀; simp at h1
  rw [(disjoint_span_single_pinnedNullspace G v₀ k).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hne] at hs
  rw [← hrank, ker_pinnedMatrixB'_eq G v₀ k, hs] at hrk
  omega

/-- Symmetric characterization of representability: a graph `G` on `d + 2` vertices is
representable in `ℝ^d` with ratio `k` if and only if `1 < k`, `Cond1 G k`, and `Cond2 G k`. -/
theorem isRepresentableWithRatio_iff_cond1_cond2 {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) :
    IsRepresentableWithRatio G d k ↔ 1 < k ∧ Cond1 G k ∧ Cond2 G k := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  rw [isRepresentableWithRatio_iff_pinnedMatrixB' G v₀ (n := d) (by omega) k,
    pinnedMatrixB'_posSemidef_iff_cond1, rank_pinnedMatrixB'_eq, hcard]
  have hsub : d + 2 - 1 - Module.finrank ℝ (pinnedNullspaceSubmodule G k) ≤ d ↔
      0 < Module.finrank ℝ (pinnedNullspaceSubmodule G k) := by omega
  rw [hsub, Module.finrank_pos_iff_exists_ne_zero, cond2_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨w, hw⟩, hw0⟩
    rw [mem_pinnedNullspaceSubmodule_iff] at hw
    exact ⟨w, hw.1, fun h ↦ hw0 (Subtype.ext h), hw.2⟩
  · rintro ⟨w, hw1, hw0, hmul⟩
    exact ⟨⟨w, (mem_pinnedNullspaceSubmodule_iff G k w).mpr ⟨hw1, hmul⟩⟩,
      fun h ↦ hw0 (congrArg Subtype.val h)⟩

/-! ### Section 5: Einhorn--Schoenberg Representability Theorem (Theorem 2.4) -/

private noncomputable def onesOrthEuclLocal (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  (onesOrthSubmodule V).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap

private lemma mem_onesOrthEuclLocal_iff {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    x ∈ onesOrthEuclLocal V ↔ x.ofLp ∈ onesOrthSubmodule V := by
  rw [onesOrthEuclLocal, Submodule.mem_map]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩

private lemma finrank_onesOrthEuclLocal {V : Type*} [Fintype V] [Nonempty V] :
    Module.finrank ℝ (onesOrthEuclLocal V) = Fintype.card V - 1 := by
  classical
  let f : EuclideanSpace ℝ V →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ v : V, x v
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker f = onesOrthEuclLocal V := by
    ext x; rw [LinearMap.mem_ker, mem_onesOrthEuclLocal_iff, mem_onesOrthSubmodule_iff]; rfl
  have hsurj : Function.Surjective f := fun r ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨WithLp.toLp 2 (Pi.single v₀ r), by simp [f]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace, hker] at hdim
  omega

private noncomputable def onesOrthAdjEnd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    onesOrthEuclLocal V →ₗ[ℝ] onesOrthEuclLocal V :=
  (onesOrthEuclLocal V).orthogonalProjectionOnto.toLinearMap.comp
    ((G.adjMatrix ℝ).toEuclideanLin.comp (onesOrthEuclLocal V).subtype)

private lemma onesOrthAdjEnd_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (onesOrthAdjEnd G).IsSymmetric := fun u v ↦ by
  have hsymm : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  change ⟪(onesOrthEuclLocal V).orthogonalProjectionOnto
      ((G.adjMatrix ℝ).toEuclideanLin u.1), v⟫_ℝ =
    ⟪u, (onesOrthEuclLocal V).orthogonalProjectionOnto
      ((G.adjMatrix ℝ).toEuclideanLin v.1)⟫_ℝ
  rw [(onesOrthEuclLocal V).inner_orthogonalProjectionOnto_eq_of_mem_right,
    (onesOrthEuclLocal V).inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hsymm u.1 v.1

private lemma inner_onesOrthAdjEnd_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : onesOrthEuclLocal V) :
    ⟪onesOrthAdjEnd G u, u⟫_ℝ = u.1.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ u.1.ofLp) := by
  change ⟪(onesOrthEuclLocal V).orthogonalProjectionOnto
      ((G.adjMatrix ℝ).toEuclideanLin u.1), u⟫_ℝ = _
  rw [(onesOrthEuclLocal V).inner_orthogonalProjectionOnto_eq_of_mem_right,
    Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma onesOrthAdjEnd_eq_smul_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : onesOrthEuclLocal V) (m : ℝ) :
    onesOrthAdjEnd G u = m • u ↔
      ∃ γ : ℝ, (m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ u.1.ofLp = γ • onesVec V := by
  let P := onesOrthEuclLocal V
  have hP_proj : P.orthogonalProjectionOnto ((G.adjMatrix ℝ).toEuclideanLin u.1) = m • u ↔
      (G.adjMatrix ℝ).toEuclideanLin u.1 - m • u.1 ∈ Pᗮ := by
    constructor
    · intro h
      have horth : (G.adjMatrix ℝ).toEuclideanLin u.1 - P.starProjection
          ((G.adjMatrix ℝ).toEuclideanLin u.1) ∈ Pᗮ :=
        P.sub_starProjection_mem_orthogonal _
      rwa [Submodule.starProjection_apply, h, Submodule.coe_smul] at horth
    · intro h
      have h0 := P.orthogonalProjectionOnto_apply_of_mem_orthogonal h
      rw [map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        sub_eq_zero] at h0
      exact h0
  have horth_iff : ∀ z : EuclideanSpace ℝ V,
      z ∈ Pᗮ ↔ ∃ γ : ℝ, z.ofLp = γ • onesVec V := fun z ↦ by
    constructor
    · intro hz
      by_cases hV : Nonempty V
      · obtain ⟨v₀⟩ := hV
        refine ⟨z.ofLp v₀, ?_⟩
        ext v
        by_cases hv : v = v₀
        · subst hv; simp
        · let x : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single v (1 : ℝ) - Pi.single v₀ 1)
          have hx_mem : x ∈ P := by
            rw [mem_onesOrthEuclLocal_iff, mem_onesOrthSubmodule_iff]
            simp [x, Finset.sum_sub_distrib]
          have hzx : ⟪x, z⟫_ℝ = 0 := (Submodule.mem_orthogonal P z).mp hz x hx_mem
          rw [PiLp.inner_apply] at hzx
          have hsum : ∑ i : V, ⟪x.ofLp i, z.ofLp i⟫_ℝ = z.ofLp v - z.ofLp v₀ := by
            simp only [x, RCLike.inner_apply, conj_trivial, Pi.sub_apply, Pi.single_apply]
            have h1 : ∀ i : V, z.ofLp i * ((if i = v then (1 : ℝ) else 0) -
                if i = v₀ then 1 else 0) =
                (if v = i then z.ofLp i else 0) - if v₀ = i then z.ofLp i else 0 := fun i ↦ by
              simp only [eq_comm]; split_ifs <;> ring
            simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hzx' : z.ofLp v - z.ofLp v₀ = 0 := hsum.symm.trans hzx
          simp [sub_eq_zero.mp hzx']
      · rw [not_nonempty_iff] at hV
        exact ⟨0, funext fun v ↦ IsEmpty.elim hV v⟩
    · rintro ⟨γ, hγ⟩
      rw [Submodule.mem_orthogonal]
      intro x hx
      have hx_sum : ∑ v : V, x.ofLp v = 0 :=
        (mem_onesOrthSubmodule_iff _).mp ((mem_onesOrthEuclLocal_iff x).mp hx)
      rw [PiLp.inner_apply]
      have hsum : ∑ v : V, ⟪x v, z v⟫_ℝ = γ * ∑ v : V, x.ofLp v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hzv : z v = γ := by simpa using congrFun hγ v
        rw [hzv, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hsum, hx_sum, mul_zero]
  change P.orthogonalProjectionOnto ((G.adjMatrix ℝ).toEuclideanLin u.1) = m • u ↔ _
  rw [hP_proj, horth_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨-γ, ?_⟩
    ext v
    have hv := congrFun hγ v
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.toLpLin_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hv
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one]
    linarith
  · rintro ⟨γ, hγ⟩
    refine ⟨-γ, ?_⟩
    ext v
    have hv := congrFun hγ v
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one] at hv
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.toLpLin_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    linarith

private lemma inner_onesOrthAdjEnd_le_maxEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : onesOrthEuclLocal V) :
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let _ : NeZero (Fintype.card V - 1) := ⟨by omega⟩
    let hT := onesOrthAdjEnd_isSymmetric G
    let hdim := finrank_onesOrthEuclLocal (V := V)
    ⟪onesOrthAdjEnd G u, u⟫_ℝ ≤ hT.eigenvalues hdim ⟨0, by omega⟩ * ‖u‖ ^ 2 := by
  intro _ _ hT hdim
  let b := hT.eigenvectorBasis hdim
  let μ₁ := hT.eigenvalues hdim ⟨0, by omega⟩
  have hdiag := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hdim u
  rw [RCLike.re_to_real] at hdiag
  rw [hdiag]
  have hnorm : μ₁ * ‖u‖ ^ 2 = ∑ i : Fin (Fintype.card V - 1), μ₁ * ‖b.repr u i‖ ^ 2 := by
    have hsq : ∑ i : Fin (Fintype.card V - 1), ‖b.repr u i‖ ^ 2 = ‖u‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right u
    rw [← hsq, Finset.mul_sum]
  rw [hnorm]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact hT.eigenvalues_antitone hdim (Fin.zero_le i)

private lemma cond1_and_cond2_iff_eq_maxEigenvalue_local {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℝ} (hk : 1 < k) :
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let _ : NeZero (Fintype.card V - 1) := ⟨by omega⟩
    let hT := onesOrthAdjEnd_isSymmetric G
    let hdim := finrank_onesOrthEuclLocal (V := V)
    Cond1 G k ∧ Cond2 G k ↔
      1 / (k ^ 2 - 1) = hT.eigenvalues hdim ⟨0, by omega⟩ := by
  intro _ _ hT hdim
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  let m : ℝ := 1 / (k ^ 2 - 1)
  let b := hT.eigenvectorBasis hdim
  let μ₁ : ℝ := hT.eigenvalues hdim ⟨0, by omega⟩
  have hB_quad : ∀ w : V → ℝ, w ∈ onesOrthSubmodule V →
      w ⬝ᵥ (distMatrixB G k *ᵥ w) =
        (k ^ 2 - 1) * (m * (w ⬝ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w)) := fun w hw ↦ by
    rw [distMatrixB_eq, sub_mulVec, sub_mulVec, one_mulVec,
      allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw, sub_zero, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hm : (k ^ 2 - 1) * m = 1 := mul_one_div_cancel hk2.ne'
    calc w ⬝ᵥ w - (k ^ 2 - 1) * (w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w))
        = (k ^ 2 - 1) * m * (w ⬝ᵥ w) - (k ^ 2 - 1) * (w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w)) := by
            rw [hm, one_mul]
      _ = (k ^ 2 - 1) * (m * (w ⬝ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w)) := by ring
  have hB_mulVec : ∀ w : V → ℝ, w ∈ onesOrthSubmodule V →
      distMatrixB G k *ᵥ w =
        (k ^ 2 - 1) • ((m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w) := fun w hw ↦ by
    rw [distMatrixB_eq, sub_mulVec, sub_mulVec, one_mulVec,
      allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw, sub_zero, smul_mulVec, sub_mulVec,
      smul_mulVec, one_mulVec, smul_sub, smul_smul, mul_one_div_cancel hk2.ne', one_smul]
  have hcond1_iff : Cond1 G k ↔ μ₁ ≤ m := by
    rw [cond1_def]
    constructor
    · intro h1
      let u₀ : onesOrthEuclLocal V := b ⟨0, by omega⟩
      have hu₀_norm : ‖u₀‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
      have hu₀_mem : u₀.1.ofLp ∈ onesOrthSubmodule V := (mem_onesOrthEuclLocal_iff _).mp u₀.2
      have h1u := h1 u₀.1.ofLp hu₀_mem
      rw [hB_quad u₀.1.ofLp hu₀_mem] at h1u
      have hsub : 0 ≤ m * (u₀.1.ofLp ⬝ᵥ u₀.1.ofLp) -
          u₀.1.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₀.1.ofLp) :=
        (mul_nonneg_iff_of_pos_left hk2).mp h1u
      have hdot : u₀.1.ofLp ⬝ᵥ u₀.1.ofLp = ‖u₀‖ ^ 2 := by
        rw [← Submodule.norm_coe u₀, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have heig : onesOrthAdjEnd G u₀ = μ₁ • u₀ := hT.apply_eigenvectorBasis hdim ⟨0, by omega⟩
      have hray : u₀.1.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₀.1.ofLp) = μ₁ * ‖u₀‖ ^ 2 := by
        rw [← inner_onesOrthAdjEnd_eq, heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hdot, hray, hu₀_norm, one_pow, mul_one, mul_one] at hsub
      linarith
    · intro hmu w hw
      let u : onesOrthEuclLocal V := ⟨WithLp.toLp 2 w, (mem_onesOrthEuclLocal_iff _).mpr hw⟩
      have hdot : w ⬝ᵥ w = ‖u‖ ^ 2 := by
        rw [← Submodule.norm_coe u, EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, sq]
      rw [hB_quad w hw, hdot, ← inner_onesOrthAdjEnd_eq G u]
      refine mul_nonneg hk2.le ?_
      have h1 := inner_onesOrthAdjEnd_le_maxEigenvalue hcard G u
      have h2 : μ₁ * ‖u‖ ^ 2 ≤ m * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hmu (sq_nonneg _)
      linarith
  rw [hcond1_iff]
  constructor
  · rintro ⟨hle, h2⟩
    rcases (cond2_def G k).mp h2 with ⟨w, hw_mem, hw_ne, γ, hγ⟩
    let u : onesOrthEuclLocal V := ⟨WithLp.toLp 2 w, (mem_onesOrthEuclLocal_iff _).mpr hw_mem⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne (congrArg (fun z : onesOrthEuclLocal V ↦ z.1.ofLp) h0)
    have hu_eig : onesOrthAdjEnd G u = m • u := by
      rw [onesOrthAdjEnd_eq_smul_iff]
      refine ⟨γ / (k ^ 2 - 1), ?_⟩
      have hw' := hB_mulVec w hw_mem
      rw [hγ] at hw'
      have hmul := congrArg ((1 / (k ^ 2 - 1) : ℝ) • ·) hw'
      rw [smul_smul, smul_smul, one_div_mul_cancel hk2.ne', one_smul] at hmul
      change (m • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ w = (γ / (k ^ 2 - 1)) • onesVec V
      simpa [div_eq_mul_inv, mul_comm] using hmul.symm
    have hray : ⟪onesOrthAdjEnd G u, u⟫_ℝ = m * ‖u‖ ^ 2 := by
      rw [hu_eig, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hge : m * ‖u‖ ^ 2 ≤ μ₁ * ‖u‖ ^ 2 :=
      hray ▸ inner_onesOrthAdjEnd_le_maxEigenvalue hcard G u
    exact le_antisymm (le_of_mul_le_mul_right hge hnorm_pos) hle
  · intro hm_eq
    refine ⟨hm_eq.symm.le, (cond2_def G k).mpr ?_⟩
    let u₀ : onesOrthEuclLocal V := b ⟨0, by omega⟩
    have hu₀_norm : ‖u₀‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
    have hu₀_ne : u₀.1.ofLp ≠ 0 := fun h0 ↦ by
      have hn0 : ‖u₀‖ = 0 := by
        rw [← Submodule.norm_coe u₀, show u₀.1 = 0 from WithLp.ofLp_injective 2 h0, norm_zero]
      linarith
    have heig : onesOrthAdjEnd G u₀ = m • u₀ := by
      change onesOrthAdjEnd G u₀ = (1 / (k ^ 2 - 1)) • u₀
      rw [hm_eq]
      exact hT.apply_eigenvectorBasis hdim ⟨0, by omega⟩
    obtain ⟨γ, hγ⟩ := (onesOrthAdjEnd_eq_smul_iff G u₀ m).mp heig
    have hu₀_mem : u₀.1.ofLp ∈ onesOrthSubmodule V := (mem_onesOrthEuclLocal_iff _).mp u₀.2
    refine ⟨u₀.1.ofLp, hu₀_mem, hu₀_ne, (k ^ 2 - 1) * γ, ?_⟩
    rw [hB_mulVec _ hu₀_mem, hγ, smul_smul]

/-- **Einhorn--Schoenberg (1966)**: Let `G` be a graph on `d + 2` vertices. If `G` is complete
multipartite, then `G` is not representable in `ℝ^d` for any `k > 1`; if `G` is not complete
multipartite, then there exists a unique `k > 1` for which `G` is representable in `ℝ^d` with
ratio `k`. -/
theorem einhorn_schoenberg {V : Type*} [Fintype V] {d : ℕ} (hcard : Fintype.card V = d + 2)
    (G : SimpleGraph V) :
    (G.IsCompleteMultipartite → ∀ k : ℝ, ¬ IsRepresentableWithRatio G d k) ∧
      (¬ G.IsCompleteMultipartite → ∃! k : ℝ, IsRepresentableWithRatio G d k) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : NeZero (Fintype.card V - 1) := ⟨by omega⟩
  let hT := onesOrthAdjEnd_isSymmetric G
  let hdim := finrank_onesOrthEuclLocal (V := V)
  let b := hT.eigenvectorBasis hdim
  let μ₁ : ℝ := hT.eigenvalues hdim ⟨0, by omega⟩
  have hrep_iff : ∀ k : ℝ, IsRepresentableWithRatio G d k ↔ 1 < k ∧ 1 / (k ^ 2 - 1) = μ₁ :=
    fun k ↦ by
      rw [isRepresentableWithRatio_iff_cond1_cond2 hcard G k]
      exact ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨hk, (cond1_and_cond2_iff_eq_maxEigenvalue_local hcard G hk).mp
          ⟨h1, h2⟩⟩,
        fun ⟨hk, hm⟩ ↦ ⟨hk, (cond1_and_cond2_iff_eq_maxEigenvalue_local hcard G hk).mpr hm⟩⟩
  constructor
  · intro hcmp k hrep
    rw [hrep_iff] at hrep
    rcases hrep with ⟨hk, _⟩
    let u₀ : onesOrthEuclLocal V := b ⟨0, by omega⟩
    have hu₀_norm : ‖u₀‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
    have hu₀_mem : u₀.1.ofLp ∈ onesOrthSubmodule V := (mem_onesOrthEuclLocal_iff _).mp u₀.2
    let w := u₀.1.ofLp
    have hw_sum : ∑ v : V, w v = 0 := (mem_onesOrthSubmodule_iff _).mp hu₀_mem
    have hdot_le : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) ≤ 0 := by
      let S := hcmp.setoid
      have hadj_iff : ∀ u v : V, G.Adj u v ↔ Quotient.mk S u ≠ Quotient.mk S v := fun u v ↦ by
        rw [ne_eq, Quotient.eq]; change G.Adj u v ↔ ¬ (¬ G.Adj u v); rw [not_not]
      have hlhs : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
          ∑ u : V, ∑ v : V, if Quotient.mk S u ≠ Quotient.mk S v then w u * w v else 0 := by
        simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, hadj_iff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      have hsq : (∑ u : V, w u) ^ 2 = ∑ u : V, ∑ v : V, w u * w v := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
      have hpart : ∑ c : Quotient S,
            (∑ u ∈ Finset.univ.filter (fun u : V ↦ Quotient.mk S u = c), w u) ^ 2 =
          ∑ u : V, ∑ v : V, if Quotient.mk S u = Quotient.mk S v then w u * w v else 0 := by
        have hstep : ∀ c : Quotient S,
            (∑ u ∈ Finset.univ.filter (fun u : V ↦ Quotient.mk S u = c), w u) ^ 2 =
              ∑ u : V, ∑ v : V,
                if Quotient.mk S u = c ∧ Quotient.mk S v = c then w u * w v else 0 := fun c ↦ by
          rw [sq, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          by_cases hu : Quotient.mk S u = c
          · simp only [hu, true_and, ↓reduceIte]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
          · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : Quotient.mk S u = Quotient.mk S v
        · simp [huv]
        · simp only [huv, ↓reduceIte]
          exact Finset.sum_eq_zero fun c _ ↦ by
            by_cases hc : Quotient.mk S u = c ∧ Quotient.mk S v = c
            · exact absurd (hc.1.trans hc.2.symm) huv
            · simp [hc]
      have hquad : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
          (∑ u : V, w u) ^ 2 -
            ∑ c : Quotient S, (∑ u ∈ Finset.univ.filter (fun u : V ↦ Quotient.mk S u = c),
              w u) ^ 2 := by
        rw [hlhs, hsq, hpart, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : Quotient.mk S u = Quotient.mk S v <;> simp [h]
      rw [hquad, hw_sum, zero_pow two_ne_zero, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun c _ ↦ sq_nonneg _
    have hray : u₀.1.ofLp ⬝ᵥ (G.adjMatrix ℝ *ᵥ u₀.1.ofLp) = μ₁ * ‖u₀‖ ^ 2 := by
      have heig : onesOrthAdjEnd G u₀ = μ₁ • u₀ := hT.apply_eigenvectorBasis hdim ⟨0, by omega⟩
      rw [← inner_onesOrthAdjEnd_eq, heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmu_le : μ₁ ≤ 0 := by
      rw [hu₀_norm, one_pow, mul_one] at hray
      change w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = μ₁ at hray
      linarith
    have hm_pos : 0 < 1 / (k ^ 2 - 1) := div_pos zero_lt_one (by nlinarith)
    linarith
  · intro hncmp
    obtain ⟨v, w₁, w₂, hP3⟩ := G.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hncmp
    have hv1 : v ≠ w₁ := hP3.ne_fst
    have hv2 : v ≠ w₂ := hP3.ne_snd
    let x : V → ℝ := Pi.single w₁ 1 + Pi.single w₂ 1 - (2 : ℝ) • Pi.single v 1
    have hx_mem : x ∈ onesOrthSubmodule V := by
      rw [mem_onesOrthSubmodule_iff]
      simp only [x, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      norm_num
    let ux : onesOrthEuclLocal V := ⟨WithLp.toLp 2 x, (mem_onesOrthEuclLocal_iff _).mpr hx_mem⟩
    have hx_ne : ux ≠ 0 := fun h0 ↦ by
      have hv0 := congrArg (fun z : onesOrthEuclLocal V ↦ z.1.ofLp v) h0
      simp [ux, x, hv1, hv2] at hv0
    have hnorm_pos : 0 < ‖ux‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    have hx_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 := by
      have hdot : ∀ a b : V, (Pi.single a (1 : ℝ) : V → ℝ) ⬝ᵥ
          (G.adjMatrix ℝ *ᵥ Pi.single b 1) = if G.Adj a b then 1 else 0 := fun a b ↦ by
        rw [Matrix.mulVec_single, single_dotProduct, one_mul]
        simp [Matrix.col_apply, adjMatrix_apply]
      simp only [x, sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_sub, mulVec_add,
        mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, hdot, G.loopless.irrefl,
        ↓reduceIte, hP3.adj, hP3.adj.symm, hP3.not_adj_fst, hP3.not_adj_snd,
        show ¬ G.Adj w₁ v from fun h ↦ hP3.not_adj_fst h.symm,
        show ¬ G.Adj w₂ v from fun h ↦ hP3.not_adj_snd h.symm]
      norm_num
    have hle_mu := inner_onesOrthAdjEnd_le_maxEigenvalue hcard G ux
    rw [inner_onesOrthAdjEnd_eq] at hle_mu
    change x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ μ₁ * ‖ux‖ ^ 2 at hle_mu
    rw [hx_quad] at hle_mu
    have hmu_pos : 0 < μ₁ := by nlinarith
    let k₀ : ℝ := Real.sqrt (1 / μ₁ + 1)
    have hk₀_gt1 : 1 < k₀ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [div_pos one_pos hmu_pos])
    have hk₀_sq : k₀ ^ 2 - 1 = 1 / μ₁ := by
      have h := Real.sq_sqrt (show 0 ≤ 1 / μ₁ + 1 by positivity)
      linarith
    have hk₀_inv : 1 / (k₀ ^ 2 - 1) = μ₁ := by rw [hk₀_sq, one_div_one_div]
    refine ⟨k₀, (hrep_iff k₀).mpr ⟨hk₀_gt1, hk₀_inv⟩, fun k hk ↦ ?_⟩
    change IsRepresentableWithRatio G d k at hk
    rw [hrep_iff] at hk
    have hsq_eq : k ^ 2 - 1 = k₀ ^ 2 - 1 := by
      have hdiv : 1 / (k ^ 2 - 1) = 1 / (k₀ ^ 2 - 1) := hk.2.trans hk₀_inv.symm
      exact one_div_one_div (k ^ 2 - 1) ▸ one_div_one_div (k₀ ^ 2 - 1) ▸ congrArg (1 / ·) hdiv
    exact (sq_eq_sq₀ (by linarith [hk.1]) (by linarith [hk₀_gt1])).mp (by linarith)

/-! ### Section 6: Spherical Representability (Lemmas 3.4 and 3.5) -/

private lemma schoenberg_cone_matrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (e : Fin (Fintype.card V) ≃ V) :
    let m := Fintype.card V
    let T : Fin (m + 1) → Fin (m + 1) → ℝ :=
      Fin.cases (Fin.cases 0 (fun _ ↦ Real.sqrt (r / 2)))
        (fun i ↦ Fin.cases (Real.sqrt (r / 2)) (fun j ↦ graphDistTable G k (e i) (e j)))
    schoenbergMatrix T = (r • allOnesMatrix V + distMatrixB G k).submatrix e e := by
  intro m T
  ext i j
  rw [schoenbergMatrix_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one]
  have ht0i : T 0 i.succ = Real.sqrt (r / 2) := by simp [T]
  have ht0j : T 0 j.succ = Real.sqrt (r / 2) := by simp [T]
  have htij : T i.succ j.succ = graphDistTable G k (e i) (e j) := by simp [T]
  have hsq : Real.sqrt (r / 2) ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
  rw [ht0i, ht0j, htij, hsq, distMatrixB_apply]
  dsimp [graphDistTable]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : e i ≠ e j := e.injective.ne hij
    simp only [hne, ↓reduceIte]
    split_ifs <;> ring

private lemma schoenberg_cone_table_symm_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℝ} (hk : 0 ≤ k) (r : ℝ)
    (e : Fin (Fintype.card V) ≃ V) :
    let m := Fintype.card V
    let T : Fin (m + 1) → Fin (m + 1) → ℝ :=
      Fin.cases (Fin.cases 0 (fun _ ↦ Real.sqrt (r / 2)))
        (fun i ↦ Fin.cases (Real.sqrt (r / 2)) (fun j ↦ graphDistTable G k (e i) (e j)))
    (∀ a b, 0 ≤ T a b) ∧ (∀ a b, T a b = T b a) ∧ (∀ a, T a a = 0) := by
  intro m T
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> dsimp [T]
    · exact le_rfl
    · positivity
    · positivity
    · exact graphDistTable_nonneg G hk _ _
  · refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
      simp [T, graphDistTable_symm]
  · refine Fin.cases ?_ (fun i ↦ ?_) a <;> simp [T, graphDistTable_diag]

/-- Pencil-determinant and eventual positive-semidefiniteness characterization: if a graph `G` on
`d + 2` vertices is representable in `ℝ^d` with ratio `k`, then it is spherically representable in
`ℝ^d` with ratio `k` if and only if `Cond3 G k` and `Cond4 G k` hold. -/
theorem isSphericallyRepresentableWithRatio_iff_cond3_cond4 {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℝ} (hrep : IsRepresentableWithRatio G d k) :
    IsSphericallyRepresentableWithRatio G d k ↔ Cond3 G k ∧ Cond4 G k := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hk : 1 < k := ((isRepresentableWithRatio_def G d k).mp hrep).1
  constructor
  · intro hsph_rep
    rcases (isSphericallyRepresentableWithRatio_def G d k).mp hsph_rep with
      ⟨_, S₁, hS₁, hsph₁, hr₁, ⟨iso₁⟩⟩
    rcases (Set.isSpherical_def S₁).mp hsph₁ with ⟨c₁, t₁, hs₁⟩
    rw [Set.isSphericalOn_def] at hs₁
    let α : ℝ := (shorterDistance hS₁)⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (shorterDistance_pos hS₁)
    let q : Fin (Fintype.card V) → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ α • (iso₁ (e i) : EuclideanSpace ℝ (Fin d))
    let c' : EuclideanSpace ℝ (Fin d) := α • c₁
    let t' : ℝ := α ^ 2 * t₁
    have hq_sphere : ∀ i : Fin (Fintype.card V), ‖q i - c'‖ ^ 2 = t' := fun i ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow, hs₁ _ (iso₁ (e i)).2]
    have ht'_nonneg : 0 ≤ t' := by
      rw [← hq_sphere ⟨0, by omega⟩]
      exact sq_nonneg _
    have hq_dist : ∀ i j : Fin (Fintype.card V),
        dist (q i) (q j) = graphDistTable G k (e i) (e j) :=
      fun i j ↦ dist_smul_iso_eq_graphDistTable hr₁ iso₁ (e i) (e j)
    let r₀ : ℝ := 2 * t' + 1
    have hr_embed : ∀ r : ℝ, r₀ ≤ r →
        (r • allOnesMatrix V + distMatrixB G k).PosSemidef ∧
          (r • allOnesMatrix V + distMatrixB G k).rank ≤ d + 1 := fun r hr ↦ by
      have hr_nonneg : 0 ≤ r := by linarith
      let m := Fintype.card V
      let T : Fin (m + 1) → Fin (m + 1) → ℝ :=
        Fin.cases (Fin.cases 0 (fun _ ↦ Real.sqrt (r / 2)))
          (fun i ↦ Fin.cases (Real.sqrt (r / 2)) (fun j ↦ graphDistTable G k (e i) (e j)))
      obtain ⟨hnonneg, hsymm, hdiag⟩ :=
        schoenberg_cone_table_symm_props G (k := k) (by linarith) r e
      let s : ℝ := Real.sqrt (r / 2 - t')
      have hs_sq : s ^ 2 = r / 2 - t' := Real.sq_sqrt (by linarith)
      let lift : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun x z ↦ WithLp.toLp 2 (Fin.snoc x.ofLp z)
      let p : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
        Fin.cases (lift c' s) (fun i ↦ lift (q i) 0)
      have hlift_dist : ∀ x y : EuclideanSpace ℝ (Fin d), ∀ zx zy : ℝ,
          dist (lift x zx) (lift y zy) ^ 2 = dist x y ^ 2 + (zx - zy) ^ 2 := fun x y zx zy ↦ by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc,
          dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        congr 1
        · refine Finset.sum_congr rfl fun idx _ ↦ ?_
          simp [lift]
        · simp [lift]
      have hp_dist : ∀ a b : Fin (m + 1), dist (p a) (p b) = T a b := fun a b ↦ by
        refine (sq_eq_sq₀ dist_nonneg (hnonneg a b)).mp ?_
        refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
        · simp [p]
        · simp only [p, Fin.cases_zero, Fin.cases_succ, hlift_dist, _root_.dist_comm c' (q j)]
          rw [dist_eq_norm, hq_sphere j, sub_zero, hs_sq, Real.sq_sqrt (by positivity)]
          ring
        · simp only [p, Fin.cases_zero, Fin.cases_succ, hlift_dist]
          rw [dist_eq_norm, hq_sphere i, zero_sub, neg_sq, hs_sq, Real.sq_sqrt (by positivity)]
          ring
        · simp only [p, Fin.cases_succ, hlift_dist, sub_self, zero_pow two_ne_zero, add_zero,
            hq_dist i j]
      have hschoen := (schoenberg_embedding_iff hnonneg hsymm hdiag).mp ⟨p, hp_dist⟩
      have hmat := schoenberg_cone_matrix_eq G k hr_nonneg e
      rw [hmat, Matrix.posSemidef_submatrix_equiv, Matrix.rank_submatrix] at hschoen
      exact hschoen
    refine ⟨(cond3_def G k).mpr ?_, (cond4_def G k).mpr ⟨r₀, fun r hr ↦ (hr_embed r hr).1⟩⟩
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Ici_infinite r₀ |>.mono fun r hr ↦ ?_)
    change (detPencilPoly (distMatrixB G k)).IsRoot r
    rw [Polynomial.IsRoot.def, eval_detPencilPoly, Matrix.det_eq_zero_iff_rank_lt_card, hcard]
    exact Nat.lt_of_le_of_lt (hr_embed r hr).2 (Nat.lt_succ_self _)
  · rintro ⟨h3, h4⟩
    rw [cond3_def] at h3
    rw [cond4_def] at h4
    rcases h4 with ⟨r₀, hr₀⟩
    let r : ℝ := max r₀ 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
    let M : Matrix V V ℝ := r • allOnesMatrix V + distMatrixB G k
    have hM_psd : M.PosSemidef := hr₀ r (le_max_left r₀ 1)
    have hM_det : M.det = 0 := by rw [← eval_detPencilPoly, h3, Polynomial.eval_zero]
    have hM_rank : M.rank ≤ d + 1 := by
      have hlt := Matrix.det_eq_zero_iff_rank_lt_card.mp hM_det
      rw [hcard] at hlt
      omega
    let m := Fintype.card V
    let T : Fin (m + 1) → Fin (m + 1) → ℝ :=
      Fin.cases (Fin.cases 0 (fun _ ↦ Real.sqrt (r / 2)))
        (fun i ↦ Fin.cases (Real.sqrt (r / 2)) (fun j ↦ graphDistTable G k (e i) (e j)))
    obtain ⟨hnonneg, hsymm, hdiag⟩ :=
      schoenberg_cone_table_symm_props G (k := k) (by linarith) r e
    have hmat := schoenberg_cone_matrix_eq G k hr_pos.le e
    have hschoen_psd : (schoenbergMatrix T).PosSemidef := by
      rw [hmat, Matrix.posSemidef_submatrix_equiv]
      exact hM_psd
    have hschoen_rank : (schoenbergMatrix T).rank ≤ d + 1 := by
      rw [hmat, Matrix.rank_submatrix]
      exact hM_rank
    obtain ⟨p, hp⟩ := (schoenberg_embedding_iff hnonneg hsymm hdiag).mpr
      ⟨hschoen_psd, hschoen_rank⟩
    let q : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ p i.succ
    let S' : Set (EuclideanSpace ℝ (Fin (d + 1))) := Set.range q
    have hS'_sph : S'.IsSpherical := by
      rw [Set.isSpherical_def]
      refine ⟨p 0, r / 2, ?_⟩
      rw [Set.isSphericalOn_def]
      rintro _ ⟨i, rfl⟩
      rw [← dist_eq_norm]
      change dist (p i.succ) (p 0) ^ 2 = r / 2
      rw [hp i.succ 0]
      simp only [Fin.cases_succ, Fin.cases_zero]
      exact Real.sq_sqrt (by positivity)
    rcases (isRepresentableWithRatio_def G d k).mp hrep with ⟨_, S, hS, hr, ⟨iso⟩⟩
    let α : ℝ := (shorterDistance hS)⁻¹
    have hs_pos : shorterDistance hS ≠ 0 := (shorterDistance_pos hS).ne'
    let S_scaled : Set (EuclideanSpace ℝ (Fin d)) := (α • ·) '' S
    have hq_inj : Function.Injective q := fun i j h ↦ by
      by_contra hij
      have hd := hp i.succ j.succ
      rw [show p i.succ = q i from rfl, show p j.succ = q j from rfl, h, _root_.dist_self] at hd
      simp only [Fin.cases_succ, graphDistTable] at hd
      have hne : e i ≠ e j := e.injective.ne hij
      simp only [hne, ↓reduceIte] at hd
      split_ifs at hd <;> linarith
    have hcongr : S'.AreCongruent S_scaled := by
      rw [Set.areCongruent_def]
      let f_S : Fin m ≃ S := e.trans iso.toEquiv
      let f_sc : S ≃ S_scaled :=
        Equiv.Set.image (α • ·) S
          (smul_right_injective _ (inv_pos.mpr (shorterDistance_pos hS)).ne')
      let f_S' : Fin m ≃ S' := Equiv.ofInjective q hq_inj
      let eqv : S' ≃ S_scaled := f_S'.symm.trans (f_S.trans f_sc)
      refine ⟨eqv, fun x y ↦ ?_⟩
      obtain ⟨i, hi⟩ := x.2
      obtain ⟨j, hj⟩ := y.2
      have hix : f_S'.symm x = i := f_S'.symm_apply_eq.mpr (Subtype.ext hi.symm)
      have hjy : f_S'.symm y = j := f_S'.symm_apply_eq.mpr (Subtype.ext hj.symm)
      have hLHS : dist (x : EuclideanSpace ℝ (Fin (d + 1))) y =
          graphDistTable G k (e i) (e j) := by
        rw [← hi, ← hj, show q i = p i.succ from rfl, show q j = p j.succ from rfl, hp]
        simp
      have hRHS : dist (eqv x : EuclideanSpace ℝ (Fin d)) (eqv y : EuclideanSpace ℝ (Fin d)) =
          graphDistTable G k (e i) (e j) := by
        change dist (α • (iso (e (f_S'.symm x)) : EuclideanSpace ℝ (Fin d)))
          (α • (iso (e (f_S'.symm y)) : EuclideanSpace ℝ (Fin d))) = _
        rw [hix, hjy]
        exact dist_smul_iso_eq_graphDistTable hr iso (e i) (e j)
      rw [edist_dist, edist_dist, hLHS, hRHS]
    have hS_sc_sph : S_scaled.IsSpherical := areCongruent_isSpherical hcongr hS'_sph
    have hS_back : S = (shorterDistance hS • ·) '' S_scaled := by
      ext z
      simp only [S_scaled, Set.mem_image]
      constructor
      · intro hz
        exact ⟨α • z, ⟨z, hz, rfl⟩, by rw [smul_smul, mul_inv_cancel₀ hs_pos, one_smul]⟩
      · rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
        rwa [smul_smul, mul_inv_cancel₀ hs_pos, one_smul]
    have hS_sph : S.IsSpherical := hS_back ▸ isSpherical_image_smul hS_sc_sph
    exact (isSphericallyRepresentableWithRatio_def G d k).mpr ⟨hk, S, hS, hS_sph, hr, ⟨iso⟩⟩

/-- General matrix pencil characterization: if `M` satisfies `Cond2Bar M`, then `det(x J + M)`
is the zero polynomial if and only if `det M = 0`. -/
theorem detPencilPoly_eq_zero_iff_det_eq_zero_of_cond2Bar {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (h2 : Cond2Bar M) :
    detPencilPoly M = 0 ↔ M.det = 0 := by
  constructor
  · intro h
    have h0 := congrArg (Polynomial.eval 0) h
    rwa [eval_detPencilPoly, zero_smul, zero_add, Polynomial.eval_zero] at h0
  · intro hdet
    rcases (cond2Bar_def M).mp h2 with ⟨w, hw_orth, hw_ne, γ, hw_mul⟩
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hJw : allOnesMatrix V *ᵥ w = 0 :=
      allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw_orth
    have hroot : ∀ x : ℝ, (detPencilPoly M).IsRoot x := fun x ↦ by
      rw [Polynomial.IsRoot.def, eval_detPencilPoly, ← Matrix.exists_mulVec_eq_zero_iff]
      by_cases hγ : γ = 0
      · refine ⟨w, hw_ne, ?_⟩
        rw [add_mulVec, smul_mulVec, hJw, smul_zero, zero_add, hw_mul, hγ, zero_smul]
      · let β : ℝ := -(x * ∑ i : V, u i) / γ
        let v : V → ℝ := u + β • w
        have hv_ne : v ≠ 0 := fun hv0 ↦ by
          by_cases hβ : β = 0
          · have hv0' : u + β • w = 0 := hv0
            rw [hβ, zero_smul, add_zero] at hv0'
            exact hu_ne hv0'
          · have hu_eq : u = (-β) • w := eq_neg_of_add_eq_zero_left hv0 |>.trans (by simp)
            have hmul : M *ᵥ u = (-β * γ) • onesVec V := by
              rw [hu_eq, mulVec_smul, hw_mul, smul_smul]
            rw [hu_mul] at hmul
            have hnz : -β * γ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hβ) hγ
            have h1 : onesVec V = 0 := by
              have hsc := congrArg (((-β * γ)⁻¹ : ℝ) • ·) hmul
              rw [smul_zero, smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsc
              exact hsc.symm
            apply hw_ne
            ext i
            have hi := congrFun h1 i
            simp only [onesVec_apply, Pi.zero_apply] at hi
            linarith
        refine ⟨v, hv_ne, ?_⟩
        rw [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, allOnesMatrix_mulVec, hJw,
          smul_zero, add_zero, smul_smul, mulVec_add, mulVec_smul, hu_mul, zero_add, hw_mul,
          smul_smul, ← add_smul]
        have hcoeff : x * ∑ i : V, u i + β * γ = 0 := by
          dsimp [β]; field_simp [hγ]; ring
        rw [hcoeff, zero_smul]
    exact Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun x _ ↦ hroot x)

/-- Under `Cond2 G k`, Condition `(3)` is equivalent to Condition `(3')`, `det(B_G(k)) = 0`. -/
theorem cond3_iff_cond3Prime_of_cond2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℝ} (h2 : Cond2 G k) :
    Cond3 G k ↔ Cond3Prime G k := by
  rw [cond3_def, cond3Prime_def]
  exact detPencilPoly_eq_zero_iff_det_eq_zero_of_cond2Bar
    ((cond2Bar_def _).mpr ((cond2_def G k).mp h2))

end

end Papers.arxiv_2211_12582
