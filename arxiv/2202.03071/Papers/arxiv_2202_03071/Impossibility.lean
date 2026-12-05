module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh
   Nguyen, "Distributionally Robust Fair Principal Components via Geodesic Descents",
   arXiv:2202.03071 (v1), https://arxiv.org/abs/2202.03071. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03071.Defs
public import PaperLib.Analysis.Matrix.KyFan

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Impossibility Result and Sharp Spectral Characterization for Fair PCA

This module formalizes Section 2.1 and Appendix A.1 (`prop:impossibility`) of Hieu Vu, Toan Tran,
Man-Chung Yue, and Viet Anh Nguyen, "Distributionally Robust Fair Principal Components via Geodesic
Descents" (`arXiv:2202.03071v1`):

* **Stiefel orthogonal complements**: `exists_stiefel_compl`, `exists_stiefel_of_compl`,
  `complProj_eq_mul_transpose_of_compl`, and `inner_mul_transpose_left`.
* **Second-moment fairness characterization**: `isFairProjection_iff_inner_secondMoment_diff`,
  showing that `V ∈ stiefelMatrixSet (Fin d) (Fin k)` is fair relative to `Q` if and only if
  `⟪I_d - V Vᵀ, S⟫ = 0`, where `S = E_Q[X Xᵀ | A = 0] - E_Q[X Xᵀ | A = 1]`.
* **Sufficiency of the rank bound**: `exists_isFairProjection_of_rank_le`, proving the forward
  ("if") direction of Proposition 2.2 (`S.rank ≤ k → ∃ V, IsFairProjection Q V`).
* **Counterexample to the converse**: `impossibility_converse_counterexample`, showing on `ℝ²` that
  an indefinite `S = diag(1, -1)` has `S.rank = 2 > 1` while admitting the fair projection
  `V = [1 / √2; 1 / √2]`.
* **Sharp necessary and sufficient spectral condition**:
  `exists_isFairProjection_iff_eigenvalues_sum_bounds`, proving that a fair `d × k` projection
  exists if and only if the sum of the `d - k` smallest eigenvalues of `S` is nonpositive and the
  sum of the `d - k` largest eigenvalues of `S` is nonnegative.

## Main declarations

* `Papers.arxiv_2202_03071.exists_stiefel_compl`
* `Papers.arxiv_2202_03071.exists_stiefel_of_compl`
* `Papers.arxiv_2202_03071.complProj_eq_mul_transpose_of_compl`
* `Papers.arxiv_2202_03071.inner_mul_transpose_left`
* `Papers.arxiv_2202_03071.isFairProjection_iff_inner_secondMoment_diff`
* `Papers.arxiv_2202_03071.exists_isFairProjection_of_rank_le`
* `Papers.arxiv_2202_03071.impossibility_converse_counterexample`
* `Papers.arxiv_2202_03071.exists_isFairProjection_iff_eigenvalues_sum_bounds`

## Source correspondence

* `iclr2022_conference.tex` lines 135–137, 480–494: Proposition 2.2 (`prop:impossibility`).
  In Proposition 2.2, the converse ("only if") claim `∃ V, IsFairProjection Q V → rank(S) ≤ k`
  does not hold when `S` is indefinite (`⟪U Uᵀ, S⟫ = 0` does not imply `S U = 0`); see
  `impossibility_converse_counterexample` and the sharp equivalence
  `exists_isFairProjection_iff_eigenvalues_sum_bounds`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2202_03071

/-! ### 1. Stiefel orthogonal complements and Frobenius trace identities -/

section StiefelComplement

private lemma orthonormal_of_stiefel {d r : ℕ} {A : Matrix (Fin d) (Fin r) ℝ}
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    Orthonormal ℝ (fun j : Fin r ↦ WithLp.toLp 2 (A.col j)) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  have hgram := congr_fun (congr_fun
    (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)) j₁) j₂
  rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm] using hgram

private lemma stiefel_of_orthonormal {d r : ℕ} {u : Fin r → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) :
    (Matrix.of fun i j ↦ (u j).ofLp i) ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  have h := (orthonormal_iff_ite.mp hu) j₁ j₂
  rw [PiLp.inner_apply] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

private lemma orthonormal_comp {α : Type*} {d r : ℕ}
    {v : α → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) {σ : Fin r → α}
    (hσ : Function.Injective σ) :
    Orthonormal ℝ (fun j ↦ v (σ j)) :=
  ⟨fun j ↦ hv.1 (σ j), fun _ _ h ↦ hv.2 (hσ.ne h)⟩

private lemma mul_transpose_toEuclideanLin_eq_starProjection {d r : ℕ}
    {A : Matrix (Fin d) (Fin r) ℝ} (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r))
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * Aᵀ).toEuclideanLin x = (Matrix.colSubmodule A).starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [Matrix.mem_colSubmodule_iff]
    exact ⟨Aᵀ *ᵥ x.ofLp, by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  · intro w hw
    obtain ⟨c, rfl⟩ := Matrix.mem_colSubmodule_iff.mp hw
    have hAtA : Aᵀ * A = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)
    have horth : Aᵀ *ᵥ (x.ofLp - (A * Aᵀ) *ᵥ x.ofLp) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Aᵀ A Aᵀ, hAtA,
        Matrix.one_mul, sub_self]
    rw [PiLp.inner_apply]
    have hsum : ∑ i : Fin d, inner ℝ ((x - (A * Aᵀ).toEuclideanLin x) i)
        ((WithLp.toLp 2 (A *ᵥ c)) i) =
        (Aᵀ *ᵥ (x.ofLp - (A * Aᵀ) *ᵥ x.ofLp)) ⬝ᵥ c := by
      simp only [PiLp.sub_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
        dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.sub_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, horth, zero_dotProduct]

/-- Every Stiefel matrix `V : Matrix (Fin d) (Fin k) ℝ` with `k ≤ d` admits an orthogonal
complement `U ∈ stiefelMatrixSet (Fin d) (Fin (d - k))` satisfying `V * Vᵀ + U * Uᵀ = 1`. -/
theorem exists_stiefel_compl {d k : ℕ} (hk : k ≤ d) {V : Matrix (Fin d) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    ∃ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)), V * Vᵀ + U * Uᵀ = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Submodule ℝ E := Matrix.colSubmodule V
  have hu : Orthonormal ℝ (fun j : Fin k ↦ WithLp.toLp 2 (V.col j)) := orthonormal_of_stiefel hV
  have hfin_K : Module.finrank ℝ K = k := by
    rw [show K = Submodule.span ℝ (Set.range (fun j ↦ WithLp.toLp 2 (V.col j))) from
      Matrix.colSubmodule_eq_span V, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hfin_orth : Module.finrank ℝ Kᗮ = d - k := by
    have h := K.finrank_add_finrank_orthogonal
    rw [hfin_K, finrank_euclideanSpace_fin] at h
    omega
  let b : OrthonormalBasis (Fin (d - k)) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hfin_orth)
  let U : Matrix (Fin d) (Fin (d - k)) ℝ := Matrix.of fun i j ↦ (b j : E).ofLp i
  have hb_orth : Orthonormal ℝ (fun j : Fin (d - k) ↦ (b j : E)) := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    simpa only [Submodule.coe_inner] using (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
  have hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)) := stiefel_of_orthonormal hb_orth
  have hcolU : Matrix.colSubmodule U = Kᗮ := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.colSubmodule_eq_span, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hcol : (WithLp.toLp 2 (U.col j) : E) = (b j : E) := by ext i; rfl
      change (WithLp.toLp 2 (U.col j) : E) ∈ Kᗮ
      rw [hcol]
      exact (b j).2
    · intro z hz
      have hcoe := congrArg (Subtype.val : Kᗮ → E) (b.sum_repr' ⟨z, hz⟩).symm
      rw [Submodule.coe_sum] at hcoe
      have hz_eq : z = ∑ j : Fin (d - k),
          ⟪(b j : E), z⟫ • (WithLp.toLp 2 (U.col j) : E) := by
        refine hcoe.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        have hcol : (WithLp.toLp 2 (U.col j) : E) = (b j : E) := by ext i; rfl
        rw [hcol]
        rfl
      rw [hz_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Matrix.col_mem_colSubmodule U j)
  refine ⟨U, hU, Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)⟩
  have hprojU : (Matrix.colSubmodule U).starProjection x = Kᗮ.starProjection x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [hcolU]; exact Submodule.starProjection_apply_mem Kᗮ x
    · intro w hw; rw [hcolU] at hw; exact Submodule.starProjection_inner_eq_zero (K := Kᗮ) x w hw
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by ext i; simp
  rw [map_add, LinearMap.add_apply, mul_transpose_toEuclideanLin_eq_starProjection hV x,
    mul_transpose_toEuclideanLin_eq_starProjection hU x, hprojU,
    Submodule.starProjection_orthogonal_val, add_sub_cancel, hone]

/-- Given `U ∈ stiefelMatrixSet (Fin d) (Fin r)` with `r ≤ d`, there exists
`V ∈ stiefelMatrixSet (Fin d) (Fin (d - r))` such that `V * Vᵀ + U * Uᵀ = 1`. -/
theorem exists_stiefel_of_compl {d r : ℕ} (hr : r ≤ d) {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ∃ V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - r)), V * Vᵀ + U * Uᵀ = 1 := by
  obtain ⟨V, hV, hUV⟩ := exists_stiefel_compl hr hU
  exact ⟨V, hV, add_comm (U * Uᵀ) (V * Vᵀ) ▸ hUV⟩

/-- When `V * Vᵀ + U * Uᵀ = 1`, the complementary projection `complProj V` equals `U * Uᵀ`. -/
theorem complProj_eq_mul_transpose_of_compl {d k r : ℕ} {V : Matrix (Fin d) (Fin k) ℝ}
    {U : Matrix (Fin d) (Fin r) ℝ} (hVU : V * Vᵀ + U * Uᵀ = 1) :
    complProj V = U * Uᵀ := by
  rw [complProj_apply, ← hVU, add_sub_cancel_left]

/-- Frobenius inner product against `U * Uᵀ` equals the trace of `Uᵀ * M * U`. -/
theorem inner_mul_transpose_left {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ⟪U * Uᵀ, M⟫ = (Uᵀ * M * U).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc U Uᵀ M, Matrix.trace_mul_comm U (Uᵀ * M), Matrix.mul_assoc Uᵀ M U]

end StiefelComplement

/-! ### 2. Fairness characterization and Proposition 1 (`prop:impossibility`) -/

section Impossibility

/-- Characterization of fair projections via the Frobenius inner product with the difference of
subgroup second-moment matrices: `IsFairProjection Q V` holds if and only if
`V ∈ stiefelMatrixSet (Fin d) (Fin k)` and
`⟪I_d - V Vᵀ, secondMomentMatrix (condDist Q 0) id - secondMomentMatrix (condDist Q 1) id⟫ = 0`. -/
theorem isFairProjection_iff_inner_secondMoment_diff {d k : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)}
    (hQ : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2 Q)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Q a) (V : Matrix (Fin d) (Fin k) ℝ) :
    IsFairProjection Q V ↔
      V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
        ⟪complProj V,
          ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
            ProbabilityTheory.secondMomentMatrix (condDist Q 1) id⟫ = 0 := by
  rw [isFairProjection_iff]
  refine and_congr_right fun hV ↦ ?_
  have _ := isProbabilityMeasure_condDist Q 0 (hp 0)
  have _ := isProbabilityMeasure_condDist Q 1 (hp 1)
  have hL0 : condExpectedLoss Q V 0 =
      ⟪complProj V, ProbabilityTheory.secondMomentMatrix (condDist Q 0) id⟫ := by
    rw [condExpectedLoss_apply]
    exact integral_reconstructionError_eq_inner_secondMoment hV (memLp_two_condDist hQ 0 (hp 0))
  have hL1 : condExpectedLoss Q V 1 =
      ⟪complProj V, ProbabilityTheory.secondMomentMatrix (condDist Q 1) id⟫ := by
    rw [condExpectedLoss_apply]
    exact integral_reconstructionError_eq_inner_secondMoment hV (memLp_two_condDist hQ 1 (hp 1))
  rw [inner_sub_right, ← hL0, ← hL1, sub_eq_zero]
  refine ⟨fun h ↦ h 0 1, fun h a a' ↦ ?_⟩
  fin_cases a <;> fin_cases a'
  · rfl
  · exact h
  · exact h.symm
  · rfl

private lemma reindex_stiefel_of_compl {d k : ℕ} (hk : k ≤ d)
    {Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)}
    (hQ : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2 Q)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Q a)
    {U : Matrix (Fin d) (Fin (d - k)) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)))
    (htr : (Uᵀ * (ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
      ProbabilityTheory.secondMomentMatrix (condDist Q 1) id) * U).trace = 0) :
    ∃ V : Matrix (Fin d) (Fin k) ℝ, IsFairProjection Q V := by
  obtain ⟨V₀, hV₀, hVU₀⟩ := exists_stiefel_of_compl (Nat.sub_le d k) hU
  let e : Fin k ≃ Fin (d - (d - k)) := finCongr (Nat.sub_sub_self hk).symm
  let V : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j ↦ V₀ i (e j)
  have hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) :=
    stiefel_of_orthonormal (orthonormal_comp (orthonormal_of_stiefel hV₀) e.injective)
  have hVVt : V * Vᵀ = V₀ * V₀ᵀ := by
    ext i₁ i₂
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact e.sum_comp (fun m ↦ V₀ i₁ m * V₀ i₂ m)
  refine ⟨V, (isFairProjection_iff_inner_secondMoment_diff hQ hp V).mpr ⟨hV, ?_⟩⟩
  have hVU : V * Vᵀ + U * Uᵀ = 1 := by rw [hVVt, hVU₀]
  rw [complProj_eq_mul_transpose_of_compl hVU, inner_mul_transpose_left, htr]

private lemma exists_stiefel_mul_eq_zero_of_rank_le {d k : ℕ} (hk : k ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) (hrank : S.rank ≤ k) :
    ∃ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)), S * U = 0 := by
  classical
  have hcard_nz :
      Fintype.card {i : Fin (Fintype.card (Fin d)) // hS.eigenvalues₀ i ≠ 0} = S.rank :=
    hS.rank_eq_card_non_zero_eigenvalues₀.symm
  have hcard_z :
      d - k ≤ Fintype.card {i : Fin (Fintype.card (Fin d)) // hS.eigenvalues₀ i = 0} := by
    have hsplit := Fintype.card_subtype_compl (fun i : Fin (Fintype.card (Fin d)) ↦
      hS.eigenvalues₀ i ≠ 0)
    have hsplit' : Fintype.card {i : Fin (Fintype.card (Fin d)) // hS.eigenvalues₀ i = 0} =
        d - S.rank := by
      simpa only [ne_eq, not_not, Fintype.card_fin, hcard_nz] using hsplit
    omega
  let eZero : Fin (Fintype.card {i : Fin (Fintype.card (Fin d)) // hS.eigenvalues₀ i = 0}) ≃
      {i : Fin (Fintype.card (Fin d)) // hS.eigenvalues₀ i = 0} :=
    (Fintype.equivFin _).symm
  let idx : Fin (d - k) → Fin (Fintype.card (Fin d)) :=
    fun j ↦ (eZero (Fin.castLE hcard_z j)).1
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    Fin.castLE_injective hcard_z (eZero.injective (Subtype.ext h))
  have hT := isSymmetric_toEuclideanLin_iff.mpr hS
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  let U : Matrix (Fin d) (Fin (d - k)) ℝ := Matrix.of fun i j ↦ (v (idx j)).ofLp i
  have hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)) :=
    stiefel_of_orthonormal (orthonormal_comp v.orthonormal hidx_inj)
  have hSU : S * U = 0 := by
    ext i j
    have hcol : WithLp.toLp 2 (U.col j) = v (idx j) := by ext a; rfl
    have heig : S.toEuclideanLin (v (idx j)) = 0 := by
      rw [hT.apply_eigenvectorBasis finrank_euclideanSpace (idx j)]
      change hS.eigenvalues₀ (idx j) • v (idx j) = 0
      rw [(eZero (Fin.castLE hcard_z j)).2, zero_smul]
    have hof := congrFun (congrArg WithLp.ofLp heig) i
    change (S *ᵥ (v (idx j)).ofLp) i = (0 : EuclideanSpace ℝ (Fin d)).ofLp i at hof
    rw [← hcol] at hof
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, WithLp.ofLp_zero, Pi.zero_apply] at hof
    exact hof
  exact ⟨U, hU, hSU⟩

/-- **Proposition 2.2 (`prop:impossibility`), sufficient direction**: if `k ≤ d` and the difference
`S = secondMomentMatrix (condDist Q 0) id - secondMomentMatrix (condDist Q 1) id` satisfies
`S.rank ≤ k`, then there exists a fair `d × k` projection matrix `V` relative to `Q`. -/
theorem exists_isFairProjection_of_rank_le {d k : ℕ} (hk : k ≤ d)
    {Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)}
    (hQ : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2 Q)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Q a)
    (hrank : (ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
      ProbabilityTheory.secondMomentMatrix (condDist Q 1) id).rank ≤ k) :
    ∃ V : Matrix (Fin d) (Fin k) ℝ, IsFairProjection Q V := by
  set S := ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
    ProbabilityTheory.secondMomentMatrix (condDist Q 1) id
  have hS : S.IsHermitian :=
    (ProbabilityTheory.isHermitian_secondMomentMatrix _ _).sub
      (ProbabilityTheory.isHermitian_secondMomentMatrix _ _)
  obtain ⟨U, hU, hSU⟩ := exists_stiefel_mul_eq_zero_of_rank_le hk hS hrank
  have htr : (Uᵀ * S * U).trace = 0 := by
    rw [Matrix.mul_assoc Uᵀ S U, hSU, Matrix.mul_zero, Matrix.trace_zero]
  exact reindex_stiefel_of_compl hk hQ hp hU htr

/-- **Counterexample to the converse of Proposition 2.2 (`prop:impossibility`)**: on `ℝ²` (`d = 2`,
`k = 1`), the symmetric mixture `Q = (1/2) δ_{(e₀, 0)} + (1/2) δ_{(e₁, 1)}` is a probability
measure with finite second moment and positive subgroup weights `subgroupProb Q a = 1/2` that
admits the fair projection `V = [1 / √2; 1 / √2]`, even though
`secondMomentMatrix (condDist Q 0) id - secondMomentMatrix (condDist Q 1) id = diag(1, -1)` has
rank `2 > 1`. -/
theorem impossibility_converse_counterexample :
    ∃ Q : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2),
      IsProbabilityMeasure Q ∧
      MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2)) 2 Q ∧
      (∀ a : Fin 2, 0 < subgroupProb Q a) ∧
      (∃ V : Matrix (Fin 2) (Fin 1) ℝ, IsFairProjection Q V) ∧
      ¬ ((ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
        ProbabilityTheory.secondMomentMatrix (condDist Q 1) id).rank ≤ 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Qsub : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := ![Measure.dirac e₀, Measure.dirac e₁]
  set Q : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2) := jointMeasure p Qsub
  have hp_nonneg : ∀ a : Fin 2, 0 ≤ p a := fun _ ↦ by norm_num
  have hp_pos : ∀ a : Fin 2, 0 < p a := fun _ ↦ by norm_num
  have hp_sum : ∑ a : Fin 2, p a = 1 := by simp [p]
  have hQsub_prob : ∀ a : Fin 2, IsProbabilityMeasure (Qsub a) := fun a ↦ by
    fin_cases a
    · change IsProbabilityMeasure (Measure.dirac e₀); infer_instance
    · change IsProbabilityMeasure (Measure.dirac e₁); infer_instance
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_jointMeasure hp_nonneg hp_sum hQsub_prob
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hae : ∀ᵐ z ∂Q, ‖z.1‖ ≤ 1 := by
    rw [ae_iff]
    let E : Set (EuclideanSpace ℝ (Fin 2) × Fin 2) := {z | ¬ ‖z.1‖ ≤ 1}
    have hE : MeasurableSet E :=
      (measurableSet_le continuous_fst.norm.measurable measurable_const).compl
    change jointMeasure p Qsub E = 0
    rw [jointMeasure_def, Measure.sum_apply _ hE, tsum_fintype, Fin.sum_univ_two]
    have hterm : ∀ a : Fin 2,
        ((ENNReal.ofReal (p a)) • ((Qsub a).map (fun x ↦ (x, a)))) E = 0 := by
      intro a
      rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hE]
      fin_cases a
      · have hnot : e₀ ∉ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, (0 : Fin 2))) ⁻¹' E := by
          simp [E, he₀_norm]
        simp [Qsub, Measure.dirac_apply, Set.indicator_of_notMem hnot]
      · have hnot : e₁ ∉ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, (1 : Fin 2))) ⁻¹' E := by
          simp [E, he₁_norm]
        simp [Qsub, Measure.dirac_apply, Set.indicator_of_notMem hnot]
    simp [hterm]
  have hQmem : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2))
      2 Q :=
    MemLp.of_bound continuous_fst.aestronglyMeasurable 1 hae
  have hsubProb : ∀ a : Fin 2, 0 < subgroupProb Q a := fun a ↦ by
    rw [subgroupProb_jointMeasure (hp_nonneg a) (hQsub_prob a)]; exact hp_pos a
  have hcond0 : condDist Q 0 = Measure.dirac e₀ := condDist_jointMeasure (hp_pos 0) (hQsub_prob 0)
  have hcond1 : condDist Q 1 = Measure.dirac e₁ := condDist_jointMeasure (hp_pos 1) (hQsub_prob 1)
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
      ProbabilityTheory.secondMomentMatrix (condDist Q 1) id
  have hS_eq : S = !![1, 0; 0, -1] := by
    ext i j
    simp only [S, Matrix.sub_apply, ProbabilityTheory.secondMomentMatrix_apply, id_def,
      hcond0, hcond1]
    have hint0 : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j) := by fun_prop
    rw [integral_dirac' _ e₀ hint0, integral_dirac' _ e₁ hint0]
    fin_cases i <;> fin_cases j <;> simp [e₀, e₁]
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![1 / Real.sqrt 2; 1 / Real.sqrt 2]
  have hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    ring_nf; norm_num
  have hinner : ⟪complProj V, S⟫ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, complProj_transpose, complProj_apply, hS_eq]
    simp only [V, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  have hFair : IsFairProjection Q V :=
    (isFairProjection_iff_inner_secondMoment_diff hQmem hsubProb V).mpr ⟨hV, hinner⟩
  have hrank : ¬ (S.rank ≤ 1) := by
    have hSS : S * S = 1 := by
      rw [hS_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have h2 : 2 ≤ S.rank := calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (S * S).rank := by rw [hSS]
      _ ≤ S.rank := Matrix.rank_mul_le_left S S
    omega
  exact ⟨Q, hQprob, hQmem, hsubProb, ⟨V, hFair⟩, hrank⟩

/-! ### 3. Sharp spectral characterization via Ky Fan sums and Givens rotations -/

private lemma sum_fin_card_split {d k : ℕ} (hk : k ≤ d)
    (f : Fin (Fintype.card (Fin d)) → ℝ) :
    ∑ i : Fin (Fintype.card (Fin d)), f i =
      (∑ i : Fin k, f (Fin.castLE (hk.trans_eq (Fintype.card_fin d).symm) i)) +
        ∑ j : Fin (d - k), f ⟨k + j, by rw [Fintype.card_fin]; omega⟩ := by
  let e : Fin (k + (d - k)) ≃ Fin (Fintype.card (Fin d)) :=
    finCongr ((Nat.add_sub_of_le hk).trans (Fintype.card_fin d).symm)
  rw [← e.sum_comp, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg f (Fin.ext rfl)
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext rfl)

private lemma trace_eq_sum_eigenvalues₀_fin {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    S.trace = ∑ i : Fin (Fintype.card (Fin d)), hS.eigenvalues₀ i := by
  rw [hS.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ hS.eigenvalues_apply_equivOfCardEq i

private lemma trace_transpose_mul_mul_eq_sum_inner_fin {d r : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    (Uᵀ * S * U).trace =
      ∑ j : Fin r, ⟪WithLp.toLp 2 (U.col j), S.toEuclideanLin (WithLp.toLp 2 (U.col j))⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.col_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ∑ b : Fin d, (∑ a : Fin d, U a j * S a b) * U b j =
    ∑ a : Fin d, (∑ b : Fin d, S a b * U b j) * U a j
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma exists_stiefel_trace_eq_zero_of_eigenvalues_sum_bounds {d k : ℕ} (hk : k ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (hlow : ∑ j : Fin (d - k),
      hS.eigenvalues₀ ⟨k + j, by rw [Fintype.card_fin]; omega⟩ ≤ 0)
    (hhigh : 0 ≤ ∑ j : Fin (d - k),
      hS.eigenvalues₀ (Fin.castLE ((Nat.sub_le d k).trans_eq (Fintype.card_fin d).symm) j)) :
    ∃ U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - k)), (Uᵀ * S * U).trace = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · let e : Fin (d - 0) ≃ Fin d := finCongr (Nat.sub_zero d)
    let e' : Fin (d - 0) ≃ Fin (Fintype.card (Fin d)) :=
      finCongr ((Nat.sub_zero d).trans (Fintype.card_fin d).symm)
    let U : Matrix (Fin d) (Fin (d - 0)) ℝ := Matrix.of fun i j ↦ if i = e j then 1 else 0
    have hU : U ∈ Matrix.stiefelMatrixSet (Fin d) (Fin (d - 0)) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases h12 : j₁ = j₂
      · subst h12; simp [U]
      · have he : e j₁ ≠ e j₂ := fun h ↦ h12 (e.injective h)
        simp only [U, Matrix.transpose_apply, Matrix.of_apply, h12, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = e j₁ <;> simp [hi, he]
    have htr_eq : (Uᵀ * S * U).trace = S.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : ∀ j : Fin (d - 0),
          ∑ b : Fin d, (∑ a : Fin d, U a j * S a b) * U b j = S (e j) (e j) := fun j ↦ by
        have hinner : ∀ b : Fin d, (∑ a : Fin d, U a j * S a b) = S (e j) b := fun b ↦ by
          rw [Finset.sum_eq_single (e j)] <;> simp [U]; tauto
        simp_rw [hinner]
        rw [Finset.sum_eq_single (e j)] <;> simp [U]; tauto
      simp_rw [hterm]; exact e.sum_comp (fun i ↦ S i i)
    have htr_zero : S.trace = 0 := by
      rw [trace_eq_sum_eigenvalues₀_fin hS]
      have hs1 : ∑ j : Fin (d - 0), hS.eigenvalues₀ ⟨0 + j, by rw [Fintype.card_fin]; omega⟩ =
          ∑ i : Fin (Fintype.card (Fin d)), hS.eigenvalues₀ i := by
        rw [← e'.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (Fin.ext (by simp [e']))
      have hs2 : ∑ j : Fin (d - 0),
          hS.eigenvalues₀ (Fin.castLE ((Nat.sub_le d 0).trans_eq (Fintype.card_fin d).symm) j) =
          ∑ i : Fin (Fintype.card (Fin d)), hS.eigenvalues₀ i := by
        rw [← e'.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (Fin.ext (by simp [e']))
      linarith
    exact ⟨U, hU, htr_eq.trans htr_zero⟩
  · by_cases hkd : k = d
    · refine ⟨0, ?_, ?_⟩
      · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
        ext j₁; exact absurd j₁.2 (by omega)
      · have : IsEmpty (Fin (d - k)) := ⟨fun j ↦ absurd j.2 (by omega)⟩
        exact Matrix.trace_eq_zero_of_isEmpty _
    · have hklt : k < d := lt_of_le_of_ne hk hkd
      set r : ℕ := d - k
      have hrpos : 0 < r := Nat.sub_pos_of_lt hklt
      have hT := isSymmetric_toEuclideanLin_iff.mpr hS
      let b := hT.eigenvectorBasis finrank_euclideanSpace
      let tau : ℕ → Fin r → Fin (Fintype.card (Fin d)) := fun m j ↦
        if (j : ℕ) < r - m then ⟨j, by rw [Fintype.card_fin]; omega⟩
        else ⟨k + j, by rw [Fintype.card_fin]; omega⟩
      have htau_inj : ∀ m : ℕ, Function.Injective (tau m) := by
        intro m j₁ j₂ h
        have hval := congrArg Fin.val h
        by_cases h1 : (j₁ : ℕ) < r - m <;> by_cases h2 : (j₂ : ℕ) < r - m <;>
          simp only [tau, h1, h2, ↓reduceIte] at hval <;> exact Fin.ext (by omega)
      have htau_zero : ∀ j : Fin r,
          tau 0 j = Fin.castLE ((Nat.sub_le d k).trans_eq (Fintype.card_fin d).symm) j := by
        intro j; ext; simp [tau, j.2]
      have htau_r : ∀ j : Fin r, tau r j = ⟨k + j, by rw [Fintype.card_fin]; omega⟩ := by
        intro j; ext; simp [tau]
      let f : ℕ → ℝ := fun m ↦ ∑ j : Fin r, hS.eigenvalues₀ (tau m j)
      have hf0 : 0 ≤ f 0 := by simpa [f, htau_zero] using hhigh
      have hfr : f r ≤ 0 := by simpa [f, htau_r] using hlow
      let S_neg : Finset ℕ := (Finset.range r).filter (fun m ↦ f (m + 1) ≤ 0)
      have hS_neg_ne : S_neg.Nonempty :=
        ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rwa [Nat.sub_add_cancel hrpos]⟩⟩
      let m := S_neg.min' hS_neg_ne
      have hm_mem := Finset.min'_mem S_neg hS_neg_ne
      have hm_lt : m < r := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hfm1 : f (m + 1) ≤ 0 := (Finset.mem_filter.mp hm_mem).2
      have hfm0 : 0 ≤ f m := by
        by_cases hm0 : m = 0
        · rw [hm0]; exact hf0
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          by_contra! hneg
          have hprev : m - 1 ∈ S_neg := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hmpos]; exact hneg.le⟩
          have := Finset.min'_le S_neg (m - 1) hprev
          omega
      let p : Fin r := ⟨r - 1 - m, by omega⟩
      let i₀ : Fin (Fintype.card (Fin d)) := tau m p
      let q : Fin (Fintype.card (Fin d)) := ⟨k + (r - 1 - m), by rw [Fintype.card_fin]; omega⟩
      have htau_m1p : tau (m + 1) p = q := by
        have hnot : ¬ (p : ℕ) < r - (m + 1) := by simp [p]; omega
        ext; simp [tau, p, q, hnot]
      have htau_ne : ∀ j : Fin r, j ≠ p → tau (m + 1) j = tau m j := by
        intro j hj
        have hjval : (j : ℕ) ≠ r - 1 - m := fun h ↦ hj (Fin.ext h)
        ext
        by_cases h1 : (j : ℕ) < r - (m + 1) <;> by_cases h2 : (j : ℕ) < r - m <;>
          simp [tau, h1, h2] <;> omega
      have htau_ne_q : ∀ j : Fin r, tau m j ≠ q := by
        intro j h
        have hval := congrArg Fin.val h
        by_cases hj : (j : ℕ) < r - m <;> simp [tau, hj, q] at hval <;> omega
      have hi₀q : i₀ ≠ q := htau_ne_q p
      let u : ℝ → Fin r → EuclideanSpace ℝ (Fin d) := fun t j ↦
        if j = p then Real.cos (Real.pi * t / 2) • b i₀ + Real.sin (Real.pi * t / 2) • b q
        else b (tau m j)
      have hu_orth : ∀ t : ℝ, Orthonormal ℝ (u t) := by
        intro t
        rw [orthonormal_iff_ite]
        intro j₁ j₂
        have hb_orth : ∀ a c : Fin (Fintype.card (Fin d)),
            ⟪b a, b c⟫ = if a = c then (1 : ℝ) else 0 :=
          orthonormal_iff_ite.mp b.orthonormal
        by_cases h1 : j₁ = p <;> by_cases h2 : j₂ = p
        · subst h1 h2
          have hb00 : ⟪b i₀, b i₀⟫ = 1 := by
            rw [hb_orth, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          have hb0q : ⟪b i₀, b q⟫ = 0 := by
            rw [hb_orth, ite_eq_right_iff.mpr fun h ↦ (hi₀q h).elim]
          have hbq0 : ⟪b q, b i₀⟫ = 0 := by
            rw [hb_orth, ite_eq_right_iff.mpr fun h ↦ (hi₀q h.symm).elim]
          have hbqq : ⟪b q, b q⟫ = 1 := by
            rw [hb_orth, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          simp only [u, ↓reduceIte, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hb00, hb0q, hbq0, hbqq]
          have hcs := Real.cos_sq_add_sin_sq (Real.pi * t / 2)
          nlinarith
        · subst h1
          have hbj1 : ⟪b i₀, b (tau m j₂)⟫ = 0 := by
            rw [hb_orth, ite_eq_right_iff.mpr fun h ↦ (h2 (htau_inj m h).symm).elim]
          have hbj2 : ⟪b q, b (tau m j₂)⟫ = 0 := by
            rw [hb_orth, ite_eq_right_iff.mpr fun h ↦ ((htau_ne_q j₂).symm h).elim]
          simp only [u, h2, Ne.symm h2, ↓reduceIte, inner_add_left, real_inner_smul_left,
            hbj1, hbj2, mul_zero, add_zero]
        · subst h2
          have hbj1 : ⟪b (tau m j₁), b i₀⟫ = 0 := by
            rw [hb_orth, ite_eq_right_iff.mpr fun h ↦ (h1 (htau_inj m h)).elim]
          have hbj2 : ⟪b (tau m j₁), b q⟫ = 0 := by
            rw [hb_orth, ite_eq_right_iff.mpr fun h ↦ (htau_ne_q j₁ h).elim]
          simp only [u, h1, ↓reduceIte, inner_add_right, real_inner_smul_right,
            hbj1, hbj2, mul_zero, add_zero]
        · simp only [u, h1, h2, ↓reduceIte]
          by_cases h12 : j₁ = j₂
          · subst h12
            rw [hb_orth, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          · rw [hb_orth, ite_eq_right_iff.mpr fun hq ↦ (h12 (htau_inj m hq)).elim,
              ite_eq_right_iff.mpr fun h ↦ (h12 h).elim]
      let U : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ Matrix.of fun a j ↦ (u t j).ofLp a
      have hU_mem : ∀ t : ℝ, U t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) :=
        fun t ↦ stiefel_of_orthonormal (hu_orth t)
      let g : ℝ → ℝ := fun t ↦ ((U t)ᵀ * S * U t).trace
      have hU_cont : ∀ a j, Continuous fun t : ℝ ↦ U t a j := by
        intro a j
        have hfun : (fun t : ℝ ↦ U t a j) =
            if j = p then fun t ↦
              Real.cos (Real.pi * t / 2) * (b i₀).ofLp a +
                Real.sin (Real.pi * t / 2) * (b q).ofLp a
            else fun _ ↦ (b (tau m j)).ofLp a := by
          ext t; by_cases hj : j = p <;> simp [U, u, hj]
        rw [hfun]; split_ifs <;> fun_prop
      have hg_cont : Continuous g := by
        simp only [g, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        fun_prop
      have hg0 : g 0 = f m := by
        dsimp only [g]
        rw [trace_transpose_mul_mul_eq_sum_inner_fin]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : WithLp.toLp 2 ((U 0).col j) = b (tau m j) := by
          ext a; by_cases hj : j = p <;> simp [U, u, hj, i₀]
        rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (tau m j),
          real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 (tau m j),
          one_pow, mul_one]; rfl
      have hg1 : g 1 = f (m + 1) := by
        dsimp only [g]
        rw [trace_transpose_mul_mul_eq_sum_inner_fin]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : WithLp.toLp 2 ((U 1).col j) = b (tau (m + 1) j) := by
          ext a
          by_cases hj : j = p
          · have hu1 : u 1 j = b q := by simp [u, hj]
            have hcol_p : (U 1).col j a = (b q).ofLp a := by
              change (u 1 j).ofLp a = (b q).ofLp a; rw [hu1]
            have hb_q : (b (tau (m + 1) j) : EuclideanSpace ℝ (Fin d)) a = (b q).ofLp a := by
              rw [hj, htau_m1p]
            exact hcol_p.trans hb_q.symm
          · simp [U, u, hj, htau_ne j hj]
        rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (tau (m + 1) j),
          real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 (tau (m + 1) j),
          one_pow, mul_one]; rfl
      obtain ⟨t, _, hgt⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
        hg_cont.continuousOn ⟨hg1 ▸ hfm1, hg0 ▸ hfm0⟩
      exact ⟨U t, hU_mem t, hgt⟩

/-- **Sharp characterization of fair PCA feasibility**: for `k ≤ d` and any joint distribution `Q`
with finite second moment and positive subgroup probabilities, let
`S = secondMomentMatrix (condDist Q 0) id - secondMomentMatrix (condDist Q 1) id`. Then a fair
projection `V ∈ stiefelMatrixSet (Fin d) (Fin k)` exists if and only if the sum of the `d - k`
smallest eigenvalues of `S` is nonpositive and the sum of the `d - k` largest eigenvalues of `S`
is nonnegative. -/
theorem exists_isFairProjection_iff_eigenvalues_sum_bounds {d k : ℕ} (hk : k ≤ d)
    {Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)}
    (hQ : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2 Q)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Q a) :
    let hS : (ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
      ProbabilityTheory.secondMomentMatrix (condDist Q 1) id).IsHermitian :=
      (ProbabilityTheory.isHermitian_secondMomentMatrix _ _).sub
        (ProbabilityTheory.isHermitian_secondMomentMatrix _ _)
    (∃ V : Matrix (Fin d) (Fin k) ℝ, IsFairProjection Q V) ↔
      (∑ j : Fin (d - k), hS.eigenvalues₀ ⟨k + j, by rw [Fintype.card_fin]; omega⟩ ≤ 0 ∧
        0 ≤ ∑ j : Fin (d - k),
          hS.eigenvalues₀
            (Fin.castLE ((Nat.sub_le d k).trans_eq (Fintype.card_fin d).symm) j)) := by
  intro hS
  set S := ProbabilityTheory.secondMomentMatrix (condDist Q 0) id -
    ProbabilityTheory.secondMomentMatrix (condDist Q 1) id
  refine ⟨fun ⟨V, hFair⟩ ↦ ?_, fun ⟨hlow, hhigh⟩ ↦ ?_⟩
  · obtain ⟨hV, hinner⟩ := (isFairProjection_iff_inner_secondMoment_diff hQ hp V).mp hFair
    obtain ⟨U, hU, hVU⟩ := exists_stiefel_compl hk hV
    have hU_tr : (Uᵀ * S * U).trace = 0 := by
      rw [← inner_mul_transpose_left U S, ← complProj_eq_mul_transpose_of_compl hVU, hinner]
    have hU_le : (Uᵀ * S * U).trace ≤
        ∑ j : Fin (d - k),
          hS.eigenvalues₀
            (Fin.castLE ((Nat.sub_le d k).trans_eq (Fintype.card_fin d).symm) j) :=
      hS.trace_transpose_mul_le_sum_eigenvalues₀
        ((Nat.sub_le d k).trans_eq (Fintype.card_fin d).symm) hU
    have hV_le : (Vᵀ * S * V).trace ≤
        ∑ i : Fin k, hS.eigenvalues₀ (Fin.castLE (hk.trans_eq (Fintype.card_fin d).symm) i) :=
      hS.trace_transpose_mul_le_sum_eigenvalues₀ (hk.trans_eq (Fintype.card_fin d).symm) hV
    have hS_tr : S.trace = (Vᵀ * S * V).trace + (Uᵀ * S * U).trace := by
      calc S.trace = ((V * Vᵀ + U * Uᵀ) * S).trace := by rw [hVU, Matrix.one_mul]
        _ = (V * Vᵀ * S).trace + (U * Uᵀ * S).trace := by rw [Matrix.add_mul, Matrix.trace_add]
        _ = (Vᵀ * S * V).trace + (Uᵀ * S * U).trace := by
          rw [Matrix.mul_assoc V Vᵀ S, Matrix.trace_mul_comm V (Vᵀ * S), Matrix.mul_assoc Vᵀ S V,
            Matrix.mul_assoc U Uᵀ S, Matrix.trace_mul_comm U (Uᵀ * S), Matrix.mul_assoc Uᵀ S U]
    have hsplit : S.trace =
        (∑ i : Fin k, hS.eigenvalues₀ (Fin.castLE (hk.trans_eq (Fintype.card_fin d).symm) i)) +
          ∑ j : Fin (d - k), hS.eigenvalues₀ ⟨k + j, by rw [Fintype.card_fin]; omega⟩ := by
      rw [trace_eq_sum_eigenvalues₀_fin hS]
      exact sum_fin_card_split hk hS.eigenvalues₀
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨U, hU, htr⟩ := exists_stiefel_trace_eq_zero_of_eigenvalues_sum_bounds hk hS hlow hhigh
    exact reindex_stiefel_of_compl hk hQ hp hU htr

end Impossibility

end Papers.arxiv_2202_03071
