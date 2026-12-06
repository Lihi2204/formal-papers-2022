module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04844.ComplementarityExactness
public import Papers.arxiv_2206_04844.MotInstance
import Papers.arxiv_2206_04844.MultiMarginalOTCounterexample

/-!
# Multi-Marginal Optimal Transport Exactness and Feasibility Counterexamples

Formalization under standard Lean axioms of the multi-marginal optimal transport (MOT) integration
with the general MPGCC exact $\ell_1$ penalty theory and the feasibility counterexamples from
Hu--Liu (`arXiv:2206.04844v1`, `L1EP-submit.tex`).

## Formalization notes

- When the feasible region $\mathcal{F}$ is empty, the hypotheses of Assumption 1
  (nonemptiness and compactness of $\Omega$) alone do not yield the inclusions of Theorem 2,
  Lemma 2, or Theorem 3. The explicit two-block family `erratumOmega` and the `K = 2` MOT
  instance `motFinSqPolyhedron 2` serve as feasibility counterexamples confirming why nonemptiness
  of `mpgccFeasibleSet Ω` is assumed in `ComplementarityExactness`.
-/

public section

namespace Papers.arxiv_2206_04844

open Optimization (productSet mem_productSet_iff)
open Set Finset Function
open scoped Matrix InnerProductSpace

/-! ### 1. Multi-marginal optimal transport (MOT) integration (Sections 2–3) -/

section MotIntegration

/-- `Fin (K * K)`-indexed polyhedral block $\Omega_i \subseteq \mathbb{R}^{K^2}$ of the MOT
MPGCC obtained by transporting `motVecPolyhedron K` along `motVecToFinSqEquiv K`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motFinSqPolyhedron (K : ℕ) : Fin 3 → Set (EuclideanSpace ℝ (Fin (K * K))) :=
  fun _ ↦ motVecToFinSqEquiv K '' motVecPolyhedron K
/-- Definitional unfolding of `Papers.arxiv_2206_04844.motFinSqPolyhedron`. -/
theorem motFinSqPolyhedron_def (K : ℕ) :
    motFinSqPolyhedron K = fun _ ↦ motVecToFinSqEquiv K '' motVecPolyhedron K := rfl
/-- Membership characterization for `Papers.arxiv_2206_04844.motFinSqPolyhedron`. -/
@[simp, grind =] theorem mem_motFinSqPolyhedron_iff {K : ℕ} {i : Fin 3}
    {x : EuclideanSpace ℝ (Fin (K * K))} :
    x ∈ motFinSqPolyhedron K i ↔ (motVecToFinSqEquiv K).symm x ∈ motVecPolyhedron K := by
  rw [motFinSqPolyhedron_def]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ by simpa using hw,
    fun hx ↦ ⟨(motVecToFinSqEquiv K).symm x, hx, (motVecToFinSqEquiv K).apply_symm_apply x⟩⟩

/-- `Fin (K * K)`-indexed MOT objective transported from `motVecObjective K`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motFinSqObjective (K : ℕ) :
    PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K))) → ℝ :=
  fun z ↦ motVecObjective K ((motVecTripleToFinSqEquiv K).symm z)
/-- Definitional unfolding of `Papers.arxiv_2206_04844.motFinSqObjective`. -/
theorem motFinSqObjective_def (K : ℕ) :
    motFinSqObjective K = fun z ↦ motVecObjective K ((motVecTripleToFinSqEquiv K).symm z) := rfl
/-- Evaluation of `Papers.arxiv_2206_04844.motFinSqObjective`. -/
@[simp] theorem motFinSqObjective_apply (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K)))) :
    motFinSqObjective K z = motVecObjective K ((motVecTripleToFinSqEquiv K).symm z) := rfl

private lemma motVecToFinSqEquiv_symm_ofLp (K : ℕ)
    (x : EuclideanSpace ℝ (Fin (K * K))) (ab : Fin K × Fin K) :
    ((motVecToFinSqEquiv K).symm x).ofLp ab = x.ofLp (finProdFinEquiv ab) := by
  rw [motVecToFinSqEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

private lemma motVecTripleToFinSqEquiv_apply_block (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) (i : Fin 3) :
    motVecTripleToFinSqEquiv K z i = motVecToFinSqEquiv K (z i) := by
  rw [motVecTripleToFinSqEquiv_def, LinearIsometryEquiv.piLpCongrRight_apply]

private lemma motVecTripleToFinSqEquiv_symm_apply_block (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K)))) (i : Fin 3) :
    (motVecTripleToFinSqEquiv K).symm z i = (motVecToFinSqEquiv K).symm (z i) := by
  rw [motVecTripleToFinSqEquiv_def, LinearIsometryEquiv.piLpCongrRight_symm,
    LinearIsometryEquiv.piLpCongrRight_apply]

/-- Each MOT polyhedral block `motFinSqPolyhedron K i` is a convex polyhedron. -/
theorem isConvexPolyhedron_motFinSqPolyhedron (K : ℕ) (i : Fin 3) :
    TauCeti.IsConvexPolyhedron (motFinSqPolyhedron K i) := by
  let A : EuclideanSpace ℝ (Fin (K * K)) →ᴬ[ℝ] EuclideanSpace ℝ (Fin K × Fin K) :=
    (motVecToFinSqEquiv K).symm.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap
  rw [show motFinSqPolyhedron K i = A ⁻¹' motVecPolyhedron K from by
    ext x; rw [mem_motFinSqPolyhedron_iff, Set.mem_preimage]; rfl]
  exact (isConvexPolyhedron_motVecPolyhedron K).preimage A

private lemma nonnegSlice_motFinSqPolyhedron (K : ℕ) (i : Fin 3) :
    nonnegSlice (motFinSqPolyhedron K i) = motVecToFinSqEquiv K '' motVecBlockSet K := by
  ext x; rw [mem_nonnegSlice_iff, mem_motFinSqPolyhedron_iff]
  refine ⟨fun ⟨hxP, hxnn⟩ ↦ ⟨(motVecToFinSqEquiv K).symm x, ?_,
      (motVecToFinSqEquiv K).apply_symm_apply x⟩, ?_⟩
  · rw [mem_motVecBlockSet_iff]
    refine ⟨mem_motVecPolyhedron_iff.mp hxP, fun ab ↦ ?_⟩
    rw [motVecToFinSqEquiv_symm_ofLp]; exact hxnn (finProdFinEquiv ab)
  · rintro ⟨w, hw, rfl⟩; rw [mem_motVecBlockSet_iff] at hw
    refine ⟨by simpa [mem_motVecPolyhedron_iff] using hw.1, fun k ↦ ?_⟩
    have h := hw.2 (finProdFinEquiv.symm k)
    have heq : w.ofLp (finProdFinEquiv.symm k) =
        ((motVecToFinSqEquiv K).symm (motVecToFinSqEquiv K w)).ofLp
          (finProdFinEquiv.symm k) := by simp
    rw [heq, motVecToFinSqEquiv_symm_ofLp, finProdFinEquiv.apply_symm_apply] at h; exact h

/-- `mpgccOmega (motFinSqPolyhedron K)` equals the image of `motVecOmega K` under
`motVecTripleToFinSqEquiv K`. -/
theorem mpgccOmega_motFinSqPolyhedron (K : ℕ) :
    mpgccOmega (motFinSqPolyhedron K) = motVecTripleToFinSqEquiv K '' motVecOmega K := by
  ext z; rw [mpgccOmega_def, mem_productSet_iff]
  refine ⟨fun hz ↦ ⟨(motVecTripleToFinSqEquiv K).symm z, ?_,
      (motVecTripleToFinSqEquiv K).apply_symm_apply z⟩, ?_⟩
  · rw [mem_motVecOmega_iff]; intro i; have hi := hz i
    rw [nonnegSlice_motFinSqPolyhedron] at hi; obtain ⟨w, hw, hwx⟩ := hi
    rw [motVecTripleToFinSqEquiv_symm_apply_block, ← hwx]; simpa using hw
  · rintro ⟨w, hw, rfl⟩ i
    rw [nonnegSlice_motFinSqPolyhedron, motVecTripleToFinSqEquiv_apply_block]
    exact mem_image_of_mem _ (mem_motVecOmega_iff.mp hw i)

/-- Isometric invariance of the complementarity penalty under `motVecTripleToFinSqEquiv K`. -/
theorem compPenalty_motVecTripleToFinSqEquiv (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :
    compPenalty (motVecTripleToFinSqEquiv K z) = motVecPenalty z := by
  rw [compPenalty_apply, motVecPenalty_apply]
  simp only [Fin.sum_univ_three, Finset.sum_filter, motVecTripleToFinSqEquiv_apply_block,
    (motVecToFinSqEquiv K).inner_map_map]
  simp [add_assoc]

/-- `mpgccFeasibleSet (motFinSqPolyhedron K)` equals the image of `motVecFeasibleSet K` under
`motVecTripleToFinSqEquiv K`. -/
theorem mpgccFeasibleSet_motFinSqPolyhedron (K : ℕ) :
    mpgccFeasibleSet (motFinSqPolyhedron K) =
      motVecTripleToFinSqEquiv K '' motVecFeasibleSet K := by
  ext z; rw [mem_mpgccFeasibleSet_iff, mpgccOmega_motFinSqPolyhedron]
  refine ⟨fun ⟨⟨w, hw, hwz⟩, hp⟩ ↦ ⟨w, ?_, hwz⟩, ?_⟩
  · rw [mem_motVecFeasibleSet_iff]; refine ⟨hw, ?_⟩
    rwa [← hwz, compPenalty_motVecTripleToFinSqEquiv] at hp
  · rintro ⟨w, hw, rfl⟩; rw [mem_motVecFeasibleSet_iff] at hw
    exact ⟨mem_image_of_mem _ hw.1, (compPenalty_motVecTripleToFinSqEquiv K w).trans hw.2⟩

/-- The transported MOT objective `motFinSqObjective K` is multi-affine on `PiLp 2`. -/
theorem isMultiAffineLp_motFinSqObjective (K : ℕ) :
    IsMultiAffineLp (motFinSqObjective K) := by
  let e := (motVecToFinSqEquiv K).symm
  let c : EuclideanSpace ℝ (Fin K × Fin K) := motVecEquiv K (motCostMatrix K)
  let L : EuclideanSpace ℝ (Fin (K * K)) →ₗ[ℝ] ℝ := (innerₛₗ ℝ c).comp e.toLinearMap
  let mulLin : EuclideanSpace ℝ (Fin K × Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K × Fin K) :=
    { toFun := fun y ↦ WithLp.toLp 2 (motCouplingMatrix K *ᵥ y.ofLp)
      map_add' := fun u v ↦ by
        ext ij
        change (motCouplingMatrix K *ᵥ (u.ofLp + v.ofLp)) ij =
          (motCouplingMatrix K *ᵥ u.ofLp) ij + (motCouplingMatrix K *ᵥ v.ofLp) ij
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r u ↦ by
        ext ij
        change (motCouplingMatrix K *ᵥ (r • u.ofLp)) ij = r * (motCouplingMatrix K *ᵥ u.ofLp) ij
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  let B : EuclideanSpace ℝ (Fin (K * K)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (K * K)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (innerₛₗ ℝ (e x)).comp (mulLin.comp e.toLinearMap)
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add]
      map_smul' := fun r x ↦ by ext y; simp [map_smul] }
  have heq : motFinSqObjective K = fun z ↦
      (∑ i : Fin 3, L (z i)) + (B (z 0) (z 1) + B (z 0) (z 2) + B (z 1) (z 2)) := by
    ext z; rw [motFinSqObjective_apply, motVecObjective_def]
    simp only [motVecTripleToFinSqEquiv_symm_apply_block]; rfl
  rw [heq]
  exact (isMultiAffineLp_finset_sum Finset.univ fun i _ ↦
    isMultiAffineLp_linearMap_apply (E := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K))) i L).add
      (((isMultiAffineLp_bilinear_blocks (E := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K)))
          (by decide : (0 : Fin 3) ≠ 1) B).add
        (isMultiAffineLp_bilinear_blocks (E := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K)))
          (by decide : (0 : Fin 3) ≠ 2) B)).add
        (isMultiAffineLp_bilinear_blocks (E := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K)))
          (by decide : (1 : Fin 3) ≠ 2) B))

/-- For `K ≥ 2`, `motFinSqObjective K` is not affine, so the MOT MPGCC is not an LPCC. -/
theorem not_isAffine_motFinSqObjective {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ (L : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K))) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ z, motFinSqObjective K z = L z + c := by
  rintro ⟨L, c, hL⟩
  apply not_isAffine_motMatrixObjective hK
  let Φ : (Fin 3 → Matrix (Fin K) (Fin K) ℝ) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K))) :=
    (motVecTripleToFinSqEquiv K).toLinearEquiv.toLinearMap.comp (motVecTripleEquiv K).toLinearMap
  refine ⟨L.comp Φ, c, fun Z ↦ ?_⟩
  have hval := hL (Φ Z)
  have hΦ : (motVecTripleToFinSqEquiv K).symm (Φ Z) = motVecTripleEquiv K Z :=
    (motVecTripleToFinSqEquiv K).symm_apply_apply (motVecTripleEquiv K Z)
  rw [motFinSqObjective_apply, hΦ, motVecObjective_vecTripleEquiv] at hval
  exact hval

/-- For every `K ≥ 4`, the MOT matrix feasible region `motMatrixFeasibleSet K` is nonempty via the
three disjoint cyclic shifts `s = 1, 2, 3`. -/
theorem motMatrixFeasibleSet_nonempty {K : ℕ} (hK : 4 ≤ K) :
    (motMatrixFeasibleSet K).Nonempty := by
  refine ⟨![motShiftMat K 1, motShiftMat K 2, motShiftMat K 3], ?_⟩
  rw [mem_motMatrixFeasibleSet_iff, mem_motMatrixOmega_iff]
  refine ⟨fun i ↦ ?_,
    trace_shiftMat_transpose_mul_eq_zero (by omega) (by omega) (by decide),
    trace_shiftMat_transpose_mul_eq_zero (by omega) (by omega) (by decide),
    trace_shiftMat_transpose_mul_eq_zero (by omega) (by omega) (by decide)⟩
  fin_cases i <;> exact motShiftMat_mem_blockSet (by decide) (by omega)

/-- For every `K ≥ 4`, the vectorized MOT feasible region `motVecFeasibleSet K` is nonempty. -/
theorem motVecFeasibleSet_nonempty {K : ℕ} (hK : 4 ≤ K) : (motVecFeasibleSet K).Nonempty := by
  obtain ⟨Z, hZ⟩ := motMatrixFeasibleSet_nonempty hK
  exact ⟨motVecTripleEquiv K Z, (motVecFeasibleSet_eq_image K).symm ▸ ⟨Z, hZ, rfl⟩⟩

/-- **Exact $\ell_1$ penalty for the MOT MPGCC**: for every `K ≥ 4`, there exists `barBeta > 0`
such that `mpgccPenaltyOptSet (motFinSqPolyhedron K) (motFinSqObjective K) β =
mpgccOptSet (motFinSqPolyhedron K) (motFinSqObjective K)` for all `β ≥ barBeta`. -/
theorem motVec_exact_penalty {K : ℕ} (hK : 4 ≤ K) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccPenaltyOptSet (motFinSqPolyhedron K) (motFinSqObjective K) β =
          mpgccOptSet (motFinSqPolyhedron K) (motFinSqObjective K) := by
  have hFeas : (mpgccFeasibleSet (motFinSqPolyhedron K)).Nonempty := by
    obtain ⟨w, hw⟩ := motVecFeasibleSet_nonempty hK
    rw [mpgccFeasibleSet_motFinSqPolyhedron]
    exact ⟨_, mem_image_of_mem _ hw⟩
  have hne : (mpgccOmega (motFinSqPolyhedron K)).Nonempty := hFeas.mono (feasibleSet_subset _ _)
  have hcomp : IsCompact (mpgccOmega (motFinSqPolyhedron K)) := by
    rw [mpgccOmega_motFinSqPolyhedron]
    exact (isCompact_motVecOmega K).image (motVecTripleToFinSqEquiv K).continuous
  exact mpgcc_exact_penalty hne hcomp (isConvexPolyhedron_motFinSqPolyhedron K)
    (isMultiAffineLp_motFinSqObjective K) hFeas

/-- Concrete `K = 8` witness for `motVec_exact_penalty`. -/
theorem motVec_exact_penalty_eight :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccPenaltyOptSet (motFinSqPolyhedron 8) (motFinSqObjective 8) β =
          mpgccOptSet (motFinSqPolyhedron 8) (motFinSqObjective 8) :=
  motVec_exact_penalty (by decide)

/-- Joint MOT verification for `K > 4` with `4 ∣ K`: verifies all Section 3 hypotheses,
explicit feasibility of `motOptTriple K`, non-affinity of `motFinSqObjective K`, failure of strict
complementarity, failure of the Luo–Pang–Ralph error bound directly on `mpgccOmega` /
`mpgccFeasibleSet`, and exactness of the $\ell_1$ penalty. -/
theorem motVec_exact_penalty_and_no_errorBound {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) :
    (mpgccOmega (motFinSqPolyhedron K)).Nonempty ∧
    IsCompact (mpgccOmega (motFinSqPolyhedron K)) ∧
    (∀ i, TauCeti.IsConvexPolyhedron (motFinSqPolyhedron K i)) ∧
    IsMultiAffineLp (motFinSqObjective K) ∧
    motVecTripleToFinSqEquiv K (motVecTripleEquiv K (motOptTriple K)) ∈
      mpgccFeasibleSet (motFinSqPolyhedron K) ∧
    (¬ ∃ (L : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K))) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ z, motFinSqObjective K z = L z + c) ∧
    (∀ Z ∈ motMatrixFeasibleSet K,
      (∀ r : Fin 3, ∀ i : Fin K, Z r i i = 0) ∧
        ¬ (∀ a b : Fin K, 0 < Z 0 a b + Z 1 a b + Z 2 a b)) ∧
    (¬ ∃ τ : ℝ, 0 < τ ∧
      ∀ z ∈ mpgccOmega (motFinSqPolyhedron K),
        Metric.infDist z (mpgccFeasibleSet (motFinSqPolyhedron K)) ≤ τ * compPenalty z) ∧
    (∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccPenaltyOptSet (motFinSqPolyhedron K) (motFinSqObjective K) β =
          mpgccOptSet (motFinSqPolyhedron K) (motFinSqObjective K)) := by
  have hKpos : 0 < K := by omega
  have hzFeas : motVecTripleToFinSqEquiv K (motVecTripleEquiv K (motOptTriple K)) ∈
      mpgccFeasibleSet (motFinSqPolyhedron K) := by
    rw [mpgccFeasibleSet_motFinSqPolyhedron]
    exact mem_image_of_mem _ (motVecOptTriple_mem_vecFeasibleSet hKpos hK4)
  have hne : (mpgccOmega (motFinSqPolyhedron K)).Nonempty := ⟨_, feasibleSet_subset _ _ hzFeas⟩
  have hcomp : IsCompact (mpgccOmega (motFinSqPolyhedron K)) := by
    rw [mpgccOmega_motFinSqPolyhedron]
    exact (isCompact_motVecOmega K).image (motVecTripleToFinSqEquiv K).continuous
  have herr : ¬ ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ mpgccOmega (motFinSqPolyhedron K),
      Metric.infDist z (mpgccFeasibleSet (motFinSqPolyhedron K)) ≤ τ * compPenalty z := by
    rintro ⟨τ, hτ, hbound⟩; apply not_exists_errorBound_motExample_finSq hK hK4
    refine ⟨τ, hτ, fun z hz ↦ ?_⟩; rw [← mpgccOmega_motFinSqPolyhedron] at hz
    have hb := hbound z hz; rwa [mpgccFeasibleSet_motFinSqPolyhedron, compPenalty_finThree] at hb
  exact ⟨hne, hcomp, isConvexPolyhedron_motFinSqPolyhedron K, isMultiAffineLp_motFinSqObjective K,
    hzFeas, not_isAffine_motFinSqObjective (by omega),
    fun _ hZ ↦ not_strict_complementarity_of_mem_matrixFeasibleSet hKpos hZ, herr,
    motVec_exact_penalty (by omega)⟩

/-- Concrete `K = 8` joint MOT witness combining the exact objective value `416 / 3`, feasibility
of `motOptTriple 8`, failure of the Luo–Pang–Ralph error bound, and exactness of the $\ell_1$
penalty. -/
theorem motVec_exact_penalty_eight_joint_witness :
    motMatrixObjective 8 (motOptTriple 8) = 416 / 3 ∧
    motFinSqObjective 8
      (motVecTripleToFinSqEquiv 8 (motVecTripleEquiv 8 (motOptTriple 8))) = 416 / 3 ∧
    motVecTripleToFinSqEquiv 8 (motVecTripleEquiv 8 (motOptTriple 8)) ∈
      mpgccFeasibleSet (motFinSqPolyhedron 8) ∧
    (¬ ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ mpgccOmega (motFinSqPolyhedron 8),
      Metric.infDist z (mpgccFeasibleSet (motFinSqPolyhedron 8)) ≤ τ * compPenalty z) ∧
    (∃ barBeta : ℝ, 0 < barBeta ∧ ∀ β : ℝ, barBeta ≤ β →
      mpgccPenaltyOptSet (motFinSqPolyhedron 8) (motFinSqObjective 8) β =
        mpgccOptSet (motFinSqPolyhedron 8) (motFinSqObjective 8)) := by
  have hjoint := motVec_exact_penalty_and_no_errorBound (K := 8) (by decide) (by decide)
  have hobj : motFinSqObjective 8
      (motVecTripleToFinSqEquiv 8 (motVecTripleEquiv 8 (motOptTriple 8))) = 416 / 3 := by
    rw [motFinSqObjective_apply, LinearIsometryEquiv.symm_apply_apply,
      motVecObjective_vecTripleEquiv, motOptTriple_eight_objective]
  exact ⟨motOptTriple_eight_objective, hobj, hjoint.2.2.2.2.1,
    hjoint.2.2.2.2.2.2.2.1, hjoint.2.2.2.2.2.2.2.2⟩

end MotIntegration

/-! ### 2. Counterexamples for the omitted feasibility assumption -/

section ErratumCounterexamples

/-- First polyhedral block `[1, 2]²` in `EuclideanSpace ℝ (Fin 2)` for the feasibility
counterexample. -/
@[expose, nolint defsWithUnderscore]
def erratumBlock0 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k : Fin 2, 1 ≤ x k ∧ x k ≤ 2}
/-- Definitional unfolding of `Papers.arxiv_2206_04844.erratumBlock0`. -/
theorem erratumBlock0_def :
    erratumBlock0 = {x : EuclideanSpace ℝ (Fin 2) | ∀ k : Fin 2, 1 ≤ x k ∧ x k ≤ 2} := rfl
/-- Membership characterization for `Papers.arxiv_2206_04844.erratumBlock0`. -/
@[simp, grind =] theorem mem_erratumBlock0_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erratumBlock0 ↔ ∀ k : Fin 2, 1 ≤ x k ∧ x k ≤ 2 := Iff.rfl

/-- Second polyhedral block `{x ∈ [0, 1]² | 1 ≤ x 0 + x 1}` in `EuclideanSpace ℝ (Fin 2)` for
the feasibility counterexample. -/
@[expose, nolint defsWithUnderscore]
def erratumBlock1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1) ∧ 1 ≤ x 0 + x 1}
/-- Definitional unfolding of `Papers.arxiv_2206_04844.erratumBlock1`. -/
theorem erratumBlock1_def :
    erratumBlock1 =
      {x : EuclideanSpace ℝ (Fin 2) | (∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1) ∧ 1 ≤ x 0 + x 1} := rfl
/-- Membership characterization for `Papers.arxiv_2206_04844.erratumBlock1`. -/
@[simp, grind =] theorem mem_erratumBlock1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erratumBlock1 ↔ (∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1) ∧ 1 ≤ x 0 + x 1 := Iff.rfl

/-- Two-block polyhedral family `![erratumBlock0, erratumBlock1]` satisfying compactness and
nonemptiness of `mpgccOmega` while having empty feasible set `mpgccFeasibleSet`. -/
@[expose, nolint defsWithUnderscore]
def erratumOmega : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![erratumBlock0, erratumBlock1]
/-- Definitional unfolding of `Papers.arxiv_2206_04844.erratumOmega`. -/
theorem erratumOmega_def : erratumOmega = ![erratumBlock0, erratumBlock1] := rfl
/-- Block `0` of `erratumOmega` is `erratumBlock0`. -/
@[simp] theorem erratumOmega_zero : erratumOmega 0 = erratumBlock0 := rfl
/-- Block `1` of `erratumOmega` is `erratumBlock1`. -/
@[simp] theorem erratumOmega_one : erratumOmega 1 = erratumBlock1 := rfl

private lemma isConvexPolyhedron_erratumBlock0 : TauCeti.IsConvexPolyhedron erratumBlock0 := by
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![ContinuousAffineMap.const ℝ _ 1 - p0.toContinuousAffineMap,
      p0.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 2,
      ContinuousAffineMap.const ℝ _ 1 - p1.toContinuousAffineMap,
      p1.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 2]
  rw [show erratumBlock0 = {y | ∀ k : Fin 4, g k y ≤ 0} from by
    ext y
    simp only [mem_erratumBlock0_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true, g, Matrix.cons_val_zero,
      Matrix.cons_val_succ, ContinuousAffineMap.coe_sub, Pi.sub_apply,
      ContinuousAffineMap.coe_const, Function.const_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, PiLp.proj_apply, sub_nonpos, p0, p1]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.1, h0.2, h1.1, h1.2⟩,
      fun ⟨h0l, h0u, h1l, h1u⟩ ↦ ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩⟩]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isConvexPolyhedron_erratumBlock1 : TauCeti.IsConvexPolyhedron erratumBlock1 := by
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let g : Fin 5 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![(-p0).toContinuousAffineMap,
      p0.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1,
      (-p1).toContinuousAffineMap,
      p1.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1,
      ContinuousAffineMap.const ℝ _ 1 - (p0 + p1).toContinuousAffineMap]
  rw [show erratumBlock1 = {y | ∀ k : Fin 5, g k y ≤ 0} from by
    ext y
    simp only [mem_erratumBlock1_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true, g, Matrix.cons_val_zero,
      Matrix.cons_val_succ, ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
      ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, add_apply, PiLp.proj_apply, sub_nonpos, p0, p1]
    refine ⟨fun ⟨⟨h0, h1⟩, hsum⟩ ↦ ⟨by linarith, h0.2, by linarith, h1.2, hsum⟩,
      fun ⟨h0l, h0u, h1l, h1u, hsum⟩ ↦ ⟨⟨⟨by linarith, h0u⟩, ⟨by linarith, h1u⟩⟩, hsum⟩⟩]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Both blocks of `erratumOmega` are convex polyhedra. -/
theorem erratumOmega_isConvexPolyhedron (i : Fin 2) :
    TauCeti.IsConvexPolyhedron (erratumOmega i) := by
  fin_cases i
  · exact isConvexPolyhedron_erratumBlock0
  · exact isConvexPolyhedron_erratumBlock1

/-- The penalized domain `mpgccOmega erratumOmega` is nonempty. -/
theorem erratumOmega_nonempty : (mpgccOmega erratumOmega).Nonempty := by
  refine ⟨WithLp.toLp 2 ![!₂[(1 : ℝ), 1], !₂[(1 : ℝ), 0]], ?_⟩
  rw [mem_mpgccOmega_iff_coords]; intro i; fin_cases i
  · exact ⟨fun k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num⟩
  · exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num, by norm_num⟩,
      fun k ↦ by fin_cases k <;> norm_num⟩

/-- The penalized domain `mpgccOmega erratumOmega` is compact. -/
theorem erratumOmega_isCompact : IsCompact (mpgccOmega erratumOmega) := by
  refine isCompact_mpgccOmega_of_isCompact fun i ↦ ?_
  have hsub : erratumOmega i ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg y) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i
    · change y ∈ erratumBlock0 at hy; rw [mem_erratumBlock0_iff] at hy
      have h0 : y.ofLp 0 ^ 2 ≤ 4 := by nlinarith [(hy 0).1, (hy 0).2]
      have h1 : y.ofLp 1 ^ 2 ≤ 4 := by nlinarith [(hy 1).1, (hy 1).2]
      linarith
    · change y ∈ erratumBlock1 at hy; rw [mem_erratumBlock1_iff] at hy
      have h0 : y.ofLp 0 ^ 2 ≤ 1 := by nlinarith [(hy.1 0).1, (hy.1 0).2]
      have h1 : y.ofLp 1 ^ 2 ≤ 1 := by nlinarith [(hy.1 1).1, (hy.1 1).2]
      linarith
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
    (erratumOmega_isConvexPolyhedron i).isClosed hsub

private lemma erratum_inner_ge_one {z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hz0 : z 0 ∈ erratumBlock0) (hz1 : z 1 ∈ erratumBlock1) : 1 ≤ ⟪z 0, z 1⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  have hb00 := (hz0 0).1; have hb01 := (hz0 1).1
  have hb10 := (hz1.1 0).1; have hb11 := (hz1.1 1).1; have hsum := hz1.2
  nlinarith

/-- The feasible set `mpgccFeasibleSet erratumOmega` is empty. -/
theorem erratumFeasibleSet_eq_empty : mpgccFeasibleSet erratumOmega = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  rw [mpgccFeasibleSet_eq_complementarity] at hz
  linarith [erratum_inner_ge_one (hz.1 0).1 (hz.1 1).1, hz.2 0 1 (by decide)]

/-- For zero objective, the constrained optimal solution set `mpgccOptSet erratumOmega 0` is
empty. -/
theorem erratumOptSet_eq_empty :
    mpgccOptSet erratumOmega
        (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ) = ∅ :=
  Set.eq_empty_of_subset_empty
    ((optSet_subset_feasibleSet _ _ _).trans_eq erratumFeasibleSet_eq_empty)

/-- Extreme-point penalized optimal solutions exist on `erratumOmega` for every `β : ℝ`. -/
theorem erratum_extreme_optimal_holds :
    ∀ β : ℝ,
      (mpgccExtremePenaltyOptSet erratumOmega
        (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ) β).Nonempty :=
  mpgcc_extreme_optimal erratumOmega_nonempty erratumOmega_isCompact (isMultiAffineLp_const 0)

/-- Counterexample showing Theorem 2 requires a feasibility assumption:
`erratumOmega` satisfies nonemptiness, compactness, polyhedrality, and multi-affinity of `f = 0`,
yet no `barBeta > 0` yields
`mpgccExtremePenaltyOptSet erratumOmega 0 β ⊆ mpgccOptSet erratumOmega 0`. -/
theorem erratum_partial_exact_penalty_counterexample :
    ¬ ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccExtremePenaltyOptSet erratumOmega 0 β ⊆ mpgccOptSet erratumOmega 0 ∧
        mpgccOptSet erratumOmega 0 ⊆ mpgccPenaltyOptSet erratumOmega 0 β := by
  rintro ⟨barBeta, _, h⟩
  obtain ⟨v, hv⟩ := erratum_extreme_optimal_holds barBeta
  have hvOpt : v ∈ mpgccOptSet erratumOmega
      (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ) := (h barBeta le_rfl).1 hv
  rw [erratumOptSet_eq_empty] at hvOpt; exact hvOpt

/-- Explicit penalized minimizer `((1, 1), (1/2, 1/2))` on `erratumOmega` having a unique
non-extreme block (`i = 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def erratumMidPoint : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![!₂[(1 : ℝ), 1], !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)]]
/-- Definitional unfolding of `Papers.arxiv_2206_04844.erratumMidPoint`. -/
theorem erratumMidPoint_def :
    erratumMidPoint = WithLp.toLp 2 ![!₂[(1 : ℝ), 1], !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)]] := rfl

private lemma erratumMidPoint_mem_omega : erratumMidPoint ∈ mpgccOmega erratumOmega := by
  rw [mem_mpgccOmega_iff_coords]; intro i
  fin_cases i
  · exact ⟨fun k ↦ by fin_cases k <;> norm_num [erratumMidPoint],
      fun k ↦ by fin_cases k <;> norm_num [erratumMidPoint]⟩
  · exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num [erratumMidPoint], by norm_num [erratumMidPoint]⟩,
      fun k ↦ by fin_cases k <;> norm_num [erratumMidPoint]⟩

private lemma compPenalty_erratumMidPoint : compPenalty erratumMidPoint = 1 := by
  rw [compPenalty_finTwo, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [erratumMidPoint]

private lemma one_le_compPenalty_of_mem_erratumOmega
    {z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hz : z ∈ mpgccOmega erratumOmega) : 1 ≤ compPenalty z := by
  rw [compPenalty_finTwo]
  exact erratum_inner_ge_one ((mem_mpgccOmega_iff_coords.mp hz) 0).1
    ((mem_mpgccOmega_iff_coords.mp hz) 1).1

private lemma erratumMidPoint_zero_mem_extremePoints :
    erratumMidPoint 0 ∈ (nonnegSlice (erratumOmega 0)).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num [erratumMidPoint],
      fun k ↦ by fin_cases k <;> norm_num [erratumMidPoint]⟩, ?_⟩
  intro x hx y hy hseg
  rw [mem_nonnegSlice_iff, erratumOmega_zero, mem_erratumBlock0_iff] at hx hy
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have hcoord : ∀ k : Fin 2, x k = erratumMidPoint 0 k ∧ y k = erratumMidPoint 0 k := fun k ↦ by
    have hk : a * x k + b * y k = 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) heq
      fin_cases k <;> simpa [erratumMidPoint, smul_eq_mul] using h0
    have hx1 : 1 ≤ x k := (hx.1 k).1; have hy1 : 1 ≤ y k := (hy.1 k).1
    have hk_val : erratumMidPoint 0 k = 1 := by fin_cases k <;> norm_num [erratumMidPoint]
    rw [hk_val]; exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨PiLp.ext fun k ↦ (hcoord k).1, PiLp.ext fun k ↦ (hcoord k).2⟩

private lemma erratumMidPoint_one_notMem_extremePoints :
    erratumMidPoint 1 ∉ (nonnegSlice (erratumOmega 1)).extremePoints ℝ := by
  intro hext
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hu : u ∈ nonnegSlice (erratumOmega 1) := by
    rw [mem_nonnegSlice_iff, erratumOmega_one, mem_erratumBlock1_iff]
    exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num [u], by norm_num [u]⟩,
      fun k ↦ by fin_cases k <;> norm_num [u]⟩
  have hv : v ∈ nonnegSlice (erratumOmega 1) := by
    rw [mem_nonnegSlice_iff, erratumOmega_one, mem_erratumBlock1_iff]
    exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num [v], by norm_num [v]⟩,
      fun k ↦ by fin_cases k <;> norm_num [v]⟩
  have hseg : erratumMidPoint 1 ∈ openSegment ℝ u v :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext k; fin_cases k <;> norm_num [u, v, erratumMidPoint]⟩
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
    ((mem_extremePoints.mp hext).2 u hu v hv hseg).1
  norm_num [u, erratumMidPoint] at h0

/-- Counterexample showing Lemma 2 requires feasibility: for every `β > 0`
(in particular for all `β ≥ mpgccExactThreshold erratumOmega 0`), `erratumMidPoint` is penalized
optimal for `f = 0`, has a unique non-extreme block (`i = 1`), and yet fails to belong to
`mpgccOptSet erratumOmega 0`. -/
theorem erratum_one_not_extreme_counterexample :
    ∀ β : ℝ, 0 < β →
      erratumMidPoint ∈ mpgccPenaltyOptSet erratumOmega 0 β ∧
        (∃! i : Fin 2, erratumMidPoint i ∉ (nonnegSlice (erratumOmega i)).extremePoints ℝ) ∧
        erratumMidPoint ∉ mpgccOptSet erratumOmega 0 := by
  intro β hβ
  refine ⟨⟨erratumMidPoint_mem_omega, fun z hz ↦ ?_⟩,
    ⟨1, erratumMidPoint_one_notMem_extremePoints, fun i hi ↦ ?_⟩, ?_⟩
  · change (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ) erratumMidPoint +
        β * compPenalty erratumMidPoint ≤
      (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ) z + β * compPenalty z
    simp only [Pi.zero_apply, zero_add, compPenalty_erratumMidPoint, mul_one]
    nlinarith [one_le_compPenalty_of_mem_erratumOmega hz]
  · fin_cases i
    · exact absurd erratumMidPoint_zero_mem_extremePoints hi
    · rfl
  · rw [erratumOptSet_eq_empty]; exact notMem_empty _

/-- Counterexample showing Theorem 3 requires a feasibility assumption: no
`barBeta > 0` makes `mpgccPenaltyOptSet erratumOmega 0 β = mpgccOptSet erratumOmega 0` for all
`β ≥ barBeta`. -/
theorem erratum_exact_penalty_counterexample :
    ¬ ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccPenaltyOptSet erratumOmega 0 β = mpgccOptSet erratumOmega 0 := by
  rintro ⟨barBeta, _, h⟩
  obtain ⟨z, hz⟩ := mpgcc_penaltyOptSet_nonempty erratumOmega_nonempty erratumOmega_isCompact
    (isMultiAffineLp_const (E := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 0) barBeta
  change z ∈ mpgccPenaltyOptSet erratumOmega 0 barBeta at hz
  rw [h barBeta le_rfl, erratumOptSet_eq_empty] at hz; exact hz

/-- At `K = 2`, the MOT feasible set `motVecFeasibleSet 2` is empty, since zero-trace and row-sum
constraints on `2 × 2` nonnegative matrices force `X 0 1 = 1` for all three blocks. -/
theorem motVecFeasibleSet_two_eq_empty : motVecFeasibleSet 2 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  rw [motVecFeasibleSet_eq_image] at hz
  obtain ⟨Z, hZ, rfl⟩ := hz
  rw [mem_motMatrixFeasibleSet_iff, mem_motMatrixOmega_iff] at hZ
  have h01_one : ∀ r : Fin 3, Z r 0 1 = 1 := fun r ↦ by
    have hr := (mem_motMatrixBlockSet_iff.mp (hZ.1 r))
    have htr := hr.2.2.1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
    have h00_nn := hr.2.2.2 0 0; have h11_nn := hr.2.2.2 1 1
    have hrow := congrFun hr.1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one] at hrow
    linarith
  have htr01 := hZ.2.1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two] at htr01
  have hnn0 := (mem_motMatrixBlockSet_iff.mp (hZ.1 0)).2.2.2
  have hnn1 := (mem_motMatrixBlockSet_iff.mp (hZ.1 1)).2.2.2
  have hZ001 := h01_one 0; have hZ101 := h01_one 1
  nlinarith [hnn0 0 0, hnn0 1 0, hnn0 1 1, hnn1 0 0, hnn1 1 0, hnn1 1 1]

/-- Even the MOT instance Eq. (2.1) at `K = 2` satisfies Assumption 1 (`mpgccOmega`
nonempty and compact, polyhedral blocks, multi-affine objective, extreme penalized optima exist for
all `β`), yet has empty feasible set and therefore fails partial exact penalty without a
feasibility hypothesis. -/
theorem motVec_partial_exact_penalty_fails_two :
    (mpgccOmega (motFinSqPolyhedron 2)).Nonempty ∧
    IsCompact (mpgccOmega (motFinSqPolyhedron 2)) ∧
    (∀ i, TauCeti.IsConvexPolyhedron (motFinSqPolyhedron 2 i)) ∧
    IsMultiAffineLp (motFinSqObjective 2) ∧
    mpgccFeasibleSet (motFinSqPolyhedron 2) = ∅ ∧
    (∀ β : ℝ,
      (mpgccExtremePenaltyOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) β).Nonempty) ∧
    ¬ ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccExtremePenaltyOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) β ⊆
            mpgccOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) ∧
          mpgccOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) ⊆
            mpgccPenaltyOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) β := by
  obtain ⟨w, hw⟩ := (isCompactPolyhedron_motVecBlockSet (K := 2) (by decide)).nonempty
  have hne : (mpgccOmega (motFinSqPolyhedron 2)).Nonempty := by
    rw [mpgccOmega_motFinSqPolyhedron]
    exact ⟨_, mem_image_of_mem _
      ((mem_motVecOmega_iff (z := WithLp.toLp 2 fun _ ↦ w)).mpr fun _ ↦ hw)⟩
  have hcomp : IsCompact (mpgccOmega (motFinSqPolyhedron 2)) := by
    rw [mpgccOmega_motFinSqPolyhedron]
    exact (isCompact_motVecOmega 2).image (motVecTripleToFinSqEquiv 2).continuous
  have hFeas : mpgccFeasibleSet (motFinSqPolyhedron 2) = ∅ := by
    rw [mpgccFeasibleSet_motFinSqPolyhedron, motVecFeasibleSet_two_eq_empty, Set.image_empty]
  have hOpt : mpgccOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) = ∅ :=
    Set.eq_empty_of_subset_empty ((optSet_subset_feasibleSet _ _ _).trans_eq hFeas)
  have hext : ∀ β : ℝ,
      (mpgccExtremePenaltyOptSet (motFinSqPolyhedron 2) (motFinSqObjective 2) β).Nonempty :=
    mpgcc_extreme_optimal hne hcomp (isMultiAffineLp_motFinSqObjective 2)
  refine ⟨hne, hcomp, isConvexPolyhedron_motFinSqPolyhedron 2,
    isMultiAffineLp_motFinSqObjective 2, hFeas, hext, ?_⟩
  rintro ⟨barBeta, _, h⟩
  obtain ⟨v, hv⟩ := hext barBeta
  have hvOpt := (h barBeta le_rfl).1 hv
  rw [hOpt] at hvOpt; exact hvOpt

end ErratumCounterexamples

end Papers.arxiv_2206_04844
