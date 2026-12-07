module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConeProjection
public import PaperLib.Optimization.Nonconvex.TailedL0
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Papers.arxiv_2202_10052.AffineFeasibility

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Coordinate Subspaces and Sparse Affine Feasibility Problem (SAFP)

Formalizes Section 6.1 (Sparse Affine Feasibility Problem, SAFP: Lemma ,
Theorem , Theorem ) together with
reusable coordinate-subspace coercivity, contraction, and global convergence theorems of Jan Harold
Alcantara and Ching-pei Lee, *Global convergence and acceleration of projection methods for
feasibility problems involving union convex sets* (`arXiv:2202.10052v4`,
`pm-lcp.tex`, lines 3999–4231), under standard Lean axioms.

## Main declarations

- Coordinate subspaces and Lemma 6.2: uses canonical `ProperCone.coordSubspace` and
  `Optimization.sparseSet`, with
  `Papers.arxiv_2202_10052.nearestPointProj_coordSubspace`,
  `Papers.arxiv_2202_10052.infDist_sq_coordSubspace`,
  `Papers.arxiv_2202_10052.rank_transpose_mul_mul_submatrix`,
  `Papers.arxiv_2202_10052.rank_submatrix_of_coordSubspace_lower_bound`,
  `Papers.arxiv_2202_10052.coordSubspace_coercive_of_rank_submatrix`,
  `Papers.arxiv_2202_10052.coordSubspace_coercive_of_lower_bound`,
  `Papers.arxiv_2202_10052.coordSubspace_gradStep_contraction_of_rank_submatrix`,
  `Papers.arxiv_2202_10052.coordSubspace_gradStep_contraction_of_lower_bound`,
  `Papers.arxiv_2202_10052.affineUcs_global_pdmc_fb`,
  `Papers.arxiv_2202_10052.affineUcs_global_ps_qLinear`.
- Section 6.1 SAFP: `Papers.arxiv_2202_10052.sparseSet_eq_iUnion_coordSubspace`,
  `Papers.arxiv_2202_10052.metricProjSet_sparseSet_eq`,
  `Papers.arxiv_2202_10052.safp_global_pdmc_and_fb`,
  `Papers.arxiv_2202_10052.safp_global_ps_qLinear`,
  `Papers.arxiv_2202_10052.exists_counterexample_safp_pdmc_literal_AAt`,
  `Papers.arxiv_2202_10052.safp_nonvacuity_witness`.

## Source correspondence

- , : `ProperCone.coordSubspace`, `Optimization.sparseSet`,
  `sparseSet_eq_iUnion_coordSubspace`, `metricProjSet_sparseSet_eq`.
- : `rank_transpose_mul_mul_submatrix`.
- Section 6 coordinate-subspace convergence: `coordSubspace_coercive_of_rank_submatrix`,
  `coordSubspace_coercive_of_lower_bound`,
  `coordSubspace_gradStep_contraction_of_rank_submatrix`,
  `coordSubspace_gradStep_contraction_of_lower_bound`, `affineUcs_global_pdmc_fb`,
  `affineUcs_global_ps_qLinear`.
- : `safp_global_pdmc_and_fb`,
  `exists_counterexample_safp_pdmc_literal_AAt`.
- : `safp_global_ps_qLinear`.

## Source notes

In Theorem  (`arXiv:2202.10052v4`, `pm-lcp.tex`, line 4059),
the statement prints $Q \in \{(AA^\top), \mathrm{Id}\}$ instead of
$Q \in \{(AA^\top)^{-1}, \mathrm{Id}\}$ (as used in its proof at line 4095 and in Theorem
). For literal $Q = AA^\top$, PDMC, FB, and PS with stepsizes
$\lambda \in (0, 1/L_Q)$ can diverge geometrically without cluster points (witnessed by
`exists_counterexample_safp_pdmc_literal_AAt`). The repaired theorem `safp_global_pdmc_and_fb`
states and proves the result for $Q \in \{(AA^\top)^{-1}, \mathrm{Id}\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### 1. Coordinate Subspaces, Lemma 6.2, and Coordinate-Subspace Coercivity & Contraction -/

section CoordinateSubspaces

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma inner_euclidean_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simpa using inner_toLp_eq_dotProduct u.ofLp v.ofLp

private lemma norm_sq_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]

private lemma dotProduct_mulVec_transpose {r c : Type*} [Fintype r] [Fintype c]
    (A : Matrix r c ℝ) (u : c → ℝ) (y : r → ℝ) :
    (A *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

private lemma toEuclideanLin_eq_toLp_mulVec {r c : Type*} [Fintype c] [DecidableEq c]
    (A : Matrix r c ℝ) (w : EuclideanSpace ℝ c) :
    A.toEuclideanLin w = WithLp.toLp 2 (A *ᵥ w.ofLp) :=
  Matrix.toLpLin_apply 2 2 A w

/-- Every coordinate subspace `(ProperCone.coordSubspace (Λ : Set n) : Set _)` is nonempty. -/
theorem nonempty_coordSubspace {n : Type*} (Λ : Finset n) :
    (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)).Nonempty :=
  ⟨0, Submodule.zero_mem _⟩

/-- Every coordinate subspace `(ProperCone.coordSubspace (Λ : Set n) : Set _)` is closed. -/
theorem isClosed_coordSubspace {n : Type*} (Λ : Finset n) :
    IsClosed (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) := by
  have heq :
      (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) =
        ⋂ (j : n) (_ : j ∉ Λ), (fun w : EuclideanSpace ℝ n ↦ w j) ⁻¹' {0} := by
    ext w; simp [ProperCone.mem_coordSubspace_iff]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) j)

/-- Every coordinate subspace `(ProperCone.coordSubspace (Λ : Set n) : Set _)` is convex. -/
theorem convex_coordSubspace {n : Type*} (Λ : Finset n) :
    Convex ℝ (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) :=
  (ProperCone.coordSubspace (Λ : Set n)).convex

/-- Nearest-point projection onto `ProperCone.coordSubspace (Λ : Set n)` is coordinate restriction
`Matrix.vecRestrict`. -/
theorem nearestPointProj_coordSubspace {n : Type*} [Fintype n] [DecidableEq n] (Λ : Finset n)
    (w : EuclideanSpace ℝ n) :
    Metric.nearestPointProj (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) w =
      WithLp.toLp 2 (Matrix.vecRestrict Λ w.ofLp) := by
  set p : EuclideanSpace ℝ n := WithLp.toLp 2 (Matrix.vecRestrict Λ w.ofLp)
  have hp_mem : p ∈ (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) :=
    ProperCone.mem_coordSubspace_iff.mpr fun j hj ↦ by simp [p, Finset.mem_coe.not.mp hj]
  have hunp : w ∈ Metric.unpSet (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n))
    := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_coordSubspace Λ)
      (isClosed_coordSubspace Λ) (convex_coordSubspace Λ)]
    exact Set.mem_univ w
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  refine Metric.mem_metricProjSet_iff.mpr ⟨hp_mem, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have horth : ⟪w - p, p - q⟫ = 0 := by
    rw [inner_euclidean_eq_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ Λ
    · simp [p, hj]
    · have hq0 : q.ofLp j = 0 :=
      ProperCone.mem_coordSubspace_iff.mp hq j (Finset.mem_coe.not.mpr hj)
      simp [p, hj, hq0]
  have hsq : ‖w - q‖ ^ 2 = ‖w - p‖ ^ 2 + ‖p - q‖ ^ 2 := by
    rw [show w - q = (w - p) + (p - q) by abel, norm_add_sq_real, horth]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p - q‖])

/-- Squared distance to `ProperCone.coordSubspace (Λ : Set n)`:
$\mathrm{dist}(w, R_{\Lambda})^2 = \|w_{\Lambda^c}\|^2$. -/
theorem infDist_sq_coordSubspace {n : Type*} [Fintype n] [DecidableEq n] (Λ : Finset n)
    (w : EuclideanSpace ℝ n) :
    Metric.infDist w (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) ^ 2 =
      ‖(WithLp.toLp 2 (Matrix.vecRestrict Λᶜ w.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 := by
  have hunp : w ∈ Metric.unpSet (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n))
    := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_coordSubspace Λ)
      (isClosed_coordSubspace Λ) (convex_coordSubspace Λ)]
    exact Set.mem_univ w
  rw [← Metric.dist_nearestPointProj_of_mem_unpSet hunp, nearestPointProj_coordSubspace Λ w,
    dist_eq_norm]
  congr 2; ext j; by_cases hj : j ∈ Λ <;> simp [hj]

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma posDef_transpose_mul_self_of_mulVec_injective {r c : Type*} [Fintype r] [Fintype c]
    {B : Matrix r c ℝ} (hinj : Function.Injective B.mulVec) : (Bᵀ * B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · have hne : B *ᵥ u ≠ 0 := fun h0 ↦ hu (hinj (h0.trans (Matrix.mulVec_zero _).symm))
    have hpos : 0 < ‖(WithLp.toLp 2 (B *ᵥ u) : EuclideanSpace ℝ r)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun hlp ↦ hne (congrArg WithLp.ofLp hlp))
    rw [norm_sq_toLp_eq_dotProduct] at hpos
    rw [star_trivial, dotProduct_comm, ← Matrix.mulVec_mulVec, dotProduct_comm,
      ← dotProduct_mulVec_transpose]
    exact hpos

private lemma exists_lower_bound_of_mulVec_injective {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] {B : Matrix r c ℝ} (hinj : Function.Injective B.mulVec) :
    ∃ lamMin > (0 : ℝ), ∀ u : EuclideanSpace ℝ c, lamMin * ‖u‖ ^ 2 ≤ ‖B.toEuclideanLin u‖ ^ 2 := by
  by_cases hc : IsEmpty c
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hu : u = 0 := by ext i; exact hc.elim i
    simp [hu]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hc
    let S : Set (EuclideanSpace ℝ c) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
    have hcont : Continuous (fun u : EuclideanSpace ℝ c ↦ ‖B.toEuclideanLin u‖ ^ 2) :=
      (B.toEuclideanLin.toContinuousLinearMap.continuous.norm).pow 2
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ c) 1).exists_isMinOn hS_ne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖u₀‖ = 1 := by simpa [S] using hu₀S
      rw [h0, norm_zero] at h1; norm_num at h1
    have hBu₀_ne : B.toEuclideanLin u₀ ≠ 0 := fun h0 ↦ hu₀_ne <| WithLp.ofLp_injective 2 <| hinj <|
      by simpa [toEuclideanLin_eq_toLp_mulVec] using congrArg WithLp.ofLp h0
    refine ⟨‖B.toEuclideanLin u₀‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hBu₀_ne), fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : EuclideanSpace ℝ c := ‖u‖⁻¹ • u
      have hvS : v ∈ S := by
        simp [S, v, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hmin : ‖B.toEuclideanLin u₀‖ ^ 2 ≤ ‖B.toEuclideanLin v‖ ^ 2 := hu₀_min hvS
      have hBv : ‖B.toEuclideanLin v‖ ^ 2 = ‖u‖⁻¹ ^ 2 * ‖B.toEuclideanLin u‖ ^ 2 := by
        simp [v, map_smul, norm_smul, mul_pow]
      rw [hBv] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u‖)
      have hcancel :
          ‖u‖⁻¹ ^ 2 * ‖B.toEuclideanLin u‖ ^ 2 * ‖u‖ ^ 2 = ‖B.toEuclideanLin u‖ ^ 2 := by
        field_simp [hnorm_pos.ne']
      linarith

/-- **Lemma 6.2**: if $\mathrm{rank}(A) = \mathrm{rank}(Q) = |m|$ and
$\mathrm{rank}(A_{:,\Lambda}) = |\Lambda|$, then $(A^\top Q A)_{:,\Lambda}$ has full column rank
$|\Lambda|$, its Gram matrix $(A^\top Q A)_{:,\Lambda}^\top (A^\top Q A)_{:,\Lambda}$ is positive
definite, and there exists $\lambda_{\min} > 0$ such that
$\lambda_{\min}\|u\|^2 \le \|(A^\top Q A)_{:,\Lambda} u\|^2$ for all $u \in \mathbb{R}^\Lambda$. -/
theorem rank_transpose_mul_mul_submatrix [DecidableEq n] {A : Matrix m n ℝ} {Q : Matrix m m ℝ}
    {Λ : Finset n} (hA : A.rank = Fintype.card m) (hQ : Q.rank = Fintype.card m)
    (hAΛ : (A.submatrix id (Subtype.val : Λ → n)).rank = Λ.card) :
    ((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n)).rank = Λ.card ∧
      (((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n))ᵀ *
          ((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n))).PosDef ∧
      ∃ lamMin > (0 : ℝ), ∀ u : EuclideanSpace ℝ Λ,
        lamMin * ‖u‖ ^ 2 ≤
          ‖((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n)).toEuclideanLin u‖ ^ 2 := by
  have hAt_inj : Function.Injective Aᵀ.mulVec :=
    (hasFullRowRank_iff_rank_eq_card.mpr hA).transpose_mulVec_injective
  have hQ_inj : Function.Injective Q.mulVec :=
    (rank_eq_card_iff_mulVec_injective Q).mp hQ
  have hAΛ_inj : Function.Injective (A.submatrix id (Subtype.val : Λ → n)).mulVec :=
    (rank_eq_card_iff_mulVec_injective _).mp (by simpa [Fintype.card_coe] using hAΛ)
  have hcomp : ((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n)).mulVec =
      Aᵀ.mulVec ∘ Q.mulVec ∘ (A.submatrix id (Subtype.val : Λ → n)).mulVec := by
    ext u i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hinj : Function.Injective ((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n)).mulVec := by
    rw [hcomp]; exact hAt_inj.comp (hQ_inj.comp hAΛ_inj)
  refine ⟨?_, posDef_transpose_mul_self_of_mulVec_injective hinj,
    exists_lower_bound_of_mulVec_injective hinj⟩
  simpa [Fintype.card_coe] using (rank_eq_card_iff_mulVec_injective _).mpr hinj

/-- A quadratic lower bound $\nu\|w\|^2 \le \|A w\|^2$ on `ProperCone.coordSubspace (Λ : Set n)`
implies full column rank $\mathrm{rank}(A_{:,\Lambda}) = |\Lambda|$. -/
theorem rank_submatrix_of_coordSubspace_lower_bound [DecidableEq n] {A : Matrix m n ℝ}
    {Λ : Finset n}
    (hν : ∃ ν > (0 : ℝ),
      ∀ w ∈ (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)),
        ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2) :
    (A.submatrix id (Subtype.val : Λ → n)).rank = Λ.card := by
  obtain ⟨ν, hν_pos, hbd⟩ := hν
  suffices hinj : Function.Injective (A.submatrix id (Subtype.val : Λ → n)).mulVec by
    simpa [Fintype.card_coe] using (rank_eq_card_iff_mulVec_injective _).mpr hinj
  change Function.Injective (A.submatrix id (Subtype.val : Λ → n)).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ if h : j ∈ Λ then u ⟨j, h⟩ else 0
  have hw_mem : w ∈ (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) :=
    ProperCone.mem_coordSubspace_iff.mpr fun j hj ↦ by simp [w, Finset.mem_coe.not.mp hj]
  have hAw : A.toEuclideanLin w = 0 := by
    rw [toEuclideanLin_eq_toLp_mulVec]
    ext i
    have hui : (A.submatrix id (Subtype.val : Λ → n) *ᵥ u) i = 0 :=
      congrFun (LinearMap.mem_ker.mp hu) i
    simp only [PiLp.zero_apply]
    rw [← hui]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, w]
    calc ∑ j : n, A i j * (if h : j ∈ Λ then u ⟨j, h⟩ else 0)
        = ∑ j ∈ Λ, A i j * (if h : j ∈ Λ then u ⟨j, h⟩ else 0) :=
          (Finset.sum_subset (Finset.subset_univ Λ) fun j _ hj ↦ by simp [hj]).symm
      _ = ∑ k : Λ, A i k.1 * u k := by
          rw [← Finset.sum_coe_sort Λ (fun j ↦ A i j * (if h : j ∈ Λ then u ⟨j, h⟩ else 0))]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  have hle := hbd w hw_mem
  rw [hAw, norm_zero, zero_pow two_ne_zero] at hle
  have hw0 : w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  ext ⟨j, hj⟩
  have h0 := congrFun (congrArg WithLp.ofLp hw0) j
  simpa [w, hj] using h0

omit [Fintype m] in
private lemma submatrix_mulVec_restrict {r : Type*} [DecidableEq n]
    (M : Matrix r n ℝ) (Λ : Finset n) (v : n → ℝ) :
    M.submatrix id (Subtype.val : Λ → n) *ᵥ (fun k : Λ ↦ v k.1) = M *ᵥ Matrix.vecRestrict Λ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.vecRestrict_apply]
  rw [Finset.sum_coe_sort Λ (fun j ↦ M i j * v j)]
  symm
  calc ∑ j : n, M i j * (if j ∈ Λ then v j else 0)
      = ∑ j : n, if j ∈ Λ then M i j * v j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = ∑ j ∈ Λ, M i j * v j := by simp [Finset.sum_ite_mem]

omit [Fintype m] in
private lemma norm_sq_restrict_eq_norm_sq_subtype [DecidableEq n] (Λ : Finset n) (v : n → ℝ) :
    ‖(WithLp.toLp 2 (fun k : Λ ↦ v k.1) : EuclideanSpace ℝ Λ)‖ ^ 2 =
      ‖(WithLp.toLp 2 (Matrix.vecRestrict Λ v) : EuclideanSpace ℝ n)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change ∑ k : Λ, v k.1 ^ 2 = ∑ j : n, (Matrix.vecRestrict Λ v j) ^ 2
  rw [Finset.sum_coe_sort Λ (fun j ↦ v j ^ 2)]
  symm
  calc ∑ j : n, (if j ∈ Λ then v j else 0) ^ 2
      = ∑ j : n, if j ∈ Λ then v j ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ = ∑ j ∈ Λ, v j ^ 2 := by simp [Finset.sum_ite_mem]

private lemma rank_Q_of_eq [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    {Q : Matrix m m ℝ} (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) : Q.rank = Fintype.card m := by
  rcases hQ with rfl | rfl
  · refine (rank_eq_card_iff_mulVec_injective _).mpr ?_
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit
    intro x y hxy
    have h := congrArg ((A * Aᵀ) *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit] using h
  · exact (rank_eq_card_iff_mulVec_injective 1).mpr (by simp [Function.Injective])

omit [Fintype m] in
private lemma coercive_quad_add_compl_aux {r : Type*} [Fintype r] [DecidableEq n]
    (M : Matrix r n ℝ) (c : EuclideanSpace ℝ r) (Λ : Finset n)
    (hMΛ : Function.Injective (M.submatrix id (Subtype.val : Λ → n)).mulVec) :
    Tendsto (fun w : EuclideanSpace ℝ n ↦
        (1 / 2 : ℝ) * ‖M.toEuclideanLin w - c‖ ^ 2 +
          (1 / 2 : ℝ) *
            ‖(WithLp.toLp 2 (Matrix.vecRestrict Λᶜ w.ofLp) : EuclideanSpace ℝ n)‖ ^ 2)
      (cocompact (EuclideanSpace ℝ n)) atTop := by
  obtain ⟨μ, hμ_pos, hμ⟩ := exists_lower_bound_of_mulVec_injective hMΛ
  set K : ℝ := ‖M.toEuclideanLin.toContinuousLinearMap‖
  set C : ℝ := ‖c‖
  set D : ℝ := 6 + 6 * K ^ 2 + 2 * μ
  have hD_pos : 0 < D := by positivity
  have hquad_low : ∀ w : EuclideanSpace ℝ n,
      (μ / D) * ‖w‖ ^ 2 - (3 * C ^ 2) / D ≤
        (1 / 2 : ℝ) * ‖M.toEuclideanLin w - c‖ ^ 2 +
          (1 / 2 : ℝ) *
            ‖(WithLp.toLp 2 (Matrix.vecRestrict Λᶜ w.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 := by
    intro w
    set wΛ : EuclideanSpace ℝ n := WithLp.toLp 2 (Matrix.vecRestrict Λ w.ofLp)
    set wC : EuclideanSpace ℝ n := WithLp.toLp 2 (Matrix.vecRestrict Λᶜ w.ofLp)
    have hw_split : w = wΛ + wC := by
      ext j; simp [wΛ, wC]; by_cases hj : j ∈ Λ <;> simp [hj]
    have hnorm_split : ‖w‖ ^ 2 = ‖wΛ‖ ^ 2 + ‖wC‖ ^ 2 := by
      have h1 := Matrix.vecL2NormSq_vecRestrict_add_compl Λ w.ofLp
      rw [← Matrix.sq_vecL2Norm, ← Matrix.sq_vecL2Norm, ← Matrix.sq_vecL2Norm,
        Matrix.vecL2Norm_eq_norm_toLp, Matrix.vecL2Norm_eq_norm_toLp,
        Matrix.vecL2Norm_eq_norm_toLp] at h1
      simpa [wΛ, wC] using h1.symm
    have hMΛ_bd : μ * ‖wΛ‖ ^ 2 ≤ ‖M.toEuclideanLin wΛ‖ ^ 2 := by
      have h1 := hμ (WithLp.toLp 2 fun k : Λ ↦ w.ofLp k.1)
      rw [norm_sq_restrict_eq_norm_sq_subtype Λ w.ofLp] at h1
      have h2 : (M.submatrix id (Subtype.val : Λ → n)).toEuclideanLin
          (WithLp.toLp 2 fun k : Λ ↦ w.ofLp k.1) = M.toEuclideanLin wΛ := by
        rw [toEuclideanLin_eq_toLp_mulVec, toEuclideanLin_eq_toLp_mulVec]
        exact congrArg (WithLp.toLp 2) (submatrix_mulVec_restrict M Λ w.ofLp)
      rwa [h2] at h1
    have htri : ‖M.toEuclideanLin wΛ‖ ≤ ‖M.toEuclideanLin w - c‖ + K * ‖wC‖ + C := by
      have heq : M.toEuclideanLin wΛ = (M.toEuclideanLin w - c) + (c - M.toEuclideanLin wC) := by
        rw [hw_split, map_add]; abel
      calc ‖M.toEuclideanLin wΛ‖
          ≤ ‖M.toEuclideanLin w - c‖ + ‖c - M.toEuclideanLin wC‖ := heq ▸ norm_add_le _ _
        _ ≤ ‖M.toEuclideanLin w - c‖ + (‖c‖ + ‖M.toEuclideanLin wC‖) :=
            add_le_add le_rfl (norm_sub_le _ _)
        _ ≤ ‖M.toEuclideanLin w - c‖ + (C + K * ‖wC‖) :=
            add_le_add le_rfl
              (add_le_add le_rfl (M.toEuclideanLin.toContinuousLinearMap.le_opNorm wC))
        _ = ‖M.toEuclideanLin w - c‖ + K * ‖wC‖ + C := by ring
    have hsq3 : ‖M.toEuclideanLin wΛ‖ ^ 2 ≤
        3 * ‖M.toEuclideanLin w - c‖ ^ 2 + 3 * K ^ 2 * ‖wC‖ ^ 2 + 3 * C ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖M.toEuclideanLin w - c‖ - K * ‖wC‖),
        sq_nonneg (K * ‖wC‖ - C), sq_nonneg (C - ‖M.toEuclideanLin w - c‖)]
    have hkey : μ * ‖w‖ ^ 2 ≤
        D * ((1 / 2 : ℝ) * ‖M.toEuclideanLin w - c‖ ^ 2 + (1 / 2 : ℝ) * ‖wC‖ ^ 2) + 3 * C ^ 2 := by
      have hD1 : 3 ≤ D / 2 := by dsimp [D]; nlinarith [sq_nonneg K]
      have hD2 : 3 * K ^ 2 + μ ≤ D / 2 := by dsimp [D]; linarith
      nlinarith [sq_nonneg ‖M.toEuclideanLin w - c‖, sq_nonneg ‖wC‖]
    rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hD_pos]; linarith
  have hlim : Tendsto (fun w : EuclideanSpace ℝ n ↦ (μ / D) * ‖w‖ ^ 2 - (3 * C ^ 2) / D)
      (cocompact (EuclideanSpace ℝ n)) atTop :=
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ n))).const_mul_atTop
        (div_pos hμ_pos hD_pos)).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono hquad_low hlim

/-- **Coordinate-subspace coercivity** (reusable for Section 6.1 SAFP and Section 6.2 LCP): if
$A$ has full row rank, $Q \in \{(A A^\top)^{-1}, I\}$, and $\mathrm{rank}(A_{:,\Lambda}) =
|\Lambda|$, then $w \mapsto f_Q(w) + \frac{1}{2}\mathrm{dist}(w, R_\Lambda)^2$ is coercive. -/
theorem coordSubspace_coercive_of_rank_submatrix [DecidableEq m]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m) {Λ : Finset n}
    (hAΛ : (A.submatrix id (Subtype.val : Λ → n)).rank = Λ.card) :
    Tendsto (fun w ↦ quadAffineObj A Q b w +
        (1 / 2 : ℝ) * Metric.infDist w (ProperCone.coordSubspace (Λ : Set n) : Set _) ^ 2)
      (cocompact (EuclideanSpace ℝ n)) atTop := by
  classical
  rcases hQ with rfl | rfl
  · have hrank := (rank_transpose_mul_mul_submatrix (hasFullRowRank_iff_rank_eq_card.mp hA)
      (rank_Q_of_eq hA (Or.inl rfl)) hAΛ).1
    have hinj : Function.Injective
        ((A.pinv * A).submatrix id (Subtype.val : Λ → n)).mulVec :=
      (rank_eq_card_iff_mulVec_injective _).mp (by
        simpa [pinv_eq_transpose_mul_inv hA, Fintype.card_coe] using hrank)
    have hfun : (fun w ↦ quadAffineObj A (A * Aᵀ)⁻¹ b w +
        (1 / 2 : ℝ) * Metric.infDist w (ProperCone.coordSubspace (Λ : Set n) : Set _) ^ 2) =
      fun w ↦ (1 / 2 : ℝ) * ‖(A.pinv * A).toEuclideanLin w -
          A.pinv.toEuclideanLin b‖ ^ 2 +
        (1 / 2 : ℝ) *
          ‖(WithLp.toLp 2 (Matrix.vecRestrict Λᶜ w.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 := by
      ext w
      rw [quadAffineObj_inv_mul_transpose hA b w, infDist_sq_affineSet hA b w,
        infDist_sq_coordSubspace Λ w]
      have h1 : (WithLp.toLp 2 (A.pinv *ᵥ (A *ᵥ w.ofLp - b.ofLp)) : EuclideanSpace ℝ n) =
          (A.pinv * A).toEuclideanLin w - A.pinv.toEuclideanLin b := by
        ext j; simp [toEuclideanLin_eq_toLp_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
      rw [h1]
    rw [hfun]
    exact coercive_quad_add_compl_aux (A.pinv * A) (A.pinv.toEuclideanLin b)
      Λ hinj
  · have hinj : Function.Injective (A.submatrix id (Subtype.val : Λ → n)).mulVec :=
      (rank_eq_card_iff_mulVec_injective _).mp (by simpa [Fintype.card_coe] using hAΛ)
    have hfun : (fun w ↦ quadAffineObj A 1 b w +
        (1 / 2 : ℝ) * Metric.infDist w (ProperCone.coordSubspace (Λ : Set n) : Set _) ^ 2) =
      fun w ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin w - b‖ ^ 2 +
        (1 / 2 : ℝ) *
          ‖(WithLp.toLp 2 (Matrix.vecRestrict Λᶜ w.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 := by
      ext w; rw [quadAffineObj_one A b w, infDist_sq_coordSubspace Λ w]
    rw [hfun]
    exact coercive_quad_add_compl_aux A b Λ hinj

/-- Coordinate-subspace coercivity from a lower bound $\nu\|w\|^2 \le \|A w\|^2$ on
`ProperCone.coordSubspace (Λ : Set n)`. -/
theorem coordSubspace_coercive_of_lower_bound [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m) {Λ : Finset n}
    (hν : ∃ ν > (0 : ℝ),
      ∀ w ∈ (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)),
        ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2) :
    Tendsto (fun w ↦ quadAffineObj A Q b w +
        (1 / 2 : ℝ) * Metric.infDist w (ProperCone.coordSubspace (Λ : Set n) : Set _) ^ 2)
      (cocompact (EuclideanSpace ℝ n)) atTop :=
  coordSubspace_coercive_of_rank_submatrix hA hQ b
    (rank_submatrix_of_coordSubspace_lower_bound hν)

/-- **Coordinate-subspace gradient-step contraction** (reusable for Section 6.1 SAFP and
Section 6.2 LCP): under full row rank of $A$, $Q \in \{(A A^\top)^{-1}, I\}$,
$\mathrm{rank}(A_{:,\Lambda}) = |\Lambda|$, and $0 < \lambda \le L_Q^{-1}$, the gradient step
$w \mapsto w - \lambda \nabla f_Q(w)$ is a contraction on
`ProperCone.coordSubspace (Λ : Set n)`. -/
theorem coordSubspace_gradStep_contraction_of_rank_submatrix [DecidableEq m]
    [Nonempty m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m) {Λ : Finset n}
    (hAΛ : (A.submatrix id (Subtype.val : Λ → n)).rank = Λ.card)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (quadAffineLip A Q)⁻¹) :
    ∃ κ ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal κ) (fun x ↦ x - (lam : ℝ) • quadAffineGrad A Q b x)
        (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) := by
  classical
  obtain ⟨lamMin, hlamMin_pos, hlamMin⟩ := (rank_transpose_mul_mul_submatrix
    (hasFullRowRank_iff_rank_eq_card.mp hA) (rank_Q_of_eq hA hQ) hAΛ).2.2
  set L : ℝ := quadAffineLip A Q
  have hL_pos : 0 < L := quadAffineLip_pos hA hQ
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam_pos
  have hcoeff_neg : (lam : ℝ) ^ 2 - 2 * (lam : ℝ) / L < 0 := by
    have h1 : (lam : ℝ) * L ≤ 1 := by
      simpa [inv_mul_cancel₀ hL_pos.ne'] using mul_le_mul_of_nonneg_right hlam_le hL_pos.le
    have h2 : (lam : ℝ) < 2 / L := (lt_div_iff₀ hL_pos).mpr (by linarith)
    have h3 : (lam : ℝ) ^ 2 < (lam : ℝ) * (2 / L) := by nlinarith
    linarith [show (lam : ℝ) * (2 / L) = 2 * (lam : ℝ) / L by ring]
  set κsq : ℝ := max 0 (1 + ((lam : ℝ) ^ 2 - 2 * (lam : ℝ) / L) * lamMin)
  set κ : ℝ := Real.sqrt κsq
  have hκ_mem : κ ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact max_lt zero_lt_one (by nlinarith)
  refine ⟨κ, hκ_mem, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal κ hκ_mem.1, dist_eq_norm, dist_eq_norm]
  have hgrad_low :
      lamMin * ‖x - y‖ ^ 2 ≤ ‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 := by
    let u : EuclideanSpace ℝ Λ := WithLp.toLp 2 fun k : Λ ↦ (x - y).ofLp k.1
    have hu_norm : ‖u‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_sq_restrict_eq_norm_sq_subtype Λ (x - y).ofLp]
      congr 2; ext j
      by_cases hj : j ∈ Λ
      · simp [hj]
      · have hj' : j ∉ (Λ : Set n) := Finset.mem_coe.not.mpr hj
        simp [hj, ProperCone.mem_coordSubspace_iff.mp hx j hj',
          ProperCone.mem_coordSubspace_iff.mp hy j hj']
    have hAu : ((Aᵀ * Q * A).submatrix id (Subtype.val : Λ → n)).toEuclideanLin u =
        quadAffineGrad A Q b x - quadAffineGrad A Q b y := by
      rw [quadAffineGrad_sub, toEuclideanLin_eq_toLp_mulVec]
      congr 1
      have hres := submatrix_mulVec_restrict (Aᵀ * Q * A) Λ (x - y).ofLp
      have hself : Matrix.vecRestrict Λ (x - y).ofLp = x.ofLp - y.ofLp := by
        ext j
        by_cases hj : j ∈ Λ
        · simp [hj]
        · have hj' : j ∉ (Λ : Set n) := Finset.mem_coe.not.mpr hj
          simp [hj, ProperCone.mem_coordSubspace_iff.mp hx j hj',
            ProperCone.mem_coordSubspace_iff.mp hy j hj']
      rw [hself] at hres
      exact hres
    simpa only [hu_norm, hAu] using hlamMin u
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL_pos
    (convexOn_quadAffineObj hA hQ b) (hasLipschitzGrad_quadAffineObj hA hQ b).hasFDerivAt
    (hasLipschitzGrad_quadAffineObj hA hQ b).apply_le_add_inner_add_div_norm_sq x y
  have hexp : ‖(x - (lam : ℝ) • quadAffineGrad A Q b x) -
      (y - (lam : ℝ) • quadAffineGrad A Q b y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * (lam : ℝ) * ⟪quadAffineGrad A Q b x - quadAffineGrad A Q b y, x - y⟫ +
        (lam : ℝ) ^ 2 * ‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 := by
    rw [show (x - (lam : ℝ) • quadAffineGrad A Q b x) - (y - (lam : ℝ) • quadAffineGrad A Q b y) =
        (x - y) - (lam : ℝ) • (quadAffineGrad A Q b x - quadAffineGrad A Q b y) by
          rw [smul_sub]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam'.le, real_inner_smul_right,
      real_inner_comm (x - y), mul_pow]
    ring
  have hinner_bd : ‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 / L ≤
      ⟪quadAffineGrad A Q b x - quadAffineGrad A Q b y, x - y⟫ :=
    (div_le_iff₀' hL_pos).mpr hbh
  have hstep_sq : ‖(x - (lam : ℝ) • quadAffineGrad A Q b x) -
      (y - (lam : ℝ) • quadAffineGrad A Q b y)‖ ^ 2 ≤ κ ^ 2 * ‖x - y‖ ^ 2 := by
    have hκsq_eq : κ ^ 2 = κsq := Real.sq_sqrt (le_max_left _ _)
    have hle1 : ‖(x - (lam : ℝ) • quadAffineGrad A Q b x) -
        (y - (lam : ℝ) • quadAffineGrad A Q b y)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 + ((lam : ℝ) ^ 2 - 2 * (lam : ℝ) / L) *
          ‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hinner_bd (by positivity : (0 : ℝ) ≤ 2 * (lam : ℝ))
      have h3 : 2 * (lam : ℝ) * (‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 / L) =
          (2 * (lam : ℝ) / L) * ‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 := by ring
      linarith
    have hle2 : ((lam : ℝ) ^ 2 - 2 * (lam : ℝ) / L) *
        ‖quadAffineGrad A Q b x - quadAffineGrad A Q b y‖ ^ 2 ≤
        ((lam : ℝ) ^ 2 - 2 * (lam : ℝ) / L) * (lamMin * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonpos_left hgrad_low hcoeff_neg.le
    have hle3 : 1 + ((lam : ℝ) ^ 2 - 2 * (lam : ℝ) / L) * lamMin ≤ κsq := le_max_right _ _
    rw [hκsq_eq]; nlinarith [sq_nonneg ‖x - y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hκ_mem.1 (norm_nonneg _))).mp
    (by simpa [mul_pow] using hstep_sq)

/-- Coordinate-subspace gradient-step contraction from a lower bound $\nu\|w\|^2 \le \|A w\|^2$ on
`ProperCone.coordSubspace (Λ : Set n)`. -/
theorem coordSubspace_gradStep_contraction_of_lower_bound [DecidableEq m] [DecidableEq n]
    [Nonempty m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m) {Λ : Finset n}
    (hν : ∃ ν > (0 : ℝ),
      ∀ w ∈ (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)),
        ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (quadAffineLip A Q)⁻¹) :
    ∃ κ ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal κ) (fun x ↦ x - (lam : ℝ) • quadAffineGrad A Q b x)
        (ProperCone.coordSubspace (Λ : Set n) : Set (EuclideanSpace ℝ n)) :=
  coordSubspace_gradStep_contraction_of_rank_submatrix hA hQ b
    (rank_submatrix_of_coordSubspace_lower_bound hν) hlam_pos hlam_le

/-- **Reusable Section 6 PDMC and FB convergence theorem** for any finite union `⋃ j, R j` of
nonempty closed convex subsets of coordinate subspaces `ProperCone.coordSubspace (Λ j : Set n)` on
which `A_{:, Λ j}` has full column rank (applies directly to both Section 6.1 SAFP and
Section 6.2 LCP). -/
theorem affineUcs_global_pdmc_fb [DecidableEq m] [Nonempty m]
    {ιJ : Type*} [Finite ιJ] [Nonempty ιJ]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)} {Λ : ιJ → Finset n}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    (hR_sub : ∀ j, R j ⊆ (ProperCone.coordSubspace (Λ j : Set n) : Set (EuclideanSpace ℝ n)))
    (hAΛ : ∀ j, (A.submatrix id (Subtype.val : Λ j → n)).rank = (Λ j).card) :
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) ≤ (quadAffineLip A Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ n,
        SetValuedMap.IsFixedPtSeq (affinePdmcOp A Q b (⋃ j, R j) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            wStar ∈ SetValuedMap.fixedPoints (affinePdmcOp A Q b (⋃ j, R j) lam)) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints (affinePdmcOp A Q b (⋃ j, R j) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affinePdmcOp A Q b (⋃ j, R j) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar))) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip A Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ n,
        SetValuedMap.IsFixedPtSeq (affineFbOp A Q b (⋃ j, R j) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            wStar ∈ SetValuedMap.fixedPoints (affineFbOp A Q b (⋃ j, R j) lam)) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints (affineFbOp A Q b (⋃ j, R j) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affineFbOp A Q b (⋃ j, R j) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar))) := by
  have hcoerc : ∀ j, Tendsto
      (fun w ↦ quadAffineObj A Q b w + (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)
      (cocompact (EuclideanSpace ℝ n)) atTop := fun j ↦
    tendsto_atTop_mono (fun w ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.infDist_nonneg
        (Metric.infDist_le_infDist_of_subset (hR_sub j) (hR j).1) 2) (by norm_num)))
      (coordSubspace_coercive_of_rank_submatrix hA hQ b (hAΛ j))
  exact ⟨fun lam hpos hle w hw ↦
      affineUcs_global_pdmc_of_coercive hA hQ b hR hcoerc hpos hle hw,
    fun lam hpos hlt w hw ↦
      affineUcs_global_fb_of_coercive hA hQ b hR hcoerc hpos hlt hw⟩

/-- **Reusable Section 6 PS global & local $Q$-linear convergence theorem** for any finite union
`⋃ j, R j` of nonempty closed convex subsets of coordinate subspaces
`ProperCone.coordSubspace (Λ j : Set n)` on which `A_{:, Λ j}` has full column rank
(applies directly to both SAFP and LCP). -/
theorem affineUcs_global_ps_qLinear [DecidableEq m] [Nonempty m]
    {ιJ : Type*} [Finite ιJ] [Nonempty ιJ]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)} {Λ : ιJ → Finset n}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    (hR_sub : ∀ j, R j ⊆ (ProperCone.coordSubspace (Λ j : Set n) : Set (EuclideanSpace ℝ n)))
    (hAΛ : ∀ j, (A.submatrix id (Subtype.val : Λ j → n)).rank = (Λ j).card)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (quadAffineLip A Q)⁻¹)
    {w : ℕ → EuclideanSpace ℝ n}
    (hw : SetValuedMap.IsFixedPtSeq (affinePsOp A Q b (⋃ j, R j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (affinePsOp A Q b (⋃ j, R j) lam)) ∧
      (∃ wStar, MapClusterPt wStar atTop w ∧
        wStar ∈ SetValuedMap.fixedPoints (affinePsOp A Q b (⋃ j, R j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (affinePsOp A Q b (⋃ j, R j) lam wStar).Subsingleton →
        Tendsto w atTop (𝓝 wStar) ∧
          ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
            ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  have hcoerc : ∀ j, Tendsto (fun w ↦ (quadAffineObj A Q b w : EReal) +
      VariationalAnalysis.charIndicator (R j) w)
      (cocompact (EuclideanSpace ℝ n)) (𝓝 ⊤) := fun j ↦ by
    rw [EReal.tendsto_nhds_top_iff_real]; intro M
    refine ((coordSubspace_coercive_of_rank_submatrix hA hQ b (hAΛ j)).eventually
      (eventually_gt_atTop M)).mono fun x hx ↦ ?_
    by_cases hxR : x ∈ R j
    · rw [VariationalAnalysis.charIndicator_of_mem hxR, add_zero, EReal.coe_lt_coe_iff]
      have h0 : Metric.infDist x (ProperCone.coordSubspace (Λ j : Set n) : Set _) = 0 :=
        Metric.infDist_zero_of_mem (hR_sub j hxR)
      simpa [h0] using hx
    · rw [VariationalAnalysis.charIndicator_of_notMem hxR, EReal.coe_add_top]
      exact EReal.coe_lt_top M
  have hκ : ∀ j, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal κ) (fun x ↦ x - (lam : ℝ) • quadAffineGrad A Q b x) (R j) :=
    fun j ↦ let ⟨κ, hκ_mem, hlip⟩ :=
      coordSubspace_gradStep_contraction_of_rank_submatrix hA hQ b (hAΛ j) hlam_pos hlam_lt.le
    ⟨κ, hκ_mem, hlip.mono (hR_sub j)⟩
  exact affineUcs_global_ps_of_coercive hA hQ b hR hcoerc hlam_pos hlam_lt hκ hw

end CoordinateSubspaces

/-! ### 2. Section 6.1 — Sparse Affine Feasibility Problem (SAFP) -/

section SparseAffineFeasibility

private lemma mem_sparseSet_iff_isSparseVec {n : Type*} [Fintype n] {s : ℕ}
    {w : EuclideanSpace ℝ n} : w ∈ Optimization.sparseSet n s ↔ Matrix.IsSparseVec s w.ofLp := by
  classical
  rw [Optimization.mem_sparseSet_iff, EuclideanSpace.l0Norm_def, Matrix.isSparseVec_iff]
  refine ⟨fun hw ↦ ⟨Finset.univ.filter (fun i : n ↦ w i ≠ 0), hw, fun j hj ↦ ?_⟩,
    fun ⟨S, hS, hzero⟩ ↦ (Finset.card_le_card fun i hi ↦ ?_).trans hS⟩
  · by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  · by_contra hiS; exact (Finset.mem_filter.mp hi).2 (hzero i hiS)

/-- Union-convex decomposition of $A_s$ into $\binom{|n|}{s}$ coordinate subspaces. -/
theorem sparseSet_eq_iUnion_coordSubspace {n : Type*} [Fintype n] {s : ℕ}
    (hs : s ≤ Fintype.card n) :
    Optimization.sparseSet n s =
      ⋃ (Λ : {Λ : Finset n // Λ.card = s}),
        (ProperCone.coordSubspace (Λ.1 : Set n) : Set (EuclideanSpace ℝ n)) := by
  classical
  ext w
  simp only [mem_sparseSet_iff_isSparseVec, Matrix.isSparseVec_iff, Set.mem_iUnion,
    SetLike.mem_coe, ProperCone.mem_coordSubspace_iff, Subtype.exists]
  constructor
  · rintro ⟨S, hS_card, hS_zero⟩
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := s - S.card) (by
      rw [Finset.card_compl]; omega)
    have hdisj : Disjoint S E :=
      Finset.disjoint_left.mpr fun j hjS hjE ↦ (Finset.mem_compl.mp (hE_sub hjE)) hjS
    refine ⟨S ∪ E, by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega, fun j hj ↦ ?_⟩
    exact hS_zero j fun hS ↦ hj (Finset.mem_union_left E hS)
  · rintro ⟨Λ, hΛ_card, hΛ_zero⟩
    exact ⟨Λ, hΛ_card.le, hΛ_zero⟩

private lemma sum_sq_le_of_top_mag {n : Type*} {s : ℕ}
    {w : n → ℝ} {Λ T : Finset n} (hΛ_card : Λ.card = s)
    (hΛ_top : ∀ i ∈ Λ, ∀ j ∉ Λ, |w j| ≤ |w i|) (hT_card : T.card ≤ s) :
    (∑ j ∈ T, w j ^ 2) ≤ ∑ j ∈ Λ, w j ^ 2 := by
  classical
  have hcard : (T \ Λ).card ≤ (Λ \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T Λ
    have h2 := Finset.card_sdiff_add_card_inter Λ T
    rw [Finset.inter_comm Λ T] at h2; omega
  have hsdiff : (∑ j ∈ T \ Λ, w j ^ 2) ≤ ∑ i ∈ Λ \ T, w i ^ 2 := by
    by_cases hemp : T \ Λ = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (T \ Λ) (fun j ↦ w j ^ 2)
        (Finset.nonempty_iff_ne_empty.mpr hemp)
      exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
        (nsmul_le_nsmul_left (sq_nonneg (w j₀)) hcard)).trans <|
        Finset.card_nsmul_le_sum (Λ \ T) (fun i ↦ w i ^ 2) (w j₀ ^ 2) fun i hi ↦ by
          rw [← sq_abs (w j₀), ← sq_abs (w i)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hΛ_top i (Finset.mem_sdiff.mp hi).1 j₀ (Finset.mem_sdiff.mp hj₀).2) 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T Λ) (f := fun j ↦ w j ^ 2)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter Λ T) (f := fun j ↦ w j ^ 2)).symm
  rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm Λ T] at h2; linarith

private lemma norm_sub_sq_split_support {n : Type*} [Fintype n]
    (w p : EuclideanSpace ℝ n) {T : Finset n} (hp : ∀ j ∉ T, p j = 0) :
    ‖w - p‖ ^ 2 = (∑ j ∈ T, (w j - p j) ^ 2) + ((∑ j : n, w j ^ 2) - ∑ j ∈ T, w j ^ 2) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ j : n, (w j - p j) ^ 2 = _
  have h1 := (Finset.sum_add_sum_compl T (fun j : n ↦ (w j - p j) ^ 2)).symm
  have h2 := (Finset.sum_add_sum_compl T (fun j : n ↦ w j ^ 2)).symm
  have hc : ∑ j ∈ Tᶜ, (w j - p j) ^ 2 = ∑ j ∈ Tᶜ, w j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hp j (Finset.mem_compl.mp hj), sub_zero]
  linarith

/-- Metric projection onto $A_s$: $P_{A_s}(w)$ consists of the restrictions of $w$ to size-$s$
supports whose entries dominate all omitted entries in absolute value (`pm-lcp.tex:4009-4010`). -/
theorem metricProjSet_sparseSet_eq {n : Type*} [Fintype n] [DecidableEq n] {s : ℕ}
    (hs : s ≤ Fintype.card n) (w : EuclideanSpace ℝ n) :
    Metric.metricProjSet (Optimization.sparseSet n s) w =
      {WithLp.toLp 2 (Matrix.vecRestrict Λ.1 w.ofLp) |
        (Λ : {Λ : Finset n // Λ.card = s}) (_ : ∀ i ∈ Λ.1, ∀ j ∉ Λ.1, |w j| ≤ |w i|)} := by
  have hmin_s : min s (Fintype.card n) = s := min_eq_left hs
  obtain ⟨Λ₀, hΛ₀_card, hΛ₀_top⟩ := Matrix.exists_isTopMagnitudeSupport s w.ofLp
  rw [hmin_s] at hΛ₀_card
  have hdist_res : ∀ Λ : Finset n,
      ‖w - WithLp.toLp 2 (Matrix.vecRestrict Λ w.ofLp)‖ ^ 2 =
        (∑ j : n, w j ^ 2) - ∑ j ∈ Λ, w j ^ 2 := fun Λ ↦ by
    rw [norm_sub_sq_split_support w _ (T := Λ) (fun j hj ↦ by simp [hj]),
      Finset.sum_eq_zero fun j hj ↦ by simp [hj], zero_add]
  ext p
  rw [Metric.mem_metricProjSet_iff]
  simp only [Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨hp_sp, hp_min⟩
    obtain ⟨T, hT_card, hT_zero⟩ := mem_sparseSet_iff_isSparseVec.mp hp_sp
    have hp0_mem : WithLp.toLp 2 (Matrix.vecRestrict Λ₀ w.ofLp) ∈ Optimization.sparseSet n s :=
      mem_sparseSet_iff_isSparseVec.mpr ⟨Λ₀, hΛ₀_card.le, fun j hj ↦ by simp [hj]⟩
    have hsq_le : ‖w - p‖ ^ 2 ≤ ‖w - WithLp.toLp 2 (Matrix.vecRestrict Λ₀ w.ofLp)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hp_min _ hp0_mem) 2
    rw [norm_sub_sq_split_support w p hT_zero, hdist_res Λ₀] at hsq_le
    have hT_le := sum_sq_le_of_top_mag hΛ₀_card hΛ₀_top hT_card
    have hdiff_zero : ∑ j ∈ T, (w j - p j) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hp_on_T : ∀ j ∈ T, p j = w j := fun j hj ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdiff_zero j hj
      linarith [sq_eq_zero_iff.mp h0]
    have hT_sum_eq : ∑ j ∈ T, w j ^ 2 = ∑ j ∈ Λ₀, w j ^ 2 := by linarith
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := s - T.card) (by
      rw [Finset.card_compl]; omega)
    have hdisj : Disjoint T E :=
      Finset.disjoint_left.mpr fun j hjT hjE ↦ (Finset.mem_compl.mp (hE_sub hjE)) hjT
    have hE_zero : ∀ j ∈ E, w j = 0 := fun j hjE ↦ by
      have hlt : T.card < s := by
        by_contra hge
        exact Finset.notMem_empty j (Finset.card_eq_zero.mp (by omega : E.card = 0) ▸ hjE)
      have hj_not : j ∉ T := Finset.mem_compl.mp (hE_sub hjE)
      have hle := sum_sq_le_of_top_mag hΛ₀_card hΛ₀_top (T := insert j T)
        (by rw [Finset.card_insert_of_notMem hj_not]; omega)
      rw [Finset.sum_insert hj_not, hT_sum_eq] at hle
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hΛ_card : (T ∪ E).card = s := by
      rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
    have hΛ_sum : ∑ j ∈ T ∪ E, w j ^ 2 = ∑ j ∈ Λ₀, w j ^ 2 := by
      rw [Finset.sum_union hdisj, Finset.sum_eq_zero (s := E) fun j hj ↦ by simp [hE_zero j hj],
        add_zero, hT_sum_eq]
    refine ⟨T ∪ E, hΛ_card, fun i hi j hj ↦ ?_, ?_⟩
    · have hj_not : j ∉ (T ∪ E).erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
      have hswap := sum_sq_le_of_top_mag hΛ₀_card hΛ₀_top (T := insert j ((T ∪ E).erase i)) (by
        rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), hΛ_card])
      rw [Finset.sum_insert hj_not, ← hΛ_sum] at hswap
      have hsplit := Finset.add_sum_erase (T ∪ E) (fun k ↦ w k ^ 2) hi
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs, sq_abs]; linarith)
    · ext j
      by_cases hjT : j ∈ T
      · simp [hjT, hp_on_T j hjT]
      · by_cases hjE : j ∈ E
        · simp [hjT, hjE, hE_zero j hjE, hT_zero j hjT]
        · simp [hjT, hjE, hT_zero j hjT]
  · rintro ⟨Λ, hΛ_card, hΛ_top, rfl⟩
    refine ⟨mem_sparseSet_iff_isSparseVec.mpr ⟨Λ, hΛ_card.le, fun j hj ↦ by simp [hj]⟩,
      fun q hq ↦ ?_⟩
    obtain ⟨T, hT_card, hT_zero⟩ := mem_sparseSet_iff_isSparseVec.mp hq
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hdist_res Λ, norm_sub_sq_split_support w q hT_zero]
    linarith [sum_sq_le_of_top_mag hΛ_card hΛ_top hT_card,
      Finset.sum_nonneg (s := T) fun j _ ↦ sq_nonneg (w j - q j)]

/-- **Theorem 6.3** (, repaired for
$Q \in \{(A A^\top)^{-1}, I\}$): global subsequential and full-sequence convergence of PDMC
($\lambda \in (0, 1 / L_Q]$) and FB ($\lambda \in (0, 1 / L_Q)$) for the sparse affine feasibility
problem under the lower SRIP condition $\nu_s \|w\|^2 \le \|A w\|^2$ on $A_s$. -/
theorem safp_global_pdmc_and_fb {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    {Q : Matrix m m ℝ} (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {s : ℕ} (hs_le : s ≤ Fintype.card n)
    (hsrip : ∃ ν > (0 : ℝ),
      ∀ w ∈ Optimization.sparseSet n s, ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2) :
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) ≤ (quadAffineLip A Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ n,
        SetValuedMap.IsFixedPtSeq (affinePdmcOp A Q b (Optimization.sparseSet n s) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints
              (affinePdmcOp A Q b (Optimization.sparseSet n s) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affinePdmcOp A Q b (Optimization.sparseSet n s) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar))) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip A Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ n,
        SetValuedMap.IsFixedPtSeq (affineFbOp A Q b (Optimization.sparseSet n s) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints
              (affineFbOp A Q b (Optimization.sparseSet n s) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affineFbOp A Q b (Optimization.sparseSet n s) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar))) := by
  have : Nonempty {Λ : Finset n // Λ.card = s} :=
    let ⟨Λ, _, hΛ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
      (by simpa using hs_le)
    ⟨⟨Λ, hΛ⟩⟩
  have hAΛ : ∀ Λ : {Λ : Finset n // Λ.card = s},
      (A.submatrix id (Subtype.val : Λ.1 → n)).rank = Λ.1.card := fun Λ ↦
    rank_submatrix_of_coordSubspace_lower_bound (by
      obtain ⟨ν, hν, hbd⟩ := hsrip
      exact ⟨ν, hν, fun w hw ↦ hbd w (mem_sparseSet_iff_isSparseVec.mpr
        ⟨Λ.1, Λ.2.le,
          fun j hj ↦ ProperCone.mem_coordSubspace_iff.mp hw j (Finset.mem_coe.not.mpr hj)⟩)⟩)
  have hgen := affineUcs_global_pdmc_fb hA hQ b
    (R := fun Λ : {Λ : Finset n // Λ.card = s} ↦
      (ProperCone.coordSubspace (Λ.1 : Set n) : Set (EuclideanSpace ℝ n)))
    (Λ := fun Λ : {Λ : Finset n // Λ.card = s} ↦ Λ.1)
    (fun Λ ↦ ⟨nonempty_coordSubspace Λ.1, isClosed_coordSubspace Λ.1, convex_coordSubspace Λ.1⟩)
    (fun _ ↦ Subset.rfl) hAΛ
  rw [sparseSet_eq_iUnion_coordSubspace hs_le]
  exact ⟨fun lam hpos hle w hw ↦
      let h := hgen.1 lam hpos hle w hw; ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun lam hpos hlt w hw ↦
      let h := hgen.2 lam hpos hlt w hw; ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

/-- **Theorem 6.4**: global subsequential convergence and local
$Q$-linear convergence of the projected subgradient algorithm (`affinePsOp`) for the sparse affine
feasibility problem with $Q \in \{(A A^\top)^{-1}, I\}$ and $\lambda \in (0, 1 / L_Q)$. -/
theorem safp_global_ps_qLinear {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    {Q : Matrix m m ℝ} (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {s : ℕ} (hs_le : s ≤ Fintype.card n)
    (hsrip : ∃ ν > (0 : ℝ),
      ∀ w ∈ Optimization.sparseSet n s, ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (quadAffineLip A Q)⁻¹)
    {w : ℕ → EuclideanSpace ℝ n}
    (hw : SetValuedMap.IsFixedPtSeq (affinePsOp A Q b (Optimization.sparseSet n s) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∃ wStar, MapClusterPt wStar atTop w ∧
        wStar ∈ SetValuedMap.fixedPoints (affinePsOp A Q b (Optimization.sparseSet n s) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (affinePsOp A Q b (Optimization.sparseSet n s) lam wStar).Subsingleton →
        Tendsto w atTop (𝓝 wStar) ∧
          ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
            ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  have : Nonempty {Λ : Finset n // Λ.card = s} :=
    let ⟨Λ, _, hΛ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
      (by simpa using hs_le)
    ⟨⟨Λ, hΛ⟩⟩
  have hAΛ : ∀ Λ : {Λ : Finset n // Λ.card = s},
      (A.submatrix id (Subtype.val : Λ.1 → n)).rank = Λ.1.card := fun Λ ↦
    rank_submatrix_of_coordSubspace_lower_bound (by
      obtain ⟨ν, hν, hbd⟩ := hsrip
      exact ⟨ν, hν, fun w hw ↦ hbd w (mem_sparseSet_iff_isSparseVec.mpr
        ⟨Λ.1, Λ.2.le,
          fun j hj ↦ ProperCone.mem_coordSubspace_iff.mp hw j (Finset.mem_coe.not.mpr hj)⟩)⟩)
  rw [sparseSet_eq_iUnion_coordSubspace hs_le] at hw ⊢
  have hgen := affineUcs_global_ps_qLinear hA hQ b
    (R := fun Λ : {Λ : Finset n // Λ.card = s} ↦
      (ProperCone.coordSubspace (Λ.1 : Set n) : Set (EuclideanSpace ℝ n)))
    (Λ := fun Λ : {Λ : Finset n // Λ.card = s} ↦ Λ.1)
    (fun Λ ↦ ⟨nonempty_coordSubspace Λ.1, isClosed_coordSubspace Λ.1, convex_coordSubspace Λ.1⟩)
    (fun _ ↦ Subset.rfl) hAΛ hlam_pos hlam_lt hw
  exact ⟨hgen.1, hgen.2.2.1, hgen.2.2.2⟩

end SparseAffineFeasibility

/-! ### 3. Source Discrepancy Counterexample and Concrete Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma no_mapClusterPt_of_geom_diverge {E : Type*} [NormedAddCommGroup E] {w : ℕ → E}
    {r : ℝ} (hr : 1 < r) (hnorm : ∀ k, ‖w k‖ = r ^ k) :
    ¬ Bornology.IsBounded (Set.range w) ∧ ∀ wStar, ¬ MapClusterPt wStar atTop w := by
  have hlim : Tendsto (fun k ↦ ‖w k‖) atTop atTop := by
    simpa only [hnorm] using tendsto_pow_atTop_atTop_of_one_lt hr
  refine ⟨fun hbdd ↦ ?_, fun wStar hcl ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : E)
    obtain ⟨k, hk⟩ := (hlim.eventually (eventually_gt_atTop C)).exists
    have hle : ‖w k‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨k, rfl⟩
    linarith
  · obtain ⟨φ, hφ, hwφ⟩ := hcl.tendsto_subseq
    exact not_tendsto_atTop_of_tendsto_nhds hwφ.norm (hlim.comp hφ.tendsto_atTop)

/-- **Counterexample for literal $Q = A A^\top$ in Theorem 6.3** (`pm-lcp.tex:4059`):
for $A = [2] \in \mathbb{R}^{1 \times 1}$, $b = 0$, $s = 1$, $Q = A A^\top = [4]$, and
$\lambda = 1 / 5 \in (0, 1 / L_Q) = (0, 1 / 4)$ (also $\lambda < 1$), all standing hypotheses
of Theorems 6.3 and 6.4 hold, yet the PDMC iterates diverge as $(-5/3)^k$ and the FB/PS
iterates diverge as $(-11/5)^k$, all unbounded with no accumulation points. -/
theorem exists_counterexample_safp_pdmc_literal_AAt :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := A * Aᵀ
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let lam : ℝ≥0 := 1 / 5
    A.HasFullRowRank ∧
      (∃ ν > (0 : ℝ),
        ∀ w ∈ Optimization.sparseSet (Fin 1) 1, ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2) ∧
      0 < lam ∧ (lam : ℝ) < (quadAffineLip A Q)⁻¹ ∧ (lam : ℝ) < 1 ∧
      (∃ w : ℕ → EuclideanSpace ℝ (Fin 1),
        SetValuedMap.IsFixedPtSeq (affinePdmcOp A Q b (Optimization.sparseSet (Fin 1) 1) lam) w ∧
          ¬ Bornology.IsBounded (Set.range w) ∧ ∀ wStar, ¬ MapClusterPt wStar atTop w) ∧
      (∃ w : ℕ → EuclideanSpace ℝ (Fin 1),
        SetValuedMap.IsFixedPtSeq (affineFbOp A Q b (Optimization.sparseSet (Fin 1) 1) lam) w ∧
          SetValuedMap.IsFixedPtSeq
            (affinePsOp A Q b (Optimization.sparseSet (Fin 1) 1) lam) w ∧
          ¬ Bornology.IsBounded (Set.range w) ∧ ∀ wStar, ¬ MapClusterPt wStar atTop w) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  set Q : Matrix (Fin 1) (Fin 1) ℝ := A * Aᵀ
  set b : EuclideanSpace ℝ (Fin 1) := 0
  set lam : ℝ≥0 := 1 / 5
  have hA_mul : ∀ v : EuclideanSpace ℝ (Fin 1), A.toEuclideanLin v = (2 : ℝ) • v := fun v ↦ by
    ext i; fin_cases i; simp [A, toEuclideanLin_eq_toLp_mulVec, dotProduct]
  have hA_rank : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun i ↦ y i / 2, by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct]; ring⟩
  have hQ_eq : Q = Matrix.of ![![(4 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j
    change (A * Aᵀ) 0 0 = 4
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [A]; norm_num
  have hQ_ne : Q ≠ (A * Aᵀ)⁻¹ := by
    intro h
    have hdet : IsUnit Q.det := by simp [hQ_eq]
    have hmul : Q * Q = 1 := by
      have h1 := Matrix.mul_nonsing_inv Q hdet
      rwa [show Q⁻¹ = Q from h.symm] at h1
    have h00 := congrFun (congrFun hmul 0) 0
    simp [hQ_eq, Matrix.mul_apply] at h00; norm_num at h00
  have hnormA : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 2 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      change ‖A.toEuclideanLin v‖ ≤ 2 * ‖v‖
      rw [hA_mul v, norm_smul, Real.norm_of_nonneg (by norm_num)]
    · have hbd := A.toEuclideanLin.toContinuousLinearMap.le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
      change ‖A.toEuclideanLin (EuclideanSpace.single 0 1)‖ ≤ _ at hbd
      rw [hA_mul, norm_smul, Real.norm_of_nonneg (by norm_num)] at hbd
      simpa using hbd
  have hL : quadAffineLip A Q = 4 := by
    classical
    rw [quadAffineLip_def]
    split_ifs with h
    · exact absurd h hQ_ne
    · convert (show (2 : ℝ) ^ 2 = 4 by norm_num) using 2
      convert hnormA
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 1), quadAffineGrad A Q b w = (16 : ℝ) • w := fun w ↦ by
    ext i; fin_cases i
    simp [quadAffineGrad_def, A, hQ_eq, b, Matrix.mulVec, dotProduct]; ring
  have hsp_univ : Optimization.sparseSet (Fin 1) 1 = Set.univ := by
    ext w; simp only [mem_sparseSet_iff_isSparseVec, Set.mem_univ, iff_true]
    exact ⟨Finset.univ, by simp, fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩
  have hproj_univ : ∀ x : EuclideanSpace ℝ (Fin 1),
      Metric.metricProjSet (Optimization.sparseSet (Fin 1) 1) x = {x} := fun x ↦ by
    rw [hsp_univ]; ext p
    simp only [Metric.mem_metricProjSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun h ↦ dist_eq_zero.mp (le_antisymm (by simpa using h x) dist_nonneg) |>.symm,
      fun hp ↦ hp ▸ fun q ↦ by simp⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let wP : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((-5 / 3 : ℝ) ^ k) • e
  let wF : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((-11 / 5 : ℝ) ^ k) • e
  have hdivP := no_mapClusterPt_of_geom_diverge (w := wP) (r := 5 / 3) (by norm_num) fun k ↦ by
    simp [wP, norm_smul, he_norm]
  have hdivF := no_mapClusterPt_of_geom_diverge (w := wF) (r := 11 / 5) (by norm_num) fun k ↦ by
    simp [wF, norm_smul, he_norm]
  refine ⟨hA_rank, ⟨4, by norm_num, fun w _ ↦ by
      rw [hA_mul w, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num⟩,
    by positivity, ?_, ?_, ⟨wP, SetValuedMap.isFixedPtSeq_iff.mpr fun k ↦ ?_, hdivP.1, hdivP.2⟩,
    ⟨wF, SetValuedMap.isFixedPtSeq_iff.mpr fun k ↦ ?_,
      SetValuedMap.isFixedPtSeq_iff.mpr fun k ↦ ?_, hdivF.1, hdivF.2⟩⟩
  · rw [hL]; norm_num [lam]
  · norm_num [lam]
  · rw [mem_affinePdmcOp_iff, hproj_univ]
    refine ⟨wP k, rfl, ?_⟩
    rw [hgrad]
    dsimp only [wP, lam]
    rw [pow_succ, mul_comm ((-5 / 3 : ℝ) ^ k), mul_smul]
    ext i; fin_cases i; simp; ring
  · rw [mem_affineFbOp_iff, hproj_univ]
    refine ⟨wF k - (lam : ℝ) • quadAffineGrad A Q b (wF k), rfl, ?_⟩
    rw [hgrad]
    dsimp only [wF, lam]
    rw [pow_succ, mul_comm ((-11 / 5 : ℝ) ^ k), mul_smul]
    ext i; fin_cases i; simp; ring
  · rw [mem_affinePsOp_iff, hproj_univ, Set.mem_singleton_iff, hgrad]
    dsimp only [wF, lam]
    rw [pow_succ, mul_comm ((-11 / 5 : ℝ) ^ k), mul_smul]
    ext i; fin_cases i; simp; ring

/-- **Joint non-vacuity witness for Theorems 6.2 and 6.3**: the strictly underdetermined
full-row-rank matrix $A = \begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{bmatrix} \in
\mathbb{R}^{2 \times 3}$ with sparsity $s = 1$ satisfies `A.HasFullRowRank`, the lower SRIP
condition with $\nu = 1$, and admits valid stepsizes $\lambda \in (0, 1 / L_Q)$ for both distinct
choices $Q = (A A^\top)^{-1}$ and $Q = I$. -/
theorem safp_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    A.HasFullRowRank ∧
      0 < (1 : ℕ) ∧ (1 : ℕ) ≤ Fintype.card (Fin 3) ∧
      (∃ ν > (0 : ℝ),
        ∀ w ∈ Optimization.sparseSet (Fin 3) 1, ν * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2) ∧
      (A * Aᵀ)⁻¹ ≠ 1 ∧
      0 < quadAffineLip A (A * Aᵀ)⁻¹ ∧ 0 < quadAffineLip A 1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  have hA : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨![y 0, y 1, 0], by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hsrip : ∀ w ∈ Optimization.sparseSet (Fin 3) 1,
      (1 : ℝ) * ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ ^ 2 := by
    intro w hw
    obtain ⟨S, hS_card, hS_zero⟩ := mem_sparseSet_iff_isSparseVec.mp hw
    have hnorm_w : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hnorm_Aw : ‖A.toEuclideanLin w‖ ^ 2 = (w 0 + w 2) ^ 2 + (w 1 + w 2) ^ 2 := by
      rw [toEuclideanLin_eq_toLp_mulVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [one_mul, hnorm_w, hnorm_Aw]
    have hcases : (w 1 = 0 ∧ w 2 = 0) ∨ (w 0 = 0 ∧ w 2 = 0) ∨ (w 0 = 0 ∧ w 1 = 0) := by
      have hsub := Finset.card_le_one.mp hS_card
      by_cases h0 : (0 : Fin 3) ∈ S
      · left; exact ⟨hS_zero 1 fun h1 ↦ by have := hsub 0 h0 1 h1; norm_num at this,
          hS_zero 2 fun h2 ↦ by have := hsub 0 h0 2 h2; norm_num at this⟩
      · by_cases h1 : (1 : Fin 3) ∈ S
        · right; left; exact ⟨hS_zero 0 h0,
            hS_zero 2 fun h2 ↦ by have := hsub 1 h1 2 h2; norm_num at this⟩
        · right; right; exact ⟨hS_zero 0 h0, hS_zero 1 h1⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
    · rw [h1, h2]; nlinarith
    · rw [h0, h2]; nlinarith
    · rw [h0, h1]; nlinarith
  have hne : (A * Aᵀ)⁻¹ ≠ 1 := by
    intro h
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit
    have hmul : A * Aᵀ = 1 := by
      have := Matrix.mul_nonsing_inv (A * Aᵀ) hunit; rwa [h, Matrix.mul_one] at this
    have h00 := congrFun (congrFun hmul 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_three] at h00
  exact ⟨hA, zero_lt_one, by simp, ⟨1, zero_lt_one, hsrip⟩, hne,
    quadAffineLip_pos hA (Or.inl rfl), quadAffineLip_pos hA (Or.inr rfl)⟩

end CounterexampleAndWitness

end Papers.arxiv_2202_10052

end
