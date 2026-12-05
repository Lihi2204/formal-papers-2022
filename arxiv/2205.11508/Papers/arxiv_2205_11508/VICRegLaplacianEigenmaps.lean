module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.VICReg
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Frobenius

/-!
# VICReg Equivalence with Laplacian Eigenmaps, LLE, and Kernel LPP

This module formalizes Section 3.2 (`\label{sec:vicreg_le}`) of Randall Balestriero and
Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local
Spectral Embedding Methods* (`arXiv:2205.11508v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff`,
  `Papers.«arxiv-2205.11508».vicregVarHinge_eq_zero_and_vicregCovLoss_eq_zero_iff`:
  characterizations of exact vanishing of the variance and covariance penalties.
* `Papers.«arxiv-2205.11508».isLEFeasible_iff_rescaled_vicreg_constraints`,
  `Papers.«arxiv-2205.11508».vicregInvLoss_rescaled_eq_two_mul_leObjective`,
  `Papers.«arxiv-2205.11508».csInf_vicregInvLoss_hinge_eq_csInf_vicregInvLoss_sq`:
  $\sqrt{Nc}$-rescaled equivalence between Laplacian Eigenmaps feasibility and unit-covariance
  VICReg constraints, and equality of the hinge- and quadratic-variance constrained minima.
* `Papers.«arxiv-2205.11508».centeredSubspace`,
  `Papers.«arxiv-2205.11508».centeredGraphLaplacianLin`,
  `Papers.«arxiv-2205.11508».centeredGraphLaplacianEigenvalues`,
  `Papers.«arxiv-2205.11508».leObjective_ge_sum_smallest_centered_eigenvalues`,
  `Papers.«arxiv-2205.11508».exists_isLEFeasible_achieving_sum_smallest_centered_eigenvalues`,
  `Papers.«arxiv-2205.11508».csInf_leObjective_eq_sum_smallest_centered_eigenvalues`,
  `Papers.«arxiv-2205.11508».csInf_vicregInvLoss_constrained_eq_sum_smallest_centered_eigenvalues`
  : spectral optimality for Laplacian Eigenmaps and constrained VICReg via Ky Fan trace bounds on
  the zero-mean subspace $(\mathrm{span}\{\mathbf{1}\})^\perp$.
* `Papers.«arxiv-2205.11508».leFeasible_unrescaled_vicregVar_pos_counterexample`: genuine-carrier
  counterexample showing the necessity of the $\sqrt{Nc}$ rescaling factor.
* `Papers.«arxiv-2205.11508».lleObjective_eq_leObjective_of_isIdempotent`,
  `Papers.«arxiv-2205.11508».frobenius_norm_sq_graphLaplacian_mul_eq_leObjective`,
  `Papers.«arxiv-2205.11508».graphLaplacian_normalizedPartition_isIdempotent`:
  Locally Linear Embedding (LLE) equivalence under symmetric idempotent graph Laplacians and
  verification for normalized class-clique partitions.
* `Papers.«arxiv-2205.11508».isKLPPFeasible_iff_isLEFeasible_mul`,
  `Papers.«arxiv-2205.11508».klppObjective_eq_leObjective_mul`,
  `Papers.«arxiv-2205.11508».isKLPPFeasible_iff_rescaled_vicreg_constraints`,
  `Papers.«arxiv-2205.11508».csInf_klppObjective_eq_leObjective_of_surjective`,
  `Papers.«arxiv-2205.11508».two_mul_csInf_klppObjective_eq_csInf_vicregInvLoss`,
  `Papers.«arxiv-2205.11508».csInf_klppObjective_eq_inv_two_mul_csInf_vicregInvLoss`:
  Kernel Locality Preserving Projections equivalence with Laplacian Eigenmaps and constrained
  VICReg.

## Source correspondence

* `content/vicreg.tex` (`\label{sec:vicreg_le}`, `\label{eq:LE}`, `\label{thm:LE}`,
  `\label{eq:KLPP}`).
* `content/proof.tex` (`\label{proof:vicreg_le}`).

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for documented notes on the
$\sqrt{Nc}$ rescaling factor between Laplacian Eigenmaps / Kernel LPP and unit-variance VICReg.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Internal Nonnegativity and Centering Helpers -/

private theorem vicregInvLoss_nonneg_of_nonneg {N K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hGnn : ∀ i j, 0 ≤ G i j) (Z : Matrix (Fin N) (Fin K) ℝ) : 0 ≤ vicregInvLoss G Z := by
  rw [vicregInvLoss_def, vicregInvRaw_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  rw [pairwiseSqDistMatrix_apply]
  exact mul_nonneg (hGnn i j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem empiricalCov_centeringMatrix_mul {N K : ℕ} (hN : 0 < N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    empiricalCov (centeringMatrix N * Z) = empiricalCov Z := by
  rw [empiricalCov_eq_centered_gram hN, empiricalCov_eq_centered_gram hN,
    ← Matrix.mul_assoc (centeringMatrix N), centeringMatrix_mul_self hN]

/-! ### 6a. Laplacian Eigenmaps and Constrained VICReg Equivalence -/

/-- Exact vanishing of quadratic variance and covariance losses is equivalent to
`empiricalCov Z = 1`. -/
theorem vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff {N K : ℕ}
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ↔ empiricalCov Z = 1 := by
  have hvar : 0 ≤ vicregVarSq Z := by
    rw [vicregVarSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcov : 0 ≤ vicregCovLoss Z := by
    rw [vicregCovLoss_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨fun ⟨hv0, hc0⟩ ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)), fun h1 ↦ ?_⟩
  · rw [← vicregVarSq_add_vicregCovLoss_eq_frobenius, hv0, hc0, add_zero]
  · have h0 : vicregVarSq Z + vicregCovLoss Z = 0 := by
      rw [vicregVarSq_add_vicregCovLoss_eq_frobenius, h1, sub_self, norm_zero, sq, mul_zero]
    exact ⟨by linarith, by linarith⟩

/-- Exact vanishing of hinge variance and covariance losses holds if and only if `empiricalCov Z`
is diagonal with all diagonal entries at least `1`. -/
theorem vicregVarHinge_eq_zero_and_vicregCovLoss_eq_zero_iff {N K : ℕ}
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0 ↔
      ∃ t : Fin K → ℝ, (∀ k, 1 ≤ t k) ∧ empiricalCov Z = Matrix.diagonal t := by
  constructor
  · rintro ⟨hv, hc⟩; rw [vicregVarHinge_def] at hv; rw [vicregCovLoss_def] at hc
    have hv_each := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left _ _).mp hv
    have hc_row := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hc
    refine ⟨fun k ↦ empiricalCov Z k k, fun k ↦ ?_, ?_⟩
    · have hm := hv_each k (Finset.mem_univ k)
      have h1 : 1 ≤ Real.sqrt (empiricalCov Z k k) := by
        linarith [le_max_right (0 : ℝ) (1 - Real.sqrt (empiricalCov Z k k))]
      have hsq := mul_le_mul h1 h1 zero_le_one (by linarith)
      rwa [mul_one, Real.mul_self_sqrt (empiricalCov_diag_nonneg Z k)] at hsq
    · ext k j; by_cases hkj : k = j
      · subst hkj; simp
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          (hc_row k (Finset.mem_univ k)) j (Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩)
        rw [Matrix.diagonal_apply_ne _ hkj, sq_eq_zero_iff.mp h0]
  · rintro ⟨t, ht, hcov⟩; refine ⟨?_, ?_⟩
    · rw [vicregVarHinge_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hcov, Matrix.diagonal_apply_eq]
      have h1 : 1 ≤ Real.sqrt (t k) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (ht k)
      exact max_eq_left (by linarith)
    · rw [vicregCovLoss_def]; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hcov, Matrix.diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm]; ring

/-- Under isotropic degree `degreeMatrix G = c • 1` (`0 < c`, `0 < N`), Laplacian Eigenmaps
feasibility is equivalent to centered unit-covariance VICReg feasibility under scaling by
`Real.sqrt (N * c)`. -/
theorem isLEFeasible_iff_rescaled_vicreg_constraints {N K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 < c) (hD : degreeMatrix G = c • 1)
    (Z_le : Matrix (Fin N) (Fin K) ℝ) :
    IsLEFeasible G Z_le ↔
      IsColumnCentered (Real.sqrt ((N : ℝ) * c) • Z_le) ∧
      vicregVarSq (Real.sqrt ((N : ℝ) * c) • Z_le) = 0 ∧
      vicregCovLoss (Real.sqrt ((N : ℝ) * c) • Z_le) = 0 := by
  let s : ℝ := Real.sqrt ((N : ℝ) * c); have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hNpos hc)
  have hs_sq : s * s = (N : ℝ) * c := Real.mul_self_sqrt (mul_pos hNpos hc).le
  have hcent_iff : IsColumnCentered (s • Z_le) ↔ IsColumnCentered Z_le := by
    simp only [isColumnCentered_iff, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      mul_eq_zero, hs_pos.ne', false_or]
  rw [isLEFeasible_iff]; constructor
  · rintro ⟨hcent, hdeg⟩
    have hcov : empiricalCov (s • Z_le) = 1 := by
      rw [empiricalCov_def, ← hdeg, hD]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hcent, Matrix.one_mul]
      congr 1; rw [hs_sq]; field_simp [hNpos.ne']
    obtain ⟨hvs, hvc⟩ := (vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff _).mpr hcov
    exact ⟨hcent_iff.mpr hcent, hvs, hvc⟩
  · rintro ⟨hcent_s, hvs, hvc⟩; have hcent := hcent_iff.mp hcent_s
    refine ⟨hcent, ?_⟩
    rw [hD, ← (vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff _).mp ⟨hvs, hvc⟩,
      empiricalCov_def]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hcent, Matrix.one_mul]
    congr 1; rw [hs_sq]; field_simp [hNpos.ne']

/-- Under `0 < N` and `0 ≤ c`, scaling by `Real.sqrt (N * c)` multiplies `leObjective` by `2 * c`.
-/
theorem vicregInvLoss_rescaled_eq_two_mul_leObjective {N K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 ≤ c)
    (Z_le : Matrix (Fin N) (Fin K) ℝ) :
    vicregInvLoss G (Real.sqrt ((N : ℝ) * c) • Z_le) = 2 * c * leObjective G Z_le := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsq := Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg N) hc)
  rw [vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG, leObjective_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
    Matrix.trace_smul, smul_eq_mul]; field_simp [hNr]

/-- Any representation `Z` with `vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0` can be centered and
column-rescaled to a centered representation `Z'` with `vicregVarSq Z' = 0 ∧ vicregCovLoss Z' = 0`
without increasing `vicregInvLoss G`. -/
theorem exists_vicregVarSq_zero_le_of_vicregVarHinge_zero {N K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hGnn : ∀ i j, 0 ≤ G i j)
    {Z : Matrix (Fin N) (Fin K) ℝ} (hvh : vicregVarHinge Z = 0) (hvc : vicregCovLoss Z = 0) :
    ∃ Z' : Matrix (Fin N) (Fin K) ℝ,
      IsColumnCentered Z' ∧ vicregVarSq Z' = 0 ∧ vicregCovLoss Z' = 0 ∧
      vicregInvLoss G Z' ≤ vicregInvLoss G Z := by
  obtain ⟨t, ht, hcov⟩ := (vicregVarHinge_eq_zero_and_vicregCovLoss_eq_zero_iff Z).mp ⟨hvh, hvc⟩
  let Dinv : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun k ↦ (Real.sqrt (t k))⁻¹
  let Z0 : Matrix (Fin N) (Fin K) ℝ := centeringMatrix N * Z; let Z' := Z0 * Dinv
  have hZ'_cent : IsColumnCentered Z' := by
    rw [isColumnCentered_iff]; intro k
    simp only [Z', Dinv, Matrix.mul_diagonal, ← Finset.sum_mul]
    rw [(isColumnCentered_iff Z0).mp (isColumnCentered_centeringMatrix_mul hN Z) k, zero_mul]
  have hZ'_cov : empiricalCov Z' = 1 := by
    rw [show empiricalCov Z' = Dinvᵀ * empiricalCov Z0 * Dinv by
      simp [Z', empiricalCov_def, Matrix.transpose_mul, Matrix.mul_assoc],
      empiricalCov_centeringMatrix_mul hN Z, hcov]
    simp only [Dinv, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext k j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hkj
    · subst hkj; have htk_pos : 0 < t k := lt_of_lt_of_le zero_lt_one (ht k)
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt htk_pos.le, inv_mul_cancel₀ htk_pos.ne']
    · rfl
  have hinv_le : vicregInvLoss G Z' ≤ vicregInvLoss G Z := by
    rw [← vicregInvLoss_centeringMatrix_mul' hG Z,
      vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG,
      vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [trace_transpose_mul_mul_self, trace_transpose_mul_mul_self]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show (fun i ↦ Z' i k) = (Real.sqrt (t k))⁻¹ • (fun i ↦ Z0 i k) by
      ext i; simp [Z', Dinv, Matrix.mul_diagonal, mul_comm], Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (lt_of_lt_of_le zero_lt_one (ht k)).le]
    have hq_nn : 0 ≤ dotProduct (fun i ↦ Z0 i k) (graphLaplacian G *ᵥ fun i ↦ Z0 i k) := by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (graphLaplacian_posSemidef hG hGnn)).2 (fun i ↦ Z0 i k)
    nlinarith [inv_le_one_of_one_le₀ (ht k)]
  obtain ⟨hvs, hvc'⟩ := (vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff Z').mpr hZ'_cov
  exact ⟨Z', hZ'_cent, hvs, hvc', hinv_le⟩

/-- Minimizing `vicregInvLoss G Z` subject to `vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0`
achieves the exact same infimum as minimizing subject to `vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0`
whenever the constrained feasible set is nonempty. -/
theorem csInf_vicregInvLoss_hinge_eq_csInf_vicregInvLoss_sq {N K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hGnn : ∀ i j, 0 ≤ G i j)
    (hne : ∃ Z : Matrix (Fin N) (Fin K) ℝ, vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0) :
    sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} =
      sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} := by
  let S_hinge := {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
    vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z}
  let S_sq := {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
    vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z}
  change sInf S_hinge = sInf S_sq
  have hsub : S_sq ⊆ S_hinge := fun r ⟨Z, hvs, hvc, hr⟩ ↦ by
    have hcov1 := (vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff Z).mp ⟨hvs, hvc⟩
    obtain ⟨hh1, hh2⟩ := (vicregVarHinge_eq_zero_and_vicregCovLoss_eq_zero_iff Z).mpr
      ⟨fun _ ↦ 1, fun _ ↦ le_rfl, by simpa [Matrix.diagonal_one] using hcov1⟩
    exact ⟨Z, hh1, hh2, hr⟩
  obtain ⟨Z0, hvs0, hvc0⟩ := hne
  have hne_sq : S_sq.Nonempty := ⟨vicregInvLoss G Z0, Z0, hvs0, hvc0, rfl⟩
  have hbdd_hinge : BddBelow S_hinge :=
    ⟨0, fun r ⟨Z, _, _, hr⟩ ↦ hr ▸ vicregInvLoss_nonneg_of_nonneg hGnn Z⟩
  refine le_antisymm (csInf_le_csInf hbdd_hinge hne_sq hsub) (le_csInf (hne_sq.mono hsub) ?_)
  rintro r ⟨Z, hvh, hvc, rfl⟩
  obtain ⟨Z', _, hvs', hvc', hle⟩ :=
    exists_vicregVarSq_zero_le_of_vicregVarHinge_zero hN hG hGnn hvh hvc
  exact (csInf_le (hbdd_hinge.mono hsub) ⟨Z', hvs', hvc', rfl⟩).trans hle

/-- Zero-mean Euclidean subspace `(span {1})ᗮ ⊆ EuclideanSpace ℝ (Fin N)`. -/
noncomputable def centeredSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))})ᗮ

theorem centeredSubspace_def (N : ℕ) :
    centeredSubspace N = (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))})ᗮ := by rfl

@[simp] theorem mem_centeredSubspace_iff {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ centeredSubspace N ↔ ∑ i : Fin N, v.ofLp i = 0 := by
  rw [centeredSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]

/-- Dimension `N - 1` of `centeredSubspace N` when `0 < N`. -/
theorem finrank_centeredSubspace {N : ℕ} (hN : 0 < N) :
    Module.finrank ℝ (centeredSubspace N) = N - 1 := by
  let oneVec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))
  have hone_ne : oneVec ≠ 0 := fun h0 ↦ by
    have h1 : oneVec.ofLp ⟨0, hN⟩ = 0 := by rw [h0]; rfl
    norm_num [oneVec] at h1
  have hadd := (Submodule.span ℝ {oneVec}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hone_ne, finrank_euclideanSpace_fin] at hadd
  change Module.finrank ℝ (Submodule.span ℝ {oneVec})ᗮ = N - 1; omega

/-- Restriction of `graphLaplacian G` to the zero-mean subspace `centeredSubspace N`. -/
noncomputable def centeredGraphLaplacianLin {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : centeredSubspace N →ₗ[ℝ] centeredSubspace N :=
  (Matrix.toEuclideanLin (graphLaplacian G)).restrict fun v _ ↦ by
    rw [mem_centeredSubspace_iff]; change ∑ i : Fin N, (graphLaplacian G *ᵥ v.ofLp) i = 0
    simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    simp_rw [show ∀ i, graphLaplacian G i j = graphLaplacian G j i from fun i ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (graphLaplacian_isSymm hG) j) i,
      graphLaplacian_row_sum G j, zero_mul]

/-- The restricted graph Laplacian operator on `centeredSubspace N` is symmetric. -/
theorem centeredGraphLaplacianLin_isSymmetric {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : (centeredGraphLaplacianLin hG).IsSymmetric := fun u v ↦
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (graphLaplacian_isSymm hG))) u.1 v.1

/-- Descending eigenvalues of `graphLaplacian G` restricted to `centeredSubspace N`. -/
noncomputable def centeredGraphLaplacianEigenvalues {N : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) : Fin (N - 1) → ℝ :=
  (centeredGraphLaplacianLin_isSymmetric hG).eigenvalues (finrank_centeredSubspace hN)

theorem centeredGraphLaplacianEigenvalues_def {N : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    centeredGraphLaplacianEigenvalues hN hG =
      (centeredGraphLaplacianLin_isSymmetric hG).eigenvalues (finrank_centeredSubspace hN) := by
  rfl

/-- Under `degreeMatrix G = c • 1` (`0 < c`) and `K + 1 ≤ N`, every `IsLEFeasible G Z_le`
satisfies `c⁻¹ * ∑_{k < K} μ_{smallest, k}(L|_{(span {1})ᗮ}) ≤ leObjective G Z_le`. -/
theorem leObjective_ge_sum_smallest_centered_eigenvalues {N K : ℕ} (hKN : K + 1 ≤ N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 < c)
    (hD : degreeMatrix G = c • 1) {Z_le : Matrix (Fin N) (Fin K) ℝ}
    (hfeas : IsLEFeasible G Z_le) :
    let hN : 0 < N := by omega
    let hK' : K ≤ N - 1 := by omega
    c⁻¹ * ∑ k : Fin K,
        centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k)) ≤
      leObjective G Z_le := by
  intro hN hK'; rcases (isLEFeasible_iff G Z_le).mp hfeas with ⟨hcent, hdeg⟩
  rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hdeg
  let hnU := finrank_centeredSubspace hN; let hLU := centeredGraphLaplacianLin_isSymmetric hG
  have hNeg : (-centeredGraphLaplacianLin hG).IsSymmetric := fun x y ↦ by simp [hLU x y]
  let u : Fin K → centeredSubspace N := fun k ↦
    ⟨WithLp.toLp 2 (fun i ↦ Real.sqrt c * Z_le i k), by
      rw [mem_centeredSubspace_iff]; change ∑ i : Fin N, Real.sqrt c * Z_le i k = 0
      rw [← Finset.mul_sum, (isColumnCentered_iff Z_le).mp hcent k, mul_zero]⟩
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro j k
    have hentry := congrFun (congrFun hdeg j) k
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hentry
    change ⟪(u j).1, (u k).1⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ← hentry]
    change ∑ i : Fin N, Real.sqrt c * Z_le i j * (Real.sqrt c * Z_le i k) = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show Real.sqrt c * Z_le i j * (Real.sqrt c * Z_le i k) =
        (Real.sqrt c * Real.sqrt c) * (Z_le i j * Z_le i k) by ring, Real.mul_self_sqrt hc.le]
  have hKF := hNeg.sum_re_inner_apply_self_le_sum_eigenvalues hnU hu_orth
  simp only [RCLike.re_to_real, Fintype.card_fin] at hKF
  let bRev : OrthonormalBasis (Fin (N - 1)) ℝ (centeredSubspace N) :=
    (hLU.eigenvectorBasis hnU).reindex (Equiv.ofBijective Fin.rev Fin.rev_bijective)
  have heig_neg : hNeg.eigenvalues hnU =
      fun j ↦ -centeredGraphLaplacianEigenvalues hN hG (Fin.rev j) := by
    refine hNeg.eigenvalues_eq_of_eigenbasis hnU bRev
      (fun i j hij ↦ neg_le_neg (hLU.eigenvalues_antitone hnU (Fin.rev_le_rev.mpr hij)))
      fun j ↦ ?_
    have h := OrthonormalBasis.reindex_apply (hLU.eigenvectorBasis hnU)
      (Equiv.ofBijective Fin.rev Fin.rev_bijective) j
    have hrev : (Equiv.ofBijective Fin.rev Fin.rev_bijective).symm j = Fin.rev j := by
      apply (Equiv.ofBijective Fin.rev Fin.rev_bijective).injective; simp [Fin.rev_rev]
    rw [show bRev j = (hLU.eigenvectorBasis hnU).reindex
      (Equiv.ofBijective Fin.rev Fin.rev_bijective) j from rfl, h, hrev, LinearMap.neg_apply,
      hLU.apply_eigenvectorBasis hnU (Fin.rev j), centeredGraphLaplacianEigenvalues_def]
    simp [neg_smul]
  rw [heig_neg, sum_filter_lt_eq_sum_castLE hK', Finset.sum_neg_distrib] at hKF
  have hinner : ∑ k : Fin K, ⟪(-centeredGraphLaplacianLin hG) (u k), u k⟫_ℝ =
      -(c * leObjective G Z_le) := by
    rw [leObjective_def, trace_transpose_mul_mul_self, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.neg_apply, inner_neg_left, neg_inj]
    change ⟪toEuclideanLin (graphLaplacian G) (u k).1, (u k).1⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct (Real.sqrt c • fun i ↦ Z_le i k)
      (graphLaplacian G *ᵥ (Real.sqrt c • fun i ↦ Z_le i k)) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hc.le]
  rw [hinner] at hKF
  calc c⁻¹ * ∑ k : Fin K, centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k))
      ≤ c⁻¹ * (c * leObjective G Z_le) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)
    _ = leObjective G Z_le := inv_mul_cancel_left₀ hc.ne' _

/-- Existence of a Laplacian Eigenmaps optimal embedding achieving the `K` smallest centered
eigenvalues when `K + 1 ≤ N` and `degreeMatrix G = c • 1` (`0 < c`). -/
theorem exists_isLEFeasible_achieving_sum_smallest_centered_eigenvalues {N K : ℕ}
    (hKN : K + 1 ≤ N) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 < c)
    (hD : degreeMatrix G = c • 1) :
    let hN : 0 < N := by omega
    let hK' : K ≤ N - 1 := by omega
    ∃ Z_le : Matrix (Fin N) (Fin K) ℝ, IsLEFeasible G Z_le ∧
      leObjective G Z_le =
        c⁻¹ * ∑ k : Fin K,
          centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k)) := by
  intro hN hK'; let hnU := finrank_centeredSubspace hN
  let hLU := centeredGraphLaplacianLin_isSymmetric hG
  let idx : Fin K ↪ Fin (N - 1) := (Fin.castLEEmb hK').trans ⟨Fin.rev, Fin.rev_injective⟩
  let Z_le : Matrix (Fin N) (Fin K) ℝ :=
    Matrix.of fun i k ↦ (Real.sqrt c)⁻¹ * ((hLU.eigenvectorBasis hnU (idx k)).1).ofLp i
  refine ⟨Z_le, ?_, ?_⟩
  · rw [isLEFeasible_iff]; refine ⟨?_, ?_⟩
    · rw [isColumnCentered_iff]; intro k; simp only [Z_le, Matrix.of_apply, ← Finset.mul_sum]
      rw [(mem_centeredSubspace_iff _).mp (hLU.eigenvectorBasis hnU (idx k)).2, mul_zero]
    · rw [hD]; ext j k
      have horth := orthonormal_iff_ite.mp (hLU.eigenvectorBasis hnU).orthonormal (idx j) (idx k)
      change ⟪(hLU.eigenvectorBasis hnU (idx j)).1,
        (hLU.eigenvectorBasis hnU (idx k)).1⟫_ℝ = _ at horth
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
      simp only [idx.injective.eq_iff] at horth
      have hlhs : (Z_leᵀ * (c • (1 : Matrix (Fin N) (Fin N) ℝ)) * Z_le) j k =
          c * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) *
            dotProduct (hLU.eigenvectorBasis hnU (idx j)).1.ofLp
              (hLU.eigenvectorBasis hnU (idx k)).1.ofLp := by
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Z_le, Matrix.of_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlhs, ← mul_inv, Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne', one_mul, horth,
        Matrix.one_apply]
  · rw [leObjective_def, trace_transpose_mul_mul_self, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heig := congrArg (WithLp.ofLp ∘ Subtype.val) (hLU.apply_eigenvectorBasis hnU (idx k))
    change graphLaplacian G *ᵥ (hLU.eigenvectorBasis hnU (idx k)).1.ofLp =
      centeredGraphLaplacianEigenvalues hN hG (idx k) •
        (hLU.eigenvectorBasis hnU (idx k)).1.ofLp at heig
    have hnorm := orthonormal_iff_ite.mp (hLU.eigenvectorBasis hnU).orthonormal (idx k) (idx k)
    change ⟪(hLU.eigenvectorBasis hnU (idx k)).1,
      (hLU.eigenvectorBasis hnU (idx k)).1⟫_ℝ = _ at hnorm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm
    simp only [↓reduceIte] at hnorm
    rw [show (fun i ↦ Z_le i k) =
      (Real.sqrt c)⁻¹ • (hLU.eigenvectorBasis hnU (idx k)).1.ofLp from rfl, Matrix.mulVec_smul,
      heig, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hnorm, mul_one, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]; rfl

/-- Under isotropic degree `degreeMatrix G = c • 1` (`0 < c`) and `K + 1 ≤ N`, the infimum of the
Laplacian Eigenmaps objective `leObjective G Z` over `IsLEFeasible G Z` equals `c⁻¹` times the sum
of the `K` smallest centered eigenvalues of `graphLaplacian G`. -/
theorem csInf_leObjective_eq_sum_smallest_centered_eigenvalues {N K : ℕ} (hKN : K + 1 ≤ N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 < c)
    (hD : degreeMatrix G = c • 1) :
    let hN : 0 < N := by omega
    let hK' : K ≤ N - 1 := by omega
    sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ, IsLEFeasible G Z ∧ r = leObjective G Z} =
      c⁻¹ * ∑ k : Fin K,
        centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k)) := by
  intro hN hK'
  obtain ⟨Z_le, hfeas, hobj⟩ :=
    exists_isLEFeasible_achieving_sum_smallest_centered_eigenvalues hKN hG hc hD
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨c⁻¹ * ∑ k : Fin K,
      centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k)), ?_⟩
      ⟨Z_le, hfeas, hobj.symm⟩
    rintro r ⟨Z, hZ, rfl⟩
    exact leObjective_ge_sum_smallest_centered_eigenvalues hKN hG hc hD hZ
  · refine le_csInf ⟨leObjective G Z_le, Z_le, hfeas, rfl⟩ ?_
    rintro r ⟨Z, hZ, rfl⟩
    exact leObjective_ge_sum_smallest_centered_eigenvalues hKN hG hc hD hZ

/-- Under isotropic degree `degreeMatrix G = c • 1` (`0 < c`), nonnegative symmetric `G`, and
`K + 1 ≤ N`, the constrained VICReg minimum under either hinge or quadratic variance equals twice
the sum of the `K` smallest centered eigenvalues of `graphLaplacian G`. -/
theorem csInf_vicregInvLoss_constrained_eq_sum_smallest_centered_eigenvalues {N K : ℕ}
    (hKN : K + 1 ≤ N) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (hGnn : ∀ i j, 0 ≤ G i j) {c : ℝ} (hc : 0 < c) (hD : degreeMatrix G = c • 1) :
    let hN : 0 < N := by omega
    let hK' : K ≤ N - 1 := by omega
    let val := 2 * ∑ k : Fin K,
      centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k))
    sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} = val ∧
    sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} = val := by
  intro hN hK' val
  obtain ⟨Z_le, hfeas, hobj⟩ :=
    exists_isLEFeasible_achieving_sum_smallest_centered_eigenvalues hKN hG hc hD
  let s := Real.sqrt ((N : ℝ) * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hc)
  obtain ⟨_, hvs0, hvc0⟩ := (isLEFeasible_iff_rescaled_vicreg_constraints hN hc hD Z_le).mp hfeas
  have heq_sq : sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
      vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} = val := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, fun r ⟨Z, _, _, hr⟩ ↦ hr ▸ vicregInvLoss_nonneg_of_nonneg hGnn Z⟩
        ⟨s • Z_le, hvs0, hvc0, ?_⟩
      rw [vicregInvLoss_rescaled_eq_two_mul_leObjective hN hG hc.le, hobj]
      dsimp only [val]; field_simp [hc.ne']
    · refine le_csInf ⟨vicregInvLoss G (s • Z_le), s • Z_le, hvs0, hvc0, rfl⟩ ?_
      rintro r ⟨Z, hvs, hvc, rfl⟩; let Z0 := centeringMatrix N * Z
      have hZ0_cov : empiricalCov Z0 = 1 := by
        rw [empiricalCov_centeringMatrix_mul hN Z,
          (vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff Z).mp ⟨hvs, hvc⟩]
      obtain ⟨hvs_0, hvc_0⟩ := (vicregVarSq_eq_zero_and_vicregCovLoss_eq_zero_iff Z0).mpr hZ0_cov
      have hfeas0 : IsLEFeasible G (s⁻¹ • Z0) := by
        rw [isLEFeasible_iff_rescaled_vicreg_constraints hN hc hD]
        change IsColumnCentered (s • (s⁻¹ • Z0)) ∧ _
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        exact ⟨isColumnCentered_centeringMatrix_mul hN Z, hvs_0, hvc_0⟩
      have hle := leObjective_ge_sum_smallest_centered_eigenvalues hKN hG hc hD hfeas0
      dsimp only at hle
      have hinv_s : vicregInvLoss G Z0 = 2 * c * leObjective G (s⁻¹ • Z0) := by
        have h1 := vicregInvLoss_rescaled_eq_two_mul_leObjective hN hG hc.le (s⁻¹ • Z0)
        change vicregInvLoss G (s • (s⁻¹ • Z0)) = _ at h1
        rwa [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul] at h1
      rw [← vicregInvLoss_centeringMatrix_mul' hG Z, hinv_s]
      calc val = 2 * c * (c⁻¹ * ∑ k : Fin K,
            centeredGraphLaplacianEigenvalues hN hG (Fin.rev (Fin.castLE hK' k))) := by
              dsimp only [val]; field_simp [hc.ne']
        _ ≤ 2 * c * leObjective G (s⁻¹ • Z0) := mul_le_mul_of_nonneg_left hle (by positivity)
  exact ⟨heq_sq, by
    rw [csInf_vicregInvLoss_hinge_eq_csInf_vicregInvLoss_sq hN hG hGnn ⟨s • Z_le, hvs0, hvc0⟩,
      heq_sq]⟩

/-- Genuine-carrier counterexample on `N = 2, K = 1`, `G = !![0, 1; 1, 0]` (`degreeMatrix G = 1`):
an unrescaled Laplacian Eigenmaps feasible matrix `Z_le` (`Z_leᵀ * D * Z_le = 1`) has strictly
positive `vicregVarHinge` and `vicregVarSq` without the `√(N * c) = √2` scaling. -/
theorem leFeasible_unrescaled_vicregVar_pos_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Z_le : Matrix (Fin 2) (Fin 1) ℝ := !![(Real.sqrt 2)⁻¹; -(Real.sqrt 2)⁻¹]
    G.IsSymm ∧ degreeMatrix G = (1 : ℝ) • 1 ∧ IsLEFeasible G Z_le ∧
      0 < vicregVarHinge Z_le ∧ 0 < vicregVarSq Z_le := by
  intro G Z_le
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD : degreeMatrix G = (1 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [degreeMatrix_def, G, Fin.sum_univ_two]
  have hcent : IsColumnCentered Z_le := by
    rw [isColumnCentered_iff]; intro k; fin_cases k; simp [Z_le, Fin.sum_univ_two]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have hfeas : IsLEFeasible G Z_le := by
    rw [isLEFeasible_iff, hD, one_smul, Matrix.mul_one]
    refine ⟨hcent, ?_⟩; ext j k; fin_cases j; fin_cases k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Z_le, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul_neg, hsq2,
      Matrix.one_apply_eq]; norm_num
  have hcov : empiricalCov Z_le 0 0 = 1 / 2 := by
    rw [empiricalCov_def, Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hcent]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Z_le, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_mul_neg, hsq2, smul_eq_mul]; norm_num
  refine ⟨hG, hD, hfeas, ?_, ?_⟩
  · rw [vicregVarHinge_def, Fin.sum_univ_one, hcov]
    have hlt : Real.sqrt (1 / 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact lt_max_of_lt_right (by linarith)
  · rw [vicregVarSq_def, Fin.sum_univ_one, hcov]; norm_num

/-! ### 6b. Locally Linear Embedding Idempotence Equivalence -/

/-- Locally Linear Embedding (LLE) idempotence equivalence (`content/vicreg.tex`, line 250):
when `graphLaplacian G` is symmetric and idempotent (`L * L = L`), the quadratic form
`(Zᵀ * Lᵀ * L * Z).trace` coincides with the Laplacian Eigenmaps objective `leObjective G Z`. -/
theorem lleObjective_eq_leObjective_of_isIdempotent {N K : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hLsym : (graphLaplacian G).IsSymm)
    (hLidem : graphLaplacian G * graphLaplacian G = graphLaplacian G)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    (Zᵀ * (graphLaplacian G)ᵀ * graphLaplacian G * Z).trace = leObjective G Z := by
  rw [hLsym.eq, Matrix.mul_assoc Zᵀ (graphLaplacian G), hLidem, leObjective_def]

/-- Under symmetric idempotence of `graphLaplacian G`, the squared Frobenius norm
`‖graphLaplacian G * Z‖ ^ 2` equals `leObjective G Z`. -/
theorem frobenius_norm_sq_graphLaplacian_mul_eq_leObjective {N K : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hLsym : (graphLaplacian G).IsSymm)
    (hLidem : graphLaplacian G * graphLaplacian G = graphLaplacian G)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    ‖graphLaplacian G * Z‖ ^ 2 = leObjective G Z := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    ← Matrix.mul_assoc (Zᵀ * (graphLaplacian G)ᵀ),
    lleObjective_eq_leObjective_of_isIdempotent hLsym hLidem]

/-- Any class-normalized block-clique relation matrix has isotropic degree matrix `1` and a
symmetric, idempotent graph Laplacian (`content/vicreg.tex`, line 250). -/
theorem graphLaplacian_normalizedPartition_isIdempotent {N C : ℕ} (y : Fin N → Fin C) :
    let cnt : Fin C → ℕ := fun c ↦ (Finset.univ.filter fun m : Fin N ↦ y m = c).card
    let G : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ if y i = y j then (cnt (y i) : ℝ)⁻¹ else 0
    degreeMatrix G = 1 ∧ (graphLaplacian G).IsSymm ∧
      graphLaplacian G * graphLaplacian G = graphLaplacian G := by
  intro cnt G
  have hcnt_pos : ∀ i : Fin N, 0 < cnt (y i) := fun i ↦
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hD : degreeMatrix G = 1 := by
    ext i j; simp only [degreeMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      simp only [degreeVec_apply, G, Matrix.of_apply]
      rw [← Finset.sum_filter,
        show (Finset.univ.filter fun m : Fin N ↦ y i = y m) =
          Finset.univ.filter fun m : Fin N ↦ y m = y i by
            ext m; simp [eq_comm],
        Finset.sum_const, nsmul_eq_mul]
      change (cnt (y i) : ℝ) * (cnt (y i) : ℝ)⁻¹ = 1
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hcnt_pos i).ne')
    · rfl
  have hGsym : G.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, G, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rw [h2]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hsym : (graphLaplacian G).IsSymm := graphLaplacian_isSymm hGsym
  have hGG : G * G = G := by
    ext i k
    simp only [Matrix.mul_apply, G, Matrix.of_apply]
    by_cases hik : y i = y k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h]
      have hsum : (∑ j : Fin N,
          (if y i = y j then (cnt (y i) : ℝ)⁻¹ else 0) *
            (if y j = y k then (cnt (y j) : ℝ)⁻¹ else 0)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ y j = y i),
            ((cnt (y i) : ℝ)⁻¹ * (cnt (y i) : ℝ)⁻¹) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : y i = y j
        · have hjk : y j = y k := hij.symm.trans hik
          simp [hij, hjk]
        · have hij' : ¬ y j = y i := fun h ↦ hij h.symm
          simp [hij, hij']
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      change (cnt (y i) : ℝ) * ((cnt (y i) : ℝ)⁻¹ * (cnt (y i) : ℝ)⁻¹) = _
      have hne : (cnt (y i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcnt_pos i).ne'
      field_simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : y i = y j
      · have hjk : y j ≠ y k := fun h ↦ hik (hij.trans h)
        simp [hij, hjk]
      · simp [hij]
  refine ⟨hD, hsym, ?_⟩
  rw [graphLaplacian_def, hD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hGG,
    sub_self, sub_zero]

/-! ### 6c. Kernel Locality Preserving Projections Equivalence -/

/-- Kernel Locality Preserving Projections feasibility on `(Φ, W)` is identical to Laplacian
Eigenmaps feasibility on `Z = Φ * W`. -/
theorem isKLPPFeasible_iff_isLEFeasible_mul {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) :
    IsKLPPFeasible G Φ W ↔ IsLEFeasible G (Φ * W) := by
  rw [isKLPPFeasible_iff, isLEFeasible_iff, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- The Kernel LPP trace objective on `(Φ, W)` equals the Laplacian Eigenmaps trace objective on
`Z = Φ * W`. -/
theorem klppObjective_eq_leObjective_mul {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) :
    klppObjective G Φ W = leObjective G (Φ * W) := by
  rw [klppObjective_def, leObjective_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Under isotropic degree `degreeMatrix G = c • 1` (`0 < c`, `0 < N`), Kernel LPP on `(Φ, W)` is
equivalent via `√(N * c)` head rescaling to variance and covariance constrained VICReg on
`Z = Φ * (√(N * c) • W)`. -/
theorem isKLPPFeasible_iff_rescaled_vicreg_constraints {N S K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 < c)
    (hD : degreeMatrix G = c • 1) (Φ : Matrix (Fin N) (Fin S) ℝ)
    (W : Matrix (Fin S) (Fin K) ℝ) :
    (IsKLPPFeasible G Φ W ↔
      IsColumnCentered (Φ * (Real.sqrt ((N : ℝ) * c) • W)) ∧
      vicregVarSq (Φ * (Real.sqrt ((N : ℝ) * c) • W)) = 0 ∧
      vicregCovLoss (Φ * (Real.sqrt ((N : ℝ) * c) • W)) = 0) ∧
    vicregInvLoss G (Φ * (Real.sqrt ((N : ℝ) * c) • W)) = 2 * c * klppObjective G Φ W := by
  rw [isKLPPFeasible_iff_isLEFeasible_mul, klppObjective_eq_leObjective_mul, Matrix.mul_smul]
  exact ⟨isLEFeasible_iff_rescaled_vicreg_constraints hN hc hD (Φ * W),
    vicregInvLoss_rescaled_eq_two_mul_leObjective hN hG hc.le (Φ * W)⟩

/-- Any feature matrix `Φ` whose Gram kernel `Φ * Φᵀ` is positive definite induces a surjective
linear map `Φ.toEuclideanLin`. -/
theorem range_toEuclideanLin_eq_top_of_posDef_mul_transpose {N S : ℕ}
    (Φ : Matrix (Fin N) (Fin S) ℝ) (hK : (Φ * Φᵀ).PosDef) :
    LinearMap.range Φ.toEuclideanLin = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  have hunit : IsUnit (Φ * Φᵀ).det := hK.det_pos.ne'.isUnit
  let x : Fin N → ℝ := (Φ * Φᵀ)⁻¹ *ᵥ y.ofLp
  refine ⟨WithLp.toLp 2 (Φᵀ *ᵥ x), ?_⟩
  ext i
  have hmul : Φ *ᵥ (Φᵀ *ᵥ x) = y.ofLp := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (Φ * Φᵀ) hunit, Matrix.one_mulVec]
  simpa using congrFun hmul i

/-- When `Φ : Matrix (Fin N) (Fin S) ℝ` induces a surjective map
`LinearMap.range Φ.toEuclideanLin = ⊤`, minimizing the Kernel LPP objective over all
`W : Matrix (Fin S) (Fin K) ℝ` achieves the exact same infimum as minimizing the Laplacian
Eigenmaps objective over all `Z : Matrix (Fin N) (Fin K) ℝ`. -/
theorem csInf_klppObjective_eq_leObjective_of_surjective {N S K : ℕ}
    (G : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin S) ℝ)
    (hΦ : LinearMap.range Φ.toEuclideanLin = ⊤) :
    sInf {r : ℝ | ∃ W : Matrix (Fin S) (Fin K) ℝ,
        IsKLPPFeasible G Φ W ∧ r = klppObjective G Φ W} =
      sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        IsLEFeasible G Z ∧ r = leObjective G Z} := by
  have hset :
      {r : ℝ | ∃ W : Matrix (Fin S) (Fin K) ℝ,
          IsKLPPFeasible G Φ W ∧ r = klppObjective G Φ W} =
        {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
          IsLEFeasible G Z ∧ r = leObjective G Z} := by
    ext r; constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨Φ * W, (isKLPPFeasible_iff_isLEFeasible_mul G Φ W).mp hW,
        klppObjective_eq_leObjective_mul G Φ W⟩
    · rintro ⟨Z, hZ, rfl⟩
      have hcol : ∀ k : Fin K, ∃ w : Fin S → ℝ, Φ *ᵥ w = fun i ↦ Z i k := fun k ↦ by
        have hmem : WithLp.toLp 2 (fun i ↦ Z i k) ∈ LinearMap.range Φ.toEuclideanLin := by
          rw [hΦ]; exact Submodule.mem_top
        rcases LinearMap.mem_range.mp hmem with ⟨w, hw⟩
        refine ⟨w.ofLp, ?_⟩
        ext i
        simpa using congrFun (congrArg WithLp.ofLp hw) i
      choose w hw using hcol
      let W : Matrix (Fin S) (Fin K) ℝ := Matrix.of fun s k ↦ w k s
      have hWZ : Φ * W = Z := by
        ext i k
        simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hw k) i
      refine ⟨W, (isKLPPFeasible_iff_isLEFeasible_mul G Φ W).mpr (hWZ ▸ hZ), ?_⟩
      rw [klppObjective_eq_leObjective_mul, hWZ]
  rw [hset]

/-- Under isotropic degree `degreeMatrix G = c • 1` (`0 < c`), nonnegative symmetric `G`,
`K + 1 ≤ N`, and surjective feature map `LinearMap.range Φ.toEuclideanLin = ⊤`, `2 * c` times
the Kernel LPP infimum equals the constrained VICReg minimum (under either quadratic or hinge
variance). -/
theorem two_mul_csInf_klppObjective_eq_csInf_vicregInvLoss {N S K : ℕ} (hKN : K + 1 ≤ N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hGnn : ∀ i j, 0 ≤ G i j) {c : ℝ}
    (hc : 0 < c) (hD : degreeMatrix G = c • 1) (Φ : Matrix (Fin N) (Fin S) ℝ)
    (hΦ : LinearMap.range Φ.toEuclideanLin = ⊤) :
    let klppInf := sInf {r : ℝ | ∃ W : Matrix (Fin S) (Fin K) ℝ,
      IsKLPPFeasible G Φ W ∧ r = klppObjective G Φ W}
    2 * c * klppInf =
      sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} ∧
    2 * c * klppInf =
      sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} := by
  intro klppInf
  obtain ⟨hsq, hhinge⟩ :=
    csInf_vicregInvLoss_constrained_eq_sum_smallest_centered_eigenvalues hKN hG hGnn hc hD
  have hle := csInf_leObjective_eq_sum_smallest_centered_eigenvalues hKN hG hc hD
  have hklpp : klppInf = sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
      IsLEFeasible G Z ∧ r = leObjective G Z} :=
    csInf_klppObjective_eq_leObjective_of_surjective G Φ hΦ
  rw [hklpp, hle, hsq, hhinge]
  constructor <;> field_simp [hc.ne']

/-- Companion form of `two_mul_csInf_klppObjective_eq_csInf_vicregInvLoss`: the Kernel LPP
infimum equals `(2 * c)⁻¹` times the constrained VICReg minimum. -/
theorem csInf_klppObjective_eq_inv_two_mul_csInf_vicregInvLoss {N S K : ℕ} (hKN : K + 1 ≤ N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hGnn : ∀ i j, 0 ≤ G i j) {c : ℝ}
    (hc : 0 < c) (hD : degreeMatrix G = c • 1) (Φ : Matrix (Fin N) (Fin S) ℝ)
    (hΦ : LinearMap.range Φ.toEuclideanLin = ⊤) :
    let klppInf := sInf {r : ℝ | ∃ W : Matrix (Fin S) (Fin K) ℝ,
      IsKLPPFeasible G Φ W ∧ r = klppObjective G Φ W}
    klppInf = (2 * c)⁻¹ *
      sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarSq Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} ∧
    klppInf = (2 * c)⁻¹ *
      sInf {r : ℝ | ∃ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregVarHinge Z = 0 ∧ vicregCovLoss Z = 0 ∧ r = vicregInvLoss G Z} := by
  intro klppInf
  obtain ⟨h1, h2⟩ := two_mul_csInf_klppObjective_eq_csInf_vicregInvLoss hKN hG hGnn hc hD Φ hΦ
  have hc2 : (2 * c) ≠ 0 := by positivity
  dsimp only [klppInf]
  refine ⟨?_, ?_⟩
  · rw [← h1]; field_simp [hc2]
  · rw [← h2]; field_simp [hc2]

end Papers.arxiv_2205_11508
