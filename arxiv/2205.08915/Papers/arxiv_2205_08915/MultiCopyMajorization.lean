module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08915.ConvexGeometry
public import Papers.arxiv_2205_08915.MarginalAverageSet
public import Papers.arxiv_2205_08915.QuantumSubadditivity

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Multi-Copy Marginal Quantum and Classical Majorization

This module formalizes the multi-copy marginal majorization characterization (both quantum and
classical) from Henrik Wilming, *"Correlations in typicality and an affirmative solution to the
exact catalytic entropy conjecture"*, `arXiv:2205.08915v1`:

1. **Traceless Hermitian offset space and entropy-superlevel interiority**:
   `tracelessHermitianSubmodule`, convexity `entropySuperlevelOffset_convex`, interiority of `0`
   at strictly positive definite states `zero_mem_interior_entropySuperlevelOffset`, and
   `exists_mem_marginalAverageSet_of_posDef_of_entropy_lt`.
2. **Support alignment, Hilbert-space compression to `Matrix.SupportIdx`, and multi-copy
   majorization**:
   kernel alignment when `ρ.rank ≤ ρ'.rank`, compression to the support subspace of `ρ'`,
   isometric lifting of quantum majorization,
   `exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le`,
   `multiCopy_catalytic_majorization_iff`, `multiCopy_catalytic_majorization_iff'`, and the
   classical counterparts `exists_piMarginal_classicalMajorizes_of_entropy_lt_and_vecRank_le`
   and `classical_multiCopy_majorization_iff`.

## Main declarations

* `Papers.arxiv_2205_08915.tracelessHermitianSubmodule`,
  `Papers.arxiv_2205_08915.mem_tracelessHermitianSubmodule_iff`,
  `Papers.arxiv_2205_08915.entropySuperlevelOffset_convex`,
  `Papers.arxiv_2205_08915.zero_mem_interior_entropySuperlevelOffset`,
  `Papers.arxiv_2205_08915.exists_mem_marginalAverageSet_of_posDef_of_entropy_lt`
* `Papers.arxiv_2205_08915.exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le`,
  `Papers.arxiv_2205_08915.multiCopy_catalytic_majorization_iff`,
  `Papers.arxiv_2205_08915.multiCopy_catalytic_majorization_iff'`
* `Papers.arxiv_2205_08915.exists_piMarginal_classicalMajorizes_of_entropy_lt_and_vecRank_le`,
  `Papers.arxiv_2205_08915.classical_multiCopy_majorization_iff`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v1`):

* Lemma 1 (`\label{lemma:main}`, lines 179–186, together with lines 201–202 and 239–240):
  `exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le`,
  `multiCopy_catalytic_majorization_iff`, `multiCopy_catalytic_majorization_iff'`,
  `exists_piMarginal_classicalMajorizes_of_entropy_lt_and_vecRank_le`,
  `classical_multiCopy_majorization_iff`.
* Lines 305–310 ("if" direction via support alignment, Hilbert-space compression to
  $\mathrm{supp}(\rho')$, interiority in the convex entropy superlevel set, Corollary 7
  `\label{cor:convex}`, and Lemma 5 `\label{lemma:typ}`):
  `tracelessHermitianSubmodule`, `entropySuperlevelOffset_convex`,
  `zero_mem_interior_entropySuperlevelOffset`,
  `exists_mem_marginalAverageSet_of_posDef_of_entropy_lt`,
  `exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le`.
* Lines 311–320 ("only if" direction): wired from
  `vonNeumannEntropyTwo_lt_and_rank_le_of_marginal_quantumMajorizes` and
  `shannonEntropyBase2_lt_and_vecRank_le_of_piMarginal_majorizes`.

## Formalization Notes

* In lines 308–309 of `arXiv:2205.08915v1`, setting $H(\rho') - H(\rho) = 2\delta > 0$ and
  $C = \{\tau \in \mathcal{D} \mid H(\tau) \ge H(\rho) + \delta\}$ does not satisfy the strict
  hypothesis $H(\tau) > H(\rho) + 2\delta$ of Lemma 5 with the same symbol
  $\delta$; invoking Lemma 5 (`exists_n_typicality_marginalAverageSet_lt`) with a smaller gap
  parameter $\delta' = \delta / 3 > 0$ ensures $H(\tau) \ge H(\rho) + \delta > H(\rho) + 2\delta'$
  uniformly across $C$.
-/

public section
noncomputable section

open Finset Function InformationTheory Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise MatrixOrder

namespace Papers.arxiv_2205_08915

/-! ### 1. Traceless Hermitian offsets, entropy-superlevel interiority, and the `PosDef` case -/

section PosDefEntropyInterior

/-- The real submodule of traceless Hermitian matrices `{M : Matrix K K ℂ | M.IsHermitian ∧
M.trace = 0}`, which serves as the offset space to unit-trace Hermitian matrices. -/
def tracelessHermitianSubmodule (K : Type*) [Fintype K] : Submodule ℝ (Matrix K K ℂ) where
  carrier := {M : Matrix K K ℂ | M.IsHermitian ∧ M.trace = 0}
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero K ℂ⟩
  smul_mem' c {A} hA :=
    ⟨hA.1.smul (IsSelfAdjoint.all c), by rw [Matrix.trace_smul, hA.2, smul_zero]⟩

/-- Membership characterization for `tracelessHermitianSubmodule`. -/
@[simp]
theorem mem_tracelessHermitianSubmodule_iff {K : Type*} [Fintype K] {M : Matrix K K ℂ} :
    M ∈ tracelessHermitianSubmodule K ↔ M.IsHermitian ∧ M.trace = 0 := by rfl

private lemma offset_convex_combo {K : Type*} [Fintype K] (ω' : Matrix K K ℂ)
    (u w : tracelessHermitianSubmodule K) {a b : ℝ} (hab : a + b = 1) :
    ((a • u + b • w : tracelessHermitianSubmodule K) : Matrix K K ℂ) + ω' =
      a • (u.1 + ω') + b • (w.1 + ω') := by
  calc (a • u.1 + b • w.1) + ω' = (a • u.1 + b • w.1) + (a + b) • ω' := by rw [hab, one_smul]
    _ = a • (u.1 + ω') + b • (w.1 + ω') := by rw [add_smul, smul_add, smul_add]; abel

/-- For any base matrix `ω' : Matrix K K ℂ` and threshold `c : ℝ`, the offset superlevel set of
traceless Hermitian perturbations `v` such that `v.1 + ω'` is a density matrix with base-2 von
Neumann entropy at least `c` is convex over `ℝ`. -/
theorem entropySuperlevelOffset_convex {K : Type*} [Fintype K] [DecidableEq K]
    (ω' : Matrix K K ℂ) (c : ℝ) :
    Convex ℝ {v : tracelessHermitianSubmodule K |
      (v.1 + ω').IsDensityMatrix ∧ c ≤ (v.1 + ω').vonNeumannEntropyTwo} := by
  intro u hu w hw a b ha hb hab
  change (((a • u + b • w : tracelessHermitianSubmodule K) : Matrix K K ℂ) + ω').IsDensityMatrix ∧
    c ≤ (((a • u + b • w : tracelessHermitianSubmodule K) : Matrix K K ℂ) + ω').vonNeumannEntropyTwo
  rw [offset_convex_combo ω' u w hab]
  refine ⟨Matrix.convex_setOf_isDensityMatrix hu.1 hw.1 ha hb hab, ?_⟩
  have hconc := Matrix.concaveOn_vonNeumannEntropy.2 hu.1.posSemidef hw.1.posSemidef ha hb hab
  simp only [smul_eq_mul] at hconc
  have hdiv := div_le_div_of_nonneg_right hconc (Real.log_nonneg one_le_two)
  have hlin : a * (u.1 + ω').vonNeumannEntropyTwo + b * (w.1 + ω').vonNeumannEntropyTwo =
      (a * (u.1 + ω').vonNeumannEntropy + b * (w.1 + ω').vonNeumannEntropy) / Real.log 2 := by
    rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def]; ring
  rw [← Matrix.vonNeumannEntropyTwo_def, ← hlin] at hdiv
  have hcomb : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [hu.2, hw.2]

/-- If `ω'` is a strictly positive definite density matrix and `c < ω'.vonNeumannEntropyTwo`,
then `0` lies in the interior of `{v : tracelessHermitianSubmodule K | (v.1 + ω').IsDensityMatrix ∧
c ≤ (v.1 + ω').vonNeumannEntropyTwo}`. -/
theorem zero_mem_interior_entropySuperlevelOffset {K : Type*} [Fintype K] [DecidableEq K]
    {ω' : Matrix K K ℂ} {c : ℝ} (hω'_dm : ω'.IsDensityMatrix) (hω'_pd : ω'.PosDef)
    (hc : c < ω'.vonNeumannEntropyTwo) :
    (0 : tracelessHermitianSubmodule K) ∈
      interior {v : tracelessHermitianSubmodule K |
        (v.1 + ω').IsDensityMatrix ∧ c ≤ (v.1 + ω').vonNeumannEntropyTwo} := by
  let φ : tracelessHermitianSubmodule K → {A : Matrix K K ℂ // A.IsHermitian} :=
    fun v ↦ ⟨v.1 + ω', v.2.1.add hω'_dm.isHermitian⟩
  have heig_cont : Continuous fun v ↦ (φ v).2.eigenvalues :=
    Matrix.continuous_eigenvalues.comp
      (Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _)
  let U₁ : Set (tracelessHermitianSubmodule K) := {v | ∀ k : K, 0 < (φ v).2.eigenvalues k}
  have hU₁_open : IsOpen U₁ := by
    rw [show U₁ = ⋂ k : K, {v | 0 < (φ v).2.eigenvalues k} by ext v; simp [U₁]]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const ((continuous_apply k).comp heig_cont)
  have h0_U₁ : (0 : tracelessHermitianSubmodule K) ∈ U₁ :=
    (φ 0).2.posDef_iff_eigenvalues_pos.mp (by simpa [φ] using hω'_pd)
  have hent_cont :
      Continuous (fun v : tracelessHermitianSubmodule K ↦ (v.1 + ω').vonNeumannEntropyTwo) := by
    rw [show (fun v : tracelessHermitianSubmodule K ↦ (v.1 + ω').vonNeumannEntropyTwo) =
        fun v ↦ (Real.log 2)⁻¹ * ∑ k : K, Real.negMulLog ((φ v).2.eigenvalues k) by
      ext v; rw [vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues (φ v).2,
        shannonEntropyBase2_eq_sum_negMulLog]]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      Real.continuous_negMulLog.comp ((continuous_apply k).comp heig_cont))
  let U₂ : Set (tracelessHermitianSubmodule K) := {v | c < (v.1 + ω').vonNeumannEntropyTwo}
  refine mem_interior.mpr ⟨U₁ ∩ U₂, fun v ⟨hv₁, hv₂⟩ ↦ ?_,
    hU₁_open.inter (isOpen_lt continuous_const hent_cont), h0_U₁, by simpa [U₂] using hc⟩
  exact ⟨Matrix.isDensityMatrix_iff.mpr ⟨((φ v).2.posDef_iff_eigenvalues_pos.mpr hv₁).posSemidef,
    by rw [Matrix.trace_add, v.2.2, hω'_dm.trace, zero_add]⟩, hv₂.le⟩

/-- If `ω` is a density matrix, `ω'` is a strictly positive definite density matrix, and
`ω.vonNeumannEntropyTwo < ω'.vonNeumannEntropyTwo`, then `ω' ∈ marginalAverageSet n ω` for
some `n > 0`. -/
theorem exists_mem_marginalAverageSet_of_posDef_of_entropy_lt
    {K : Type*} [Fintype K] [DecidableEq K] {ω ω' : Matrix K K ℂ}
    (hω : ω.IsDensityMatrix) (hω'_dm : ω'.IsDensityMatrix) (hω'_pd : ω'.PosDef)
    (hent : ω.vonNeumannEntropyTwo < ω'.vonNeumannEntropyTwo) :
    ∃ n : ℕ, 0 < n ∧ ω' ∈ marginalAverageSet n ω := by
  have : Nonempty K := hω'_dm.nonempty
  let δ : ℝ := (ω'.vonNeumannEntropyTwo - ω.vonNeumannEntropyTwo) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C : Set (tracelessHermitianSubmodule K) := {v | (v.1 + ω').IsDensityMatrix ∧
    ω.vonNeumannEntropyTwo + δ ≤ (v.1 + ω').vonNeumannEntropyTwo}
  have h0_int : (0 : tracelessHermitianSubmodule K) ∈ interior C :=
    zero_mem_interior_entropySuperlevelOffset hω'_dm hω'_pd (by dsimp [δ]; linarith)
  have hex : ∀ {ε : ℝ}, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ {ρ ρ' : Matrix K K ℂ},
      ρ.IsDensityMatrix → ρ'.IsDensityMatrix →
        ρ.vonNeumannEntropyTwo + 2 * (δ / 3) < ρ'.vonNeumannEntropyTwo →
        (∃ τ ∈ marginalAverageSet n ρ, Matrix.traceDist ρ' τ < ε / 2) ∧
          traceDistInf ρ' (marginalAverageSet n ρ) < ε / 2 :=
    fun hε ↦ exists_n_typicality_marginalAverageSet_lt K (by positivity) (half_pos hε)
  let nOf : ℝ → ℕ := fun ε ↦ if hε : 0 < ε then (hex hε).choose else 1
  let C_fam : ℝ → Set (tracelessHermitianSubmodule K) :=
    fun ε ↦ {v | v.1 + ω' ∈ marginalAverageSet (nOf ε) ω}
  have hnOf_pos : ∀ {ε : ℝ}, 0 < ε → 0 < nOf ε := fun hε ↦ by
    simp only [nOf, hε, ↓reduceDIte]; exact (hex hε).choose_spec.1
  have hC_fam_ne : ∀ {ε : ℝ}, 0 < ε → (C_fam ε).Nonempty := fun {ε} hε ↦ by
    let μ : Matrix K K ℂ := (Fintype.card K : ℂ)⁻¹ • (1 : Matrix K K ℂ)
    have hμ_dm : μ.IsDensityMatrix := isDensityMatrix_maximallyMixed
    refine ⟨⟨μ - ω', hμ_dm.isHermitian.sub hω'_dm.isHermitian,
      by rw [Matrix.trace_sub, hμ_dm.trace, hω'_dm.trace, sub_self]⟩, ?_⟩
    change (μ - ω') + ω' ∈ marginalAverageSet (nOf ε) ω
    rw [sub_add_cancel]; exact maximallyMixed_mem_marginalAverageSet (hnOf_pos hε) hω
  have hC_fam : ∀ ε > 0, (C_fam ε).Nonempty ∧ IsClosed (C_fam ε) ∧ Convex ℝ (C_fam ε) :=
    fun ε hε ↦ ⟨hC_fam_ne hε, (isClosed_marginalAverageSet (nOf ε) ω).preimage
      (continuous_subtype_val.add continuous_const), fun u hu w hw a b ha hb hab ↦ by
        change ((a • u + b • w : tracelessHermitianSubmodule K) : Matrix K K ℂ) + ω' ∈
          marginalAverageSet (nOf ε) ω
        rw [offset_convex_combo ω' u w hab]
        exact convex_marginalAverageSet (nOf ε) ω hu hw ha hb hab⟩
  have hdist : ∀ ε > 0, ∀ v ∈ C, Metric.infDist v (C_fam ε) < ε := by
    intro ε hε v hv
    obtain ⟨τ, hτ_mem, hτ_td⟩ := ((hex hε).choose_spec.2 hω hv.1 (by linarith [hv.2])).1
    have hτ_mem' : τ ∈ marginalAverageSet (nOf ε) ω := by
      simpa only [nOf, hε, ↓reduceDIte] using hτ_mem
    have hτ_dm := marginalAverageSet_subset_isDensityMatrix (hnOf_pos hε) ω hτ_mem'
    let c : tracelessHermitianSubmodule K := ⟨τ - ω', hτ_dm.isHermitian.sub hω'_dm.isHermitian,
      by rw [Matrix.trace_sub, hτ_dm.trace, hω'_dm.trace, sub_self]⟩
    have hc_mem : c ∈ C_fam ε := by
      change (τ - ω') + ω' ∈ marginalAverageSet (nOf ε) ω; rwa [sub_add_cancel]
    have hd_eq : dist v c = dist (v.1 + ω') τ := by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; exact congrArg norm (by dsimp [c]; abel)
    refine (Metric.infDist_lt_iff (hC_fam_ne hε)).mpr ⟨c, hc_mem, ?_⟩
    rw [hd_eq]
    linarith [dist_le_two_mul_traceDist_of_isHermitian (hv.1.isHermitian.sub hτ_dm.isHermitian)]
  obtain ⟨ε₀, hε₀, hmem_all⟩ := exists_eps_mem_of_interior_normed_lt hC_fam hdist h0_int
  have h0_mem := hmem_all (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
  exact ⟨nOf (ε₀ / 2), hnOf_pos (half_pos hε₀), by simpa [C_fam] using h0_mem⟩

end PosDefEntropyInterior

/-! ### 2. Isometric unitary lift, support compression, and multi-copy majorization -/

section SupportCompressionAndMainTheorem

private def isometryUnitaryLift {M N : Type*} [DecidableEq M] [Fintype N]
    (V : Matrix M N ℂ) (U : Matrix N N ℂ) : Matrix M M ℂ :=
  V * U * Vᴴ + (1 - V * Vᴴ)

private lemma isometry_conj_mul_proj_compl {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {V : Matrix M N ℂ} (hV : Vᴴ * V = 1) (X : Matrix N N ℂ) :
    (V * X * Vᴴ) * (1 - V * Vᴴ) = 0 := by
  calc (V * X * Vᴴ) * (1 - V * Vᴴ) = V * X * Vᴴ - V * X * (Vᴴ * V) * Vᴴ := by
        rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hV, Matrix.mul_one, sub_self]

private lemma proj_compl_mul_isometry_conj {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {V : Matrix M N ℂ} (hV : Vᴴ * V = 1) (X : Matrix N N ℂ) :
    (1 - V * Vᴴ) * (V * X * Vᴴ) = 0 := by
  calc (1 - V * Vᴴ) * (V * X * Vᴴ) = V * X * Vᴴ - V * (Vᴴ * V) * X * Vᴴ := by
        rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hV, Matrix.mul_one, sub_self]

private lemma isometry_conj_mul_isometry_conj {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq N] {V : Matrix M N ℂ} (hV : Vᴴ * V = 1) (X Y : Matrix N N ℂ) :
    (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := by
  calc (V * X * Vᴴ) * (V * Y * Vᴴ) = V * X * (Vᴴ * V) * Y * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (X * Y) * Vᴴ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc V X Y]

private lemma isometryUnitaryLift_mem_unitaryGroup {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {V : Matrix M N ℂ} (hV : Vᴴ * V = 1)
    (U : Matrix.unitaryGroup N ℂ) :
    isometryUnitaryLift V U.1 ∈ Matrix.unitaryGroup M ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hstar : (isometryUnitaryLift V U.1)ᴴ = V * U.1ᴴ * Vᴴ + (1 - V * Vᴴ) := by
    simp [isometryUnitaryLift, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hidem : (1 - V * Vᴴ) * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
    have h1 := proj_compl_mul_isometry_conj hV (1 : Matrix N N ℂ)
    rw [Matrix.mul_one] at h1; rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_zero]
  rw [hstar]; dsimp only [isometryUnitaryLift]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    isometry_conj_mul_isometry_conj hV U.1 U.1ᴴ,
    UnitarilyEquiv.unitary_mul_conjTranspose_self U, Matrix.mul_one,
    isometry_conj_mul_proj_compl hV U.1, add_zero,
    proj_compl_mul_isometry_conj hV U.1ᴴ, zero_add, hidem, add_sub_cancel]

private lemma isometryUnitaryLift_conj {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {V : Matrix M N ℂ} (hV : Vᴴ * V = 1)
    (U : Matrix.unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    isometryUnitaryLift V U.1 * (V * A * Vᴴ) * star (isometryUnitaryLift V U.1) =
      V * (U.1 * A * star U.1) * Vᴴ := by
  have hstar : star (isometryUnitaryLift V U.1) = V * star U.1 * Vᴴ + (1 - V * Vᴴ) := by
    simp [isometryUnitaryLift, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have hleft : isometryUnitaryLift V U.1 * (V * A * Vᴴ) = V * (U.1 * A) * Vᴴ := by
    dsimp only [isometryUnitaryLift]
    rw [Matrix.add_mul, isometry_conj_mul_isometry_conj hV U.1 A,
      proj_compl_mul_isometry_conj hV A, add_zero]
  rw [hleft, hstar, Matrix.mul_add, isometry_conj_mul_isometry_conj hV (U.1 * A) (star U.1),
    isometry_conj_mul_proj_compl hV (U.1 * A), add_zero]

private theorem QuantumMajorizes.isometry_conj {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {V : Matrix M N ℂ} (hV : Vᴴ * V = 1)
    {B C : Matrix N N ℂ} (hmaj : QuantumMajorizes B C) :
    QuantumMajorizes (V * B * Vᴴ) (V * C * Vᴴ) := by
  let Φ : Matrix N N ℂ → Matrix M M ℂ := fun X ↦ V * X * Vᴴ
  have hΦ_lin : IsLinearMap ℝ Φ :=
    { map_add := fun X Y ↦ by simp only [Φ, Matrix.mul_add, Matrix.add_mul]
      map_smul := fun c X ↦ by simp only [Φ, Matrix.mul_smul, Matrix.smul_mul] }
  have himg : Φ C ∈ convexHull ℝ (Φ '' {τ : Matrix N N ℂ | UnitarilyEquiv B τ}) := by
    rw [← hΦ_lin.image_convexHull]
    exact Set.mem_image_of_mem Φ ((quantumMajorizes_def B C).mp hmaj)
  rw [quantumMajorizes_def]
  refine convexHull_mono ?_ himg
  rintro _ ⟨τ, hτ, rfl⟩
  rw [Set.mem_ofPred_eq, unitarilyEquiv_def] at hτ ⊢
  rcases hτ with ⟨U, rfl⟩
  exact ⟨⟨isometryUnitaryLift V U.1, isometryUnitaryLift_mem_unitaryGroup hV U⟩,
    (isometryUnitaryLift_conj hV U B).symm⟩

private lemma antitone_zero_imp_zero_of_vecRank_le {N : ℕ} {a b : Fin N → ℝ}
    (ha_anti : Antitone a) (hb_anti : Antitone b) (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (hrank : vecRank a ≤ vecRank b) (i : Fin N) (hbi : b i = 0) : a i = 0 := by
  classical
  by_contra hai
  have hai_pos : 0 < a i := lt_of_le_of_ne (ha_nn i) (Ne.symm hai)
  let S_lt : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j < i
  have hb_sub : (Finset.univ.filter fun j : Fin N ↦ b j ≠ 0) ⊆ S_lt := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hj ⊢
    by_contra hnot
    exact hj (le_antisymm ((hb_anti (not_lt.mp hnot)).trans hbi.le) (hb_nn j))
  have ha_sup : insert i S_lt ⊆ Finset.univ.filter fun j : Fin N ↦ a j ≠ 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hj ⊢
    exact (hai_pos.trans_le (ha_anti (hj.elim le_of_eq le_of_lt))).ne'
  have hcard_b : vecRank b ≤ S_lt.card := by
    rw [vecRank_eq_card_filter]; exact Finset.card_le_card hb_sub
  have hcard_a : S_lt.card + 1 ≤ vecRank a := by
    rw [vecRank_eq_card_filter, ← Finset.card_insert_of_notMem (by simp [S_lt] : i ∉ S_lt)]
    exact Finset.card_le_card ha_sup
  omega

private lemma exists_perm_eigenvalues_zero_imp_zero {d : Type*} [Fintype d] [DecidableEq d]
    {ρ ρ' : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hρ' : ρ'.PosSemidef) (hrank : ρ.rank ≤ ρ'.rank) :
    ∃ π : Equiv.Perm d,
      ∀ k : d, hρ'.isHermitian.eigenvalues k = 0 → hρ.isHermitian.eigenvalues (π k) = 0 := by
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  let x : Fin (Fintype.card d) → ℝ := hρ.isHermitian.eigenvalues ∘ e
  let y : Fin (Fintype.card d) → ℝ := hρ'.isHermitian.eigenvalues ∘ e
  let π : Equiv.Perm d :=
    ((e.symm.trans (Tuple.sortDesc y).symm).trans (Tuple.sortDesc x)).trans e
  have hrank_ab : vecRank (TauCeti.decSort x) ≤ vecRank (TauCeti.decSort y) := by
    rw [TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_eq_comp_sortDesc,
      vecRank_comp_equiv, vecRank_comp_equiv]
    simpa only [x, y, vecRank_comp_equiv, ← rank_eq_vecRank_eigenvalues hρ.isHermitian,
      ← rank_eq_vecRank_eigenvalues hρ'.isHermitian] using hrank
  refine ⟨π, fun k hk ↦ ?_⟩
  let i : Fin (Fintype.card d) := (Tuple.sortDesc y).symm (e.symm k)
  have hbi : TauCeti.decSort y i = 0 := by
    rw [TauCeti.decSort_eq_comp_sortDesc]; simpa [y, i] using hk
  have hai : TauCeti.decSort x i = 0 :=
    antitone_zero_imp_zero_of_vecRank_le (TauCeti.decSort_antitone x) (TauCeti.decSort_antitone y)
      (fun j ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact hρ.eigenvalues_nonneg _)
      (fun j ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact hρ'.eigenvalues_nonneg _)
      hrank_ab i hbi
  rw [show π k = e (Tuple.sortDesc x i) by simp [π, i]]
  simpa [TauCeti.decSort_eq_comp_sortDesc, x] using hai

private lemma supportIsometry_conj_diagonal_eq_diagConjMap {d : Type*} [Fintype d] [DecidableEq d]
    {ρ' : Matrix d d ℂ} (hρ' : ρ'.PosSemidef) (v : d → ℝ)
    (hker : ∀ k : d, hρ'.isHermitian.eigenvalues k = 0 → v k = 0) :
    Matrix.supportIsometry hρ' *
        Matrix.diagonal (fun s : Matrix.SupportIdx hρ' ↦ (v s.1 : ℂ)) *
        (Matrix.supportIsometry hρ')ᴴ =
      diagConjMap hρ'.isHermitian.eigenvectorUnitary v := by
  ext a b
  rw [diagConjMap_def, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun k : d ↦ 0 < hρ'.isHermitian.eigenvalues k)]
  simp only [Matrix.mul_diagonal, Matrix.supportIsometry_apply, Matrix.conjTranspose_apply,
    Matrix.star_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  rw [Finset.sum_eq_zero fun (k : {k : d // ¬ 0 < hρ'.isHermitian.eigenvalues k}) _ ↦ by
    simp [hker k.1 (le_antisymm (not_lt.mp k.2) (hρ'.eigenvalues_nonneg k.1))], add_zero]

private lemma tensorPower_eq_piIsometry {m : Type*} (n : ℕ) (A : Matrix m m ℂ) :
    tensorPower n A = Matrix.piIsometry fun _ : Fin n ↦ A := by
  ext; simp [tensorPower_def]

private lemma exists_marginal_quantumMajorizes_of_isometry
    {d K : Type*} [Fintype d] [DecidableEq d] [Fintype K] [DecidableEq K]
    {ρ ρ_align ρ' : Matrix d d ℂ} {W : Matrix d K ℂ} {ρ_red ρ'_red : Matrix K K ℂ}
    (hW_iso : Wᴴ * W = 1) (hueq_align : UnitarilyEquiv ρ ρ_align)
    (hW_ρ_red : W * ρ_red * Wᴴ = ρ_align) (hW_ρ'_red : W * ρ'_red * Wᴴ = ρ')
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hρ'_red_pd : ρ'_red.PosDef)
    (hent : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo) :
    ∃ (n : ℕ) (ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ),
      0 < n ∧ ρ'_n.IsDensityMatrix ∧
        QuantumMajorizes (tensorPower n ρ) ρ'_n ∧
        ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ' := by
  have hρ_red_dm : ρ_red.IsDensityMatrix := by
    rw [← Matrix.isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW_iso, hW_ρ_red]
    exact hueq_align.isDensityMatrix hρ
  have hρ_red_ent : ρ_red.vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
    rw [Matrix.vonNeumannEntropyTwo_def,
      ← Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW_iso ρ_red, hW_ρ_red,
      ← Matrix.vonNeumannEntropyTwo_def, hueq_align.vonNeumannEntropyTwo_eq]
  have hρ'_red_dm : ρ'_red.IsDensityMatrix := by
    rw [← Matrix.isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW_iso, hW_ρ'_red]; exact hρ'
  have hρ'_red_ent : ρ'_red.vonNeumannEntropyTwo = ρ'.vonNeumannEntropyTwo := by
    rw [Matrix.vonNeumannEntropyTwo_def,
      ← Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW_iso ρ'_red, hW_ρ'_red,
      ← Matrix.vonNeumannEntropyTwo_def]
  obtain ⟨n, hn, hmem_red⟩ := exists_mem_marginalAverageSet_of_posDef_of_entropy_lt
    hρ_red_dm hρ'_red_dm hρ'_red_pd (by rwa [hρ_red_ent, hρ'_red_ent])
  obtain ⟨σ_red, hmaj_red, hσ_red_dm, hmarg_red⟩ :=
    (mem_marginalAverageSet_iff_exists_uniform_marginals hn ρ_red ρ'_red).mp hmem_red
  have hV_iso : (Matrix.piIsometry fun _ : Fin n ↦ W)ᴴ *
      Matrix.piIsometry (fun _ : Fin n ↦ W) = 1 :=
    Matrix.conjTranspose_mul_piIsometry_of_isometry (fun _ : Fin n ↦ W) fun _ ↦ hW_iso
  have hV_pow : Matrix.piIsometry (fun _ : Fin n ↦ W) * tensorPower n ρ_red *
      (Matrix.piIsometry fun _ : Fin n ↦ W)ᴴ = tensorPower n ρ_align := by
    rw [tensorPower_eq_piIsometry n ρ_red, tensorPower_eq_piIsometry n ρ_align,
      Matrix.piIsometry_conjTranspose, Matrix.piIsometry_mul, Matrix.piIsometry_mul]
    exact congrArg Matrix.piIsometry (funext fun _ ↦ hW_ρ_red)
  have hmaj_align : QuantumMajorizes (tensorPower n ρ_align)
      (Matrix.piIsometry (fun _ : Fin n ↦ W) * σ_red * (Matrix.piIsometry fun _ : Fin n ↦ W)ᴴ) := by
    rw [← hV_pow]; exact hmaj_red.isometry_conj hV_iso
  refine ⟨n,
    Matrix.piIsometry (fun _ : Fin n ↦ W) * σ_red * (Matrix.piIsometry fun _ : Fin n ↦ W)ᴴ,
    hn, hσ_red_dm.conj_of_conjTranspose_mul_self hV_iso,
    QuantumMajorizes.of_unitarilyEquiv_left (hueq_align.tensorPower n) hmaj_align, fun i ↦ ?_⟩
  rw [Matrix.marginal_piIsometry_conj (fun _ : Fin n ↦ W) (fun _ ↦ hW_iso) i σ_red,
    hmarg_red i, hW_ρ'_red]

/-- Sufficiency direction of multi-copy marginal quantum majorization: if `ρ, ρ' : Matrix d d ℂ`
are density matrices satisfying `ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo` and
`ρ.rank ≤ ρ'.rank`, then there exist `n > 0` and an `n`-partite density matrix `ρ'_n` such that
`QuantumMajorizes (tensorPower n ρ) ρ'_n` and every single-site marginal `Matrix.marginal i ρ'_n`
equals `ρ'`. -/
theorem exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le
    {d : Type*} [Fintype d] [DecidableEq d] {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hent : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo)
    (hrank : ρ.rank ≤ ρ'.rank) :
    ∃ (n : ℕ) (ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ),
      0 < n ∧ ρ'_n.IsDensityMatrix ∧
        QuantumMajorizes (tensorPower n ρ) ρ'_n ∧
        ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ' := by
  obtain ⟨π, hker⟩ := exists_perm_eigenvalues_zero_imp_zero hρ.posSemidef hρ'.posSemidef hrank
  exact exists_marginal_quantumMajorizes_of_isometry
    (Matrix.conjTranspose_mul_supportIsometry hρ'.posSemidef)
    (unitarilyEquiv_diagConjMap_eigenvalues_comp hρ.isHermitian
      hρ'.isHermitian.eigenvectorUnitary π)
    (supportIsometry_conj_diagonal_eq_diagConjMap hρ'.posSemidef
      (hρ.isHermitian.eigenvalues ∘ π) hker)
    (Matrix.supportIsometry_conj_supportState hρ'.posSemidef)
    hρ hρ' (Matrix.posDef_supportState hρ'.posSemidef) hent

/-- Characterization of multi-copy marginal quantum majorization (Lemma 1 `\label{lemma:main}`):
for non-unitarily-equivalent density matrices `ρ, ρ' : Matrix d d ℂ`, there exist `n > 0` and an
`n`-partite density matrix `ρ'_n` quantum-majorized by `tensorPower n ρ` whose single-site
marginals all equal `ρ'` if and only if
`ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank`. -/
theorem multiCopy_catalytic_majorization_iff
    {d : Type*} [Fintype d] [DecidableEq d] {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hnu : ¬ UnitarilyEquiv ρ ρ') :
    (∃ (n : ℕ) (ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ),
      0 < n ∧ ρ'_n.IsDensityMatrix ∧
        QuantumMajorizes (tensorPower n ρ) ρ'_n ∧
        ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ') ↔
      (ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank) :=
  ⟨fun ⟨_, _, hn, _, hmaj, hmarg⟩ ↦
    vonNeumannEntropyTwo_lt_and_rank_le_of_marginal_quantumMajorizes hn hρ hρ' hnu hmaj hmarg,
   fun ⟨hent, hrank⟩ ↦ exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le hρ hρ' hent hrank⟩

/-- Variant of `multiCopy_catalytic_majorization_iff` omitting the redundant `ρ'_n.IsDensityMatrix`
conjunct, since `QuantumMajorizes (tensorPower n ρ) ρ'_n` automatically preserves the density
matrix property when `ρ.IsDensityMatrix`. -/
theorem multiCopy_catalytic_majorization_iff'
    {d : Type*} [Fintype d] [DecidableEq d] {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hnu : ¬ UnitarilyEquiv ρ ρ') :
    (∃ (n : ℕ) (ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ),
      0 < n ∧ QuantumMajorizes (tensorPower n ρ) ρ'_n ∧
        ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ') ↔
      (ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank) := by
  rw [← multiCopy_catalytic_majorization_iff hρ hρ' hnu]
  exact ⟨fun ⟨n, ρ'_n, hn, hmaj, hmarg⟩ ↦
    ⟨n, ρ'_n, hn, hmaj.isDensityMatrix (isDensityMatrix_tensorPower hρ), hmaj, hmarg⟩,
   fun ⟨n, ρ'_n, hn, _, hmaj, hmarg⟩ ↦ ⟨n, ρ'_n, hn, hmaj, hmarg⟩⟩

end SupportCompressionAndMainTheorem

/-! ### 3. Classical multi-copy marginal majorization -/

section ClassicalMultiCopyMajorization

private lemma classicalMajorizes_re_diag_of_quantumMajorizes_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {σ : Matrix ι ι ℂ}
    (hmaj : QuantumMajorizes (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v)) σ) :
    ClassicalMajorizes v (fun i : ι ↦ RCLike.re (σ i i)) := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v)
  let R : Matrix ι ι ℂ → (ι → ℝ) := fun X i ↦ RCLike.re (X i i)
  have hR_lin : IsLinearMap ℝ R :=
    { map_add := fun X Y ↦ by ext i; simp [R]
      map_smul := fun c X ↦ by ext i; simp [R, RCLike.real_smul_eq_coe_mul] }
  have himg : R σ ∈ convexHull ℝ (R '' {τ : Matrix ι ι ℂ | UnitarilyEquiv D τ}) := by
    rw [← hR_lin.image_convexHull]
    exact Set.mem_image_of_mem R ((quantumMajorizes_def D σ).mp hmaj)
  rw [classicalMajorizes_iff_mem_convexHull_range]
  refine convexHull_min ?_ (convex_convexHull ℝ _) himg
  rintro _ ⟨τ, hτ, rfl⟩
  rw [Set.mem_ofPred_eq, unitarilyEquiv_def] at hτ; rcases hτ with ⟨U, rfl⟩
  exact mem_convexHull_perm_iff_exists_doublyStochastic.mpr
    ⟨unitaryModSqMatrix U, unitaryModSqMatrix_mem_doublyStochastic U,
      re_diag_unitary_conj_diagonal U v⟩

private lemma isDensityMatrix_diagonal_of_isProbDist {α : Type*} [Fintype α] [DecidableEq α]
    {q : α → ℝ} (hq : IsProbDist q) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ q)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun a ↦ by simp [hq.nonneg a], ?_⟩
  rw [Matrix.trace_diagonal]; simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  exact_mod_cast hq.sum_eq_one

private lemma rank_diagonal_ofReal_eq_vecRank {α : Type*} [Fintype α] [DecidableEq α]
    (q : α → ℝ) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ q)).rank = vecRank q := by
  classical
  rw [Matrix.rank_diagonal, vecRank_eq_card_filter, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

private lemma vonNeumannEntropyTwo_diagonal_ofReal_eq_shannonEntropyBase2
    {α : Type*} [Fintype α] [DecidableEq α] (q : α → ℝ) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ q)).vonNeumannEntropyTwo =
      shannonEntropyBase2 q := by
  set D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ q)
  have hD : D.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have hueq1 : UnitarilyEquiv
      (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hD.eigenvalues)) D :=
    (unitarilyEquiv_def _ _).mpr ⟨hD.eigenvectorUnitary, by
      have hspec := hD.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at hspec⟩
  have hcmaj1 : ClassicalMajorizes hD.eigenvalues q := by
    simpa [D] using classicalMajorizes_re_diag_of_quantumMajorizes_diagonal
      (QuantumMajorizes.of_unitarilyEquiv hueq1)
  have hcmaj2 : ClassicalMajorizes q hD.eigenvalues := by
    simpa using classicalMajorizes_re_diag_of_quantumMajorizes_diagonal
      (QuantumMajorizes.of_unitarilyEquiv hueq1.symm)
  rw [vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues hD,
    (classicalMajorizes_antisymm_iff.mp ⟨hcmaj2, hcmaj1⟩).shannonEntropyBase2_eq]

private lemma piMarginal_re_diag_eq_re_marginal {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (i : Fin n) (Γ : Matrix (Fin n → α) (Fin n → α) ℂ) (a : α) :
    piMarginal i (fun ω : Fin n → α ↦ RCLike.re (Γ ω ω)) a =
      RCLike.re (Matrix.marginal i Γ a a) := by
  rw [piMarginal_apply, Matrix.marginal_apply, map_sum]
  let e := (Matrix.piSplitRight i (fun _ : Fin n ↦ α)).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hite : ∀ b : α, (if e (τ, b) i = a then RCLike.re (Γ (e (τ, b)) (e (τ, b))) else 0) =
      if b = a then RCLike.re (Γ (e (τ, b)) (e (τ, b))) else 0 := fun b ↦ by
    simp [e, Matrix.piSplitRight_symm_apply_self]
  simp_rw [hite]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private lemma tensorPower_diagonal_ofReal {α : Type*} [DecidableEq α] (n : ℕ) (p : α → ℝ) :
    tensorPower n (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)) =
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ piVec (n := n) p) := by
  ext ω₁ ω₂; rw [tensorPower_def, Matrix.piKronecker_apply]
  by_cases h : ω₁ = ω₂
  · subst h; simp [piVec_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- Sufficiency direction of classical multi-copy marginal majorization: if `p, p' : α → ℝ` are
probability distributions with `shannonEntropyBase2 p < shannonEntropyBase2 p'` and
`vecRank p ≤ vecRank p'`, then there exist `n > 0` and an `n`-partite probability distribution
`P' : (Fin n → α) → ℝ` majorized by `piVec (n := n) p` whose single-site marginals all equal
`p'`. -/
theorem exists_piMarginal_classicalMajorizes_of_entropy_lt_and_vecRank_le
    {α : Type*} [Fintype α] [DecidableEq α] {p p' : α → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p')
    (hent : shannonEntropyBase2 p < shannonEntropyBase2 p')
    (hrank : vecRank p ≤ vecRank p') :
    ∃ (n : ℕ) (P' : (Fin n → α) → ℝ),
      0 < n ∧ IsProbDist P' ∧
        ClassicalMajorizes (piVec (n := n) p) P' ∧
        ∀ i : Fin n, piMarginal i P' = p' := by
  set ρ : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)
  set ρ' : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p')
  have hent_q : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo := by
    rwa [vonNeumannEntropyTwo_diagonal_ofReal_eq_shannonEntropyBase2 p,
      vonNeumannEntropyTwo_diagonal_ofReal_eq_shannonEntropyBase2 p']
  have hrank_q : ρ.rank ≤ ρ'.rank := by
    rwa [rank_diagonal_ofReal_eq_vecRank p, rank_diagonal_ofReal_eq_vecRank p']
  obtain ⟨n, ρ'_n, hn, _, hmaj_q, hmarg_q⟩ :=
    exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le
      (isDensityMatrix_diagonal_of_isProbDist hp) (isDensityMatrix_diagonal_of_isProbDist hp')
      hent_q hrank_q
  rw [tensorPower_diagonal_ofReal n p] at hmaj_q
  have hmaj_c := classicalMajorizes_re_diag_of_quantumMajorizes_diagonal hmaj_q
  refine ⟨n, fun ω ↦ RCLike.re (ρ'_n ω ω), hn, hmaj_c.isProbDist (isProbDist_piVec hp), hmaj_c,
    fun i ↦ ?_⟩
  ext a; rw [piMarginal_re_diag_eq_re_marginal i ρ'_n a, hmarg_q i]; simp

/-- Characterization of classical multi-copy marginal majorization: for non-permutation-equivalent
probability distributions `p, p' : α → ℝ`, there exist `n > 0` and an `n`-partite probability
distribution `P'` majorized by `piVec (n := n) p` whose one-body marginals all equal `p'` if and
only if `shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p'`. -/
theorem classical_multiCopy_majorization_iff
    {α : Type*} [Fintype α] [DecidableEq α] {p p' : α → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hnp : ¬ PermEquivVec p p') :
    (∃ (n : ℕ) (P' : (Fin n → α) → ℝ),
      0 < n ∧ IsProbDist P' ∧
        ClassicalMajorizes (piVec (n := n) p) P' ∧
        ∀ i : Fin n, piMarginal i P' = p') ↔
      (shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p') :=
  ⟨fun ⟨_, _, hn, _, hmaj, hmarg⟩ ↦
    shannonEntropyBase2_lt_and_vecRank_le_of_piMarginal_majorizes hn hp hp' hnp hmaj hmarg,
   fun ⟨hent, hrank⟩ ↦
    exists_piMarginal_classicalMajorizes_of_entropy_lt_and_vecRank_le hp hp' hent hrank⟩

end ClassicalMultiCopyMajorization

end Papers.arxiv_2205_08915

end
