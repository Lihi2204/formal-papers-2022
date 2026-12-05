/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03757.HMatrixRelaxation

/-!
# Relaxed Randomized Gauss–Seidel for H-Matrices

Formalization of relaxed randomized Gauss–Seidel convergence for irreducible and general H-matrices
with `ω ∈ (0, 2 / (1 + ρ(|H|)))` from Section 4 (`lines 1005–1043`) of Andreas Frommer and
Daniel B. Szyld, *On the Convergence of Randomized and Greedy Relaxation Schemes for Solving
Nonsingular Linear Systems of Equations* (`arXiv:2209.03757`), together with a non-diagonally-
dominant `Fin 2` witness.

## Main declarations

* `Papers.arxiv_2209_03757.isIrreducible_entrywiseAbs_iff_jacobiIter`: equivalence of
  irreducibility of `A.entrywiseAbs` and `A.jacobiIter.entrywiseAbs`.
* `Papers.arxiv_2209_03757.precondResidual_relaxedJacobi_eq`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_precondResidual_relaxedJacobi_eq`,
  `Papers.arxiv_2209_03757.relaxedJacobi_rho_nonneg_and_lt_one`: relaxed Jacobi residual and
  parameter identities.
* `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible`,
  `exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_of_isIrreducible`:
  left-Perron weighted relaxed randomized Gauss–Seidel convergence for irreducible H-matrices,
  exhibiting both the left Perron vector `u` of `|A.jacobiIter|` and `w_i = u_i / ‖A i i‖`.
* `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_lt`,
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_lt`:
  `ε`-subcritical relaxed randomized Gauss–Seidel convergence for general H-matrices.
* `Papers.arxiv_2209_03757.erratum_relaxed_rGS_conv_th_counterexample`: counterexample for
  the sign and open-interval discrepancies in the relaxed randomized Gauss–Seidel theorem.
* `Papers.arxiv_2209_03757.exists_hMatrixRelaxation_nonDiagDom_fin_two_witness`: non-degenerate
  non-diagonally-dominant `Fin 2` H-matrix witness.

## Source correspondence

Section 4 (`lines 1005–1043`) of `randomized_greedy_rev.tex`
(`arXiv:2209.03757`):
* `\ref{relaxed_rGS_conv_th}`(i):
  `Papers.arxiv_2209_03757.isIrreducible_entrywiseAbs_iff_jacobiIter`,
  `Papers.arxiv_2209_03757.relaxedJacobi_rho_nonneg_and_lt_one`,
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible`,
  `exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_of_isIrreducible`.
* `\ref{relaxed_rGS_conv_th}`(ii):
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_lt`,
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_lt`.

## Formalization notes

* **Discrepancy in `\ref{relaxed_rGS_conv_th}` (`randomized_greedy_rev.tex:1005–1043`,
  `arXiv:2209.03757`)**: `ρω = ω ρ + |1 - ω|` lies in `[0, 1)` rather than `(0, 1)` (since
  `ρω = 0` for `A = 1`, `ω = 1`), and part (ii) prints `1 - ρω + ε` instead of `1 - ρω - ε`
  (failing at `A = 1`, `ω = 1`, `ε = 1 / 2`); verified in
  `Papers.arxiv_2209_03757.erratum_relaxed_rGS_conv_th_counterexample` and repaired in
  `Papers.arxiv_2209_03757.relaxedJacobi_rho_nonneg_and_lt_one` and
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_lt`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal Topology

/-! ### 5. Relaxed randomized Gauss–Seidel for H-matrices (`lines 1005–1043`) -/

section RelaxedRGS

/-- On a nontrivial finite index type, if every diagonal entry of `A` is nonzero, then
`A.entrywiseAbs` is irreducible if and only if `A.jacobiIter.entrywiseAbs` is irreducible. -/
theorem isIrreducible_entrywiseAbs_iff_jacobiIter
    {ι K : Type*} [Finite ι] [DecidableEq ι] [Nontrivial ι] [NormedDivisionRing K]
    {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) :
    A.entrywiseAbs.IsIrreducible ↔ A.jacobiIter.entrywiseAbs.IsIrreducible := by
  let _ := Fintype.ofFinite ι
  rw [isIrreducible_iff_isBlockIrreducible A.entrywiseAbs_isEntrywiseNonneg,
    isIrreducible_iff_isBlockIrreducible A.jacobiIter.entrywiseAbs_isEntrywiseNonneg,
    isBlockIrreducible_iff, isBlockIrreducible_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  simp only [isBlockReducible_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  rw [entrywiseAbs_apply, entrywiseAbs_jacobiIter_apply_ne A hij, div_eq_zero_iff,
    or_iff_left (norm_ne_zero_iff.mpr (hd i))]

/-- Preconditioned residual identity for relaxed Jacobi splitting:
`precondResidual (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) x =`
`ω • precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x`. -/
theorem precondResidual_relaxedJacobi_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (ω : K) (b x : ι → K) :
    precondResidual (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) x =
      ω • precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x := by
  have h1H : 1 - relaxedJacobiIter A ω = ω • (1 - A.jacobiIter) := by
    rw [relaxedJacobiIter_def, sub_add_eq_sub_sub, sub_smul, one_smul, sub_sub_cancel, ← smul_sub]
  rw [precondResidual_def, precondResidual_def, h1H, smul_mulVec, smul_sub]

/-- Weighted `ℓ¹` norm identity for the relaxed Jacobi preconditioned residual when `0 ≤ ω` and
`∀ i, A i i ≠ 0`: `‖r̂_ω(x)‖_{1,u} = ω * ‖r(x)‖_{1,w}` with `w i = u i / ‖A i i‖`. -/
theorem weightedL1VecNorm_precondResidual_relaxedJacobi_eq
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hd : ∀ i, A i i ≠ 0) {ω : ℝ} (hω : 0 ≤ ω) (u : ι → ℝ)
    (b x : ι → 𝕜) :
    weightedL1VecNorm u
        (precondResidual (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) x) =
      ω * weightedL1VecNorm (fun i ↦ u i / ‖A i i‖) (vecResidual A b x) := by
  rw [precondResidual_relaxedJacobi_eq, weightedL1VecNorm_smul, RCLike.norm_of_nonneg hω,
    weightedL1VecNorm_precondResidual_jacobi_eq hd]

/-- For an H-matrix `A` with `ρ = perronRoot A.jacobiIter.entrywiseAbs` and
`0 < ω < 2 / (1 + ρ)`, the parameter `ρω = ω * ρ + |1 - ω|` satisfies `0 ≤ ρω < 1`. -/
theorem relaxedJacobi_rho_nonneg_and_lt_one
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedDivisionRing K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot A.jacobiIter.entrywiseAbs))) :
    let ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
    let ρω : ℝ := ω * ρ + |1 - ω|
    0 ≤ ρω ∧ ρω < 1 := by
  intro ρ ρω
  have hρ_lt : ρ < 1 := hA.perronRoot_entrywiseAbs_jacobiIter_lt_one
  have h1ρ : 0 < 1 + ρ := by linarith [perronRoot_nonneg A.jacobiIter.entrywiseAbs]
  refine ⟨add_nonneg (mul_nonneg hω.1.le (perronRoot_nonneg _)) (abs_nonneg _), ?_⟩
  rcases le_or_gt ω 1 with hle | hlt
  · rw [show ρω = ω * ρ + |1 - ω| from rfl, abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith [hω.1]
  · rw [show ρω = ω * ρ + |1 - ω| from rfl, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    linarith [(lt_div_iff₀ h1ρ).mp hω.2]

private lemma relaxedJacobi_randRelaxIter_vecResidual_of_colSum_le_aux
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {A : Matrix ι ι 𝕜} (hA : A.IsHMatrix)
    {ω q : ℝ} (hω₀ : 0 < ω) (hq : q < 1) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hcol : ∀ j, weightedL1ColSum u (relaxedJacobiIter A (ω : 𝕜)) j ≤ q)
    (hop : weightedL1OpNorm u (relaxedJacobiIter A (ω : 𝕜)) < 1)
    (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) (k : ℕ) :
    let w : ι → ℝ := fun i ↦ u i / ‖A i i‖
    let αω := (1 - q) * Finset.univ.inf' Finset.univ_nonempty p
    let Hω := relaxedJacobiIter A (ω : 𝕜)
    let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    ∫ s, weightedL1VecNorm w (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s)) ∂P ≤
      (1 - αω) ^ k * weightedL1VecNorm w (vecResidual A b x₀) := by
  intro w αω Hω cω
  let αH := Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ p j / (1 - weightedL1ColSum u (relaxedJacobiIter A (ω : 𝕜)) j)⁻¹)
  have hα_le : αω ≤ αH := Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
    rw [div_inv_eq_mul, mul_comm (p j)]
    exact (mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ j))
      (sub_nonneg.mpr hq.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (hcol j) 1) (hp0 j))
  have htrans := (integral_randRelaxIter_weightedL1_le hu hop cω x₀ hp0 hp1 hξ hIndep hLaw k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr <|
      (weightedL1RandAlpha_le_opt hop hp1).trans
        (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun i ↦ (hu i).le) hop))
      (sub_le_sub_left hα_le 1) k) (weightedL1VecNorm_nonneg (fun i ↦ (hu i).le) _))
  dsimp only [Hω, cω] at htrans
  simp_rw [weightedL1VecNorm_precondResidual_relaxedJacobi_eq hA.diag_ne_zero hω₀.le u b,
    integral_const_mul] at htrans
  exact le_of_mul_le_mul_left
    (by simpa only [mul_assoc, mul_left_comm ((1 - αω) ^ k) ω] using htrans) hω₀

private lemma weightedL1ColSum_relaxedJacobi_real {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] (A : Matrix ι ι 𝕜) {ω : ℝ} (hω : 0 ≤ ω) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (j : ι) :
    weightedL1ColSum u (relaxedJacobiIter A (ω : 𝕜)) j =
      ω * weightedL1ColSum u A.jacobiIter j + |1 - ω| := by
  have hnorm1 : ‖(1 : 𝕜) - (ω : 𝕜)‖ = |1 - ω| := by
    rw [show (1 : 𝕜) - (ω : 𝕜) = ((1 - ω : ℝ) : 𝕜) by push_cast; rfl, RCLike.norm_ofReal]
  rw [relaxedJacobiIter_def, weightedL1ColSum_relaxedJacobi_eq A (ω : 𝕜) hu j, hnorm1,
    RCLike.norm_of_nonneg hω, add_comm]

private lemma relaxedJacobi_rate_helpers
    {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    (∀ {p : ι → ℝ}, (∀ i, 0 < p i) → 0 < c * Finset.univ.inf' Finset.univ_nonempty p) ∧
    (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
      c * Finset.univ.inf' Finset.univ_nonempty p ≤ c / Fintype.card ι) ∧
    (let pUnif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
     (∀ i, 0 < pUnif i) ∧ ∑ i, pUnif i = 1 ∧
       c * Finset.univ.inf' Finset.univ_nonempty pUnif = c / Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun hp ↦ mul_pos hc ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp i),
    fun {p} hp1 ↦ ?_, fun _ ↦ inv_pos.mpr hcard, by simp [hcard.ne'], ?_⟩
  · have hle : (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty p ≤ 1 :=
      (by simp : (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty p =
        ∑ _j : ι, Finset.univ.inf' Finset.univ_nonempty p).trans_le
        ((Finset.sum_le_sum fun j _ ↦ Finset.inf'_le p (Finset.mem_univ j)).trans_eq hp1)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by rw [← one_div, le_div_iff₀ hcard, mul_comm]; exact hle) hc.le
  · obtain ⟨j₀⟩ := ‹Nonempty ι›
    rw [le_antisymm (Finset.inf'_le _ (Finset.mem_univ j₀))
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl), div_eq_mul_inv]

/-- **Relaxed randomized Gauss–Seidel convergence for irreducible H-matrices**: for `A` an
irreducible-modulus H-matrix over `RCLike 𝕜` and `ω ∈ (0, 2 / (1 + ρ(|H|)))`, there exist a
positive left Perron eigenvector `u` of `|A.jacobiIter|` and `w` with `w i = u i / ‖A i i‖` such
that `𝔼[‖r^k‖_{1,w}] ≤ (1 - αω)^k ‖r^0‖_{1,w}` with `αω = (1 - ρω) min_j p_j`, maximized at
uniform sampling `p_i = 1 / card ι`. -/
theorem exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHMatrix) (hIrr : A.entrywiseAbs.IsIrreducible)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot A.jacobiIter.entrywiseAbs))) :
    let ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
    let ρω : ℝ := ω * ρ + |1 - ω|
    0 ≤ ρω ∧ ρω < 1 ∧
    ∃ u w : ι → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* A.jacobiIter.entrywiseAbs = ρ • u ∧
      (∀ i, w i = u i / ‖A i i‖) ∧ (∀ i, 0 < w i) ∧
      (∀ (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
        [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ι},
        (∀ n, Measurable (ξ n)) → iIndepFun ξ P →
        (∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) → ∀ (k : ℕ),
        let αω := (1 - ρω) * Finset.univ.inf' Finset.univ_nonempty p
        let Hω := relaxedJacobiIter A (ω : 𝕜)
        let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
        ∫ s, weightedL1VecNorm w (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s)) ∂P ≤
          (1 - αω) ^ k * weightedL1VecNorm w (vecResidual A b x₀)) ∧
      (∀ (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let αω := (1 - ρω) * Finset.univ.inf' Finset.univ_nonempty p
        let Hω := relaxedJacobiIter A (ω : 𝕜)
        let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
        let ξ : ℕ → (ℕ → ι) → ι := fun n s ↦ s n
        ∫ s, weightedL1VecNorm w (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - αω) ^ k * weightedL1VecNorm w (vecResidual A b x₀)) ∧
      (∀ {p : ι → ℝ}, (∀ i, 0 < p i) →
        0 < (1 - ρω) * Finset.univ.inf' Finset.univ_nonempty p) ∧
      (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
        (1 - ρω) * Finset.univ.inf' Finset.univ_nonempty p ≤ (1 - ρω) / Fintype.card ι) ∧
      (let pUnif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
       (∀ i, 0 < pUnif i) ∧ ∑ i, pUnif i = 1 ∧
         (1 - ρω) * Finset.univ.inf' Finset.univ_nonempty pUnif = (1 - ρω) / Fintype.card ι) := by
  intro ρ ρω
  obtain ⟨hρω_nn, hρω_lt⟩ := relaxedJacobi_rho_nonneg_and_lt_one hA hω
  have hu_ex : ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* A.jacobiIter.entrywiseAbs = ρ • u ∧
      ∀ j, weightedL1ColSum u (relaxedJacobiIter A (ω : 𝕜)) j = ρω := by
    rcases subsingleton_or_nontrivial ι with _ | _
    · have hjac0 : A.jacobiIter = 0 := by
        ext i j; rw [Subsingleton.elim i j, jacobiIter_apply_self, Matrix.zero_apply]
      have hρ0 : ρ = 0 := le_antisymm (by
        dsimp only [ρ]; rw [hjac0, entrywiseAbs_zero]
        exact (perronRoot_le_weightedL1OpNorm (fun _ ↦ zero_lt_one) 0).trans_eq
          (weightedL1OpNorm_zero _)) (perronRoot_nonneg _)
      exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
          rw [hjac0, entrywiseAbs_zero, vecMul_zero, hρ0, zero_smul], fun j ↦ by
        rw [weightedL1ColSum_relaxedJacobi_real A hω.1.le (fun _ ↦ zero_lt_one) j,
          hjac0, weightedL1ColSum_zero, mul_zero, zero_add]
        dsimp only [ρω]; rw [hρ0, mul_zero, zero_add]⟩
    · obtain ⟨u, hu, hu_eig⟩ := exists_pos_vecMul_eq_perronRoot_of_isIrreducible
        ((isIrreducible_entrywiseAbs_iff_jacobiIter hA.diag_ne_zero).mp hIrr)
      have hcol_jac : ∀ j, weightedL1ColSum u A.jacobiIter j = ρ := fun j ↦ by
        have hj : (u ᵥ* A.jacobiIter.entrywiseAbs) j = ρ * u j := by
          simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hu_eig j
        rw [vecMul_entrywiseAbs_eq_mul_weightedL1ColSum (hu j).ne'] at hj
        exact mul_left_cancel₀ (hu j).ne' (hj.trans (mul_comm ρ (u j)))
      exact ⟨u, hu, hu_eig, fun j ↦ by
        rw [weightedL1ColSum_relaxedJacobi_real A hω.1.le hu j, hcol_jac j]⟩
  obtain ⟨u, hu, hu_eig, hcol⟩ := hu_ex
  have hop : weightedL1OpNorm u (relaxedJacobiIter A (ω : 𝕜)) < 1 :=
    (weightedL1OpNorm_lt_iff u _).mpr ⟨zero_lt_one, fun j ↦ (hcol j).symm ▸ hρω_lt⟩
  obtain ⟨hpos_r, hle_r, hunif_r⟩ := relaxedJacobi_rate_helpers (ι := ι) (sub_pos.mpr hρω_lt)
  exact ⟨hρω_nn, hρω_lt, u, fun i ↦ u i / ‖A i i‖, hu, hu_eig, fun _ ↦ rfl,
    fun i ↦ div_pos (hu i) (hA.norm_diag_pos i),
    fun b x₀ p hp0 hp1 _ P ξ hξ hIndep hLaw k ↦
      relaxedJacobi_randRelaxIter_vecResidual_of_colSum_le_aux hA hω.1 hρω_lt hu
        (fun j ↦ (hcol j).le) hop b x₀ hp0 hp1 hξ hIndep hLaw k,
    fun b x₀ p hp0 hp1 k ↦
      relaxedJacobi_randRelaxIter_vecResidual_of_colSum_le_aux hA hω.1 hρω_lt hu
        (fun j ↦ (hcol j).le) hop b x₀ hp0 hp1 measurable_pi_apply
        (iIndepFun_randChoiceMeasure p hp0 hp1) (map_eval_randChoiceMeasure p hp0 hp1) k,
    hpos_r, hle_r, hunif_r⟩

/-- Canonical `randChoiceMeasure` specialization of
`exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible`. -/
theorem exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_of_isIrreducible
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHMatrix) (hIrr : A.entrywiseAbs.IsIrreducible)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot A.jacobiIter.entrywiseAbs))) :
    let ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
    let ρω : ℝ := ω * ρ + |1 - ω|
    0 ≤ ρω ∧ ρω < 1 ∧
    ∃ u w : ι → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* A.jacobiIter.entrywiseAbs = ρ • u ∧
      (∀ i, w i = u i / ‖A i i‖) ∧ (∀ i, 0 < w i) ∧
      (∀ (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let αω := (1 - ρω) * Finset.univ.inf' Finset.univ_nonempty p
        let Hω := relaxedJacobiIter A (ω : 𝕜)
        let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
        let ξ : ℕ → (ℕ → ι) → ι := fun n s ↦ s n
        ∫ s, weightedL1VecNorm w (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - αω) ^ k * weightedL1VecNorm w (vecResidual A b x₀)) :=
  let ⟨hnn, hlt, u, w, hu, hu_eig, hw_eq, hw, _, hcanon, _, _, _⟩ :=
    exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible (Ω := ℕ → ι) hA hIrr hω
  ⟨hnn, hlt, u, w, hu, hu_eig, hw_eq, hw, hcanon⟩

/-- **Relaxed randomized Gauss–Seidel convergence for general H-matrices**: for any H-matrix `A`
over `RCLike 𝕜`, `ω ∈ (0, 2 / (1 + ρ(|H|)))`, and `ε > 0` with `ρω + ε < 1`, there exists
`wε > 0` such that `𝔼[‖r^k‖_{1,wε}] ≤ (1 - αωε)^k ‖r^0‖_{1,wε}` with
`αωε = (1 - ρω - ε) min_j p_j`, maximized at uniform sampling `p_i = 1 / card ι`. -/
theorem exists_pos_weightedL1_relaxedJacobi_randRelax_lt
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHMatrix)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot A.jacobiIter.entrywiseAbs)))
    {ε : ℝ} (hε : 0 < ε)
    (hρε : ω * perronRoot A.jacobiIter.entrywiseAbs + |1 - ω| + ε < 1) :
    let ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
    let ρω : ℝ := ω * ρ + |1 - ω|
    ∃ wε : ι → ℝ, (∀ i, 0 < wε i) ∧
      (∀ (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
        [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ι},
        (∀ n, Measurable (ξ n)) → iIndepFun ξ P →
        (∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) → ∀ (k : ℕ),
        let αωε := (1 - ρω - ε) * Finset.univ.inf' Finset.univ_nonempty p
        let Hω := relaxedJacobiIter A (ω : 𝕜)
        let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
        ∫ s, weightedL1VecNorm wε (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s)) ∂P ≤
          (1 - αωε) ^ k * weightedL1VecNorm wε (vecResidual A b x₀)) ∧
      (∀ (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let αωε := (1 - ρω - ε) * Finset.univ.inf' Finset.univ_nonempty p
        let Hω := relaxedJacobiIter A (ω : 𝕜)
        let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
        let ξ : ℕ → (ℕ → ι) → ι := fun n s ↦ s n
        ∫ s, weightedL1VecNorm wε (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - αωε) ^ k * weightedL1VecNorm wε (vecResidual A b x₀)) ∧
      (∀ {p : ι → ℝ}, (∀ i, 0 < p i) →
        0 < (1 - ρω - ε) * Finset.univ.inf' Finset.univ_nonempty p) ∧
      (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
        (1 - ρω - ε) * Finset.univ.inf' Finset.univ_nonempty p ≤
          (1 - ρω - ε) / Fintype.card ι) ∧
      (let pUnif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
       (∀ i, 0 < pUnif i) ∧ ∑ i, pUnif i = 1 ∧
         (1 - ρω - ε) * Finset.univ.inf' Finset.univ_nonempty pUnif =
           (1 - ρω - ε) / Fintype.card ι) := by
  intro ρ ρω
  obtain ⟨uε, huε, hcol_jac, _⟩ := exists_pos_weightedL1OpNorm_lt A.jacobiIter
    (lt_add_of_pos_right ρ (div_pos hε hω.1))
  have hcol : ∀ j, weightedL1ColSum uε (relaxedJacobiIter A (ω : 𝕜)) j < ρω + ε := fun j ↦ by
    rw [weightedL1ColSum_relaxedJacobi_real A hω.1.le huε j]
    have hmul := mul_lt_mul_of_pos_left (hcol_jac j) hω.1
    have hωε : ω * (ρ + ε / ω) = ω * ρ + ε := by field_simp [hω.1.ne']
    linarith [hmul, hωε]
  have hop : weightedL1OpNorm uε (relaxedJacobiIter A (ω : 𝕜)) < 1 :=
    (weightedL1OpNorm_lt_iff uε _).mpr ⟨zero_lt_one, fun j ↦ (hcol j).trans hρε⟩
  have hsub_eq : 1 - (ρω + ε) = 1 - ρω - ε := by dsimp only [ρω]; ring
  obtain ⟨hpos_r, hle_r, hunif_r⟩ := relaxedJacobi_rate_helpers (ι := ι) (sub_pos.mpr hρε)
  exact ⟨fun i ↦ uε i / ‖A i i‖, fun i ↦ div_pos (huε i) (hA.norm_diag_pos i),
    fun b x₀ p hp0 hp1 _ P ξ hξ hIndep hLaw k ↦ hsub_eq ▸
      relaxedJacobi_randRelaxIter_vecResidual_of_colSum_le_aux hA hω.1 hρε huε
        (fun j ↦ (hcol j).le) hop b x₀ hp0 hp1 hξ hIndep hLaw k,
    fun b x₀ p hp0 hp1 k ↦ hsub_eq ▸
      relaxedJacobi_randRelaxIter_vecResidual_of_colSum_le_aux hA hω.1 hρε huε
        (fun j ↦ (hcol j).le) hop b x₀ hp0 hp1 measurable_pi_apply
        (iIndepFun_randChoiceMeasure p hp0 hp1) (map_eval_randChoiceMeasure p hp0 hp1) k,
    hsub_eq ▸ hpos_r, hsub_eq ▸ hle_r, hsub_eq ▸ hunif_r⟩

/-- Canonical `randChoiceMeasure` specialization of
`exists_pos_weightedL1_relaxedJacobi_randRelax_lt`. -/
theorem exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_lt
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHMatrix)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + perronRoot A.jacobiIter.entrywiseAbs)))
    {ε : ℝ} (hε : 0 < ε)
    (hρε : ω * perronRoot A.jacobiIter.entrywiseAbs + |1 - ω| + ε < 1) :
    let ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
    let ρω : ℝ := ω * ρ + |1 - ω|
    ∃ wε : ι → ℝ, (∀ i, 0 < wε i) ∧
      (∀ (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let αωε := (1 - ρω - ε) * Finset.univ.inf' Finset.univ_nonempty p
        let Hω := relaxedJacobiIter A (ω : 𝕜)
        let cω := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
        let ξ : ℕ → (ℕ → ι) → ι := fun n s ↦ s n
        ∫ s, weightedL1VecNorm wε (vecResidual A b (randRelaxIter Hω cω ξ x₀ k s))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - αωε) ^ k * weightedL1VecNorm wε (vecResidual A b x₀)) :=
  let ⟨wε, hwε, _, hcanon, _, _, _⟩ :=
    exists_pos_weightedL1_relaxedJacobi_randRelax_lt (Ω := ℕ → ι) hA hω hε hρε
  ⟨wε, hwε, hcanon⟩

/-- Counterexample for the sign and interval discrepancies in the relaxed randomized Gauss–Seidel
theorem (`A = 1`, `ω = 1`, `ρ_ω = 0 ∉ (0, 1)`, `ε = 1 / 2`): no positive weight vector `wε`
satisfies the one-step bound with rate `(1 - ρ_ω + ε) / 2`. -/
theorem erratum_relaxed_rGS_conv_th_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ω : ℝ := 1
    let ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
    let ρω : ℝ := ω * ρ + |1 - ω|
    let ε : ℝ := 1 / 2
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![0, 0]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    A.IsHMatrix ∧ ρ = 0 ∧ ω ∈ Set.Ioo (0 : ℝ) (2 / (1 + ρ)) ∧ ρω = 0 ∧
      ρω ∉ Set.Ioo (0 : ℝ) 1 ∧ ρω + ε < 1 ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      ∀ (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (wε : Fin 2 → ℝ), (∀ i, 0 < wε i) →
        (1 - (1 - ρω + ε) / 2) ^ 1 * weightedL1VecNorm wε (vecResidual A b x₀) <
          ∫ s, weightedL1VecNorm wε
            (vecResidual A b (randRelaxIter (relaxedJacobiIter A ω)
              (ω • (A.diagPart⁻¹ *ᵥ b)) (fun n t ↦ t n) x₀ 1 s))
            ∂(randChoiceMeasure p hp0 hp1) := by
  intro A ω ρ ρω ε p b x₀
  have hjac : A.jacobiIter = 0 := by ext i j; by_cases hij : i = j <;> simp [A, hij]
  have hρ : ρ = 0 := le_antisymm (by
    dsimp only [ρ]; rw [hjac, entrywiseAbs_zero]
    exact (perronRoot_le_weightedL1OpNorm (fun _ ↦ zero_lt_one) 0).trans_eq
      (weightedL1OpNorm_zero _)) (perronRoot_nonneg _)
  have hρω : ρω = 0 := by dsimp only [ρω]; rw [hρ]; norm_num [ω]
  refine ⟨isHMatrix_one, hρ, by rw [hρ]; norm_num [ω], hρω, by rw [hρω]; simp,
    by rw [hρω]; norm_num [ε], fun i ↦ by fin_cases i <;> norm_num [p],
    by simp [Fin.sum_univ_two, p]; norm_num, fun hp0 hp1 wε hwε ↦ ?_⟩
  have hHω : relaxedJacobiIter A ω = 0 := by rw [show ω = 1 from rfl, relaxedJacobiIter_one, hjac]
  have hcω : ω • (A.diagPart⁻¹ *ᵥ b) = 0 := by
    rw [show b = 0 from funext fun i ↦ by fin_cases i <;> rfl, mulVec_zero, smul_zero]
  have hstep1 : relaxStep (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) 1 x₀ = ![1, 0] := by
    rw [hHω, hcω]; ext i; fin_cases i <;> simp [relaxStep_apply_self, relaxStep_apply_ne, x₀]
  have hnorm0 : weightedL1VecNorm wε (vecResidual A b x₀) = wε 0 := by
    rw [show vecResidual A b x₀ = ![-1, 0] from funext fun i ↦ by fin_cases i <;> simp [A, b, x₀],
      weightedL1VecNorm_def, Fin.sum_univ_two]; simp
  rw [integral_randRelaxIter_one_randChoiceMeasure _ _ _ hp0 hp1
    (fun y ↦ weightedL1VecNorm wε (vecResidual A b y)), Fin.sum_univ_two,
    show weightedL1VecNorm wε (vecResidual A b
      (relaxStep (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) 0 x₀)) = 0 from by
        rw [hHω, hcω, show relaxStep (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 x₀ = ![0, 0] by
          ext i; fin_cases i <;> simp [relaxStep_apply_self, relaxStep_apply_ne, x₀],
          weightedL1VecNorm_def, Fin.sum_univ_two]; simp [A, b],
    hstep1, hnorm0, hρω]
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hwε 0]

end RelaxedRGS

/-! ### 6. Non-degenerate intended-domain witness -/

section NonDiagDomWitness

/-- Non-degenerate non-diagonally-dominant `Fin 2` H-matrix witness (`A = ![![2, 3], ![-1, 2]]`):
verifies `A.IsHMatrix`, `A ≠ 1`, failure of both row and column diagonal dominance, irreducibility
of `A.entrywiseAbs` and `A.jacobiIter.entrywiseAbs`, joint inhabitation of the hypotheses for
the `‖·‖_{1,w}` and `‖·‖_{1,u}` theorems, and `0 < perronRoot |H| < 1`. -/
theorem exists_hMatrixRelaxation_nonDiagDom_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![-1, 2]]
    let u : Fin 2 → ℝ := (fun _ ↦ 1) ᵥ* A.comparisonMatrix⁻¹
    let w : Fin 2 → ℝ := fun i ↦ u i / ‖A i i‖
    A.IsHMatrix ∧ A ≠ 1 ∧ ¬ A.IsRowDiagDominant ∧ ¬ A.IsColDiagDominant ∧
      A.entrywiseAbs.IsIrreducible ∧ A.jacobiIter.entrywiseAbs.IsIrreducible ∧
      (∀ i, 0 < u i) ∧ (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
      (∀ i, 0 < w i) ∧ (∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) ∧
      0 < perronRoot A.jacobiIter.entrywiseAbs ∧
      perronRoot A.jacobiIter.entrywiseAbs < 1 := by
  intro A u w
  have hA : A.IsHMatrix := by rw [isHMatrix_finTwo_iff]; norm_num [A]
  have hIrr : A.entrywiseAbs.IsIrreducible :=
    (isIrreducible_iff_exists_pow_pos A.entrywiseAbs_isEntrywiseNonneg).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> exact ⟨1, by norm_num, by simp [A]⟩
  have hIrr_jac : A.jacobiIter.entrywiseAbs.IsIrreducible :=
    (isIrreducible_entrywiseAbs_iff_jacobiIter hA.diag_ne_zero).mp hIrr
  have hu_eq : u = ![3, 5] := by
    have hinv : A.comparisonMatrix⁻¹ = Matrix.of ![![2, 3], ![1, 2]] :=
      Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
          comparisonMatrix_apply_self, comparisonMatrix_apply_ne, A] <;> norm_num
    dsimp only [u]; rw [hinv]
    ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hw_eq : w = ![3 / 2, 5 / 2] := by ext i; fin_cases i <;> simp [w, hu_eq, A]
  exact ⟨hA, fun h ↦ by have := congr_fun (congr_fun h 0) 1; simp [A] at this,
    fun h ↦ by have h0 := h 0; rw [offDiagRowSum_def, show (Finset.univ.erase (0 : Fin 2) :
      Finset (Fin 2)) = {1} by decide, Finset.sum_singleton] at h0; norm_num [A] at h0,
    fun h ↦ by have h1 := h 1; rw [offDiagColSum_def, show (Finset.univ.erase (1 : Fin 2) :
      Finset (Fin 2)) = {0} by decide, Finset.sum_singleton] at h1; norm_num [A] at h1,
    hIrr, hIrr_jac, fun i ↦ by rw [hu_eq]; fin_cases i <;> norm_num,
    fun j ↦ by rw [hA.vecMul_one_comparisonMatrix_inv_pos.2]; exact zero_lt_one,
    fun i ↦ by rw [hw_eq]; fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hw_eq, A] <;> norm_num,
    perronRoot_pos_of_isIrreducible hIrr_jac, hA.perronRoot_entrywiseAbs_jacobiIter_lt_one⟩

end NonDiagDomWitness

end Papers.arxiv_2209_03757
