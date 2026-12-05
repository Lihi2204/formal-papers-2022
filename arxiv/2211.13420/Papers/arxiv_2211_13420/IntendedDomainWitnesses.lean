module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13420.ClassicalGaussianAdaptation
public import Papers.arxiv_2211_13420.ReducedAdaptationAndStopping
public import Papers.arxiv_2211_13420.AcceleratedAdaptation
public import Papers.arxiv_2211_13420.IsoprobabilisticAndConvergence
public import Papers.arxiv_2211_13420.BenchmarkModels
public import Papers.arxiv_2211_13420.PpaObjectiveAndTaylor
public import Papers.arxiv_2211_13420.PpaGaussNewtonAndGramSchmidt

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

End-to-end joint witnesses instantiating the mathematical objects and theorems across all ten
content modules of *Projection pursuit adaptation on polynomial chaos expansions*
(`arXiv:2211.13420`):

1. `intended_quadratic_basis_adaptation_d2`: non-Gaussian quadratic QoI in `pceSubmodule 2 2` under
   basis rotation `A`, exhibiting full degree-1 concentration into $\eta_1$, rank-1 Method 1
   exact recovery, subspace preservation, and exact quadratic Parseval invariance.
2. `intended_sparse_repaired_adaptation_d3`: `d = 3` sparse QoI where printed Algorithm 1 becomes
   linearly dependent while repaired Algorithm 1 constructs a valid orthogonal adaptation matrix
   `A`, reduces to `r = 2` via `subRowMatrix`, preserves standard Gaussian laws, and achieves zero
   `relL2Diff` stopping difference against `liftAdaptedCoeffs`.
3. `intended_ppa_nonlinear_gram_schmidt_multi_qoi_d3`: `d = 3`, `N = 4`, stage `r = 1 → 2`
   nonlinear quadratic PPA step (`g(z) = z_0 + z_1^2`) with invertible WLS Gram matrix, shifted vs.
   unshifted Gauss–Newton separation, `gramSchmidtAppendRow` orthogonality maintenance, and
   `ppaMultiQoi_shared_design` reuse across two distinct QoIs.
4. `intended_borehole_and_kde_convergence`: `d = 7` borehole domain openness, smoothness, positive
   flow, and term-count reduction (`120 → 35`), `d = 24` structural lognormal transform (`49` pilot
   points), and concrete Gaussian KDE stopping separation + weak law convergence.
5. `intended_univariate_ppr_vs_ppa_and_algo2_d3`: `d = 3`, `r = 1 → 2` joint witness exercising
   `zeroPadAdaptedQoI_comp_subRowMatrix`, `exists_adaptedPceEval_eq_pprEval_univariatePce`,
   `exists_adaptedPceEval_not_pprEval_fin2`, `ppaInnerStepCoeffs_loss_le`, and
   `ppaInnerStep_fixedPoint_of_exact_fit`.

## Main declarations

* `Papers.«arxiv-2211.13420».intended_quadratic_basis_adaptation_d2`
* `Papers.«arxiv-2211.13420».intended_sparse_repaired_adaptation_d3`
* `Papers.«arxiv-2211.13420».intended_ppa_nonlinear_gram_schmidt_multi_qoi_d3`
* `Papers.«arxiv-2211.13420».intended_borehole_and_kde_convergence`
* `Papers.«arxiv-2211.13420».intended_univariate_ppr_vs_ppa_and_algo2_d3`

## Source correspondence

Cross-section synthesis connecting `PPA.tex` Sections 2.1, 2.2.1–2.2.3, 3.1–3.2, and 4.1–4.2
(including the repaired constructions from `ClassicalGaussianAdaptation.lean` and
`PpaGaussNewtonAndGramSchmidt.lean`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix Topology

namespace Papers.arxiv_2211_13420

local notation "γ[" ι "]" =>
  Measure.pi (fun _ : ι ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))

private lemma fin3_orth_dot_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) (hrow0 : A 0 = (‖WithLp.toLp 2 v‖)⁻¹ • v)
    {k : Fin 3} (hk : k ≠ 0) : A k ⬝ᵥ v = 0 := by
  have hnorm_ne : ‖WithLp.toLp 2 v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h)
  have hdot0 : A k ⬝ᵥ A 0 = 0 := by
    rw [(mul_transpose_eq_one_iff_dotProduct A).mp hA k 0, ite_eq_right hk]
  have hscaled : (‖WithLp.toLp 2 v‖)⁻¹ * (A k ⬝ᵥ v) = 0 := by
    simpa only [hrow0, dotProduct_smul, smul_eq_mul] using hdot0
  exact (mul_eq_zero.mp hscaled).resolve_left (inv_ne_zero hnorm_ne)

private lemma eIdx_fin2_ne_11 :
    eIdx (0 : Fin 2) ≠ (![1, 1] : Fin 2 → ℕ) ∧
      eIdx (1 : Fin 2) ≠ (![1, 1] : Fin 2 → ℕ) ∧
      eIdx (0 : Fin 2) ≠ eIdx (1 : Fin 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h 1; simp [eIdx_apply] at h1
  · have h0 := congrFun h 0; simp [eIdx_apply] at h0
  · exact (eIdx_injective.ne (by decide)) h

private lemma zeroPadMultiIndex_zero {r d : ℕ} (h : r ≤ d) :
    (0 : Fin d → ℕ) = zeroPadMultiIndex (d := d) (0 : Fin r → ℕ) := by
  ext k
  by_cases hk : k.1 < r
  · rw [show k = Fin.castLE h ⟨k.1, hk⟩ from Fin.ext rfl, zeroPadMultiIndex_castLE]; rfl
  · rw [zeroPadMultiIndex_of_le _ (Nat.le_of_not_lt hk)]; rfl

private lemma zeroPadMultiIndex_eIdx_castLE {r d : ℕ} (h : r ≤ d) (j : Fin r) :
    eIdx (Fin.castLE h j) = zeroPadMultiIndex (d := d) (eIdx j) := by
  ext k
  by_cases hk : k.1 < r
  · rw [show k = Fin.castLE h ⟨k.1, hk⟩ from Fin.ext rfl, zeroPadMultiIndex_castLE]
    simp [eIdx_apply, Fin.ext_iff]
  · rw [zeroPadMultiIndex_of_le _ (Nat.le_of_not_lt hk)]
    have hne : k ≠ Fin.castLE h j := fun heq ↦ hk (heq ▸ j.isLt)
    simp [eIdx_apply, hne]

private lemma sum_pceIndexSet_two_one (f : (Fin 2 → ℕ) → ℝ) :
    ∑ β ∈ pceIndexSet 2 1, f β = f 0 + (f (eIdx 0) + f (eIdx 1)) := by
  rw [pceIndexSet_one_eq_insert_image 2]
  have h0_not_mem : (0 : Fin 2 → ℕ) ∉ (Finset.univ : Finset (Fin 2)).image eIdx := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i hi ↦ eIdx_ne_zero i hi
  rw [Finset.sum_insert h0_not_mem,
    Finset.sum_image (fun i _ j _ hij ↦ eIdx_injective hij), Fin.sum_univ_two]

/-- **Joint Witness 1 (`d = 2`, quadratic `p = 2`)**: for the non-Gaussian quadratic QoI
`Y = 3 ψ_{e₀} + 4 ψ_{e₁} + ψ_{(1,1)} ∈ pceSubmodule 2 2`, basis rotation by
`A = 1/5 [[3, 4], [-4, 3]]` preserves `pceSubmodule 2 2` and Parseval squared norm `26`,
concentrates all linear Gaussian information into the first rotated variable (`5` at `e₀` and `0`
at `e₁`), and achieves exact rank-1 first-order backward reconstruction of `gaussianCoeffs Y`. -/
theorem intended_quadratic_basis_adaptation_d2 :
    let α11 : Fin 2 → ℕ := ![1, 1]
    let Y : Lp ℝ 2 γ[Fin 2] :=
      (3 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0) +
        (4 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 1) +
        TauCeti.gaussianHermitePiBasis ℝ (Fin 2) α11
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, 4 / 5], ![-4 / 5, 3 / 5]]
    let A₁ : Matrix (Fin 1) (Fin 2) ℝ := subRowMatrix (by decide : 1 ≤ 2) A
    ∃ (hA : A * Aᵀ = 1),
      A₁ * A₁ᵀ = 1 ∧
        gaussianCoeffs Y = ![3, 4] ∧
        Y ∈ pceSubmodule 2 2 ∧
        rotatedPCE hA Y ∈ pceSubmodule 2 2 ∧
        pceCoeff (rotatedPCE hA Y) (eIdx 0) = 5 ∧
        pceCoeff (rotatedPCE hA Y) (eIdx 1) = 0 ∧
        projFirstOrderBack A₁ ![5] = gaussianCoeffs Y ∧
        gaussianCoeffs Y - projFirstOrderBack A₁ ![5] = 0 ∧
        ∑ α ∈ pceIndexSet 2 2, pceCoeff (rotatedPCE hA Y) α ^ 2 = 26 ∧
        ‖Y‖ ^ 2 = 26 := by
  intro α11 Y A A₁
  have hA : A * Aᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hsub : A₁ * A₁ᵀ = 1 := subRowMatrix_mul_transpose (by decide : 1 ≤ 2) hA
  have hortho := (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal
  have ⟨hne011, hne111, hne01⟩ := eIdx_fin2_ne_11
  have hpce : ∀ γ : Fin 2 → ℕ, pceCoeff Y γ =
      3 * (if γ = eIdx 0 then 1 else 0) + 4 * (if γ = eIdx 1 then 1 else 0) +
        (if γ = α11 then 1 else 0) := fun γ ↦ by
    simp only [Y, pceCoeff_eq_inner, inner_add_left, real_inner_smul_left]
    rw [orthonormal_iff_ite.mp hortho, orthonormal_iff_ite.mp hortho,
      orthonormal_iff_ite.mp hortho]
    simp only [eq_comm]
  have hgauss : gaussianCoeffs Y = ![3, 4] := by
    ext i
    simp only [gaussianCoeffs_apply, hpce]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right hne01, ite_eq_right hne011]; norm_num
    · rw [ite_eq_right hne01.symm, ite_eq_left rfl, ite_eq_right hne111]; norm_num
  have hm0 : eIdx (0 : Fin 2) ∈ pceIndexSet 2 2 := by
    rw [mem_pceIndexSet_iff, multiIndexDeg_eIdx]; omega
  have hm1 : eIdx (1 : Fin 2) ∈ pceIndexSet 2 2 := by
    rw [mem_pceIndexSet_iff, multiIndexDeg_eIdx]; omega
  have hm11 : α11 ∈ pceIndexSet 2 2 := by
    rw [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_two]
    norm_num [α11]
  have hY_mem : Y ∈ pceSubmodule 2 2 :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (gaussianHermitePiBasis_mem_pceSubmodule hm0))
      (Submodule.smul_mem _ _ (gaussianHermitePiBasis_mem_pceSubmodule hm1)))
      (gaussianHermitePiBasis_mem_pceSubmodule hm11)
  have hrot_mem : rotatedPCE hA Y ∈ pceSubmodule 2 2 :=
    (rotatedPCE_mem_pceSubmodule_iff hA).mpr hY_mem
  have hrot0 : pceCoeff (rotatedPCE hA Y) (eIdx 0) = 5 := by
    have he := pceCoeff_rotatedPCE_eIdx_castLE (by decide : 1 ≤ 2) hA Y 0
    simp only [Fin.castLE_zero] at he
    rw [he, projFirstOrderForward_apply, Fin.sum_univ_two, hgauss]
    simp [A, subRowMatrix_apply]
    norm_num
  have hrot1 : pceCoeff (rotatedPCE hA Y) (eIdx 1) = 0 := by
    rw [pceCoeff_rotatedPCE_eIdx hA Y 1, projFirstOrderForward_apply, Fin.sum_univ_two, hgauss]
    simp [A]
    norm_num
  have hrow_norm : ‖WithLp.toLp 2 (gaussianCoeffs Y)‖ = 5 := by
    have hsq : ‖WithLp.toLp 2 (gaussianCoeffs Y)‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, hgauss]
      simp [Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (gaussianCoeffs Y))]
  have hA1_row : A₁ 0 = (‖WithLp.toLp 2 (gaussianCoeffs Y)‖)⁻¹ • gaussianCoeffs Y := by
    ext i
    rw [hrow_norm, hgauss]
    fin_cases i <;> simp [A₁, A, subRowMatrix_apply] <;> norm_num
  have hback : projFirstOrderBack A₁ ![5] = gaussianCoeffs Y := by
    rw [projFirstOrderBack_rankOne_eq hA1_row 5, hrow_norm, div_self (by norm_num), one_smul]
  have herr : gaussianCoeffs Y - projFirstOrderBack A₁ ![5] = 0 := by
    rw [hback, sub_self]
  have hnorm_sq : ‖Y‖ ^ 2 = 26 := by
    let b0 := TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0)
    let b1 := TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 1)
    let b11 := TauCeti.gaussianHermitePiBasis ℝ (Fin 2) α11
    have h01 : inner ℝ ((3 : ℝ) • b0) ((4 : ℝ) • b1) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp hortho, ite_eq_right hne01]
      ring
    have h01_11 : inner ℝ ((3 : ℝ) • b0 + (4 : ℝ) • b1) b11 = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        orthonormal_iff_ite.mp hortho, orthonormal_iff_ite.mp hortho,
        ite_eq_right hne011, ite_eq_right hne111]
      ring
    have hpyth1 : ‖(3 : ℝ) • b0 + (4 : ℝ) • b1‖ ^ 2 =
        ‖(3 : ℝ) • b0‖ ^ 2 + ‖(4 : ℝ) • b1‖ ^ 2 := by
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h01
    have hpyth2 : ‖Y‖ ^ 2 = ‖(3 : ℝ) • b0 + (4 : ℝ) • b1‖ ^ 2 + ‖b11‖ ^ 2 := by
      simpa only [Y, b0, b1, b11, sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h01_11
    rw [hpyth2, hpyth1, norm_smul, norm_smul, hortho.norm_eq_one, hortho.norm_eq_one,
      hortho.norm_eq_one]
    norm_num
  have hparseval : ∑ α ∈ pceIndexSet 2 2, pceCoeff (rotatedPCE hA Y) α ^ 2 = 26 := by
    have htrunc : truncatedPCE 2 Y = Y := by
      rw [truncatedPCE_eq_starProjection]
      exact Submodule.starProjection_eq_self_iff.mpr hY_mem
    rw [sum_pceCoeff_rotatedPCE_sq hA Y, ← norm_truncatedPCE_sq, htrunc, hnorm_sq]
  exact ⟨hA, hsub, hgauss, hY_mem, hrot_mem, hrot0, hrot1, hback, herr, hparseval, hnorm_sq⟩

/-- **Joint Witness 2 (`d = 3`, sparse Gaussian vector & repaired sequential adaptation)**: for
the sparse `d = 3` linear QoI `Y = 3 ψ_{e₁} + 4 ψ_{e₂}`, `gaussianCoeffs Y = ![0, 3, 4]` makes the
unshifted basis-adaptation raw rows linearly dependent, whereas the repaired construction builds an
orthogonal matrix `A`, reduces cleanly to `r = 2` via `subRowMatrix` while preserving standard
Gaussian laws, matches the lifted 2D coefficients `liftAdaptedCoeffs`, and gives zero `relL2Diff`
stopping error. -/
theorem intended_sparse_repaired_adaptation_d3.{u} :
    let Y : Lp ℝ 2 γ[Fin 3] :=
      (3 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 3) (eIdx 1) +
        (4 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 3) (eIdx 2)
    let v : Fin 3 → ℝ := gaussianCoeffs Y
    let A : Matrix (Fin 3) (Fin 3) ℝ := repairedClassicalAdaptMatrix v
    let A₂ : Matrix (Fin 2) (Fin 3) ℝ := subRowMatrix (by decide : 2 ≤ 3) A
    let Y₂ : Lp ℝ 2 γ[Fin 2] := (5 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0)
    v = ![0, 3, 4] ∧
      v ≠ 0 ∧
      ¬ LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (classicalRawRows v j)) ∧
      LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (repairedClassicalRawRows v j)) ∧
      ∃ (hA : A * Aᵀ = 1) (hA₂ : A₂ * A₂ᵀ = 1),
        A 0 = ![0, 3 / 5, 4 / 5] ∧
        (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → Fin 3 → ℝ),
          HasLaw ξ γ[Fin 3] P → HasLaw (fun ω ↦ A₂ *ᵥ ξ ω) γ[Fin 2] P) ∧
        (∀ α ∈ pceIndexSet 3 1,
          pceCoeff (rotatedPCE hA (rowOrthonormalL2Isometry hA₂ (truncatedPCE 1 Y₂))) α =
            liftAdaptedCoeffs (by decide : 2 ≤ 3) (pceCoeff Y₂) α) ∧
        relL2Diff (fun α : pceIndexSet 3 1 ↦ pceCoeff (rotatedPCE hA Y) α.1)
          (fun α : pceIndexSet 3 1 ↦
            liftAdaptedCoeffs (by decide : 2 ≤ 3) (pceCoeff Y₂) α.1) = 0 := by
  intro Y v A A₂ Y₂
  have hortho3 := (TauCeti.gaussianHermitePiBasis ℝ (Fin 3)).orthonormal
  have hortho2 := (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal
  have hne12 : eIdx (1 : Fin 3) ≠ eIdx (2 : Fin 3) := eIdx_injective.ne (by decide)
  have hne01 : eIdx (0 : Fin 3) ≠ eIdx (1 : Fin 3) := eIdx_injective.ne (by decide)
  have hne02 : eIdx (0 : Fin 3) ≠ eIdx (2 : Fin 3) := eIdx_injective.ne (by decide)
  have hpceY : ∀ γ : Fin 3 → ℕ, pceCoeff Y γ =
      3 * (if γ = eIdx 1 then 1 else 0) + 4 * (if γ = eIdx 2 then 1 else 0) := fun γ ↦ by
    simp only [Y, pceCoeff_eq_inner, inner_add_left, real_inner_smul_left]
    rw [orthonormal_iff_ite.mp hortho3, orthonormal_iff_ite.mp hortho3]
    simp only [eq_comm]
  have hv_eq : v = ![0, 3, 4] := by
    ext i
    simp only [v, gaussianCoeffs_apply, hpceY]
    fin_cases i
    · simp [hne01, hne02]
    · simp [hne12]
    · simp [hne12.symm]
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    rw [hv_eq] at h1
    norm_num at h1
  have hnot_li : ¬ LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (classicalRawRows v j)) := by
    rw [linearIndependent_classicalRawRows_iff]
    push Not
    exact ⟨0, by rw [hv_eq]; simp⟩
  have hli : LinearIndependent ℝ (fun j ↦ WithLp.toLp 2 (repairedClassicalRawRows v j)) :=
    (linearIndependent_repairedClassicalRawRows_iff v).mpr hv_ne
  have hA : A * Aᵀ = 1 := repairedClassicalAdaptMatrix_mul_transpose hv_ne
  have hA₂ : A₂ * A₂ᵀ = 1 := subRowMatrix_mul_transpose (by decide : 2 ≤ 3) hA
  have hnorm_v : ‖WithLp.toLp 2 v‖ = 5 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, hv_eq]
      simp [Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hrow0 : A 0 = ![0, 3 / 5, 4 / 5] := by
    rw [show A 0 = repairedClassicalAdaptMatrix v 0 from rfl,
      repairedClassicalAdaptMatrix_row_zero, hnorm_v, hv_eq]
    ext i
    fin_cases i <;> simp <;> norm_num
  have hpull : ∀ α ∈ pceIndexSet 3 1,
      pceCoeff (rotatedPCE hA (rowOrthonormalL2Isometry hA₂ (truncatedPCE 1 Y₂))) α =
        liftAdaptedCoeffs (by decide : 2 ≤ 3) (pceCoeff Y₂) α := fun α hα ↦
    pceCoeff_rotatedPCE_pullback_subRowMatrix (by decide : 2 ≤ 3) hA 1 Y₂ hα
  have hpce2 : ∀ β : Fin 2 → ℕ, pceCoeff Y₂ β = 5 * (if β = eIdx 0 then 1 else 0) := fun β ↦ by
    simp only [Y₂, pceCoeff_eq_inner, real_inner_smul_left]
    rw [orthonormal_iff_ite.mp hortho2]
    simp only [eq_comm]
  have hrot_coeffs : ∀ α ∈ pceIndexSet 3 1,
      pceCoeff (rotatedPCE hA Y) α = liftAdaptedCoeffs (by decide : 2 ≤ 3) (pceCoeff Y₂) α := by
    have h0_ne1 : (0 : Fin 3 → ℕ) ≠ eIdx 1 := (eIdx_ne_zero 1).symm
    have h0_ne2 : (0 : Fin 3 → ℕ) ≠ eIdx 2 := (eIdx_ne_zero 2).symm
    intro α hα
    rcases pceIndexSet_one_cases hα with rfl | ⟨k, rfl⟩
    · rw [pceCoeff_rotatedPCE_zero hA Y, hpceY 0, ite_eq_right h0_ne1, ite_eq_right h0_ne2,
        zeroPadMultiIndex_zero (by decide : 2 ≤ 3), liftAdaptedCoeffs_zeroPadMultiIndex, hpce2 0,
        ite_eq_right (eIdx_ne_zero (0 : Fin 2)).symm]
      norm_num
    · rw [pceCoeff_rotatedPCE_eIdx hA Y k, projFirstOrderForward_apply]
      change A k ⬝ᵥ v = _
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · have h0_eq : eIdx (0 : Fin 3) = zeroPadMultiIndex (d := 3) (eIdx 0) :=
          zeroPadMultiIndex_eIdx_castLE (by decide : 2 ≤ 3) (0 : Fin 2)
        rw [h0_eq, liftAdaptedCoeffs_zeroPadMultiIndex, hpce2 (eIdx 0), ite_eq_left rfl,
          hrow0, hv_eq]
        simp [dotProduct, Fin.sum_univ_three]
        norm_num
      · have h1_eq : eIdx (1 : Fin 3) = zeroPadMultiIndex (d := 3) (eIdx 1) :=
          zeroPadMultiIndex_eIdx_castLE (by decide : 2 ≤ 3) (1 : Fin 2)
        rw [h1_eq, liftAdaptedCoeffs_zeroPadMultiIndex, hpce2 (eIdx 1),
          ite_eq_right (eIdx_injective.ne (by decide) : eIdx (1 : Fin 2) ≠ eIdx 0),
          fin3_orth_dot_zero hA hv_ne (repairedClassicalAdaptMatrix_row_zero v) (by decide)]
        norm_num
      · have hpos : ∃ m : Fin 3, 2 ≤ m.1 ∧ eIdx (2 : Fin 3) m ≠ 0 := ⟨2, le_rfl, by simp⟩
        rw [liftAdaptedCoeffs_eq_zero_of_exists_nonzero (by decide : 2 ≤ 3) (pceCoeff Y₂) hpos,
          fin3_orth_dot_zero hA hv_ne (repairedClassicalAdaptMatrix_row_zero v) (by decide)]
  have hne_ref : (fun α : pceIndexSet 3 1 ↦ pceCoeff (rotatedPCE hA Y) α.1) ≠ 0 := by
    intro h0
    have he0 := congrFun h0 ⟨eIdx 0, eIdx_mem_pceIndexSet_one 0⟩
    have hval := hrot_coeffs (eIdx 0) (eIdx_mem_pceIndexSet_one 0)
    have h5 : liftAdaptedCoeffs (by decide : 2 ≤ 3) (pceCoeff Y₂) (eIdx 0) = 5 := by
      have h0_eq : eIdx (0 : Fin 3) = zeroPadMultiIndex (d := 3) (eIdx 0) :=
        zeroPadMultiIndex_eIdx_castLE (by decide : 2 ≤ 3) (0 : Fin 2)
      rw [h0_eq, liftAdaptedCoeffs_zeroPadMultiIndex, hpce2 (eIdx 0), ite_eq_left rfl]
      norm_num
    rw [he0, h5] at hval
    norm_num at hval
  have hrel0 : relL2Diff (fun α : pceIndexSet 3 1 ↦ pceCoeff (rotatedPCE hA Y) α.1)
      (fun α : pceIndexSet 3 1 ↦ liftAdaptedCoeffs (by decide : 2 ≤ 3) (pceCoeff Y₂) α.1) = 0 := by
    rw [relL2Diff_liftAdaptedCoeffs_eq_zero_iff (by decide : 2 ≤ 3) (pceCoeff Y₂) hne_ref]
    refine ⟨fun β hβ ↦ ?_, fun α hα hpos ↦ ?_⟩
    · have hz := hrot_coeffs (zeroPadMultiIndex (d := 3) β)
        (zeroPadMultiIndex_mem_pceIndexSet (by decide : 2 ≤ 3) hβ)
      rw [liftAdaptedCoeffs_zeroPadMultiIndex] at hz
      exact hz.symm
    · have hza := hrot_coeffs α hα
      rw [liftAdaptedCoeffs_eq_zero_of_exists_nonzero (by decide : 2 ≤ 3) (pceCoeff Y₂) hpos] at hza
      exact hza
  exact ⟨hv_eq, hv_ne, hnot_li, hli, hA, hA₂, hrow0,
    fun _ _ _ _ hξ ↦ hasLaw_subRowMatrix_mulVec (by decide : 2 ≤ 3) hξ hA, hpull, hrel0⟩

private lemma pceDesignMatrix_fin4_deg1_injective {Z : Fin 4 → Fin 2 → ℝ}
    (hZ0 : Z 0 0 = 0 ∧ Z 0 1 = 1 / Real.sqrt 2)
    (hZ1 : Z 1 0 = 1 ∧ Z 1 1 = 1 / Real.sqrt 2)
    (hZ3 : Z 3 0 = 0 ∧ Z 3 1 = 3 / Real.sqrt 2) :
    Function.Injective (pceDesignMatrix Z 1).mulVec := by
  intro u v huv
  let β0 : pceIndexSet 2 1 := ⟨0, by simp [mem_pceIndexSet_iff]⟩
  let β10 : pceIndexSet 2 1 := ⟨eIdx 0, eIdx_mem_pceIndexSet_one 0⟩
  let β01 : pceIndexSet 2 1 := ⟨eIdx 1, eIdx_mem_pceIndexSet_one 1⟩
  have hexpand : ∀ (c : pceIndexSet 2 1 → ℝ) (i : Fin 4),
      (pceDesignMatrix Z 1 *ᵥ c) i =
        c β0 + c β10 * Z i 0 + c β01 * Z i 1 := fun c i ↦ by
    let f : (Fin 2 → ℕ) → ℝ := fun α ↦
      if hα : α ∈ pceIndexSet 2 1 then c ⟨α, hα⟩ * normHermiteFun α (Z i) else 0
    have hcoe : (pceDesignMatrix Z 1 *ᵥ c) i = ∑ α ∈ pceIndexSet 2 1, f α := by
      simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply]
      rw [← Finset.sum_coe_sort (pceIndexSet 2 1) f]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [f]
      rw [mul_comm, dite_eq_left α.2]
    rw [hcoe, sum_pceIndexSet_two_one f]
    have hf0 : f 0 = c β0 := by simp [f, β0, normHermiteFun_zero, mem_pceIndexSet_iff]
    have hf10 : f (eIdx 0) = c β10 * Z i 0 := by simp [f, β10, normHermiteFun_eIdx]
    have hf01 : f (eIdx 1) = c β01 * Z i 1 := by simp [f, β01, normHermiteFun_eIdx]
    rw [hf0, hf10, hf01]
    ring
  have heq0 := congrFun huv 0
  have heq1 := congrFun huv 1
  have heq3 := congrFun huv 3
  rw [hexpand u 0, hexpand v 0, hZ0.1, hZ0.2] at heq0
  rw [hexpand u 1, hexpand v 1, hZ1.1, hZ1.2] at heq1
  rw [hexpand u 3, hexpand v 3, hZ3.1, hZ3.2] at heq3
  have h01 : u β01 = v β01 := by
    have hsub : (u β01 - v β01) * (3 / Real.sqrt 2 - 1 / Real.sqrt 2) = 0 := by linarith
    have hfrac : (3 : ℝ) / Real.sqrt 2 - 1 / Real.sqrt 2 = 2 / Real.sqrt 2 := by ring
    have h2_ne : (2 : ℝ) / Real.sqrt 2 ≠ 0 :=
      div_ne_zero two_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [hfrac] at hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h2_ne)
  rw [h01] at heq0 heq1
  have h00 : u β0 = v β0 := by linarith
  have h10 : u β10 = v β10 := by linarith
  ext α
  have hmem : α.1 ∈ insert (0 : Fin 2 → ℕ) ((Finset.univ : Finset (Fin 2)).image eIdx) := by
    rw [← pceIndexSet_one_eq_insert_image 2]; exact α.2
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with h | ⟨i, hi⟩
  · have : α = β0 := Subtype.ext h; rw [this, h00]
  · fin_cases i
    · have : α = β10 := Subtype.ext hi.symm; rw [this, h10]
    · have : α = β01 := Subtype.ext hi.symm; rw [this, h01]

/-- **Joint Witness 3 (`d = 3`, `N = 4`, stage `r = 1 → 2` nonlinear PPA & multi-QoI reuse)**:
with 4 full-rank samples in `ℝ^3`, quadratic predictor `g(z) = z_0 + z_1^2`, and non-orthogonal
Gauss–Newton update `c_new = ![1, 1, 1]` (distinct from the unshifted increment estimator
`![1, 0, 1]`), `gramSchmidtAppendRow` orthonormalizes `C_prev = ![ ![1, 0, 0] ]` into
`C_gs = ![ ![1, 0, 0], ![0, 1/√2, 1/√2] ]`, and two distinct QoIs reuse the resulting projected
design matrix `pceDesignMatrix Z_gs 1` via `ppaMultiQoi_shared_design`. -/
theorem intended_ppa_nonlinear_gram_schmidt_multi_qoi_d3 :
    let X : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![ ![0, 1, 0], ![1, 1, 0], ![0, 2, 0], ![0, 1, 2] ]
    let C_prev : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![ ![1, 0, 0] ]
    let c_old : Fin 3 → ℝ := ![0, 1, 0]
    let g : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 + z 1 ^ 2
    let g' : Fin 4 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * (appendRow C_prev c_old *ᵥ X i) 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let y : Fin 4 → ℝ := ![1, 4, 4, 5]
    let c_new := wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old)
    let C_gs := gramSchmidtAppendRow C_prev c_new
    let Z_gs : Fin 4 → Fin 2 → ℝ := fun i ↦ ppaProj C_gs (X i)
    let y_multi : Fin 2 → Fin 4 → ℝ := ![y, ![0, 2, -1, 3]]
    C_prev * C_prevᵀ = 1 ∧
      appendRow C_prev c_old * (appendRow C_prev c_old)ᵀ = 1 ∧
      (∀ i, HasFDerivAt g (g' i) (appendRow C_prev c_old *ᵥ X i)) ∧
      IsUnit (wlsGramMatrix X (ppaWlsWeights g')).det ∧
      c_new = ![1, 1, 1] ∧
      c_new ≠ wlsEstimate X (ppaWlsWeights g') (ppaWlsIncrementTarget X y g g' C_prev c_old) ∧
      C_gs * C_gsᵀ = 1 ∧
      C_gs 0 = ![1, 0, 0] ∧
      C_gs 1 = ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] ∧
      IsUnit (gramMatrix (pceDesignMatrix Z_gs 1)).det ∧
      (∀ q : Fin 2,
        ppaPceOlsObjective X (y_multi q) C_gs 1 (pceOlsCoeffs Z_gs (y_multi q) 1) ≤
          ppaPceOlsObjective X (y_multi q) C_gs 1 0 ∧
        (∀ coeffs : pceIndexSet 2 1 → ℝ,
          IsMinOn (ppaPceOlsObjective X (y_multi q) C_gs 1) Set.univ coeffs ↔
            coeffs = pceOlsCoeffs Z_gs (y_multi q) 1)) := by
  intro X C_prev c_old g g' y c_new C_gs Z_gs y_multi
  have hC_prev : C_prev * C_prevᵀ = 1 := by
    rw [ppaRowOrthonormal_iff]
    intro j k; fin_cases j; fin_cases k
    simp [C_prev, dotProduct, Fin.sum_univ_three]
  have hC_old_rows : ∀ j : Fin 2,
      appendRow C_prev c_old j = if j = 0 then ![1, 0, 0] else ![0, 1, 0] := fun j ↦ by
    fin_cases j
    · change appendRow C_prev c_old (0 : Fin 1).castSucc = _
      rw [appendRow_castSucc]; ext k; fin_cases k <;> simp [C_prev]
    · change appendRow C_prev c_old (Fin.last 1) = _
      rw [appendRow_last]; rfl
  have hC0 : appendRow C_prev c_old 0 = ![1, 0, 0] := hC_old_rows 0
  have hC1 : appendRow C_prev c_old 1 = ![0, 1, 0] := hC_old_rows 1
  have hC_old : appendRow C_prev c_old * (appendRow C_prev c_old)ᵀ = 1 := by
    rw [ppaRowOrthonormal_iff]
    intro j k; fin_cases j <;> fin_cases k <;>
      simp [hC_old_rows, dotProduct, Fin.sum_univ_three]
  have hderiv : ∀ i, HasFDerivAt g (g' i) (appendRow C_prev c_old *ᵥ X i) := fun i ↦ by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p0 (appendRow C_prev c_old *ᵥ X i) :=
      p0.hasFDerivAt
    have hd1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1 ^ 2)
        ((2 * (appendRow C_prev c_old *ᵥ X i) 1) • p1) (appendRow C_prev c_old *ᵥ X i) := by
      have hpow := (hasDerivAt_pow 2 ((appendRow C_prev c_old *ᵥ X i) 1)).comp_hasFDerivAt
        (appendRow C_prev c_old *ᵥ X i) p1.hasFDerivAt
      exact hpow.congr_fderiv (by ext δ; simp [p1])
    exact hd0.add hd1
  have hz_old_1 : ∀ i : Fin 4, (appendRow C_prev c_old *ᵥ X i) 1 = X i 1 := fun i ↦ by
    change appendRow C_prev c_old 1 ⬝ᵥ X i = X i 1
    rw [hC1]; simp [dotProduct, Fin.sum_univ_three]
  have hlast : ∀ i : Fin 4, ppaLastPartialDeriv (g' i) = 2 * X i 1 := fun i ↦ by
    simp [ppaLastPartialDeriv_apply, g', hz_old_1 i]
  have hω_pos : ∀ i : Fin 4, 0 < ppaWlsWeights g' i := fun i ↦ by
    rw [ppaWlsWeights_apply, hlast i]
    fin_cases i <;> norm_num [X]
  have hX_inj : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    have h3 := congrFun huv 3
    simp only [Matrix.mulVec, dotProduct, X, Matrix.of_apply, Fin.sum_univ_three] at h0 h1 h3
    norm_num at h0 h1 h3
    ext j; fin_cases j <;> simp <;> linarith
  have hdet_wls : IsUnit (wlsGramMatrix X (ppaWlsWeights g')).det :=
    isUnit_det_wlsGramMatrix_of_pos hω_pos hX_inj
  have hu_eq : ppaWlsTarget X y g g' C_prev c_old = X *ᵥ ![1, 1, 1] := by
    ext i
    rw [ppaWlsTarget_apply, hlast i]
    have hmul0 : (appendRow C_prev c_old *ᵥ X i) 0 = X i 0 := by
      change appendRow C_prev c_old 0 ⬝ᵥ X i = X i 0
      rw [hC0]; simp [dotProduct, Fin.sum_univ_three]
    have hmul1 : (appendRow C_prev c_old *ᵥ X i) 1 = X i 1 := hz_old_1 i
    simp only [g, hmul0, hmul1]
    fin_cases i <;>
      simp [X, y, c_old, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hc_new : c_new = ![1, 1, 1] := by
    change wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) = ![1, 1, 1]
    rw [hu_eq]
    exact wlsEstimate_mulVec hdet_wls ![1, 1, 1]
  have hc_inc_ne :
      c_new ≠ wlsEstimate X (ppaWlsWeights g') (ppaWlsIncrementTarget X y g g' C_prev c_old) := by
    intro heq
    have hbridge := wlsEstimate_ppaWlsTarget_eq_add_increment X y g g' C_prev c_old hdet_wls
    change c_new = c_old + wlsEstimate X (ppaWlsWeights g')
      (ppaWlsIncrementTarget X y g g' C_prev c_old) at hbridge
    rw [← heq] at hbridge
    have h1 := congrFun hbridge 1
    simp [c_new, c_old] at h1
  have hres_eq : c_new - ∑ j : Fin 1, (c_new ⬝ᵥ C_prev j) • C_prev j = ![0, 1, 1] := by
    ext k
    rw [hc_new, Fin.sum_univ_one]
    fin_cases k <;> simp [C_prev, dotProduct, Fin.sum_univ_three]
  have hres_ne : c_new - ∑ j : Fin 1, (c_new ⬝ᵥ C_prev j) • C_prev j ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    rw [hres_eq] at h1
    norm_num at h1
  have hC_gs : C_gs * C_gsᵀ = 1 :=
    gramSchmidtAppendRow_mul_transpose_of_res_ne_zero hC_prev c_new hres_ne
  have hC_gs0 : C_gs 0 = ![1, 0, 0] := by
    change gramSchmidtAppendRow C_prev c_new (0 : Fin 1).castSucc = ![1, 0, 0]
    rw [gramSchmidtAppendRow_castSucc hC_prev c_new 0]
    ext k; fin_cases k <;> simp [C_prev]
  have hC_gs1 : C_gs 1 = ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
    change gramSchmidtAppendRow C_prev c_new (Fin.last 1) = ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
    rw [gramSchmidtAppendRow_last hC_prev c_new, hres_eq]
    have hnorm : ‖WithLp.toLp 2 (![0, 1, 1] : Fin 3 → ℝ)‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
      norm_num
    rw [hnorm]
    ext k; fin_cases k <;> simp [one_div]
  have hZ0 : Z_gs 0 0 = 0 ∧ Z_gs 0 1 = 1 / Real.sqrt 2 := by
    simp [Z_gs, ppaProj_apply, hC_gs0, hC_gs1, X, dotProduct, Fin.sum_univ_three]
  have hZ1 : Z_gs 1 0 = 1 ∧ Z_gs 1 1 = 1 / Real.sqrt 2 := by
    simp [Z_gs, ppaProj_apply, hC_gs0, hC_gs1, X, dotProduct, Fin.sum_univ_three]
  have hZ3 : Z_gs 3 0 = 0 ∧ Z_gs 3 1 = 3 / Real.sqrt 2 := by
    simp only [Z_gs, ppaProj_apply, hC_gs0, hC_gs1, X, dotProduct, Fin.sum_univ_three]
    constructor
    · norm_num
    · norm_num; ring
  have hZ_inj : Function.Injective (pceDesignMatrix Z_gs 1).mulVec :=
    pceDesignMatrix_fin4_deg1_injective hZ0 hZ1 hZ3
  have hfull : IsUnit (gramMatrix (pceDesignMatrix Z_gs 1)).det :=
    (isUnit_det_gramMatrix_iff_injective (pceDesignMatrix Z_gs 1)).mpr hZ_inj
  have hshared := ppaMultiQoi_shared_design X y_multi C_gs 1 hfull
  have hqoi : ∀ q : Fin 2,
      ppaPceOlsObjective X (y_multi q) C_gs 1 (pceOlsCoeffs Z_gs (y_multi q) 1) ≤
        ppaPceOlsObjective X (y_multi q) C_gs 1 0 ∧
      (∀ coeffs : pceIndexSet 2 1 → ℝ,
        IsMinOn (ppaPceOlsObjective X (y_multi q) C_gs 1) Set.univ coeffs ↔
          coeffs = pceOlsCoeffs Z_gs (y_multi q) 1) := fun q ↦ by
    have hmin_q := (hshared q).2
    have hopt := (hmin_q (pceOlsCoeffs Z_gs (y_multi q) 1)).mpr rfl (Set.mem_univ 0)
    exact ⟨hopt, hmin_q⟩
  exact ⟨hC_prev, hC_old, hderiv, hdet_wls, hc_new, hc_inc_ne, hC_gs, hC_gs0, hC_gs1, hfull, hqoi⟩

/-- **Joint Witness 4 (`d = 7` borehole, `d = 24` structural transform, KDE stopping & weak law
convergence)**: ties together order-3 PCE dimension reduction (`120 → 35`), smoothness and positive
flow on `boreholeDomain boreholeRw`, the 24-dimensional structural lognormal pushforward (`49` pilot
points), and the Gaussian KDE stopping criterion alongside $L^2(\mathbb{R})$-to-law convergence. -/
theorem intended_borehole_and_kde_convergence :
    let grid : Fin 2 → ℝ := ![0, 1]
    let s₁ : Fin 2 → ℝ := ![0, 0]
    let s₂ : Fin 2 → ℝ := ![0, 1]
    (pceIndexSet 7 3).card = 120 ∧
      (pceIndexSet 4 3).card = 35 ∧
      IsOpen (boreholeDomain boreholeRw) ∧
      boreholeGaussianTransform 0 ∈ boreholeDomain boreholeRw ∧
      0 < boreholeFlow boreholeRw
        (boreholeGaussianTransform 0 0) (boreholeGaussianTransform 0 1)
        (boreholeGaussianTransform 0 2) (boreholeGaussianTransform 0 3)
        (boreholeGaussianTransform 0 4) (boreholeGaussianTransform 0 5)
        (boreholeGaussianTransform 0 6) ∧
      ContDiffOn ℝ ⊤
        (fun p : Fin 7 → ℝ ↦
          boreholeFlow boreholeRw (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6))
        (boreholeDomain boreholeRw) ∧
      (Measure.pi fun _ : Fin 7 ↦ gaussianReal 0 1).map boreholeGaussianTransform =
        Measure.pi boreholeMarginal ∧
      pilotQuadraturePoints 24 = 49 ∧
      (Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1).map spaceStructureGaussianTransform =
        Measure.pi (fun i : Fin 24 ↦ logNormalMeasure
          (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
          (logNormalVarianceFromCV (spaceStructureCVs i))) ∧
      relL2Diff (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₁ (grid i))
        (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₁ (grid i)) = 0 ∧
      0 < relL2Diff (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₂ (grid i))
        (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₁ (grid i)) ∧
      (let x_seq : ℕ → Fin 2 → ℝ := fun n i ↦ if i = 0 then (n : ℝ)⁻¹ else 0
       Tendsto
         (fun n ↦ @Measure.toProbabilityMeasure ℝ _
           (volume.withDensity fun y ↦
             ENNReal.ofReal (parzenRosenblattKDE (gaussianPDFReal 0 1) 1 (x_seq n) y))
           (isDensityKernel_gaussianPDFReal.isProbabilityMeasure_withDensity_parzenRosenblattKDE
             zero_lt_one (x_seq n)))
         atTop
         (𝓝 (@Measure.toProbabilityMeasure ℝ _
           (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y))
           (isProbabilityMeasure_withDensity_ofReal (integrable_gaussianPDFReal 0 1)
             (ae_of_all _ (gaussianPDFReal_nonneg 0 1))
             (integral_gaussianPDFReal_eq_one 0 one_ne_zero))))) := by
  intro grid s₁ s₂
  have hbh := boreholeGaussianTransform_zero_mem_domain_and_pos
  have hrw : 0 < boreholeRw := by rw [boreholeRw_def]; norm_num
  have hkde0 :
      relL2Diff (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₁ (grid i))
        (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₁ (grid i)) = 0 :=
    (relL2Diff_kde_stopping_eq_zero_iff (by norm_num) s₁ s₁ grid).mpr fun _ ↦ rfl
  have hkde_pos :
      0 < relL2Diff (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₂ (grid i))
        (fun i ↦ parzenRosenblattKDE (gaussianPDFReal 0 1) 1 s₁ (grid i)) := by
    refine lt_of_le_of_ne (relL2Diff_kde_stopping_nonneg 1 1 s₁ s₂ grid) (fun heq ↦ ?_)
    have hall := (relL2Diff_kde_stopping_eq_zero_iff (by norm_num) s₁ s₂ grid).mp heq.symm
    have h0 := hall 0
    simp only [grid, Matrix.cons_val_zero, parzenRosenblattKDE_apply, scaledKernel_apply,
      inv_one, one_mul, div_one, Fin.sum_univ_two, s₁, s₂, Matrix.cons_val_one,
      zero_sub, Fintype.card_fin, Nat.cast_ofNat, neg_zero] at h0
    have hlt : gaussianPDFReal 0 1 (-1) < gaussianPDFReal 0 1 0 := by
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) ?_
      positivity
    linarith
  refine ⟨card_pceIndexSet_seven_three, card_pceIndexSet_four_three, isOpen_boreholeDomain _,
    hbh.1, hbh.2, contDiffOn_boreholeFlow hrw, map_boreholeGaussianTransform,
    pilotQuadraturePoints_spaceStructure.1, map_spaceStructureGaussianTransform,
    hkde0, hkde_pos, ?_⟩
  intro x_seq
  have hq_nn : 0 ≤ᵐ[volume] gaussianPDFReal 0 1 := ae_of_all _ (gaussianPDFReal_nonneg 0 1)
  have hq_int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hq_one : ∫ t, gaussianPDFReal 0 1 t = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hq_l2 : MemLp (gaussianPDFReal 0 1) 2 volume :=
    (memLp_two_iff_integrable_sq hq_int.aestronglyMeasurable).mpr integrable_sq_gaussianPDFReal
  have h_eq : ∀ n (t : ℝ),
      parzenRosenblattKDE (gaussianPDFReal 0 1) 1 (x_seq n) t =
        (1 / 2 : ℝ) * gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) +
          (1 / 2 : ℝ) * gaussianPDFReal 0 1 t := fun n t ↦ by
    simp only [parzenRosenblattKDE_apply, scaledKernel_apply, inv_one, one_mul, div_one,
      Fin.sum_univ_two, x_seq, Fintype.card_fin, Nat.cast_ofNat]
    norm_num
    ring
  have hl2 : Tendsto (fun n ↦
      ∫ t, (parzenRosenblattKDE (gaussianPDFReal 0 1) 1 (x_seq n) t -
        gaussianPDFReal 0 1 t) ^ 2) atTop (𝓝 0) := by
    have hsub_eq : ∀ n (t : ℝ),
        (parzenRosenblattKDE (gaussianPDFReal 0 1) 1 (x_seq n) t - gaussianPDFReal 0 1 t) ^ 2 =
          (1 / 4 : ℝ) * (gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) - gaussianPDFReal 0 1 t) ^ 2 :=
      fun n t ↦ by
        rw [h_eq n t]
        ring
    simp_rw [hsub_eq, integral_const_mul]
    have hdom_int : Integrable (fun t : ℝ ↦ (2 : ℝ) *
        (gaussianPDFReal 0 1 (t - 1) ^ 2 + gaussianPDFReal 0 1 t ^ 2 +
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) t +
          gaussianPDFReal 0 1 t ^ 2)) volume := by
      have hs1 : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 (t - 1) ^ 2) volume :=
        integrable_sq_gaussianPDFReal.comp_sub_right 1
      have hind : Integrable (fun t : ℝ ↦
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) t) volume :=
        (integrableOn_const (by rw [Real.volume_Icc]; simp)).integrable_indicator
          measurableSet_Icc
      exact (((hs1.add integrable_sq_gaussianPDFReal).add hind).add
        integrable_sq_gaussianPDFReal).const_mul 2
    have hlim_int : Tendsto (fun n : ℕ ↦
        ∫ t, (gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) - gaussianPDFReal 0 1 t) ^ 2)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ (2 : ℝ) *
          (gaussianPDFReal 0 1 (t - 1) ^ 2 + gaussianPDFReal 0 1 t ^ 2 +
            (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) t +
            gaussianPDFReal 0 1 t ^ 2))
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) hdom_int ?_
      · have h1 : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹)) volume :=
          hq_int.comp_sub_right _
        exact (h1.sub hq_int).aestronglyMeasurable.pow 2
      · refine ae_of_all _ fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq2 : (gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) - gaussianPDFReal 0 1 t) ^ 2 ≤
            2 * (gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) ^ 2 + gaussianPDFReal 0 1 t ^ 2) := by
          nlinarith [sq_nonneg (gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) + gaussianPDFReal 0 1 t)]
        have hgauss_le : gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) ^ 2 ≤
            gaussianPDFReal 0 1 (t - 1) ^ 2 + gaussianPDFReal 0 1 t ^ 2 +
              (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) t := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
          have hn_le : (n : ℝ)⁻¹ ≤ 1 := by
            rcases n with _ | m
            · simp
            · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
          have hnonneg_ind : 0 ≤ (Set.Icc (0 : ℝ) 1).indicator
              (fun _ ↦ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) t :=
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
          by_cases ht0 : t ≤ 0
          · have hsq : t ^ 2 ≤ (t - (n : ℝ)⁻¹) ^ 2 := by nlinarith
            have h1 : Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 / 2)) :=
              Real.exp_le_exp.mpr (by linarith)
            have h2 : Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ^ 2 ≤
                Real.exp (-(t ^ 2 / 2)) ^ 2 :=
              pow_le_pow_left₀ (Real.exp_pos _).le h1 2
            have hc_pos : 0 < ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by positivity
            have h3 : gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) ^ 2 ≤ gaussianPDFReal 0 1 t ^ 2 := by
              rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_left h2 hc_pos.le
            linarith [sq_nonneg (gaussianPDFReal 0 1 (t - 1))]
          · by_cases ht1 : 1 ≤ t
            · have hsq : (t - 1) ^ 2 ≤ (t - (n : ℝ)⁻¹) ^ 2 := by nlinarith
              have h1 : Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ≤
                  Real.exp (-((t - 1) ^ 2 / 2)) :=
                Real.exp_le_exp.mpr (by linarith)
              have h2 : Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ^ 2 ≤
                  Real.exp (-((t - 1) ^ 2 / 2)) ^ 2 :=
                pow_le_pow_left₀ (Real.exp_pos _).le h1 2
              have hc_pos : 0 < ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by positivity
              have h3 : gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹) ^ 2 ≤
                  gaussianPDFReal 0 1 (t - 1) ^ 2 := by
                rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, mul_pow, mul_pow]
                exact mul_le_mul_of_nonneg_left h2 hc_pos.le
              linarith [sq_nonneg (gaussianPDFReal 0 1 t)]
            · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
              rw [Set.indicator_of_mem ht_mem, gaussianPDFReal_zero_one, mul_pow]
              have hc_pos : 0 < ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by positivity
              have hexp1 : Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (t - (n : ℝ)⁻¹)])
              have hexp2 : Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ^ 2 ≤ 1 := by
                nlinarith [Real.exp_pos (-((t - (n : ℝ)⁻¹) ^ 2 / 2))]
              have h3 : ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 *
                    Real.exp (-((t - (n : ℝ)⁻¹) ^ 2 / 2)) ^ 2 ≤
                  ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by
                nlinarith
              linarith [sq_nonneg (gaussianPDFReal 0 1 (t - 1)),
                sq_nonneg (gaussianPDFReal 0 1 t)]
        linarith
      · refine ae_of_all _ fun t ↦ ?_
        have hcont : Continuous (gaussianPDFReal 0 1) := by
          have hfun : gaussianPDFReal 0 1 =
              fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
            ext u
            exact gaussianPDFReal_zero_one u
          rw [hfun]
          fun_prop
        have hinv : Tendsto (fun n : ℕ ↦ t - (n : ℝ)⁻¹) atTop (𝓝 t) := by
          simpa using (tendsto_const_nhds (x := t)).sub
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        have hpt : Tendsto (fun n : ℕ ↦ gaussianPDFReal 0 1 (t - (n : ℝ)⁻¹))
            atTop (𝓝 (gaussianPDFReal 0 1 t)) :=
          (hcont.tendsto t).comp hinv
        simpa using hpt.sub_const (gaussianPDFReal 0 1 t) |>.pow 2
    rw [integral_zero] at hlim_int
    simpa only [mul_zero] using hlim_int.const_mul (1 / 4 : ℝ)
  exact (tendsto_law_parzenRosenblattKDE_gaussian_of_l2 (fun _ ↦ zero_lt_one) x_seq
    hq_nn hq_int hq_one hq_l2 hl2).2.2

/-- **Joint Witness 5 (`d = 3`, univariate-PCE PPR vs. multivariate PPA, zero-padding bias, and
Algorithm 2 inner-loop fixed point)**: exercises `zeroPadAdaptedQoI_comp_subRowMatrix`,
`zeroPadAdaptedQoI_bias_and_method1_correction_witness`,
`exists_adaptedPceEval_eq_pprEval_univariatePce`, `exists_adaptedPceEval_not_pprEval_fin2`,
`ppaInnerStepProj_mul_transpose`, `ppaInnerStepCoeffs_loss_le`, and
`ppaInnerStep_fixedPoint_of_exact_fit`. -/
theorem intended_univariate_ppr_vs_ppa_and_algo2_d3 :
    let X : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    let C_prev : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![ ![1, 0, 0] ]
    let c_old : Fin 3 → ℝ := ![0, 1, 0]
    let coeffs : pceIndexSet 2 1 → ℝ :=
      fun β ↦ if β.1 0 = 0 then (if β.1 1 = 0 then 2 else 5) else 3
    let y : Fin 4 → ℝ := fun i ↦ adaptedPceEval coeffs (appendRow C_prev c_old *ᵥ X i)
    (∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (_hA : A * Aᵀ = 1) (g : (Fin 2 → ℝ) → ℝ)
      (η : Fin 2 → ℝ),
      zeroPadAdaptedQoI A (fun x ↦ g (subRowMatrix (by decide : 2 ≤ 3) A *ᵥ x)) η = g η) ∧
      (∃ coeffs₂ : pceIndexSet 2 2 → ℝ, ¬ ∃ f₀ f₁ : ℝ → ℝ, ∀ z : Fin 2 → ℝ,
        adaptedPceEval coeffs₂ z = f₀ (z 0) + f₁ (z 1)) ∧
      (∀ c₁ : Fin 2 → pceIndexSet 1 2 → ℝ,
        ∃ coeffs₂ : pceIndexSet 2 2 → ℝ, ∀ x : Fin 3 → ℝ,
          adaptedPceEval coeffs₂ (appendRow C_prev c_old *ᵥ x) =
            pprEval (fun j ↦ pprUnivariatePceEval (c₁ j))
              (fun j ↦ appendRow C_prev c_old j) x) ∧
      ppaInnerStepProj X y C_prev c_old coeffs = appendRow C_prev c_old ∧
      ppaInnerStepCoeffs X y C_prev c_old coeffs = coeffs ∧
      (∀ c : pceIndexSet 2 1 → ℝ,
        ppaPceOlsObjective X y (ppaInnerStepProj X y C_prev c_old coeffs) 1
            (ppaInnerStepCoeffs X y C_prev c_old coeffs) ≤
          ppaPceOlsObjective X y (ppaInnerStepProj X y C_prev c_old coeffs) 1 c) := by
  intro X C_prev c_old coeffs y
  let β00 : pceIndexSet 2 1 := ⟨![0, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
  let β10 : pceIndexSet 2 1 := ⟨![1, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
  let β01 : pceIndexSet 2 1 := ⟨![0, 1], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
  have hmem_eq :
      (Finset.univ : Finset (pceIndexSet 2 1)) = {β00, β10, β01} := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hdeg := mem_pceIndexSet_iff.mp β.2
    rw [multiIndexDeg_apply, Fin.sum_univ_two] at hdeg
    have hcases : (β.1 0 = 0 ∧ β.1 1 = 0) ∨ (β.1 0 = 1 ∧ β.1 1 = 0) ∨
        (β.1 0 = 0 ∧ β.1 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [β00, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [β10, h0, h1]
    · right; right; ext i; fin_cases i <;> simp [β01, h0, h1]
  have hsum21 : ∀ f : pceIndexSet 2 1 → ℝ,
      ∑ β : pceIndexSet 2 1, f β = f β00 + f β10 + f β01 := fun f ↦ by
    rw [hmem_eq, Finset.sum_insert (by simp [β00, β10, β01]),
      Finset.sum_insert (by simp [β10, β01]), Finset.sum_singleton]
    ring
  have hψ21 : ∀ z : Fin 2 → ℝ,
      normHermiteFun ![0, 0] z = 1 ∧
        normHermiteFun ![1, 0] z = z 0 ∧
        normHermiteFun ![0, 1] z = z 1 := fun z ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [normHermiteFun_apply, Fin.prod_univ_two]
  have hC_rows : ∀ j : Fin 2,
      appendRow C_prev c_old j = if j = 0 then ![1, 0, 0] else ![0, 1, 0] := fun j ↦ by
    fin_cases j
    · change appendRow C_prev c_old (0 : Fin 1).castSucc = _
      rw [appendRow_castSucc]; ext k; fin_cases k <;> simp [C_prev]
    · change appendRow C_prev c_old (Fin.last 1) = _
      rw [appendRow_last]; rfl
  have hC_orth : appendRow C_prev c_old * (appendRow C_prev c_old)ᵀ = 1 := by
    rw [ppaRowOrthonormal_iff]
    intro j k; fin_cases j <;> fin_cases k <;>
      simp [hC_rows, dotProduct, Fin.sum_univ_three]
  have hderiv : ∀ i : Fin 4,
      ppaAdaptedPceFDeriv X C_prev c_old coeffs i =
        (3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (5 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := fun _ ↦ by
    ext δ
    simp only [ppaAdaptedPceFDeriv_def, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, add_apply, smul_eq_mul]
    rw [hsum21]
    simp only [β00, β10, β01, coeffs]
    simp [Fin.sum_univ_two, normHermiteFun_apply, Fin.prod_univ_two]
  have hlast : ∀ i : Fin 4,
      ppaLastPartialDeriv (ppaAdaptedPceFDeriv X C_prev c_old coeffs i) = 5 := fun i ↦ by
    simp [ppaLastPartialDeriv_apply, hderiv i]
  have hω_pos : ∀ i : Fin 4,
      0 < ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs) i := fun i ↦ by
    rw [ppaWlsWeights_apply, hlast i]
    norm_num
  have hX_inj : Function.Injective X.mulVec := by
    intro u v huv
    have h1 := congrFun huv 1
    have h2 := congrFun huv 2
    have h3 := congrFun huv 3
    simp only [Matrix.mulVec, dotProduct, X, Matrix.of_apply, Fin.sum_univ_three] at h1 h2 h3
    norm_num at h1 h2 h3
    ext j; fin_cases j <;> simp <;> linarith
  have hdet_wls :
      IsUnit (wlsGramMatrix X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))).det :=
    isUnit_det_wlsGramMatrix_of_pos hω_pos hX_inj
  let Z : Fin 4 → Fin 2 → ℝ := fun i ↦ ppaProj (appendRow C_prev c_old) (X i)
  have hZ_eq : ∀ i : Fin 4, Z i 0 = X i 0 ∧ Z i 1 = X i 1 := fun i ↦ by
    simp [Z, ppaProj_apply, hC_rows, dotProduct, Fin.sum_univ_three]
  have hZ_inj : Function.Injective (pceDesignMatrix Z 1).mulVec := by
    intro u v huv
    have hrow (w : pceIndexSet 2 1 → ℝ) (i : Fin 4) :
        (pceDesignMatrix Z 1 *ᵥ w) i = w β00 + w β10 * Z i 0 + w β01 * Z i 1 := by
      simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply]
      rw [hsum21]
      have hψ := hψ21 (Z i)
      rw [show (β00.1 : Fin 2 → ℕ) = ![0, 0] from rfl,
        show (β10.1 : Fin 2 → ℕ) = ![1, 0] from rfl,
        show (β01.1 : Fin 2 → ℕ) = ![0, 1] from rfl,
        hψ.1, hψ.2.1, hψ.2.2]
      ring
    have heq0 := congrFun huv 0
    have heq1 := congrFun huv 1
    have heq2 := congrFun huv 2
    rw [hrow u 0, hrow v 0, (hZ_eq 0).1, (hZ_eq 0).2] at heq0
    rw [hrow u 1, hrow v 1, (hZ_eq 1).1, (hZ_eq 1).2] at heq1
    rw [hrow u 2, hrow v 2, (hZ_eq 2).1, (hZ_eq 2).2] at heq2
    norm_num [X] at heq0 heq1 heq2
    have h10 : u β10 = v β10 := by linarith
    have h01 : u β01 = v β01 := by linarith
    ext β
    have hmem : β ∈ ({β00, β10, β01} : Finset (pceIndexSet 2 1)) := by
      rw [← hmem_eq]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact heq0
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact h10
      · rw [Finset.mem_singleton.mp hmem]; exact h01
  have hdet_pce : IsUnit (gramMatrix (pceDesignMatrix Z 1)).det :=
    (isUnit_det_gramMatrix_iff_injective (pceDesignMatrix Z 1)).mpr hZ_inj
  have hfp := ppaInnerStep_fixedPoint_of_exact_fit X y C_prev c_old coeffs hC_orth
    (fun _ ↦ rfl) hdet_wls hdet_pce
  refine ⟨fun A hA g η ↦ zeroPadAdaptedQoI_comp_subRowMatrix (by decide : 2 ≤ 3) hA g η,
    exists_adaptedPceEval_not_pprEval_fin2,
    fun c₁ ↦ exists_adaptedPceEval_eq_pprEval_univariatePce (appendRow C_prev c_old) c₁,
    hfp.1, hfp.2, fun c ↦ ?_⟩
  have hdet_next : IsUnit (gramMatrix
      (pceDesignMatrix (fun i ↦ ppaProj (ppaInnerStepProj X y C_prev c_old coeffs) (X i))
        1)).det := by
    rw [hfp.1]
    exact hdet_pce
  exact ppaInnerStepCoeffs_loss_le X y C_prev c_old coeffs hdet_next c

end Papers.arxiv_2211_13420

end
