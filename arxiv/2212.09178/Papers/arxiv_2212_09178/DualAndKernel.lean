module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v6),
   https://arxiv.org/abs/2212.09178v6. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.DualStrongDuality

/-!
# Kernelized SVR Dual, LIBSVM Equivalence, and Numerical Rescaling

Formalizes Section 4.5 kernelization `(4.30)` and LIBSVM dual equivalence `(4.31)`, Section 5.2
dual rescaling `(5.2)`, and a concrete `l = 3, n = 2` non-degenerate primal-dual witness of
Anton Malandii and Stan Uryasev, *Support Vector Regression: Risk Quadrangle Framework*
(`arXiv:2212.09178v6`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg`,
  `Papers.arxiv_2212_09178.mem_libsvmDualFeasibleSet_posNeg`,
  `Papers.arxiv_2212_09178.mem_dualSVRFeasibleSet_sub`,
  `Papers.arxiv_2212_09178.isMaxOn_dualKernelSVRObj_iff_libsvm`,
  `Papers.arxiv_2212_09178.isMaxOn_libsvmDualSVRObj_iff`:
  kernelized SVR dual and exact equivalence with the two-variable LIBSVM dual.
* `Papers.arxiv_2212_09178.dualSVRFeasibleSet_mul_card`,
  `Papers.arxiv_2212_09178.primalMatrixSVRObj_mul_card_eq_stochNuSVRObj`,
  `Papers.arxiv_2212_09178.exists_nontrivial_svr_strongDuality_witness`:
  Section 5.2 dual rescaling and a concrete `l = 3, n = 2` non-degenerate primal-dual witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v6`):
* Section 4.5.
* Section 5.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Matrix

section KernelAndLIBSVM

variable {l : ℕ}

private lemma max_zero_sub_max_neg_zero (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · simp [hx]
  · simp [hx]

private lemma max_zero_add_max_neg_zero (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]

/-- **Kernelized-LIBSVM objective equality `(4.30)–(4.31)`**: decomposing `μ = μ⁺ - μ⁻`
preserves the quadratic kernel objective identically. -/
theorem dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg (K : Matrix (Fin l) (Fin l) ℝ)
    (y μ : Fin l → ℝ) :
    dualKernelSVRObj K y μ =
      libsvmDualSVRObj K y (fun i ↦ max (μ i) 0, fun i ↦ max (-μ i) 0) := by
  rw [libsvmDualSVRObj_apply]
  congr 1
  ext i
  exact (max_zero_sub_max_neg_zero (μ i)).symm

/-- **LIBSVM feasibility of positive-negative splitting**: `μ ∈ dualSVRFeasibleSet l C α`
implies `(μ⁺, μ⁻) ∈ libsvmDualFeasibleSet l C α`. -/
theorem mem_libsvmDualFeasibleSet_posNeg {C α : ℝ} {μ : Fin l → ℝ}
    (hμ : μ ∈ dualSVRFeasibleSet l C α) :
    (fun i ↦ max (μ i) 0, fun i ↦ max (-μ i) 0) ∈ libsvmDualFeasibleSet l C α := by
  rw [mem_dualSVRFeasibleSet_iff] at hμ
  rw [mem_libsvmDualFeasibleSet_iff]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa only [max_zero_add_max_neg_zero] using hμ.1
  · simpa only [max_zero_sub_max_neg_zero] using hμ.2.2
  · have h1 : max (μ i) 0 ≤ |μ i| := max_le (le_abs_self _) (abs_nonneg _)
    have h2 : max (-μ i) 0 ≤ |μ i| := max_le (neg_le_abs _) (abs_nonneg _)
    exact ⟨le_max_right _ _, h1.trans (hμ.2.1 i), le_max_right _ _, h2.trans (hμ.2.1 i)⟩

/-- **RQ feasibility of LIBSVM difference**: `(α⁺, α⁻) ∈ libsvmDualFeasibleSet l C α` implies
`α⁺ - α⁻ ∈ dualSVRFeasibleSet l C α`. -/
theorem mem_dualSVRFeasibleSet_sub {C α : ℝ} {p : (Fin l → ℝ) × (Fin l → ℝ)}
    (hp : p ∈ libsvmDualFeasibleSet l C α) :
    (fun i ↦ p.1 i - p.2 i) ∈ dualSVRFeasibleSet l C α := by
  rw [mem_libsvmDualFeasibleSet_iff] at hp
  rw [mem_dualSVRFeasibleSet_iff]
  refine ⟨?_, fun i ↦ ?_, hp.2.1⟩
  · calc
      ∑ i : Fin l, |p.1 i - p.2 i| ≤ ∑ i : Fin l, (p.1 i + p.2 i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : 0 ≤ p.1 i := (hp.2.2 i).1
        have h2 : 0 ≤ p.2 i := (hp.2.2 i).2.2.1
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      _ ≤ C * (1 - α) := hp.1
  · obtain ⟨h1l, h1u, h2l, h2u⟩ := hp.2.2 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Forward/backward dual optimality equivalence `(4.30) ↔ (4.31)`**: `μ` maximizes
`dualKernelSVRObj` over `dualSVRFeasibleSet l C α` iff `(μ⁺, μ⁻)` maximizes `libsvmDualSVRObj`
over `libsvmDualFeasibleSet l C α`. -/
theorem isMaxOn_dualKernelSVRObj_iff_libsvm (K : Matrix (Fin l) (Fin l) ℝ) (y : Fin l → ℝ)
    {C α : ℝ} {μ : Fin l → ℝ} :
    IsMaxOn (dualKernelSVRObj K y) (dualSVRFeasibleSet l C α) μ ↔
      IsMaxOn (libsvmDualSVRObj K y) (libsvmDualFeasibleSet l C α)
        (fun i ↦ max (μ i) 0, fun i ↦ max (-μ i) 0) := by
  rw [isMaxOn_iff, isMaxOn_iff]
  refine ⟨fun hmax p hp ↦ ?_, fun hmax ν hν ↦ ?_⟩
  · rw [libsvmDualSVRObj_apply, ← dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg K y μ]
    exact hmax _ (mem_dualSVRFeasibleSet_sub hp)
  · rw [dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg K y ν,
      dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg K y μ]
    exact hmax _ (mem_libsvmDualFeasibleSet_posNeg hν)

/-- **Reverse LIBSVM dual optimality equivalence**: `p` maximizes `libsvmDualSVRObj` over
`libsvmDualFeasibleSet l C α` iff `p.1 - p.2` maximizes `dualKernelSVRObj` over
`dualSVRFeasibleSet l C α`. -/
theorem isMaxOn_libsvmDualSVRObj_iff (K : Matrix (Fin l) (Fin l) ℝ) (y : Fin l → ℝ)
    {C α : ℝ} {p : (Fin l → ℝ) × (Fin l → ℝ)} :
    IsMaxOn (libsvmDualSVRObj K y) (libsvmDualFeasibleSet l C α) p ↔
      IsMaxOn (dualKernelSVRObj K y) (dualSVRFeasibleSet l C α) (fun i ↦ p.1 i - p.2 i) := by
  rw [isMaxOn_iff, isMaxOn_iff]
  refine ⟨fun hmax ν hν ↦ ?_, fun hmax q hq ↦ ?_⟩
  · rw [dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg K y ν, ← libsvmDualSVRObj_apply K y p]
    exact hmax _ (mem_libsvmDualFeasibleSet_posNeg hν)
  · rw [libsvmDualSVRObj_apply K y q, libsvmDualSVRObj_apply K y p]
    exact hmax _ (mem_dualSVRFeasibleSet_sub hq)

end KernelAndLIBSVM

section RescalingAndWitness

/-- **Section 5.2 dual box rescaling `(5.2)`**: substituting `C ↦ C * l` replaces the box bound
`|μ i| ≤ C / l` with `-C ≤ μ i ≤ C` and `‖μ‖_1 ≤ C l (1 - α)`. -/
theorem dualSVRFeasibleSet_mul_card {l : ℕ} [NeZero l] (C α : ℝ) :
    dualSVRFeasibleSet l (C * (l : ℝ)) α =
      {μ | (∑ i : Fin l, |μ i| ≤ C * (l : ℝ) * (1 - α)) ∧
        (∀ i : Fin l, -C ≤ μ i ∧ μ i ≤ C) ∧ (∑ i : Fin l, μ i = 0)} := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  ext μ
  simp only [mem_dualSVRFeasibleSet_iff, Set.mem_ofPred_eq, mul_div_cancel_right₀ _ hl_ne,
    abs_le]

/-- **Section 5.2 primal-to-`stochNuSVRObj` rescaling**: with `C ↦ C * l`, the primal objective
`primalMatrixSVRObj Xmat y (C * l) α` matches `(C * l) * stochNuSVRObj` at `λ = 1 / (C * l)`,
corresponding to regularization `(λ / 2) ‖w‖² = (1 / (2 C l)) ‖w‖²`. -/
theorem primalMatrixSVRObj_mul_card_eq_stochNuSVRObj {l n : ℕ} [NeZero l] {C : ℝ} (hC : 0 < C)
    (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    primalMatrixSVRObj Xmat y (C * (l : ℝ)) α w b =
      (C * (l : ℝ)) *
        stochNuSVRObj (empiricalSampleMeasure (fun i ↦ WithLp.toLp 2 (Xmat i)) y)
          Prod.fst Prod.snd α (1 / (C * (l : ℝ))) w b := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  simpa only [one_div] using
    primalMatrixSVRObj_eq_mul_stochNuSVRObj (mul_pos hC hl_pos) Xmat y α w b

/-- **Concrete `l = 3, n = 2` non-degenerate primal-dual and LIBSVM strong-duality witness**:
exhibits explicit `Xmat`, `y`, `C = 2`, `α = 1 / 3`, primal minimizer `(w*, b*)` with `w* ≠ 0`,
dual maximizer `μ*`, exact equality `d★ = p★ = 10 / 3`, weight recovery `w* = X̂ᵀ μ*`, and
matching LIBSVM optimal pair `(μ⁺, μ⁻)`. -/
theorem exists_nontrivial_svr_strongDuality_witness :
    ∃ (Xmat : Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) (C α : ℝ)
      (wStar : EuclideanSpace ℝ (Fin 2)) (bStar : ℝ) (μStar : Fin 3 → ℝ),
      0 < C ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧ wStar ≠ 0 ∧
      μStar ∈ dualSVRFeasibleSet 3 C α ∧
      IsMaxOn (dualKernelSVRObj (Xmat * Xmatᵀ) y) (dualSVRFeasibleSet 3 C α) μStar ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ primalMatrixSVRObj Xmat y C α p.1 p.2)
        Set.univ (wStar, bStar) ∧
      dualKernelSVRObj (Xmat * Xmatᵀ) y μStar = primalMatrixSVRObj Xmat y C α wStar bStar ∧
      wStar = WithLp.toLp 2 (Xmatᵀ.mulVec μStar) ∧
      (fun i ↦ max (μStar i) 0, fun i ↦ max (-μStar i) 0) ∈ libsvmDualFeasibleSet 3 C α ∧
      IsMaxOn (libsvmDualSVRObj (Xmat * Xmatᵀ) y) (libsvmDualFeasibleSet 3 C α)
        (fun i ↦ max (μStar i) 0, fun i ↦ max (-μStar i) 0) ∧
      libsvmDualSVRObj (Xmat * Xmatᵀ) y (fun i ↦ max (μStar i) 0, fun i ↦ max (-μStar i) 0) =
        primalMatrixSVRObj Xmat y C α wStar bStar := by
  let Xmat : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 1; 3, 0]
  let y : Fin 3 → ℝ := ![0, 3, 8]
  let C : ℝ := 2
  let α : ℝ := 1 / 3
  let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let bStar : ℝ := 1
  let μStar : Fin 3 → ℝ := ![-2 / 3, 0, 2 / 3]
  have hC : 0 < C := by norm_num [C]
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := by norm_num [α]
  have hw_ne : wStar ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [wStar] at h0
  have hμ_feas : μStar ∈ dualSVRFeasibleSet 3 C α := by
    rw [mem_dualSVRFeasibleSet_iff]
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · simp only [Fin.sum_univ_three, μStar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num [C, α]
    · fin_cases i <;> norm_num [μStar, C]
    · simp only [Fin.sum_univ_three, μStar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  have hw_rec : wStar = WithLp.toLp 2 (Xmatᵀ.mulVec μStar) := by
    apply WithLp.ofLp_injective 2
    ext j
    (fin_cases j <;>
      simp [wStar, Xmat, μStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    norm_num
  have hcvar_z :
      empiricalScaledCVaRNorm α (fun i : Fin 3 ↦ y i - Xmat.mulVec wStar.ofLp i - bStar) = 1 := by
    let z : Fin 3 → ℝ := fun i ↦ y i - Xmat.mulVec wStar.ofLp i - bStar
    have hz_eval : ∀ i : Fin 3, |z i| = if i = 1 then 0 else 1 := fun i ↦ by
      fin_cases i <;>
        simp [z, y, Xmat, wStar, bStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    let P := uniformOn (Set.univ : Set (Fin 3))
    have _ : IsProbabilityMeasure P := inferInstance
    have hle1 : empiricalScaledCVaRNorm α z ≤ 1 := by
      have hconst1 : empiricalScaledCVaRNorm α (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 :=
        empiricalScaledCVaRNorm_const_abs_one hα fun _ ↦ by norm_num
      have hconst1' : rvExpectedShortfall P α (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 := by
        simpa [empiricalScaledCVaRNorm_apply] using hconst1
      have hmono : rvExpectedShortfall P α (fun i : Fin 3 ↦ |z i|) ≤
          rvExpectedShortfall P α (fun _ : Fin 3 ↦ (1 : ℝ)) :=
        rvExpectedShortfall_mono_ae (P := P) (by norm_num [α]) Integrable.of_finite
          Integrable.of_finite
          (Filter.Eventually.of_forall fun i ↦ by
            dsimp only; rw [hz_eval i]; split_ifs <;> norm_num)
      rw [empiricalScaledCVaRNorm_apply]
      exact hmono.trans_eq hconst1'
    have hge1 : 1 ≤ empiricalScaledCVaRNorm α z := by
      let q : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 1 / 2
      have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by dsimp [q]; split_ifs <;> norm_num
      have hq_sum : ∑ i : Fin 3, q i = 1 := by
        simp [q, Fin.sum_univ_three]; norm_num
      have hq_ub : ∀ i, q i ≤ ((3 : ℝ) * (1 - α))⁻¹ := fun i ↦ by
        dsimp [q]; split_ifs <;> norm_num [α]
      let Q := P.withDensity (fun i ↦ ENNReal.ofReal ((3 : ℝ) * q i))
      have hQ_mem : Q ∈ cvarDualMeasureSet P α :=
        withDensity_mem_cvarDualMeasureSet_fin hq_nn hq_sum hq_ub
      have hQ_int : ∫ i : Fin 3, |z i| ∂Q = 1 := by
        rw [integral_withDensity_fin fun i ↦ mul_nonneg (by norm_num) (hq_nn i)]
        simp [q, hz_eval, Fin.sum_univ_three]; norm_num
      rw [← hQ_int, empiricalScaledCVaRNorm_apply]
      exact integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet Integrable.of_finite hα hQ_mem
    exact le_antisymm hle1 hge1
  have hprimal_val : primalMatrixSVRObj Xmat y C α wStar bStar = 10 / 3 := by
    have hw_norm : ‖wStar‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [wStar, dotProduct, Fin.sum_univ_two]; norm_num
    rw [primalMatrixSVRObj_apply, hcvar_z, hw_norm]
    norm_num [C, α]
  have hdual_val : dualKernelSVRObj (Xmat * Xmatᵀ) y μStar = 10 / 3 := by
    have hquad : ∑ i : Fin 3, μStar i * (Xmat * Xmatᵀ).mulVec μStar i = 4 := by
      simp [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Xmat, μStar]
      norm_num
    have hlin : ∑ i : Fin 3, μStar i * y i = 16 / 3 := by
      simp [μStar, y, Fin.sum_univ_three]; norm_num
    rw [dualKernelSVRObj_apply, hlin, hquad]
    norm_num
  have hstrong : dualKernelSVRObj (Xmat * Xmatᵀ) y μStar =
      primalMatrixSVRObj Xmat y C α wStar bStar := by rw [hdual_val, hprimal_val]
  have hμ_max : IsMaxOn (dualKernelSVRObj (Xmat * Xmatᵀ) y) (dualSVRFeasibleSet 3 C α) μStar :=
    fun μ hμ ↦ (dualKernelSVRObj_le_primalMatrixSVRObj hα Xmat y wStar bStar hμ).trans_eq
      hstrong.symm
  have hw_min :
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ primalMatrixSVRObj Xmat y C α p.1 p.2)
        Set.univ (wStar, bStar) :=
    fun p _ ↦ hstrong.symm.trans_le
      (dualKernelSVRObj_le_primalMatrixSVRObj hα Xmat y p.1 p.2 hμ_feas)
  exact ⟨Xmat, y, C, α, wStar, bStar, μStar, hC, hα, hw_ne, hμ_feas, hμ_max, hw_min, hstrong,
    hw_rec, mem_libsvmDualFeasibleSet_posNeg hμ_feas,
    (isMaxOn_dualKernelSVRObj_iff_libsvm (Xmat * Xmatᵀ) y).mp hμ_max,
    (dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg (Xmat * Xmatᵀ) y μStar).symm.trans hstrong⟩

end RescalingAndWitness

end Papers.arxiv_2212_09178
