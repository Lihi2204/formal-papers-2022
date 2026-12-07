/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v4), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03614.GeneralizedPencil

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Generalized Rayleigh Quotients, Courant–Fischer Bounds, and Loewner Order

Variational theory for symmetric definite real matrix pencils: the generalized Rayleigh quotient
`(x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)`, min-max and max-min Courant–Fischer characterizations,
eigenspace prefix/suffix bracketing subspaces, multiplicative eigenvalue bounds, spectral ratio
estimates, equivalence between Loewner order `B ≤ Bt` and `\Lambda(B, Bt) \subset (0, 1]`, and
the `2 \times 2` indefinite-error non-necessity counterexample.

## Main declarations

- **Generalized Rayleigh quotients and Courant–Fischer**:
  `Papers.arxiv_2212_03614.rayleighPencil`,
  `Papers.arxiv_2212_03614.rayleighPencil_pullback_cfcSqrtInv`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_eq_minMaxFunctional`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_eq_maxMinFunctional`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_zero_le_rayleighPencil`,
  `Papers.arxiv_2212_03614.rayleighPencil_le_pencilEigenvalues_last`,
  `Papers.arxiv_2212_03614.exists_prefix_suffix_eigenspaces`.
- **Multiplicative and Loewner spectral bounds**:
  `Papers.arxiv_2212_03614.pencilEigenvalues_le_mul`,
  `Papers.arxiv_2212_03614.mul_le_pencilEigenvalues`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_div_bounds`,
  `Papers.arxiv_2212_03614.loewner_iff_pencilSpectrum_subset_Ioc`,
  `Papers.arxiv_2212_03614.loewner_imp_pencilEigenvalues_le`.
- **Indefinite-error non-necessity counterexample**:
  `Papers.arxiv_2212_03614.indefinite_error_example`,
  `Papers.arxiv_2212_03614.indefinite_error_eigenvalues_le`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v4`), Section 3.2:
- Courant–Fischer variational framework: `rayleighPencil`,
  `pencilEigenvalues_eq_minMaxFunctional`, `pencilEigenvalues_eq_maxMinFunctional`.
- `\label{th:eig_bounds}`, `\label{eq: ineq1}`, `\label{eq: ineq2}`,
  `\label{eq:eig_pert_bounds_mass}`: `pencilEigenvalues_le_mul`, `mul_le_pencilEigenvalues`,
  `pencilEigenvalues_div_bounds`.
- `\label{cor:equivalence_conditions}` and Loewner order definition:
  `loewner_iff_pencilSpectrum_subset_Ioc`, `loewner_imp_pencilEigenvalues_le`.
- `\label{ex: indefinite_error}`: `indefinite_error_example`, `indefinite_error_eigenvalues_le`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2212_03614

section CourantFischerAndLoewner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pencilNormalized_one (A B : Matrix ι ι ℝ) :
    Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ) =
      (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by
  simp only [Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq ι] in
/-- The generalized Rayleigh quotient `(x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)` of a real pencil
`(A, B)`. -/
def rayleighPencil (A B : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)

omit [DecidableEq ι] in
/-- Definitional unfolding of `rayleighPencil`. -/
theorem rayleighPencil_def (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    rayleighPencil A B x = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x) := by rfl

omit [DecidableEq ι] in
@[simp, grind =]
theorem rayleighPencil_zero (A B : Matrix ι ι ℝ) : rayleighPencil A B 0 = 0 := by
  simp [rayleighPencil_def]

omit [DecidableEq ι] in
/-- Scaling a vector by a nonzero scalar preserves `rayleighPencil`. -/
theorem rayleighPencil_smul (A B : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    rayleighPencil A B (c • x) = rayleighPencil A B x := by
  rw [rayleighPencil_def, rayleighPencil_def, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

private noncomputable def cfcSqrtInvEquiv {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun y := (CFC.sqrt B)⁻¹ *ᵥ y
  invFun x := CFC.sqrt B *ᵥ x
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _
  left_inv y := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB.posDef_cfcSqrt.2,
      Matrix.one_mulVec]
  right_inv x := by
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB.posDef_cfcSqrt.2,
      Matrix.one_mulVec]

/-- Pulling back `rayleighPencil A B` by `B^{-1/2}` yields `Matrix.rayleighQuotient` of the
normalized symmetric matrix `B^{-1/2} A B^{-1/2}`. -/
theorem rayleighPencil_pullback_cfcSqrtInv (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (y : ι → ℝ) :
    rayleighPencil A B ((CFC.sqrt B)⁻¹ *ᵥ y) =
      Matrix.rayleighQuotient (Matrix.pencilNormalized A B 1) y := by
  let R := CFC.sqrt B
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm.inv).eq
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hdot_mulVec : ∀ (M : Matrix ι ι ℝ) (v w : ι → ℝ),
      (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := fun M v w ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hnum : (R⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ (R⁻¹ *ᵥ y)) =
      y ⬝ᵥ (Matrix.pencilNormalized A B 1 *ᵥ y) := by
    rw [pencilNormalized_one, hdot_mulVec]
    simp only [hR_inv_symm, Matrix.mulVec_mulVec, Matrix.mul_assoc, R]
  have hden : (R⁻¹ *ᵥ y) ⬝ᵥ (B *ᵥ (R⁻¹ *ᵥ y)) = y ⬝ᵥ y := by
    have hR_det : IsUnit R.det := hB.posDef_cfcSqrt.2
    rw [← hR_sq, hdot_mulVec, hR_inv_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc R⁻¹ (R * R) R⁻¹, Matrix.mul_assoc R R R⁻¹,
      Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one,
      Matrix.nonsing_inv_mul R hR_det, Matrix.one_mulVec]
  rw [rayleighPencil_def, Matrix.rayleighQuotient_def, hnum, hden]

/-- **Courant–Fischer min-max characterization** for `pencilEigenvalues A B hA hB k`. -/
theorem pencilEigenvalues_eq_minMaxFunctional {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A B hA hB k =
      Matrix.minMaxFunctional (rayleighPencil A B) (k.1 + 1) := by
  let S := Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ)
  have hS : S.IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B 1
  rw [pencilEigenvalues_def, hS.eigenvaluesInc_eq_minMaxFunctional k,
    ← Matrix.minMaxSubspaceFunctional_top (rayleighPencil A B),
    ← LinearMap.range_eq_top.mpr (cfcSqrtInvEquiv hB).surjective,
    Matrix.minMaxSubspaceFunctional_range (rayleighPencil A B) (cfcSqrtInvEquiv hB).injective]
  congr 1
  exact funext fun y ↦ (rayleighPencil_pullback_cfcSqrtInv A hB y).symm

/-- **Courant–Fischer max-min characterization** for `pencilEigenvalues A B hA hB k`. -/
theorem pencilEigenvalues_eq_maxMinFunctional {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A B hA hB k =
      Matrix.maxMinFunctional (rayleighPencil A B) (Fintype.card ι - k.1) := by
  let S := Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ)
  have hS : S.IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B 1
  rw [pencilEigenvalues_def, hS.eigenvaluesInc_eq_maxMinFunctional k,
    ← Matrix.maxMinSubspaceFunctional_top (rayleighPencil A B),
    ← LinearMap.range_eq_top.mpr (cfcSqrtInvEquiv hB).surjective,
    Matrix.maxMinSubspaceFunctional_range (rayleighPencil A B) (cfcSqrtInvEquiv hB).injective]
  congr 1
  exact funext fun y ↦ (rayleighPencil_pullback_cfcSqrtInv A hB y).symm

/-- Every generalized Rayleigh quotient of `(A, B)` is at least `\lambda_1(A, B)`. -/
theorem pencilEigenvalues_zero_le_rayleighPencil [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    pencilEigenvalues A B hA hB ⟨0, Fintype.card_pos⟩ ≤ rayleighPencil A B x := by
  let y := CFC.sqrt B *ᵥ x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (fun v ↦ (CFC.sqrt B)⁻¹ *ᵥ v) h0
    simpa only [y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB.posDef_cfcSqrt.2,
      Matrix.one_mulVec, Matrix.mulVec_zero] using h1
  have hx_eq : x = (CFC.sqrt B)⁻¹ *ᵥ y := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB.posDef_cfcSqrt.2,
      Matrix.one_mulVec]
  rw [hx_eq, rayleighPencil_pullback_cfcSqrtInv A hB y, pencilEigenvalues_def]
  exact (Matrix.isHermitian_pencilNormalized
    (Matrix.isHermitian_iff_isSymm.mpr hA) B 1).eigenvaluesInc_zero_le_rayleighQuotient hy

/-- Every generalized Rayleigh quotient of `(A, B)` is at most `\lambda_n(A, B)`. -/
theorem rayleighPencil_le_pencilEigenvalues_last [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    rayleighPencil A B x ≤
      pencilEigenvalues A B hA hB
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hneg := pencilEigenvalues_zero_le_rayleighPencil hA.neg hB hx
  rw [pencilEigenvalues_neg hA hB, show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)).rev =
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Fin.ext (by simp)] at hneg
  have hray : rayleighPencil (-A) B x = -rayleighPencil A B x := by
    simp only [rayleighPencil_def, Matrix.neg_mulVec, dotProduct_neg, neg_div]
  rw [hray] at hneg
  linarith

omit [DecidableEq ι] in
private lemma bddBelow_rayleighPencil {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    BddBelow {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ rayleighPencil A B x = r} := by
  classical
  by_cases hne : Nonempty ι
  · exact ⟨pencilEigenvalues A B hA hB ⟨0, Fintype.card_pos⟩,
      fun _ ⟨x, hx, hr⟩ ↦ hr ▸ pencilEigenvalues_zero_le_rayleighPencil hA hB hx⟩
  · exact ⟨0, fun _ ⟨x, hx, _⟩ ↦ by
      rw [not_nonempty_iff] at hne; exact (hx (Subsingleton.elim x 0)).elim⟩

omit [DecidableEq ι] in
private lemma bddAbove_rayleighPencil {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    BddAbove {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ rayleighPencil A B x = r} := by
  classical
  by_cases hne : Nonempty ι
  · exact ⟨pencilEigenvalues A B hA hB
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
      fun _ ⟨x, hx, hr⟩ ↦ hr ▸ rayleighPencil_le_pencilEigenvalues_last hA hB hx⟩
  · exact ⟨0, fun _ ⟨x, hx, _⟩ ↦ by
      rw [not_nonempty_iff] at hne; exact (hx (Subsingleton.elim x 0)).elim⟩

private lemma pencilEigenvalues_le_of_subspace {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) {F : Submodule ℝ (ι → ℝ)} (hFdim : Module.finrank ℝ F = k.1 + 1)
    {M : ℝ} (hM : ∀ x ∈ F, x ≠ 0 → rayleighPencil A B x ≤ M) :
    pencilEigenvalues A B hA hB k ≤ M := by
  have hFne : ∃ x ∈ F, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (show F ≠ ⊥ from fun hb ↦ by
      rw [hb, finrank_bot] at hFdim; omega)
  obtain ⟨x₀, hx₀F, hx₀⟩ := hFne
  have hsup_le : Matrix.subspaceSupNonZero (rayleighPencil A B) F ≤ M :=
    csSup_le ⟨_, x₀, hx₀F, hx₀, rfl⟩ fun _ ⟨x, hxF, hx, hr⟩ ↦ hr ▸ hM x hxF hx
  have hbdd : BddBelow {r : ℝ | ∃ G : Submodule ℝ (ι → ℝ),
      Module.finrank ℝ G = k.1 + 1 ∧ Matrix.subspaceSupNonZero (rayleighPencil A B) G = r} := by
    obtain ⟨m, hm⟩ := bddBelow_rayleighPencil hA hB
    refine ⟨m, fun _ ⟨G, hGdim, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨y, hyG, hy⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (show G ≠ ⊥ from fun hb ↦ by
        rw [hb, finrank_bot] at hGdim; omega)
    obtain ⟨M_G, hMG⟩ := bddAbove_rayleighPencil hA hB
    have hbddG : BddAbove {r : ℝ | ∃ z ∈ G, z ≠ 0 ∧ rayleighPencil A B z = r} :=
      ⟨M_G, fun _ ⟨z, _, hz, hrz⟩ ↦ hrz ▸ hMG ⟨z, hz, rfl⟩⟩
    exact (hm ⟨y, hy, rfl⟩).trans (le_csSup hbddG ⟨y, hyG, hy, rfl⟩)
  rw [pencilEigenvalues_eq_minMaxFunctional hA hB k, Matrix.minMaxFunctional_def]
  exact (csInf_le hbdd ⟨F, hFdim, rfl⟩).trans hsup_le

private lemma le_pencilEigenvalues_of_subspace {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) {F : Submodule ℝ (ι → ℝ)}
    (hFdim : Module.finrank ℝ F = Fintype.card ι - k.1)
    {m : ℝ} (hm : ∀ x ∈ F, x ≠ 0 → m ≤ rayleighPencil A B x) :
    m ≤ pencilEigenvalues A B hA hB k := by
  have hk := k.isLt
  have hFne : ∃ x ∈ F, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (show F ≠ ⊥ from fun hb ↦ by
      rw [hb, finrank_bot] at hFdim; omega)
  obtain ⟨x₀, hx₀F, hx₀⟩ := hFne
  have hle_inf : m ≤ Matrix.subspaceInfNonZero (rayleighPencil A B) F :=
    le_csInf ⟨_, x₀, hx₀F, hx₀, rfl⟩ fun _ ⟨x, hxF, hx, hr⟩ ↦ hr ▸ hm x hxF hx
  have hbdd : BddAbove {r : ℝ | ∃ G : Submodule ℝ (ι → ℝ),
      Module.finrank ℝ G = Fintype.card ι - k.1 ∧
        Matrix.subspaceInfNonZero (rayleighPencil A B) G = r} := by
    obtain ⟨M, hM⟩ := bddAbove_rayleighPencil hA hB
    refine ⟨M, fun _ ⟨G, hGdim, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨y, hyG, hy⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (show G ≠ ⊥ from fun hb ↦ by
        rw [hb, finrank_bot] at hGdim; omega)
    obtain ⟨m_G, hmG⟩ := bddBelow_rayleighPencil hA hB
    have hbddG : BddBelow {r : ℝ | ∃ z ∈ G, z ≠ 0 ∧ rayleighPencil A B z = r} :=
      ⟨m_G, fun _ ⟨z, _, hz, hrz⟩ ↦ hrz ▸ hmG ⟨z, hz, rfl⟩⟩
    exact (csInf_le hbddG ⟨y, hyG, hy, rfl⟩).trans (hM ⟨y, hy, rfl⟩)
  rw [pencilEigenvalues_eq_maxMinFunctional hA hB k, Matrix.maxMinFunctional_def]
  exact hle_inf.trans (le_csSup hbdd ⟨F, hFdim, rfl⟩)

private lemma span_quad_of_injective {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    {u : Fin (Fintype.card ι) → (ι → ℝ)}
    (hortho : ∀ j k, u j ⬝ᵥ B *ᵥ u k = if j = k then 1 else 0)
    (heig : ∀ k, Matrix.IsPencilEigenpair A B (pencilEigenvalues A B hA hB k) (u k))
    {r : ℕ} {e : Fin r → Fin (Fintype.card ι)} (he : Function.Injective e)
    {x : ι → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range (u ∘ e))) :
    ∃ c : Fin r → ℝ,
      x ⬝ᵥ B *ᵥ x = ∑ i : Fin r, (c i) ^ 2 ∧
      x ⬝ᵥ A *ᵥ x = ∑ i : Fin r, pencilEigenvalues A B hA hB (e i) * (c i) ^ 2 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  refine ⟨c, ?_, ?_⟩
  · rw [Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    have hterm : ∀ j : Fin r,
        u (e i) ⬝ᵥ B *ᵥ (c j • u (e j)) = if j = i then c i else 0 := fun j ↦ by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hortho]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, he.ne (Ne.symm hji)]
    calc
      c i * ∑ j : Fin r, u (e i) ⬝ᵥ B *ᵥ (c j • u (e j))
        = c i * ∑ j : Fin r, if j = i then c i else 0 := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (c i) ^ 2 := by simp [sq]
  · rw [Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    have hterm : ∀ j : Fin r,
        u (e i) ⬝ᵥ A *ᵥ (c j • u (e j)) =
          if j = i then pencilEigenvalues A B hA hB (e i) * c i else 0 := fun j ↦ by
      rw [Matrix.mulVec_smul, dotProduct_smul, (Matrix.isPencilEigenpair_iff.mp (heig (e j))).2,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hortho]
      by_cases hji : j = i
      · subst hji; simp [mul_comm]
      · simp [hji, he.ne (Ne.symm hji)]
    calc
      c i * ∑ j : Fin r, u (e i) ⬝ᵥ A *ᵥ (c j • u (e j))
        = c i * ∑ j : Fin r, if j = i then pencilEigenvalues A B hA hB (e i) * c i else 0 := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = pencilEigenvalues A B hA hB (e i) * (c i) ^ 2 := by simp [sq]; ring

/-- Existence of complementary Courant–Fischer prefix and suffix eigenspaces of dimensions
`k + 1` and `card ι - k` for any symmetric definite pencil `(A, B)`. -/
theorem exists_prefix_suffix_eigenspaces {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    ∃ (Flo Fhi : Submodule ℝ (ι → ℝ)),
      Module.finrank ℝ Flo = k.1 + 1 ∧
      Module.finrank ℝ Fhi = Fintype.card ι - k.1 ∧
      (∀ x ∈ Flo, x ≠ 0 → rayleighPencil A B x ≤ pencilEigenvalues A B hA hB k) ∧
      (∀ x ∈ Fhi, x ≠ 0 → pencilEigenvalues A B hA hB k ≤ rayleighPencil A B x) := by
  obtain ⟨u, hortho, heig, hlin, _⟩ := exists_pencilEigenpairs_basis hA hB
  let e_lo : Fin (k.1 + 1) → Fin (Fintype.card ι) := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 k.isLt⟩
  have he_lo_inj : Function.Injective e_lo :=
    fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (Fintype.card ι) ↦ x.1) h)
  let e_hi : Fin (Fintype.card ι - k.1) → Fin (Fintype.card ι) :=
    fun i ↦ ⟨k.1 + i.1, by have hi := i.2; omega⟩
  have he_hi_inj : Function.Injective e_hi := fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let Flo := Submodule.span ℝ (Set.range (u ∘ e_lo))
  let Fhi := Submodule.span ℝ (Set.range (u ∘ e_hi))
  refine ⟨Flo, Fhi, ?_, ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card (hlin.comp e_lo he_lo_inj), Fintype.card_fin]
  · rw [finrank_span_eq_card (hlin.comp e_hi he_hi_inj), Fintype.card_fin]
  · intro x hx hx0
    obtain ⟨c, hcB, hcA⟩ := span_quad_of_injective hA hB hortho heig he_lo_inj hx
    have hposB : 0 < x ⬝ᵥ B *ᵥ x := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx0
    rw [rayleighPencil_def, div_le_iff₀ hposB, hcA, hcB, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pencilEigenvalues_mono hA hB (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.2))
  · intro x hx hx0
    obtain ⟨c, hcB, hcA⟩ := span_quad_of_injective hA hB hortho heig he_hi_inj hx
    have hposB : 0 < x ⬝ᵥ B *ᵥ x := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx0
    rw [rayleighPencil_def, le_div_iff₀ hposB, hcA, hcB, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pencilEigenvalues_mono hA hB (Fin.mk_le_mk.mpr (Nat.le_add_right k.1 i.1))

omit [DecidableEq ι] in
private lemma rayleighPencil_mul_eq {A B C : Matrix ι ι ℝ} (hC : C.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    rayleighPencil A B x = rayleighPencil A C x * rayleighPencil C B x := by
  have hposC : x ⬝ᵥ C *ᵥ x ≠ 0 := by
    simpa only [star_trivial] using (hC.dotProduct_mulVec_pos hx).ne'
  simp only [rayleighPencil_def]
  rw [div_mul_div_cancel₀ hposC]

omit [DecidableEq ι] in
private lemma rayleighPencil_pos_of_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < rayleighPencil A B x := by
  refine div_pos ?_ ?_
  · simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
  · simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx

/-- **Multiplicative upper generalized-eigenvalue bounds** for symmetric positive-definite matrices
`A, B, C`: `\lambda_k(A, B) \leq \lambda_k(A, C) \lambda_n(C, B)` and
`\lambda_k(A, B) \leq \lambda_n(A, C) \lambda_k(C, B)`. -/
theorem pencilEigenvalues_le_mul [Nonempty ι] {A B C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
      pencilEigenvalues A C hA.isHermitian.isSymm hC k *
        pencilEigenvalues C B hC.isHermitian.isSymm hB
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
    pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
      pencilEigenvalues A C hA.isHermitian.isSymm hC
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        pencilEigenvalues C B hC.isHermitian.isSymm hB k := by
  have hA' := hA.isHermitian.isSymm
  have hB' := hB.isHermitian.isSymm
  have hC' := hC.isHermitian.isSymm
  obtain ⟨FloAC, -, hdimAC, -, hleAC, -⟩ := exists_prefix_suffix_eigenspaces hA' hC k
  obtain ⟨FloCB, -, hdimCB, -, hleCB, -⟩ := exists_prefix_suffix_eigenspaces hC' hB k
  constructor
  · refine pencilEigenvalues_le_of_subspace hA' hB k hdimAC fun x hx hx0 ↦ ?_
    rw [rayleighPencil_mul_eq hC hx0]
    exact mul_le_mul (hleAC x hx hx0) (rayleighPencil_le_pencilEigenvalues_last hC' hB hx0)
      (rayleighPencil_pos_of_posDef hC hB hx0).le
      (posDef_pencilEigenvalues_pos hA hC k).le
  · refine pencilEigenvalues_le_of_subspace hA' hB k hdimCB fun x hx hx0 ↦ ?_
    rw [rayleighPencil_mul_eq hC hx0]
    exact mul_le_mul (rayleighPencil_le_pencilEigenvalues_last hA' hC hx0) (hleCB x hx hx0)
      (rayleighPencil_pos_of_posDef hC hB hx0).le
      (posDef_pencilEigenvalues_pos hA hC _).le

/-- **Multiplicative lower generalized-eigenvalue bounds** for symmetric positive-definite matrices
`A, B, C`: `\lambda_k(A, C) \lambda_1(C, B) \leq \lambda_k(A, B)` and
`\lambda_1(A, C) \lambda_k(C, B) \leq \lambda_k(A, B)`. -/
theorem mul_le_pencilEigenvalues [Nonempty ι] {A B C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A C hA.isHermitian.isSymm hC k *
        pencilEigenvalues C B hC.isHermitian.isSymm hB ⟨0, Fintype.card_pos⟩ ≤
      pencilEigenvalues A B hA.isHermitian.isSymm hB k ∧
    pencilEigenvalues A C hA.isHermitian.isSymm hC ⟨0, Fintype.card_pos⟩ *
        pencilEigenvalues C B hC.isHermitian.isSymm hB k ≤
      pencilEigenvalues A B hA.isHermitian.isSymm hB k := by
  have hA' := hA.isHermitian.isSymm
  have hB' := hB.isHermitian.isSymm
  have hC' := hC.isHermitian.isSymm
  obtain ⟨-, FhiAC, -, hdimAC, -, hgeAC⟩ := exists_prefix_suffix_eigenspaces hA' hC k
  obtain ⟨-, FhiCB, -, hdimCB, -, hgeCB⟩ := exists_prefix_suffix_eigenspaces hC' hB k
  constructor
  · refine le_pencilEigenvalues_of_subspace hA' hB k hdimAC fun x hx hx0 ↦ ?_
    rw [rayleighPencil_mul_eq hC hx0]
    exact mul_le_mul (hgeAC x hx hx0) (pencilEigenvalues_zero_le_rayleighPencil hC' hB hx0)
      (posDef_pencilEigenvalues_pos hC hB _).le (rayleighPencil_pos_of_posDef hA hC hx0).le
  · refine le_pencilEigenvalues_of_subspace hA' hB k hdimCB fun x hx hx0 ↦ ?_
    rw [rayleighPencil_mul_eq hC hx0]
    exact mul_le_mul (pencilEigenvalues_zero_le_rayleighPencil hA' hC hx0) (hgeCB x hx hx0)
      (posDef_pencilEigenvalues_pos hC hB k).le (rayleighPencil_pos_of_posDef hA hC hx0).le

/-- Two-sided eigenvalue ratio estimate under metric replacement `B ↦ Bt`:
`\lambda_1(B, Bt) \leq \lambda_k(A, Bt) / \lambda_k(A, B) \leq \lambda_n(B, Bt)`. -/
theorem pencilEigenvalues_div_bounds [Nonempty ι] {A B Bt : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBt : Bt.PosDef) (k : Fin (Fintype.card ι)) :
    pencilEigenvalues B Bt hB.isHermitian.isSymm hBt ⟨0, Fintype.card_pos⟩ ≤
      pencilEigenvalues A Bt hA.isHermitian.isSymm hBt k /
        pencilEigenvalues A B hA.isHermitian.isSymm hB k ∧
    pencilEigenvalues A Bt hA.isHermitian.isSymm hBt k /
        pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
      pencilEigenvalues B Bt hB.isHermitian.isSymm hBt
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hpos := posDef_pencilEigenvalues_pos hA hB k
  have hlo := (mul_le_pencilEigenvalues hA hBt hB k).1
  have hhi := (pencilEigenvalues_le_mul hA hBt hB k).1
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith),
    (div_le_iff₀ hpos).mpr (hhi.trans_eq (mul_comm _ _))⟩

/-- Equivalence between `0 \preceq Bt - B`, Loewner ordering `B \preceq Bt`, and spectral
enclosure `\Lambda(B, Bt) \subset (0, 1]` for symmetric positive-definite matrices `B` and
`Bt`. -/
theorem loewner_iff_pencilSpectrum_subset_Ioc {B Bt : Matrix ι ι ℝ}
    (hB : B.PosDef) (hBt : Bt.PosDef) :
    ((Bt - B).PosSemidef ↔ B ≤ Bt) ∧
      (B ≤ Bt ↔ pencilSpectrum B Bt ⊆ Complex.ofReal '' Set.Ioc 0 1) := by
  refine ⟨Matrix.le_iff.symm, ?_⟩
  by_cases hne : Nonempty ι
  · constructor
    · intro hBBt _ hmem
      rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hB.isHermitian.isSymm hBt] at hmem
      obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hmem
      refine ⟨pencilEigenvalues B Bt hB.isHermitian.isSymm hBt k,
        ⟨posDef_pencilEigenvalues_pos hB hBt k, ?_⟩, rfl⟩
      obtain ⟨u, _, heig, -, -⟩ := exists_pencilEigenpairs_basis hB.isHermitian.isSymm hBt
      have hposBt : 0 < u k ⬝ᵥ Bt *ᵥ u k := by
        simpa only [star_trivial] using hBt.dotProduct_mulVec_pos (heig k).ne_zero
      have hdiff : 0 ≤ u k ⬝ᵥ (Bt - B) *ᵥ u k := by
        simpa only [star_trivial] using (Matrix.le_iff.mp hBBt).dotProduct_mulVec_nonneg (u k)
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
      rw [(heig k).eq_rayleigh_div_of_posDef hBt]
      exact (div_le_one hposBt).mpr hdiff
    · intro hsub
      rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hBt.isHermitian.sub hB.isHermitian) ?_
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have hlast :
            pencilEigenvalues B Bt hB.isHermitian.isSymm hBt
              ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 1 := by
          have hmem :
              ((pencilEigenvalues B Bt hB.isHermitian.isSymm hBt
                ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : ℝ) : ℂ) ∈
                pencilSpectrum B Bt := by
            rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hB.isHermitian.isSymm hBt]
            exact ⟨_, ⟨_, rfl⟩, rfl⟩
          obtain ⟨r, hr, hcr⟩ := hsub hmem
          exact Complex.ofReal_injective hcr ▸ hr.2
        have hray := (rayleighPencil_le_pencilEigenvalues_last hB.isHermitian.isSymm hBt hx).trans
          hlast
        have hposBt : 0 < x ⬝ᵥ Bt *ᵥ x := by
          simpa only [star_trivial] using hBt.dotProduct_mulVec_pos hx
        rw [rayleighPencil_def, div_le_one hposBt] at hray
        simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hray
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have h0 : Bt - B = 0 := Subsingleton.elim _ _
    constructor
    · intro _ _ hmem
      exfalso
      rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hB.isHermitian.isSymm hBt] at hmem
      obtain ⟨_, ⟨k, _⟩, _⟩ := hmem
      exact absurd k.isLt (by simp [Fintype.card_eq_zero])
    · intro _; rw [Matrix.le_iff, h0]; exact Matrix.PosSemidef.zero

/-- **Loewner monotonicity of generalized eigenvalues**: if `A, B, Bt` are symmetric positive
definite with `B \preceq Bt`, then `\lambda_k(A, Bt) \leq \lambda_k(A, B)` for all `k`. -/
theorem loewner_imp_pencilEigenvalues_le {A B Bt : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBt : Bt.PosDef) (hBBt : B ≤ Bt)
    (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A Bt hA.isHermitian.isSymm hBt k ≤
      pencilEigenvalues A B hA.isHermitian.isSymm hB k := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k.1) k.2)
  have hsub := (loewner_iff_pencilSpectrum_subset_Ioc hB hBt).2.mp hBBt
  have hmem :
      ((pencilEigenvalues B Bt hB.isHermitian.isSymm hBt
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : ℝ) : ℂ) ∈
        pencilSpectrum B Bt := by
    rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hB.isHermitian.isSymm hBt]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  obtain ⟨r, hr, hcr⟩ := hsub hmem
  have hle1 :
      pencilEigenvalues B Bt hB.isHermitian.isSymm hBt
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ 1 :=
    Complex.ofReal_injective hcr ▸ hr.2
  have hpos := posDef_pencilEigenvalues_pos hA hB k
  exact (pencilEigenvalues_le_mul hA hBt hB k).1.trans
    (mul_le_of_le_one_right hpos.le hle1)

private lemma finTwo_offDiagOne_posDef :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hsum : star x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) *ᵥ x =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Concrete `2 \times 2` example showing `B \preceq Bt` is sufficient but not necessary for
`\lambda_k(A, Bt) \leq \lambda_k(A, B)`: taking `A = 6 I`, `B = [[2, 1], [1, 2]]`, and
`Bt = diag(3, 2)` yields an indefinite error `E = Bt - B` with `\lambda_1(E) = (1 - \sqrt{5})/2 < 0`
and `\lambda_2(E) = (1 + \sqrt{5})/2 > 0`, yet `(\lambda_1(A, B), \lambda_2(A, B)) = (2, 6)`
and `(\lambda_1(A, Bt), \lambda_2(A, Bt)) = (2, 3)`. -/
theorem indefinite_error_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let Bt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (3 : ℝ) else 2
    ∃ (hA : A.PosDef) (hB : B.PosDef) (hBt : Bt.PosDef),
      pencilEigenvalues A B hA.isHermitian.isSymm hB 0 = 2 ∧
      pencilEigenvalues A B hA.isHermitian.isSymm hB 1 = 6 ∧
      pencilEigenvalues A Bt hA.isHermitian.isSymm hBt 0 = 2 ∧
      pencilEigenvalues A Bt hA.isHermitian.isSymm hBt 1 = 3 ∧
      pencilEigenvalues (Bt - B) 1 (hBt.isHermitian.sub hB.isHermitian).isSymm
        Matrix.PosDef.one 0 = (1 - Real.sqrt 5) / 2 ∧
      pencilEigenvalues (Bt - B) 1 (hBt.isHermitian.sub hB.isHermitian).isSymm
        Matrix.PosDef.one 1 = (1 + Real.sqrt 5) / 2 ∧
      ¬ (Bt - B).PosSemidef ∧ ¬ (B - Bt).PosSemidef := by
  intro A B Bt
  have hA : A.PosDef := (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
    (by norm_num : (0 : ℝ) < 6)
  have hB : B.PosDef := finTwo_offDiagOne_posDef
  have hBt : Bt.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6_mul : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (Real.sqrt 6)⁻¹ else
      if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
  have hU : Matrix.IsPencilEigenbasis A B U ![2, 6] := by
    refine Matrix.isPencilEigenbasis_of_mulVec_cols ?_ fun j ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, B, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> field_simp <;>
        linarith [hs6_sq, hs2_sq, hs6_mul, hs2_mul]
    · fin_cases j <;> ext i <;> fin_cases i <;>
        simp [U, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  let Ut : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i ↦ if i = 0 then (Real.sqrt 3)⁻¹ else (Real.sqrt 2)⁻¹
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hUt : Matrix.IsPencilEigenbasis A Bt Ut ![2, 3] := by
    refine Matrix.isPencilEigenbasis_of_mulVec_cols ?_ fun j ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ut, Bt, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith
    · fin_cases j <;> ext i <;> fin_cases i <;>
        simp [Ut, A, Bt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  let s5 := Real.sqrt 5
  let n1 := Real.sqrt (4 + (1 + s5) ^ 2)
  let n2 := Real.sqrt (4 + (1 - s5) ^ 2)
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 2 / n1 else (1 + s5) / n1)
    else (if i = 0 then 2 / n2 else (1 - s5) / n2)
  have hn1_sq : n1 ^ 2 = 4 + (1 + s5) ^ 2 := Real.sq_sqrt (by positivity)
  have hn2_sq : n2 ^ 2 = 4 + (1 - s5) ^ 2 := Real.sq_sqrt (by positivity)
  have hn1_pos : 0 < n1 := Real.sqrt_pos.mpr (by positivity)
  have hn2_pos : 0 < n2 := Real.sqrt_pos.mpr (by positivity)
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hV : Matrix.IsPencilEigenbasis (Bt - B) 1 V ![(1 - s5) / 2, (1 + s5) / 2] := by
    refine Matrix.isPencilEigenbasis_of_mulVec_cols ?_ fun j ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      · field_simp; linarith [hn1_sq]
      · field_simp; ring_nf; rw [hs5_sq]; norm_num
      · field_simp; ring_nf; rw [hs5_sq]; norm_num
      · field_simp; linarith [hn2_sq]
    · fin_cases j <;> ext i <;> fin_cases i <;>
        simp [V, Bt, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · field_simp; ring
      · field_simp; ring_nf; rw [hs5_sq]; norm_num
      · field_simp; ring
      · field_simp; ring_nf; rw [hs5_sq]; norm_num
  have hU_m : Monotone (![2, 6] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
  have hUt_m : Monotone (![2, 3] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
  have hV_m : Monotone (![(1 - s5) / 2, (1 + s5) / 2] : Fin 2 → ℝ) := fun a b hab ↦ by
    have hs5_nonneg : 0 ≤ s5 := Real.sqrt_nonneg 5
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact le_rfl | (simp; linarith)
  have hE : (Bt - B).IsSymm := (hBt.isHermitian.sub hB.isHermitian).isSymm
  have hc1 : Fin.cast (Fintype.card_fin 2) (1 : Fin (Fintype.card (Fin 2))) = 1 :=
    Fin.ext (by simp)
  refine ⟨hA, hB, hBt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Fin.cast_refl] using
      pencilEigenvalues_eq_of_isPencilEigenbasis hU hU_m hA.isHermitian.isSymm hB 0
  · simpa [hc1] using
      pencilEigenvalues_eq_of_isPencilEigenbasis hU hU_m hA.isHermitian.isSymm hB 1
  · simpa [Fin.cast_refl] using
      pencilEigenvalues_eq_of_isPencilEigenbasis hUt hUt_m hA.isHermitian.isSymm hBt 0
  · simpa [hc1] using
      pencilEigenvalues_eq_of_isPencilEigenbasis hUt hUt_m hA.isHermitian.isSymm hBt 1
  · simpa [Fin.cast_refl, s5] using
      pencilEigenvalues_eq_of_isPencilEigenbasis hV hV_m hE Matrix.PosDef.one 0
  · simpa [hc1, s5] using
      pencilEigenvalues_eq_of_isPencilEigenbasis hV hV_m hE Matrix.PosDef.one 1
  · intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg ![1, 2]
    simp [Bt, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
    linarith
  · intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [Bt, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
    linarith

/-- Eigenvalue-ordering corollary of `indefinite_error_example`: `B ≤ Bt` is sufficient but not
necessary for `\lambda_k(A, Bt) \leq \lambda_k(A, B)` for all `k`. -/
theorem indefinite_error_eigenvalues_le :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let Bt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (3 : ℝ) else 2
    ∃ (hA : A.PosDef) (hB : B.PosDef) (hBt : Bt.PosDef),
      (∀ k : Fin 2,
        pencilEigenvalues A Bt hA.isHermitian.isSymm hBt k ≤
          pencilEigenvalues A B hA.isHermitian.isSymm hB k) ∧
      ¬ (Bt - B).PosSemidef ∧ ¬ (B - Bt).PosSemidef := by
  obtain ⟨hA, hB, hBt, h0, h1, ht0, ht1, -, -, hnot1, hnot2⟩ := indefinite_error_example
  refine ⟨hA, hB, hBt, fun k ↦ ?_, hnot1, hnot2⟩
  fin_cases k
  · change pencilEigenvalues _ _ _ _ 0 ≤ pencilEigenvalues _ _ _ _ 0; linarith
  · change pencilEigenvalues _ _ _ _ 1 ≤ pencilEigenvalues _ _ _ _ 1; linarith

end CourantFischerAndLoewner

end Papers.arxiv_2212_03614
