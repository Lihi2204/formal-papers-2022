module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayatola Dramé, Ameth Ndiaye,
   Abdoul Salam Diallo, "2-Ruled Hypersurfaces in a Walker 4-Manifold", arXiv:2212.02121,
   https://arxiv.org/abs/2212.02121, DOI: https://doi.org/10.22190/FUMI221202005D. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02121.FundamentalForms

/-!
# Mean Curvature and Minimality of 2-Ruled Walker Hypersurfaces

This module proves the mean curvature and minimality characterizations (Theorems 3.4, 3.9, 3.14
and Corollaries 3.5, 3.10, 3.15; `\label{eq3.17}`–`\label{eq3.18}`, `\label{eq4.7}`–
`\label{eq4.8}`, `\label{eq5.7}`–`\label{eq5.8}`) for `2`-ruled hypersurfaces of type-1, type-2,
and type-3 in a strict Walker `4`-manifold `(U, g_f)`.

## Main declarations

- `Papers.«arxiv-2212.02121».ruledMeanNumerType1`,
  `Papers.«arxiv-2212.02121».ruledMeanNumerType1Orth`,
  `Papers.«arxiv-2212.02121».ruledMeanNumerType1_eq_orth`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv_type1`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv_type1_eq_zero_iff`,
  `Papers.«arxiv-2212.02121».isMinimalWalkerHypersurfaceOn_type1_iff`,
  `Papers.«arxiv-2212.02121».isMinimalWalkerHypersurfaceOn_type1_orth_iff`
- `Papers.«arxiv-2212.02121».ruledMeanNumerType2`,
  `Papers.«arxiv-2212.02121».ruledMeanNumerType2Orth`,
  `Papers.«arxiv-2212.02121».ruledMeanNumerType2_eq_orth`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv_type2`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv_type2_eq_zero_iff`,
  `Papers.«arxiv-2212.02121».isMinimalWalkerHypersurfaceOn_type2_iff`,
  `Papers.«arxiv-2212.02121».isMinimalWalkerHypersurfaceOn_type2_orth_iff`
- `Papers.«arxiv-2212.02121».ruledMeanNumerType3`,
  `Papers.«arxiv-2212.02121».ruledMeanNumerType3Orth`,
  `Papers.«arxiv-2212.02121».ruledMeanNumerType3_eq_orth`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv_type3`,
  `Papers.«arxiv-2212.02121».walkerMeanCurv_type3_eq_zero_iff`,
  `Papers.«arxiv-2212.02121».isMinimalWalkerHypersurfaceOn_type3_iff`,
  `Papers.«arxiv-2212.02121».ruledDetType3_eq_zero_of_orth`,
  `Papers.«arxiv-2212.02121».det_walkerFirstFundForm_type3_eq_zero_of_orth`,
  `Papers.«arxiv-2212.02121».not_isMinimalWalkerHypersurfaceOn_type3_of_orth`

## Source correspondence

- `main.tex` (`arXiv:2212.02121`, Section 3):
  - Theorem 3.4 (`\label{eq3.17}`), Corollary 3.5 (`\label{eq3.18}`):
    `walkerMeanCurv_type1_eq_zero_iff`, `isMinimalWalkerHypersurfaceOn_type1_iff`,
    `isMinimalWalkerHypersurfaceOn_type1_orth_iff`.
  - Theorem 3.9 (`\label{eq4.7}`), Corollary 3.10 (`\label{eq4.8}`):
    `walkerMeanCurv_type2_eq_zero_iff`, `isMinimalWalkerHypersurfaceOn_type2_iff`,
    `isMinimalWalkerHypersurfaceOn_type2_orth_iff`.
  - Theorem 3.14 (`\label{eq5.7}`), Corollary 3.15 (`\label{eq5.8}`):
    `walkerMeanCurv_type3_eq_zero_iff`, `isMinimalWalkerHypersurfaceOn_type3_iff`,
    `ruledMeanNumerType3_eq_orth`, `ruledDetType3_eq_zero_of_orth`,
    `det_walkerFirstFundForm_type3_eq_zero_of_orth`,
    `not_isMinimalWalkerHypersurfaceOn_type3_of_orth`.

## Formalization notes

- In `\label{eq3.17}`, `\label{eq3.18}`, `\label{eq4.7}`, `\label{eq4.8}`, `\label{eq5.7}`, and
  `\label{eq5.8}`, minor subscript typos in the preprint (`u₂ β'₂`, `u₂ γ'₄`, `f₄ γ₄² G₃`,
  `h₃`/`h₄` for `f₃`/`f₄`) are corrected via `ruledH11`–`ruledH33`.
- Non-vanishing of `ruledNormFactor` (`A ≠ 0`) follows automatically from non-degeneracy
  (`B ≠ 0`, `C ≠ 0`, `D ≠ 0`) via `ruledNormFactor_ne_zero_of_type{1,2,3}`.
- In Corollary 3.15 (`\label{eq5.8}`), orthogonality of type-3 null directors (`e = 0`) forces
  `det[g_{ij}] = D = 2 b c e - a e² = 0` everywhere
  (`det_walkerFirstFundForm_type3_eq_zero_of_orth`), so no `2`-ruled hypersurface of **type-3**
  with orthogonal directors is minimal in the non-degenerate sense
  (`not_isMinimalWalkerHypersurfaceOn_type3_of_orth`), while `ruledMeanNumerType3_eq_orth` records
  the algebraic `e = 0` specialization of the numerator.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_02121

section MeanCurvatureAndMinimality

variable (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ)

/-- Cleared minimality numerator `A · B · trace(S_f)` for a `2`-ruled hypersurface of **type-1**
(`\label{eq3.17}`). -/
def ruledMeanNumerType1 : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  let e := ruledEInner f α β γ u
  (1 - e ^ 2) * ruledUnnormH11 f α β γ u +
    2 * (c * e - b) * ruledUnnormH12 f α β γ u +
    2 * (b * e - c) * ruledUnnormH13 f α β γ u +
    (a - c ^ 2) * ruledUnnormH22 f α β γ u +
    2 * (b * c - a * e) * ruledUnnormH23 f α β γ u +
    (a - b ^ 2) * ruledUnnormH33 f α β γ u

/-- Definitional unfolding of `ruledMeanNumerType1`. -/
theorem ruledMeanNumerType1_def :
    ruledMeanNumerType1 f α β γ u =
      let a := ruledA f α β γ u; let b := ruledB f α β γ u
      let c := ruledC f α β γ u; let e := ruledEInner f α β γ u
      (1 - e ^ 2) * ruledUnnormH11 f α β γ u +
        2 * (c * e - b) * ruledUnnormH12 f α β γ u +
        2 * (b * e - c) * ruledUnnormH13 f α β γ u +
        (a - c ^ 2) * ruledUnnormH22 f α β γ u +
        2 * (b * c - a * e) * ruledUnnormH23 f α β γ u +
        (a - b ^ 2) * ruledUnnormH33 f α β γ u := rfl

/-- Orthogonal specialization (`e = 0`) of `ruledMeanNumerType1` (`\label{eq3.18}`). -/
def ruledMeanNumerType1Orth : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  ruledUnnormH11 f α β γ u -
    2 * b * ruledUnnormH12 f α β γ u -
    2 * c * ruledUnnormH13 f α β γ u +
    (a - c ^ 2) * ruledUnnormH22 f α β γ u +
    2 * b * c * ruledUnnormH23 f α β γ u +
    (a - b ^ 2) * ruledUnnormH33 f α β γ u

/-- Definitional unfolding of `ruledMeanNumerType1Orth`. -/
theorem ruledMeanNumerType1Orth_def :
    ruledMeanNumerType1Orth f α β γ u =
      let a := ruledA f α β γ u
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      ruledUnnormH11 f α β γ u -
        2 * b * ruledUnnormH12 f α β γ u -
        2 * c * ruledUnnormH13 f α β γ u +
        (a - c ^ 2) * ruledUnnormH22 f α β γ u +
        2 * b * c * ruledUnnormH23 f α β γ u +
        (a - b ^ 2) * ruledUnnormH33 f α β γ u := rfl

/-- Reduction of `ruledMeanNumerType1` to `ruledMeanNumerType1Orth` when `e = 0`. -/
theorem ruledMeanNumerType1_eq_orth (he : ruledEInner f α β γ u = 0) :
    ruledMeanNumerType1 f α β γ u = ruledMeanNumerType1Orth f α β γ u := by
  simp only [ruledMeanNumerType1, ruledMeanNumerType1Orth, he]; ring

private lemma trace_inv_smul_sym3_mul_sym3
    (d m00 m01 m02 m11 m12 m22 h00 h01 h02 h11 h12 h22 : ℝ) :
    Matrix.trace ((d⁻¹ • Matrix.of ![![m00, m01, m02], ![m01, m11, m12], ![m02, m12, m22]]) *
      Matrix.of ![![h00, h01, h02], ![h01, h11, h12], ![h02, h12, h22]]) =
      d⁻¹ * (m00 * h00 + 2 * m01 * h01 + 2 * m02 * h02 +
        m11 * h11 + 2 * m12 * h12 + m22 * h22) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  ring

/-- Exact mean curvature formula for a non-degenerate `2`-ruled hypersurface of **type-1**. -/
theorem walkerMeanCurv_type1 {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hB : ruledDetType1 f α β γ u ≠ 0) :
    walkerMeanCurv f (twoRuledMap α β γ) u =
      (1 / 3 : ℝ) * (ruledDetType1 f α β γ u)⁻¹ * (ruledNormFactor f α β γ u)⁻¹ *
        ruledMeanNumerType1 f α β γ u := by
  have hA : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type1 f α β γ ht1 hu hB
  rw [walkerMeanCurv_def, walkerShapeOp_def,
    inv_walkerFirstFundForm_type1 f α β γ ht1 hu hB,
    walkerSecondFundForm_twoRuledMap f ((ht1.1 u hu).of_le (by decide))
      ((ht1.2.1 u hu).of_le (by decide)) ((ht1.2.2.1 u hu).of_le (by decide)),
    trace_inv_smul_sym3_mul_sym3]
  simp only [ruledMeanNumerType1, ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def,
    ruledH23_def, ruledH33_def, ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def,
    ruledUnnormH22_def, ruledUnnormH23_def, ruledUnnormH33_def]
  field_simp [hB, hA]

/-- **Theorem 3.4 (`\label{eq3.17}`)**: a non-degenerate `2`-ruled hypersurface of **type-1** is
minimal at `u` (`H_f(u) = 0`) if and only if `ruledMeanNumerType1 f α β γ u = 0`. -/
theorem walkerMeanCurv_type1_eq_zero_iff {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hB : ruledDetType1 f α β γ u ≠ 0) :
    walkerMeanCurv f (twoRuledMap α β γ) u = 0 ↔ ruledMeanNumerType1 f α β γ u = 0 := by
  have hA : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type1 f α β γ ht1 hu hB
  rw [walkerMeanCurv_type1 f α β γ ht1 hu hB]
  simp [hB, hA]

/-- **Theorem 3.4 (`\label{eq3.17}`)**: a non-degenerate `2`-ruled hypersurface of **type-1** on
`U` (`B ≠ 0` everywhere on `U`) is minimal on `U` if and only if
`ruledMeanNumerType1 f α β γ u = 0` for all `u ∈ U`. -/
theorem isMinimalWalkerHypersurfaceOn_type1_iff {U : Set (Fin 3 → ℝ)}
    (ht1 : IsTwoRuledType1 f α β γ U) (hB : ∀ u ∈ U, ruledDetType1 f α β γ u ≠ 0) :
    IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∀ u ∈ U, ruledMeanNumerType1 f α β γ u = 0 := by
  refine ⟨fun hm u hu ↦ ?_, fun h0 u hu ↦ ?_⟩
  · rw [← walkerMeanCurv_type1_eq_zero_iff f α β γ ht1 hu (hB u hu)]
    exact (hm u hu).2
  · refine ⟨?_, ?_⟩
    · rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type1 f α β γ ht1 hu]
      exact hB u hu
    · rw [walkerMeanCurv_type1_eq_zero_iff f α β γ ht1 hu (hB u hu)]
      exact h0 u hu

private lemma ruledEInner_eq_zero_of_orth {U : Set (Fin 3 → ℝ)}
    (horth : IsOrthogonalDirectors f α β γ U) {u : Fin 3 → ℝ} (hu : u ∈ U) :
    ruledEInner f α β γ u = 0 := by
  have h := horth u hu
  rw [walkerBilin_eq] at h
  rw [ruledEInner_def]; dsimp only
  linear_combination h

/-- **Corollary 3.5 (`\label{eq3.18}`)**: when `β` and `γ` are orthogonal (`e = 0`), a
non-degenerate `2`-ruled hypersurface of **type-1** (`B ≠ 0` on `U`) is minimal on `U` if and only
if `ruledMeanNumerType1Orth f α β γ u = 0` for all `u ∈ U`. -/
theorem isMinimalWalkerHypersurfaceOn_type1_orth_iff {U : Set (Fin 3 → ℝ)}
    (ht1 : IsTwoRuledType1 f α β γ U) (horth : IsOrthogonalDirectors f α β γ U)
    (hB : ∀ u ∈ U, ruledDetType1 f α β γ u ≠ 0) :
    IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∀ u ∈ U, ruledMeanNumerType1Orth f α β γ u = 0 := by
  rw [isMinimalWalkerHypersurfaceOn_type1_iff f α β γ ht1 hB]
  refine forall₂_congr fun u hu ↦ ?_
  rw [ruledMeanNumerType1_eq_orth f α β γ u (ruledEInner_eq_zero_of_orth f α β γ horth hu)]

/-- Cleared minimality numerator `A · C · trace(S_f)` for a `2`-ruled hypersurface of **type-2**
(`\label{eq4.7}`). -/
def ruledMeanNumerType2 : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  let e := ruledEInner f α β γ u
  (1 - e ^ 2) * ruledUnnormH11 f α β γ u +
    2 * (c * e + b) * ruledUnnormH12 f α β γ u +
    2 * (b * e + c) * ruledUnnormH13 f α β γ u +
    (-a - c ^ 2) * ruledUnnormH22 f α β γ u +
    2 * (b * c - a * e) * ruledUnnormH23 f α β γ u +
    (-a - b ^ 2) * ruledUnnormH33 f α β γ u

/-- Definitional unfolding of `ruledMeanNumerType2`. -/
theorem ruledMeanNumerType2_def :
    ruledMeanNumerType2 f α β γ u =
      let a := ruledA f α β γ u; let b := ruledB f α β γ u
      let c := ruledC f α β γ u; let e := ruledEInner f α β γ u
      (1 - e ^ 2) * ruledUnnormH11 f α β γ u +
        2 * (c * e + b) * ruledUnnormH12 f α β γ u +
        2 * (b * e + c) * ruledUnnormH13 f α β γ u +
        (-a - c ^ 2) * ruledUnnormH22 f α β γ u +
        2 * (b * c - a * e) * ruledUnnormH23 f α β γ u +
        (-a - b ^ 2) * ruledUnnormH33 f α β γ u := rfl

/-- Orthogonal specialization (`e = 0`) of `ruledMeanNumerType2` (`\label{eq4.8}`). -/
def ruledMeanNumerType2Orth : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  ruledUnnormH11 f α β γ u +
    2 * b * ruledUnnormH12 f α β γ u +
    2 * c * ruledUnnormH13 f α β γ u +
    (-a - c ^ 2) * ruledUnnormH22 f α β γ u +
    2 * b * c * ruledUnnormH23 f α β γ u +
    (-a - b ^ 2) * ruledUnnormH33 f α β γ u

/-- Definitional unfolding of `ruledMeanNumerType2Orth`. -/
theorem ruledMeanNumerType2Orth_def :
    ruledMeanNumerType2Orth f α β γ u =
      let a := ruledA f α β γ u
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      ruledUnnormH11 f α β γ u +
        2 * b * ruledUnnormH12 f α β γ u +
        2 * c * ruledUnnormH13 f α β γ u +
        (-a - c ^ 2) * ruledUnnormH22 f α β γ u +
        2 * b * c * ruledUnnormH23 f α β γ u +
        (-a - b ^ 2) * ruledUnnormH33 f α β γ u := rfl

/-- Reduction of `ruledMeanNumerType2` to `ruledMeanNumerType2Orth` when `e = 0`. -/
theorem ruledMeanNumerType2_eq_orth (he : ruledEInner f α β γ u = 0) :
    ruledMeanNumerType2 f α β γ u = ruledMeanNumerType2Orth f α β γ u := by
  simp only [ruledMeanNumerType2, ruledMeanNumerType2Orth, he]; ring

/-- Exact mean curvature formula for a non-degenerate `2`-ruled hypersurface of **type-2**. -/
theorem walkerMeanCurv_type2 {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hC : ruledDetType2 f α β γ u ≠ 0) :
    walkerMeanCurv f (twoRuledMap α β γ) u =
      (1 / 3 : ℝ) * (ruledDetType2 f α β γ u)⁻¹ * (ruledNormFactor f α β γ u)⁻¹ *
        ruledMeanNumerType2 f α β γ u := by
  have hA : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type2 f α β γ ht2 hu hC
  rw [walkerMeanCurv_def, walkerShapeOp_def,
    inv_walkerFirstFundForm_type2 f α β γ ht2 hu hC,
    walkerSecondFundForm_twoRuledMap f ((ht2.1 u hu).of_le (by decide))
      ((ht2.2.1 u hu).of_le (by decide)) ((ht2.2.2.1 u hu).of_le (by decide)),
    trace_inv_smul_sym3_mul_sym3]
  simp only [ruledMeanNumerType2, ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def,
    ruledH23_def, ruledH33_def, ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def,
    ruledUnnormH22_def, ruledUnnormH23_def, ruledUnnormH33_def]
  field_simp [hC, hA]

/-- **Theorem 3.9 (`\label{eq4.7}`)**: a non-degenerate `2`-ruled hypersurface of **type-2** is
minimal at `u` (`H_f(u) = 0`) if and only if `ruledMeanNumerType2 f α β γ u = 0`. -/
theorem walkerMeanCurv_type2_eq_zero_iff {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hC : ruledDetType2 f α β γ u ≠ 0) :
    walkerMeanCurv f (twoRuledMap α β γ) u = 0 ↔ ruledMeanNumerType2 f α β γ u = 0 := by
  have hA : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type2 f α β γ ht2 hu hC
  rw [walkerMeanCurv_type2 f α β γ ht2 hu hC]
  simp [hC, hA]

/-- **Theorem 3.9 (`\label{eq4.7}`)**: a non-degenerate `2`-ruled hypersurface of **type-2** on
`U` (`C ≠ 0` everywhere on `U`) is minimal on `U` if and only if
`ruledMeanNumerType2 f α β γ u = 0` for all `u ∈ U`. -/
theorem isMinimalWalkerHypersurfaceOn_type2_iff {U : Set (Fin 3 → ℝ)}
    (ht2 : IsTwoRuledType2 f α β γ U) (hC : ∀ u ∈ U, ruledDetType2 f α β γ u ≠ 0) :
    IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∀ u ∈ U, ruledMeanNumerType2 f α β γ u = 0 := by
  refine ⟨fun hm u hu ↦ ?_, fun h0 u hu ↦ ?_⟩
  · rw [← walkerMeanCurv_type2_eq_zero_iff f α β γ ht2 hu (hC u hu)]
    exact (hm u hu).2
  · refine ⟨?_, ?_⟩
    · rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type2 f α β γ ht2 hu]
      exact hC u hu
    · rw [walkerMeanCurv_type2_eq_zero_iff f α β γ ht2 hu (hC u hu)]
      exact h0 u hu

/-- **Corollary 3.10 (`\label{eq4.8}`)**: when `β` and `γ` are orthogonal (`e = 0`), a
non-degenerate `2`-ruled hypersurface of **type-2** (`C ≠ 0` on `U`) is minimal on `U` if and only
if `ruledMeanNumerType2Orth f α β γ u = 0` for all `u ∈ U`. -/
theorem isMinimalWalkerHypersurfaceOn_type2_orth_iff {U : Set (Fin 3 → ℝ)}
    (ht2 : IsTwoRuledType2 f α β γ U) (horth : IsOrthogonalDirectors f α β γ U)
    (hC : ∀ u ∈ U, ruledDetType2 f α β γ u ≠ 0) :
    IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∀ u ∈ U, ruledMeanNumerType2Orth f α β γ u = 0 := by
  rw [isMinimalWalkerHypersurfaceOn_type2_iff f α β γ ht2 hC]
  refine forall₂_congr fun u hu ↦ ?_
  rw [ruledMeanNumerType2_eq_orth f α β γ u (ruledEInner_eq_zero_of_orth f α β γ horth hu)]

/-- Cleared minimality numerator `A · D · trace(S_f)` for a `2`-ruled hypersurface of **type-3**
(`\label{eq5.7}`). -/
def ruledMeanNumerType3 : ℝ :=
  let a := ruledA f α β γ u
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  let e := ruledEInner f α β γ u;
  -e ^ 2 * ruledUnnormH11 f α β γ u +
    2 * c * e * ruledUnnormH12 f α β γ u +
    2 * b * e * ruledUnnormH13 f α β γ u -
    c ^ 2 * ruledUnnormH22 f α β γ u +
    2 * (b * c - a * e) * ruledUnnormH23 f α β γ u -
    b ^ 2 * ruledUnnormH33 f α β γ u

/-- Definitional unfolding of `ruledMeanNumerType3`. -/
theorem ruledMeanNumerType3_def :
    ruledMeanNumerType3 f α β γ u =
      let a := ruledA f α β γ u; let b := ruledB f α β γ u
      let c := ruledC f α β γ u; let e := ruledEInner f α β γ u;
      -e ^ 2 * ruledUnnormH11 f α β γ u +
        2 * c * e * ruledUnnormH12 f α β γ u +
        2 * b * e * ruledUnnormH13 f α β γ u -
        c ^ 2 * ruledUnnormH22 f α β γ u +
        2 * (b * c - a * e) * ruledUnnormH23 f α β γ u -
        b ^ 2 * ruledUnnormH33 f α β γ u := rfl

/-- Orthogonal specialization (`e = 0`) of `ruledMeanNumerType3` (`\label{eq5.8}`). -/
def ruledMeanNumerType3Orth : ℝ :=
  let b := ruledB f α β γ u
  let c := ruledC f α β γ u
  2 * b * c * ruledUnnormH23 f α β γ u -
    c ^ 2 * ruledUnnormH22 f α β γ u -
    b ^ 2 * ruledUnnormH33 f α β γ u

/-- Definitional unfolding of `ruledMeanNumerType3Orth`. -/
theorem ruledMeanNumerType3Orth_def :
    ruledMeanNumerType3Orth f α β γ u =
      let b := ruledB f α β γ u
      let c := ruledC f α β γ u
      2 * b * c * ruledUnnormH23 f α β γ u -
        c ^ 2 * ruledUnnormH22 f α β γ u -
        b ^ 2 * ruledUnnormH33 f α β γ u := rfl

/-- **Corollary 3.15 (`\label{eq5.8}`)**: algebraic reduction of `ruledMeanNumerType3` at
`e = 0`. -/
theorem ruledMeanNumerType3_eq_orth (he : ruledEInner f α β γ u = 0) :
    ruledMeanNumerType3 f α β γ u = ruledMeanNumerType3Orth f α β γ u := by
  simp only [ruledMeanNumerType3, ruledMeanNumerType3Orth, he]; ring

/-- Exact mean curvature formula for a non-degenerate `2`-ruled hypersurface of **type-3**. -/
theorem walkerMeanCurv_type3 {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hD : ruledDetType3 f α β γ u ≠ 0) :
    walkerMeanCurv f (twoRuledMap α β γ) u =
      (1 / 3 : ℝ) * (ruledDetType3 f α β γ u)⁻¹ * (ruledNormFactor f α β γ u)⁻¹ *
        ruledMeanNumerType3 f α β γ u := by
  have hA : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type3 f α β γ ht3 hu hD
  rw [walkerMeanCurv_def, walkerShapeOp_def,
    inv_walkerFirstFundForm_type3 f α β γ ht3 hu hD,
    walkerSecondFundForm_twoRuledMap f ((ht3.1 u hu).of_le (by decide))
      ((ht3.2.1 u hu).of_le (by decide)) ((ht3.2.2.1 u hu).of_le (by decide)),
    trace_inv_smul_sym3_mul_sym3]
  simp only [ruledMeanNumerType3, ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def,
    ruledH23_def, ruledH33_def, ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def,
    ruledUnnormH22_def, ruledUnnormH23_def, ruledUnnormH33_def]
  field_simp [hD, hA]; ring

/-- **Theorem 3.14 (`\label{eq5.7}`)**: a non-degenerate `2`-ruled hypersurface of **type-3** is
minimal at `u` (`H_f(u) = 0`) if and only if `ruledMeanNumerType3 f α β γ u = 0`. -/
theorem walkerMeanCurv_type3_eq_zero_iff {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hD : ruledDetType3 f α β γ u ≠ 0) :
    walkerMeanCurv f (twoRuledMap α β γ) u = 0 ↔ ruledMeanNumerType3 f α β γ u = 0 := by
  have hA : ruledNormFactor f α β γ u ≠ 0 :=
    ruledNormFactor_ne_zero_of_type3 f α β γ ht3 hu hD
  rw [walkerMeanCurv_type3 f α β γ ht3 hu hD]
  simp [hD, hA]

/-- **Theorem 3.14 (`\label{eq5.7}`)**: a non-degenerate `2`-ruled hypersurface of **type-3** on
`U` (`D ≠ 0` everywhere on `U`) is minimal on `U` if and only if
`ruledMeanNumerType3 f α β γ u = 0` for all `u ∈ U`. -/
theorem isMinimalWalkerHypersurfaceOn_type3_iff {U : Set (Fin 3 → ℝ)}
    (ht3 : IsTwoRuledType3 f α β γ U) (hD : ∀ u ∈ U, ruledDetType3 f α β γ u ≠ 0) :
    IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∀ u ∈ U, ruledMeanNumerType3 f α β γ u = 0 := by
  refine ⟨fun hm u hu ↦ ?_, fun h0 u hu ↦ ?_⟩
  · rw [← walkerMeanCurv_type3_eq_zero_iff f α β γ ht3 hu (hD u hu)]
    exact (hm u hu).2
  · refine ⟨?_, ?_⟩
    · rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type3 f α β γ ht3 hu]
      exact hD u hu
    · rw [walkerMeanCurv_type3_eq_zero_iff f α β γ ht3 hu (hD u hu)]
      exact h0 u hu

/-- For orthogonal director curves (`e = 0`), the type-3 metric determinant polynomial `D`
vanishes on `U` (`\label{eq5.6)}`, `\label{eq5.8}`). -/
theorem ruledDetType3_eq_zero_of_orth {U : Set (Fin 3 → ℝ)}
    (horth : IsOrthogonalDirectors f α β γ U) {u : Fin 3 → ℝ} (hu : u ∈ U) :
    ruledDetType3 f α β γ u = 0 := by
  rw [ruledDetType3_def, ruledEInner_eq_zero_of_orth f α β γ horth hu]
  ring

/-- **Corollary 3.15 (`\label{eq5.8}`, metric degeneracy)**: when `β` and `γ` are orthogonal
(`e = 0`), every `2`-ruled hypersurface of **type-3** has degenerate induced metric
`det[g_{ij}] = 0` everywhere on `U`. -/
theorem det_walkerFirstFundForm_type3_eq_zero_of_orth {U : Set (Fin 3 → ℝ)}
    (ht3 : IsTwoRuledType3 f α β γ U) (horth : IsOrthogonalDirectors f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u).det = 0 := by
  rw [det_walkerFirstFundForm_type3 f α β γ ht3 hu]
  exact ruledDetType3_eq_zero_of_orth f α β γ horth hu

/-- **Corollary 3.15 (`\label{eq5.8}`, non-existence of orthogonal minimal type-3
hypersurfaces)**: when `β` and `γ` are orthogonal (`e = 0`) on a nonempty domain `U`, no
`2`-ruled hypersurface of **type-3** satisfies `IsMinimalWalkerHypersurfaceOn` on `U`. -/
theorem not_isMinimalWalkerHypersurfaceOn_type3_of_orth {U : Set (Fin 3 → ℝ)}
    (ht3 : IsTwoRuledType3 f α β γ U) (horth : IsOrthogonalDirectors f α β γ U)
    (hne : U.Nonempty) :
    ¬ IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U := by
  intro hm
  rcases hne with ⟨u, hu⟩
  exact (hm u hu).1 (det_walkerFirstFundForm_type3_eq_zero_of_orth f α β γ ht3 horth hu)

end MeanCurvatureAndMinimality

end Papers.arxiv_2212_02121
