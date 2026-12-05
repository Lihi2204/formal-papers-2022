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

public import Papers.arxiv_2212_02121.TwoRuledDefs

/-!
# First and Second Fundamental Forms and Flatness Characterization for 2-Ruled Hypersurfaces

This module computes the explicit first fundamental form matrices `[g_{ij}]` (`\label{eq3.9}`,
`\label{eq4.4}`, `\label{eq5.4}`), determinants (`\label{eq3.12}`, `\label{eq4.6}`,
`\label{eq5.6)}`), inverse matrices `[g^{ij}]` (`\label{eq3.11}`, `\label{eq4.5}`,
`\label{eq5.5}`), and second fundamental form matrices `[h_{ij}]` (`\label{eq3.13}`,
`\label{eq3.14}`) for `2`-ruled hypersurfaces of type-1, type-2, and type-3 in a Walker
`4`-manifold `(U, g_f)`. It then proves the flatness theorems for constant `f` (Corollaries 3.3,
3.8, and 3.13, `\label{eq3.15}`–`\label{eq3.16}`) and the sharp non-flatness characterization
`K_f ≠ 0 ↔ det[h_{ij}] ≠ 0` (repairing Theorems 3.2, 3.7, and 3.12).

## Main declarations

- `Papers.«arxiv-2212.02121».walkerFirstFundForm_type1`,
  `Papers.«arxiv-2212.02121».walkerFirstFundForm_type2`,
  `Papers.«arxiv-2212.02121».walkerFirstFundForm_type3`
- `Papers.«arxiv-2212.02121».det_walkerFirstFundForm_type1`,
  `Papers.«arxiv-2212.02121».det_walkerFirstFundForm_type2`,
  `Papers.«arxiv-2212.02121».det_walkerFirstFundForm_type3`
- `Papers.«arxiv-2212.02121».ruledNormFactor_type1_eq`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_type2_eq`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_type3_eq`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_ne_zero_of_type1`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_ne_zero_of_type2`,
  `Papers.«arxiv-2212.02121».ruledNormFactor_ne_zero_of_type3`,
  `Papers.«arxiv-2212.02121».ruledDetType1_nonpos_of_orth`
- `Papers.«arxiv-2212.02121».inv_walkerFirstFundForm_type1`,
  `Papers.«arxiv-2212.02121».inv_walkerFirstFundForm_type2`,
  `Papers.«arxiv-2212.02121».inv_walkerFirstFundForm_type3`
- `Papers.«arxiv-2212.02121».ruledH11`, `Papers.«arxiv-2212.02121».ruledH12`,
  `Papers.«arxiv-2212.02121».ruledH13`, `Papers.«arxiv-2212.02121».ruledDirSecondForm_def`,
  `Papers.«arxiv-2212.02121».ruledH22`, `Papers.«arxiv-2212.02121».ruledH23`,
  `Papers.«arxiv-2212.02121».ruledH33`,
  `Papers.«arxiv-2212.02121».walkerSecondFundForm_twoRuledMap`,
  `Papers.«arxiv-2212.02121».ruledH22_mul_ruledH33_sub_sq`
- `Papers.«arxiv-2212.02121».walkerSecondFundForm_twoRuledMap_of_const`,
  `Papers.«arxiv-2212.02121».isFlatWalkerHypersurfaceOn_type1_of_const`,
  `Papers.«arxiv-2212.02121».isFlatWalkerHypersurfaceOn_type2_of_const`,
  `Papers.«arxiv-2212.02121».isFlatWalkerHypersurfaceOn_type3_of_const`,
  `Papers.«arxiv-2212.02121».walkerGaussCurv_ne_zero_iff`,
  `Papers.«arxiv-2212.02121».isNonFlat_type1_iff`,
  `Papers.«arxiv-2212.02121».isNonFlat_type2_iff`,
  `Papers.«arxiv-2212.02121».isNonFlat_type3_iff`

## Source correspondence

- `main.tex` (`arXiv:2212.02121`, Section 3):
  - `\label{eq3.9}`, `\label{eq3.11}`, `\label{eq3.12}`: `walkerFirstFundForm_type1`,
    `det_walkerFirstFundForm_type1`, `ruledNormFactor_type1_eq`,
    `inv_walkerFirstFundForm_type1`, `ruledDetType1_nonpos_of_orth`.
  - `\label{eq3.13}`, `\label{eq3.14}`: `ruledH11`–`ruledH33`, `ruledDirSecondForm_def`,
    `walkerSecondFundForm_twoRuledMap`.
  - Corollaries 3.3, 3.8, 3.13 (`\label{eq3.15}`–`\label{eq3.16}`):
    `walkerSecondFundForm_twoRuledMap_of_const`,
    `isFlatWalkerHypersurfaceOn_type1_of_const`,
    `isFlatWalkerHypersurfaceOn_type2_of_const`,
    `isFlatWalkerHypersurfaceOn_type3_of_const`.
  - Theorems 3.2, 3.7, 3.12 (repaired non-flatness): `walkerGaussCurv_ne_zero_iff`,
    `isNonFlat_type1_iff`, `isNonFlat_type2_iff`, `isNonFlat_type3_iff`.
  - `\label{eq4.4}`–`\label{eq4.6}`: `walkerFirstFundForm_type2`,
    `det_walkerFirstFundForm_type2`, `ruledNormFactor_type2_eq`,
    `inv_walkerFirstFundForm_type2`.
  - `\label{eq5.4}`–`\label{eq5.6)}`: `walkerFirstFundForm_type3`,
    `det_walkerFirstFundForm_type3`, `ruledNormFactor_type3_eq`,
    `inv_walkerFirstFundForm_type3`.

## Formalization notes

- In `\label{eq3.14}`, `ruledH11` squares `(α'₃ + u₂ β'₃ + u₃ γ'₃)²` and `(α'₄ + u₂ β'₄ + u₃ γ'₄)²`
  (omitted in the preprint), retains the full pairing `g_f(W, N)` in `h₁₁, h₁₂, h₁₃`, uses `+` in
  `α'₄ + u₂ β'₄ + u₃ γ'₄` in `h₁₂`, and divides by `A = √|2 G₁ G₃ + 2 G₂ G₄ + 2 f G₃ G₄|`.
- Theorems 3.2, 3.7, and 3.12 claim `det[h_{ij}] ≠ 0` unconditionally when `f` is non-constant;
  `walkerGaussCurv_ne_zero_iff` and `isNonFlat_type1_iff`–`isNonFlat_type3_iff` record the exact
  necessary and sufficient condition `det[h_{ij}] ≠ 0` (see `README.md` for explicit non-constant
  flat counterexamples).
- `ruledDetType1_nonpos_of_orth` shows that for orthogonal type-1 directors (`e = 0`),
  `B = a - b² - c² ≤ 0` everywhere on `U` due to the neutral `(2, 2)` signature of `g_f`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_02121

section FirstFundamentalForms

variable (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ)

private lemma firstFundForm_00_eq (hα : DifferentiableAt ℝ α (u 0))
    (hβ : DifferentiableAt ℝ β (u 0)) (hγ : DifferentiableAt ℝ γ (u 0)) :
    walkerFirstFundForm f (twoRuledMap α β γ) u 0 0 = ruledA f α β γ u := by
  rw [walkerFirstFundForm_apply, coordPartial_zero_twoRuledMap hα hβ hγ, walkerBilin_self]
  simp [ruledA_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma firstFundForm_01_eq (hα : DifferentiableAt ℝ α (u 0))
    (hβ : DifferentiableAt ℝ β (u 0)) (hγ : DifferentiableAt ℝ γ (u 0)) :
    walkerFirstFundForm f (twoRuledMap α β γ) u 0 1 = ruledB f α β γ u := by
  rw [walkerFirstFundForm_apply, coordPartial_zero_twoRuledMap hα hβ hγ,
    coordPartial_one_twoRuledMap, walkerBilin_eq]
  simp [ruledB_def, ruledF_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma firstFundForm_02_eq (hα : DifferentiableAt ℝ α (u 0))
    (hβ : DifferentiableAt ℝ β (u 0)) (hγ : DifferentiableAt ℝ γ (u 0)) :
    walkerFirstFundForm f (twoRuledMap α β γ) u 0 2 = ruledC f α β γ u := by
  rw [walkerFirstFundForm_apply, coordPartial_zero_twoRuledMap hα hβ hγ,
    coordPartial_two_twoRuledMap, walkerBilin_eq]
  simp [ruledC_def, ruledE_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma firstFundForm_12_eq :
    walkerFirstFundForm f (twoRuledMap α β γ) u 1 2 = ruledEInner f α β γ u := by
  rw [walkerFirstFundForm_apply, coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap,
    walkerBilin_eq]
  simp [ruledEInner_def]; ring

private lemma walkerFirstFundForm_of_diag {d11 d22 : ℝ}
    (hα : ContDiffAt ℝ 3 α (u 0)) (hβ : ContDiffAt ℝ 3 β (u 0))
    (hγ : ContDiffAt ℝ 3 γ (u 0))
    (hb : walkerBilin f (twoRuledMap α β γ u) (β (u 0)) (β (u 0)) = d11)
    (hg : walkerBilin f (twoRuledMap α β γ u) (γ (u 0)) (γ (u 0)) = d22) :
    walkerFirstFundForm f (twoRuledMap α β γ) u =
      Matrix.of ![![ruledA f α β γ u, ruledB f α β γ u, ruledC f α β γ u],
        ![ruledB f α β γ u, d11, ruledEInner f α β γ u],
        ![ruledC f α β γ u, ruledEInner f α β γ u, d22]] := by
  have hα' : DifferentiableAt ℝ α (u 0) := hα.differentiableAt (by decide)
  have hβ' : DifferentiableAt ℝ β (u 0) := hβ.differentiableAt (by decide)
  have hγ' : DifferentiableAt ℝ γ (u 0) := hγ.differentiableAt (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact firstFundForm_00_eq f α β γ u hα' hβ' hγ'
  · exact firstFundForm_01_eq f α β γ u hα' hβ' hγ'
  · exact firstFundForm_02_eq f α β γ u hα' hβ' hγ'
  · rw [(isSymm_walkerFirstFundForm f (twoRuledMap α β γ) u).apply]
    exact firstFundForm_01_eq f α β γ u hα' hβ' hγ'
  · rw [walkerFirstFundForm_apply, coordPartial_one_twoRuledMap]; exact hb
  · exact firstFundForm_12_eq f α β γ u
  · rw [(isSymm_walkerFirstFundForm f (twoRuledMap α β γ) u).apply]
    exact firstFundForm_02_eq f α β γ u hα' hβ' hγ'
  · rw [(isSymm_walkerFirstFundForm f (twoRuledMap α β γ) u).apply]
    exact firstFundForm_12_eq f α β γ u
  · rw [walkerFirstFundForm_apply, coordPartial_two_twoRuledMap]; exact hg

/-- Matrix of the first fundamental form `[g_{ij}]` for a `2`-ruled hypersurface of **type-1**
(`\label{eq3.9}`). -/
theorem walkerFirstFundForm_type1 {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    walkerFirstFundForm f (twoRuledMap α β γ) u =
      Matrix.of ![![ruledA f α β γ u, ruledB f α β γ u, ruledC f α β γ u],
        ![ruledB f α β γ u, 1, ruledEInner f α β γ u],
        ![ruledC f α β γ u, ruledEInner f α β γ u, 1]] := by
  rcases ht1 with ⟨hα, hβ, hγ, hdir⟩
  rcases hdir u hu with ⟨hb, hg⟩
  exact walkerFirstFundForm_of_diag f α β γ u (hα u hu) (hβ u hu) (hγ u hu)
    ((mem_walkerSitterSpace_iff f (twoRuledMap α β γ u)).mp hb)
    ((mem_walkerSitterSpace_iff f (twoRuledMap α β γ u)).mp hg)

/-- Determinant `det[g_{ij}] = B` for a `2`-ruled hypersurface of **type-1** (`\label{eq3.12}`). -/
theorem det_walkerFirstFundForm_type1 {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u).det = ruledDetType1 f α β γ u := by
  rw [walkerFirstFundForm_type1 f α β γ ht1 hu, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, ruledDetType1_def]
  ring

/-- Normalization factor `A = √|B|` for a `2`-ruled hypersurface of **type-1**
(`\label{eq3.8}`, `\label{eq3.12}`). -/
theorem ruledNormFactor_type1_eq {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    ruledNormFactor f α β γ u = Real.sqrt |ruledDetType1 f α β γ u| := by
  rw [ruledNormFactor_eq_sqrt_abs_det_firstFundForm f
      ((ht1.1 u hu).differentiableAt (by decide))
      ((ht1.2.1 u hu).differentiableAt (by decide))
      ((ht1.2.2.1 u hu).differentiableAt (by decide)),
    det_walkerFirstFundForm_type1 f α β γ ht1 hu]

/-- Non-vanishing of `ruledNormFactor` for a non-degenerate `2`-ruled hypersurface of
**type-1** (`B ≠ 0`). -/
theorem ruledNormFactor_ne_zero_of_type1 {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hB : ruledDetType1 f α β γ u ≠ 0) :
    ruledNormFactor f α β γ u ≠ 0 := by
  rw [ruledNormFactor_type1_eq f α β γ ht1 hu]
  exact ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hB))

/-- Inverse matrix `[g^{ij}]` of `[g_{ij}]` for a non-degenerate `2`-ruled hypersurface of
**type-1** (`\label{eq3.11}`). -/
theorem inv_walkerFirstFundForm_type1 {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hB : ruledDetType1 f α β γ u ≠ 0) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u)⁻¹ =
      (ruledDetType1 f α β γ u)⁻¹ •
        let a := ruledA f α β γ u
        let b := ruledB f α β γ u
        let c := ruledC f α β γ u
        let e := ruledEInner f α β γ u
        Matrix.of ![![1 - e ^ 2, c * e - b, b * e - c],
          ![c * e - b, a - c ^ 2, b * c - a * e],
          ![b * e - c, b * c - a * e, a - b ^ 2]] := by
  rw [walkerFirstFundForm_type1 f α β γ ht1 hu]
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hB] <;>
    simp only [ruledDetType1_def] <;>
    ring

private lemma walkerBilin_neutralFrame_identity (f : ℝ → ℝ → ℝ) (x z : Fin 4 → ℝ) :
    let E := walkerNeutralFrame f x
    2 * walkerBilin f x z z =
      walkerBilin f x z (E 0) ^ 2 + walkerBilin f x z (E 1) ^ 2 -
        walkerBilin f x z (E 2) ^ 2 - walkerBilin f x z (E 3) ^ 2 := by
  intro E
  rw [walkerBilin_self, walkerBilin_eq, walkerBilin_eq, walkerBilin_eq, walkerBilin_eq]
  simp [E, walkerNeutralFrame_def]
  ring

private lemma exists_nonzero_orth_two (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ) :
    ∃ c₀ c₁ c₂ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      c₀ * p₀ + c₁ * p₁ + c₂ * p₂ = 0 ∧
      c₀ * q₀ + c₁ * q₁ + c₂ * q₂ = 0 := by
  let k₀ := p₁ * q₂ - p₂ * q₁
  let k₁ := p₂ * q₀ - p₀ * q₂
  let k₂ := p₀ * q₁ - p₁ * q₀
  by_cases hk : k₀ ≠ 0 ∨ k₁ ≠ 0 ∨ k₂ ≠ 0
  · exact ⟨k₀, k₁, k₂, hk, by dsimp [k₀, k₁, k₂]; ring, by dsimp [k₀, k₁, k₂]; ring⟩
  · push Not at hk
    rcases hk with ⟨hk₀, hk₁, hk₂⟩
    by_cases hp01 : p₀ ≠ 0 ∨ p₁ ≠ 0
    · refine ⟨-p₁, p₀, 0, ?_, by ring, ?_⟩
      · rcases hp01 with hp₀ | hp₁
        · exact Or.inr (Or.inl hp₀)
        · exact Or.inl (neg_ne_zero.mpr hp₁)
      · dsimp [k₂] at hk₂; linear_combination hk₂
    · push Not at hp01
      rcases hp01 with ⟨hp₀, hp₁⟩
      by_cases hp₂ : p₂ ≠ 0
      · refine ⟨-p₂, 0, p₀, Or.inl (neg_ne_zero.mpr hp₂), by ring, ?_⟩
        dsimp [k₁] at hk₁; linear_combination -hk₁
      · push Not at hp₂
        by_cases hq01 : q₀ ≠ 0 ∨ q₁ ≠ 0
        · refine ⟨-q₁, q₀, 0, ?_, ?_, by ring⟩
          · rcases hq01 with hq₀ | hq₁
            · exact Or.inr (Or.inl hq₀)
            · exact Or.inl (neg_ne_zero.mpr hq₁)
          · simp [hp₀, hp₁]
        · push Not at hq01
          rcases hq01 with ⟨hq₀, hq₁⟩
          exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hp₀], by simp [hq₀]⟩

/-- For any `2`-ruled hypersurface of **type-1** with orthogonal director curves (`e = 0`),
the determinant of the induced metric satisfies `B = a - b² - c² ≤ 0` everywhere on `U`, because a
`3`-dimensional subspace of `(ℝ⁴, g_f)` (neutral signature `(2, 2)`) cannot be positive definite.
-/
theorem ruledDetType1_nonpos_of_orth {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    (horth : IsOrthogonalDirectors f α β γ U) {u : Fin 3 → ℝ} (hu : u ∈ U) :
    ruledDetType1 f α β γ u ≤ 0 := by
  rcases ht1 with ⟨hα, hβ, hγ, hdir⟩
  have hα' : DifferentiableAt ℝ α (u 0) := (hα u hu).differentiableAt (by decide)
  have hβ' : DifferentiableAt ℝ β (u 0) := (hβ u hu).differentiableAt (by decide)
  have hγ' : DifferentiableAt ℝ γ (u 0) := (hγ u hu).differentiableAt (by decide)
  let x := twoRuledMap α β γ u
  let b0 := β (u 0)
  let g0 := γ (u 0)
  let v1 := PseudoEuclidean.coordPartial 0 (twoRuledMap α β γ) u
  let w := v1 - ruledB f α β γ u • b0 - ruledC f α β γ u • g0
  have hw_eq : w = v1 + (-ruledB f α β γ u) • b0 + (-ruledC f α β γ u) • g0 := by
    simp only [w, sub_eq_add_neg, neg_smul]
  rcases hdir u hu with ⟨hb_mem, hg_mem⟩
  have hb0b0 : walkerBilin f x b0 b0 = 1 := (mem_walkerSitterSpace_iff f x).mp hb_mem
  have hg0g0 : walkerBilin f x g0 g0 = 1 := (mem_walkerSitterSpace_iff f x).mp hg_mem
  have hb0g0 : walkerBilin f x b0 g0 = 0 := horth u hu
  have he : ruledEInner f α β γ u = 0 := by
    rw [← firstFundForm_12_eq f α β γ u, walkerFirstFundForm_apply,
      coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap]
    exact hb0g0
  have hv1v1 : walkerBilin f x v1 v1 = ruledA f α β γ u := by
    rw [← firstFundForm_00_eq f α β γ u hα' hβ' hγ', walkerFirstFundForm_apply]
  have hv1b0 : walkerBilin f x v1 b0 = ruledB f α β γ u := by
    rw [← firstFundForm_01_eq f α β γ u hα' hβ' hγ', walkerFirstFundForm_apply,
      coordPartial_one_twoRuledMap]
  have hv1g0 : walkerBilin f x v1 g0 = ruledC f α β γ u := by
    rw [← firstFundForm_02_eq f α β γ u hα' hβ' hγ', walkerFirstFundForm_apply,
      coordPartial_two_twoRuledMap]
  have hwb0 : walkerBilin f x w b0 = 0 := by
    rw [hw_eq]
    simp only [walkerBilin_add_left, walkerBilin_smul_left]
    rw [hv1b0, hb0b0, walkerBilin_comm f x g0 b0, hb0g0]
    ring
  have hwg0 : walkerBilin f x w g0 = 0 := by
    rw [hw_eq]
    simp only [walkerBilin_add_left, walkerBilin_smul_left]
    rw [hv1g0, hb0g0, hg0g0]
    ring
  have hww : walkerBilin f x w w = ruledDetType1 f α β γ u := by
    rw [hw_eq]
    simp only [walkerBilin_add_left, walkerBilin_add_right, walkerBilin_smul_left,
      walkerBilin_smul_right]
    rw [walkerBilin_comm f x b0 v1, walkerBilin_comm f x g0 v1,
      walkerBilin_comm f x g0 b0, hv1v1, hv1b0, hv1g0, hb0b0, hb0g0, hg0g0,
      ruledDetType1_def]
    dsimp only
    rw [he]
    ring
  by_contra hnot
  have hpos : 0 < ruledDetType1 f α β γ u := lt_of_not_ge hnot
  let E := walkerNeutralFrame f x
  obtain ⟨c₀, c₁, c₂, hne, hcE0, hcE1⟩ := exists_nonzero_orth_two
    (walkerBilin f x b0 (E 0)) (walkerBilin f x g0 (E 0)) (walkerBilin f x w (E 0))
    (walkerBilin f x b0 (E 1)) (walkerBilin f x g0 (E 1)) (walkerBilin f x w (E 1))
  let z := c₀ • b0 + c₁ • g0 + c₂ • w
  have hz0 : walkerBilin f x z (E 0) = 0 := by
    dsimp only [z]
    simp only [walkerBilin_add_left, walkerBilin_smul_left]
    exact hcE0
  have hz1 : walkerBilin f x z (E 1) = 0 := by
    dsimp only [z]
    simp only [walkerBilin_add_left, walkerBilin_smul_left]
    exact hcE1
  have hz_nonpos : walkerBilin f x z z ≤ 0 := by
    have hid := walkerBilin_neutralFrame_identity f x z
    dsimp only at hid
    change 2 * walkerBilin f x z z =
      walkerBilin f x z (E 0) ^ 2 + walkerBilin f x z (E 1) ^ 2 -
        walkerBilin f x z (E 2) ^ 2 - walkerBilin f x z (E 3) ^ 2 at hid
    rw [hz0, hz1] at hid
    nlinarith [sq_nonneg (walkerBilin f x z (E 2)), sq_nonneg (walkerBilin f x z (E 3))]
  have hz_pos : 0 < walkerBilin f x z z := by
    have hzz : walkerBilin f x z z = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 * ruledDetType1 f α β γ u := by
      dsimp only [z]
      simp only [walkerBilin_add_left, walkerBilin_add_right, walkerBilin_smul_left,
        walkerBilin_smul_right]
      rw [walkerBilin_comm f x g0 b0, walkerBilin_comm f x b0 w,
        walkerBilin_comm f x g0 w, hb0b0, hg0g0, hb0g0, hwb0, hwg0, hww]
      ring
    rw [hzz]
    rcases hne with hc₀ | hc₁ | hc₂
    · have : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀
      nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁
      nlinarith [sq_nonneg c₀, sq_nonneg c₂]
    · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc₂
      nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  linarith

/-- Matrix of the first fundamental form `[g_{ij}]` for a `2`-ruled hypersurface of **type-2**
(`\label{eq4.4}`). -/
theorem walkerFirstFundForm_type2 {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    walkerFirstFundForm f (twoRuledMap α β γ) u =
      Matrix.of ![![ruledA f α β γ u, ruledB f α β γ u, ruledC f α β γ u],
        ![ruledB f α β γ u, -1, ruledEInner f α β γ u],
        ![ruledC f α β γ u, ruledEInner f α β γ u, -1]] := by
  rcases ht2 with ⟨hα, hβ, hγ, hdir⟩
  rcases hdir u hu with ⟨hb, hg⟩
  exact walkerFirstFundForm_of_diag f α β γ u (hα u hu) (hβ u hu) (hγ u hu)
    ((mem_walkerHyperbolicSpace_iff f (twoRuledMap α β γ u)).mp hb)
    ((mem_walkerHyperbolicSpace_iff f (twoRuledMap α β γ u)).mp hg)

/-- Determinant `det[g_{ij}] = C` for a `2`-ruled hypersurface of **type-2** (`\label{eq4.6}`). -/
theorem det_walkerFirstFundForm_type2 {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u).det = ruledDetType2 f α β γ u := by
  rw [walkerFirstFundForm_type2 f α β γ ht2 hu, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, ruledDetType2_def]
  ring

/-- Normalization factor `A = √|C|` for a `2`-ruled hypersurface of **type-2**
(`\label{eq3.8}`, `\label{eq4.6}`). -/
theorem ruledNormFactor_type2_eq {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    ruledNormFactor f α β γ u = Real.sqrt |ruledDetType2 f α β γ u| := by
  rw [ruledNormFactor_eq_sqrt_abs_det_firstFundForm f
      ((ht2.1 u hu).differentiableAt (by decide))
      ((ht2.2.1 u hu).differentiableAt (by decide))
      ((ht2.2.2.1 u hu).differentiableAt (by decide)),
    det_walkerFirstFundForm_type2 f α β γ ht2 hu]

/-- Non-vanishing of `ruledNormFactor` for a non-degenerate `2`-ruled hypersurface of
**type-2** (`C ≠ 0`). -/
theorem ruledNormFactor_ne_zero_of_type2 {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hC : ruledDetType2 f α β γ u ≠ 0) :
    ruledNormFactor f α β γ u ≠ 0 := by
  rw [ruledNormFactor_type2_eq f α β γ ht2 hu]
  exact ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hC))

/-- Inverse matrix `[g^{ij}]` of `[g_{ij}]` for a non-degenerate `2`-ruled hypersurface of
**type-2** (`\label{eq4.5}`). -/
theorem inv_walkerFirstFundForm_type2 {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hC : ruledDetType2 f α β γ u ≠ 0) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u)⁻¹ =
      (ruledDetType2 f α β γ u)⁻¹ •
        let a := ruledA f α β γ u
        let b := ruledB f α β γ u
        let c := ruledC f α β γ u
        let e := ruledEInner f α β γ u
        Matrix.of ![![1 - e ^ 2, c * e + b, b * e + c],
          ![c * e + b, -a - c ^ 2, b * c - a * e],
          ![b * e + c, b * c - a * e, -a - b ^ 2]] := by
  rw [walkerFirstFundForm_type2 f α β γ ht2 hu]
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hC] <;>
    simp only [ruledDetType2_def] <;>
    ring

/-- Matrix of the first fundamental form `[g_{ij}]` for a `2`-ruled hypersurface of **type-3**
(`\label{eq5.4}`). -/
theorem walkerFirstFundForm_type3 {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    walkerFirstFundForm f (twoRuledMap α β γ) u =
      Matrix.of ![![ruledA f α β γ u, ruledB f α β γ u, ruledC f α β γ u],
        ![ruledB f α β γ u, 0, ruledEInner f α β γ u],
        ![ruledC f α β γ u, ruledEInner f α β γ u, 0]] := by
  rcases ht3 with ⟨hα, hβ, hγ, hdir⟩
  rcases hdir u hu with ⟨hb, hg⟩
  exact walkerFirstFundForm_of_diag f α β γ u (hα u hu) (hβ u hu) (hγ u hu)
    ((mem_walkerLightCone_iff f (twoRuledMap α β γ u)).mp hb)
    ((mem_walkerLightCone_iff f (twoRuledMap α β γ u)).mp hg)

/-- Determinant `det[g_{ij}] = D` for a `2`-ruled hypersurface of **type-3** (`\label{eq5.6)}`). -/
theorem det_walkerFirstFundForm_type3 {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u).det = ruledDetType3 f α β γ u := by
  rw [walkerFirstFundForm_type3 f α β γ ht3 hu, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, ruledDetType3_def]
  ring

/-- Normalization factor `A = √|D|` for a `2`-ruled hypersurface of **type-3**
(`\label{eq3.8}`, `\label{eq5.6)}`). -/
theorem ruledNormFactor_type3_eq {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    ruledNormFactor f α β γ u = Real.sqrt |ruledDetType3 f α β γ u| := by
  rw [ruledNormFactor_eq_sqrt_abs_det_firstFundForm f
      ((ht3.1 u hu).differentiableAt (by decide))
      ((ht3.2.1 u hu).differentiableAt (by decide))
      ((ht3.2.2.1 u hu).differentiableAt (by decide)),
    det_walkerFirstFundForm_type3 f α β γ ht3 hu]

/-- Non-vanishing of `ruledNormFactor` for a non-degenerate `2`-ruled hypersurface of
**type-3** (`D ≠ 0`). -/
theorem ruledNormFactor_ne_zero_of_type3 {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hD : ruledDetType3 f α β γ u ≠ 0) :
    ruledNormFactor f α β γ u ≠ 0 := by
  rw [ruledNormFactor_type3_eq f α β γ ht3 hu]
  exact ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hD))

/-- Inverse matrix `[g^{ij}]` of `[g_{ij}]` for a non-degenerate `2`-ruled hypersurface of
**type-3** (`\label{eq5.5}`). -/
theorem inv_walkerFirstFundForm_type3 {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    {u : Fin 3 → ℝ} (hu : u ∈ U) (hD : ruledDetType3 f α β γ u ≠ 0) :
    (walkerFirstFundForm f (twoRuledMap α β γ) u)⁻¹ =
      (ruledDetType3 f α β γ u)⁻¹ •
        let a := ruledA f α β γ u
        let b := ruledB f α β γ u
        let c := ruledC f α β γ u
        let e := ruledEInner f α β γ u
        Matrix.of ![![-e ^ 2, c * e, b * e],
          ![c * e, -c ^ 2, b * c - a * e],
          ![b * e, b * c - a * e, -b ^ 2]] := by
  rw [walkerFirstFundForm_type3 f α β γ ht3 hu]
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hD] <;>
    simp only [ruledDetType3_def] <;>
    ring

end FirstFundamentalForms

section SecondFundamentalFormsAndFlatness

variable (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (u : Fin 3 → ℝ)

/-- Unnormalized entry `A · h₁₁` of the second fundamental form of `twoRuledMap α β γ`. -/
def ruledUnnormH11 : ℝ :=
  let x := twoRuledMap α β γ u
  let f3 := walkerF3 f x
  let f4 := walkerF4 f x
  let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
  let w11 := deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0)
  let N := ruledNormalVec f α β γ u
  f3 * N 3 * (v1 2) ^ 2 + f4 * N 2 * (v1 3) ^ 2 + walkerBilin f x w11 N

/-- Definitional unfolding of `ruledUnnormH11`. -/
theorem ruledUnnormH11_def :
    ruledUnnormH11 f α β γ u =
      let x := twoRuledMap α β γ u; let f3 := walkerF3 f x; let f4 := walkerF4 f x
      let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
      let w11 := deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0)
      let N := ruledNormalVec f α β γ u
      f3 * N 3 * (v1 2) ^ 2 + f4 * N 2 * (v1 3) ^ 2 + walkerBilin f x w11 N := rfl

/-- Unnormalized entry `A · h₁₂ = A · h₂₁` of the second fundamental form of
`twoRuledMap α β γ`. -/
def ruledUnnormH12 : ℝ :=
  let x := twoRuledMap α β γ u
  let f3 := walkerF3 f x
  let f4 := walkerF4 f x
  let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
  let N := ruledNormalVec f α β γ u
  f3 * β (u 0) 2 * N 3 * v1 2 + f4 * β (u 0) 3 * N 2 * v1 3 +
    walkerBilin f x (deriv β (u 0)) N

/-- Definitional unfolding of `ruledUnnormH12`. -/
theorem ruledUnnormH12_def :
    ruledUnnormH12 f α β γ u =
      let x := twoRuledMap α β γ u; let f3 := walkerF3 f x; let f4 := walkerF4 f x
      let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
      let N := ruledNormalVec f α β γ u
      f3 * β (u 0) 2 * N 3 * v1 2 + f4 * β (u 0) 3 * N 2 * v1 3 +
        walkerBilin f x (deriv β (u 0)) N := rfl

/-- Unnormalized entry `A · h₁₃ = A · h₃₁` of the second fundamental form of
`twoRuledMap α β γ`. -/
def ruledUnnormH13 : ℝ :=
  let x := twoRuledMap α β γ u
  let f3 := walkerF3 f x
  let f4 := walkerF4 f x
  let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
  let N := ruledNormalVec f α β γ u
  f3 * γ (u 0) 2 * N 3 * v1 2 + f4 * γ (u 0) 3 * N 2 * v1 3 +
    walkerBilin f x (deriv γ (u 0)) N

/-- Definitional unfolding of `ruledUnnormH13`. -/
theorem ruledUnnormH13_def :
    ruledUnnormH13 f α β γ u =
      let x := twoRuledMap α β γ u; let f3 := walkerF3 f x; let f4 := walkerF4 f x
      let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
      let N := ruledNormalVec f α β γ u
      f3 * γ (u 0) 2 * N 3 * v1 2 + f4 * γ (u 0) 3 * N 2 * v1 3 +
        walkerBilin f x (deriv γ (u 0)) N := rfl

/-- Unnormalized normal component of the Walker covariant derivative along two director vectors
`v, w`: `f₃ v₂ w₂ N₃ + f₄ v₃ w₃ N₂`. -/
def ruledDirUnnormSecondForm (v w : Fin 4 → ℝ) : ℝ :=
  let x := twoRuledMap α β γ u
  let N := ruledNormalVec f α β γ u
  walkerF3 f x * v 2 * w 2 * N 3 + walkerF4 f x * v 3 * w 3 * N 2

/-- Definitional unfolding of `ruledDirUnnormSecondForm`. -/
theorem ruledDirUnnormSecondForm_def (v w : Fin 4 → ℝ) :
    ruledDirUnnormSecondForm f α β γ u v w =
      walkerF3 f (twoRuledMap α β γ u) * v 2 * w 2 * ruledNormalVec f α β γ u 3 +
        walkerF4 f (twoRuledMap α β γ u) * v 3 * w 3 * ruledNormalVec f α β γ u 2 := rfl

/-- Unnormalized entry `A · h₂₂` of the second fundamental form of `twoRuledMap α β γ`. -/
def ruledUnnormH22 : ℝ := ruledDirUnnormSecondForm f α β γ u (β (u 0)) (β (u 0))

/-- Definitional unfolding of `ruledUnnormH22`. -/
theorem ruledUnnormH22_def :
    ruledUnnormH22 f α β γ u =
      walkerF3 f (twoRuledMap α β γ u) * (β (u 0) 2) ^ 2 * ruledNormalVec f α β γ u 3 +
        walkerF4 f (twoRuledMap α β γ u) * (β (u 0) 3) ^ 2 * ruledNormalVec f α β γ u 2 := by
  simp only [ruledUnnormH22, ruledDirUnnormSecondForm]; ring

/-- Unnormalized entry `A · h₃₃` of the second fundamental form of `twoRuledMap α β γ`. -/
def ruledUnnormH33 : ℝ := ruledDirUnnormSecondForm f α β γ u (γ (u 0)) (γ (u 0))

/-- Definitional unfolding of `ruledUnnormH33`. -/
theorem ruledUnnormH33_def :
    ruledUnnormH33 f α β γ u =
      walkerF3 f (twoRuledMap α β γ u) * (γ (u 0) 2) ^ 2 * ruledNormalVec f α β γ u 3 +
        walkerF4 f (twoRuledMap α β γ u) * (γ (u 0) 3) ^ 2 * ruledNormalVec f α β γ u 2 := by
  simp only [ruledUnnormH33, ruledDirUnnormSecondForm]; ring

/-- Unnormalized entry `A · h₂₃ = A · h₃₂` of the second fundamental form of
`twoRuledMap α β γ`. -/
def ruledUnnormH23 : ℝ := ruledDirUnnormSecondForm f α β γ u (β (u 0)) (γ (u 0))

/-- Definitional unfolding of `ruledUnnormH23`. -/
theorem ruledUnnormH23_def :
    ruledUnnormH23 f α β γ u =
      walkerF3 f (twoRuledMap α β γ u) * β (u 0) 2 * γ (u 0) 2 * ruledNormalVec f α β γ u 3 +
        walkerF4 f (twoRuledMap α β γ u) * β (u 0) 3 * γ (u 0) 3 *
          ruledNormalVec f α β γ u 2 := by
  simp only [ruledUnnormH23, ruledDirUnnormSecondForm]

/-- Entry `h₁₁` of the second fundamental form of `twoRuledMap α β γ` (`\label{eq3.14}`). -/
def ruledH11 : ℝ :=
  let x := twoRuledMap α β γ u
  let f3 := walkerF3 f x
  let f4 := walkerF4 f x
  let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
  let w11 := deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0)
  let N := ruledNormalVec f α β γ u
  (ruledNormFactor f α β γ u)⁻¹ *
    (f3 * N 3 * (v1 2) ^ 2 + f4 * N 2 * (v1 3) ^ 2 + walkerBilin f x w11 N)

/-- Definitional unfolding of `ruledH11`. -/
theorem ruledH11_def :
    ruledH11 f α β γ u =
      let x := twoRuledMap α β γ u
      let f3 := walkerF3 f x
      let f4 := walkerF4 f x
      let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
      let w11 := deriv (deriv α) (u 0) + u 1 • deriv (deriv β) (u 0) + u 2 • deriv (deriv γ) (u 0)
      let N := ruledNormalVec f α β γ u
      (ruledNormFactor f α β γ u)⁻¹ *
        (f3 * N 3 * (v1 2) ^ 2 + f4 * N 2 * (v1 3) ^ 2 + walkerBilin f x w11 N) := rfl

/-- Entry `h₁₂ = h₂₁` of the second fundamental form of `twoRuledMap α β γ` (`\label{eq3.14}`). -/
def ruledH12 : ℝ :=
  let x := twoRuledMap α β γ u
  let f3 := walkerF3 f x
  let f4 := walkerF4 f x
  let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
  let N := ruledNormalVec f α β γ u
  (ruledNormFactor f α β γ u)⁻¹ *
    (f3 * β (u 0) 2 * N 3 * v1 2 + f4 * β (u 0) 3 * N 2 * v1 3 +
      walkerBilin f x (deriv β (u 0)) N)

/-- Definitional unfolding of `ruledH12`. -/
theorem ruledH12_def :
    ruledH12 f α β γ u =
      let x := twoRuledMap α β γ u
      let f3 := walkerF3 f x
      let f4 := walkerF4 f x
      let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
      let N := ruledNormalVec f α β γ u
      (ruledNormFactor f α β γ u)⁻¹ *
        (f3 * β (u 0) 2 * N 3 * v1 2 + f4 * β (u 0) 3 * N 2 * v1 3 +
          walkerBilin f x (deriv β (u 0)) N) := rfl

/-- Entry `h₁₃ = h₃₁` of the second fundamental form of `twoRuledMap α β γ` (`\label{eq3.14}`). -/
def ruledH13 : ℝ :=
  let x := twoRuledMap α β γ u
  let f3 := walkerF3 f x
  let f4 := walkerF4 f x
  let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
  let N := ruledNormalVec f α β γ u
  (ruledNormFactor f α β γ u)⁻¹ *
    (f3 * γ (u 0) 2 * N 3 * v1 2 + f4 * γ (u 0) 3 * N 2 * v1 3 +
      walkerBilin f x (deriv γ (u 0)) N)

/-- Definitional unfolding of `ruledH13`. -/
theorem ruledH13_def :
    ruledH13 f α β γ u =
      let x := twoRuledMap α β γ u
      let f3 := walkerF3 f x
      let f4 := walkerF4 f x
      let v1 := deriv α (u 0) + u 1 • deriv β (u 0) + u 2 • deriv γ (u 0)
      let N := ruledNormalVec f α β γ u
      (ruledNormFactor f α β γ u)⁻¹ *
        (f3 * γ (u 0) 2 * N 3 * v1 2 + f4 * γ (u 0) 3 * N 2 * v1 3 +
          walkerBilin f x (deriv γ (u 0)) N) := rfl

/-- Normal component of the Walker covariant derivative along two director vectors `v, w`:
`(ruledNormFactor)⁻¹ * (f₃ v₂ w₂ N₃ + f₄ v₃ w₃ N₂)`. -/
def ruledDirSecondForm (v w : Fin 4 → ℝ) : ℝ :=
  let x := twoRuledMap α β γ u
  let N := ruledNormalVec f α β γ u
  (ruledNormFactor f α β γ u)⁻¹ *
    (walkerF3 f x * v 2 * w 2 * N 3 + walkerF4 f x * v 3 * w 3 * N 2)

/-- Definitional unfolding of `ruledDirSecondForm`. -/
theorem ruledDirSecondForm_def (v w : Fin 4 → ℝ) :
    ruledDirSecondForm f α β γ u v w =
      (ruledNormFactor f α β γ u)⁻¹ *
        (walkerF3 f (twoRuledMap α β γ u) * v 2 * w 2 * ruledNormalVec f α β γ u 3 +
          walkerF4 f (twoRuledMap α β γ u) * v 3 * w 3 * ruledNormalVec f α β γ u 2) := rfl

/-- Entry `h₂₂` of the second fundamental form of `twoRuledMap α β γ` (`\label{eq3.14}`). -/
def ruledH22 : ℝ := ruledDirSecondForm f α β γ u (β (u 0)) (β (u 0))

/-- Definitional unfolding of `ruledH22`. -/
theorem ruledH22_def :
    ruledH22 f α β γ u =
      (ruledNormFactor f α β γ u)⁻¹ *
        (walkerF3 f (twoRuledMap α β γ u) * (β (u 0) 2) ^ 2 * ruledNormalVec f α β γ u 3 +
          walkerF4 f (twoRuledMap α β γ u) * (β (u 0) 3) ^ 2 * ruledNormalVec f α β γ u 2) := by
  simp only [ruledH22, ruledDirSecondForm]; ring

/-- Entry `h₃₃` of the second fundamental form of `twoRuledMap α β γ` (`\label{eq3.14}`). -/
def ruledH33 : ℝ := ruledDirSecondForm f α β γ u (γ (u 0)) (γ (u 0))

/-- Definitional unfolding of `ruledH33`. -/
theorem ruledH33_def :
    ruledH33 f α β γ u =
      (ruledNormFactor f α β γ u)⁻¹ *
        (walkerF3 f (twoRuledMap α β γ u) * (γ (u 0) 2) ^ 2 * ruledNormalVec f α β γ u 3 +
          walkerF4 f (twoRuledMap α β γ u) * (γ (u 0) 3) ^ 2 * ruledNormalVec f α β γ u 2) := by
  simp only [ruledH33, ruledDirSecondForm]; ring

/-- Entry `h₂₃ = h₃₂` of the second fundamental form of `twoRuledMap α β γ` (`\label{eq3.14}`). -/
def ruledH23 : ℝ := ruledDirSecondForm f α β γ u (β (u 0)) (γ (u 0))

/-- Definitional unfolding of `ruledH23`. -/
theorem ruledH23_def :
    ruledH23 f α β γ u =
      (ruledNormFactor f α β γ u)⁻¹ *
        (walkerF3 f (twoRuledMap α β γ u) * β (u 0) 2 * γ (u 0) 2 * ruledNormalVec f α β γ u 3 +
          walkerF4 f (twoRuledMap α β γ u) * β (u 0) 3 * γ (u 0) 3 *
            ruledNormalVec f α β γ u 2) := by
  simp only [ruledH23, ruledDirSecondForm]

private lemma walkerGaussMap_eq_inv_smul_normal {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (u 0)) (hβ : DifferentiableAt ℝ β (u 0))
    (hγ : DifferentiableAt ℝ γ (u 0)) :
    walkerGaussMap f (twoRuledMap α β γ) u =
      (ruledNormFactor f α β γ u)⁻¹ • ruledNormalVec f α β γ u := by
  rw [walkerGaussMap_def, walkerCross_twoRuledMap f hα hβ hγ]
  have hnorm : walkerBilin f (twoRuledMap α β γ u) (ruledNormalVec f α β γ u)
      (ruledNormalVec f α β γ u) =
      2 * ruledG1 f α β γ u * ruledG3 α β γ u + 2 * ruledG2 f α β γ u * ruledG4 α β γ u +
        2 * f (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3) *
          ruledG3 α β γ u * ruledG4 α β γ u := by
    rw [walkerBilin_self]; simp [ruledNormalVec_def]
  rw [hnorm, ruledNormFactor_def]

/-- Explicit matrix of the second fundamental form `[h_{ij}]` for any `2`-ruled hypersurface
`φ(u₁, u₂, u₃) = α(u₁) + u₂ β(u₁) + u₃ γ(u₁)` (`\label{eq3.13}`, `\label{eq3.14}`). -/
theorem walkerSecondFundForm_twoRuledMap {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 2 α (u 0)) (hβ : ContDiffAt ℝ 2 β (u 0))
    (hγ : ContDiffAt ℝ 2 γ (u 0)) :
    walkerSecondFundForm f (twoRuledMap α β γ) u =
      Matrix.of ![![ruledH11 f α β γ u, ruledH12 f α β γ u, ruledH13 f α β γ u],
        ![ruledH12 f α β γ u, ruledH22 f α β γ u, ruledH23 f α β γ u],
        ![ruledH13 f α β γ u, ruledH23 f α β γ u, ruledH33 f α β γ u]] := by
  have hα' : DifferentiableAt ℝ α (u 0) := hα.differentiableAt (by decide)
  have hβ' : DifferentiableAt ℝ β (u 0) := hβ.differentiableAt (by decide)
  have hγ' : DifferentiableAt ℝ γ (u 0) := hγ.differentiableAt (by decide)
  have hG := walkerGaussMap_eq_inv_smul_normal f hα' hβ' hγ'
  have h00 : walkerSecondFundForm f (twoRuledMap α β γ) u 0 0 = ruledH11 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH11, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_zero_zero_twoRuledMap hα hβ hγ,
      coordPartial_zero_twoRuledMap hα' hβ' hγ', walkerBilin_eq]
    ring
  have h01 : walkerSecondFundForm f (twoRuledMap α β γ) u 0 1 = ruledH12 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH12, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_zero_one_twoRuledMap,
      coordPartial_zero_twoRuledMap hα' hβ' hγ', coordPartial_one_twoRuledMap, walkerBilin_eq]
    ring
  have h02 : walkerSecondFundForm f (twoRuledMap α β γ) u 0 2 = ruledH13 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH13, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_zero_two_twoRuledMap,
      coordPartial_zero_twoRuledMap hα' hβ' hγ', coordPartial_two_twoRuledMap, walkerBilin_eq]
    ring
  have h10 : walkerSecondFundForm f (twoRuledMap α β γ) u 1 0 = ruledH12 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH12, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_one_zero_twoRuledMap hα' hβ' hγ',
      coordPartial_zero_twoRuledMap hα' hβ' hγ', coordPartial_one_twoRuledMap, walkerBilin_eq]
    ring
  have h11 : walkerSecondFundForm f (twoRuledMap α β γ) u 1 1 = ruledH22 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH22_def, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_one_one_twoRuledMap,
      coordPartial_one_twoRuledMap]
    ring
  have h12 : walkerSecondFundForm f (twoRuledMap α β γ) u 1 2 = ruledH23 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH23_def, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_one_two_twoRuledMap,
      coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap]
    ring
  have h20 : walkerSecondFundForm f (twoRuledMap α β γ) u 2 0 = ruledH13 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH13, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_two_zero_twoRuledMap hα' hβ' hγ',
      coordPartial_zero_twoRuledMap hα' hβ' hγ', coordPartial_two_twoRuledMap, walkerBilin_eq]
    ring
  have h21 : walkerSecondFundForm f (twoRuledMap α β γ) u 2 1 = ruledH23 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH23_def, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_two_one_twoRuledMap,
      coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap]
    ring
  have h22 : walkerSecondFundForm f (twoRuledMap α β γ) u 2 2 = ruledH33 f α β γ u := by
    rw [walkerSecondFundForm_apply, hG, walkerBilin_smul_right, walkerBilin_eq,
      ruledH33_def, mul_eq_mul_left_iff]
    left
    simp [walkerSecondCovPartial_apply, secondPartial_two_two_twoRuledMap,
      coordPartial_two_twoRuledMap]
    ring
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Factorization of the lower-right `2 × 2` minor of `[h_{ij}]`:
`h₂₂ h₃₃ - h₂₃² = A⁻² f₃ f₄ G₃ G₄ (β₃ γ₄ - β₄ γ₃)²`. -/
theorem ruledH22_mul_ruledH33_sub_sq :
    ruledH22 f α β γ u * ruledH33 f α β γ u - ruledH23 f α β γ u ^ 2 =
      ((ruledNormFactor f α β γ u) ^ 2)⁻¹ *
        walkerF3 f (twoRuledMap α β γ u) * walkerF4 f (twoRuledMap α β γ u) *
        ruledG3 α β γ u * ruledG4 α β γ u *
        (β (u 0) 2 * γ (u 0) 3 - β (u 0) 3 * γ (u 0) 2) ^ 2 := by
  simp only [ruledH22_def, ruledH33_def, ruledH23_def, ruledNormalVec_def]
  ring

/-- When `f₃ = 0` and `f₄ = 0` (in particular, when `f` is constant), the second fundamental
form matrix `[h_{ij}]` has `h₂₂ = h₂₃ = h₃₃ = 0` (`\label{eq3.15}`). -/
theorem walkerSecondFundForm_twoRuledMap_of_const {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 2 α (u 0)) (hβ : ContDiffAt ℝ 2 β (u 0))
    (hγ : ContDiffAt ℝ 2 γ (u 0))
    (hf3 : walkerF3 f (twoRuledMap α β γ u) = 0)
    (hf4 : walkerF4 f (twoRuledMap α β γ u) = 0) :
    walkerSecondFundForm f (twoRuledMap α β γ) u =
      Matrix.of ![![ruledH11 f α β γ u, ruledH12 f α β γ u, ruledH13 f α β γ u],
        ![ruledH12 f α β γ u, 0, 0],
        ![ruledH13 f α β γ u, 0, 0]] := by
  rw [walkerSecondFundForm_twoRuledMap f hα hβ hγ]
  have h22 : ruledH22 f α β γ u = 0 := by simp [ruledH22_def, hf3, hf4]
  have h23 : ruledH23 f α β γ u = 0 := by simp [ruledH23_def, hf3, hf4]
  have h33 : ruledH33 f α β γ u = 0 := by simp [ruledH33_def, hf3, hf4]
  simp only [h22, h23, h33]

/-- When `f₃ = 0` and `f₄ = 0`, `det[h_{ij}] = 0` and hence `K_f = 0`. -/
theorem walkerGaussCurv_twoRuledMap_eq_zero_of_const {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 2 α (u 0)) (hβ : ContDiffAt ℝ 2 β (u 0))
    (hγ : ContDiffAt ℝ 2 γ (u 0))
    (hf3 : walkerF3 f (twoRuledMap α β γ u) = 0)
    (hf4 : walkerF4 f (twoRuledMap α β γ u) = 0) :
    walkerGaussCurv f (twoRuledMap α β γ) u = 0 := by
  rw [walkerGaussCurv_def, walkerSecondFundForm_twoRuledMap_of_const f hα hβ hγ hf3 hf4,
    Matrix.det_fin_three]
  simp

private lemma isFlatWalkerHypersurfaceOn_of_const {c : ℝ} {α β γ : ℝ → Fin 4 → ℝ}
    {U : Set (Fin 3 → ℝ)}
    (hα : ∀ u ∈ U, ContDiffAt ℝ 3 α (u 0)) (hβ : ∀ u ∈ U, ContDiffAt ℝ 3 β (u 0))
    (hγ : ∀ u ∈ U, ContDiffAt ℝ 3 γ (u 0))
    (hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt (fun _ _ ↦ c) (twoRuledMap α β γ) u) :
    IsFlatWalkerHypersurfaceOn (fun _ _ ↦ c) (twoRuledMap α β γ) U := by
  intro u hu
  refine ⟨hnd u hu, walkerGaussCurv_twoRuledMap_eq_zero_of_const (fun _ _ ↦ c)
    ((hα u hu).of_le (by decide)) ((hβ u hu).of_le (by decide))
    ((hγ u hu).of_le (by decide)) ?_ ?_⟩
  · simp [walkerF3_def]
  · simp [walkerF4_def]

/-- **Corollary 3.3**: Every non-degenerate `2`-ruled hypersurface of **type-1** in a constant-`f`
Walker `4`-manifold is flat (`K_f = 0`). -/
theorem isFlatWalkerHypersurfaceOn_type1_of_const {c : ℝ} {U : Set (Fin 3 → ℝ)}
    (ht1 : IsTwoRuledType1 (fun _ _ ↦ c) α β γ U)
    (hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt (fun _ _ ↦ c) (twoRuledMap α β γ) u) :
    IsFlatWalkerHypersurfaceOn (fun _ _ ↦ c) (twoRuledMap α β γ) U := by
  rcases ht1 with ⟨hα, hβ, hγ, _⟩
  exact isFlatWalkerHypersurfaceOn_of_const hα hβ hγ hnd

/-- **Corollary 3.8**: Every non-degenerate `2`-ruled hypersurface of **type-2** in a constant-`f`
Walker `4`-manifold is flat (`K_f = 0`). -/
theorem isFlatWalkerHypersurfaceOn_type2_of_const {c : ℝ} {U : Set (Fin 3 → ℝ)}
    (ht2 : IsTwoRuledType2 (fun _ _ ↦ c) α β γ U)
    (hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt (fun _ _ ↦ c) (twoRuledMap α β γ) u) :
    IsFlatWalkerHypersurfaceOn (fun _ _ ↦ c) (twoRuledMap α β γ) U := by
  rcases ht2 with ⟨hα, hβ, hγ, _⟩
  exact isFlatWalkerHypersurfaceOn_of_const hα hβ hγ hnd

/-- **Corollary 3.13**: Every non-degenerate `2`-ruled hypersurface of **type-3** in a constant-`f`
Walker `4`-manifold is flat (`K_f = 0`). -/
theorem isFlatWalkerHypersurfaceOn_type3_of_const {c : ℝ} {U : Set (Fin 3 → ℝ)}
    (ht3 : IsTwoRuledType3 (fun _ _ ↦ c) α β γ U)
    (hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt (fun _ _ ↦ c) (twoRuledMap α β γ) u) :
    IsFlatWalkerHypersurfaceOn (fun _ _ ↦ c) (twoRuledMap α β γ) U := by
  rcases ht3 with ⟨hα, hβ, hγ, _⟩
  exact isFlatWalkerHypersurfaceOn_of_const hα hβ hγ hnd

/-- **Sharp non-flatness characterization (Theorems 3.2, 3.7, 3.12 repaired)**: at any
non-degenerate point (`det[g_{ij}] ≠ 0`), a Walker hypersurface has nonzero Gaussian curvature
`K_f ≠ 0` if and only if `det[h_{ij}] ≠ 0`. -/
theorem walkerGaussCurv_ne_zero_iff (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (u : Fin 3 → ℝ)
    (hnd : IsNonDegenerateWalkerAt f φ u) :
    walkerGaussCurv f φ u ≠ 0 ↔ (walkerSecondFundForm f φ u).det ≠ 0 := by
  rw [walkerGaussCurv_def, div_ne_zero_iff]
  exact and_iff_left hnd

private lemma isNonFlat_iff_of_nonDegenerate {φ : (Fin 3 → ℝ) → Fin 4 → ℝ}
    {U : Set (Fin 3 → ℝ)} (hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt f φ u) :
    ¬ IsFlatWalkerHypersurfaceOn f φ U ↔
      ∃ u ∈ U, (walkerSecondFundForm f φ u).det ≠ 0 := by
  constructor
  · intro hnot
    by_contra hdet
    apply hnot
    intro u hu
    refine ⟨hnd u hu, ?_⟩
    by_contra hK
    exact hdet ⟨u, hu, (walkerGaussCurv_ne_zero_iff f φ u (hnd u hu)).mp hK⟩
  · rintro ⟨u, hu, hdet⟩ hflat
    exact (walkerGaussCurv_ne_zero_iff f φ u (hnd u hu)).mpr hdet (hflat u hu).2

/-- **Theorem 3.2 (repaired)**: A non-degenerate `2`-ruled hypersurface of **type-1** on `U`
(`B ≠ 0` on `U`) is non-flat if and only if `det[h_{ij}] ≠ 0` at some point `u ∈ U`. -/
theorem isNonFlat_type1_iff {U : Set (Fin 3 → ℝ)} (ht1 : IsTwoRuledType1 f α β γ U)
    (hB : ∀ u ∈ U, ruledDetType1 f α β γ u ≠ 0) :
    ¬ IsFlatWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∃ u ∈ U, (walkerSecondFundForm f (twoRuledMap α β γ) u).det ≠ 0 :=
  isNonFlat_iff_of_nonDegenerate f fun u hu ↦ by
    rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type1 f α β γ ht1 hu]
    exact hB u hu

/-- **Theorem 3.7 (repaired)**: A non-degenerate `2`-ruled hypersurface of **type-2** on `U`
(`C ≠ 0` on `U`) is non-flat if and only if `det[h_{ij}] ≠ 0` at some point `u ∈ U`. -/
theorem isNonFlat_type2_iff {U : Set (Fin 3 → ℝ)} (ht2 : IsTwoRuledType2 f α β γ U)
    (hC : ∀ u ∈ U, ruledDetType2 f α β γ u ≠ 0) :
    ¬ IsFlatWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∃ u ∈ U, (walkerSecondFundForm f (twoRuledMap α β γ) u).det ≠ 0 :=
  isNonFlat_iff_of_nonDegenerate f fun u hu ↦ by
    rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type2 f α β γ ht2 hu]
    exact hC u hu

/-- **Theorem 3.12 (repaired)**: A non-degenerate `2`-ruled hypersurface of **type-3** on `U`
(`D ≠ 0` on `U`) is non-flat if and only if `det[h_{ij}] ≠ 0` at some point `u ∈ U`. -/
theorem isNonFlat_type3_iff {U : Set (Fin 3 → ℝ)} (ht3 : IsTwoRuledType3 f α β γ U)
    (hD : ∀ u ∈ U, ruledDetType3 f α β γ u ≠ 0) :
    ¬ IsFlatWalkerHypersurfaceOn f (twoRuledMap α β γ) U ↔
      ∃ u ∈ U, (walkerSecondFundForm f (twoRuledMap α β γ) u).det ≠ 0 :=
  isNonFlat_iff_of_nonDegenerate f fun u hu ↦ by
    rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type3 f α β γ ht3 hu]
    exact hD u hu

end SecondFundamentalFormsAndFlatness

end Papers.arxiv_2212_02121
