module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Arthur Sidorenko, "An
   Axiomatic Viewpoint on the Rogers--Veraart and Suzuki--Elsinger Models of Systemic Risk",
   arXiv:2212.13188 (v1), https://arxiv.org/abs/2212.13188v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13188.GaussianReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian Elimination Algorithm for Maximal Clearing Pairs (`arXiv:2212.13188`, Section 4)

Formalization of the Section 4 Gaussian elimination dimensionality-reduction algorithm for the
maximal clearing pair `(p*, V*)` when `α = β = γ ∈ [0, 1]` and `‖Θ‖_∞ < 1`
(`Kabanov-Sidorenko.tex`, lines 504–584), building on
`Papers.arxiv_2212_13188.GaussianReduction` and `Papers.arxiv_2212_13188.EquityAnalysis`.

## Main declarations

- **Pivot reduction equivalence on `Fin (n + 1)`**:
  `Papers.arxiv_2212_13188.isMaximalSystemSol_succ_iff`,
  `Papers.arxiv_2212_13188.maximalClearingPair_succ_eq_gaussLift`.
- **Recursive Gaussian elimination algorithm**:
  `Papers.arxiv_2212_13188.gaussianClearingPair`,
  `Papers.arxiv_2212_13188.gaussianClearingPair_zero`,
  `Papers.arxiv_2212_13188.gaussianClearingPair_succ_of_le`,
  `Papers.arxiv_2212_13188.gaussianClearingPair_eq_maximalClearingPair`.

## Source correspondence

- `Kabanov-Sidorenko.tex`, Section 4 (`lines 504–584`):
  - Solvent base-case test `(e + Π' l + Θ' H(l))^i ≥ l^i` (`lines 527–530`):
    `Papers.arxiv_2212_13188.maximalClearingPair_eq_of_le_assets_at_liab` (in
    `GaussianReduction.lean`), with `H(l)` characterized as a positive-part fixed point by
    `Papers.arxiv_2212_13188.equitySol_liab_eq_posPartFixedSol` (in `EquityAnalysis.lean`).
  - Dimensionality reduction equivalence (`lines 532–572`):
    `Papers.arxiv_2212_13188.isMaximalSystemSol_succ_iff`,
    `Papers.arxiv_2212_13188.maximalClearingPair_succ_eq_gaussLift`.
  - Recursive algorithm and correctness (`lines 582–583`):
    `Papers.arxiv_2212_13188.gaussianClearingPair`,
    `Papers.arxiv_2212_13188.gaussianClearingPair_eq_maximalClearingPair`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### 1. One-step Gaussian pivot reduction equivalence on `Fin (n + 1)` -/

section PivotReduction

private lemma succ_assets_eq_gaussStep {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (p' V' : Fin n → ℝ) (j : Fin n) :
    e j.succ + (Pᵀ *ᵥ (gaussLiftPair e P Θ α p' V').1) j.succ +
        (Θᵀ *ᵥ (gaussLiftPair e P Θ α p' V').2) j.succ =
      gaussStepCash e P α j + ((gaussStepRel P α)ᵀ *ᵥ p') j +
        ((gaussStepCross P Θ α)ᵀ *ᵥ V') j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ,
    gaussLiftPair_fst_zero, gaussLiftPair_fst_succ, gaussLiftPair_snd_zero, gaussLiftPair_snd_succ,
    gaussStepCash_apply, gaussStepRel_apply, gaussStepCross_apply]
  have hsumP : ∑ x : Fin n, (P x.succ j.succ + α / (1 - α * P 0 0) * P x.succ 0 * P 0 j.succ) *
        p' x =
      ∑ x : Fin n, P x.succ j.succ * p' x +
        P 0 j.succ * (α / (1 - α * P 0 0) * ∑ x : Fin n, P x.succ 0 * p' x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hsumΘ : ∑ x : Fin n, (Θ x.succ j.succ + α / (1 - α * P 0 0) * Θ x.succ 0 * P 0 j.succ) *
        V' x =
      ∑ x : Fin n, Θ x.succ j.succ * V' x +
        P 0 j.succ * (α / (1 - α * P 0 0) * ∑ x : Fin n, Θ x.succ 0 * V' x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsumP, hsumΘ]
  ring

private lemma succ_assets_eq_of_lift {n : ℕ} {e : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ} {p V : Fin (n + 1) → ℝ}
    (hp : p = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).1)
    (hV : V = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).2) (j : Fin n) :
    e j.succ + (Pᵀ *ᵥ p) j.succ + (Θᵀ *ᵥ V) j.succ =
      gaussStepCash e P α j + ((gaussStepRel P α)ᵀ *ᵥ (p ∘ Fin.succ)) j +
        ((gaussStepCross P Θ α)ᵀ *ᵥ (V ∘ Fin.succ)) j := by
  have hid := succ_assets_eq_gaussStep e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ) j
  rw [← hp, ← hV] at hid
  exact hid

private lemma zero_lift_fixed_eq {n : ℕ} {e : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ} (hne : 1 - α * P 0 0 ≠ 0)
    (p' V' : Fin n → ℝ) :
    (gaussLiftPair e P Θ α p' V').1 0 =
      α * e 0 + α * (Pᵀ *ᵥ (gaussLiftPair e P Θ α p' V').1) 0 +
        α * (Θᵀ *ᵥ (gaussLiftPair e P Θ α p' V').2) 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ,
    gaussLiftPair_fst_zero, gaussLiftPair_fst_succ, gaussLiftPair_snd_zero, gaussLiftPair_snd_succ]
  field_simp [hne]
  ring

private lemma pivot_eq_of_linear_zero {n : ℕ} {e : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ} (hne : 1 - α * P 0 0 ≠ 0)
    {p V : Fin (n + 1) → ℝ} (hV0 : V 0 = 0)
    (hp0 : p 0 = α * e 0 + α * (Pᵀ *ᵥ p) 0 + α * (Θᵀ *ᵥ V) 0) :
    p 0 = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).1 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ, hV0,
    mul_zero, zero_add] at hp0
  rw [gaussLiftPair_fst_zero]
  simp only [Function.comp_apply]
  have hmul : (1 - α * P 0 0) * p 0 =
      α * (e 0 + ∑ i : Fin n, P i.succ 0 * p i.succ + ∑ i : Fin n, Θ i.succ 0 * V i.succ) := by
    linarith
  field_simp [hne]
  linarith

private lemma gaussLift_zero_lt_liab_at_sol {n : ℕ} {e l : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : Fin (n + 1) → ℝ, Θ *ᵥ v = v → v = 0) (hα : α ∈ Set.Icc 0 1)
    (hdef0 : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ equitySol e l P Θ l) 0 < l 0) :
    let Hl := equitySol e l P Θ l
    (gaussLiftPair e P Θ α (l ∘ Fin.succ) (Hl ∘ Fin.succ)).1 0 < l 0 := by
  intro Hl
  have hH0_nonneg := equitySol_nonneg e l P hΘ hEig l
  have hdiag := pivotDiag_lt_one he hl hP hΘ.nonneg hH0_nonneg hdef0
  have hden : 0 < 1 - α * P 0 0 := (hdiag.2 α hα).2
  have hHl_zero : Hl 0 = 0 := by
    have h0 := congrFun (equitySol_spec e l P hΘ hEig l) 0
    rw [equityMapPos_apply] at h0
    simp only [↓reduceIte] at h0
    have hsub : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ Hl) 0 - l 0 ≤ 0 := sub_nonpos.mpr hdef0.le
    simpa [Hl, max_eq_right hsub] using h0
  have hl0_pos : 0 < l 0 := by
    have he0 : 0 ≤ e 0 := he 0
    have hPl0 : 0 ≤ (Pᵀ *ᵥ l) 0 := Matrix.mulVec_nonneg (fun a b ↦ hP b a) hl 0
    have hΘH0 : 0 ≤ (Θᵀ *ᵥ Hl) 0 := Matrix.mulVec_nonneg (fun a b ↦ hΘ.nonneg b a) hH0_nonneg 0
    have hdef0' : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ Hl) 0 < l 0 := hdef0
    linarith
  have hsum_eq : e 0 + ∑ i : Fin n, P i.succ 0 * l i.succ + ∑ i : Fin n, Θ i.succ 0 * Hl i.succ =
      e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ Hl) 0 - P 0 0 * l 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ, hHl_zero,
      mul_zero, zero_add]
    ring
  rw [gaussLiftPair_fst_zero]
  have hrew : ∑ i : Fin n, P i.succ 0 * (l ∘ Fin.succ) i = ∑ i : Fin n, P i.succ 0 * l i.succ :=
    rfl
  have hrew2 : ∑ i : Fin n, Θ i.succ 0 * (Hl ∘ Fin.succ) i =
      ∑ i : Fin n, Θ i.succ 0 * Hl i.succ := rfl
  rw [hrew, hrew2, hsum_eq]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · linarith
  · have hdef0' : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ Hl) 0 < l 0 := hdef0
    have hstrict : α * (e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ Hl) 0 - P 0 0 * l 0) <
        α * (l 0 - P 0 0 * l 0) :=
      mul_lt_mul_of_pos_left (by linarith) hα_pos
    have hle : α * (l 0 - P 0 0 * l 0) ≤ l 0 * (1 - α * P 0 0) := by
      nlinarith [hα.2, hl0_pos]
    exact hstrict.trans_le hle

/-- **Dimensionality reduction equivalence**: in the strict-default branch at bank `0`, a pair
`(p, V)` solves the maximal clearing system on `Fin (n + 1)` if and only if `(p, V)` is the
Gaussian lift of `(p ∘ Fin.succ, V ∘ Fin.succ)` and `(p ∘ Fin.succ, V ∘ Fin.succ)` solves the
reduced maximal clearing system on `Fin n`. -/
theorem isMaximalSystemSol_succ_iff {n : ℕ} {e l : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : P.IsRowSubstochastic) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hΘsum : ∀ i, ∑ j, Θ i j < 1) (hα : α ∈ Set.Icc 0 1)
    (hdef0 : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ equitySol e l P Θ l) 0 < l 0)
    (p V : Fin (n + 1) → ℝ) :
    IsMaximalSystemSol e l P Θ α α α p V ↔
      (p, V) = gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ) ∧
        IsMaximalSystemSol (gaussStepCash e P α) (gaussStepLiab l)
          (gaussStepRel P α) (gaussStepCross P Θ α) α α α (p ∘ Fin.succ) (V ∘ Fin.succ) := by
  have hΘsub : Θ.IsRowSubstochastic := isRowSubstochastic_of_rowSum_lt_one hΘ hΘsum
  have hEig : ∀ v : Fin (n + 1) → ℝ, Θ *ᵥ v = v → v = 0 := no_eig_one_of_rowSum_lt_one hΘ hΘsum
  have hH0_nonneg : 0 ≤ equitySol e l P Θ l := equitySol_nonneg e l P hΘsub hEig l
  have hdiag := pivotDiag_lt_one he hl hP.nonneg hΘ hH0_nonneg hdef0
  have hαP_lt : α * P 0 0 < 1 := (hdiag.2 α hα).1
  have hden : 0 < 1 - α * P 0 0 := (hdiag.2 α hα).2
  have he₁ : 0 ≤ gaussStepCash e P α := gaussStepCash_nonneg he hP.nonneg hα.1 hαP_lt
  have hl₁ : 0 ≤ gaussStepLiab l := gaussStepLiab_nonneg hl
  have hP₁ : (gaussStepRel P α).IsRowSubstochastic := gaussStepRel_isRowSubstochastic hP hα hαP_lt
  have hΘ₁_nn : ∀ i j, 0 ≤ gaussStepCross P Θ α i j :=
    gaussStepCross_nonneg hP.nonneg hΘ hα.1 hαP_lt
  have hΘ₁_sum : ∀ i, ∑ j, gaussStepCross P Θ α i j < 1 :=
    gaussStepCross_rowSum_lt_one hP hΘ hΘsum hα hαP_lt
  have hΘ₁ : (gaussStepCross P Θ α).IsRowSubstochastic :=
    isRowSubstochastic_of_rowSum_lt_one hΘ₁_nn hΘ₁_sum
  have hEig₁ : ∀ v : Fin n → ℝ, gaussStepCross P Θ α *ᵥ v = v → v = 0 :=
    no_eig_one_of_rowSum_lt_one hΘ₁_nn hΘ₁_sum
  constructor
  · intro hsol
    obtain ⟨hpIcc, _, hVeq⟩ :=
      (isMaximalSystemSol_iff_fixedMap he hP.nonneg hΘsub hEig hα hα hα).mp hsol
    have hV_le : V ≤ equitySol e l P Θ l := by
      rw [hVeq]
      exact monotoneOn_equitySol_Icc hP.nonneg hΘsub hEig hpIcc ⟨hl, le_rfl⟩ hpIcc.2
    have hP_le : (Pᵀ *ᵥ p) 0 ≤ (Pᵀ *ᵥ l) 0 :=
      Matrix.mulVec_mono (fun a b ↦ hP.nonneg b a) hpIcc.2 0
    have hΘ_le : (Θᵀ *ᵥ V) 0 ≤ (Θᵀ *ᵥ equitySol e l P Θ l) 0 :=
      Matrix.mulVec_mono (fun a b ↦ hΘ b a) hV_le 0
    have hlt0 : e 0 + (Pᵀ *ᵥ p) 0 + (Θᵀ *ᵥ V) 0 < l 0 := by linarith
    obtain ⟨_, hV0_nn, hpPhi, hVEqs⟩ := isMaximalSystemSol_iff.mp hsol
    have hV0_eq : V 0 = 0 := by simpa [hlt0] using hVEqs 0
    have hp0_lin : p 0 = α * e 0 + α * (Pᵀ *ᵥ p) 0 + α * (Θᵀ *ᵥ V) 0 := by
      have h0 := congrFun hpPhi 0
      simpa [phiOne_apply, hlt0] using h0
    have hp0_eq : p 0 = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).1 0 :=
      pivot_eq_of_linear_zero hden.ne' hV0_eq hp0_lin
    have hp_lift : p = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).1 :=
      funext fun i ↦ Fin.cases hp0_eq (fun _ ↦ rfl) i
    have hV_lift : V = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).2 :=
      funext fun i ↦ Fin.cases hV0_eq (fun _ ↦ rfl) i
    have hpair_eq : (p, V) = gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ) :=
      Prod.ext hp_lift hV_lift
    refine ⟨hpair_eq, ?_⟩
    rw [isMaximalSystemSol_iff]
    refine ⟨⟨fun j ↦ hpIcc.1 j.succ, fun j ↦ hpIcc.2 j.succ⟩, fun j ↦ hV0_nn j.succ, ?_, ?_⟩
    · ext j
      have hj := congrFun hpPhi j.succ
      have hasset := succ_assets_eq_of_lift hp_lift hV_lift j
      rw [phiOne_apply] at hj ⊢
      change p j.succ = _
      rw [gaussStepLiab_apply, hj, hasset]
      have hmul : α * e j.succ + α * (Pᵀ *ᵥ p) j.succ + α * (Θᵀ *ᵥ V) j.succ =
          α * gaussStepCash e P α j + α * ((gaussStepRel P α)ᵀ *ᵥ (p ∘ Fin.succ)) j +
            α * ((gaussStepCross P Θ α)ᵀ *ᵥ (V ∘ Fin.succ)) j := by
        calc α * e j.succ + α * (Pᵀ *ᵥ p) j.succ + α * (Θᵀ *ᵥ V) j.succ
            = α * (e j.succ + (Pᵀ *ᵥ p) j.succ + (Θᵀ *ᵥ V) j.succ) := by ring
          _ = α * (gaussStepCash e P α j + ((gaussStepRel P α)ᵀ *ᵥ (p ∘ Fin.succ)) j +
                ((gaussStepCross P Θ α)ᵀ *ᵥ (V ∘ Fin.succ)) j) := by rw [hasset]
          _ = _ := by ring
      rw [hmul]
    · intro j
      have hj := hVEqs j.succ
      have hasset := succ_assets_eq_of_lift hp_lift hV_lift j
      change V j.succ = _
      rw [gaussStepLiab_apply, hj, hasset]
  · rintro ⟨hpair_eq, hsol'⟩
    have hp_lift : p = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).1 :=
      congrArg Prod.fst hpair_eq
    have hV_lift : V = (gaussLiftPair e P Θ α (p ∘ Fin.succ) (V ∘ Fin.succ)).2 :=
      congrArg Prod.snd hpair_eq
    obtain ⟨hp'Icc, _, hV'eq⟩ :=
      (isMaximalSystemSol_iff_fixedMap he₁ hP₁.nonneg hΘ₁ hEig₁ hα hα hα).mp hsol'
    have hV'_le_sol_l₁ : V ∘ Fin.succ ≤
        equitySol (gaussStepCash e P α) (gaussStepLiab l)
          (gaussStepRel P α) (gaussStepCross P Θ α) (gaussStepLiab l) := by
      rw [hV'eq]
      exact monotoneOn_equitySol_Icc hP₁.nonneg hΘ₁ hEig₁ hp'Icc ⟨hl₁, le_rfl⟩ hp'Icc.2
    have hHl_zero : equitySol e l P Θ l 0 = 0 := by
      have h0 := congrFun (equitySol_spec e l P hΘsub hEig l) 0
      rw [equityMapPos_apply] at h0
      simp only [↓reduceIte] at h0
      have hsub : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ equitySol e l P Θ l) 0 - l 0 ≤ 0 :=
        sub_nonpos.mpr hdef0.le
      simpa [max_eq_right hsub] using h0
    have hHl_eq : equitySol e l P Θ l =
        (gaussLiftPair e P Θ α (gaussStepLiab l) (equitySol e l P Θ l ∘ Fin.succ)).2 :=
      funext fun i ↦ Fin.cases hHl_zero (fun _ ↦ rfl) i
    have hq0_lt :
        (gaussLiftPair e P Θ α (gaussStepLiab l) (equitySol e l P Θ l ∘ Fin.succ)).1 0 < l 0 :=
      gaussLift_zero_lt_liab_at_sol he hl hP.nonneg hΘsub hEig hα hdef0
    have hql_le :
        (gaussLiftPair e P Θ α (gaussStepLiab l) (equitySol e l P Θ l ∘ Fin.succ)).1 ≤ l :=
      fun i ↦ Fin.cases hq0_lt.le (fun _ ↦ le_rfl) i
    have hρ₁T : Matrix.perronRoot (gaussStepCross P Θ α)ᵀ < 1 := by
      rw [Matrix.perronRoot_transpose]
      exact hΘ₁.perronRoot_lt_one_of_ne_one hEig₁
    let c₁ : Fin n → ℝ := fun j ↦
      gaussStepCash e P α j + ((gaussStepRel P α)ᵀ *ᵥ gaussStepLiab l) j - gaussStepLiab l j
    let sol₁ := equitySol (gaussStepCash e P α) (gaussStepLiab l)
      (gaussStepRel P α) (gaussStepCross P Θ α) (gaussStepLiab l)
    have hv₁ : ∀ j, sol₁ j ≤ max (c₁ j + ((gaussStepCross P Θ α)ᵀ *ᵥ sol₁) j) 0 := fun j ↦ by
      have hj := congrFun (equitySol_spec (gaussStepCash e P α) (gaussStepLiab l)
        (gaussStepRel P α) hΘ₁ hEig₁ (gaussStepLiab l)) j
      simp only [equityMapPos_apply, ↓reduceIte] at hj
      change sol₁ j = max (_ + ((gaussStepCross P Θ α)ᵀ *ᵥ sol₁) j - _) 0 at hj
      rw [hj]; exact max_le_max_right 0 (le_of_eq (by dsimp only [c₁]; ring))
    have hv₂ : ∀ j, max (c₁ j + ((gaussStepCross P Θ α)ᵀ *ᵥ
        (equitySol e l P Θ l ∘ Fin.succ)) j) 0 ≤ (equitySol e l P Θ l ∘ Fin.succ) j := fun j ↦ by
      have hj := congrFun (equitySol_spec e l P hΘsub hEig l) j.succ
      rw [equityMapPos_apply] at hj
      simp only [↓reduceIte] at hj
      have hasset := succ_assets_eq_gaussStep e P Θ α (gaussStepLiab l)
        (equitySol e l P Θ l ∘ Fin.succ) j
      rw [← hHl_eq] at hasset
      have hP_mono :
          (Pᵀ *ᵥ (gaussLiftPair e P Θ α (gaussStepLiab l)
            (equitySol e l P Θ l ∘ Fin.succ)).1) j.succ ≤ (Pᵀ *ᵥ l) j.succ :=
        Matrix.mulVec_mono (fun a b ↦ hP.nonneg b a) hql_le j.succ
      have hcmp : c₁ j + ((gaussStepCross P Θ α)ᵀ *ᵥ (equitySol e l P Θ l ∘ Fin.succ)) j ≤
          e j.succ + (Pᵀ *ᵥ l) j.succ + (Θᵀ *ᵥ equitySol e l P Θ l) j.succ - l j.succ := by
        simp only [c₁, gaussStepLiab_apply]
        linarith
      simp only [Function.comp_apply]
      rw [hj]
      exact max_le_max_right 0 hcmp
    have hsol_l₁_le_W : sol₁ ≤ equitySol e l P Θ l ∘ Fin.succ :=
      Matrix.posPartLinearComparison (fun a b ↦ hΘ₁_nn b a) hρ₁T le_rfl hv₁ hv₂
    have hV'_le_W : V ∘ Fin.succ ≤ equitySol e l P Θ l ∘ Fin.succ :=
      hV'_le_sol_l₁.trans hsol_l₁_le_W
    have hp0_le_q0 : p 0 ≤
        (gaussLiftPair e P Θ α (gaussStepLiab l) (equitySol e l P Θ l ∘ Fin.succ)).1 0 := by
      rw [hp_lift, gaussLiftPair_fst_zero, gaussLiftPair_fst_zero]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hα.1 hden.le)
      have hsumP : ∑ i : Fin n, P i.succ 0 * (p ∘ Fin.succ) i ≤
          ∑ i : Fin n, P i.succ 0 * gaussStepLiab l i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hp'Icc.2 i) (hP.nonneg i.succ 0)
      have hsumΘ : ∑ i : Fin n, Θ i.succ 0 * (V ∘ Fin.succ) i ≤
          ∑ i : Fin n, Θ i.succ 0 * (equitySol e l P Θ l ∘ Fin.succ) i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hV'_le_W i) (hΘ i.succ 0)
      linarith
    have hp_le_l : p ≤ l := fun i ↦
      Fin.cases (hp0_le_q0.trans hq0_lt.le) (fun j ↦ hp'Icc.2 j) i
    have hV_le_Hl : V ≤ equitySol e l P Θ l := fun i ↦
      Fin.cases (by rw [hV_lift, gaussLiftPair_snd_zero, hHl_zero]) (fun j ↦ hV'_le_W j) i
    have hP_le : (Pᵀ *ᵥ p) 0 ≤ (Pᵀ *ᵥ l) 0 :=
      Matrix.mulVec_mono (fun a b ↦ hP.nonneg b a) hp_le_l 0
    have hΘ_le : (Θᵀ *ᵥ V) 0 ≤ (Θᵀ *ᵥ equitySol e l P Θ l) 0 :=
      Matrix.mulVec_mono (fun a b ↦ hΘ b a) hV_le_Hl 0
    have hlt0 : e 0 + (Pᵀ *ᵥ p) 0 + (Θᵀ *ᵥ V) 0 < l 0 := by linarith
    obtain ⟨_, hV'0, hp'Phi, hV'Eqs⟩ := isMaximalSystemSol_iff.mp hsol'
    have hp0_nn : 0 ≤ p 0 := by
      rw [hp_lift, gaussLiftPair_fst_zero]
      have hsumP : 0 ≤ ∑ i : Fin n, P i.succ 0 * (p ∘ Fin.succ) i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.nonneg i.succ 0) (hp'Icc.1 i)
      have hsumΘ : 0 ≤ ∑ i : Fin n, Θ i.succ 0 * (V ∘ Fin.succ) i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΘ i.succ 0) (hV'0 i)
      exact mul_nonneg (div_nonneg hα.1 hden.le)
        (add_nonneg (add_nonneg (he 0) hsumP) hsumΘ)
    have hp_nn : 0 ≤ p := fun i ↦ Fin.cases hp0_nn (fun j ↦ hp'Icc.1 j) i
    have hV_nn : 0 ≤ V := fun i ↦
      Fin.cases (by rw [hV_lift, gaussLiftPair_snd_zero, Pi.zero_apply]) (fun j ↦ hV'0 j) i
    rw [isMaximalSystemSol_iff]
    refine ⟨⟨hp_nn, hp_le_l⟩, hV_nn, ?_, ?_⟩
    · ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [phiOne_apply]
        simp only [hlt0, ↓reduceIte]
        have hzero_eq := zero_lift_fixed_eq (e := e) (P := P) (Θ := Θ) hden.ne'
          (p ∘ Fin.succ) (V ∘ Fin.succ)
        rwa [← hp_lift, ← hV_lift] at hzero_eq
      · have hj := congrFun hp'Phi j
        have hasset := succ_assets_eq_of_lift hp_lift hV_lift j
        rw [phiOne_apply] at hj ⊢
        change (p ∘ Fin.succ) j = _
        rw [hj, gaussStepLiab_apply, hasset]
        have hmul : α * e j.succ + α * (Pᵀ *ᵥ p) j.succ + α * (Θᵀ *ᵥ V) j.succ =
            α * gaussStepCash e P α j + α * ((gaussStepRel P α)ᵀ *ᵥ (p ∘ Fin.succ)) j +
              α * ((gaussStepCross P Θ α)ᵀ *ᵥ (V ∘ Fin.succ)) j := by
          calc α * e j.succ + α * (Pᵀ *ᵥ p) j.succ + α * (Θᵀ *ᵥ V) j.succ
              = α * (e j.succ + (Pᵀ *ᵥ p) j.succ + (Θᵀ *ᵥ V) j.succ) := by ring
            _ = α * (gaussStepCash e P α j + ((gaussStepRel P α)ᵀ *ᵥ (p ∘ Fin.succ)) j +
                  ((gaussStepCross P Θ α)ᵀ *ᵥ (V ∘ Fin.succ)) j) := by rw [hasset]
            _ = _ := by ring
        rw [hmul]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hV0_zero : V 0 = 0 := by rw [hV_lift, gaussLiftPair_snd_zero]
        simp only [hlt0, ↓reduceIte, hV0_zero]
      · have hj := hV'Eqs j
        have hasset := succ_assets_eq_of_lift hp_lift hV_lift j
        change (V ∘ Fin.succ) j = _
        rw [hj, gaussStepLiab_apply, hasset]

/-- **One-step Gaussian reduction of the maximal clearing pair**: when bank `0` strictly defaults
at `(l, H(l))`, the maximal clearing pair on `Fin (n + 1)` equals the `gaussLiftPair` of the
maximal clearing pair of the reduced `Fin n` system. -/
theorem maximalClearingPair_succ_eq_gaussLift {n : ℕ} {e l : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : P.IsRowSubstochastic) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hΘsum : ∀ i, ∑ j, Θ i j < 1) (hα : α ∈ Set.Icc 0 1)
    (hdef0 : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ equitySol e l P Θ l) 0 < l 0) :
    maximalClearingPair e l P Θ α α α =
      gaussLiftPair e P Θ α
        (maximalClearingPair (gaussStepCash e P α) (gaussStepLiab l)
          (gaussStepRel P α) (gaussStepCross P Θ α) α α α).1
        (maximalClearingPair (gaussStepCash e P α) (gaussStepLiab l)
          (gaussStepRel P α) (gaussStepCross P Θ α) α α α).2 := by
  have hΘsub : Θ.IsRowSubstochastic := isRowSubstochastic_of_rowSum_lt_one hΘ hΘsum
  have hEig : ∀ v : Fin (n + 1) → ℝ, Θ *ᵥ v = v → v = 0 := no_eig_one_of_rowSum_lt_one hΘ hΘsum
  have hdiag := pivotDiag_lt_one he hl hP.nonneg hΘ (equitySol_nonneg e l P hΘsub hEig l) hdef0
  have hαP_lt : α * P 0 0 < 1 := (hdiag.2 α hα).1
  have he₁ := gaussStepCash_nonneg he hP.nonneg hα.1 hαP_lt
  have hl₁ := gaussStepLiab_nonneg hl
  have hP₁ := gaussStepRel_isRowSubstochastic hP hα hαP_lt
  have hΘ₁_nn := gaussStepCross_nonneg hP.nonneg hΘ hα.1 hαP_lt
  have hΘ₁_sum := gaussStepCross_rowSum_lt_one hP hΘ hΘsum hα hαP_lt
  have hΘ₁ := isRowSubstochastic_of_rowSum_lt_one hΘ₁_nn hΘ₁_sum
  have hEig₁ := no_eig_one_of_rowSum_lt_one hΘ₁_nn hΘ₁_sum
  have hgreat := isGreatest_maximalSystemSol he hl hP.nonneg hΘsub hEig hα hα hα
  have hgreat₁ := isGreatest_maximalSystemSol he₁ hl₁ hP₁.nonneg hΘ₁ hEig₁ hα hα hα
  set pair := maximalClearingPair e l P Θ α α α
  set pair₁ := maximalClearingPair (gaussStepCash e P α) (gaussStepLiab l)
    (gaussStepRel P α) (gaussStepCross P Θ α) α α α
  obtain ⟨hpair_lift, hpair_sub⟩ :=
    (isMaximalSystemSol_succ_iff he hl hP hΘ hΘsum hα hdef0 pair.1 pair.2).mp hgreat.1
  have hle₁ : (pair.1 ∘ Fin.succ, pair.2 ∘ Fin.succ) ≤ pair₁ := hgreat₁.2 hpair_sub
  let lifted := gaussLiftPair e P Θ α pair₁.1 pair₁.2
  have hlifted_mem : IsMaximalSystemSol e l P Θ α α α lifted.1 lifted.2 :=
    (isMaximalSystemSol_succ_iff he hl hP hΘ hΘsum hα hdef0 lifted.1 lifted.2).mpr
      ⟨rfl, hgreat₁.1⟩
  have hle₂ : lifted ≤ pair := hgreat.2 hlifted_mem
  have hle₂_succ : pair₁ ≤ (pair.1 ∘ Fin.succ, pair.2 ∘ Fin.succ) :=
    ⟨fun j ↦ hle₂.1 j.succ, fun j ↦ hle₂.2 j.succ⟩
  have hcomp_eq : (pair.1 ∘ Fin.succ, pair.2 ∘ Fin.succ) = pair₁ := le_antisymm hle₁ hle₂_succ
  exact hpair_lift.trans (congrArg₂ (gaussLiftPair e P Θ α)
    (congrArg Prod.fst hcomp_eq) (congrArg Prod.snd hcomp_eq))

end PivotReduction

/-! ### 2. Full recursive Gaussian elimination algorithm -/

section GaussianAlgorithm

/-- Recursive Gaussian elimination algorithm computing the maximal clearing pair on `Fin n` for
`α = β = γ ∈ [0, 1]` and `‖Θ‖_∞ < 1`:
- For `n = 0`, returns `(Fin.elim0, Fin.elim0)`.
- For `n + 1`, if every bank is solvent at `l` (`l i ≤ e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ H(l)) i`),
  returns `(l, H(l))`; otherwise chooses a defaulting pivot `k`, swaps `0` and `k`, reduces to `n`
  via `gaussStepCash`, `gaussStepLiab`, `gaussStepRel`, `gaussStepCross`, lifts via `gaussLiftPair`,
  and unswaps `0` and `k`. -/
@[expose] noncomputable def gaussianClearingPair :
    ∀ n : ℕ, (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → ℝ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0, _, _, _, _, _ => (Fin.elim0, Fin.elim0)
  | n + 1, e, l, P, Θ, α => by
    classical
    exact if h : ∀ i, l i ≤ e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ equitySol e l P Θ l) i then
      (l, equitySol e l P Θ l)
    else
      let k := Classical.choose (not_forall.mp h)
      let σ := Equiv.swap (0 : Fin (n + 1)) k
      let e' := e ∘ σ
      let l' := l ∘ σ
      let P' := P.submatrix σ σ
      let Θ' := Θ.submatrix σ σ
      let subPair := gaussianClearingPair n (gaussStepCash e' P' α) (gaussStepLiab l')
        (gaussStepRel P' α) (gaussStepCross P' Θ' α) α
      let lifted := gaussLiftPair e' P' Θ' α subPair.1 subPair.2
      (lifted.1 ∘ σ, lifted.2 ∘ σ)

/-- Definitional equation for `gaussianClearingPair` at `n = 0`. -/
@[simp]
theorem gaussianClearingPair_zero (e l : Fin 0 → ℝ) (P Θ : Matrix (Fin 0) (Fin 0) ℝ) (α : ℝ) :
    gaussianClearingPair 0 e l P Θ α = (Fin.elim0, Fin.elim0) := rfl

/-- Definitional equation for `gaussianClearingPair` at `n + 1` in the solvent base case. -/
theorem gaussianClearingPair_succ_of_le {n : ℕ} (e l : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ)
    (h : ∀ i, l i ≤ e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ equitySol e l P Θ l) i) :
    gaussianClearingPair (n + 1) e l P Θ α = (l, equitySol e l P Θ l) := by
  classical
  dsimp only [gaussianClearingPair]
  simp [h]

/-- **Correctness of Gaussian elimination**: under the standing network hypotheses `0 ≤ e, l`, `P`
row-substochastic, `Θ ≥ 0` with `‖Θ‖_∞ < 1`, and `α ∈ [0, 1]`, `gaussianClearingPair n e l P Θ α`
equals the maximal clearing pair `maximalClearingPair e l P Θ α α α`. -/
theorem gaussianClearingPair_eq_maximalClearingPair (n : ℕ) {e l : Fin n → ℝ}
    {P Θ : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : P.IsRowSubstochastic) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hΘsum : ∀ i, ∑ j, Θ i j < 1) (hα : α ∈ Set.Icc 0 1) :
    gaussianClearingPair n e l P Θ α = maximalClearingPair e l P Θ α α α := by
  classical
  induction n with
  | zero =>
    rw [gaussianClearingPair_zero]
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | succ n ih =>
    have hΘsub : Θ.IsRowSubstochastic := isRowSubstochastic_of_rowSum_lt_one hΘ hΘsum
    have hEig : ∀ v : Fin (n + 1) → ℝ, Θ *ᵥ v = v → v = 0 :=
      no_eig_one_of_rowSum_lt_one hΘ hΘsum
    by_cases hfull : ∀ i, l i ≤ e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ equitySol e l P Θ l) i
    · rw [gaussianClearingPair_succ_of_le e l P Θ α hfull]
      exact (maximalClearingPair_eq_of_le_assets_at_liab he hl hP.nonneg hΘsub hEig hα hα hα
        hfull).symm
    · have hgauss_step :
          gaussianClearingPair (n + 1) e l P Θ α =
            let k := Classical.choose (not_forall.mp hfull)
            let σ := Equiv.swap (0 : Fin (n + 1)) k
            let e' := e ∘ σ
            let l' := l ∘ σ
            let P' := P.submatrix σ σ
            let Θ' := Θ.submatrix σ σ
            let subPair := gaussianClearingPair n (gaussStepCash e' P' α) (gaussStepLiab l')
              (gaussStepRel P' α) (gaussStepCross P' Θ' α) α
            let lifted := gaussLiftPair e' P' Θ' α subPair.1 subPair.2
            (lifted.1 ∘ σ, lifted.2 ∘ σ) := by
        dsimp only [gaussianClearingPair]
        simp [hfull]
      rw [hgauss_step]
      dsimp only
      set k := Classical.choose (not_forall.mp hfull)
      set σ := Equiv.swap (0 : Fin (n + 1)) k
      set e' := e ∘ σ
      set l' := l ∘ σ
      set P' := P.submatrix σ σ
      set Θ' := Θ.submatrix σ σ
      have hk_lt : e k + (Pᵀ *ᵥ l) k + (Θᵀ *ᵥ equitySol e l P Θ l) k < l k :=
        lt_of_not_ge (Classical.choose_spec (not_forall.mp hfull))
      have he' : 0 ≤ e' := fun i ↦ he (σ i)
      have hl' : 0 ≤ l' := fun i ↦ hl (σ i)
      have hP' : P'.IsRowSubstochastic := isRowSubstochastic_submatrix_equiv σ hP
      have hΘ'_nn : ∀ i j, 0 ≤ Θ' i j := fun i j ↦ hΘ (σ i) (σ j)
      have hΘ'_sum : ∀ i, ∑ j, Θ' i j < 1 := fun i ↦ by
        simp only [Θ', Matrix.submatrix_apply]
        rw [Equiv.sum_comp σ fun j ↦ Θ (σ i) j]
        exact hΘsum (σ i)
      have hΘ'sub : Θ'.IsRowSubstochastic := isRowSubstochastic_of_rowSum_lt_one hΘ'_nn hΘ'_sum
      have hEig' : ∀ v : Fin (n + 1) → ℝ, Θ' *ᵥ v = v → v = 0 :=
        no_eig_one_of_rowSum_lt_one hΘ'_nn hΘ'_sum
      have hdef0 : e' 0 + (P'ᵀ *ᵥ l') 0 + (Θ'ᵀ *ᵥ equitySol e' l' P' Θ' l') 0 < l' 0 := by
        have hH_eq := equitySol_comp_equiv σ e l P hΘsub hEig l
        have hP_eq := transpose_submatrix_mulVec σ P l
        have hΘ_eq := transpose_submatrix_mulVec σ Θ (equitySol e l P Θ l)
        rw [hH_eq, hP_eq, hΘ_eq]
        simpa only [e', l', σ, Function.comp_apply, Equiv.swap_apply_left] using hk_lt
      have hdiag :=
        pivotDiag_lt_one he' hl' hP'.nonneg hΘ'_nn (equitySol_nonneg e' l' P' hΘ'sub hEig' l') hdef0
      have hαP_lt : α * P' 0 0 < 1 := (hdiag.2 α hα).1
      have hsub_eq :
          gaussianClearingPair n (gaussStepCash e' P' α) (gaussStepLiab l')
            (gaussStepRel P' α) (gaussStepCross P' Θ' α) α =
          maximalClearingPair (gaussStepCash e' P' α) (gaussStepLiab l')
            (gaussStepRel P' α) (gaussStepCross P' Θ' α) α α α :=
        ih (gaussStepCash_nonneg he' hP'.nonneg hα.1 hαP_lt) (gaussStepLiab_nonneg hl')
          (gaussStepRel_isRowSubstochastic hP' hα hαP_lt)
          (gaussStepCross_nonneg hP'.nonneg hΘ'_nn hα.1 hαP_lt)
          (gaussStepCross_rowSum_lt_one hP' hΘ'_nn hΘ'_sum hα hαP_lt)
      rw [hsub_eq, ← maximalClearingPair_succ_eq_gaussLift he' hl' hP' hΘ'_nn hΘ'_sum hα hdef0,
        maximalClearingPair_comp_equiv σ he hl hP.nonneg hΘsub hEig hα hα hα]
      have hσ_invol : ∀ i : Fin (n + 1), σ (σ i) = i := Equiv.swap_apply_self 0 k
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        simp only [Function.comp_apply, hσ_invol]

end GaussianAlgorithm

end Papers.arxiv_2212_13188
