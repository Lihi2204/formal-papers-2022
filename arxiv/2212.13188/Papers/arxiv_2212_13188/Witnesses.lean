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

public import Papers.arxiv_2212_13188.GaussianMethod
public import Papers.arxiv_2212_13188.IntegerProgramming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2212.13188`)

Concrete non-degenerate interbank financial networks with `N > 1` banks, nontrivial cross-holdings
`Θ ≠ 0`, and default charges `(α, β, γ) ∈ (0, 1)³` verifying joint satisfiability and concrete
evaluation of all main theorems across Sections 2–4:

1. **2-bank distinct-parameter witness (`α = 1/2, β = 2/3, γ = 4/5`, `Θ ≠ 0`)**:
   explicit computation of `minimalClearingPair = (![1, 55 / 48], ![55 / 48, 0])` strictly below
   `maximalClearingPair = (![1, 2], ![2, 0])`, together with **P1** and **P2** optimality
   certifications.
2. **3-bank cross-holding Gaussian witness (`N = 3`, `α = β = γ = 1/2`, `Θ ≠ 0`)**:
   explicit verification that bank `1` defaults strictly at `(l, H(l))` (triggering pivot
   elimination in `gaussianClearingPair`) while banks `0` and `2` stay solvent with mutually
   coupled positive equity `V* = (![32 / 15, 0, 23 / 15])`, matching
   `gaussianClearingPair 3 e l P Θ (1 / 2) = maximalClearingPair e l P Θ (1 / 2) (1 / 2) (1 / 2)`.

## Main declarations

- `Papers.arxiv_2212_13188.witnessTwoDistinct_clearingPairs`: joint non-degenerate 2-bank witness
  with distinct `(α, β, γ) ∈ (0, 1)`, `Θ ≠ 0`, `minimalClearingPair < maximalClearingPair`, and
  **P1**/**P2** optimality verification.
- `Papers.arxiv_2212_13188.witnessThreeCross_gaussian`: joint non-degenerate 3-bank witness with
  `Θ ≠ 0`, strict partial default at `(l, H(l))`, and explicit `gaussianClearingPair` /
  `maximalClearingPair` computation.

## Source correspondence

- Exercises the main clearing-pair, MILP (**P1**/**P2**), and Gaussian elimination results of
  `Kabanov-Sidorenko.tex` (Sections 2–4) on non-degenerate
  networks with `Θ ≠ 0` and `N ∈ {2, 3}`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### 1. Non-degenerate 2-bank network with distinct `(α, β, γ)` and `Θ ≠ 0` -/

section WitnessTwoDistinct

private noncomputable def w2Cash : Fin 2 → ℝ := ![1, 1 / 2]

private def w2LiabMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0

private noncomputable def w2Cross : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / 4

private lemma w2Cash_nonneg : 0 ≤ w2Cash := fun i ↦ by
  fin_cases i <;> norm_num [w2Cash]

private lemma w2LiabMat_nonneg : ∀ i j, 0 ≤ w2LiabMat i j := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [w2LiabMat]

private lemma w2LiabMat_diag_zero : ∀ i, w2LiabMat i i = 0 := fun i ↦ by
  fin_cases i <;> norm_num [w2LiabMat]

private lemma w2TotalLiab_eq : totalLiabilities w2LiabMat = ![1, 2] := by
  ext i
  fin_cases i <;> simp [totalLiabilities_apply, w2LiabMat]

private lemma w2TotalLiab_nonneg : 0 ≤ totalLiabilities w2LiabMat := by
  rw [w2TotalLiab_eq]
  intro i; fin_cases i <;> norm_num

private lemma w2Rel_isRowSubstochastic :
    (relativeLiabilities w2LiabMat).IsRowSubstochastic :=
  relativeLiabilities_isRowSubstochastic w2LiabMat_nonneg

private lemma w2Cross_nonneg : ∀ i j, 0 ≤ w2Cross i j := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [w2Cross]

private lemma w2Cross_rowSum_lt_one : ∀ i : Fin 2, ∑ j : Fin 2, w2Cross i j < 1 := fun i ↦ by
  fin_cases i <;> simp [w2Cross, Fin.sum_univ_two] <;> norm_num

private lemma w2Cross_isRowSubstochastic : w2Cross.IsRowSubstochastic :=
  isRowSubstochastic_of_rowSum_lt_one w2Cross_nonneg w2Cross_rowSum_lt_one

private lemma w2Cross_no_eig_one : ∀ v : Fin 2 → ℝ, w2Cross *ᵥ v = v → v = 0 :=
  no_eig_one_of_rowSum_lt_one w2Cross_nonneg w2Cross_rowSum_lt_one

private lemma w2Rel_transpose_mulVec (v : Fin 2 → ℝ) :
    (relativeLiabilities w2LiabMat)ᵀ *ᵥ v = ![v 1, v 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w2LiabMat]

private lemma w2Cross_transpose_mulVec (v : Fin 2 → ℝ) :
    w2Crossᵀ *ᵥ v = ![1 / 4 * v 1, 1 / 4 * v 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w2Cross]

/-- **Joint intended-domain 2-bank witness (`N = 2`, `Θ ≠ 0`, distinct `(α, β, γ) ∈ (0, 1)`)**:
exhibits a genuine 2-bank network with nontrivial cross-holdings (`Θ ≠ 0`) and distinct default
parameters `α = 1 / 2`, `β = 2 / 3`, `γ = 4 / 5` on which all Section 2 and Section 3 standing
hypotheses hold simultaneously, `minimalClearingPair = (![1, 55 / 48], ![55 / 48, 0])` is strictly
smaller than `maximalClearingPair = (![1, 2], ![2, 0])`, Problem **P1** attains
`maximalClearingPair`, and Problem **P2** attains `minimalClearingPair`. -/
theorem witnessTwoDistinct_clearingPairs :
    ∃ (e : Fin 2 → ℝ) (lMat Θ : Matrix (Fin 2) (Fin 2) ℝ) (α β γ : ℝ),
      (∀ i, 0 < e i) ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ ≠ 0 ∧ Θ.IsRowSubstochastic ∧ (∀ v, Θ *ᵥ v = v → v = 0) ∧
        α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ γ ∈ Set.Ioo 0 1 ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        let pMin : Fin 2 → ℝ := ![1, 55 / 48]
        let VMin : Fin 2 → ℝ := ![55 / 48, 0]
        let pMax : Fin 2 → ℝ := ![1, 2]
        let VMax : Fin 2 → ℝ := ![2, 0]
        minimalClearingPair e l P Θ α β γ = (pMin, VMin) ∧
          maximalClearingPair e l P Θ α β γ = (pMax, VMax) ∧
          minimalClearingPair e l P Θ α β γ < maximalClearingPair e l P Θ α β γ ∧
          IsClearingPair e l P Θ α β γ pMin VMin ∧
          IsClearingPair e l P Θ α β γ pMax VMax ∧
          (∃ (a₁ : Fin 2 → Bool) (p₁ V₁ : Fin 2 → ℝ),
            IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ) a₁ p₁ V₁ ∧
            IsMaxOn (fun apv ↦ milpObjective (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
                apv.1 apv.2.1 apv.2.2)
              {apv | IsP1Admissible e l P Θ α β γ (equityBoundMax e l P Θ)
                apv.1 apv.2.1 apv.2.2} (a₁, p₁, V₁) ∧
            (p₁, V₁) = (pMax, VMax)) ∧
          (∃ (a₂ : Fin 2 → Bool) (p₂ V₂ : Fin 2 → ℝ),
            IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
              a₂ p₂ V₂ ∧
            IsMinOn (fun apv ↦ milpObjective (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
                apv.1 apv.2.1 apv.2.2)
              {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ)
                (assetsBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2} (a₂, p₂, V₂) ∧
            (p₂, V₂) = (pMin, VMin)) := by
  let l := totalLiabilities w2LiabMat
  let P := relativeLiabilities w2LiabMat
  let α : ℝ := 1 / 2
  let β : ℝ := 2 / 3
  let γ : ℝ := 4 / 5
  have hαcc : α ∈ Set.Icc 0 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hβcc : β ∈ Set.Icc 0 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hγcc : γ ∈ Set.Icc 0 1 := ⟨by norm_num [γ], by norm_num [γ]⟩
  let pMin : Fin 2 → ℝ := ![1, 55 / 48]
  let VMin : Fin 2 → ℝ := ![55 / 48, 0]
  let pMax : Fin 2 → ℝ := ![1, 2]
  let VMax : Fin 2 → ℝ := ![2, 0]
  have hΘne : w2Cross ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [w2Cross] at h01
  have hcpMin : IsClearingPair w2Cash l P w2Cross α β γ pMin VMin := by
    rw [isClearingPair_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [pMin], fun i ↦ ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [VMin], fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · change pMin i ≤ totalLiabilities w2LiabMat i
      rw [w2TotalLiab_eq]; fin_cases i <;> norm_num [pMin]
    · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec]
      fin_cases i <;> norm_num [w2Cash, pMin, VMin]
    · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec,
        show l i = totalLiabilities w2LiabMat i from rfl, w2TotalLiab_eq]
      fin_cases i
      · left; norm_num [pMin]
      · right; norm_num [w2Cash, α, β, γ, pMin, VMin]
    · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec,
        show l i = totalLiabilities w2LiabMat i from rfl, w2TotalLiab_eq]
      fin_cases i <;> norm_num [w2Cash, pMin, VMin]
  have hcpMax : IsClearingPair w2Cash l P w2Cross α β γ pMax VMax := by
    rw [isClearingPair_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [pMax], fun i ↦ ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [VMax], fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · change pMax i ≤ totalLiabilities w2LiabMat i
      rw [w2TotalLiab_eq]
    · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec]
      fin_cases i <;> norm_num [w2Cash, pMax, VMax]
    · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec,
        show l i = totalLiabilities w2LiabMat i from rfl, w2TotalLiab_eq]
      fin_cases i <;> left <;> norm_num [pMax]
    · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec,
        show l i = totalLiabilities w2LiabMat i from rfl, w2TotalLiab_eq]
      fin_cases i <;> norm_num [w2Cash, pMax, VMax]
  have hMax_eq : maximalClearingPair w2Cash l P w2Cross α β γ = (pMax, VMax) := by
    have hgreat := isGreatest_clearingPairs w2Cash_nonneg w2TotalLiab_nonneg
      w2Rel_isRowSubstochastic.nonneg w2Cross_isRowSubstochastic w2Cross_no_eig_one hαcc hβcc hγcc
    have hle1 : (pMax, VMax) ≤ maximalClearingPair w2Cash l P w2Cross α β γ :=
      hgreat.2 (mem_clearingPairs_iff.mpr hcpMax)
    have hmax_mem : IsClearingPair w2Cash l P w2Cross α β γ
        (maximalClearingPair w2Cash l P w2Cross α β γ).1
        (maximalClearingPair w2Cash l P w2Cross α β γ).2 :=
      mem_clearingPairs_iff.mp hgreat.1
    have hp_le : (maximalClearingPair w2Cash l P w2Cross α β γ).1 ≤ pMax := fun i ↦ by
      have hli := (isClearingPair_iff.mp hmax_mem).1.2 i
      rw [show l i = totalLiabilities w2LiabMat i from rfl, w2TotalLiab_eq] at hli
      fin_cases i <;> simpa [pMax] using hli
    have hp_eq : (maximalClearingPair w2Cash l P w2Cross α β γ).1 = pMax :=
      le_antisymm hp_le hle1.1
    have hV_eq : (maximalClearingPair w2Cash l P w2Cross α β γ).2 = VMax := by
      have hV1 := eq_equitySol_of_isClearingPair w2Cross_isRowSubstochastic w2Cross_no_eig_one
        hmax_mem
      have hV2 := eq_equitySol_of_isClearingPair w2Cross_isRowSubstochastic w2Cross_no_eig_one
        hcpMax
      rw [hV1, hp_eq, ← hV2]
    exact Prod.ext hp_eq hV_eq
  have hMin_eq : minimalClearingPair w2Cash l P w2Cross α β γ = (pMin, VMin) := by
    have hleast := isLeast_clearingPairs w2Cash_nonneg w2TotalLiab_nonneg
      w2Rel_isRowSubstochastic.nonneg w2Cross_isRowSubstochastic w2Cross_no_eig_one hαcc hβcc hγcc
    have hle1 : minimalClearingPair w2Cash l P w2Cross α β γ ≤ (pMin, VMin) :=
      hleast.2 (mem_clearingPairs_iff.mpr hcpMin)
    have hmin_mem : IsClearingPair w2Cash l P w2Cross α β γ
        (minimalClearingPair w2Cash l P w2Cross α β γ).1
        (minimalClearingPair w2Cash l P w2Cross α β γ).2 :=
      mem_clearingPairs_iff.mp hleast.1
    set q := (minimalClearingPair w2Cash l P w2Cross α β γ).1
    set W := (minimalClearingPair w2Cash l P w2Cross α β γ).2
    have hq_cp := isClearingPair_iff.mp hmin_mem
    have hq_le_pMin : q ≤ pMin := hle1.1
    have hW_le_VMin : W ≤ VMin := hle1.2
    have hW1 : W 1 = 0 := le_antisymm (by simpa [VMin] using hW_le_VMin 1) (hq_cp.2.1 1)
    have hq0 : q 0 = 1 := by
      have hl0_eq : l 0 = 1 := by
        change totalLiabilities w2LiabMat 0 = 1; rw [w2TotalLiab_eq]; rfl
      have hl1_eq : l 1 = 2 := by
        change totalLiabilities w2LiabMat 1 = 2; rw [w2TotalLiab_eq]; rfl
      by_contra hq0_ne
      have h0 := (hq_cp.2.2.2.1 0).resolve_left (hl0_eq ▸ hq0_ne)
      rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec] at h0
      have hq0_le : q 0 ≤ 1 := by simpa [pMin] using hq_le_pMin 0
      have hq1_le : q 1 ≤ 55 / 48 := by simpa [pMin] using hq_le_pMin 1
      simp only [Matrix.cons_val_zero, w2Cash, α, β, γ, hW1, mul_zero, add_zero] at h0
      have hq1_eq : q 1 = 1 / 4 + 2 / 3 * q 0 := by
        rcases hq_cp.2.2.2.1 1 with h1 | h1
        · rw [hl1_eq] at h1; linarith
        · rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec] at h1
          have hW0_eq : W 0 = 0 := by
            have hW0 := hq_cp.2.2.2.2 0
            have hne0 : q 0 ≠ l 0 := hl0_eq ▸ hq0_ne
            simpa [hne0] using hW0
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w2Cash, α, β, γ, hW0_eq,
            mul_zero, add_zero] at h1
          linarith
      linarith
    have hq1_lt : q 1 < l 1 := by
      have hl1_eq : l 1 = 2 := by
        change totalLiabilities w2LiabMat 1 = 2; rw [w2TotalLiab_eq]; rfl
      have hq1_le : q 1 ≤ 55 / 48 := by simpa [pMin] using hq_le_pMin 1
      rw [hl1_eq]; linarith
    have hW0 : W 0 = q 1 := by
      have hl0_eq : l 0 = 1 := by
        change totalLiabilities w2LiabMat 0 = 1; rw [w2TotalLiab_eq]; rfl
      have hW0' := hq_cp.2.2.2.2 0
      have hq0_l0 : q 0 = l 0 := by rw [hl0_eq]; exact hq0
      rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec] at hW0'
      simp only [hq0_l0, ↓reduceIte, Matrix.cons_val_zero, w2Cash, hW1, mul_zero, add_zero,
        hl0_eq] at hW0'
      linarith
    have hq1 : q 1 = 55 / 48 := by
      have hprio1 := (hq_cp.2.2.2.1 1).resolve_left hq1_lt.ne
      rw [w2Rel_transpose_mulVec, w2Cross_transpose_mulVec] at hprio1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w2Cash, α, β, γ, hq0, mul_one,
        hW0] at hprio1
      linarith
    have hp_eq : q = pMin := by ext i; fin_cases i <;> simp [pMin, hq0, hq1]
    have hW_eq : W = VMin := by ext i; fin_cases i <;> simp [VMin, hW0, hW1, hq1]
    exact Prod.ext hp_eq hW_eq
  have hlt_pairs : minimalClearingPair w2Cash l P w2Cross α β γ <
      maximalClearingPair w2Cash l P w2Cross α β γ := by
    rw [hMin_eq, hMax_eq]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [pMin, pMax],
        fun i ↦ by fin_cases i <;> norm_num [VMin, VMax]⟩, fun hge ↦ ?_⟩
    have h1 := hge.1 1
    norm_num [pMin, pMax] at h1
  let f : Fin 2 → ℝ := fun _ ↦ 1
  have hf_pos : ∀ i, 0 < f i := fun _ ↦ zero_lt_one
  have hf_nn : ∀ i, 0 ≤ f i := fun _ ↦ zero_le_one
  obtain ⟨⟨a₁, p₁, V₁⟩, hadm₁, hmax₁⟩ := exists_isMaxOn_p1Admissible f f f w2Cash_nonneg
    w2TotalLiab_nonneg w2Rel_isRowSubstochastic.nonneg w2Cross_isRowSubstochastic w2Cross_no_eig_one
    hαcc hβcc hγcc
  have hadm₁_prop : IsP1Admissible w2Cash l P w2Cross α β γ
      (equityBoundMax w2Cash l P w2Cross) a₁ p₁ V₁ := Set.mem_ofPred_eq.mp hadm₁
  have hP1_eq : (p₁, V₁) = maximalClearingPair w2Cash l P w2Cross α β γ :=
    p1Opt_eq_maximalClearingPair hf_pos hf_pos hf_pos w2Cash_nonneg w2TotalLiab_nonneg
      w2Rel_isRowSubstochastic.nonneg w2Cross_isRowSubstochastic w2Cross_no_eig_one hαcc hβcc hγcc
      hadm₁_prop hmax₁
  obtain ⟨⟨a₂, p₂, V₂⟩, hadm₂, hmin₂⟩ := exists_isMinOn_p2Admissible f f f hf_nn hf_nn hf_pos
    w2Cash_nonneg w2TotalLiab_nonneg w2Rel_isRowSubstochastic.nonneg w2Cross_isRowSubstochastic
    w2Cross_no_eig_one hαcc hβcc hγcc
  have hadm₂_prop : IsP2Admissible w2Cash l P w2Cross α β γ
      (equityBoundMax w2Cash l P w2Cross) (assetsBoundMax w2Cash l P w2Cross) a₂ p₂ V₂ :=
    Set.mem_ofPred_eq.mp hadm₂
  have hP2_sol := p2Opt_isLeast_isP2SystemSol_and_le_minimalClearingPair hf_pos hf_pos hf_pos
    w2Cash_nonneg w2TotalLiab_nonneg w2Rel_isRowSubstochastic.nonneg w2Cross_isRowSubstochastic
    w2Cross_no_eig_one hαcc hβcc hγcc hadm₂_prop hmin₂
  have hP2_eq_min : (p₂, V₂) = (pMin, VMin) := by
    have hl0_eq : totalLiabilities w2LiabMat 0 = 1 := by rw [w2TotalLiab_eq]; rfl
    have hl1_eq : totalLiabilities w2LiabMat 1 = 2 := by rw [w2TotalLiab_eq]; rfl
    have hle_min : (p₂, V₂) ≤ (pMin, VMin) := by
      have h1 : p₂ ≤ minimalClearingVector w2Cash l P w2Cross α β γ := hP2_sol.2.1
      have h2 : V₂ ≤ equitySol w2Cash l P w2Cross
          (minimalClearingVector w2Cash l P w2Cross α β γ) := hP2_sol.2.2.1
      exact ⟨h1.trans_eq (congrArg Prod.fst hMin_eq), h2.trans_eq (congrArg Prod.snd hMin_eq)⟩
    have hsys_prop : IsP2SystemSol w2Cash (totalLiabilities w2LiabMat)
        (relativeLiabilities w2LiabMat) w2Cross α β γ p₂ V₂ :=
      Set.mem_ofPred_eq.mp hP2_sol.1.1
    have hsys := isP2SystemSol_iff.mp hsys_prop
    have hV2_1 : V₂ 1 = 0 :=
      le_antisymm (by simpa [VMin] using hle_min.2 1) (hsys.2.1 1)
    have hp2_0_le : p₂ 0 ≤ 1 := by simpa [pMin] using hle_min.1 0
    have hp2_1_le : p₂ 1 ≤ 55 / 48 := by simpa [pMin] using hle_min.1 1
    have hp2_1_eq : p₂ 1 = 1 / 4 + 2 / 3 * p₂ 0 + 1 / 5 * V₂ 0 := by
      have h1 := congrFun hsys.2.2.1 1
      rw [phiZero_apply, w2Rel_transpose_mulVec, w2Cross_transpose_mulVec, hl1_eq] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w2Cash, α, β, γ] at h1
      have hV2_0_le : V₂ 0 ≤ 55 / 48 := by simpa [VMin] using hle_min.2 0
      rw [min_eq_left (by linarith)] at h1
      linarith
    have hp2_0 : p₂ 0 = 1 := by
      have h0 := congrFun hsys.2.2.1 0
      rw [phiZero_apply, w2Rel_transpose_mulVec, w2Cross_transpose_mulVec, hl0_eq] at h0
      simp only [Matrix.cons_val_zero, w2Cash, α, β, γ, hV2_1, mul_zero, add_zero] at h0
      have hV2_0_nn : 0 ≤ V₂ 0 := hsys.2.1 0
      rcases min_choice (1 / 2 * 1 + 2 / 3 * p₂ 1) 1 with hm | hm
      · rw [hm] at h0; linarith
      · rw [hm] at h0; exact h0
    have hy0_gt : totalLiabilities w2LiabMat 0 <
        defaultAssetsMap w2Cash (relativeLiabilities w2LiabMat) w2Cross α β γ p₂ V₂ 0 := by
      rw [defaultAssetsMap_apply, w2Rel_transpose_mulVec, w2Cross_transpose_mulVec, hl0_eq]
      simp only [Matrix.cons_val_zero, w2Cash, α, β, γ, hV2_1, mul_zero, add_zero]
      have hV2_0_nn : 0 ≤ V₂ 0 := hsys.2.1 0
      linarith
    have hV2_0 : V₂ 0 = p₂ 1 := by
      have hG0 := congrFun hsys.2.2.2 0
      rw [checkGPos_apply] at hG0
      simp only [hy0_gt, ↓reduceIte] at hG0
      simp only [assetsMap_apply, w2Rel_transpose_mulVec, w2Cross_transpose_mulVec,
        Matrix.cons_val_zero, w2Cash, hV2_1, mul_zero, add_zero, hl0_eq] at hG0
      have hp2_1_nn : 0 ≤ p₂ 1 := hsys.1.1 1
      rw [show 1 + p₂ 1 - 1 = p₂ 1 by ring, max_eq_left hp2_1_nn] at hG0
      exact hG0
    have hp2_1 : p₂ 1 = 55 / 48 := by linarith
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> simp [pMin, hp2_0, hp2_1]
    · fin_cases i <;> simp [VMin, hV2_0, hV2_1, hp2_1]
  exact ⟨w2Cash, w2LiabMat, w2Cross, α, β, γ,
    fun i ↦ by fin_cases i <;> norm_num [w2Cash],
    w2LiabMat_nonneg, w2LiabMat_diag_zero, hΘne,
    w2Cross_isRowSubstochastic, w2Cross_no_eig_one,
    ⟨by norm_num [α], by norm_num [α]⟩, ⟨by norm_num [β], by norm_num [β]⟩,
    ⟨by norm_num [γ], by norm_num [γ]⟩,
    hMin_eq, hMax_eq, hlt_pairs, hcpMin, hcpMax,
    ⟨a₁, p₁, V₁, hadm₁_prop, hmax₁, hP1_eq.trans hMax_eq⟩,
    ⟨a₂, p₂, V₂, hadm₂_prop, hmin₂, hP2_eq_min⟩⟩

end WitnessTwoDistinct

/-! ### 2. Non-degenerate 3-bank Gaussian elimination witness (`N = 3`, `Θ ≠ 0`, partial default) -/

section WitnessThreeGaussian

private noncomputable def w3Cash : Fin 3 → ℝ := ![1, 1 / 2, 2]

private def w3LiabMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then 2
    else if i = 2 ∧ j = 0 then 1
    else if i = 2 ∧ j = 1 then 1
    else 0

private noncomputable def w3Cross : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 4 else 0

private lemma w3Cash_nonneg : 0 ≤ w3Cash := fun i ↦ by
  fin_cases i <;> norm_num [w3Cash]

private lemma w3LiabMat_nonneg : ∀ i j, 0 ≤ w3LiabMat i j := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [w3LiabMat]

private lemma w3LiabMat_diag_zero : ∀ i, w3LiabMat i i = 0 := fun i ↦ by
  fin_cases i <;> norm_num [w3LiabMat]

private lemma w3TotalLiab_eq : totalLiabilities w3LiabMat = ![1, 2, 2] := by
  ext i
  fin_cases i
  · simp [totalLiabilities_apply, w3LiabMat]
  · simp [totalLiabilities_apply, w3LiabMat]
  · simp [totalLiabilities_apply, w3LiabMat, Fin.sum_univ_three]; norm_num

private lemma w3TotalLiab_nonneg : 0 ≤ totalLiabilities w3LiabMat := by
  rw [w3TotalLiab_eq]
  intro i; fin_cases i <;> norm_num

private lemma w3Rel_isRowSubstochastic :
    (relativeLiabilities w3LiabMat).IsRowSubstochastic :=
  relativeLiabilities_isRowSubstochastic w3LiabMat_nonneg

private lemma w3Cross_nonneg : ∀ i j, 0 ≤ w3Cross i j := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [w3Cross]

private lemma w3Cross_rowSum_lt_one : ∀ i : Fin 3, ∑ j : Fin 3, w3Cross i j < 1 := fun i ↦ by
  fin_cases i <;> simp [w3Cross] <;> norm_num

private lemma w3Rel_transpose_mulVec (v : Fin 3 → ℝ) :
    (relativeLiabilities w3LiabMat)ᵀ *ᵥ v = ![v 1 + 1 / 2 * v 2, 1 / 2 * v 2, v 0] := by
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      relativeLiabilities_apply, totalLiabilities_apply, w3LiabMat]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      relativeLiabilities_apply, totalLiabilities_apply, w3LiabMat]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      relativeLiabilities_apply, totalLiabilities_apply, w3LiabMat]
    norm_num

private lemma w3Cross_transpose_mulVec (v : Fin 3 → ℝ) :
    w3Crossᵀ *ᵥ v = ![1 / 4 * v 2, 0, 1 / 4 * v 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, w3Cross]

/-- **Joint intended-domain 3-bank witness (`N = 3`, `Θ ≠ 0`, strict partial default + Gaussian
elimination)**: exhibits a 3-bank network with `Θ ≠ 0`, `‖Θ‖_∞ < 1`, and `α = β = γ = 1 / 2` where
bank `1` defaults strictly at `(l, H(l))` (triggering pivot elimination in `gaussianClearingPair`)
while banks `0` and `2` remain solvent with coupled positive equity, and `gaussianClearingPair`
computes `maximalClearingPair = (![1, 3 / 4, 2], ![32 / 15, 0, 23 / 15])`. -/
theorem witnessThreeCross_gaussian :
    ∃ (e : Fin 3 → ℝ) (lMat Θ : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ),
      (∀ i, 0 < e i) ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ ≠ 0 ∧ (∀ i j, 0 ≤ Θ i j) ∧ (∀ i, ∑ j, Θ i j < 1) ∧
        α ∈ Set.Ioo 0 1 ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        let pMax : Fin 3 → ℝ := ![1, 3 / 4, 2]
        let VMax : Fin 3 → ℝ := ![32 / 15, 0, 23 / 15]
        e 1 + (Pᵀ *ᵥ l) 1 + (Θᵀ *ᵥ equitySol e l P Θ l) 1 < l 1 ∧
          gaussianClearingPair 3 e l P Θ α = (pMax, VMax) ∧
          maximalClearingPair e l P Θ α α α = (pMax, VMax) ∧
          IsClearingPair e l P Θ α α α pMax VMax := by
  let l := totalLiabilities w3LiabMat
  let P := relativeLiabilities w3LiabMat
  let α : ℝ := 1 / 2
  have hαcc : α ∈ Set.Icc 0 1 := ⟨by norm_num [α], by norm_num [α]⟩
  let pMax : Fin 3 → ℝ := ![1, 3 / 4, 2]
  let VMax : Fin 3 → ℝ := ![32 / 15, 0, 23 / 15]
  have hΘsub : w3Cross.IsRowSubstochastic :=
    isRowSubstochastic_of_rowSum_lt_one w3Cross_nonneg w3Cross_rowSum_lt_one
  have hEig : ∀ v : Fin 3 → ℝ, w3Cross *ᵥ v = v → v = 0 :=
    no_eig_one_of_rowSum_lt_one w3Cross_nonneg w3Cross_rowSum_lt_one
  have hΘne : w3Cross ≠ 0 := fun h ↦ by
    have h02 := congrFun (congrFun h 0) 2
    simp [w3Cross] at h02
  have hdef1 : w3Cash 1 + (Pᵀ *ᵥ l) 1 + (w3Crossᵀ *ᵥ equitySol w3Cash l P w3Cross l) 1 < l 1 := by
    rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec,
      show l = totalLiabilities w3LiabMat from rfl, w3TotalLiab_eq]
    norm_num [w3Cash]
  have hcpMax : IsClearingPair w3Cash l P w3Cross α α α pMax VMax := by
    rw [isClearingPair_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [pMax], fun i ↦ ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [VMax], fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · change pMax i ≤ totalLiabilities w3LiabMat i
      rw [w3TotalLiab_eq]; fin_cases i <;> norm_num [pMax]
    · rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec]
      fin_cases i <;> norm_num [w3Cash, pMax, VMax]
    · rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec,
        show l i = totalLiabilities w3LiabMat i from rfl, w3TotalLiab_eq]
      fin_cases i
      · left; norm_num [pMax]
      · right; norm_num [w3Cash, α, pMax, VMax]
      · left; norm_num [pMax]
    · rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec,
        show l i = totalLiabilities w3LiabMat i from rfl, w3TotalLiab_eq]
      fin_cases i <;> norm_num [w3Cash, pMax, VMax]
  have hMax_eq : maximalClearingPair w3Cash l P w3Cross α α α = (pMax, VMax) := by
    have hgreat := isGreatest_clearingPairs w3Cash_nonneg w3TotalLiab_nonneg
      w3Rel_isRowSubstochastic.nonneg hΘsub hEig hαcc hαcc hαcc
    have hle1 : (pMax, VMax) ≤ maximalClearingPair w3Cash l P w3Cross α α α :=
      hgreat.2 (mem_clearingPairs_iff.mpr hcpMax)
    have hmax_mem : IsClearingPair w3Cash l P w3Cross α α α
        (maximalClearingPair w3Cash l P w3Cross α α α).1
        (maximalClearingPair w3Cash l P w3Cross α α α).2 :=
      mem_clearingPairs_iff.mp hgreat.1
    set q := (maximalClearingPair w3Cash l P w3Cross α α α).1
    set W := (maximalClearingPair w3Cash l P w3Cross α α α).2
    have hq_cp := isClearingPair_iff.mp hmax_mem
    have hq0_le : q 0 ≤ 1 := by
      have h := hq_cp.1.2 0
      rw [show l 0 = totalLiabilities w3LiabMat 0 from rfl, w3TotalLiab_eq] at h
      simpa using h
    have hq2_le : q 2 ≤ 2 := by
      have h := hq_cp.1.2 2
      rw [show l 2 = totalLiabilities w3LiabMat 2 from rfl, w3TotalLiab_eq] at h
      simpa using h
    have hq1_lt : q 1 < l 1 := by
      have hW_le : W ≤ equitySol w3Cash l P w3Cross l := by
        rw [eq_equitySol_of_isClearingPair hΘsub hEig hmax_mem]
        exact monotoneOn_equitySol_Icc w3Rel_isRowSubstochastic.nonneg hΘsub hEig
          hq_cp.1 ⟨w3TotalLiab_nonneg, le_rfl⟩ hq_cp.1.2
      have hx1_le : w3Cash 1 + (Pᵀ *ᵥ q) 1 + (w3Crossᵀ *ᵥ W) 1 ≤
          w3Cash 1 + (Pᵀ *ᵥ l) 1 + (w3Crossᵀ *ᵥ equitySol w3Cash l P w3Cross l) 1 := by
        have hP1 := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦
          w3Rel_isRowSubstochastic.nonneg b a) hq_cp.1.2 1
        have hΘ1 := Matrix.mulVec_mono (show ∀ a b, 0 ≤ w3Crossᵀ a b from fun a b ↦
          w3Cross_nonneg b a) hW_le 1
        linarith
      exact (hq_cp.2.2.1 1).trans_lt (hx1_le.trans_lt hdef1)
    have hq1_le : q 1 ≤ 3 / 4 := by
      have hprio1 := (hq_cp.2.2.2.1 1).resolve_left hq1_lt.ne
      rw [w3Rel_transpose_mulVec, w3Cross_transpose_mulVec] at hprio1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, w3Cash, α, mul_zero, add_zero] at hprio1
      linarith
    have hq_le_pMax : q ≤ pMax := fun i ↦ by
      fin_cases i
      · simpa [pMax] using hq0_le
      · simpa [pMax] using hq1_le
      · simpa [pMax] using hq2_le
    have hq_eq : q = pMax := le_antisymm hq_le_pMax hle1.1
    have hW_eq : W = VMax := by
      have hV1 := eq_equitySol_of_isClearingPair hΘsub hEig hmax_mem
      have hV2 := eq_equitySol_of_isClearingPair hΘsub hEig hcpMax
      rw [hV1, hq_eq, ← hV2]
    exact Prod.ext hq_eq hW_eq
  have hGauss_eq : gaussianClearingPair 3 w3Cash l P w3Cross α = (pMax, VMax) :=
    (gaussianClearingPair_eq_maximalClearingPair 3 w3Cash_nonneg w3TotalLiab_nonneg
      w3Rel_isRowSubstochastic w3Cross_nonneg w3Cross_rowSum_lt_one hαcc).trans hMax_eq
  exact ⟨w3Cash, w3LiabMat, w3Cross, α,
    fun i ↦ by fin_cases i <;> norm_num [w3Cash],
    w3LiabMat_nonneg, w3LiabMat_diag_zero, hΘne,
    w3Cross_nonneg, w3Cross_rowSum_lt_one, ⟨by norm_num [α], by norm_num [α]⟩,
    hdef1, hGauss_eq, hMax_eq, hcpMax⟩

end WitnessThreeGaussian

end Papers.arxiv_2212_13188
