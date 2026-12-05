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

public import Papers.arxiv_2212_13188.FixedPoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Specializations and Bank-Incentive Comparison (`arXiv:2212.13188`, §2)

Specializations and remarks at the end of Section 2 of Yuri Kabanov and Arthur Sidorenko,
*An Axiomatic Viewpoint on the Rogers–Veraart and Suzuki–Elsinger Models of Systemic Risk*
(`arXiv:2212.13188v1`, `Kabanov-Sidorenko.tex`, lines 335–368),
formalized under standard Lean axioms:
- Zero cross-holdings (`Θ = 0`): irrelevance of `V` (`isClearingPair_zero_cross_iff`),
  Rogers–Veraart maximal fixed-point characterization (`isGreatest_rogersVeraart_of_zero`),
  Ararat–Meimanjanov minimal fixed-point characterization (`isLeast_araratMeimanjanov_of_zero`),
  and separation between `p_*` and the Rogers–Veraart minimal solution
  (`exists_minimalClearingVector_lt_rogersVeraart`),
- Non-redundancy of the `2^N` equations (`pairwise_disjoint_fixedPt_singletons`),
- Suzuki–Elsinger specialization (`α = β = γ = 1`: `phiZero_eq_phiOne_of_one`,
  `fixedMap_eq_of_one`, `isClearingPair_one_iff_suzukiElsinger`),
- Bank-incentive comparison remark (`minFixedPt_update_false_le_true`,
  `maxFixedPt_update_false_le_true`, `phiZero_lt_phiOne_of_mem_Ico`,
  `exists_bank_incentive_witness`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### 1. Zero cross-holdings (`Θ = 0`): Rogers–Veraart, Ararat–Meimanjanov, non-redundancy -/

section ZeroCrossHoldings

variable {ι : Type*} [Fintype ι]

private def swapLiabMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapLiabMat_nonneg (i j : Fin 2) : 0 ≤ swapLiabMat i j := by
  fin_cases i <;> fin_cases j <;> norm_num [swapLiabMat]

private lemma swapLiabMat_diag (i : Fin 2) : swapLiabMat i i = 0 := by
  fin_cases i <;> norm_num [swapLiabMat]

private lemma totalLiabilities_swapLiabMat (i : Fin 2) :
    totalLiabilities swapLiabMat i = 1 := by
  fin_cases i <;> simp [swapLiabMat, totalLiabilities_apply, Fin.sum_univ_two]

private lemma relativeLiabilities_swapLiabMat_apply (i j : Fin 2) :
    relativeLiabilities swapLiabMat i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [relativeLiabilities_apply, swapLiabMat]

private lemma relativeLiabilities_swapLiabMat_mulVec (v : Fin 2 → ℝ) :
    (relativeLiabilities swapLiabMat)ᵀ *ᵥ v = ![v 1, v 0] := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      relativeLiabilities_swapLiabMat_apply] <;>
    norm_num

/-- **Zero cross-holdings (`Θ = 0`, `line 335`)**: when `Θ = 0`, equity `V` drops out of the
limited-liability and absolute-priority conditions and is uniquely determined by `p` via
`V^i = (e^i + (Π' p)^i - l^i) 1_{p^i = l^i}`. -/
theorem isClearingPair_zero_cross_iff {e l : ι → ℝ} {P : Matrix ι ι ℝ} {α β γ : ℝ}
    {p V : ι → ℝ} :
    IsClearingPair e l P 0 α β γ p V ↔
      p ∈ Set.Icc 0 l ∧
        V = (fun i ↦ if p i = l i then e i + (Pᵀ *ᵥ p) i - l i else 0) ∧
        (∀ i, p i ≤ e i + (Pᵀ *ᵥ p) i) ∧
        (∀ i, p i = l i ∨ p i = α * e i + β * (Pᵀ *ᵥ p) i) := by
  rw [isClearingPair_iff_without_nonneg]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero]
  constructor
  · rintro ⟨hp, hll, hprio, hV⟩
    refine ⟨hp, funext fun i ↦ ?_, hll, hprio⟩
    rw [hV i]
    split_ifs with hpi
    · rw [hpi]
    · rfl
  · rintro ⟨hp, hV, hll, hprio⟩
    refine ⟨hp, hll, hprio, fun i ↦ ?_⟩
    rw [congrFun hV i]
    split_ifs with hpi
    · rw [hpi]
    · rfl

/-- **Rogers–Veraart specialization (`Θ = 0`, `lines 335–342`)**: when `Θ = 0`, the maximal
clearing vector `p*` is the greatest fixed point in `[0, l]` of the Rogers–Veraart map
`p ↦ Φ₁(p, 0)`. -/
theorem isGreatest_rogersVeraart_of_zero {e l : ι → ℝ} {P : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsGreatest {p ∈ Set.Icc 0 l | p = phiOne e l P 0 α β γ p 0}
      (maximalClearingVector e l P 0 α β γ) := by
  have hΘ : (0 : Matrix ι ι ℝ).IsRowSubstochastic := Matrix.isRowSubstochastic_zero
  have hEig : ∀ v : ι → ℝ, (0 : Matrix ι ι ℝ) *ᵥ v = v → v = 0 :=
    fun _ h ↦ by simpa using h.symm
  have hgreat := isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ (fun _ ↦ true)
  have hphi : ∀ p, phiOne e l P 0 α β γ p (equitySol e l P 0 p) = phiOne e l P 0 α β γ p 0 :=
    fun p ↦ by ext i; simp [phiOne_apply]
  refine ⟨⟨hgreat.1.1, ?_⟩, fun q ⟨hqIcc, hq⟩ ↦ ?_⟩
  · have hF := hgreat.1.2.symm
    rwa [fixedMap_true, hphi] at hF
  · exact hgreat.2 ⟨hqIcc, by rw [fixedMap_true, hphi]; exact hq.symm⟩

/-- **Ararat–Meimanjanov minimal-vector specialization (`Θ = 0`, `lines 342–346`)**: when `Θ = 0`,
the minimal clearing vector `p_*` is the least fixed point in `[0, l]` of `p ↦ Φ₀(p, 0)`. -/
theorem isLeast_araratMeimanjanov_of_zero {e l : ι → ℝ} {P : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsLeast {p ∈ Set.Icc 0 l | p = phiZero e l P 0 α β γ p 0}
      (minimalClearingVector e l P 0 α β γ) := by
  have hΘ : (0 : Matrix ι ι ℝ).IsRowSubstochastic := Matrix.isRowSubstochastic_zero
  have hEig : ∀ v : ι → ℝ, (0 : Matrix ι ι ℝ) *ᵥ v = v → v = 0 :=
    fun _ h ↦ by simpa using h.symm
  have hleast := isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ (fun _ ↦ false)
  have hphi : ∀ p, phiZero e l P 0 α β γ p (equitySol e l P 0 p) = phiZero e l P 0 α β γ p 0 :=
    fun p ↦ by ext i; simp [phiZero_apply]
  refine ⟨⟨hleast.1.1, ?_⟩, fun q ⟨hqIcc, hq⟩ ↦ ?_⟩
  · have hF := hleast.1.2.symm
    rwa [fixedMap_false, hphi] at hF
  · exact hleast.2 ⟨hqIcc, by rw [fixedMap_false, hphi]; exact hq.symm⟩

/-- **Separation between axiomatic minimal clearing vector and Rogers–Veraart minimal solution**
(`line 346`): there exists a 2-bank network with `Θ = 0` where `p_* = (1/2, 1/2)` is strictly
smaller than every solution of the Rogers–Veraart fixed-point equation (whose unique solution in
`[0, l]` is `(1, 1)`). -/
theorem exists_minimalClearingVector_lt_rogersVeraart :
    ∃ (e : Fin 2 → ℝ) (lMat : Matrix (Fin 2) (Fin 2) ℝ) (α β γ : ℝ),
      0 ≤ e ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        α ∈ Set.Icc 0 1 ∧ β ∈ Set.Icc 0 1 ∧ γ ∈ Set.Icc 0 1 ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        let pMin := minimalClearingVector e l P 0 α β γ
        pMin ∈ clearingVectors e l P 0 α β γ ∧
          ∀ q ∈ Set.Icc 0 l, q = phiOne e l P 0 α β γ q 0 → pMin < q := by
  let e : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let l := totalLiabilities swapLiabMat
  let P := relativeLiabilities swapLiabMat
  have hl_eq : ∀ i, l i = 1 := totalLiabilities_swapLiabMat
  have he0 : 0 ≤ e := fun _ ↦ by positivity
  have hl0 : 0 ≤ l := fun i ↦ by rw [hl_eq i]; positivity
  have hPnn : ∀ i j, 0 ≤ P i j := relativeLiabilities_nonneg swapLiabMat_nonneg
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by positivity, by norm_num⟩
  have hΘ : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsRowSubstochastic := Matrix.isRowSubstochastic_zero
  have hEig : ∀ v : Fin 2 → ℝ, (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v → v = 0 :=
    fun _ h ↦ by simpa using h.symm
  have hleast := isLeast_araratMeimanjanov_of_zero he0 hl0 hPnn hhalf hhalf hhalf (P := P) (e := e)
  have hmin_mem : minimalClearingVector e l P 0 (1 / 2) (1 / 2) (1 / 2) ∈
      clearingVectors e l P 0 (1 / 2) (1 / 2) (1 / 2) :=
    (isLeast_clearingVectors he0 hl0 hPnn hΘ hEig hhalf hhalf hhalf).1
  have hhalf_eq : minimalClearingVector e l P 0 (1 / 2) (1 / 2) (1 / 2) = fun _ ↦ 1 / 2 := by
    refine le_antisymm
      (hleast.2 ⟨⟨fun _ ↦ by positivity, fun i ↦ by rw [hl_eq i]; norm_num⟩, ?_⟩) ?_
    · ext i
      have hPi : (Pᵀ *ᵥ fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i = 1 / 2 := by
        rw [congrFun (relativeLiabilities_swapLiabMat_mulVec _) i]
        fin_cases i <;> rfl
      simp only [phiZero_apply, e, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
        mul_zero, add_zero, hPi]
      rw [hl_eq i]
      norm_num
    · set m := minimalClearingVector e l P 0 (1 / 2) (1 / 2) (1 / 2)
      have h0 := congrFun hleast.1.2 0
      have h1 := congrFun hleast.1.2 1
      have hm0 : (Pᵀ *ᵥ m) 0 = m 1 := congrFun (relativeLiabilities_swapLiabMat_mulVec m) 0
      have hm1 : (Pᵀ *ᵥ m) 1 = m 0 := congrFun (relativeLiabilities_swapLiabMat_mulVec m) 1
      simp only [phiZero_apply, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
        mul_zero, add_zero] at h0 h1
      dsimp only [e] at h0 h1
      rw [hl_eq 0, hm0] at h0
      rw [hl_eq 1, hm1] at h1
      have hm0_le : m 0 ≤ 1 := hl_eq 0 ▸ hleast.1.1.2 0
      have hm1_le : m 1 ≤ 1 := hl_eq 1 ▸ hleast.1.1.2 1
      rw [min_eq_left (by linarith)] at h0
      rw [min_eq_left (by linarith)] at h1
      intro i
      fin_cases i
      · change 1 / 2 ≤ m 0; linarith
      · change 1 / 2 ≤ m 1; linarith
  refine ⟨e, swapLiabMat, 1 / 2, 1 / 2, 1 / 2, he0, swapLiabMat_nonneg, swapLiabMat_diag,
    hhalf, hhalf, hhalf, hmin_mem, fun q hqIcc hqRV ↦ ?_⟩
  have hPq0 : (Pᵀ *ᵥ q) 0 = q 1 := congrFun (relativeLiabilities_swapLiabMat_mulVec q) 0
  have hPq1 : (Pᵀ *ᵥ q) 1 = q 0 := congrFun (relativeLiabilities_swapLiabMat_mulVec q) 1
  have hq0 : q 0 = 1 := by
    have h0 := congrFun hqRV 0
    have h1 := congrFun hqRV 1
    simp only [phiOne_apply, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
      mul_zero, add_zero] at h0 h1
    change q 0 = if e 0 + (Pᵀ *ᵥ q) 0 < l 0 then 1 / 2 * e 0 + 1 / 2 * (Pᵀ *ᵥ q) 0 else l 0 at h0
    change q 1 = if e 1 + (Pᵀ *ᵥ q) 1 < l 1 then 1 / 2 * e 1 + 1 / 2 * (Pᵀ *ᵥ q) 1 else l 1 at h1
    dsimp only [e] at h0 h1
    rw [hl_eq 0, hPq0] at h0
    rw [hl_eq 1, hPq1] at h1
    by_contra hq0_ne
    have hq0_lt : q 0 < 1 := lt_of_le_of_ne (hl_eq 0 ▸ hqIcc.2 0) hq0_ne
    have hq1_lt : 1 / 2 + q 1 < 1 := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h0
      exact hq0_ne h0
    have hq0_lt2 : 1 / 2 + q 0 < 1 := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h1
      linarith
    simp only [hq1_lt, ↓reduceIte] at h0
    simp only [hq0_lt2, ↓reduceIte] at h1
    linarith
  have hq1 : q 1 = 1 := by
    have h1 := congrFun hqRV 1
    simp only [phiOne_apply, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
      mul_zero, add_zero] at h1
    change q 1 = if e 1 + (Pᵀ *ᵥ q) 1 < l 1 then 1 / 2 * e 1 + 1 / 2 * (Pᵀ *ᵥ q) 1 else l 1 at h1
    dsimp only [e] at h1
    rw [hl_eq 1, hPq1, hq0] at h1
    have hnot : ¬ (1 / 2 + (1 : ℝ) < 1) := by norm_num
    simp only [hnot, ↓reduceIte] at h1
    exact h1
  rw [hhalf_eq]
  refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
  · fin_cases i
    · change (1 / 2 : ℝ) ≤ q 0; linarith
    · change (1 / 2 : ℝ) ≤ q 1; linarith
  · have h0 : q 0 ≤ 1 / 2 := hle 0
    linarith

private lemma fixedPt_support_iff_true {l : ι → ℝ} {P : Matrix ι ι ℝ} {α : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hα : α ∈ Set.Icc 0 1)
    (hsmall : ∀ i, α * (l i + (Pᵀ *ᵥ l) i) < l i)
    (b : ι → Bool) {p : ι → ℝ} (hpIcc : p ∈ Set.Icc 0 l)
    (hFp : fixedMap l l P 0 α α 1 b p = p) (i : ι) :
    p i = l i ↔ b i = true := by
  have hi := congrFun hFp i
  rw [fixedMap_apply, phiB_apply] at hi
  by_cases hbi : b i = true
  · simp only [hbi, ↓reduceIte, phiOne_apply, Matrix.transpose_zero, Matrix.zero_mulVec,
      Pi.zero_apply, mul_zero, add_zero] at hi
    have hge : ¬ l i + (Pᵀ *ᵥ p) i < l i :=
      not_lt.mpr (le_add_of_nonneg_right (Matrix.mulVec_nonneg (fun a b ↦ hP b a) hpIcc.1 i))
    simp only [hge, ↓reduceIte] at hi
    exact ⟨fun _ ↦ hbi, fun _ ↦ hi.symm⟩
  · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, phiZero_apply, Matrix.transpose_zero,
      Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero] at hi
    have hPp : (Pᵀ *ᵥ p) i ≤ (Pᵀ *ᵥ l) i :=
      Matrix.mulVec_mono (fun a b ↦ hP b a) hpIcc.2 i
    have hlt : α * l i + α * (Pᵀ *ᵥ p) i < l i :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hPp) hα.1).trans_eq' (by ring)
        |>.trans_lt (hsmall i)
    rw [min_eq_left hlt.le] at hi
    exact ⟨fun h ↦ absurd h (hi ▸ hlt).ne, fun h ↦ absurd h hbi⟩

private lemma sum_mulVec_transpose_le {P : Matrix ι ι ℝ} (hP : P.IsRowSubstochastic)
    {v : ι → ℝ} (hv : 0 ≤ v) :
    ∑ i, (Pᵀ *ᵥ v) i ≤ ∑ j, v j := by
  calc ∑ i, (Pᵀ *ᵥ v) i
      = ∑ j, v j * ∑ i, P j i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ ≤ ∑ j, v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hv j) (hP.rowSum_le_one j)

/-- **Non-redundancy of the `2^N` equations (`line 353`)**: for arbitrary row-substochastic `P`
and positive `l > 0`, taking `Θ = 0`, `e = l`, `γ = 1`, `β = α` with
`α (l + P' l)^i < l^i` for all `i` makes each fixed-point set `{p ∈ [0, l] | F_b(p) = p}` a
singleton `{p_b}` satisfying `p_b i = l i ↔ b i = true`, so all `2^N` sets are pairwise disjoint
singletons. -/
theorem pairwise_disjoint_fixedPt_singletons {l : ι → ℝ} {P : Matrix ι ι ℝ} {α : ℝ}
    (hl : ∀ i, 0 < l i) (hP : P.IsRowSubstochastic) (hα : α ∈ Set.Icc 0 1)
    (hsmall : ∀ i, α * (l i + (Pᵀ *ᵥ l) i) < l i) :
    (∀ b : ι → Bool, ∃! p : ι → ℝ, p ∈ Set.Icc 0 l ∧
      fixedMap l l P 0 α α 1 b p = p ∧ ∀ i, p i = l i ↔ b i = true) ∧
      ∀ b₁ b₂ : ι → Bool, b₁ ≠ b₂ →
        Disjoint {p ∈ Set.Icc 0 l | fixedMap l l P 0 α α 1 b₁ p = p}
          {p ∈ Set.Icc 0 l | fixedMap l l P 0 α α 1 b₂ p = p} := by
  have hl0 : 0 ≤ l := fun i ↦ (hl i).le
  have hΘ : (0 : Matrix ι ι ℝ).IsRowSubstochastic := Matrix.isRowSubstochastic_zero
  have hEig : ∀ v : ι → ℝ, (0 : Matrix ι ι ℝ) *ᵥ v = v → v = 0 :=
    fun _ h ↦ by simpa using h.symm
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hchar := fixedPt_support_iff_true hP.nonneg hα hsmall
  have huniq : ∀ b : ι → Bool, ∃! p : ι → ℝ, p ∈ Set.Icc 0 l ∧
      fixedMap l l P 0 α α 1 b p = p ∧ ∀ i, p i = l i ↔ b i = true := by
    intro b
    refine ⟨minFixedPt l l P 0 α α 1 b, ?_, fun q ⟨hqIcc, hFq, _⟩ ↦ ?_⟩
    · have hm := minFixedPt_mem_Icc hl0 hl0 hP.nonneg hΘ hEig hα hα h1 b
      have hFm := fixedMap_minFixedPt hl0 hl0 hP.nonneg hΘ hEig hα hα h1 b
      exact ⟨hm, hFm, hchar b hm hFm⟩
    · cases isEmpty_or_nonempty ι with
      | inl _ => exact Subsingleton.elim q _
      | inr hne =>
        obtain ⟨i₀⟩ := hne
        have hα_lt : α < 1 := by
          have hP0 : 0 ≤ (Pᵀ *ᵥ l) i₀ :=
            Matrix.mulVec_nonneg (fun a b ↦ hP.nonneg b a) hl0 i₀
          have hsm := hsmall i₀
          by_contra hge
          have hα1 : α = 1 := le_antisymm hα.2 (not_lt.mp hge)
          rw [hα1, one_mul] at hsm
          linarith
        have hmin_mem := minFixedPt_mem_Icc hl0 hl0 hP.nonneg hΘ hEig hα hα h1 b
        have hmin_fix := fixedMap_minFixedPt hl0 hl0 hP.nonneg hΘ hEig hα hα h1 b
        set p := minFixedPt l l P 0 α α 1 b
        have hp_le_q : p ≤ q := (isLeast_fixedPts_fixedMap hl0 hl0 hP.nonneg hΘ hEig hα hα h1 b).2
          ⟨hqIcc, hFq⟩
        have hdiff_sum : ∑ i, (q i - p i) ≤ α * ∑ i, (q i - p i) := by
          calc ∑ i, (q i - p i)
              = ∑ i, (if b i = true then 0 else α * (Pᵀ *ᵥ (q - p)) i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                by_cases hbi : b i = true
                · have hqi : q i = l i := (hchar b hqIcc hFq i).mpr hbi
                  have hpi : p i = l i := (hchar b hmin_mem hmin_fix i).mpr hbi
                  simp [hbi, hqi, hpi]
                · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
                  have hqi := congrFun hFq i
                  have hpi := congrFun hmin_fix i
                  simp only [fixedMap_apply, phiB_apply, hbf, Bool.false_eq_true, ↓reduceIte,
                    phiZero_apply, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
                    mul_zero, add_zero] at hqi hpi
                  have hPq : (Pᵀ *ᵥ q) i ≤ (Pᵀ *ᵥ l) i :=
                    Matrix.mulVec_mono (fun a b ↦ hP.nonneg b a) hqIcc.2 i
                  have hPp : (Pᵀ *ᵥ p) i ≤ (Pᵀ *ᵥ l) i :=
                    Matrix.mulVec_mono (fun a b ↦ hP.nonneg b a) hmin_mem.2 i
                  have hq_lt : α * l i + α * (Pᵀ *ᵥ q) i < l i :=
                    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hPq) hα.1).trans_eq'
                      (by ring) |>.trans_lt (hsmall i)
                  have hp_lt : α * l i + α * (Pᵀ *ᵥ p) i < l i :=
                    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hPp) hα.1).trans_eq'
                      (by ring) |>.trans_lt (hsmall i)
                  rw [min_eq_left hq_lt.le] at hqi
                  rw [min_eq_left hp_lt.le] at hpi
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec_sub, Pi.sub_apply]
                  rw [← hqi, ← hpi]
                  ring
            _ ≤ ∑ i, α * (Pᵀ *ᵥ (q - p)) i := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                split_ifs
                · exact mul_nonneg hα.1 (Matrix.mulVec_nonneg (fun a b ↦ hP.nonneg b a)
                    (fun j ↦ sub_nonneg.mpr (hp_le_q j)) i)
                · exact le_rfl
            _ = α * ∑ i, (Pᵀ *ᵥ (q - p)) i := by rw [← Finset.mul_sum]
            _ ≤ α * ∑ j, (q j - p j) :=
                mul_le_mul_of_nonneg_left
                  (sum_mulVec_transpose_le hP fun j ↦ sub_nonneg.mpr (hp_le_q j)) hα.1
        have hsum_zero : ∑ i, (q i - p i) = 0 := by
          have hnonneg : 0 ≤ ∑ i, (q i - p i) :=
            Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hp_le_q i)
          nlinarith [hα_lt]
        ext i
        exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun j _ ↦ sub_nonneg.mpr (hp_le_q j)).mp hsum_zero i (Finset.mem_univ i))
  refine ⟨huniq, fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_⟩
  ext i
  exact Bool.eq_iff_iff.mpr ((hchar b₁ hp₁.1 hp₁.2 i).symm.trans (hchar b₂ hp₂.1 hp₂.2 i))

end ZeroCrossHoldings

/-! ### 2. Suzuki–Elsinger specialization (`α = β = γ = 1`, `lines 355–360`) -/

section SuzukiElsinger

variable {ι : Type*} [Fintype ι]

/-- **Suzuki–Elsinger specialization (`α = β = γ = 1`, `lines 355–360`)**: when `α = β = γ = 1`,
`Φ₀ = Φ₁` everywhere on `(ι → ℝ) × (ι → ℝ)`. -/
theorem phiZero_eq_phiOne_of_one (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (p V : ι → ℝ) :
    phiZero e l P Θ 1 1 1 p V = phiOne e l P Θ 1 1 1 p V := by
  ext i
  simp only [phiZero_apply, phiOne_apply, one_mul]
  split_ifs with hlt
  · exact min_eq_left hlt.le
  · exact min_eq_right (not_lt.mp hlt)

/-- When `α = β = γ = 1`, `F_b` is independent of `b : ι → Bool`. -/
theorem fixedMap_eq_of_one (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (b₁ b₂ : ι → Bool) (p : ι → ℝ) :
    fixedMap e l P Θ 1 1 1 b₁ p = fixedMap e l P Θ 1 1 1 b₂ p := by
  ext i
  rw [fixedMap_apply, phiB_apply, fixedMap_apply, phiB_apply]
  have heq := congrFun (phiZero_eq_phiOne_of_one e l P Θ p (equitySol e l P Θ p)) i
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact heq
  · exact heq.symm

/-- **Suzuki–Elsinger clearing-pair equivalence (`lines 356–360`)**: when `α = β = γ = 1`,
`(p, V)` is a clearing pair if and only if `p ∈ [0, l]`, `0 ≤ V`, `p = (e + Π' p + Θ' V) ∧ l`,
and `V = (e + Π' p + Θ' V - l)^+`. -/
theorem isClearingPair_one_iff_suzukiElsinger {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {p V : ι → ℝ} :
    IsClearingPair e l P Θ 1 1 1 p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        p = (fun i ↦ min (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i) (l i)) ∧
        V = (fun i ↦ max (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i) 0) := by
  constructor
  · intro hp
    refine ⟨hp.1, hp.2.1, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rcases hp.2.2.2.1 i with hpi | hpi
      · have hle : l i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := hpi ▸ hp.2.2.1 i
        rw [hpi, min_eq_right hle]
      · simp only [one_mul] at hpi
        rw [hpi, min_eq_left (hpi ▸ hp.1.2 i)]
    · rw [hp.2.2.2.2 i]
      by_cases hpi : p i = l i
      · have hsub : 0 ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i := sub_nonneg.mpr (hpi ▸ hp.2.2.1 i)
        simp [hpi, max_eq_left hsub]
      · have hprio : p i = e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := by
          simpa using (hp.2.2.2.1 i).resolve_left hpi
        have hlt : e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i :=
          hprio ▸ lt_of_le_of_ne (hp.1.2 i) hpi
        simp only [hpi, ↓reduceIte]
        exact (max_eq_right (sub_nonpos.mpr hlt.le)).symm
  · rintro ⟨hpIcc, hV0, hpEq, hVEq⟩
    refine ⟨hpIcc, hV0, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hpi := congrFun hpEq i
      rw [hpi]; exact min_le_left _ _
    · have hpi := congrFun hpEq i
      simp only [one_mul]
      rcases min_choice (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i) (l i) with hm | hm
      · exact Or.inr (hpi.trans hm)
      · exact Or.inl (hpi.trans hm)
    · have hpi := congrFun hpEq i
      have hVi := congrFun hVEq i
      by_cases heq : p i = l i
      · have hle : l i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := by
          rw [heq] at hpi; exact min_eq_right_iff.mp hpi.symm
        simp only [heq, ↓reduceIte]
        rw [hVi, max_eq_left (sub_nonneg.mpr hle)]
      · have hlt : e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i := by
          by_contra! hge
          rw [min_eq_right hge] at hpi
          exact heq hpi
        simp only [heq, ↓reduceIte]
        rw [hVi, max_eq_right (sub_nonpos.mpr hlt.le)]

/-- **Eisenberg–Noe specialization (`α = β = 1`, `Θ = 0`, `line 239`)**: without cross-holdings
and default charges, `(p, V)` is a clearing pair if and only if `p ∈ [0, l]`, `0 ≤ V`,
`p = (e + Π' p) ∧ l`, and `V = (e + Π' p - l)^+`. -/
theorem isClearingPair_eisenbergNoe_iff {e l : ι → ℝ} {P : Matrix ι ι ℝ} {γ : ℝ}
    {p V : ι → ℝ} :
    IsClearingPair e l P 0 1 1 γ p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        p = (fun i ↦ min (e i + (Pᵀ *ᵥ p) i) (l i)) ∧
        V = (fun i ↦ max (e i + (Pᵀ *ᵥ p) i - l i) 0) := by
  have hγ : IsClearingPair e l P 0 1 1 γ p V ↔ IsClearingPair e l P 0 1 1 1 p V := by
    simp only [isClearingPair_iff, Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply,
      mul_zero, add_zero]
  rw [hγ, isClearingPair_one_iff_suzukiElsinger]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply, add_zero]

end SuzukiElsinger

/-! ### 3. Bank-incentive comparison remark (`lines 364–368`) -/

section IncentiveRemark

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma update_false_le_true [DecidableEq ι] (b : ι → Bool) (i₀ : ι) :
    Function.update b i₀ false ≤ Function.update b i₀ true := fun i ↦ by
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

private lemma assets_mono_of_le {e : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    {p₀ p₁ V₀ V₁ : ι → ℝ} (hp : p₀ ≤ p₁) (hV : V₀ ≤ V₁) :
    e + Pᵀ *ᵥ p₀ + Θᵀ *ᵥ V₀ ≤ e + Pᵀ *ᵥ p₁ + Θᵀ *ᵥ V₁ := fun i ↦ by
  have hPp : (Pᵀ *ᵥ p₀) i ≤ (Pᵀ *ᵥ p₁) i := Matrix.mulVec_mono (fun a b ↦ hP b a) hp i
  have hΘV : (Θᵀ *ᵥ V₀) i ≤ (Θᵀ *ᵥ V₁) i := Matrix.mulVec_mono (fun a b ↦ hΘ b a) hV i
  simp only [Pi.add_apply]
  linarith

/-- Switching a single bank's parameter from `0` to `1` increases both the minimal fixed point
`(p, V)` and total assets `x(p, V) = e + Π' p + Θ' V` (`lines 366–367`). -/
theorem minFixedPt_update_false_le_true [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) (i₀ : ι) :
    let b₀ := Function.update b i₀ false
    let b₁ := Function.update b i₀ true
    let p₀ := minFixedPt e l P Θ α β γ b₀
    let p₁ := minFixedPt e l P Θ α β γ b₁
    p₀ ≤ p₁ ∧ equitySol e l P Θ p₀ ≤ equitySol e l P Θ p₁ ∧
      e + Pᵀ *ᵥ p₀ + Θᵀ *ᵥ equitySol e l P Θ p₀ ≤
        e + Pᵀ *ᵥ p₁ + Θᵀ *ᵥ equitySol e l P Θ p₁ := by
  have hp : minFixedPt e l P Θ α β γ (Function.update b i₀ false) ≤
      minFixedPt e l P Θ α β γ (Function.update b i₀ true) :=
    monotone_minFixedPt he hl hP hΘ hEig hα hβ hγ (update_false_le_true b i₀)
  have hV : equitySol e l P Θ (minFixedPt e l P Θ α β γ (Function.update b i₀ false)) ≤
      equitySol e l P Θ (minFixedPt e l P Θ α β γ (Function.update b i₀ true)) :=
    monotoneOn_equitySol_Icc hP hΘ hEig
      (minFixedPt_mem_Icc he hl hP hΘ hEig hα hβ hγ _)
      (minFixedPt_mem_Icc he hl hP hΘ hEig hα hβ hγ _) hp
  exact ⟨hp, hV, assets_mono_of_le hP hΘ.nonneg hp hV⟩

/-- Symmetric single-coordinate comparison for the maximal fixed points `maxFixedPt`. -/
theorem maxFixedPt_update_false_le_true [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) (i₀ : ι) :
    let b₀ := Function.update b i₀ false
    let b₁ := Function.update b i₀ true
    let p₀ := maxFixedPt e l P Θ α β γ b₀
    let p₁ := maxFixedPt e l P Θ α β γ b₁
    p₀ ≤ p₁ ∧ equitySol e l P Θ p₀ ≤ equitySol e l P Θ p₁ ∧
      e + Pᵀ *ᵥ p₀ + Θᵀ *ᵥ equitySol e l P Θ p₀ ≤
        e + Pᵀ *ᵥ p₁ + Θᵀ *ᵥ equitySol e l P Θ p₁ := by
  have hp : maxFixedPt e l P Θ α β γ (Function.update b i₀ false) ≤
      maxFixedPt e l P Θ α β γ (Function.update b i₀ true) :=
    monotone_maxFixedPt he hl hP hΘ hEig hα hβ hγ (update_false_le_true b i₀)
  have hV : equitySol e l P Θ (maxFixedPt e l P Θ α β γ (Function.update b i₀ false)) ≤
      equitySol e l P Θ (maxFixedPt e l P Θ α β γ (Function.update b i₀ true)) :=
    monotoneOn_equitySol_Icc hP hΘ hEig
      (maxFixedPt_mem_Icc he hl hP hΘ hEig hα hβ hγ _)
      (maxFixedPt_mem_Icc he hl hP hΘ hEig hα hβ hγ _) hp
  exact ⟨hp, hV, assets_mono_of_le hP hΘ.nonneg hp hV⟩

/-- When `α = β = γ ∈ (0, 1)` and bank `i₀` has assets `z ∈ [l^{i₀}, l^{i₀} / α)`,
`Φ₀^{i₀} < Φ₁^{i₀} = l^{i₀}` (`line 365`). -/
theorem phiZero_lt_phiOne_of_mem_Ico {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α : ℝ}
    (hα0 : 0 < α) {p V : ι → ℝ} {i₀ : ι}
    (hlow : l i₀ ≤ e i₀ + (Pᵀ *ᵥ p) i₀ + (Θᵀ *ᵥ V) i₀)
    (hhigh : e i₀ + (Pᵀ *ᵥ p) i₀ + (Θᵀ *ᵥ V) i₀ < l i₀ / α) :
    phiZero e l P Θ α α α p V i₀ < phiOne e l P Θ α α α p V i₀ ∧
      phiOne e l P Θ α α α p V i₀ = l i₀ := by
  have hαz : α * e i₀ + α * (Pᵀ *ᵥ p) i₀ + α * (Θᵀ *ᵥ V) i₀ < l i₀ := by
    have hmul : α * (e i₀ + (Pᵀ *ᵥ p) i₀ + (Θᵀ *ᵥ V) i₀) < α * (l i₀ / α) :=
      mul_lt_mul_of_pos_left hhigh hα0
    rw [mul_div_cancel₀ _ hα0.ne'] at hmul
    linarith
  have h1 : phiOne e l P Θ α α α p V i₀ = l i₀ := by
    simp only [phiOne_apply, not_lt.mpr hlow, ↓reduceIte]
  have h0 : phiZero e l P Θ α α α p V i₀ < l i₀ := by
    simp only [phiZero_apply]
    exact lt_of_le_of_lt (min_le_left _ _) hαz
  exact ⟨h1 ▸ h0, h1⟩

/-- Concrete 2-bank witness for the bank-incentive remark (`lines 366–368`): switching
`b = (0, 1)` to `\bar{b} = (1, 1)` increases bank 1's assets from `x¹(p, V) = 2/3 < 1 = l¹` into
`x¹(\bar{p}, \bar{V}) = 5/4 ∈ [1, 2) = [l¹, l¹ / α)`. -/
theorem exists_bank_incentive_witness :
    ∃ (e : Fin 2 → ℝ) (lMat : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ),
      0 ≤ e ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧ 0 < α ∧ α < 1 ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        let p := ![1 / 3, 5 / 12]
        let pBar := ![1, 1]
        p ∈ Set.Icc 0 l ∧ pBar ∈ Set.Icc 0 l ∧
          fixedMap e l P 0 α α α ![false, true] p = p ∧
          fixedMap e l P 0 α α α ![true, true] pBar = pBar ∧
          (e + Pᵀ *ᵥ p) 0 < l 0 ∧
          l 0 ≤ (e + Pᵀ *ᵥ pBar) 0 ∧ (e + Pᵀ *ᵥ pBar) 0 < l 0 / α := by
  let e : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let p : Fin 2 → ℝ := ![1 / 3, 5 / 12]
  let pBar : Fin 2 → ℝ := ![1, 1]
  have hPp : (relativeLiabilities swapLiabMat)ᵀ *ᵥ p = ![5 / 12, 1 / 3] := by
    rw [relativeLiabilities_swapLiabMat_mulVec]; rfl
  have hPpBar : (relativeLiabilities swapLiabMat)ᵀ *ᵥ pBar = ![1, 1] := by
    rw [relativeLiabilities_swapLiabMat_mulVec]; rfl
  refine ⟨e, swapLiabMat, 1 / 2, fun i ↦ by fin_cases i <;> norm_num [e],
    swapLiabMat_nonneg, swapLiabMat_diag, by positivity, by norm_num,
    ⟨fun i ↦ by fin_cases i <;> norm_num [p],
      fun i ↦ by rw [totalLiabilities_swapLiabMat i]; fin_cases i <;> norm_num [p]⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [pBar],
      fun i ↦ by rw [totalLiabilities_swapLiabMat i]; fin_cases i <;> norm_num [pBar]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    simp only [fixedMap_apply, phiB_apply, phiZero_apply, phiOne_apply, Matrix.transpose_zero,
      Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero]
    rw [totalLiabilities_swapLiabMat i, congrFun hPp i]
    fin_cases i <;> norm_num [e, p]
  · ext i
    simp only [fixedMap_apply, phiB_apply, phiOne_apply, Matrix.transpose_zero,
      Matrix.zero_mulVec, Pi.zero_apply, mul_zero, add_zero]
    rw [totalLiabilities_swapLiabMat i, congrFun hPpBar i]
    fin_cases i <;> norm_num [e, pBar]
  · simp only [Pi.add_apply]
    rw [totalLiabilities_swapLiabMat 0, congrFun hPp 0]
    norm_num [e]
  · simp only [Pi.add_apply]
    rw [totalLiabilities_swapLiabMat 0, congrFun hPpBar 0]
    norm_num [e]
  · simp only [Pi.add_apply]
    rw [totalLiabilities_swapLiabMat 0, congrFun hPpBar 0]
    norm_num [e]

end IncentiveRemark

end Papers.arxiv_2212_13188
