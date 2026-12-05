module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Feasibility and method of
   multi-step Hermitization of crypto-Hermitian quantum Hamiltonians", arXiv:2203.02674 (v1),
   https://arxiv.org/abs/2203.02674, DOI: https://doi.org/10.1140/epjp/s13360-022-02567-0.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02674.TwoAndThreeSpaces

/-!
# Multi-Space GSP Inner-Product Hierarchy and Relegation Tables ($K = N + 1$)

Formalization of Section 4 of Miloslav Znojil, *"Feasibility and method of multi-step
Hermitization of crypto-Hermitian quantum Hamiltonians"* (`arXiv:2203.02674v1`).

## Main declarations

* `Papers.arxiv_2203_02674.antilexY`, `Papers.arxiv_2203_02674.antilexX`,
  `Papers.arxiv_2203_02674.antilexW`: antilexicographically ordered operator products
  `Y_j = Z_j ∘L Z_{j-1}`, `X_j = Z_j ∘L Y_{j-1}`, `W_j = Z_j ∘L X_{j-1}` and their inverse
  recurrences.
* `Papers.arxiv_2203_02674.gsp_bra_recursion`,
  `Papers.arxiv_2203_02674.gsp_inner_recursion`: $K$-plet bra mappings `T_[j]` and recursive
  inner-product identities across `{R_0, R_1, ..., R_{K-1}}`.
* `Papers.arxiv_2203_02674.gsp_table1_hermiticities`: Table 1 level-`j` self-adjointness of
  `Z_j`, `Y_j`, `X_j`, `W_j`, and general prefix products `prefixProd Z j a`.
* `Papers.arxiv_2203_02674.gsp_neighbor_quasiHermitian`,
  `Papers.arxiv_2203_02674.gsp_relegation_rounds`,
  `Papers.arxiv_2203_02674.gsp_table2_quasiHermiticity`: neighbor quasi-Hermiticity, iterated
  relegation rounds for `Y_j, X_j, W_j`, and Table 2 pseudo-Hermiticity relations across all
  `k < j ≤ N`.

## Source correspondence

* Section 4, Eqs. (16)–(31) and Tables 1–2: $K$-plet inner
  products, antilexicographic products `Y_j, X_j, W_j`, and systematic relegation tables.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ChainedMetric ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2203_02674

section AntilexicographicProducts

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Second-order antilexicographic operator product `Y_j = Z j ∘L Z (j - 1)`. -/
def antilexY (Z : ℕ → (E →L[𝕜] E)) (j : ℕ) : E →L[𝕜] E :=
  Z j ∘L Z (j - 1)

/-- Third-order antilexicographic operator product `X_j = Z j ∘L Y (j - 1)`. -/
def antilexX (Z : ℕ → (E →L[𝕜] E)) (j : ℕ) : E →L[𝕜] E :=
  Z j ∘L antilexY Z (j - 1)

/-- Fourth-order antilexicographic operator product `W_j = Z j ∘L X (j - 1)`. -/
def antilexW (Z : ℕ → (E →L[𝕜] E)) (j : ℕ) : E →L[𝕜] E :=
  Z j ∘L antilexX Z (j - 1)

/-- Definitional expansion of `antilexY`. -/
theorem antilexY_def (Z : ℕ → (E →L[𝕜] E)) (j : ℕ) :
    antilexY Z j = Z j ∘L Z (j - 1) := rfl

/-- Definitional expansion of `antilexX`. -/
theorem antilexX_def (Z : ℕ → (E →L[𝕜] E)) (j : ℕ) :
    antilexX Z j = Z j ∘L antilexY Z (j - 1) := rfl

/-- Definitional expansion of `antilexW`. -/
theorem antilexW_def (Z : ℕ → (E →L[𝕜] E)) (j : ℕ) :
    antilexW Z j = Z j ∘L antilexX Z (j - 1) := rfl

/-- Relation between `antilexY Z j` and `prefixProd Z j (j - 1)` when `1 ≤ j`. -/
theorem antilexY_eq_prefixProd (Z : ℕ → (E →L[𝕜] E)) {j : ℕ} (hj : 1 ≤ j) :
    antilexY Z j = prefixProd Z j (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [antilexY_def, Nat.add_sub_cancel, prefixProd_succ_left Z le_rfl, prefixProd_self, mul_def]

/-- Relation between `antilexX Z j` and `prefixProd Z j (j - 2)` when `2 ≤ j`. -/
theorem antilexX_eq_prefixProd (Z : ℕ → (E →L[𝕜] E)) {j : ℕ} (hj : 2 ≤ j) :
    antilexX Z j = prefixProd Z j (j - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, antilexX_def, show m + 2 - 1 = m + 1 by omega,
    antilexY_eq_prefixProd Z (by omega), show m + 1 - 1 = m by omega,
    ← mul_def, ← prefixProd_succ_left Z (by omega)]

/-- Relation between `antilexW Z j` and `prefixProd Z j (j - 3)` when `3 ≤ j`. -/
theorem antilexW_eq_prefixProd (Z : ℕ → (E →L[𝕜] E)) {j : ℕ} (hj : 3 ≤ j) :
    antilexW Z j = prefixProd Z j (j - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  rw [show m + 3 - 3 = m by omega, antilexW_def, show m + 3 - 1 = m + 2 by omega,
    antilexX_eq_prefixProd Z (by omega), show m + 2 - 2 = m by omega,
    ← mul_def, ← prefixProd_succ_left Z (by omega)]

/-- Relation between `antilexY Z j` and `levelMetric Z j (j - 2)` when `2 ≤ j`. -/
theorem antilexY_eq_levelMetric (Z : ℕ → (E →L[𝕜] E)) {j : ℕ} (hj : 2 ≤ j) :
    antilexY Z j = levelMetric Z j (j - 2) := by
  rw [antilexY_eq_prefixProd Z (by omega), levelMetric_def,
    descendProd_eq_prefixProd_succ Z (by omega), show j - 2 + 1 = j - 1 by omega]

/-- Relation between `antilexX Z j` and `levelMetric Z j (j - 3)` when `3 ≤ j`. -/
theorem antilexX_eq_levelMetric (Z : ℕ → (E →L[𝕜] E)) {j : ℕ} (hj : 3 ≤ j) :
    antilexX Z j = levelMetric Z j (j - 3) := by
  rw [antilexX_eq_prefixProd Z (by omega), levelMetric_def,
    descendProd_eq_prefixProd_succ Z (by omega), show j - 3 + 1 = j - 2 by omega]

/-- Relation between `antilexW Z j` and `levelMetric Z j (j - 4)` when `4 ≤ j`. -/
theorem antilexW_eq_levelMetric (Z : ℕ → (E →L[𝕜] E)) {j : ℕ} (hj : 4 ≤ j) :
    antilexW Z j = levelMetric Z j (j - 4) := by
  rw [antilexW_eq_prefixProd Z (by omega), levelMetric_def,
    descendProd_eq_prefixProd_succ Z (by omega), show j - 4 + 1 = j - 3 by omega]

/-- Inverse recurrences for `antilexY`, `antilexX`, and `antilexW` when `Z j` is invertible. -/
theorem antilex_inverse_recurrences {Z : ℕ → (E →L[𝕜] E)} {j : ℕ} (hZ : IsUnit (Z j)) :
    Ring.inverse (Z j) ∘L antilexY Z j = Z (j - 1) ∧
      Ring.inverse (Z j) ∘L antilexX Z j = antilexY Z (j - 1) ∧
      Ring.inverse (Z j) ∘L antilexW Z j = antilexX Z (j - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [antilexY_def, ← comp_assoc, ← mul_def (Ring.inverse (Z j)),
      Ring.inverse_mul_cancel (Z j) hZ, one_def, id_comp]
  · rw [antilexX_def, ← comp_assoc, ← mul_def (Ring.inverse (Z j)),
      Ring.inverse_mul_cancel (Z j) hZ, one_def, id_comp]
  · rw [antilexW_def, ← comp_assoc, ← mul_def (Ring.inverse (Z j)),
      Ring.inverse_mul_cancel (Z j) hZ, one_def, id_comp]

end AntilexicographicProducts

section MultiSpaceGspHierarchy

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Multi-space GSP bra expansion (`K = N + 1` inner-product spaces): for every `j ≤ N` and
ket `x : E`, `levelBra Z N j x = (InnerProductSpace.toDual 𝕜 E x).comp (levelMetric Z N j)`,
with `levelBra Z N N x = InnerProductSpace.toDual 𝕜 E x` and step recursion
`levelBra Z N j x = (levelBra Z N (j + 1) x).comp (Z (j + 1))` for `j < N`. -/
theorem gsp_bra_recursion (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (x : E) :
    levelBra Z N N x = InnerProductSpace.toDual 𝕜 E x ∧
      (∀ j ≤ N, levelBra Z N j x = (InnerProductSpace.toDual 𝕜 E x).comp (levelMetric Z N j)) ∧
      (∀ j < N, levelBra Z N j x = (levelBra Z N (j + 1) x).comp (Z (j + 1))) :=
  ⟨levelBra_self Z N x, fun j _ ↦ levelBra_def Z N j x, fun _ hj ↦ levelBra_succ_right Z hj x⟩

omit [CompleteSpace E] in
/-- Recursive inner-product identities across the $K$-plet `{R_0, R_1, ..., R_N}` (`N = K - 1`):
`levelInner Z N j x y = levelInner Z N (j + 1) x (Z (j + 1) y)` for all `j < N`, and
`levelInner Z N 0 x y = ⟪x, levelMetric Z N 0 y⟫_𝕜`. -/
theorem gsp_inner_recursion (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (x y : E) :
    levelInner Z N N x y = ⟪x, y⟫_𝕜 ∧
      (∀ j < N, levelInner Z N j x y = levelInner Z N (j + 1) x (Z (j + 1) y)) ∧
      levelInner Z N 0 x y = ⟪x, levelMetric Z N 0 y⟫_𝕜 :=
  ⟨levelInner_self Z N x y, fun _ hj ↦ levelInner_succ_right Z hj x y, rfl⟩

/-- Table 1 auxiliary Hermiticities at level `j ≤ N`: when every factor `Z k`
(`1 ≤ k ≤ N`) is invertible and `IsLevelSelfAdjoint Z N m (Z m)` holds for all `m ≤ j`, the
operators `Z j`, `antilexY Z j` (`1 ≤ j`), `antilexX Z j` (`2 ≤ j`), `antilexW Z j` (`3 ≤ j`),
and every prefix product `prefixProd Z j a` (`a ≤ j`) are all level-`j` self-adjoint. -/
theorem gsp_table1_hermiticities {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ} (hjN : j ≤ N)
    (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ m ≤ j, IsLevelSelfAdjoint Z N m (Z m)) :
    IsLevelSelfAdjoint Z N j (Z j) ∧
      (1 ≤ j → IsLevelSelfAdjoint Z N j (antilexY Z j)) ∧
      (2 ≤ j → IsLevelSelfAdjoint Z N j (antilexX Z j)) ∧
      (3 ≤ j → IsLevelSelfAdjoint Z N j (antilexW Z j)) ∧
      (∀ a ≤ j, IsLevelSelfAdjoint Z N j (prefixProd Z j a)) := by
  refine ⟨hsa j le_rfl, fun hj1 ↦ ?_, fun hj2 ↦ ?_, fun hj3 ↦ ?_, fun a haj ↦ ?_⟩
  · rw [antilexY_eq_prefixProd Z hj1]
    exact isLevelSelfAdjoint_prefixProd (by omega) hjN hunits hsa
  · rw [antilexX_eq_prefixProd Z hj2]
    exact isLevelSelfAdjoint_prefixProd (by omega) hjN hunits hsa
  · rw [antilexW_eq_prefixProd Z hj3]
    exact isLevelSelfAdjoint_prefixProd (by omega) hjN hunits hsa
  · exact isLevelSelfAdjoint_prefixProd haj hjN hunits hsa

/-- Neighboring-space quasi-Hermiticity equivalence: for `j < N`,
`IsLevelSelfAdjoint Z N j (Z j)` holds iff
`levelAdjoint Z N (j + 1) (Z j) ∘L Z (j + 1) = Z (j + 1) ∘L Z j`. -/
theorem gsp_neighbor_quasiHermitian {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ} (hjN : j < N)
    (hunits : ∀ k, j < k → k ≤ N → IsUnit (Z k)) :
    IsLevelSelfAdjoint Z N j (Z j) ↔
      levelAdjoint Z N (j + 1) (Z j) ∘L Z (j + 1) = Z (j + 1) ∘L Z j := by
  have h := isLevelSelfAdjoint_iff_quasiHermitian (Nat.le_succ j) hjN hunits (Z j)
  rwa [levelMetric_def, descendProd_succ_left _ le_rfl, descendProd_self, mul_one] at h

/-- Systematic relegation rounds for `Y_j`, `X_j`, and `W_j` (Section 4.2.2): when `Z k`
(`1 ≤ k ≤ N`) is invertible and `IsLevelSelfAdjoint Z N m (Z m)` for all `m ≤ N`:
* for `1 ≤ j ≤ N`, `Y_j` is level-`j` self-adjoint and for `j < N` satisfies
  `levelAdjoint Z N (j + 1) (Y_j) ∘L Z (j + 1) = Z (j + 1) ∘L Y_j`;
* for `2 ≤ j ≤ N`, `X_j` is level-`j` self-adjoint and for `j < N` satisfies
  `levelAdjoint Z N (j + 1) (X_j) ∘L Z (j + 1) = Z (j + 1) ∘L X_j`;
* for `3 ≤ j ≤ N`, `W_j` is level-`j` self-adjoint and for `j < N` satisfies
  `levelAdjoint Z N (j + 1) (W_j) ∘L Z (j + 1) = Z (j + 1) ∘L W_j`. -/
theorem gsp_relegation_rounds {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ m ≤ N, IsLevelSelfAdjoint Z N m (Z m)) :
    (∀ j ∈ Set.Icc 1 N, IsLevelSelfAdjoint Z N j (antilexY Z j) ∧
        (j < N → levelAdjoint Z N (j + 1) (antilexY Z j) ∘L Z (j + 1) =
          Z (j + 1) ∘L antilexY Z j)) ∧
      (∀ j ∈ Set.Icc 2 N, IsLevelSelfAdjoint Z N j (antilexX Z j) ∧
        (j < N → levelAdjoint Z N (j + 1) (antilexX Z j) ∘L Z (j + 1) =
          Z (j + 1) ∘L antilexX Z j)) ∧
      (∀ j ∈ Set.Icc 3 N, IsLevelSelfAdjoint Z N j (antilexW Z j) ∧
        (j < N → levelAdjoint Z N (j + 1) (antilexW Z j) ∘L Z (j + 1) =
          Z (j + 1) ∘L antilexW Z j)) := by
  have hunits' : ∀ j k, j < k → k ≤ N → IsUnit (Z k) :=
    fun j k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hY : IsLevelSelfAdjoint Z N j (antilexY Z j) :=
      (gsp_table1_hermiticities hj.2 hunits fun m hm ↦ hsa m (hm.trans hj.2)).2.1 hj.1
    refine ⟨hY, fun hjN ↦ ?_⟩
    have hqh := (isLevelSelfAdjoint_iff_quasiHermitian (Nat.le_succ j) hjN (hunits' j)
      (antilexY Z j)).mp hY
    rwa [levelMetric_def, descendProd_succ_left _ le_rfl, descendProd_self, mul_one] at hqh
  · have hX : IsLevelSelfAdjoint Z N j (antilexX Z j) :=
      (gsp_table1_hermiticities hj.2 hunits fun m hm ↦ hsa m (hm.trans hj.2)).2.2.1 hj.1
    refine ⟨hX, fun hjN ↦ ?_⟩
    have hqh := (isLevelSelfAdjoint_iff_quasiHermitian (Nat.le_succ j) hjN (hunits' j)
      (antilexX Z j)).mp hX
    rwa [levelMetric_def, descendProd_succ_left _ le_rfl, descendProd_self, mul_one] at hqh
  · have hW : IsLevelSelfAdjoint Z N j (antilexW Z j) :=
      (gsp_table1_hermiticities hj.2 hunits fun m hm ↦ hsa m (hm.trans hj.2)).2.2.2.1 hj.1
    refine ⟨hW, fun hjN ↦ ?_⟩
    have hqh := (isLevelSelfAdjoint_iff_quasiHermitian (Nat.le_succ j) hjN (hunits' j)
      (antilexW Z j)).mp hW
    rwa [levelMetric_def, descendProd_succ_left _ le_rfl, descendProd_self, mul_one] at hqh

/-- Table 2 pseudo-Hermiticity relations across all levels `k < j ≤ N`,
together with its top row `j = N` (`H_math`): when all `Z m` (`1 ≤ m ≤ N`) are units and
`IsLevelSelfAdjoint Z N m (Z m)` for `m ≤ N`,
`levelAdjoint Z N j (Z k) ∘L levelMetric Z j k = levelMetric Z j k ∘L Z k`,
and at `j = N`, `(Z k).adjoint ∘L levelMetric Z N k = levelMetric Z N k ∘L Z k`. -/
theorem gsp_table2_quasiHermiticity {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hunits : ∀ m ∈ Set.Icc 1 N, IsUnit (Z m))
    (hsa : ∀ m ≤ N, IsLevelSelfAdjoint Z N m (Z m)) :
    (∀ k j, k < j → j ≤ N →
        levelAdjoint Z N j (Z k) ∘L levelMetric Z j k = levelMetric Z j k ∘L Z k) ∧
      (∀ k < N, (Z k).adjoint ∘L levelMetric Z N k = levelMetric Z N k ∘L Z k) := by
  refine ⟨fun k j hkj hjN ↦ levelAdjoint_quasiHermitian_of_lt hkj hjN hunits
    fun m hm ↦ hsa m (hm.trans hjN), fun k hkN ↦ ?_⟩
  have h := levelAdjoint_quasiHermitian_of_lt hkN le_rfl hunits hsa
  rwa [levelAdjoint_self] at h

end MultiSpaceGspHierarchy

end Papers.arxiv_2203_02674
