module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junze Zhang, "Complex structures on
   stratified Lie algebras", arXiv:2202.02111v1, https://arxiv.org/abs/2202.02111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02111.StratifiedBasic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complex Structures on Step-2 Nilpotent and Stratified Lie Algebras

Formalization of Section 3.2 (Theorem `\ref{47}` through Corollary `\ref{6nil}`) of *Complex
structures on stratified Lie algebras* by Junze Zhang (`arXiv:2202.02111v1`, 2022).

## Main declarations

- `Papers.arxiv_2202_02111.kSubspace`: the largest `J`-invariant subspace
  `k = c_1 ∩ J c_1` inside the derived ideal `c_1` (which equals `n_2` in a step-2 stratification).
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_two_or_three_of_step_two`: every complex
  structure on a step-2 nilpotent Lie algebra is nilpotent of step `2` or `3`.
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot`,
  `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_three_iff_pSeries_two_ne_bot`: exact
  step-2 vs. step-3 characterizations via `p_2 = [J c_1, L]`.
- `Papers.arxiv_2202_02111.isAbelianComplex_and_step_two_of_kSubspace_eq_bot`,
  `Papers.arxiv_2202_02111.admitsJInvariantStratification_and_step_two_of_kSubspace_eq`:
  Theorem `\ref{47}` part (i) and repaired parts (ii)–(iii).
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_two_of_invt_center`,
  `Papers.arxiv_2202_02111.not_invt_center_of_isNilpotentComplexOfStep_three`,
  `Papers.arxiv_2202_02111.not_admitsJInvariantStratification_of_isNilpotentComplexOfStep_three`:
  positive implications from Remark `\ref{r47}` and the top row of Table `\ref{2.1}`.
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_two_of_finrank_two`,
  `Papers.arxiv_2202_02111.invt_stratum_two_of_finrank_two_of_finrank_d1_eq_two`,
  `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_three_of_finrank_d1_lt`: Theorem `\ref{49}`
  part (i) and repaired part (ii).
- `Papers.arxiv_2202_02111.invt_topStratum_of_finrank_eq_finrank_d1`: Remark `\ref{33}`
  higher-step extension.
- `Papers.arxiv_2202_02111.center_invt_or_admitsJInvariantStratification_of_finrank_two`,
  `Papers.arxiv_2202_02111.admitsJInvariantStratification_of_finrank_two_of_finrank_center`:
  Corollary `\ref{36}` (repaired part 1 and part 2).
- `Papers.arxiv_2202_02111.admitsJInvariantStratification_of_finrank_six_step_two`:
  Corollary `\ref{6nil}`.

## Source correspondence

- `Complex_structures_on_stratified_Lie_algebras.tex` (Section 3,
  lines 437–545, `arXiv:2202.02111v1`):
  - Notation (`\mathfrak{k} = \mathfrak{n}_2 \cap J\mathfrak{n}_2`, L437): `kSubspace`,
    `kSubspace_def`, `mem_kSubspace_iff`, `kSubspace_invt`, `kSubspace_eq_lcs_one_iff_invt`.
  -  (`\eqref{eq:iu}`, L439–468): `lie_map_lcs_one_apply_map`,
    `pSeries_two_eq_lieBracketSpan_map_lcs_one`, `pSeries_two_invt_and_le_kSubspace`,
    `pSeries_three_eq_bot_of_step_two`, `isNilpotentComplexOfStep_two_or_three_of_step_two`,
    `isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot`,
    `isNilpotentComplexOfStep_three_iff_pSeries_two_ne_bot`,
    `isAbelianComplex_and_step_two_of_kSubspace_eq_bot`,
    `kSubspace_strict_of_isNilpotentComplexOfStep_three`,
    `admitsJInvariantStratification_and_step_two_of_kSubspace_eq`.
  -  & Table `\ref{2.1}` (L470–490): `isNilpotentComplexOfStep_two_of_invt_center`,
    `not_invt_center_of_isNilpotentComplexOfStep_three`,
    `not_admitsJInvariantStratification_of_isNilpotentComplexOfStep_three`.
  -  (L494–514): `isNilpotentComplexOfStep_two_of_finrank_two`,
    `invt_stratum_two_of_finrank_two_of_finrank_d1_eq_two`,
    `kSubspace_ne_bot_of_finrank_d1_le`,
    `isNilpotentComplexOfStep_three_of_finrank_d1_add_finrank_kSubspace_lt`,
    `isNilpotentComplexOfStep_three_of_finrank_d1_lt`.
  -  (L516–521): `invt_topStratum_of_finrank_eq_finrank_d1`,
    `invt_topStratum_of_finrank_two`.
  -  (L524–533): `center_invt_or_admitsJInvariantStratification_of_finrank_two`,
    `admitsJInvariantStratification_of_finrank_two_of_finrank_center`.
  -  (L537–544): `finrank_lcs_one_le_one_of_finrank_center_add_two`,
    `admitsJInvariantStratification_of_finrank_six_step_two`.

## Formalization Notes

- Theorem  part (ii) & Remark  part (ii) / Table `\ref{2.1}`
  (L445, L474, L484, L489): `⊥ < k < n_2` does not force step-3 nilpotency when `J n_2 ≤ z`, nor
  does `J z ≠ z` (even alongside non-strata-preservation) force step-3 nilpotency; step-2
  nilpotency of `J` need not imply `J z = z`, strata-preservation, or `k = 0 ∨ J n_2 = n_2`
  (8-dimensional counterexamples in `StepTwoCounterexamples.lean`).
- Theorem  part (iii) & Corollary  part 1 (L447, L526): `n_2 = k` ensures
  existence of a `J`-invariant stratification rather than preserving an arbitrary fixed complement
  `n_1` (6-dimensional counterexamples in `StepTwoCounterexamples.lean`).
- Theorem  part (ii) (L502): `dim d^1 ≤ 4l - 2` with `J n_2 ≠ n_2` guarantees `k ≠ ⊥`
  but not step-3 nilpotency (10-dimensional counterexample at `l = 2, dim d^1 = 6` in
  `StepTwoCounterexamples.lean`); repaired sharp bound is `dim d^1 ≤ 2l` (more generally
  `dim d^1 + dim k < 4l`).
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

/-! ### 1. The Largest `J`-Invariant Subspace `kSubspace` of `c_1` -/

section KSubspace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The largest `J`-invariant subspace `k = c_1 ∩ J c_1` inside the derived ideal `c_1`. -/
def kSubspace (J : Module.End ℝ L) : Submodule ℝ L :=
  (lowerCentralSeries ℝ L L 1).toSubmodule ⊓ (lowerCentralSeries ℝ L L 1).toSubmodule.map J

/-- Definitional unfolding of `kSubspace`. -/
theorem kSubspace_def (J : Module.End ℝ L) :
    kSubspace J =
      (lowerCentralSeries ℝ L L 1).toSubmodule ⊓
        (lowerCentralSeries ℝ L L 1).toSubmodule.map J := by rfl

@[simp, grind =]
theorem mem_kSubspace_iff (J : Module.End ℝ L) (x : L) :
    x ∈ kSubspace J ↔
      x ∈ lowerCentralSeries ℝ L L 1 ∧
        x ∈ (lowerCentralSeries ℝ L L 1).toSubmodule.map J := Iff.rfl

/-- `kSubspace J` is contained in `(c_1).toSubmodule`. -/
theorem kSubspace_le_lcs_one (J : Module.End ℝ L) :
    kSubspace J ≤ (lowerCentralSeries ℝ L L 1).toSubmodule :=
  inf_le_left

/-- When `J ∘ₗ J = -id`, `kSubspace J` is `J`-invariant. -/
theorem kSubspace_invt {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) :
    kSubspace J ∈ Module.End.invtSubmodule J := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  intro x hx
  rw [Submodule.mem_comap, mem_kSubspace_iff]
  rcases (mem_kSubspace_iff J x).mp hx with ⟨hx1, y, hy1, rfl⟩
  refine ⟨?_, J y, hx1, rfl⟩
  rw [hJJ y]
  exact (lowerCentralSeries ℝ L L 1).neg_mem hy1

/-- When `J ∘ₗ J = -id`, `kSubspace J = c_1` iff `c_1` is `J`-invariant. -/
theorem kSubspace_eq_lcs_one_iff_invt {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) :
    kSubspace J = (lowerCentralSeries ℝ L L 1).toSubmodule ↔
      (lowerCentralSeries ℝ L L 1).toSubmodule ∈ Module.End.invtSubmodule J := by
  constructor
  · intro heq
    rw [← heq]
    exact kSubspace_invt hJ2
  · intro hinv
    rw [kSubspace_def, map_eq_self_of_invtSubmodule hJ2 hinv, inf_idem]

/-- In a step-2 stratified Lie algebra, `𝒱 2 = (c_1).toSubmodule`. -/
theorem stratum_two_eq_lcs_one {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱]
    (h𝒱 : IsStepStratification 𝒱 2) :
    𝒱 2 = (lowerCentralSeries ℝ L L 1).toSubmodule :=
  (lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱).symm

/-- In a step-2 stratified Lie algebra, `kSubspace J = 𝒱 2 ⊓ (𝒱 2).map J`. -/
theorem kSubspace_eq_stratum_two_inf_map {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱]
    (h𝒱 : IsStepStratification 𝒱 2) (J : Module.End ℝ L) :
    kSubspace J = 𝒱 2 ⊓ (𝒱 2).map J := by
  rw [kSubspace_def, stratum_two_eq_lcs_one h𝒱]

end KSubspace

/-! ### 2. Step-2 Nilpotent Lie Algebras with Complex Structures (Theorem `\ref{47}`) -/

section StepTwoTheory

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- On a step-2 nilpotent Lie algebra, `c_1 ≤ center`. -/
theorem lcs_one_le_center_of_step_two (hk : IsNilpotentOfStep ℝ L 2) :
    lowerCentralSeries ℝ L L 1 ≤ LieAlgebra.center ℝ L := by
  have hc2 : lowerCentralSeries ℝ L L 2 = ⊥ := ((isNilpotentOfStep_iff ℝ L 2).mp hk).2.1
  intro z hz
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  have hmem : ⁅x, z⁆ ∈ lowerCentralSeries ℝ L L 2 := by
    rw [lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz
  rw [hc2, LieSubmodule.mem_bot] at hmem
  exact hmem

/-- For any `z ∈ center ℝ L` and `x : L`, Newlander--Nirenberg implies `⁅J z, J x⁆ = J ⁅J z, x⁆`
(i.e. `ad (J z)` is `ℂ`-linear). -/
theorem lie_map_center_apply_map {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) :
    ⁅J z, J x⁆ = J ⁅J z, x⁆ := by
  have hz' : ∀ y : L, ⁅z, y⁆ = 0 := fun y ↦ by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz y, neg_zero]
  have hN := nijenhuis_apply_eq_zero hJ z x
  rw [hz' x, hz' (J x), sub_zero, add_zero, sub_eq_zero] at hN
  exact hN

/-- On a step-2 nilpotent Lie algebra, `ad (J z)` is `ℂ`-linear for every `z ∈ c_1`. -/
theorem lie_map_lcs_one_apply_map (hk : IsNilpotentOfStep ℝ L 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {z : L} (hz : z ∈ lowerCentralSeries ℝ L L 1) (x : L) :
    ⁅J z, J x⁆ = J ⁅J z, x⁆ :=
  lie_map_center_apply_map hJ (lcs_one_le_center_of_step_two hk hz) x

/-- On a step-2 nilpotent Lie algebra, `p_2 = [J c_1, L]`. -/
theorem pSeries_two_eq_lieBracketSpan_map_lcs_one (hk : IsNilpotentOfStep ℝ L 2)
    (J : Module.End ℝ L) :
    (pSeries J 2).toSubmodule =
      Submodule.lieBracketSpan ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) ⊤ := by
  have hc2 : lowerCentralSeries ℝ L L 2 = ⊥ := ((isNilpotentOfStep_iff ℝ L 2).mp hk).2.1
  rw [pSeries_succ_toSubmodule, pSeries_one_eq_lowerCentralSeries_one]
  have hbot : Submodule.lieBracketSpan (lowerCentralSeries ℝ L L 1).toSubmodule ⊤ = ⊥ := by
    rw [eq_bot_iff, Submodule.lieBracketSpan_le]
    intro z hz y _
    rw [Submodule.mem_bot, ← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule ℝ L L z).mp (lcs_one_le_center_of_step_two hk hz) y
  rw [hbot, bot_sup_eq]

/-- On a step-2 nilpotent Lie algebra, `p_2` is `J`-invariant and contained in `kSubspace J`. -/
theorem pSeries_two_invt_and_le_kSubspace (hk : IsNilpotentOfStep ℝ L 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (pSeries J 2).toSubmodule ∈ Module.End.invtSubmodule J ∧
      (pSeries J 2).toSubmodule ≤ kSubspace J := by
  have hinv : (pSeries J 2).toSubmodule ∈ Module.End.invtSubmodule J := by
    rw [pSeries_two_eq_lieBracketSpan_map_lcs_one hk J]
    intro x hx
    rw [Submodule.mem_comap]
    rw [Submodule.lieBracketSpan_def] at hx ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨_, ⟨z, hz, rfl⟩, y, -, rfl⟩
    rw [← lie_map_lcs_one_apply_map hk hJ hz y]
    exact Submodule.subset_span ⟨J z, ⟨z, hz, rfl⟩, J y, trivial, rfl⟩
  have hle_c1 : (pSeries J 2).toSubmodule ≤ (lowerCentralSeries ℝ L L 1).toSubmodule := by
    rw [← pSeries_one_eq_lowerCentralSeries_one J]
    exact pSeries_antitone J (by omega : 1 ≤ 2)
  refine ⟨hinv, le_inf hle_c1 ?_⟩
  calc
    (pSeries J 2).toSubmodule
      = (pSeries J 2).toSubmodule.map J := (map_eq_self_of_invtSubmodule hJ.1 hinv).symm
    _ ≤ (lowerCentralSeries ℝ L L 1).toSubmodule.map J := Submodule.map_mono hle_c1

/-- On a step-2 nilpotent Lie algebra, `p_3 = ⊥`. -/
theorem pSeries_three_eq_bot_of_step_two (hk : IsNilpotentOfStep ℝ L 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    pSeries J 3 = ⊥ := by
  obtain ⟨hinv, hle_k⟩ := pSeries_two_invt_and_le_kSubspace hk hJ
  have hle_z : (pSeries J 2).toSubmodule ≤ (LieAlgebra.center ℝ L).toSubmodule :=
    (hle_k.trans (kSubspace_le_lcs_one J)).trans (lcs_one_le_center_of_step_two hk)
  apply LieSubmodule.toSubmodule_injective
  rw [pSeries_succ_toSubmodule, LieSubmodule.bot_toSubmodule, sup_eq_bot_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff, Submodule.lieBracketSpan_le]
    intro u hu y _
    rw [Submodule.mem_bot, ← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule ℝ L L u).mp (hle_z hu) y
  · rw [map_eq_self_of_invtSubmodule hJ.1 hinv, eq_bot_iff, Submodule.lieBracketSpan_le]
    intro u hu y _
    rw [Submodule.mem_bot, ← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule ℝ L L u).mp (hle_z hu) y

/-- Exact characterization of step-2 nilpotency of `J` on a step-2 nilpotent Lie algebra:
`IsNilpotentComplexOfStep hJ 2 ↔ pSeries J 2 = ⊥`. -/
theorem isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ 2 ↔ pSeries J 2 = ⊥ := by
  have hc1_ne : lowerCentralSeries ℝ L L 1 ≠ ⊥ := ((isNilpotentOfStep_iff ℝ L 2).mp hk).2.2
  rw [isNilpotentComplexOfStep_iff_pSeries_eq_bot hJ 2,
    show (2 : ℕ) - 1 = 1 from rfl, pSeries_one_eq_lowerCentralSeries_one J]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hc1_ne⟩⟩

/-- Exact characterization of step-2 nilpotency of `J` via `J c_1 ≤ center`. -/
theorem isNilpotentComplexOfStep_two_iff_map_lcs_one_le_center (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ 2 ↔
      (lowerCentralSeries ℝ L L 1).toSubmodule.map J ≤ (LieAlgebra.center ℝ L).toSubmodule := by
  rw [isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot hk hJ, ← LieSubmodule.toSubmodule_eq_bot,
    pSeries_two_eq_lieBracketSpan_map_lcs_one hk J, eq_bot_iff, Submodule.lieBracketSpan_le]
  constructor
  · intro h x hx
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
    intro y
    have h0 := h x hx y trivial
    rw [Submodule.mem_bot, ← lie_skew, neg_eq_zero] at h0
    exact h0
  · intro h x hx y _
    rw [Submodule.mem_bot, ← lie_skew, neg_eq_zero]
    exact (LieModule.mem_maxTrivSubmodule ℝ L L x).mp (h hx) y

/-- Exact characterization of step-3 nilpotency of `J` on a step-2 nilpotent Lie algebra:
`IsNilpotentComplexOfStep hJ 3 ↔ pSeries J 2 ≠ ⊥`. -/
theorem isNilpotentComplexOfStep_three_iff_pSeries_two_ne_bot (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ 3 ↔ pSeries J 2 ≠ ⊥ := by
  rw [isNilpotentComplexOfStep_iff_pSeries_eq_bot hJ 3]
  simp [pSeries_three_eq_bot_of_step_two hk hJ]

/-- Exact characterization of step-3 nilpotency of `J` via `¬ (J c_1 ≤ center)`. -/
theorem isNilpotentComplexOfStep_three_iff_not_map_lcs_one_le_center (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ 3 ↔
      ¬ (lowerCentralSeries ℝ L L 1).toSubmodule.map J ≤ (LieAlgebra.center ℝ L).toSubmodule := by
  rw [isNilpotentComplexOfStep_three_iff_pSeries_two_ne_bot hk hJ, ne_eq,
    ← isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot hk hJ,
    isNilpotentComplexOfStep_two_iff_map_lcs_one_le_center hk hJ]

/-- Every complex structure on a step-2 nilpotent real Lie algebra is nilpotent of step `2` or
`3`. -/
theorem isNilpotentComplexOfStep_two_or_three_of_step_two (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ 2 ∨ IsNilpotentComplexOfStep hJ 3 := by
  by_cases h2 : pSeries J 2 = ⊥
  · exact Or.inl ((isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot hk hJ).mpr h2)
  · exact Or.inr ((isNilpotentComplexOfStep_three_iff_pSeries_two_ne_bot hk hJ).mpr h2)

/-- Every complex structure on a step-2 nilpotent Lie algebra is nilpotent. -/
theorem isNilpotentComplex_of_step_two (hk : IsNilpotentOfStep ℝ L 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplex hJ := by
  rcases isNilpotentComplexOfStep_two_or_three_of_step_two hk hJ with h2 | h3
  · exact (isNilpotentComplex_iff hJ).mpr ⟨2, h2⟩
  · exact (isNilpotentComplex_iff hJ).mpr ⟨3, h3⟩

/-- If `kSubspace J = ⊥` (on ANY real Lie algebra `L` with a complex structure `J`), then `J` is an
abelian complex structure (`[J x, J y] = [x, y]`). -/
theorem isAbelianComplexLieStructure_of_kSubspace_eq_bot {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hk0 : kSubspace J = ⊥) :
    LinearMap.IsAbelianComplexLieStructure (LieAlgebra.lieBracket ℝ L) J := by
  refine LinearMap.isAbelianComplexLieStructure_iff.mpr ⟨hJ, fun x y ↦ ?_⟩
  have hN := nijenhuis_apply_eq_zero hJ x y
  have heq : ⁅J x, J y⁆ - ⁅x, y⁆ = J (⁅J x, y⁆ + ⁅x, J y⁆) := sub_eq_zero.mp hN
  have hmem_c1 : ⁅J x, J y⁆ - ⁅x, y⁆ ∈ lowerCentralSeries ℝ L L 1 := by
    rw [lowerCentralSeries_one_eq_top_lie_top]
    exact (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆).sub_mem
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  have hmem_Jc1 : ⁅J x, J y⁆ - ⁅x, y⁆ ∈ (lowerCentralSeries ℝ L L 1).toSubmodule.map J := by
    rw [heq]
    refine ⟨⁅J x, y⁆ + ⁅x, J y⁆, ?_, rfl⟩
    change ⁅J x, y⁆ + ⁅x, J y⁆ ∈ lowerCentralSeries ℝ L L 1
    rw [lowerCentralSeries_one_eq_top_lie_top]
    exact (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆).add_mem
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  have hmem_k : ⁅J x, J y⁆ - ⁅x, y⁆ ∈ kSubspace J :=
    (mem_kSubspace_iff J _).mpr ⟨hmem_c1, hmem_Jc1⟩
  rw [hk0, Submodule.mem_bot, sub_eq_zero] at hmem_k
  exact hmem_k

/-- On a step-2 nilpotent real Lie algebra, if `kSubspace J = ⊥`, then `J` is abelian, `d_1` is
abelian, the center is `J`-invariant, and `J` is nilpotent of step `2`. -/
theorem isAbelianComplex_and_step_two_of_kSubspace_eq_bot (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hk0 : kSubspace J = ⊥) :
    LinearMap.IsAbelianComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
      IsLieAbelian (jInvDescending J hJ.1 1) ∧
      (LieAlgebra.center ℝ L).toSubmodule ∈ Module.End.invtSubmodule J ∧
      IsNilpotentComplexOfStep hJ 2 := by
  have hab : LinearMap.IsAbelianComplexLieStructure (LieAlgebra.lieBracket ℝ L) J :=
    isAbelianComplexLieStructure_of_kSubspace_eq_bot hJ hk0
  have hp2 : pSeries J 2 = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.bot_toSubmodule, eq_bot_iff]
    exact (pSeries_two_invt_and_le_kSubspace hk hJ).2.trans hk0.le
  have hstep2 : IsNilpotentComplexOfStep hJ 2 :=
    (isNilpotentComplexOfStep_two_iff_pSeries_two_eq_bot hk hJ).mpr hp2
  have hd1_ab : IsLieAbelian (jInvDescending J hJ.1 1) := by
    simpa using isLieAbelian_jInvDescending_pred hJ hstep2
  have hz_inv : (LieAlgebra.center ℝ L).toSubmodule ∈ Module.End.invtSubmodule J := by
    rw [← ucs_bot_one_eq_center]
    exact invt_ucs_of_isAbelianComplexLieStructure hab 1
  exact ⟨hab, hd1_ab, hz_inv, hstep2⟩

/-- If `J` is nilpotent of step `3` on a step-2 nilpotent real Lie algebra, then
`⊥ < kSubspace J < c_1`. -/
theorem kSubspace_strict_of_isNilpotentComplexOfStep_three (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hstep3 : IsNilpotentComplexOfStep hJ 3) :
    ⊥ < kSubspace J ∧ kSubspace J < (lowerCentralSeries ℝ L L 1).toSubmodule := by
  have hp2_ne : pSeries J 2 ≠ ⊥ :=
    (isNilpotentComplexOfStep_three_iff_pSeries_two_ne_bot hk hJ).mp hstep3
  have hk_ne : kSubspace J ≠ ⊥ := by
    intro hk0
    have hle : (pSeries J 2).toSubmodule ≤ ⊥ :=
      (pSeries_two_invt_and_le_kSubspace hk hJ).2.trans hk0.le
    exact hp2_ne (LieSubmodule.toSubmodule_injective (eq_bot_iff.mpr hle))
  have hk_lt : kSubspace J < (lowerCentralSeries ℝ L L 1).toSubmodule := by
    refine lt_of_le_of_ne (kSubspace_le_lcs_one J) ?_
    intro heq
    have hc1_inv : (lowerCentralSeries ℝ L L 1).toSubmodule ∈ Module.End.invtSubmodule J :=
      (kSubspace_eq_lcs_one_iff_invt hJ.1).mp heq
    have hmap_le : (lowerCentralSeries ℝ L L 1).toSubmodule.map J ≤
        (LieAlgebra.center ℝ L).toSubmodule := by
      rw [map_eq_self_of_invtSubmodule hJ.1 hc1_inv]
      exact lcs_one_le_center_of_step_two hk
    exact (isNilpotentComplexOfStep_three_iff_not_map_lcs_one_le_center hk hJ).mp hstep3 hmap_le
  exact ⟨bot_lt_iff_ne_bot.mpr hk_ne, hk_lt⟩

/-- On a step-2 nilpotent real Lie algebra, if `kSubspace J = c_1` (equivalently `c_1` is
`J`-invariant), then `L` admits a `J`-invariant step-2 stratification and `J` is nilpotent of
step `2`. -/
theorem admitsJInvariantStratification_and_step_two_of_kSubspace_eq (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hkeq : kSubspace J = (lowerCentralSeries ℝ L L 1).toSubmodule) :
    AdmitsJInvariantStratification J 2 ∧ IsNilpotentComplexOfStep hJ 2 := by
  have hc1_inv : (lowerCentralSeries ℝ L L 1).toSubmodule ∈ Module.End.invtSubmodule J :=
    (kSubspace_eq_lcs_one_iff_invt hJ.1).mp hkeq
  have hadm : AdmitsJInvariantStratification J 2 :=
    admitsJInvariantStratification_of_isNilpotentOfStep_two hk hJ hc1_inv
  obtain ⟨𝒱, _, h𝒱, hpres⟩ := admitsJInvariantStratification_iff.mp hadm
  exact ⟨hadm, (invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving h𝒱 hJ hpres).2.2⟩

/-- On a step-2 nilpotent real Lie algebra, if the center is `J`-invariant then `J` is nilpotent
of step `2`. -/
theorem isNilpotentComplexOfStep_two_of_invt_center (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hz : (LieAlgebra.center ℝ L).toSubmodule ∈ Module.End.invtSubmodule J) :
    IsNilpotentComplexOfStep hJ 2 := by
  rw [isNilpotentComplexOfStep_two_iff_map_lcs_one_le_center hk hJ]
  exact (Submodule.map_mono (lcs_one_le_center_of_step_two hk)).trans_eq
    (map_eq_self_of_invtSubmodule hJ.1 hz)

/-- On a step-2 nilpotent real Lie algebra, if `J` is nilpotent of step `3` then the center is not
`J`-invariant. -/
theorem not_invt_center_of_isNilpotentComplexOfStep_three (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hstep3 : IsNilpotentComplexOfStep hJ 3) :
    (LieAlgebra.center ℝ L).toSubmodule ∉ Module.End.invtSubmodule J := fun hz ↦
  ((isNilpotentComplexOfStep_iff hJ 3).mp hstep3).2.2
    ((isNilpotentComplexOfStep_iff hJ 2).mp
      (isNilpotentComplexOfStep_two_of_invt_center hk hJ hz)).2.1

/-- If a complex structure `J` on a real Lie algebra is nilpotent of step `3`, then `L` admits no
`J`-invariant step-2 stratification. -/
theorem not_admitsJInvariantStratification_of_isNilpotentComplexOfStep_three {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hstep3 : IsNilpotentComplexOfStep hJ 3) :
    ¬ AdmitsJInvariantStratification J 2 := by
  intro hadm
  obtain ⟨𝒱, _, h𝒱, hpres⟩ := admitsJInvariantStratification_iff.mp hadm
  have hstep2 :=
    (invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving h𝒱 hJ hpres).2.2
  exact ((isNilpotentComplexOfStep_iff hJ 3).mp hstep3).2.2
    ((isNilpotentComplexOfStep_iff hJ 2).mp hstep2).2.1

end StepTwoTheory

/-! ### 3. Dimension Bounds on `n_2` and `d^1` (Theorem `\ref{49}`, Remark `\ref{33}`,
Corollaries `\ref{36}` and `\ref{6nil}`) -/

section StepTwoDimensions

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2`, every complex
structure `J` is nilpotent of step `2`. -/
theorem isNilpotentComplexOfStep_two_of_finrank_two [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 2)
    (hdim2 : Module.finrank ℝ (𝒱 2) = 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ 2 := by
  have hk_step : IsNilpotentOfStep ℝ L 2 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hc1_eq : (lowerCentralSeries ℝ L L 1).toSubmodule = 𝒱 2 := (stratum_two_eq_lcs_one h𝒱).symm
  have hdim_k_le : Module.finrank ℝ (kSubspace J) ≤ 2 := by
    calc
      Module.finrank ℝ (kSubspace J)
        ≤ Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule :=
          Submodule.finrank_mono (kSubspace_le_lcs_one J)
      _ = Module.finrank ℝ (𝒱 2) := by rw [hc1_eq]
      _ = 2 := hdim2
  have hev_k : Even (Module.finrank ℝ (kSubspace J)) :=
    even_finrank_of_invtSubmodule hJ.1 (kSubspace J) (kSubspace_invt hJ.1)
  obtain ⟨m, hm⟩ := hev_k
  rcases (by omega : Module.finrank ℝ (kSubspace J) = 0 ∨ Module.finrank ℝ (kSubspace J) = 2) with
    h0 | h2
  · have hk0 : kSubspace J = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact (isAbelianComplex_and_step_two_of_kSubspace_eq_bot hk_step hJ hk0).2.2.2
  · have hkeq : kSubspace J = (lowerCentralSeries ℝ L L 1).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (kSubspace_le_lcs_one J) (by rw [h2, hc1_eq, hdim2])
    exact (admitsJInvariantStratification_and_step_two_of_kSubspace_eq hk_step hJ hkeq).2

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2` and `dim d^1 = 2`,
the top stratum `n_2` is `J`-invariant (`J n_2 = n_2`). -/
theorem invt_stratum_two_of_finrank_two_of_finrank_d1_eq_two [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 2)
    (hdim2 : Module.finrank ℝ (𝒱 2) = 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hdimd1 : Module.finrank ℝ (jInvAscending hJ 1) = 2) :
    𝒱 2 ∈ Module.End.invtSubmodule J ∧ (𝒱 2).map J = 𝒱 2 := by
  have hstep2 : IsNilpotentComplexOfStep hJ 2 :=
    isNilpotentComplexOfStep_two_of_finrank_two h𝒱 hdim2 hJ
  have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
    hJ hstep2 1
  have hle : 𝒱 2 ⊔ (𝒱 2).map J ≤ (jInvAscending hJ 1).toSubmodule := by
    rw [stratum_two_eq_lcs_one h𝒱]
    exact hchain.1.trans (hchain.2.1.trans (by simpa using hchain.2.2))
  have hle2 : 𝒱 2 ≤ (jInvAscending hJ 1).toSubmodule := le_sup_left.trans hle
  have heq : 𝒱 2 = (jInvAscending hJ 1).toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle2 (by
      change Module.finrank ℝ (𝒱 2) = Module.finrank ℝ (jInvAscending hJ 1).toSubmodule
      rw [hdim2]; exact hdimd1.symm)
  have hinv : 𝒱 2 ∈ Module.End.invtSubmodule J := by
    rw [heq]
    exact jInvAscending_invt hJ 1
  exact ⟨hinv, map_eq_self_of_invtSubmodule hJ.1 hinv⟩

/-- On a finite-dimensional step-`k` stratified real Lie algebra with a nilpotent complex structure
`J` of step `k`, if `dim n_k = dim d^1`, then the top stratum `n_k` is `J`-invariant
(`J n_k = n_k`). -/
theorem invt_topStratum_of_finrank_eq_finrank_d1 [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hkJ : IsNilpotentComplexOfStep hJ k)
    (hdim : Module.finrank ℝ (𝒱 k) = Module.finrank ℝ (jInvAscending hJ 1)) :
    𝒱 k ∈ Module.End.invtSubmodule J ∧ (𝒱 k).map J = 𝒱 k := by
  have hk_pos : 1 ≤ k := (isStepStratification_iff.mp h𝒱).1
  have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
    hJ hkJ (k - 1)
  have hle : 𝒱 k ≤ (jInvAscending hJ 1).toSubmodule := by
    rw [← lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱]
    have h1 := le_sup_left.trans (hchain.1.trans (hchain.2.1.trans hchain.2.2))
    rwa [Nat.sub_sub_self hk_pos] at h1
  have heq : 𝒱 k = (jInvAscending hJ 1).toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle hdim
  have hinv : 𝒱 k ∈ Module.End.invtSubmodule J := by
    rw [heq]
    exact jInvAscending_invt hJ 1
  exact ⟨hinv, map_eq_self_of_invtSubmodule hJ.1 hinv⟩

/-- On a finite-dimensional step-`k` stratified real Lie algebra with a nilpotent complex structure
`J` of step `k`, if `dim n_k = 2` and `dim d^1 = 2`, then `n_k` is `J`-invariant (`J n_k = n_k`). -/
theorem invt_topStratum_of_finrank_two [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hkJ : IsNilpotentComplexOfStep hJ k) (hdimk : Module.finrank ℝ (𝒱 k) = 2)
    (hdimd1 : Module.finrank ℝ (jInvAscending hJ 1) = 2) :
    𝒱 k ∈ Module.End.invtSubmodule J ∧ (𝒱 k).map J = 𝒱 k :=
  invt_topStratum_of_finrank_eq_finrank_d1 h𝒱 hJ hkJ (hdimk.trans hdimd1.symm)

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2l` (`1 ≤ l`) and
`dim d^1 ≤ 4l - 2`, the `J`-invariant subspace `kSubspace J` inside `n_2` is nonzero. -/
theorem kSubspace_ne_bot_of_finrank_d1_le [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 2) {l : ℕ}
    (hl : 1 ≤ l) (hdim2 : Module.finrank ℝ (𝒱 2) = 2 * l) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hdimd1 : Module.finrank ℝ (jInvAscending hJ 1) ≤ 4 * l - 2) :
    kSubspace J ≠ ⊥ := by
  intro hk0
  have hk_step : IsNilpotentOfStep ℝ L 2 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hstep2 : IsNilpotentComplexOfStep hJ 2 :=
    (isAbelianComplex_and_step_two_of_kSubspace_eq_bot hk_step hJ hk0).2.2.2
  have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
    hJ hstep2 1
  have hle : (lowerCentralSeries ℝ L L 1).toSubmodule ⊔
      (lowerCentralSeries ℝ L L 1).toSubmodule.map J ≤ (jInvAscending hJ 1).toSubmodule :=
    hchain.1.trans (hchain.2.1.trans (by simpa using hchain.2.2))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (lowerCentralSeries ℝ L L 1).toSubmodule ((lowerCentralSeries ℝ L L 1).toSubmodule.map J)
  have hinf : (lowerCentralSeries ℝ L L 1).toSubmodule ⊓
      (lowerCentralSeries ℝ L L 1).toSubmodule.map J = ⊥ := hk0
  have hmap_dim : Module.finrank ℝ ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) =
      Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule :=
    (Submodule.equivMapOfInjective J hJ.toLinearEquiv.injective _).finrank_eq.symm
  have hc1_dim : Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule = 2 * l := by
    rw [← stratum_two_eq_lcs_one h𝒱]; exact hdim2
  rw [hinf, finrank_bot, add_zero, hmap_dim, hc1_dim] at hsum
  have hle_dim : Module.finrank ℝ ↥((lowerCentralSeries ℝ L L 1).toSubmodule ⊔
      (lowerCentralSeries ℝ L L 1).toSubmodule.map J) ≤
      Module.finrank ℝ (jInvAscending hJ 1) := Submodule.finrank_mono hle
  omega

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2l` and
`dim d^1 + dim k < 4l`, the complex structure `J` is nilpotent of step `3`. -/
theorem isNilpotentComplexOfStep_three_of_finrank_d1_add_finrank_kSubspace_lt
    [FiniteDimensional ℝ L] {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱]
    (h𝒱 : IsStepStratification 𝒱 2) {l : ℕ} (hdim2 : Module.finrank ℝ (𝒱 2) = 2 * l)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hbound : Module.finrank ℝ (jInvAscending hJ 1) + Module.finrank ℝ (kSubspace J) < 4 * l) :
    IsNilpotentComplexOfStep hJ 3 := by
  have hk_step : IsNilpotentOfStep ℝ L 2 := isNilpotentOfStep_of_isStepStratification h𝒱
  rcases isNilpotentComplexOfStep_two_or_three_of_step_two hk_step hJ with hstep2 | hstep3
  · exfalso
    have hchain := lowerCentralSeries_sup_map_le_pSeriesSupMap_le_jInvDescending_le_jInvAscending
      hJ hstep2 1
    have hle : (lowerCentralSeries ℝ L L 1).toSubmodule ⊔
        (lowerCentralSeries ℝ L L 1).toSubmodule.map J ≤ (jInvAscending hJ 1).toSubmodule :=
      hchain.1.trans (hchain.2.1.trans (by simpa using hchain.2.2))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (lowerCentralSeries ℝ L L 1).toSubmodule ((lowerCentralSeries ℝ L L 1).toSubmodule.map J)
    have hmap_dim : Module.finrank ℝ ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) =
        Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule :=
      (Submodule.equivMapOfInjective J hJ.toLinearEquiv.injective _).finrank_eq.symm
    have hc1_dim : Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule = 2 * l := by
      rw [← stratum_two_eq_lcs_one h𝒱]; exact hdim2
    have hle_dim : Module.finrank ℝ ↥((lowerCentralSeries ℝ L L 1).toSubmodule ⊔
        (lowerCentralSeries ℝ L L 1).toSubmodule.map J) ≤
        Module.finrank ℝ (jInvAscending hJ 1) := Submodule.finrank_mono hle
    change Module.finrank ℝ ↥((lowerCentralSeries ℝ L L 1).toSubmodule ⊔
        (lowerCentralSeries ℝ L L 1).toSubmodule.map J) +
        Module.finrank ℝ (kSubspace J) =
        Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule +
        Module.finrank ℝ ((lowerCentralSeries ℝ L L 1).toSubmodule.map J) at hsum
    omega
  · exact hstep3

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2l`, if
`dim d^1 ≤ 2l` and `n_2` is not `J`-invariant, then `J` is nilpotent of step `3`. -/
theorem isNilpotentComplexOfStep_three_of_finrank_d1_lt [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 2) {l : ℕ}
    (hdim2 : Module.finrank ℝ (𝒱 2) = 2 * l) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hdimd1 : Module.finrank ℝ (jInvAscending hJ 1) ≤ 2 * l)
    (hnotinv : 𝒱 2 ∉ Module.End.invtSubmodule J) :
    IsNilpotentComplexOfStep hJ 3 := by
  have hk_lt : kSubspace J < (lowerCentralSeries ℝ L L 1).toSubmodule := by
    refine lt_of_le_of_ne (kSubspace_le_lcs_one J) fun heq ↦ ?_
    have hinv := (kSubspace_eq_lcs_one_iff_invt hJ.1).mp heq
    rw [← stratum_two_eq_lcs_one h𝒱] at hinv
    exact hnotinv hinv
  have hdim_k_lt : Module.finrank ℝ (kSubspace J) < 2 * l := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hk_lt
    rwa [← stratum_two_eq_lcs_one h𝒱, hdim2] at hlt
  exact isNilpotentComplexOfStep_three_of_finrank_d1_add_finrank_kSubspace_lt h𝒱 hdim2 hJ
    (by omega)

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2`, every complex
structure `J` either preserves the center `z` or preserves `n_2` (and hence `L` admits a
`J`-invariant step-2 stratification). -/
theorem center_invt_or_admitsJInvariantStratification_of_finrank_two [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 2)
    (hdim2 : Module.finrank ℝ (𝒱 2) = 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (LieAlgebra.center ℝ L).toSubmodule ∈ Module.End.invtSubmodule J ∨
      (𝒱 2 ∈ Module.End.invtSubmodule J ∧ AdmitsJInvariantStratification J 2) := by
  have hk_step : IsNilpotentOfStep ℝ L 2 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hc1_eq : (lowerCentralSeries ℝ L L 1).toSubmodule = 𝒱 2 := (stratum_two_eq_lcs_one h𝒱).symm
  have hdim_k_le : Module.finrank ℝ (kSubspace J) ≤ 2 := by
    calc
      Module.finrank ℝ (kSubspace J)
        ≤ Module.finrank ℝ (lowerCentralSeries ℝ L L 1).toSubmodule :=
          Submodule.finrank_mono (kSubspace_le_lcs_one J)
      _ = 2 := by rw [hc1_eq, hdim2]
  obtain ⟨m, hm⟩ := even_finrank_of_invtSubmodule hJ.1 (kSubspace J) (kSubspace_invt hJ.1)
  rcases (by omega : Module.finrank ℝ (kSubspace J) = 0 ∨ Module.finrank ℝ (kSubspace J) = 2) with
    h0 | h2
  · have hk0 : kSubspace J = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact Or.inl (isAbelianComplex_and_step_two_of_kSubspace_eq_bot hk_step hJ hk0).2.2.1
  · have hkeq : kSubspace J = (lowerCentralSeries ℝ L L 1).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (kSubspace_le_lcs_one J) (by rw [h2, hc1_eq, hdim2])
    have hc1_inv : (lowerCentralSeries ℝ L L 1).toSubmodule ∈ Module.End.invtSubmodule J :=
      (kSubspace_eq_lcs_one_iff_invt hJ.1).mp hkeq
    have hadm := (admitsJInvariantStratification_and_step_two_of_kSubspace_eq hk_step hJ hkeq).1
    rw [hc1_eq] at hc1_inv
    exact Or.inr ⟨hc1_inv, hadm⟩

/-- On a finite-dimensional step-2 stratified real Lie algebra with `dim n_2 = 2`, if either
`2 ≤ dim z ≤ 3` or (`dim z = 4` and `z` is not `J`-invariant), then `L` admits a `J`-invariant
step-2 stratification. -/
theorem admitsJInvariantStratification_of_finrank_two_of_finrank_center [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 2)
    (hdim2 : Module.finrank ℝ (𝒱 2) = 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hz : (2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) ∧
            Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ 3) ∨
          (Module.finrank ℝ (LieAlgebra.center ℝ L) = 4 ∧
            (LieAlgebra.center ℝ L).toSubmodule ∉ Module.End.invtSubmodule J)) :
    AdmitsJInvariantStratification J 2 := by
  have hk_step : IsNilpotentOfStep ℝ L 2 := isNilpotentOfStep_of_isStepStratification h𝒱
  have hnil : IsNilpotentComplex hJ := isNilpotentComplex_of_step_two hk_step hJ
  have hd1_ne : jInvAscending hJ 1 ≠ ⊥ := jInvAscending_one_ne_bot_of_isNilpotentComplex hJ hnil
  have hd1_ge : 2 ≤ Module.finrank ℝ (jInvAscending hJ 1) :=
    two_le_finrank_of_invtSubmodule hJ.1 (jInvAscending_invt hJ 1)
      (fun hbot ↦ hd1_ne (LieSubmodule.toSubmodule_injective hbot))
  have hd1_even : Even (Module.finrank ℝ (jInvAscending hJ 1)) :=
    even_finrank_of_invtSubmodule hJ.1 _ (jInvAscending_invt hJ 1)
  have hd1_le_z : (jInvAscending hJ 1).toSubmodule ≤ (LieAlgebra.center ℝ L).toSubmodule := by
    rw [← ucs_bot_one_eq_center]
    exact jInvAscending_le_ucs_bot hJ 1
  have hdim_d1_eq : Module.finrank ℝ (jInvAscending hJ 1) = 2 := by
    obtain ⟨m, hm⟩ := hd1_even
    rcases hz with ⟨_, hz3⟩ | ⟨hz4, hz_notinv⟩
    · have hle : Module.finrank ℝ (jInvAscending hJ 1) ≤ Module.finrank ℝ (LieAlgebra.center ℝ L) :=
        Submodule.finrank_mono hd1_le_z
      omega
    · have hlt : (jInvAscending hJ 1).toSubmodule < (LieAlgebra.center ℝ L).toSubmodule := by
        refine lt_of_le_of_ne hd1_le_z fun heq ↦ ?_
        apply hz_notinv
        rw [← heq]
        exact jInvAscending_invt hJ 1
      have hdim_lt : Module.finrank ℝ (jInvAscending hJ 1) <
          Module.finrank ℝ (LieAlgebra.center ℝ L) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hinv2 : 𝒱 2 ∈ Module.End.invtSubmodule J :=
    (invt_stratum_two_of_finrank_two_of_finrank_d1_eq_two h𝒱 hdim2 hJ hdim_d1_eq).1
  rw [stratum_two_eq_lcs_one h𝒱] at hinv2
  exact admitsJInvariantStratification_of_isNilpotentOfStep_two hk_step hJ hinv2

/-- In any finite-dimensional Lie algebra over a field `K` with `dim z + 2 = dim L`, the derived
ideal satisfies `dim c_1 ≤ 1`. -/
theorem finrank_lcs_one_le_one_of_finrank_center_add_two {K M : Type*} [Field K] [LieRing M]
    [LieAlgebra K M] [FiniteDimensional K M]
    (hdim : Module.finrank K (LieAlgebra.center K M) + 2 = Module.finrank K M) :
    Module.finrank K (lowerCentralSeries K M M 1) ≤ 1 := by
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LieAlgebra.center K M).toSubmodule
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LieAlgebra.center K M).toSubmodule W
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hdimW : Module.finrank K W = 2 := by
    change Module.finrank K (LieAlgebra.center K M).toSubmodule + 2 = Module.finrank K M at hdim
    omega
  have hc1_le : (lowerCentralSeries K M M 1).toSubmodule ≤ Submodule.lieBracketSpan W W := by
    rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    have hx : x ∈ (LieAlgebra.center K M).toSubmodule ⊔ W := by rw [hcompl.sup_eq_top]; trivial
    have hy : y ∈ (LieAlgebra.center K M).toSubmodule ⊔ W := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hz_r : ∀ u : M, ∀ z ∈ LieAlgebra.center K M, ⁅u, z⁆ = 0 := fun u z hz ↦
      (LieModule.mem_maxTrivSubmodule K M M z).mp hz u
    have hz_l : ∀ z ∈ LieAlgebra.center K M, ∀ u : M, ⁅z, u⁆ = 0 := fun z hz u ↦ by
      rw [← lie_skew, hz_r u z hz, neg_zero]
    rw [add_lie, lie_add, lie_add, hz_l x₁ hx₁ y₁, hz_l x₁ hx₁ y₂, hz_r x₂ y₁ hy₁,
      zero_add, zero_add, zero_add]
    exact Submodule.lie_mem_lieBracketSpan hx₂ hy₂
  exact (Submodule.finrank_mono hc1_le).trans
    (finrank_lieBracketSpan_le_one_of_finrank_eq_two hdimW)

/-- Every 6-dimensional step-2 nilpotent real Lie algebra with a complex structure `J` and
`dim c_1 = 2` admits a `J`-invariant step-2 stratification. -/
theorem admitsJInvariantStratification_of_finrank_six_step_two [FiniteDimensional ℝ L]
    (hdimL : Module.finrank ℝ L = 6) (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hdimc1 : Module.finrank ℝ (lowerCentralSeries ℝ L L 1) = 2) :
    AdmitsJInvariantStratification J 2 := by
  have hnil : IsNilpotentComplex hJ := isNilpotentComplex_of_step_two hk hJ
  have hnonab : ¬ IsLieAbelian L := by
    intro hab
    have hc1_bot : lowerCentralSeries ℝ L L 1 = ⊥ := by
      rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.bot_toSubmodule,
        lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot]
      exact hab.trivial x y
    exact ((isNilpotentOfStep_iff ℝ L 2).mp hk).2.2 hc1_bot
  have hbounds := finrank_center_bounds_of_isNilpotentComplex hnonab hJ hnil
  have hz_ne4 : Module.finrank ℝ (LieAlgebra.center ℝ L) ≠ 4 := by
    intro hz4
    have hle1 := finrank_lcs_one_le_one_of_finrank_center_add_two (K := ℝ) (M := L) (by omega)
    omega
  have hz_le3 : Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ 3 := by omega
  obtain ⟨𝒱, _, h𝒱⟩ := admitsStratification_of_isNilpotentOfStep_two hk
  have hdim2 : Module.finrank ℝ (𝒱 2) = 2 := by
    rw [stratum_two_eq_lcs_one h𝒱]
    exact hdimc1
  exact admitsJInvariantStratification_of_finrank_two_of_finrank_center h𝒱 hdim2 hJ
    (Or.inl ⟨hbounds.1, hz_le3⟩)

end StepTwoDimensions

end Papers.arxiv_2202_02111
