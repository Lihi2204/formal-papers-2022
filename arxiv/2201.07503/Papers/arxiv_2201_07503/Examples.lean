module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alberto Ravagnani,
   Emina Soljanin, "Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery",
   arXiv:2201.07503 (v2), https://arxiv.org/abs/2201.07503. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07503.SecondDualBound

/-!
# Worked Examples (`[4, 2]_3` MDS and `[8, 4]_2` Reed-Muller) from `arXiv:2201.07503v2`

This module formalizes and verifies the `[4, 2]_3` MDS example (including the pentagon service rate
region depicted in Figure 1, `MDSregionBounds.pdf`) and the `[8, 4]_2` first-order Reed-Muller
example from Section II and Subsection IV-B of Alfarano, Ravagnani, and Soljanin
(`arXiv:2201.07503v2`). See `Papers.arxiv_2201_07503.FiniteFieldExamples` for the `[5, 3]_8`
and `[5, 3]_7` worked examples.

## Main declarations

- `Papers.arxiv_2201_07503.mdsEx42Matrix`,
  `Papers.arxiv_2201_07503.mdsEx42Matrix_allRecovery_zero`,
  `Papers.arxiv_2201_07503.mdsEx42Matrix_allRecovery_one`,
  `Papers.arxiv_2201_07503.mdsEx42Matrix_bound_sharp`: Examples `ex:MDScode` and `ex:cont`
  (with Figure 1) for the systematic `[4, 2]_3` MDS code, computing `R_i^{all}` and proving exact
  sharpness of the Corollary `cor:MDSregion` outer bound.
- `Papers.arxiv_2201_07503.reedMullerExMatrix`,
  `Papers.arxiv_2201_07503.reedMullerEx_params`,
  `Papers.arxiv_2201_07503.reedMullerEx_not_sharp`: Example `ex:reed_muller` for the
  non-systematic `[8, 4]_2` first-order Reed-Muller generator matrix, computing
  `(δ_i^1, ω_i, δ_i^2)` and exhibiting a rate tuple satisfying the Second Dual Distance Bound at
  `λ_2 = λ_3 = 0` outside the service rate region.
-/

@[expose] public section

open scoped Matrix
open TauCeti (hammingNorm_eq_ncard_support)

namespace Papers.arxiv_2201_07503

section MDSExample42

/-- The `[4, 2]_3` systematic MDS generator matrix from Examples `ex:MDScode` and `ex:cont`:
`G = [[1, 0, 1, 1], [0, 1, 2, 1]]` over `F_3`. -/
def mdsEx42Matrix : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 1
    | 0, 3 => 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 2
    | 1, 3 => 1

/-- `mdsEx42Matrix` is systematic (`G = (I_2 | P)`). -/
theorem mdsEx42Matrix_isSystematic : IsSystematic (by decide : 2 ≤ 4) mdsEx42Matrix := by
  intro i
  ext r
  fin_cases i <;> fin_cases r <;> decide

/-- `mdsEx42Matrix` has full row rank `2`. -/
theorem mdsEx42Matrix_rank : mdsEx42Matrix.rank = Fintype.card (Fin 2) := by
  simpa using mdsEx42Matrix_isSystematic.rank_eq

/-- Every pair of columns of `mdsEx42Matrix` is linearly independent, so it generates an MDS
code. -/
theorem mdsEx42Matrix_isMDS : TauCeti.IsMDS mdsEx42Matrix.generatedBy := by
  classical
  have hfinrank : Module.finrank (ZMod 3) mdsEx42Matrix.generatedBy = 2 := by
    rw [Matrix.finrank_generatedBy, mdsEx42Matrix_isSystematic.rank_eq]
  have hbot : mdsEx42Matrix.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfinrank
    omega
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hbot (Matrix.isGeneratorMatrix_generatedBy _) mdsEx42Matrix_isSystematic.linearIndependent_row]
  intro s hs
  rw [hfinrank] at hs
  have hcard : s.toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hs
  have hcol : ∀ (a b : Fin 4), a ≠ b → ∀ (c d : ZMod 3),
      c • mdsEx42Matrix.col a + d • mdsEx42Matrix.col b = 0 → c = 0 ∧ d = 0 := by
    decide
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hset⟩
  have hs_eq : s = ({a, b} : Set (Fin 4)) := by
    have hcoe : ((s.toFinset : Set (Fin 4))) = (({a, b} : Finset (Fin 4)) : Set (Fin 4)) :=
      congrArg (fun t : Finset (Fin 4) ↦ (t : Set (Fin 4))) hset
    simpa using hcoe
  rw [hs_eq, linearIndepOn_iff]
  intro l hl hsum
  simp only [Finsupp.mem_supported] at hl
  have hsum2 :
      l a • mdsEx42Matrix.col a + l b • mdsEx42Matrix.col b = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    have hsub : l.support ⊆ ({a, b} : Finset (Fin 4)) := by
      intro x hx
      have hx' := hl hx
      simpa using hx'
    rw [Finset.sum_subset hsub (fun x _ hx_not ↦ by
      simp [Finsupp.notMem_support_iff.mp hx_not]), Finset.sum_pair hab] at hsum
    exact hsum
  obtain ⟨hla, hlb⟩ := hcol a b hab (l a) (l b) hsum2
  ext x
  by_cases hx : x ∈ ({a, b} : Set (Fin 4))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · have hx_not : x ∉ l.support := fun hmem ↦ hx (hl hmem)
    exact Finsupp.notMem_support_iff.mp hx_not

/-- Helper characterization of recovery sets for `mdsEx42Matrix`: `R` recovers symbol `0` iff
`0 ∈ R` or `2 ≤ R.card`. -/
theorem mdsEx42Matrix_isRecoverySet_zero_iff (R : Finset (Fin 4)) :
    TauCeti.IsRecoverySet mdsEx42Matrix 0 R ↔ (0 ∈ R ∨ 2 ≤ R.card) := by
  rw [TauCeti.isRecoverySet_iff_exists_sum_smul]
  revert R; decide

/-- Helper characterization of recovery sets for `mdsEx42Matrix`: `R` recovers symbol `1` iff
`1 ∈ R` or `2 ≤ R.card`. -/
theorem mdsEx42Matrix_isRecoverySet_one_iff (R : Finset (Fin 4)) :
    TauCeti.IsRecoverySet mdsEx42Matrix 1 R ↔ (1 ∈ R ∨ 2 ≤ R.card) := by
  rw [TauCeti.isRecoverySet_iff_exists_sum_smul]
  revert R; decide

/-- Exact list of recovery sets `R_1^{all}` in Example `ex:MDScode` (0-indexed):
`{{0}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}` (plus supersets containing `0`). -/
theorem mdsEx42Matrix_allRecovery_zero :
    allRecoverySetFinset mdsEx42Matrix 0 =
      ({{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3},
        {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
  ext R
  rw [mem_allRecoverySetFinset_iff, mdsEx42Matrix_isRecoverySet_zero_iff]
  revert R; decide

/-- Exact list of recovery sets `R_2^{all}` in Example `ex:MDScode` (0-indexed). -/
theorem mdsEx42Matrix_allRecovery_one :
    allRecoverySetFinset mdsEx42Matrix 1 =
      ({{1}, {0, 1}, {1, 2}, {1, 3}, {0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 1, 2, 3},
        {0, 2}, {0, 3}, {2, 3}, {0, 2, 3}} : Finset (Finset (Fin 4))) := by
  ext R
  rw [mem_allRecoverySetFinset_iff, mdsEx42Matrix_isRecoverySet_one_iff]
  revert R; decide

/-- Minimal recovery sets `R_1^{min}` for symbol `0` in Example `ex:MDScode`. -/
theorem mdsEx42Matrix_minRecovery_zero :
    minRecoverySetFinset mdsEx42Matrix 0 =
      ({{0}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by
  ext R
  rw [mem_minRecoverySetFinset_iff, TauCeti.isMinimalRecoverySet_def]
  simp only [mdsEx42Matrix_isRecoverySet_zero_iff]
  revert R; decide

/-- Minimal recovery sets `R_2^{min}` for symbol `1` in Example `ex:MDScode`. -/
theorem mdsEx42Matrix_minRecovery_one :
    minRecoverySetFinset mdsEx42Matrix 1 =
      ({{1}, {0, 2}, {0, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by
  ext R
  rw [mem_minRecoverySetFinset_iff, TauCeti.isMinimalRecoverySet_def]
  simp only [mdsEx42Matrix_isRecoverySet_one_iff]
  revert R; decide

/-- For any `(λ_1, λ_2) : Fin 2 → ℝ`, the Corollary `cor:MDSregion` outer bound on `mdsEx42Matrix`
holds iff `(λ_1, λ_2)` satisfies the three bounding lines depicted in Figure 1
(`MDSregionBounds.pdf`): `λ_1 + 2λ_2 ≤ 5`, `λ_1 + λ_2 ≤ 3`, and `2λ_1 + λ_2 ≤ 5`. -/
theorem mdsEx42Matrix_cor_mds_iff (lam : Fin 2 → ℝ) :
    ((min (lam 0) 1 + 2 * max 0 (lam 0 - 1)) +
      (min (lam 1) 1 + 2 * max 0 (lam 1 - 1)) ≤ 4) ↔
      (lam 0 + 2 * lam 1 ≤ 5 ∧ lam 0 + lam 1 ≤ 3 ∧ 2 * lam 0 + lam 1 ≤ 5) := by
  rcases le_total (lam 0) 1 with hx | hx <;> rcases le_total (lam 1) 1 with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, max_eq_left (sub_nonpos.mpr hx),
      max_eq_left (sub_nonpos.mpr hy)]
    constructor
    · intro _; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨_, _, _⟩; linarith
  · rw [min_eq_left hx, min_eq_right hy, max_eq_left (sub_nonpos.mpr hx),
      max_eq_right (sub_nonneg.mpr hy)]
    constructor
    · intro h; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hA, _, _⟩; linarith
  · rw [min_eq_right hx, min_eq_left hy, max_eq_right (sub_nonneg.mpr hx),
      max_eq_left (sub_nonpos.mpr hy)]
    constructor
    · intro h; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨_, _, hC⟩; linarith
  · rw [min_eq_right hx, min_eq_right hy, max_eq_right (sub_nonneg.mpr hx),
      max_eq_right (sub_nonneg.mpr hy)]
    constructor
    · intro h; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨_, hB, _⟩; linarith

/-- **Sharpness of Corollary `cor:MDSregion` in Example `ex:cont` (Figure 1).**
Every point `(λ_1, λ_2) ≥ 0` in the pentagon bounded by `λ_1 + 2λ_2 ≤ 5`, `λ_1 + λ_2 ≤ 3`, and
`2λ_1 + λ_2 ≤ 5` is achievable in `Λ(R^{all}, 1)` for the `[4, 2]_3` MDS code. -/
theorem mdsEx42Matrix_bound_sharp {lam : Fin 2 → ℝ} (h0 : 0 ≤ lam 0) (h1 : 0 ≤ lam 1)
    (hA : lam 0 + 2 * lam 1 ≤ 5) (hB : lam 0 + lam 1 ≤ 3) (hC : 2 * lam 0 + lam 1 ≤ 5) :
    lam ∈ serviceRateRegionOfSystem (allRecoverySystem mdsEx42Matrix mdsEx42Matrix_rank) 1 := by
  classical
  rw [← serviceRateRegionOfSystem_minRecoverySystem_eq_all]
  let Rmin := minRecoverySystem mdsEx42Matrix mdsEx42Matrix_rank
  let a0 : ℝ := min (lam 0) 1
  let r0 : ℝ := lam 0 - a0
  let b1 : ℝ := min (lam 1) 1
  let r1 : ℝ := lam 1 - b1
  let u0 : ℝ := min r0 (1 - b1)
  let w0 : ℝ := r0 - u0
  let u1 : ℝ := min r1 (1 - a0)
  let w1 : ℝ := r1 - u1
  have ha0_nonneg : 0 ≤ a0 := le_min h0 zero_le_one
  have hb1_nonneg : 0 ≤ b1 := le_min h1 zero_le_one
  have ha0_le1 : a0 ≤ 1 := min_le_right _ _
  have hb1_le1 : b1 ≤ 1 := min_le_right _ _
  have hr0_nonneg : 0 ≤ r0 := sub_nonneg.mpr (min_le_left _ _)
  have hr1_nonneg : 0 ≤ r1 := sub_nonneg.mpr (min_le_left _ _)
  have hu0_nonneg : 0 ≤ u0 := le_min hr0_nonneg (sub_nonneg.mpr hb1_le1)
  have hu1_nonneg : 0 ≤ u1 := le_min hr1_nonneg (sub_nonneg.mpr ha0_le1)
  have hw0_nonneg : 0 ≤ w0 := sub_nonneg.mpr (min_le_left _ _)
  have hw1_nonneg : 0 ≤ w1 := sub_nonneg.mpr (min_le_left _ _)
  let f0 : Finset (Fin 4) → ℝ := fun S ↦
    if S = {0} then a0
    else if S = {1, 2} then u0 / 2
    else if S = {1, 3} then u0 / 2
    else if S = {2, 3} then w0
    else 0
  let f1 : Finset (Fin 4) → ℝ := fun S ↦
    if S = {1} then b1
    else if S = {0, 2} then u1 / 2
    else if S = {0, 3} then u1 / 2
    else if S = {2, 3} then w1
    else 0
  let rateFn : ∀ i : Fin 2, {S : Finset (Fin 4) // S ∈ Rmin.sets i} → ℝ := fun i S ↦
    match i with
    | 0 => f0 S.1
    | 1 => f1 S.1
  have hf0_vals : f0 {0} = a0 ∧ f0 {1, 2} = u0 / 2 ∧ f0 {1, 3} = u0 / 2 ∧ f0 {2, 3} = w0 := by
    have h1 : ({1, 2} : Finset (Fin 4)) ≠ {0} := by decide
    have h2 : ({1, 3} : Finset (Fin 4)) ≠ {0} := by decide
    have h3 : ({1, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide
    have h4 : ({2, 3} : Finset (Fin 4)) ≠ {0} := by decide
    have h5 : ({2, 3} : Finset (Fin 4)) ≠ {1, 2} := by decide
    have h6 : ({2, 3} : Finset (Fin 4)) ≠ {1, 3} := by decide
    dsimp only [f0]
    simp only [↓reduceIte, h1, h2, h3, h4, h5, h6, and_self]
  have hf1_vals : f1 {1} = b1 ∧ f1 {0, 2} = u1 / 2 ∧ f1 {0, 3} = u1 / 2 ∧ f1 {2, 3} = w1 := by
    have h1 : ({0, 2} : Finset (Fin 4)) ≠ {1} := by decide
    have h2 : ({0, 3} : Finset (Fin 4)) ≠ {1} := by decide
    have h3 : ({0, 3} : Finset (Fin 4)) ≠ {0, 2} := by decide
    have h4 : ({2, 3} : Finset (Fin 4)) ≠ {1} := by decide
    have h5 : ({2, 3} : Finset (Fin 4)) ≠ {0, 2} := by decide
    have h6 : ({2, 3} : Finset (Fin 4)) ≠ {0, 3} := by decide
    dsimp only [f1]
    simp only [↓reduceIte, h1, h2, h3, h4, h5, h6, and_self]
  have hsum0 :
      ∑ S : {S : Finset (Fin 4) // S ∈ Rmin.sets 0}, rateFn 0 S = lam 0 := by
    have hsets0 : Rmin.sets 0 = ({{0}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) :=
      mdsEx42Matrix_minRecovery_zero
    have h1 : ∑ S ∈ Rmin.sets 0, f0 S = lam 0 := by
      rw [hsets0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf0_vals.1, hf0_vals.2.1, hf0_vals.2.2.1, hf0_vals.2.2.2]
      dsimp only [w0, r0]
      ring
    exact (Finset.sum_coe_sort (Rmin.sets 0) f0).trans h1
  have hsum1 :
      ∑ S : {S : Finset (Fin 4) // S ∈ Rmin.sets 1}, rateFn 1 S = lam 1 := by
    have hsets1 : Rmin.sets 1 = ({{1}, {0, 2}, {0, 3}, {2, 3}} : Finset (Finset (Fin 4))) :=
      mdsEx42Matrix_minRecovery_one
    have h1 : ∑ S ∈ Rmin.sets 1, f1 S = lam 1 := by
      rw [hsets1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf1_vals.1, hf1_vals.2.1, hf1_vals.2.2.1, hf1_vals.2.2.2]
      dsimp only [w1, r1]
      ring
    exact (Finset.sum_coe_sort (Rmin.sets 1) f1).trans h1
  have hshared_le : (r0 - u0 / 2) + (r1 - u1 / 2) ≤ 1 := by
    rcases le_total (lam 0) 1 with hx | hx <;> rcases le_total (lam 1) 1 with hy | hy
    · have hr0_zero : r0 = 0 := by simp [r0, a0, min_eq_left hx]
      have hr1_zero : r1 = 0 := by simp [r1, b1, min_eq_left hy]
      have hu0_zero : u0 = 0 := by simp [u0, hr0_zero, sub_nonneg.mpr hb1_le1]
      have hu1_zero : u1 = 0 := by simp [u1, hr1_zero, sub_nonneg.mpr ha0_le1]
      linarith
    · have hr0_zero : r0 = 0 := by simp [r0, a0, min_eq_left hx]
      have hu0_zero : u0 = 0 := by simp [u0, hr0_zero, sub_nonneg.mpr hb1_le1]
      have ha0_eq : a0 = lam 0 := min_eq_left hx
      have hb1_eq : b1 = 1 := min_eq_right hy
      have hu1_ge : 1 - lam 0 ≤ u1 ∨ r1 ≤ u1 := by
        rcases le_total r1 (1 - a0) with hle | hge
        · right; simp [u1, min_eq_left hle]
        · left; simp [u1, ha0_eq, min_eq_right hge]
      rcases hu1_ge with hle1 | hle2
      · linarith
      · linarith
    · have hr1_zero : r1 = 0 := by simp [r1, b1, min_eq_left hy]
      have hu1_zero : u1 = 0 := by simp [u1, hr1_zero, sub_nonneg.mpr ha0_le1]
      have ha0_eq : a0 = 1 := min_eq_right hx
      have hb1_eq : b1 = lam 1 := min_eq_left hy
      have hu0_ge : 1 - lam 1 ≤ u0 ∨ r0 ≤ u0 := by
        rcases le_total r0 (1 - b1) with hle | hge
        · right; simp [u0, min_eq_left hle]
        · left; simp [u0, hb1_eq, min_eq_right hge]
      rcases hu0_ge with hle1 | hle2
      · linarith
      · linarith
    · have ha0_eq : a0 = 1 := min_eq_right hx
      have hb1_eq : b1 = 1 := min_eq_right hy
      have hu0_zero : u0 = 0 := by simp [u0, hb1_eq, min_eq_right hr0_nonneg]
      have hu1_zero : u1 = 0 := by simp [u1, ha0_eq, min_eq_right hr1_nonneg]
      linarith
  refine ⟨⟨rateFn, fun i S ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · fin_cases i <;> dsimp only [rateFn, f0, f1] <;> split_ifs <;> linarith
  · have hsets0 : Rmin.sets 0 = ({{0}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) :=
      mdsEx42Matrix_minRecovery_zero
    have hsets1 : Rmin.sets 1 = ({{1}, {0, 2}, {0, 3}, {2, 3}} : Finset (Finset (Fin 4))) :=
      mdsEx42Matrix_minRecovery_one
    have hcap_expand :
        (∑ i : Fin 2, ∑ S : {S : Finset (Fin 4) // S ∈ Rmin.sets i},
          @ite ℝ (j ∈ S.1) (Classical.dec (j ∈ S.1)) (rateFn i S) 0) =
          (∑ S ∈ Rmin.sets 0, if j ∈ S then f0 S else 0) +
            (∑ S ∈ Rmin.sets 1, if j ∈ S then f1 S else 0) := by
      rw [Fin.sum_univ_two]
      refine congrArg₂ (· + ·) ?_ ?_
      · convert Finset.sum_coe_sort (Rmin.sets 0) (fun S ↦ if j ∈ S then f0 S else 0) using 2
        split_ifs <;> rfl
      · convert Finset.sum_coe_sort (Rmin.sets 1) (fun S ↦ if j ∈ S then f1 S else 0) using 2
        split_ifs <;> rfl
    refine le_trans (le_of_eq hcap_expand) ?_
    rw [hsets0, hsets1,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hf0_vals.1, hf0_vals.2.1, hf0_vals.2.2.1, hf0_vals.2.2.2,
      hf1_vals.1, hf1_vals.2.1, hf1_vals.2.2.1, hf1_vals.2.2.2]
    fin_cases j
    · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
        Fin.reduceEq, or_false, or_self, ↓reduceIte, add_zero, zero_add]
      have hu1_le : u1 ≤ 1 - a0 := min_le_right r1 (1 - a0)
      linarith
    · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
        Fin.reduceEq, or_false, or_self, ↓reduceIte, add_zero, zero_add]
      have hu0_le : u0 ≤ 1 - b1 := min_le_right r0 (1 - b1)
      linarith
    · have h22 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, h22, Fin.reduceEq,
        true_or, or_true, or_self, ↓reduceIte, zero_add]
      have : u0 / 2 + w0 + (u1 / 2 + w1) = (r0 - u0 / 2) + (r1 - u1 / 2) := by
        dsimp only [w0, w1]; ring
      linarith
    · have h33 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, h33, Fin.reduceEq,
        or_true, or_self, ↓reduceIte, zero_add]
      have : u0 / 2 + w0 + (u1 / 2 + w1) = (r0 - u0 / 2) + (r1 - u1 / 2) := by
        dsimp only [w0, w1]; ring
      linarith
  · ext i
    fin_cases i
    · exact hsum0
    · exact hsum1

end MDSExample42

section ParamHelpers

private def computableWeight {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι]
    (x : ι → F) : ℕ :=
  (Finset.univ.filter fun u ↦ x u ≠ 0).card

private lemma hammingNorm_eq_computableWeight {F ι : Type*} [Zero F] [DecidableEq F]
    [Fintype ι] (x : ι → F) :
    hammingNorm x = computableWeight x := by
  rw [hammingNorm_eq_ncard_support, computableWeight, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

private lemma finset_sInf_eq_min' (W : Finset ℕ) (hW : W.Nonempty) :
    sInf (W : Set ℕ) = W.min' hW :=
  le_antisymm
    (Nat.sInf_le (Finset.mem_coe.mpr (Finset.min'_mem W hW)))
    (le_csInf (Finset.coe_nonempty.mpr hW) fun _ hw ↦ Finset.min'_le W _ (Finset.mem_coe.mp hw))

private lemma deltaOneParam_eq_min' {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (W : Finset ℕ)
    (hW_eq : dualExtendedSupportWeights G i = W) (hW : W.Nonempty) :
    deltaOneParam G i = W.min' hW := by
  rw [deltaOneParam_def, hW_eq]
  exact finset_sInf_eq_min' W hW

private lemma deltaTwoParam_eq_min'_filter {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (W : Finset ℕ)
    (hW_eq : dualExtendedSupportWeights G i = W) (hW : W.Nonempty) :
    deltaTwoParam G i =
      let S := W.filter (fun w ↦ W.min' hW < w)
      if h : S.Nonempty then S.min' h else W.min' hW := by
  have hd1 : deltaOneParam G i = W.min' hW := deltaOneParam_eq_min' G i W hW_eq hW
  rw [deltaTwoParam_def, hW_eq, hd1]
  dsimp only
  split_ifs with h
  · exact finset_sInf_eq_min' _ h
  · rfl

end ParamHelpers

section ReedMullerExample

/-- The non-systematic `[8, 4]_2` first-order Reed-Muller generator matrix from Example
`ex:reed_muller` (`forarxiv.tex:669-674`). -/
def reedMullerExMatrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 => 1
    | 0, 4 | 0, 5 | 0, 6 | 0, 7 => 0
    | 1, 0 | 1, 2 | 1, 4 | 1, 6 => 1
    | 1, 1 | 1, 3 | 1, 5 | 1, 7 => 0
    | 2, 0 | 2, 1 | 2, 4 | 2, 5 => 1
    | 2, 2 | 2, 3 | 2, 6 | 2, 7 => 0
    | 3, _ => 1

/-- 5-coordinate parameterization of the dual code `C_i^⊥` of `G_i` for `reedMullerExMatrix`,
solving `G_i x = 0` for `(x_3, x_5, x_6, x_7)` in terms of `u = (x_0, x_1, x_2, x_4, x_8)`. -/
def rmDualParam (i : Fin 4) (u : Fin 5 → ZMod 2) : Fin 9 → ZMod 2 :=
  let x0 := u 0
  let x1 := u 1
  let x2 := u 2
  let x4 := u 3
  let x8 := u 4
  let x3 := x0 + x1 + x2 + (if i = 0 then x8 else 0)
  let x5 := x0 + x1 + x4 + (if i = 2 then x8 else 0)
  let x6 := x0 + x2 + x4 + (if i = 1 then x8 else 0)
  let x7 := x0 + x1 + x2 + x3 + x4 + x5 + x6 + (if i = 3 then x8 else 0)
  ![x0, x1, x2, x3, x4, x5, x6, x7, x8]

theorem mem_euclideanDual_rm_iff (i : Fin 4) (x : Fin 9 → ZMod 2) :
    x ∈ (extendedGenMatrix reedMullerExMatrix i).generatedBy.euclideanDual ↔
      ∃ u : Fin 5 → ZMod 2, rmDualParam i u = x := by
  constructor
  · intro hx
    rw [mem_euclideanDual_extendedGenMatrix_iff] at hx
    refine ⟨![x 0, x 1, x 2, x 4, x 8], ?_⟩
    have hr0 : x 0 + x 1 + x 2 + x 3 + (if i = 0 then x 8 else 0) = 0 := by
      have h := congrFun hx 0
      fin_cases i <;>
        simpa [reedMullerExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
          Pi.single_apply] using h
    have hr1 : x 0 + x 2 + x 4 + x 6 + (if i = 1 then x 8 else 0) = 0 := by
      have h := congrFun hx 1
      fin_cases i <;>
        simpa [reedMullerExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
          Pi.single_apply] using h
    have hr2 : x 0 + x 1 + x 4 + x 5 + (if i = 2 then x 8 else 0) = 0 := by
      have h := congrFun hx 2
      fin_cases i <;>
        simpa [reedMullerExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
          Pi.single_apply] using h
    have hr3 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 +
        (if i = 3 then x 8 else 0) = 0 := by
      have h := congrFun hx 3
      fin_cases i <;>
        simpa [reedMullerExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
          Pi.single_apply] using h
    have hzero : ∀ a : ZMod 2, a + a = 0 := by decide
    funext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · change x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0) = x 3
      calc x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0)
          = (x 3 + x 3) + (x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0)) := by
              rw [hzero (x 3), zero_add]
        _ = x 3 + (x 0 + x 1 + x 2 + x 3 + (if i = 0 then x 8 else 0)) := by ring
        _ = x 3 := by rw [hr0, add_zero]
    · rfl
    · change x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0) = x 5
      calc x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0)
          = (x 5 + x 5) + (x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0)) := by
              rw [hzero (x 5), zero_add]
        _ = x 5 + (x 0 + x 1 + x 4 + x 5 + (if i = 2 then x 8 else 0)) := by ring
        _ = x 5 := by rw [hr2, add_zero]
    · change x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0) = x 6
      calc x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0)
          = (x 6 + x 6) + (x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0)) := by
              rw [hzero (x 6), zero_add]
        _ = x 6 + (x 0 + x 2 + x 4 + x 6 + (if i = 1 then x 8 else 0)) := by ring
        _ = x 6 := by rw [hr1, add_zero]
    · change x 0 + x 1 + x 2 + (x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0)) + x 4 +
          (x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0)) +
          (x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0)) +
          (if i = 3 then x 8 else 0) = x 7
      have h3 : x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0) = x 3 := by
        calc x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0)
            = (x 3 + x 3) + (x 0 + x 1 + x 2 + (if i = 0 then x 8 else 0)) := by
                rw [hzero (x 3), zero_add]
          _ = x 3 + (x 0 + x 1 + x 2 + x 3 + (if i = 0 then x 8 else 0)) := by ring
          _ = x 3 := by rw [hr0, add_zero]
      have h5 : x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0) = x 5 := by
        calc x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0)
            = (x 5 + x 5) + (x 0 + x 1 + x 4 + (if i = 2 then x 8 else 0)) := by
                rw [hzero (x 5), zero_add]
          _ = x 5 + (x 0 + x 1 + x 4 + x 5 + (if i = 2 then x 8 else 0)) := by ring
          _ = x 5 := by rw [hr2, add_zero]
      have h6 : x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0) = x 6 := by
        calc x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0)
            = (x 6 + x 6) + (x 0 + x 2 + x 4 + (if i = 1 then x 8 else 0)) := by
                rw [hzero (x 6), zero_add]
          _ = x 6 + (x 0 + x 2 + x 4 + x 6 + (if i = 1 then x 8 else 0)) := by ring
          _ = x 6 := by rw [hr1, add_zero]
      rw [h3, h5, h6]
      calc x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + (if i = 3 then x 8 else 0)
          = (x 7 + x 7) +
              (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + (if i = 3 then x 8 else 0)) := by
              rw [hzero (x 7), zero_add]
        _ = x 7 + (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 +
              (if i = 3 then x 8 else 0)) := by ring
        _ = x 7 := by rw [hr3, add_zero]
    · rfl
  · rintro ⟨u, rfl⟩
    rw [mem_euclideanDual_extendedGenMatrix_iff]
    revert i u; decide

private def rmWeightSet (i : Fin 4) : Finset ℕ :=
  (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦ (rmDualParam i u) (Fin.last 8) ≠ 0).image
    (fun u ↦ computableWeight (rmDualParam i u))

private theorem rm_dualWeights_eq (i : Fin 4) :
    dualExtendedSupportWeights reedMullerExMatrix i = rmWeightSet i := by
  ext w
  rw [mem_dualExtendedSupportWeights_iff, rmWeightSet, Finset.mem_image]
  constructor
  · rintro ⟨x, hx_dual, hx_last, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_euclideanDual_rm_iff i x).mp hx_dual
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx_last⟩,
      hammingNorm_eq_computableWeight _⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨rmDualParam i u, (mem_euclideanDual_rm_iff i _).mpr ⟨u, rfl⟩,
      (Finset.mem_filter.mp hu).2, hammingNorm_eq_computableWeight _⟩

/-- Parameter values in Example `ex:reed_muller`:
`δ_1^1 = δ_2^1 = δ_3^1 = 3`, `ω_1 = ω_2 = ω_3 = 4`, `δ_1^2 = δ_2^2 = δ_3^2 = 5`,
and `δ_4^1 = 2`, `ω_4 = 1`, `δ_4^2 = 4`. -/
theorem reedMullerEx_params :
    (deltaOneParam reedMullerExMatrix 0 = 3 ∧ omegaParam reedMullerExMatrix 0 = 4 ∧
      deltaTwoParam reedMullerExMatrix 0 = 5) ∧
    (deltaOneParam reedMullerExMatrix 1 = 3 ∧ omegaParam reedMullerExMatrix 1 = 4 ∧
      deltaTwoParam reedMullerExMatrix 1 = 5) ∧
    (deltaOneParam reedMullerExMatrix 2 = 3 ∧ omegaParam reedMullerExMatrix 2 = 4 ∧
      deltaTwoParam reedMullerExMatrix 2 = 5) ∧
    (deltaOneParam reedMullerExMatrix 3 = 2 ∧ omegaParam reedMullerExMatrix 3 = 1 ∧
      deltaTwoParam reedMullerExMatrix 3 = 4) := by
  classical
  have hW_ne : ∀ i : Fin 4, (rmWeightSet i).Nonempty := by
    intro i; fin_cases i <;> decide
  have hd1 : ∀ i : Fin 4, deltaOneParam reedMullerExMatrix i = (rmWeightSet i).min' (hW_ne i) :=
    fun i ↦ deltaOneParam_eq_min' reedMullerExMatrix i (rmWeightSet i)
      (rm_dualWeights_eq i) (hW_ne i)
  have hd2 : ∀ i : Fin 4,
      deltaTwoParam reedMullerExMatrix i =
        let S := (rmWeightSet i).filter (fun w ↦ (rmWeightSet i).min' (hW_ne i) < w)
        if h : S.Nonempty then S.min' h else (rmWeightSet i).min' (hW_ne i) :=
    fun i ↦ deltaTwoParam_eq_min'_filter reedMullerExMatrix i (rmWeightSet i)
      (rm_dualWeights_eq i) (hW_ne i)
  have hom : ∀ i : Fin 4,
      omegaParam reedMullerExMatrix i =
        (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦
          (rmDualParam i u) (Fin.last 8) ≠ 0 ∧
            computableWeight (rmDualParam i u) = deltaOneParam reedMullerExMatrix i).card := by
    intro i
    rw [omegaParam_def]
    dsimp only
    have hcard :
        (Finset.univ.filter fun x : Fin 9 → ZMod 2 ↦
          x ∈ (extendedGenMatrix reedMullerExMatrix i).generatedBy.euclideanDual ∧
            x (Fin.last 8) ≠ 0 ∧
            hammingNorm x = deltaOneParam reedMullerExMatrix i).card =
          (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦
            (rmDualParam i u) (Fin.last 8) ≠ 0 ∧
              computableWeight (rmDualParam i u) = deltaOneParam reedMullerExMatrix i).card := by
      refine Finset.card_bij (fun (x : Fin 9 → ZMod 2) _ ↦ ![x 0, x 1, x 2, x 4, x 8])
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun u hu ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨u, hu_eq⟩ := (mem_euclideanDual_rm_iff i x).mp hx.1
        have hu_id : ![x 0, x 1, x 2, x 4, x 8] = u := by
          subst hu_eq
          funext m; fin_cases m <;> rfl
        rw [hu_id, hu_eq]
        exact ⟨hx.2.1, (hammingNorm_eq_computableWeight _).symm.trans hx.2.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        obtain ⟨u₁, rfl⟩ := (mem_euclideanDual_rm_iff i x₁).mp hx₁.1
        obtain ⟨u₂, rfl⟩ := (mem_euclideanDual_rm_iff i x₂).mp hx₂.1
        have hu_eq : u₁ = u₂ := by
          funext m; fin_cases m
          · exact congrFun h 0
          · exact congrFun h 1
          · exact congrFun h 2
          · exact congrFun h 3
          · exact congrFun h 4
        rw [hu_eq]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨rmDualParam i u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_euclideanDual_rm_iff i _).mpr ⟨u, rfl⟩, hu.1,
          (hammingNorm_eq_computableWeight _).trans hu.2⟩, ?_⟩
        funext m; fin_cases m <;> rfl
    have hdiv :
        (Finset.univ.filter fun x : Fin 9 → ZMod 2 ↦
          x ∈ (extendedGenMatrix reedMullerExMatrix i).generatedBy.euclideanDual ∧
            x (Fin.last 8) ≠ 0 ∧
            hammingNorm x = deltaOneParam reedMullerExMatrix i).card /
          (Fintype.card (ZMod 2) - 1) =
        (Finset.univ.filter fun u : Fin 5 → ZMod 2 ↦
          (rmDualParam i u) (Fin.last 8) ≠ 0 ∧
            computableWeight (rmDualParam i u) = deltaOneParam reedMullerExMatrix i).card := by
      rw [hcard, ZMod.card]
      norm_num
    convert hdiv using 3; ext x;
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hd1 0]; clear hd1 hd2 hom; decide +revert
  · rw [hom 0, hd1 0]; clear hd1 hd2 hom; decide +revert
  · rw [hd2 0]; clear hd1 hd2 hom; decide +revert
  · rw [hd1 1]; clear hd1 hd2 hom; decide +revert
  · rw [hom 1, hd1 1]; clear hd1 hd2 hom; decide +revert
  · rw [hd2 1]; clear hd1 hd2 hom; decide +revert
  · rw [hd1 2]; clear hd1 hd2 hom; decide +revert
  · rw [hom 2, hd1 2]; clear hd1 hd2 hom; decide +revert
  · rw [hd2 2]; clear hd1 hd2 hom; decide +revert
  · rw [hd1 3]; clear hd1 hd2 hom; decide +revert
  · rw [hom 3, hd1 3]; clear hd1 hd2 hom; decide +revert
  · rw [hd2 3]; clear hd1 hd2 hom; decide +revert

/-- Equation `(eq:reedMuller_our_bound)` in Example `ex:reed_muller`. -/
theorem reedMullerEx_second_bound {R : RecoverySystem reedMullerExMatrix} {lam : Fin 4 → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    4 * lam 0 + 4 * lam 1 + 4 * lam 2 -
      8 * min (lam 0) 1 - 8 * min (lam 1) 1 - 8 * min (lam 2) 1 +
      3 * lam 3 - 2 * min (lam 3) 1 ≤ 8 := by
  have hb := second_dual_distance_bound hlam
  obtain ⟨⟨hd01, ho0, hd02⟩, ⟨hd11, ho1, hd12⟩, ⟨hd21, ho2, hd22⟩, ⟨hd31, ho3, hd32⟩⟩ :=
    reedMullerEx_params
  rw [Fin.sum_univ_four] at hb
  simp only [hd01, ho0, hd02, hd11, ho1, hd12, hd21, ho2, hd22, hd31, ho3, hd32] at hb
  norm_num at hb ⊢
  linarith

/-- Non-sharpness of the Second Dual Distance Bound in Example `ex:reed_muller` on the slice
`λ_2 = λ_3 = 0`: the tuple `(7/2, 0, 0, 4/3)` satisfies `λ_2 = λ_3 = 0` and Equation
`(eq:reedMuller_our_bound)`, yet lies outside `Λ(R, 1)` for every recovery `G`-system `R`. -/
theorem reedMullerEx_not_sharp :
    let lam : Fin 4 → ℝ := ![7 / 2, 0, 0, 4 / 3]
    lam 1 = 0 ∧ lam 2 = 0 ∧
      (4 * lam 0 + 4 * lam 1 + 4 * lam 2 -
        8 * min (lam 0) 1 - 8 * min (lam 1) 1 - 8 * min (lam 2) 1 +
        3 * lam 3 - 2 * min (lam 3) 1 ≤ 8) ∧
      ∀ R : RecoverySystem reedMullerExMatrix, lam ∉ serviceRateRegionOfSystem R 1 := by
  have hl0 : (![7 / 2, 0, 0, 4 / 3] : Fin 4 → ℝ) 0 = 7 / 2 := rfl
  have hl1 : (![7 / 2, 0, 0, 4 / 3] : Fin 4 → ℝ) 1 = 0 := rfl
  have hl2 : (![7 / 2, 0, 0, 4 / 3] : Fin 4 → ℝ) 2 = 0 := rfl
  have hl3 : (![7 / 2, 0, 0, 4 / 3] : Fin 4 → ℝ) 3 = 4 / 3 := rfl
  dsimp only
  rw [hl0, hl1, hl2, hl3]
  refine ⟨rfl, rfl, ?_, fun R hlam ↦ ?_⟩
  · rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 7 / 2),
      min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      min_eq_right (by norm_num : (1 : ℝ) ≤ 4 / 3)]
    norm_num
  · obtain ⟨⟨hd01, _, _⟩, _, _, ⟨hd31, _, _⟩⟩ := reedMullerEx_params
    obtain ⟨alloc, halloc⟩ := hlam
    have htcb := total_capacity_bound alloc
    rw [Fin.sum_univ_four] at htcb
    simp only [Fintype.card_fin, Nat.cast_ofNat] at htcb
    have h0 : 2 * alloc.demand 0 ≤
        ∑ S : {S : Finset (Fin 8) // S ∈ R.sets 0}, (S.1.card : ℝ) * alloc.rate 0 S := by
      rw [FeasibleAllocation.demand_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hcard : 2 ≤ S.1.card := by
        have h1 := deltaOneParam_sub_one_le_card_of_isRecoverySet (R.isRecoverySet 0 S.1 S.2)
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (alloc.nonneg 0 S)
    have h1 : 0 ≤
        ∑ S : {S : Finset (Fin 8) // S ∈ R.sets 1}, (S.1.card : ℝ) * alloc.rate 1 S :=
      Finset.sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _) (alloc.nonneg 1 S)
    have h2 : 0 ≤
        ∑ S : {S : Finset (Fin 8) // S ∈ R.sets 2}, (S.1.card : ℝ) * alloc.rate 2 S :=
      Finset.sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _) (alloc.nonneg 2 S)
    have h3 : 1 * alloc.demand 3 ≤
        ∑ S : {S : Finset (Fin 8) // S ∈ R.sets 3}, (S.1.card : ℝ) * alloc.rate 3 S := by
      rw [FeasibleAllocation.demand_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hcard : 1 ≤ S.1.card := by
        have h1 := deltaOneParam_sub_one_le_card_of_isRecoverySet (R.isRecoverySet 3 S.1 S.2)
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (alloc.nonneg 3 S)
    have hd0 : alloc.demand 0 = 7 / 2 := congrFun halloc 0
    have hd3 : alloc.demand 3 = 4 / 3 := congrFun halloc 3
    linarith

end ReedMullerExample

end Papers.arxiv_2201_07503
