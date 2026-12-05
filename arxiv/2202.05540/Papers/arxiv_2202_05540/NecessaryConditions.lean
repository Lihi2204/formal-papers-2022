module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Waaij, "Necessary and sufficient
   conditions for identifiability in the admixture model", arXiv:2202.05540 (v1),
   https://arxiv.org/abs/2202.05540. Original paper copyright (c) 2022 Jan van Waaij, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05540.Defs

import Papers.arxiv_2202_05540.Cones
import Papers.arxiv_2202_05540.ConvexSets

/-!
# Necessary and Sufficient Geometric Characterizations of Model Identifiability

This module formalizes Section 3.1 (`\subsection{Discussion of necessary conditions}` in
`\section{Necessary conditions}`, `\label{sec:discussion}`) of Jan van Waaij, *Necessary and
sufficient conditions for identifiability in the admixture model* (`arXiv:2202.05540v1`).

While equality of column convex hulls `co(F¹) = co(F²)` and of row cones `cone(Q¹) = cone(Q²)` are
necessary invariants for observational equivalence `F¹ * Q¹ = F² * Q²` in any identifiable model
(`Papers.arxiv_2202_05540.matrixColConvexHull_eq_and_matrixRowCone_eq_of_isIdentifiableModel` in
`Defs.lean`), combining either geometric invariant with the corresponding affine or linear
independence condition yields an unconditional sufficient criterion for identifiability on any
valid admixture model `𝓜 ⊆ validAdmixturePairs M N`. Conversely, when `𝓜` satisfies a strict
population-count bound (`K < N` or `K < M`) and is closed under pairing with all anchor matrices on
the complementary factor (`{F} × 𝓠_K^{an} ⊆ 𝓜` or `𝓕_K^{an} × {Q} ⊆ 𝓜`), these conditions are
both necessary and sufficient for identifiability.

We also instantiate both characterizations on non-empty multi-population (`K = 2`) regimes of the
anchor models `anchorQModel M N` (`1 ≤ M` and `M + 2 ≤ N`) and `anchorFModel M N` (`2 ≤ N` and
`N + 1 ≤ M`), verifying that all hypotheses of both theorems are jointly satisfied on genuine
admixed models.

## Main declarations

* `Papers.arxiv_2202_05540.isIdentifiableModel_of_matrixColConvexHull_eq_and_indepFreqMatrices`:
  sufficiency of column-convex-hull preservation and affine column independence (`𝓕_K^{in}`) for
  model identifiability on any `𝓜 ⊆ validAdmixturePairs M N`.
* `Papers.arxiv_2202_05540.mem_indepFreqMatrices_of_isIdentifiableModel_of_anchorAdmixture_closed`:
  necessity of `F ∈ indepFreqMatrices M K` in any identifiable model satisfying `K < N` and closure
  under `anchorAdmixtureMatrices K N`.
* `Papers.arxiv_2202_05540.isIdentifiableModel_iff_matrixColConvexHull_eq_and_indepFreqMatrices`,
  `isIdentifiableModel_iff_matrixColConvexHull_eq_and_col_sub_linearIndependent`:
  necessary and sufficient convex-hull characterization of identifiability under `K < N` and
  anchor-`Q` closure, stated both via `indepFreqMatrices` and directly via linear independence of
  column differences `F_{*1} - F_{*K}, …, F_{*,K-1} - F_{*K}`.
* `Papers.arxiv_2202_05540.isIdentifiableModel_of_matrixRowCone_eq_and_row_linearIndependent`:
  sufficiency of row-cone preservation and row linear independence for model identifiability on any
  `𝓜 ⊆ validAdmixturePairs M N`.
* `Papers.arxiv_2202_05540.row_linearIndependent_of_isIdentifiableModel_of_anchorFreq_closed`:
  necessity of row linear independence of `Q` in any identifiable model satisfying `K < M` and
  closure under `anchorFreqMatrices M K`.
* `Papers.arxiv_2202_05540.isIdentifiableModel_iff_matrixRowCone_eq_and_row_linearIndependent`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_iff_matrixRowCone_eq_and_indepAdmixtureMatrices`:
  necessary and sufficient row-cone characterization of identifiability under `K < M` and
  anchor-`F` closure, stated both via `LinearIndependent ℝ p.2.2.row` and via
  `indepAdmixtureMatrices`.
* `Papers.arxiv_2202_05540.anchorQModel_lt_and_anchorAdmixture_closed_and_exists_two`,
  `Papers.arxiv_2202_05540.anchorFModel_lt_and_anchorFreq_closed_and_exists_two`:
  joint intended-domain non-vacuity and identifiability of `anchorQModel M N` (for `1 ≤ M`,
  `M + 2 ≤ N`) and `anchorFModel M N` (for `2 ≤ N`, `N + 1 ≤ M`) with explicit `K = 2` witnesses.

## Source correspondence

* `\label{thm:identfiabilitynecessaryconditions}` (Section 3.1, lines 316–318) —
  `Papers.arxiv_2202_05540.matrixColConvexHull_eq_and_matrixRowCone_eq_of_isIdentifiableModel`
  (established in `Papers/arxiv_2202_05540/Defs.lean`).
* First unlabelled theorem in Section 3.1 (convex-hull necessary and sufficient conditions,
  lines 320–342) —
  `Papers.arxiv_2202_05540.isIdentifiableModel_of_matrixColConvexHull_eq_and_indepFreqMatrices`,
  `Papers.arxiv_2202_05540.mem_indepFreqMatrices_of_isIdentifiableModel_of_anchorAdmixture_closed`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_iff_matrixColConvexHull_eq_and_indepFreqMatrices`,
  `isIdentifiableModel_iff_matrixColConvexHull_eq_and_col_sub_linearIndependent`.
* Second unlabelled theorem in Section 3.1 (cone necessary and sufficient conditions,
  lines 358–384) —
  `Papers.arxiv_2202_05540.isIdentifiableModel_of_matrixRowCone_eq_and_row_linearIndependent`,
  `Papers.arxiv_2202_05540.row_linearIndependent_of_isIdentifiableModel_of_anchorFreq_closed`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_iff_matrixRowCone_eq_and_row_linearIndependent`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_iff_matrixRowCone_eq_and_indepAdmixtureMatrices`.
* Section 3.1 remarks connecting the abstract characterizations to `𝓜'` and `𝓜''`
  (lines 344–354, 386–388) —
  `Papers.arxiv_2202_05540.anchorQModel_lt_and_anchorAdmixture_closed_and_exists_two`,
  `Papers.arxiv_2202_05540.anchorFModel_lt_and_anchorFreq_closed_and_exists_two`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2202_05540

/-! ### Convex-hull necessary and sufficient characterization -/

/-- Construct a `K × N` anchor admixture matrix whose `0`-th column is a prescribed convex weight
`w`, whose columns `1, …, K` form the `K × K` identity matrix, and whose remaining columns equal
`Pi.single ⟨0, hK⟩ 1`. -/
private def mkAnchorQWithFirstCol {K N : ℕ} (hK : 1 ≤ K) (w : Fin K → ℝ) :
    Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    if i.val = 0 then w k
    else if hi : i.val ≤ K then (Pi.single (⟨i.val - 1, by omega⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) k
    else (Pi.single (⟨0, hK⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) k

private lemma mkAnchorQWithFirstCol_mem_anchorAdmixtureMatrices {K N : ℕ} (hK : 1 ≤ K)
    (hKN : K < N) {w : Fin K → ℝ} (hw : IsConvexWeight (Fin K) w) :
    mkAnchorQWithFirstCol hK w ∈ anchorAdmixtureMatrices K N := by
  obtain ⟨hw_nonneg, hw_sum⟩ := isConvexWeight_iff.mp hw
  have hsingle_adm : ∀ k₀ : Fin K,
      (∀ k : Fin K, 0 ≤ (Pi.single k₀ (1 : ℝ) : Fin K → ℝ) k) ∧
        ∑ k : Fin K, (Pi.single k₀ (1 : ℝ) : Fin K → ℝ) k = 1 :=
    fun k₀ ↦ isConvexWeight_iff.mp (IsConvexWeight.single k₀)
  have hadm : mkAnchorQWithFirstCol hK w ∈ admixtureMatrices K N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
    · simp only [mkAnchorQWithFirstCol, Matrix.of_apply]
      by_cases hi0 : i.val = 0
      · simp [hi0, hw_nonneg k]
      · by_cases hiK : i.val ≤ K
        · simp [hi0, hiK, (hsingle_adm _).1 k]
        · simp [hi0, hiK, (hsingle_adm _).1 k]
    · by_cases hi0 : i.val = 0
      · simp [mkAnchorQWithFirstCol, hi0, hw_sum]
      · by_cases hiK : i.val ≤ K
        · simp [mkAnchorQWithFirstCol, hi0, hiK, (hsingle_adm _).2]
        · simp [mkAnchorQWithFirstCol, hi0, hiK, (hsingle_adm _).2]
  rw [mem_anchorAdmixtureMatrices_iff]
  refine ⟨hadm, fun k ↦ ⟨⟨k.val + 1, by omega⟩, ?_⟩⟩
  ext ℓ
  have hne0 : k.val + 1 ≠ 0 := by omega
  have hleK : k.val + 1 ≤ K := by omega
  simp only [Matrix.col_apply, mkAnchorQWithFirstCol, Matrix.of_apply, hne0, ↓reduceIte, hleK,
    ↓reduceDIte]
  have hidx : (⟨(k.val + 1) - 1, by omega⟩ : Fin K) = k := by ext; simp
  rw [hidx]

/-- If `𝓜 ⊆ validAdmixturePairs M N` satisfies
(a) `F¹ * Q¹ = F² * Q² → co(F¹) = co(F²)` for all pairs in `𝓜`, and
(b) every pair `(K, F, Q) ∈ 𝓜` satisfies `F ∈ indepFreqMatrices M K`,
then `𝓜` is identifiable. -/
theorem isIdentifiableModel_of_matrixColConvexHull_eq_and_indepFreqMatrices {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hco : ∀ ⦃p₁⦄, p₁ ∈ 𝓜 → ∀ ⦃p₂⦄, p₂ ∈ 𝓜 →
      p₁.2.1 * p₁.2.2 = p₂.2.1 * p₂.2.2 →
        matrixColConvexHull p₁.2.1 = matrixColConvexHull p₂.2.1)
    (hindep : ∀ ⦃p⦄, p ∈ 𝓜 → p.2.1 ∈ indepFreqMatrices M p.1) :
    IsIdentifiableModel 𝓜 := by
  rw [isIdentifiableModel_iff]
  rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
  obtain ⟨hK₁, -, hQ₁⟩ := mem_validAdmixturePairs_iff.mp (h𝓜 hp₁)
  obtain ⟨hK₂, -, hQ₂⟩ := mem_validAdmixturePairs_iff.mp (h𝓜 hp₂)
  obtain ⟨hQ₁_nonneg, hQ₁_sum⟩ := mem_admixtureMatrices_iff.mp hQ₁
  obtain ⟨hQ₂_nonneg, hQ₂_sum⟩ := mem_admixtureMatrices_iff.mp hQ₂
  have hhull : convexHull ℝ (Set.range F₁.col) = convexHull ℝ (Set.range F₂.col) := by
    simpa only [matrixColConvexHull_def] using hco hp₁ hp₂ hmul
  have hli₁ := (mem_indepFreqMatrices_iff.mp (hindep hp₁)).2 hK₁
  have hli₂ := (mem_indepFreqMatrices_iff.mp (hindep hp₂)).2 hK₂
  obtain ⟨hinj₁, -, hmin₁⟩ :=
    injective_and_extremePoints_and_minimal_fin_of_linearIndependent hK₁ hli₁
  obtain ⟨hinj₂, -, hmin₂⟩ :=
    injective_and_extremePoints_and_minimal_fin_of_linearIndependent hK₂ hli₂
  have hrange : Set.range F₁.col = Set.range F₂.col :=
    hmin₁.unique_of_convexHull_eq rfl hhull.symm hmin₂
  let e₁ : Fin K₁ ≃ Set.range F₁.col := Equiv.ofInjective F₁.col hinj₁
  let e₂ : Fin K₂ ≃ Set.range F₂.col := Equiv.ofInjective F₂.col hinj₂
  let eRange : Set.range F₁.col ≃ Set.range F₂.col :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : Fin K₁ ≃ Fin K₂ := e₁.trans (eRange.trans e₂.symm)
  have hK : K₁ = K₂ := by simpa using Fintype.card_congr e
  subst hK
  let π : Equiv.Perm (Fin K₁) := e.symm
  have hF_col : ∀ k : Fin K₁, F₂.col k = F₁.col (π k) := by
    intro k
    let y : Set.range F₁.col := eRange.symm (e₂ k)
    have hy : F₁.col (e₁.symm y) = (y : Fin M → ℝ) :=
      congrArg Subtype.val (e₁.apply_symm_apply y)
    exact hy.symm
  have huniq := (forall_hasUniqueConvexCombination_fin_iff_linearIndependent hK₁ F₁.col).mpr hli₁
  rw [admixtureEquiv_mk_iff]
  refine ⟨π, fun s k ↦ congr_fun (hF_col k) s, fun k i ↦ ?_⟩
  let w₁ : Fin K₁ → ℝ := fun j ↦ Q₁ j i
  let w₂ : Fin K₁ → ℝ := fun j ↦ Q₂ (π.symm j) i
  have hw₁ : IsConvexWeight (Fin K₁) w₁ :=
    isConvexWeight_iff.mpr ⟨fun j ↦ hQ₁_nonneg j i, hQ₁_sum i⟩
  have hw₂ : IsConvexWeight (Fin K₁) w₂ :=
    isConvexWeight_iff.mpr
      ⟨fun j ↦ hQ₂_nonneg (π.symm j) i,
        (Equiv.sum_comp π.symm fun j ↦ Q₂ j i).trans (hQ₂_sum i)⟩
  have hcomb₁ : ∑ j : Fin K₁, w₁ j • F₁.col j = (F₁ * Q₁).col i := by
    ext s
    simp [w₁, Matrix.col_apply, Matrix.mul_apply, mul_comm]
  have hcomb₂ : ∑ j : Fin K₁, w₂ j • F₁.col j = (F₁ * Q₁).col i := by
    rw [← Equiv.sum_comp π (fun j ↦ w₂ j • F₁.col j)]
    have hstep : (∑ j : Fin K₁, w₂ (π j) • F₁.col (π j)) = ∑ j : Fin K₁, Q₂ j i • F₂.col j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [w₂, hF_col j]
    rw [hstep, hmul]
    ext s
    simp [Matrix.col_apply, Matrix.mul_apply, mul_comm]
  have hx_mem : (F₁ * Q₁).col i ∈ convexHull ℝ (Set.range F₁.col) :=
    mem_convexHull_range_iff_exists_isConvexWeight.mpr ⟨w₁, hw₁, hcomb₁⟩
  have hw_eq : w₁ = w₂ :=
    (hasUniqueConvexCombination_iff.mp (huniq _ hx_mem)).2 hw₁ hw₂ hcomb₁ hcomb₂
  have hval := congr_fun hw_eq (π k)
  simpa [w₁, w₂] using hval.symm

/-- If an identifiable model `𝓜 ⊆ validAdmixturePairs M N` satisfies `p.1 < N` for every `p ∈ 𝓜`
and contains `⟨p.1, p.2.1, Q'⟩` for every `p ∈ 𝓜` and `Q' ∈ anchorAdmixtureMatrices p.1 N`, then
every pair `p ∈ 𝓜` satisfies `p.2.1 ∈ indepFreqMatrices M p.1`. -/
theorem mem_indepFreqMatrices_of_isIdentifiableModel_of_anchorAdmixture_closed {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hKN : ∀ p ∈ 𝓜, p.1 < N)
    (hclosed : ∀ p ∈ 𝓜, ∀ Q' ∈ anchorAdmixtureMatrices p.1 N,
      (⟨p.1, p.2.1, Q'⟩ : AdmixturePair M N) ∈ 𝓜)
    (hid : IsIdentifiableModel 𝓜) :
    ∀ p ∈ 𝓜, p.2.1 ∈ indepFreqMatrices M p.1 := by
  rintro ⟨K, F, Q⟩ hp
  obtain ⟨hK, hF, -⟩ := mem_validAdmixturePairs_iff.mp (h𝓜 hp)
  have hlt : K < N := hKN ⟨K, F, Q⟩ hp
  rw [mem_indepFreqMatrices_iff]
  refine ⟨hF, fun _ ↦ ?_⟩
  by_contra hnot_li
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let w₁ : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹
  have hw₁_open : IsOpenConvexWeight (Fin K) w₁ :=
    isOpenConvexWeight_iff.mpr ⟨fun _ ↦ inv_pos.mpr hK_pos, by simp [w₁, hK_pos.ne']⟩
  obtain ⟨w₂, hw₂, hne, hsum_eq⟩ :=
    exists_ne_isConvexWeight_fin_of_not_linearIndependent hK hnot_li hw₁_open
  let Q₁ : Matrix (Fin K) (Fin N) ℝ := mkAnchorQWithFirstCol hK w₁
  let Q₂ : Matrix (Fin K) (Fin N) ℝ := mkAnchorQWithFirstCol hK w₂
  have hQ₁_mem : (⟨K, F, Q₁⟩ : AdmixturePair M N) ∈ 𝓜 :=
    hclosed ⟨K, F, Q⟩ hp Q₁
      (mkAnchorQWithFirstCol_mem_anchorAdmixtureMatrices hK hlt hw₁_open.isConvexWeight)
  have hQ₂_mem : (⟨K, F, Q₂⟩ : AdmixturePair M N) ∈ 𝓜 :=
    hclosed ⟨K, F, Q⟩ hp Q₂ (mkAnchorQWithFirstCol_mem_anchorAdmixtureMatrices hK hlt hw₂)
  have hmul : F * Q₁ = F * Q₂ := by
    ext s i
    by_cases hi0 : i.val = 0
    · have hs := congr_fun hsum_eq s
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at hs
      simp only [Matrix.mul_apply, Q₁, Q₂, mkAnchorQWithFirstCol, Matrix.of_apply, hi0, ↓reduceIte]
      simpa [mul_comm] using hs.symm
    · simp [Matrix.mul_apply, Q₁, Q₂, mkAnchorQWithFirstCol, hi0]
  have heq : AdmixtureEquiv (⟨K, F, Q₁⟩ : AdmixturePair M N) ⟨K, F, Q₂⟩ :=
    (isIdentifiableModel_iff.mp hid) hQ₁_mem hQ₂_mem hmul
  obtain ⟨π, -, hQ_perm⟩ := admixtureEquiv_mk_iff.mp heq
  have hπ_id : ∀ k : Fin K, π k = k := by
    intro k
    let i_k : Fin N := ⟨k.val + 1, by omega⟩
    have hval := hQ_perm k i_k
    have hne0 : i_k.val ≠ 0 := by dsimp only [i_k]; omega
    have hleK : i_k.val ≤ K := by dsimp only [i_k]; omega
    have hidx : (⟨i_k.val - 1, by omega⟩ : Fin K) = k := by ext; dsimp only [i_k]; omega
    simp only [Q₁, Q₂, mkAnchorQWithFirstCol, Matrix.of_apply, hne0, ↓reduceIte, hleK,
      ↓reduceDIte, hidx, Pi.single_eq_same] at hval
    by_contra hne_k
    rw [Pi.single_eq_of_ne hne_k] at hval
    exact one_ne_zero hval
  apply hne
  ext k
  have h0 := hQ_perm k ⟨0, by omega⟩
  rw [hπ_id k] at h0
  simpa [Q₁, Q₂, mkAnchorQWithFirstCol] using h0

/-- Necessary and sufficient convex-hull characterization of identifiability: if a model
`𝓜 ⊆ validAdmixturePairs M N` satisfies `K < N` for all `(K, F, Q) ∈ 𝓜` and is closed under
replacing `Q` by any `Q' ∈ anchorAdmixtureMatrices K N`, then `𝓜` is identifiable if and only if
observational equality `F¹ * Q¹ = F² * Q²` implies `co(F¹) = co(F²)` on `𝓜` and every pair in `𝓜`
satisfies `F ∈ indepFreqMatrices M K`. -/
theorem isIdentifiableModel_iff_matrixColConvexHull_eq_and_indepFreqMatrices {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hKN : ∀ p ∈ 𝓜, p.1 < N)
    (hclosed : ∀ p ∈ 𝓜, ∀ Q' ∈ anchorAdmixtureMatrices p.1 N,
      (⟨p.1, p.2.1, Q'⟩ : AdmixturePair M N) ∈ 𝓜) :
    IsIdentifiableModel 𝓜 ↔
      (∀ p₁ ∈ 𝓜, ∀ p₂ ∈ 𝓜,
        p₁.2.1 * p₁.2.2 = p₂.2.1 * p₂.2.2 →
          matrixColConvexHull p₁.2.1 = matrixColConvexHull p₂.2.1) ∧
        ∀ p ∈ 𝓜, p.2.1 ∈ indepFreqMatrices M p.1 :=
  ⟨fun hid ↦
    ⟨fun _ hp₁ _ hp₂ hmul ↦
      (matrixColConvexHull_eq_and_matrixRowCone_eq_of_isIdentifiableModel hid hp₁ hp₂ hmul).1,
      mem_indepFreqMatrices_of_isIdentifiableModel_of_anchorAdmixture_closed h𝓜 hKN hclosed hid⟩,
    fun ⟨hco, hindep⟩ ↦
      isIdentifiableModel_of_matrixColConvexHull_eq_and_indepFreqMatrices h𝓜
        (fun _ hp₁ _ hp₂ hmul ↦ hco _ hp₁ _ hp₂ hmul) (fun _ hp ↦ hindep _ hp)⟩

/-- Explicit column-difference formulation of
`isIdentifiableModel_iff_matrixColConvexHull_eq_and_indepFreqMatrices`, expressing condition (b)
directly as linear independence of `F_{*1} - F_{*K}, …, F_{*,K-1} - F_{*K}` over `ℝ`. -/
theorem isIdentifiableModel_iff_matrixColConvexHull_eq_and_col_sub_linearIndependent {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hKN : ∀ p ∈ 𝓜, p.1 < N)
    (hclosed : ∀ p ∈ 𝓜, ∀ Q' ∈ anchorAdmixtureMatrices p.1 N,
      (⟨p.1, p.2.1, Q'⟩ : AdmixturePair M N) ∈ 𝓜) :
    IsIdentifiableModel 𝓜 ↔
      (∀ p₁ ∈ 𝓜, ∀ p₂ ∈ 𝓜,
        p₁.2.1 * p₁.2.2 = p₂.2.1 * p₂.2.2 →
          matrixColConvexHull p₁.2.1 = matrixColConvexHull p₂.2.1) ∧
        ∀ p ∈ 𝓜, ∀ hK : 1 ≤ p.1,
          LinearIndependent ℝ (fun j : Fin (p.1 - 1) ↦
            p.2.1.col ⟨j.val, by omega⟩ - p.2.1.col ⟨p.1 - 1, by omega⟩) := by
  rw [isIdentifiableModel_iff_matrixColConvexHull_eq_and_indepFreqMatrices h𝓜 hKN hclosed]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  rw [mem_indepFreqMatrices_iff]
  exact and_iff_right (mem_validAdmixturePairs_iff.mp (h𝓜 hp)).2.1

/-! ### Row-cone necessary and sufficient characterization -/

/-- Construct an `M × K` anchor frequency matrix whose `0`-th row is a prescribed vector `u` with
entries in `[0, 1]`, whose rows `1, …, K` form the `K × K` identity matrix, and whose remaining
rows equal `Pi.single ⟨0, hK⟩ 1`. -/
private def mkAnchorFWithFirstRow {M K : ℕ} (hK : 1 ≤ K) (u : Fin K → ℝ) :
    Matrix (Fin M) (Fin K) ℝ :=
  Matrix.of fun s k ↦
    if s.val = 0 then u k
    else if hs : s.val ≤ K then (Pi.single (⟨s.val - 1, by omega⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) k
    else (Pi.single (⟨0, hK⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) k

private lemma mkAnchorFWithFirstRow_mem_anchorFreqMatrices {M K : ℕ} (hK : 1 ≤ K) (hKM : K < M)
    {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) :
    mkAnchorFWithFirstRow hK u ∈ anchorFreqMatrices M K := by
  have hsingle_bounds : ∀ (k₀ k : Fin K),
      0 ≤ (Pi.single k₀ (1 : ℝ) : Fin K → ℝ) k ∧ (Pi.single k₀ (1 : ℝ) : Fin K → ℝ) k ≤ 1 := by
    intro k₀ k
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  have hfreq : mkAnchorFWithFirstRow hK u ∈ freqMatrices M K := by
    rw [mem_freqMatrices_iff]
    intro s k
    simp only [mkAnchorFWithFirstRow, Matrix.of_apply]
    by_cases hs0 : s.val = 0
    · simp [hs0, hu k]
    · by_cases hsK : s.val ≤ K
      · simp [hs0, hsK, hsingle_bounds]
      · simp [hs0, hsK, hsingle_bounds]
  rw [mem_anchorFreqMatrices_iff]
  refine ⟨hfreq, fun k ↦ ⟨⟨k.val + 1, by omega⟩, ?_, fun ℓ hℓ ↦ ?_⟩⟩
  · have hleK : k.val + 1 ≤ K := by omega
    simp [mkAnchorFWithFirstRow, hleK]
  · have hleK : k.val + 1 ≤ K := by omega
    simp [mkAnchorFWithFirstRow, hleK, Pi.single_eq_of_ne hℓ]

/-- If `𝓜 ⊆ validAdmixturePairs M N` satisfies
(a) `F¹ * Q¹ = F² * Q² → cone(Q¹) = cone(Q²)` for all pairs in `𝓜`, and
(b) every pair `(K, F, Q) ∈ 𝓜` has linearly independent rows `LinearIndependent ℝ Q.row`,
then `𝓜` is identifiable. -/
theorem isIdentifiableModel_of_matrixRowCone_eq_and_row_linearIndependent {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hcone : ∀ ⦃p₁⦄, p₁ ∈ 𝓜 → ∀ ⦃p₂⦄, p₂ ∈ 𝓜 →
      p₁.2.1 * p₁.2.2 = p₂.2.1 * p₂.2.2 →
        matrixRowCone p₁.2.2 = matrixRowCone p₂.2.2)
    (hindep : ∀ ⦃p⦄, p ∈ 𝓜 → LinearIndependent ℝ p.2.2.row) :
    IsIdentifiableModel 𝓜 := by
  rw [isIdentifiableModel_iff]
  rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
  obtain ⟨-, hF₁, hQ₁⟩ := mem_validAdmixturePairs_iff.mp (h𝓜 hp₁)
  obtain ⟨-, hF₂, hQ₂⟩ := mem_validAdmixturePairs_iff.mp (h𝓜 hp₂)
  have hF₁_bounds := mem_freqMatrices_iff.mp hF₁
  have hF₂_bounds := mem_freqMatrices_iff.mp hF₂
  have hQ₁_sum := (mem_admixtureMatrices_iff.mp hQ₁).2
  have hQ₂_sum := (mem_admixtureMatrices_iff.mp hQ₂).2
  have hhull : PointedCone.hull ℝ (Set.range Q₁.row) = PointedCone.hull ℝ (Set.range Q₂.row) := by
    simpa only [matrixRowCone_def] using hcone hp₁ hp₂ hmul
  have hli₁ : LinearIndependent ℝ Q₁.row := hindep hp₁
  have hli₂ : LinearIndependent ℝ Q₂.row := hindep hp₂
  obtain ⟨hK, π, δ, -, hQ_smul⟩ := exists_perm_pos_smul_of_hull_range_eq hli₁ hli₂ hhull
  subst hK
  have hδ_sum : ∑ j : Fin K₁, δ (π.symm j) • Q₁.row j = ∑ j : Fin K₁, (1 : ℝ) • Q₁.row j := by
    rw [← Equiv.sum_comp π (fun j ↦ δ (π.symm j) • Q₁.row j)]
    have hstep : (∑ k : Fin K₁, δ (π.symm (π k)) • Q₁.row (π k)) = ∑ k : Fin K₁, Q₂.row k :=
      Finset.sum_congr rfl fun k _ ↦ by simpa using (hQ_smul k).symm
    rw [hstep]
    ext i
    simp [Matrix.row_apply, hQ₁_sum i, hQ₂_sum i]
  have hδ_one : ∀ k : Fin K₁, δ k = 1 := by
    intro k
    have hval := Fintype.linearIndependent_iffₛ.mp hli₁ (fun j ↦ δ (π.symm j)) (fun _ ↦ 1)
      hδ_sum (π k)
    simpa using hval
  have hQ_row : ∀ k : Fin K₁, Q₂.row k = Q₁.row (π k) := by
    intro k
    simpa [hδ_one k] using hQ_smul k
  have huniq := forall_unique_nonneg_sum_iff_linearIndependent.mpr hli₁
  rw [admixtureEquiv_mk_iff]
  refine ⟨π, fun s k ↦ ?_, fun k i ↦ congr_fun (hQ_row k) i⟩
  let c₁ : Fin K₁ → ℝ := fun j ↦ F₁ s j
  let c₂ : Fin K₁ → ℝ := fun j ↦ F₂ s (π.symm j)
  have hc₁ : ∀ j, 0 ≤ c₁ j := fun j ↦ (hF₁_bounds s j).1
  have hc₂ : ∀ j, 0 ≤ c₂ j := fun j ↦ (hF₂_bounds s (π.symm j)).1
  have hrow₁ : ∑ j : Fin K₁, c₁ j • Q₁.row j = (F₁ * Q₁).row s := by
    ext i
    simp [c₁, Matrix.row_apply, Matrix.mul_apply]
  have hrow₂ : ∑ j : Fin K₁, c₂ j • Q₁.row j = (F₁ * Q₁).row s := by
    rw [← Equiv.sum_comp π (fun j ↦ c₂ j • Q₁.row j)]
    have hstep : (∑ j : Fin K₁, c₂ (π j) • Q₁.row (π j)) = ∑ j : Fin K₁, F₂ s j • Q₂.row j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [c₂, hQ_row j]
    rw [hstep, hmul]
    ext i
    simp [Matrix.row_apply, Matrix.mul_apply]
  have hx_mem : (F₁ * Q₁).row s ∈ PointedCone.hull ℝ (Set.range Q₁.row) :=
    mem_hull_range_iff_exists_nonneg.mpr ⟨c₁, hc₁, hrow₁⟩
  have hc_eq : c₁ = c₂ := huniq _ hx_mem c₁ c₂ hc₁ hc₂ hrow₁ hrow₂
  have hval := congr_fun hc_eq (π k)
  simpa [c₁, c₂] using hval.symm

/-- If an identifiable model `𝓜 ⊆ validAdmixturePairs M N` satisfies `p.1 < M` for every `p ∈ 𝓜`
and contains `⟨p.1, F', p.2.2⟩` for every `p ∈ 𝓜` and `F' ∈ anchorFreqMatrices M p.1`, then every
pair `p ∈ 𝓜` has linearly independent rows `LinearIndependent ℝ p.2.2.row`. -/
theorem row_linearIndependent_of_isIdentifiableModel_of_anchorFreq_closed {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hKM : ∀ p ∈ 𝓜, p.1 < M)
    (hclosed : ∀ p ∈ 𝓜, ∀ F' ∈ anchorFreqMatrices M p.1,
      (⟨p.1, F', p.2.2⟩ : AdmixturePair M N) ∈ 𝓜)
    (hid : IsIdentifiableModel 𝓜) :
    ∀ p ∈ 𝓜, LinearIndependent ℝ p.2.2.row := by
  rintro ⟨K, F, Q⟩ hp
  obtain ⟨hK, -, -⟩ := mem_validAdmixturePairs_iff.mp (h𝓜 hp)
  have hlt : K < M := hKM ⟨K, F, Q⟩ hp
  by_contra hnot_li
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨v, hv_sum, k₀, hvk₀⟩ := hnot_li
  let B : ℝ := 1 + ∑ k : Fin K, |v k|
  have hsum_abs_nonneg : 0 ≤ ∑ k : Fin K, |v k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (v k)
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  let δ : ℝ := 1 / (2 * B)
  have hδ_pos : 0 < δ := div_pos one_pos (mul_pos two_pos hB_pos)
  have hu₂_bounds : ∀ k : Fin K, 0 ≤ (1 / 2 : ℝ) + δ * v k ∧ (1 / 2 : ℝ) + δ * v k ≤ 1 := by
    intro k
    have hvk_le : |v k| ≤ B := by
      have hsingle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ k)
      dsimp only [B]; linarith
    have habs_le : δ * |v k| ≤ 1 / 2 := by
      calc
        δ * |v k| = (1 / 2) * (|v k| / B) := by
          simp only [δ, div_eq_mul_inv, _root_.mul_inv_rev]; ring
        _ ≤ (1 / 2) * 1 := by gcongr; exact (div_le_one hB_pos).mpr hvk_le
        _ = 1 / 2 := mul_one _
    have hlow : -(1 / 2 : ℝ) ≤ δ * v k := by
      calc
        -(1 / 2 : ℝ) ≤ -(δ * |v k|) := neg_le_neg habs_le
        _ = δ * (-|v k|) := by ring
        _ ≤ δ * v k := mul_le_mul_of_nonneg_left (neg_abs_le (v k)) hδ_pos.le
    have hhigh : δ * v k ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self (v k)) hδ_pos.le).trans habs_le
    exact ⟨by linarith, by linarith⟩
  let F₁ : Matrix (Fin M) (Fin K) ℝ := mkAnchorFWithFirstRow hK (fun _ ↦ 1 / 2)
  let F₂ : Matrix (Fin M) (Fin K) ℝ := mkAnchorFWithFirstRow hK (fun k ↦ 1 / 2 + δ * v k)
  have hF₁_mem : (⟨K, F₁, Q⟩ : AdmixturePair M N) ∈ 𝓜 :=
    hclosed ⟨K, F, Q⟩ hp F₁
      (mkAnchorFWithFirstRow_mem_anchorFreqMatrices hK hlt (fun _ ↦ by norm_num))
  have hF₂_mem : (⟨K, F₂, Q⟩ : AdmixturePair M N) ∈ 𝓜 :=
    hclosed ⟨K, F, Q⟩ hp F₂ (mkAnchorFWithFirstRow_mem_anchorFreqMatrices hK hlt hu₂_bounds)
  have hmul : F₁ * Q = F₂ * Q := by
    ext s i
    by_cases hs0 : s.val = 0
    · have hvi : ∑ k : Fin K, v k * Q k i = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul] using
          congr_fun hv_sum i
      simp only [Matrix.mul_apply, F₁, F₂, mkAnchorFWithFirstRow, Matrix.of_apply, hs0, ↓reduceIte]
      have hsplit : ∑ k : Fin K, (1 / 2 + δ * v k) * Q k i =
          (∑ k : Fin K, (1 / 2 : ℝ) * Q k i) + δ * ∑ k : Fin K, v k * Q k i := by
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit, hvi, mul_zero, add_zero]
    · simp [Matrix.mul_apply, F₁, F₂, mkAnchorFWithFirstRow, hs0]
  have heq : AdmixtureEquiv (⟨K, F₁, Q⟩ : AdmixturePair M N) ⟨K, F₂, Q⟩ :=
    (isIdentifiableModel_iff.mp hid) hF₁_mem hF₂_mem hmul
  obtain ⟨π, hF_perm, -⟩ := admixtureEquiv_mk_iff.mp heq
  have h0 := hF_perm ⟨0, by omega⟩ k₀
  simp only [F₁, F₂, mkAnchorFWithFirstRow, Matrix.of_apply, ↓reduceIte] at h0
  exact mul_ne_zero hδ_pos.ne' hvk₀ (by linarith)

/-- Necessary and sufficient row-cone characterization of identifiability: if a model
`𝓜 ⊆ validAdmixturePairs M N` satisfies `K < M` for all `(K, F, Q) ∈ 𝓜` and is closed under
replacing `F` by any `F' ∈ anchorFreqMatrices M K`, then `𝓜` is identifiable if and only if
observational equality `F¹ * Q¹ = F² * Q²` implies `cone(Q¹) = cone(Q²)` on `𝓜` and every pair in
`𝓜` has linearly independent rows `LinearIndependent ℝ Q.row`. -/
theorem isIdentifiableModel_iff_matrixRowCone_eq_and_row_linearIndependent {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hKM : ∀ p ∈ 𝓜, p.1 < M)
    (hclosed : ∀ p ∈ 𝓜, ∀ F' ∈ anchorFreqMatrices M p.1,
      (⟨p.1, F', p.2.2⟩ : AdmixturePair M N) ∈ 𝓜) :
    IsIdentifiableModel 𝓜 ↔
      (∀ p₁ ∈ 𝓜, ∀ p₂ ∈ 𝓜,
        p₁.2.1 * p₁.2.2 = p₂.2.1 * p₂.2.2 →
          matrixRowCone p₁.2.2 = matrixRowCone p₂.2.2) ∧
        ∀ p ∈ 𝓜, LinearIndependent ℝ p.2.2.row :=
  ⟨fun hid ↦
    ⟨fun _ hp₁ _ hp₂ hmul ↦
      (matrixColConvexHull_eq_and_matrixRowCone_eq_of_isIdentifiableModel hid hp₁ hp₂ hmul).2,
      row_linearIndependent_of_isIdentifiableModel_of_anchorFreq_closed h𝓜 hKM hclosed hid⟩,
    fun ⟨hcone, hindep⟩ ↦
      isIdentifiableModel_of_matrixRowCone_eq_and_row_linearIndependent h𝓜
        (fun _ hp₁ _ hp₂ hmul ↦ hcone _ hp₁ _ hp₂ hmul) (fun _ hp ↦ hindep _ hp)⟩

/-- Equivalent formulation of `isIdentifiableModel_iff_matrixRowCone_eq_and_row_linearIndependent`
stating condition (b) via membership `p.2.2 ∈ indepAdmixtureMatrices p.1 N`. -/
theorem isIdentifiableModel_iff_matrixRowCone_eq_and_indepAdmixtureMatrices {M N : ℕ}
    {𝓜 : Set (AdmixturePair M N)} (h𝓜 : 𝓜 ⊆ validAdmixturePairs M N)
    (hKM : ∀ p ∈ 𝓜, p.1 < M)
    (hclosed : ∀ p ∈ 𝓜, ∀ F' ∈ anchorFreqMatrices M p.1,
      (⟨p.1, F', p.2.2⟩ : AdmixturePair M N) ∈ 𝓜) :
    IsIdentifiableModel 𝓜 ↔
      (∀ p₁ ∈ 𝓜, ∀ p₂ ∈ 𝓜,
        p₁.2.1 * p₁.2.2 = p₂.2.1 * p₂.2.2 →
          matrixRowCone p₁.2.2 = matrixRowCone p₂.2.2) ∧
        ∀ p ∈ 𝓜, p.2.2 ∈ indepAdmixtureMatrices p.1 N := by
  rw [isIdentifiableModel_iff_matrixRowCone_eq_and_row_linearIndependent h𝓜 hKM hclosed]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  rw [mem_indepAdmixtureMatrices_iff]
  exact (and_iff_right (mem_validAdmixturePairs_iff.mp (h𝓜 hp)).2.2).symm

/-! ### Concrete intended-domain non-vacuity on multi-population anchor models -/

private lemma matrixColConvexHull_mul_eq_of_anchor {M K N : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ anchorAdmixtureMatrices K N) :
    matrixColConvexHull (F * Q) = matrixColConvexHull F := by
  obtain ⟨hQ_adm, hanc⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ
  refine Set.Subset.antisymm (matrixColConvexHull_mul_subset F hQ_adm) ?_
  rw [matrixColConvexHull_def F]
  refine convexHull_min ?_ (convex_matrixColConvexHull (F * Q))
  rintro _ ⟨k, rfl⟩
  obtain ⟨i, hi⟩ := hanc k
  have hcol : (F * Q).col i = F.col k := by
    ext s
    have hQi : ∀ ℓ : Fin K, Q ℓ i = (Pi.single k (1 : ℝ) : Fin K → ℝ) ℓ :=
      fun ℓ ↦ congr_fun hi ℓ
    simp only [Matrix.col_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single k
      (fun ℓ _ hℓ ↦ by rw [hQi ℓ, Pi.single_eq_of_ne hℓ, mul_zero])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim), hQi k, Pi.single_eq_same, mul_one]
  exact hcol ▸ col_mem_matrixColConvexHull (F * Q) i

private lemma matrixRowCone_mul_eq_of_anchor {M K N : ℕ} {F : Matrix (Fin M) (Fin K) ℝ}
    (hF : F ∈ anchorFreqMatrices M K) (Q : Matrix (Fin K) (Fin N) ℝ) :
    matrixRowCone (F * Q) = matrixRowCone Q := by
  obtain ⟨hF_freq, hanc⟩ := mem_anchorFreqMatrices_iff_row_single.mp hF
  have hF_nonneg : ∀ s k, 0 ≤ F s k := fun s k ↦ ((mem_freqMatrices_iff.mp hF_freq) s k).1
  refine le_antisymm (matrixRowCone_mul_le hF_nonneg Q) ?_
  rw [matrixRowCone_def Q]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨s, δ, hδ, hrow⟩ := hanc k
  have hmul_row : (F * Q).row s = δ • Q.row k := by
    ext i
    have hFs : ∀ ℓ : Fin K, F s ℓ = δ * (Pi.single k (1 : ℝ) : Fin K → ℝ) ℓ :=
      fun ℓ ↦ congr_fun hrow ℓ
    simp only [Matrix.row_apply, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k
      (fun ℓ _ hℓ ↦ by rw [hFs ℓ, Pi.single_eq_of_ne hℓ, mul_zero, zero_mul])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim), hFs k, Pi.single_eq_same, mul_one]
  have hQ_eq : Q.row k = δ⁻¹ • (F * Q).row s := by rw [hmul_row, inv_smul_smul₀ hδ.ne']
  exact hQ_eq ▸ (matrixRowCone (F * Q)).smul_mem (inv_nonneg.mpr hδ.le)
    (row_mem_matrixRowCone (F * Q) s)

/-- When `1 ≤ M` and `M + 2 ≤ N`, the anchor-`Q` model `anchorQModel M N` satisfies all hypotheses
of the convex-hull identifiability characterization (`p.1 < N` and closure under
`anchorAdmixtureMatrices p.1 N`), contains a genuine multi-population (`K = 2`) admixed parameter
pair, and is identifiable. -/
theorem anchorQModel_lt_and_anchorAdmixture_closed_and_exists_two {M N : ℕ} (hM : 1 ≤ M)
    (hMN : M + 2 ≤ N) :
    (∀ p ∈ anchorQModel M N, p.1 < N) ∧
      (∀ p ∈ anchorQModel M N, ∀ Q' ∈ anchorAdmixtureMatrices p.1 N,
        (⟨p.1, p.2.1, Q'⟩ : AdmixturePair M N) ∈ anchorQModel M N) ∧
      (∃ p ∈ anchorQModel M N, p.1 = 2) ∧
      IsIdentifiableModel (anchorQModel M N) := by
  have hlt : ∀ p ∈ anchorQModel M N, p.1 < N := by
    intro p hp
    have hle := (mem_anchorQModel_iff.mp hp).2.1
    omega
  have hclosed : ∀ p ∈ anchorQModel M N, ∀ Q' ∈ anchorAdmixtureMatrices p.1 N,
      (⟨p.1, p.2.1, Q'⟩ : AdmixturePair M N) ∈ anchorQModel M N := by
    rintro ⟨K, F, Q⟩ hp Q' hQ'
    obtain ⟨h1, hmin, hF, -⟩ := mem_anchorQModel_iff.mp hp
    exact mem_anchorQModel_iff.mpr ⟨h1, hmin, hF, hQ'⟩
  refine ⟨hlt, hclosed, ?_, ?_⟩
  · let F : Matrix (Fin M) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k.val = 0 then 0 else 1
    let Q : Matrix (Fin 2) (Fin N) ℝ :=
      Matrix.of fun k i ↦
        if i.val = 0 then (1 / 2 : ℝ)
        else if i.val = 1 then (if k.val = 0 then 1 else 0)
        else (if k.val = 1 then 1 else 0)
    have hF_freq : F ∈ freqMatrices M 2 :=
      mem_freqMatrices_iff.mpr fun s k ↦ by
        simp only [F, Matrix.of_apply]; split_ifs <;> norm_num
    have hF_indep : F ∈ indepFreqMatrices M 2 := by
      rw [mem_indepFreqMatrices_succ_iff]
      refine ⟨hF_freq, linearIndependent_unique_iff.mpr fun hzero ↦ ?_⟩
      have hval := congr_fun hzero ⟨0, by omega⟩
      simp only [Pi.sub_apply, Matrix.col_apply, Fin.default_eq_zero, Fin.castSucc_zero,
        Fin.last, F, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
        show (1 : ℕ) = 0 ↔ False by decide, Pi.zero_apply] at hval
      norm_num at hval
    have hQ_adm : Q ∈ admixtureMatrices 2 N := by
      rw [mem_admixtureMatrices_iff]
      refine ⟨fun k i ↦ by simp only [Q, Matrix.of_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
      rw [Fin.sum_univ_two]
      by_cases hi0 : i.val = 0
      · simp only [Q, Matrix.of_apply, hi0, ↓reduceIte]; norm_num
      · by_cases hi1 : i.val = 1 <;> simp [Q, hi0, hi1]
    have hQ_anc : Q ∈ anchorAdmixtureMatrices 2 N := by
      rw [mem_anchorAdmixtureMatrices_iff]
      refine ⟨hQ_adm, fun k ↦ ?_⟩
      fin_cases k
      · exact ⟨⟨1, by omega⟩, col_eq_single_of_entry_eq_one hQ_adm (by simp [Q])⟩
      · exact ⟨⟨2, by omega⟩, col_eq_single_of_entry_eq_one hQ_adm (by simp [Q])⟩
    refine ⟨⟨2, F, Q⟩, mem_anchorQModel_iff.mpr ?_, rfl⟩
    dsimp only
    exact ⟨by omega, le_min (by omega) (by omega), hF_indep, hQ_anc⟩
  · refine (isIdentifiableModel_iff_matrixColConvexHull_eq_and_indepFreqMatrices
      (anchorQModel_subset_validAdmixturePairs M N) hlt hclosed).mpr ⟨?_, ?_⟩
    · rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
      have hQ₁ := (mem_anchorQModel_iff.mp hp₁).2.2.2
      have hQ₂ := (mem_anchorQModel_iff.mp hp₂).2.2.2
      rw [← matrixColConvexHull_mul_eq_of_anchor F₁ hQ₁, hmul,
        matrixColConvexHull_mul_eq_of_anchor F₂ hQ₂]
    · exact fun _ hp ↦ (mem_anchorQModel_iff.mp hp).2.2.1

/-- When `2 ≤ N` and `N + 1 ≤ M`, the anchor-`F` model `anchorFModel M N` satisfies all hypotheses
of the row-cone identifiability characterization (`p.1 < M` and closure under
`anchorFreqMatrices M p.1`), contains a genuine multi-population (`K = 2`) admixed parameter pair,
and is identifiable. -/
theorem anchorFModel_lt_and_anchorFreq_closed_and_exists_two {M N : ℕ} (hN : 2 ≤ N)
    (hNM : N + 1 ≤ M) :
    (∀ p ∈ anchorFModel M N, p.1 < M) ∧
      (∀ p ∈ anchorFModel M N, ∀ F' ∈ anchorFreqMatrices M p.1,
        (⟨p.1, F', p.2.2⟩ : AdmixturePair M N) ∈ anchorFModel M N) ∧
      (∃ p ∈ anchorFModel M N, p.1 = 2) ∧
      IsIdentifiableModel (anchorFModel M N) := by
  have hlt : ∀ p ∈ anchorFModel M N, p.1 < M := by
    intro p hp
    have hle := (mem_anchorFModel_iff.mp hp).2.1
    omega
  have hclosed : ∀ p ∈ anchorFModel M N, ∀ F' ∈ anchorFreqMatrices M p.1,
      (⟨p.1, F', p.2.2⟩ : AdmixturePair M N) ∈ anchorFModel M N := by
    rintro ⟨K, F, Q⟩ hp F' hF'
    obtain ⟨h1, hmin, -, hQ⟩ := mem_anchorFModel_iff.mp hp
    exact mem_anchorFModel_iff.mpr ⟨h1, hmin, hF', hQ⟩
  refine ⟨hlt, hclosed, ?_, ?_⟩
  · let F : Matrix (Fin M) (Fin 2) ℝ :=
      Matrix.of fun s k ↦
        if s.val = 0 then (1 / 2 : ℝ)
        else if s.val = 1 then (if k.val = 0 then 1 else 0)
        else (if k.val = 1 then 1 else 0)
    let Q : Matrix (Fin 2) (Fin N) ℝ :=
      Matrix.of fun k i ↦
        if i.val = 0 then (if k.val = 0 then (1 / 4 : ℝ) else 3 / 4)
        else (1 / 2 : ℝ)
    have hF_freq : F ∈ freqMatrices M 2 :=
      mem_freqMatrices_iff.mpr fun s k ↦ by
        simp only [F, Matrix.of_apply]; split_ifs <;> norm_num
    have hF_anc : F ∈ anchorFreqMatrices M 2 := by
      rw [mem_anchorFreqMatrices_iff]
      refine ⟨hF_freq, fun k ↦ ?_⟩
      fin_cases k
      · refine ⟨⟨1, by omega⟩, by simp [F], fun ℓ hℓ ↦ ?_⟩
        fin_cases ℓ
        · exact (hℓ rfl).elim
        · simp [F]
      · refine ⟨⟨2, by omega⟩, by simp [F], fun ℓ hℓ ↦ ?_⟩
        fin_cases ℓ
        · simp [F]
        · exact (hℓ rfl).elim
    have hQ_adm : Q ∈ admixtureMatrices 2 N := by
      rw [mem_admixtureMatrices_iff]
      refine ⟨fun k i ↦ by simp only [Q, Matrix.of_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
      rw [Fin.sum_univ_two]
      by_cases hi : i.val = 0
      · simp only [Q, Matrix.of_apply, hi, ↓reduceIte, Fin.val_zero, Fin.val_one,
          show (1 : ℕ) = 0 ↔ False by decide]; norm_num
      · simp only [Q, Matrix.of_apply, hi, ↓reduceIte]; norm_num
    have hQ_indep : Q ∈ indepAdmixtureMatrices 2 N := by
      rw [mem_indepAdmixtureMatrices_iff]
      refine ⟨hQ_adm, Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_⟩
      have h0 := congr_fun hg ⟨0, by omega⟩
      have h1 := congr_fun hg ⟨1, by omega⟩
      rw [Finset.sum_apply, Fin.sum_univ_two] at h0 h1
      simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Q, Matrix.of_apply,
        Fin.val_zero, Fin.val_one, Pi.zero_apply] at h0 h1
      norm_num at h0 h1
      have hg0 : g 0 = 0 := by linarith
      have hg1 : g 1 = 0 := by linarith
      fin_cases k
      · exact hg0
      · exact hg1
    refine ⟨⟨2, F, Q⟩, mem_anchorFModel_iff.mpr ?_, rfl⟩
    dsimp only
    exact ⟨by omega, le_min (by omega) (by omega), hF_anc, hQ_indep⟩
  · refine (isIdentifiableModel_iff_matrixRowCone_eq_and_indepAdmixtureMatrices
      (anchorFModel_subset_validAdmixturePairs M N) hlt hclosed).mpr ⟨?_, ?_⟩
    · rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
      have hF₁ := (mem_anchorFModel_iff.mp hp₁).2.2.1
      have hF₂ := (mem_anchorFModel_iff.mp hp₂).2.2.1
      rw [← matrixRowCone_mul_eq_of_anchor hF₁ Q₁, hmul,
        matrixRowCone_mul_eq_of_anchor hF₂ Q₂]
    · exact fun _ hp ↦ (mem_anchorFModel_iff.mp hp).2.2.2

end Papers.arxiv_2202_05540
