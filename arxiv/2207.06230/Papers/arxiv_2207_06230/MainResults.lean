module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kula, "Intersections of vertical
   lines with non-vertical lines", arXiv:2207.06230 (v1), https://arxiv.org/abs/2207.06230.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06230.Duality
public import Papers.arxiv_2207_06230.GeneralPolygon
public import Papers.arxiv_2207_06230.ParallelCover
public import Papers.arxiv_2207_06230.RegularPolygon

import PaperLib.Geometry.Euclidean.SlopeTheorem
import Mathlib.Data.Nat.ModEq

/-!
# Main Theorems and Discrepancy Counterexamples (`arXiv:2207.06230v1`)

Formalizes the main results of Mateusz Kula, *"Intersections of vertical lines with non-vertical
lines"* (`arXiv:2207.06230v1`), answering negatively P. Leonetti's question (`main.tex:58, 61-64`):

1. **Explicit `n = 7` construction (`main.tex:73-80`)**: `heptagon_dual_vertical_inter_sizes`
   constructs a family `F` of `7` non-vertical, pairwise non-parallel, non-concurrent lines
   (obtained by dualizing a rotated regular heptagon) such that every vertical line intersects
   `⋃ l ∈ F, l` in `4` or `7` points, and hence never in `6 = 7 - 1` or `5 = 7 - 2` points.
2. **General Main Theorem for `n ≥ 7` (`main.tex:95-100`)**:
   `exists_nonVertical_family_avoiding_subone_subtwo` constructs, for every `n ≥ 7`, a family `F`
   of `n` non-vertical, pairwise non-parallel, non-concurrent lines such that no vertical line
   contains `n - 1` or `n - 2` points of `⋃ l ∈ F, l`.
3. **Discrepancy verification (`main.tex:91`)**: `regPoly_odd_erratum_all` (all `k ≥ 1`, for both
   unit and general regular `(2k + 1)`-gons), `regPoly_odd_erratum_heptagon` (`k = 3, n = 7`), and
   `regPoly_odd_erratum_triangle` (`k = 1, n = 3`) formally refute the preprint's typographical
   claim `I(q₁, ..., q_{2k+1}) = {k, 2k + 1}` (the true value is `{k + 1, 2k + 1}`, proved in
   `parallelCoverSizes_regPoly_odd` and `parallelCoverSizes_generalRegPoly_odd`).
4. **Pinchasi's Theorem 2.1 (`main.tex:102-103`)**: `pinchasi_parallelCoverSizes_lower_bound`
   recalls `EuclideanGeometry.pinchasi_parallel_cover_lower_bound`, showing that for every finite
   non-collinear planar set `Q`, `parallelCoverSizes Q \ {Q.card}` is nonempty and has maximum at
   least `(Q.card + 1) / 2`.

## Main declarations

- `Papers.«arxiv-2207.06230».exists_dual_family_of_parallelCoverSizes`: general reduction from a
  finite non-collinear planar set `Q₀` with parallel-cover sizes `parallelCoverSizes Q₀` to a
  dual family `F` of `Q₀.card` non-vertical, pairwise non-parallel, non-concurrent lines whose
  vertical-line intersection counts lie in `parallelCoverSizes Q₀` (`main.tex:98-100`).
- `Papers.«arxiv-2207.06230».heptagon_dual_vertical_inter_sizes`: explicit `n = 7` negative
  answer to Leonetti's question (`main.tex:73-80`).
- `Papers.«arxiv-2207.06230».exists_nonVertical_family_avoiding_subone_subtwo`: Main Theorem for
  all `n ≥ 7` (`main.tex:95-97`).
- `Papers.«arxiv-2207.06230».regPoly_odd_erratum_all`,
  `Papers.«arxiv-2207.06230».regPoly_odd_erratum_heptagon`,
  `Papers.«arxiv-2207.06230».regPoly_odd_erratum_triangle`: counterexamples to the typographical
  set `{k, 2k + 1}` in `main.tex:91`.
- `Papers.«arxiv-2207.06230».pinchasi_parallelCoverSizes_lower_bound`: Pinchasi's Theorem 2.1 lower
  bound on `parallelCoverSizes Q \ {Q.card}` (`main.tex:102-103`).

## Source correspondence

- `main.tex:73-80`: `heptagon_dual_vertical_inter_sizes`.
- `main.tex:91`: `regPoly_odd_erratum_all`, `regPoly_odd_erratum_heptagon`,
  `regPoly_odd_erratum_triangle`.
- `main.tex:95-100`: `exists_dual_family_of_parallelCoverSizes`,
  `exists_nonVertical_family_avoiding_subone_subtwo`.
- `main.tex:102-103`: `pinchasi_parallelCoverSizes_lower_bound`.

## Formalization notes

- At `main.tex:91` (item (2)), the preprint writes $I(q_1,\ldots,q_n)=\{k,2k+1\}$ for $n=2k+1$,
  which should be $\{k+1,2k+1\}$ (see `Papers/arxiv-2207.06230/README.md` `## Formalization Notes`).
  Both the `n = 7` construction and the `n ≥ 7` Main Theorem hold unconditionally with the
  corrected set `{k + 1, 2k + 1}`.
-/

public section

namespace Papers.arxiv_2207_06230

private lemma not_collinear_map_affineEquiv {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    ¬ Collinear ℝ ((Q.map e.toEquiv.toEmbedding : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  intro hcol
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hv⟩ := hcol
  refine ⟨e.symm p₀, e.symm.linear v, fun q hq ↦ ?_⟩
  have hq_img : e q ∈ (Q.map e.toEquiv.toEmbedding : Finset (ℝ × ℝ)) :=
    Finset.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨r, hr⟩ := hv (e q) hq_img
  refine ⟨r, ?_⟩
  have h1 := congrArg e.symm hr
  rw [AffineEquiv.symm_apply_apply, AffineEquiv.map_vadd, LinearEquiv.map_smul] at h1
  exact h1

/-- Reduction step (`main.tex:98-100`): for any finite non-collinear set `Q₀ : Finset (ℝ × ℝ)`,
rotating `Q₀` so that no two points share an `x`-coordinate and applying `dualLine` yields a
family `F` of `Q₀.card` non-vertical, pairwise non-parallel, non-concurrent lines such that
every vertical line meets `⋃ l ∈ F, l` in finitely many points, with count in
`parallelCoverSizes Q₀`. -/
theorem exists_dual_family_of_parallelCoverSizes {Q₀ : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q₀ : Set (ℝ × ℝ))) :
    ∃ F : Finset PlaneLine,
      F.card = Q₀.card ∧
      (∀ l ∈ F, ¬ IsVertical l) ∧
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ¬ AffineSubspace.Parallel l₁.1 l₂.1) ∧
      (⋂ l ∈ F, (l : Set (ℝ × ℝ))) = ∅ ∧
      (∀ L : PlaneLine, IsVertical L →
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).Finite ∧
        ((L : Set (ℝ × ℝ)) ∩
          (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ∈ parallelCoverSizes Q₀) := by
  obtain ⟨e, _, _, hinj⟩ := exists_orthogonal_injOn_fst Q₀
  let Q : Finset (ℝ × ℝ) := Q₀.map e.toEquiv.toEmbedding
  have hQ_card : Q.card = Q₀.card := Finset.card_map _
  have hQ_nc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ)) := not_collinear_map_affineEquiv hnc e
  have hQ_sizes : parallelCoverSizes Q = parallelCoverSizes Q₀ :=
    parallelCoverSizes_map_affineEquiv e Q₀
  obtain ⟨hcard, hnonvert, hnonpar⟩ := dualLine_map_card_and_pairwise_nonparallel hinj
  refine ⟨Q.map dualLineEmb, hcard.trans hQ_card, hnonvert, hnonpar,
    dualLine_map_iInter_eq_empty hQ_nc, ?_⟩
  rintro L ⟨A, rfl⟩
  refine ⟨verticalLine_inter_biUnion_finite hnonvert A, ?_⟩
  rw [← hQ_sizes, mem_parallelCoverSizes_iff_exists_vertical_inter hinj]
  exact ⟨A, rfl⟩

/-- Explicit `n = 7` construction (`main.tex:73-80`): there exists a family `F` of `7`
non-vertical, pairwise non-parallel, non-concurrent lines such that every vertical line meets
`⋃ l ∈ F, l` in finitely many points with count `4` or `7`, and hence never in `6 = 7 - 1` or
`5 = 7 - 2` points. -/
theorem heptagon_dual_vertical_inter_sizes :
    ∃ F : Finset PlaneLine,
      F.card = 7 ∧
      (∀ l ∈ F, ¬ IsVertical l) ∧
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ¬ AffineSubspace.Parallel l₁.1 l₂.1) ∧
      (⋂ l ∈ F, (l : Set (ℝ × ℝ))) = ∅ ∧
      (∀ L : PlaneLine, IsVertical L →
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).Finite ∧
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ∈ ({4, 7} : Set ℕ)) ∧
      (∀ L : PlaneLine, IsVertical L →
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).Finite ∧
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ≠ 6 ∧
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ≠ 5) := by
  have hcard7 : (regPolyVertices 7).card = 7 := regPolyVertices_card (by omega)
  have hnc7 : ¬ Collinear ℝ (regPolyVertices 7 : Set (ℝ × ℝ)) :=
    regPolyVertices_not_collinear (by omega)
  obtain ⟨F, hF_card, hF_nv, hF_np, hF_empty, hF_inter⟩ :=
    exists_dual_family_of_parallelCoverSizes hnc7
  rw [hcard7] at hF_card
  rw [parallelCoverSizes_regPoly_heptagon] at hF_inter
  refine ⟨F, hF_card, hF_nv, hF_np, hF_empty, hF_inter, fun L hL ↦ ?_⟩
  obtain ⟨hfin, hmem⟩ := hF_inter L hL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact ⟨hfin, by omega, by omega⟩

/-- Main Theorem (`main.tex:95-97`): for every `n ≥ 7`, there exists a family `F` of `n`
non-vertical, pairwise non-parallel, non-concurrent lines such that every vertical line meets
`⋃ l ∈ F, l` in finitely many points, and never in `n - 1` or `n - 2` points. (For `n = 7` this
uses the uncentered regular heptagon with spectrum `{4, 7}`; for `n ≥ 8`, `k = ⌊n / 4⌋ ≥ 2`, so
the four families from items `(1)`, `(3)`, and `(4)` avoid both `n - 1` and `n - 2`.) -/
theorem exists_nonVertical_family_avoiding_subone_subtwo {n : ℕ} (hn : 7 ≤ n) :
    ∃ F : Finset PlaneLine,
      F.card = n ∧
      (∀ l ∈ F, ¬ IsVertical l) ∧
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ¬ AffineSubspace.Parallel l₁.1 l₂.1) ∧
      (⋂ l ∈ F, (l : Set (ℝ × ℝ))) = ∅ ∧
      (∀ L : PlaneLine, IsVertical L →
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).Finite ∧
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ≠ n - 1 ∧
        ((L : Set (ℝ × ℝ)) ∩ (⋃ l ∈ F, (l : Set (ℝ × ℝ)))).ncard ≠ n - 2) := by
  by_cases hn7 : n = 7
  · subst hn7
    obtain ⟨F, h1, h2, h3, h4, _, h6⟩ := heptagon_dual_vertical_inter_sizes
    exact ⟨F, h1, h2, h3, h4, h6⟩
  · have hn8 : 8 ≤ n := by omega
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · let k : ℕ := n / 4
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hn_eq : n = 2 * (2 * k) := by dsimp [k]; omega
      obtain ⟨F, hF_card, hF_nv, hF_np, hF_empty, hF_inter⟩ :=
        exists_dual_family_of_parallelCoverSizes
          (regPolyVertices_not_collinear (n := 2 * (2 * k)) (by omega))
      rw [regPolyVertices_card (by omega), ← hn_eq] at hF_card
      rw [parallelCoverSizes_regPoly_even (k := 2 * k) (by omega), ← hn_eq] at hF_inter
      refine ⟨F, hF_card, hF_nv, hF_np, hF_empty, fun L hL ↦ ?_⟩
      obtain ⟨hfin, hmem⟩ := hF_inter L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      dsimp [k] at hmem
      exact ⟨hfin, by omega, by omega⟩
    · let k : ℕ := n / 4
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hn_eq : n = 4 * k + 1 := by dsimp [k]; omega
      have hnc : ¬ Collinear ℝ (centeredRegPolyVertices (4 * k) : Set (ℝ × ℝ)) := fun hcol ↦
        regPolyVertices_not_collinear (n := 4 * k) (by omega)
          (hcol.subset (regPolyVertices_subset_centeredRegPolyVertices (4 * k)))
      obtain ⟨F, hF_card, hF_nv, hF_np, hF_empty, hF_inter⟩ :=
        exists_dual_family_of_parallelCoverSizes hnc
      rw [centeredRegPolyVertices_card (by omega), ← hn_eq] at hF_card
      rw [parallelCoverSizes_centeredRegPoly_fourMul (k := k) (by omega), ← hn_eq] at hF_inter
      refine ⟨F, hF_card, hF_nv, hF_np, hF_empty, fun L hL ↦ ?_⟩
      obtain ⟨hfin, hmem⟩ := hF_inter L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      dsimp [k] at hmem
      exact ⟨hfin, by omega, by omega⟩
    · let k : ℕ := n / 4
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hn_eq : n = 2 * (2 * k + 1) := by dsimp [k]; omega
      obtain ⟨F, hF_card, hF_nv, hF_np, hF_empty, hF_inter⟩ :=
        exists_dual_family_of_parallelCoverSizes
          (regPolyVertices_not_collinear (n := 2 * (2 * k + 1)) (by omega))
      rw [regPolyVertices_card (by omega), ← hn_eq] at hF_card
      rw [parallelCoverSizes_regPoly_even (k := 2 * k + 1) (by omega), ← hn_eq] at hF_inter
      refine ⟨F, hF_card, hF_nv, hF_np, hF_empty, fun L hL ↦ ?_⟩
      obtain ⟨hfin, hmem⟩ := hF_inter L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      dsimp [k] at hmem
      exact ⟨hfin, by omega, by omega⟩
    · let k : ℕ := n / 4
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hn_eq : n = 4 * k + 3 := by dsimp [k]; omega
      have hnc : ¬ Collinear ℝ (centeredRegPolyVertices (4 * k + 2) : Set (ℝ × ℝ)) := fun hcol ↦
        regPolyVertices_not_collinear (n := 4 * k + 2) (by omega)
          (hcol.subset (regPolyVertices_subset_centeredRegPolyVertices (4 * k + 2)))
      obtain ⟨F, hF_card, hF_nv, hF_np, hF_empty, hF_inter⟩ :=
        exists_dual_family_of_parallelCoverSizes hnc
      have hcard_eq : (4 * k + 2) + 1 = n := by dsimp [k]; omega
      rw [centeredRegPolyVertices_card (by omega), hcard_eq] at hF_card
      rw [parallelCoverSizes_centeredRegPoly_fourMulAddTwo (k := k) (by omega),
        ← hn_eq] at hF_inter
      refine ⟨F, hF_card, hF_nv, hF_np, hF_empty, fun L hL ↦ ?_⟩
      obtain ⟨hfin, hmem⟩ := hF_inter L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      dsimp [k] at hmem
      exact ⟨hfin, by omega, by omega⟩

/-- General discrepancy counterexample (`main.tex:91`, all `k ≥ 1`, `n = 2k + 1`): for both unit
and general regular `(2k + 1)`-gons (`0 < r`), `k ∉ I(Q)` (contrary to the preprint's typographical
formula `{k, 2k + 1}`, as the true spectrum is `{k + 1, 2k + 1}`). -/
theorem regPoly_odd_erratum_all {k : ℕ} (hk : 1 ≤ k) :
    k ∉ parallelCoverSizes (regPolyVertices (2 * k + 1)) ∧
    ∀ (c : ℝ × ℝ) {r : ℝ} (θ₀ : ℝ), 0 < r →
      k ∉ parallelCoverSizes (generalRegPolyVertices c r θ₀ (2 * k + 1)) := by
  refine ⟨?_, fun c r θ₀ hr ↦ ?_⟩
  · rw [parallelCoverSizes_regPoly_odd hk]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rw [parallelCoverSizes_generalRegPoly_odd hr hk]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- Discrepancy counterexample (`main.tex:91`, `k = 3`, `n = 7`): for a regular heptagon, `3 ∉ I(Q)`
(contrary to the preprint's `I(q₁, ..., q_{2k+1}) = {k, 2k + 1}`, which gives `{3, 7}` instead of
`{4, 7}`). -/
theorem regPoly_odd_erratum_heptagon : 3 ∉ parallelCoverSizes (regPolyVertices 7) := by
  rw [parallelCoverSizes_regPoly_heptagon]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Discrepancy counterexample (`main.tex:91`, `k = 1`, `n = 3`): for an equilateral triangle,
`1 ∉ I(Q)` (no parallel family of size `1` can cover `3` non-collinear points; the true value is
`I(q₁, q₂, q₃) = {2, 3}`). -/
theorem regPoly_odd_erratum_triangle : 1 ∉ parallelCoverSizes (regPolyVertices 3) := by
  have h3 := parallelCoverSizes_regPoly_odd (k := 1) (by omega)
  norm_num at h3
  rw [h3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Pinchasi's Theorem 2.1 (`main.tex:102-103`): for every finite non-collinear set
`Q : Finset (ℝ × ℝ)`, `parallelCoverSizes Q \ {Q.card}` is nonempty and its maximum is at least
`(Q.card + 1) / 2`. -/
theorem pinchasi_parallelCoverSizes_lower_bound {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    ∃ k ∈ parallelCoverSizes Q \ {Q.card},
      (Q.card + 1) / 2 ≤ k ∧ ∀ m ∈ parallelCoverSizes Q \ {Q.card}, m ≤ k :=
  EuclideanGeometry.pinchasi_parallel_cover_lower_bound hnc

end Papers.arxiv_2207_06230

end
