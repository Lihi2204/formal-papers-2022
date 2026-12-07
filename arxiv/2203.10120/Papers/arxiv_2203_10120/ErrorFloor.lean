module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v2),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10120.DiagonalCodes
public import Papers.arxiv_2203_10120.StallBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zipper Codes: Error Floor Approximation and Tiled Diagonal Elimination

This module formalizes Subsections 5.5 and 5.6.1 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v2`):

1. **Error floor union bound and small-$p$ dominance**:
   - The union-bound expression `errorFloorUnionBound` (Eq. (3)) and size-grouped expression
     `errorFloorSizeBound` (Eq. (4)), the exact fiberwise grouping identity
     `errorFloorUnionBound_eq_sizeBound`, and the compiling counterexample
     `eq4_patternCount_discrepancy_fig13` showing that grouping Eq. (3) by stall-pattern size
     `ℓ` carries a multiplicity factor `ℓ` per stall pattern rather than the raw pattern count.
   - Dominant stall-pattern size predicate `IsDominantStallSize` and small-crossover-probability
     dominance of minimum-sized stall patterns `exists_pos_dominant_min_stall_size`.
2. **Bijection between minimal stall patterns and `(t + 2)`-cliques in a decoding window**:
   - `minStallPatternsInWindow` (the finite set of genuine `t`-stall patterns `S` of minimum size
     `2 * |S| = (t + 1)(t + 2)` whose affected rows lie in `{0, ..., M - 1}`),
     `cliqueToMinStallPattern`, and the exact cardinality equality
     `card_minStallPatternsInWindow_eq_cliques` for every bijective scattering zipper code.
3. **Eliminating small-sized stall patterns in tiled diagonal zipper codes**:
   - Exact simple-graph adjacency characterization `tiledDiagonalCode_zipperSimpleGraph_adj_iff`
     and Example 1 degree formula `example1_tiledDiagonalCode_one_degree` for arbitrary
     constituent codes `C` at `w = 1`.
   - Impossibility of stall patterns of size `(t + 1)(t + 2)/2` whenever `L ≤ t`
     (`no_min_stall_tiledDiagonalCode_of_le`).
   - Exact window enumeration `card_tiledDiagonalWindowCliques` and
     `card_minStallPatternsInWindow_tiledDiagonalCode` (Eq. (5)), together with the binomial upper
     bounds `card_tiledDiagonalWindowCliques_le` and
     `card_minStallPatternsInWindow_tiledDiagonalCode_le`.

## Main declarations

- `Papers.arxiv_2203_10120.errorFloorUnionBound`,
  `Papers.arxiv_2203_10120.errorFloorSizeBound`,
  `Papers.arxiv_2203_10120.errorFloorUnionBound_eq_sizeBound`,
  `Papers.arxiv_2203_10120.eq4_patternCount_discrepancy_fig13`,
  `Papers.arxiv_2203_10120.IsDominantStallSize`,
  `Papers.arxiv_2203_10120.exists_pos_dominant_min_stall_size`.
- `Papers.arxiv_2203_10120.windowCliques`,
  `Papers.arxiv_2203_10120.minStallPatternsInWindow`,
  `Papers.arxiv_2203_10120.card_minStallPatternsInWindow_eq_cliques`.
- `Papers.arxiv_2203_10120.tiledDiagonalCode_zipperSimpleGraph_adj_iff`,
  `Papers.arxiv_2203_10120.example1_tiledDiagonalCode_one_degree`,
  `Papers.arxiv_2203_10120.no_min_stall_tiledDiagonalCode_of_le`,
  `Papers.arxiv_2203_10120.tiledDiagonalWindowCliques`,
  `Papers.arxiv_2203_10120.card_tiledDiagonalWindowCliques`,
  `Papers.arxiv_2203_10120.card_minStallPatternsInWindow_tiledDiagonalCode`,
  `Papers.arxiv_2203_10120.card_tiledDiagonalWindowCliques_le`,
  `Papers.arxiv_2203_10120.card_minStallPatternsInWindow_tiledDiagonalCode_le`.

## Source correspondence

- `main.tex` (, lines 1048–1125,
  plus Example 1 degree specialization for arbitrary `C` at lines 827–840):
  - Section 5.5, Eq. (3) & Eq. (4):
    `errorFloorUnionBound`, `errorFloorSizeBound`, `errorFloorUnionBound_eq_sizeBound`,
    `eq4_patternCount_discrepancy_fig13`, `IsDominantStallSize`,
    `exists_pos_dominant_min_stall_size`.
  - Section 5.6.1 & Eq. (5):
    `minStallPatternsInWindow`, `card_minStallPatternsInWindow_eq_cliques`,
    `tiledDiagonalCode_zipperSimpleGraph_adj_iff`, `no_min_stall_tiledDiagonalCode_of_le`,
    `tiledDiagonalWindowCliques`, `card_tiledDiagonalWindowCliques`,
    `card_minStallPatternsInWindow_tiledDiagonalCode`, `card_tiledDiagonalWindowCliques_le`,
    `card_minStallPatternsInWindow_tiledDiagonalCode_le`.

## Formalization Notes
- `main.tex` lines 1068–1074: rewriting Eq. (3)
  $\frac{1}{Mm}\sum_{S\in\mathcal{S}} |S| p^{|S|}$ by grouping over stall-pattern sizes
  $\ell = |S|$ yields $\frac{1}{Mm}\sum_{\ell\in\mathcal{L}} (\ell \cdot A_\ell) p^\ell$, where
  $A_\ell = |\{S \in \mathcal{S} : |S| = \ell\}|$, so $N_\ell$ equals $\ell A_\ell$ (erroneous
  bit occurrences) rather than the pattern count $A_\ell$ stated at line 1073. Disproved on
  `fig13MinStallPattern` in `eq4_patternCount_discrepancy_fig13` and repaired in
  `errorFloorUnionBound_eq_sizeBound`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function ZipperCode
open scoped Graph

/-! ### Error Floor Approximation and Dominant Stall Pattern Size -/

/-- Union-bound error floor estimate over a finite family `S_set` of stall patterns in an
`M × m` decoding window: `(∑ S ∈ S_set, |S| * p ^ |S|) / (M * m)`. -/
noncomputable def errorFloorUnionBound {Z : ZipperCode} (M m : ℕ)
    (S_set : Finset (Finset Z.RealPos)) (p : ℝ) : ℝ :=
  (∑ S ∈ S_set, (S.card : ℝ) * p ^ S.card) / ((M : ℝ) * m)

/-- Size-grouped error floor estimate over a finite set `L` of stall-pattern sizes with
weights `N : ℕ → ℝ`: `(∑ ℓ ∈ L, N ℓ * p ^ ℓ) / (M * m)`. -/
noncomputable def errorFloorSizeBound (M m : ℕ) (L : Finset ℕ) (N : ℕ → ℝ) (p : ℝ) : ℝ :=
  (∑ ℓ ∈ L, N ℓ * p ^ ℓ) / ((M : ℝ) * m)

theorem errorFloorUnionBound_def {Z : ZipperCode} (M m : ℕ)
    (S_set : Finset (Finset Z.RealPos)) (p : ℝ) :
    errorFloorUnionBound M m S_set p =
      (∑ S ∈ S_set, (S.card : ℝ) * p ^ S.card) / ((M : ℝ) * m) := rfl

theorem errorFloorSizeBound_def (M m : ℕ) (L : Finset ℕ) (N : ℕ → ℝ) (p : ℝ) :
    errorFloorSizeBound M m L N p = (∑ ℓ ∈ L, N ℓ * p ^ ℓ) / ((M : ℝ) * m) := rfl

/-- Exact fiberwise grouping identity: grouping `errorFloorUnionBound` over
`L = S_set.image Finset.card` yields `errorFloorSizeBound` with bit-error weight
`N ℓ = ℓ * #{S ∈ S_set | S.card = ℓ}`. -/
theorem errorFloorUnionBound_eq_sizeBound {Z : ZipperCode} (M m : ℕ)
    (S_set : Finset (Finset Z.RealPos)) (p : ℝ) :
    errorFloorUnionBound M m S_set p =
      errorFloorSizeBound M m (S_set.image Finset.card)
        (fun ℓ ↦ (ℓ : ℝ) * (#(S_set.filter fun S ↦ S.card = ℓ) : ℝ)) p := by
  classical
  rw [errorFloorUnionBound_def, errorFloorSizeBound_def]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := S_set.image Finset.card)
    (fun _ hS ↦ Finset.mem_image_of_mem _ hS)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hfiber : ∑ S ∈ S_set with S.card = ℓ, (S.card : ℝ) * p ^ S.card =
      ∑ _ ∈ S_set.filter (fun S ↦ S.card = ℓ), (ℓ : ℝ) * p ^ ℓ :=
    Finset.sum_congr rfl fun S hS ↦ by
      have hcard : S.card = ℓ := (Finset.mem_filter.mp hS).2
      rw [hcard]
  rw [hfiber, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Counterexample showing that if `N ℓ` in `errorFloorSizeBound` is taken to be the unweighted
pattern count `#{S ∈ S_set | S.card = ℓ}` (rather than `ℓ * #{S ∈ S_set | S.card = ℓ}`),
`errorFloorSizeBound` disagrees with `errorFloorUnionBound` on `{fig13MinStallPattern}` for every
`M, m > 0` and `p > 0`. -/
theorem eq4_patternCount_discrepancy_fig13 {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    {p : ℝ} (hp : 0 < p) :
    let S_set : Finset (Finset (tiledDiagZipper 3).RealPos) := {fig13MinStallPattern}
    errorFloorUnionBound M m S_set p ≠
      errorFloorSizeBound M m (S_set.image Finset.card)
        (fun ℓ ↦ (#(S_set.filter fun S ↦ S.card = ℓ) : ℝ)) p := by
  classical
  dsimp only
  have hcard : fig13MinStallPattern.card = 6 := fig13_min_stall_witness.1
  have hMm_ne : ((M : ℝ) * m) ≠ 0 := by positivity
  have hp6_pos : (0 : ℝ) < p ^ 6 := pow_pos hp 6
  have hfilt : ({fig13MinStallPattern} : Finset (Finset (tiledDiagZipper 3).RealPos)).filter
      (fun S ↦ S.card = fig13MinStallPattern.card) = {fig13MinStallPattern} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; rfl
  rw [errorFloorUnionBound_def, errorFloorSizeBound_def, Finset.sum_singleton,
    Finset.image_singleton, Finset.sum_singleton, hfilt, Finset.card_singleton, hcard]
  norm_num
  intro heq
  have hmul := (div_left_inj₀ hMm_ne).mp heq
  linarith

/-- A stall-pattern size `ℓStar ∈ L` is dominant at crossover probability `p` if its contribution
`N ℓStar * p ^ ℓStar` is at least `N ℓ * p ^ ℓ` for every `ℓ ∈ L`. -/
def IsDominantStallSize (L : Finset ℕ) (N : ℕ → ℝ) (p : ℝ) (ℓStar : ℕ) : Prop :=
  ℓStar ∈ L ∧ ∀ ℓ ∈ L, N ℓ * p ^ ℓ ≤ N ℓStar * p ^ ℓStar

theorem isDominantStallSize_def (L : Finset ℕ) (N : ℕ → ℝ) (p : ℝ) (ℓStar : ℕ) :
    IsDominantStallSize L N p ℓStar =
      (ℓStar ∈ L ∧ ∀ ℓ ∈ L, N ℓ * p ^ ℓ ≤ N ℓStar * p ^ ℓStar) := rfl

/-- For sufficiently small crossover probability `p > 0`, the minimum stall-pattern size
`ℓStar = L.min' hL` is dominant whenever `N ℓStar > 0` and `N ℓ ≥ 0` on `L`. -/
theorem exists_pos_dominant_min_stall_size (L : Finset ℕ) (hL : L.Nonempty)
    (N : ℕ → ℝ) (hN_nonneg : ∀ ℓ ∈ L, 0 ≤ N ℓ) (hN_min : 0 < N (L.min' hL)) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p < p₀ → IsDominantStallSize L N p (L.min' hL) := by
  let ℓStar := L.min' hL
  let B : ℝ := 1 + ∑ ℓ ∈ L, N ℓ
  have hsum_nonneg : 0 ≤ ∑ ℓ ∈ L, N ℓ := Finset.sum_nonneg hN_nonneg
  have hB_ge_one : 1 ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  refine ⟨min (1 / 2) (N ℓStar / B), lt_min (by norm_num) (div_pos hN_min hB_pos), ?_⟩
  intro p hp_pos hp_lt
  have hp_lt_half : p < 1 / 2 := lt_of_lt_of_le hp_lt (min_le_left _ _)
  have hp_le_one : p ≤ 1 := by linarith
  have hp_lt_div : p < N ℓStar / B := lt_of_lt_of_le hp_lt (min_le_right _ _)
  have hpB_le : p * B ≤ N ℓStar := le_of_lt ((lt_div_iff₀ hB_pos).mp hp_lt_div)
  refine ⟨Finset.min'_mem L hL, fun ℓ hℓ ↦ ?_⟩
  have hmin_le : ℓStar ≤ ℓ := Finset.min'_le L ℓ hℓ
  rcases eq_or_lt_of_le hmin_le with rfl | hlt
  · exact le_rfl
  · have hsucc_le : ℓStar + 1 ≤ ℓ := hlt
    have hpow_le : p ^ ℓ ≤ p ^ (ℓStar + 1) :=
      pow_le_pow_of_le_one hp_pos.le hp_le_one hsucc_le
    have hNℓ_le : N ℓ ≤ B := by
      have hsingle := Finset.single_le_sum hN_nonneg hℓ
      dsimp only [B]; linarith
    have hpStar_nonneg : 0 ≤ p ^ ℓStar := pow_nonneg hp_pos.le _
    calc N ℓ * p ^ ℓ
        ≤ N ℓ * p ^ (ℓStar + 1) := mul_le_mul_of_nonneg_left hpow_le (hN_nonneg ℓ hℓ)
      _ = (N ℓ * p) * p ^ ℓStar := by rw [pow_succ]; ring
      _ ≤ (B * p) * p ^ ℓStar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNℓ_le hp_pos.le) hpStar_nonneg
      _ = (p * B) * p ^ ℓStar := by ring
      _ ≤ N ℓStar * p ^ ℓStar := mul_le_mul_of_nonneg_right hpB_le hpStar_nonneg

/-! ### Window Minimal Stall Patterns vs. `(t + 2)`-Cliques -/

/-- Ambient finite set of real buffer positions in the first `M` rows `{0, ..., M - 1}` of `Z`. -/
noncomputable def windowRealPositions (Z : ZipperCode) (M : ℕ) : Finset Z.RealPos := by
  classical
  exact (Finset.range M).biUnion fun r ↦
    (Finset.univ.filter fun c : Fin (Z.rowLen r) ↦ c ∉ Z.virtualPos r).attach.image
      fun c ↦ Subtype.mk (⟨r, c.1⟩ : Σ i : ℕ, Fin (Z.rowLen i))
        (by
          have hc := c.2
          rw [Finset.mem_filter] at hc
          exact hc.2)

@[simp]
theorem mem_windowRealPositions (Z : ZipperCode) (M : ℕ) (e : Z.RealPos) :
    e ∈ windowRealPositions Z M ↔ e.1.1 < M := by
  classical
  simp only [windowRealPositions, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨r, hr, c, _, heq⟩
    have hr_eq : e.1.1 = r := congrArg (fun x : Z.RealPos ↦ x.1.1) heq.symm
    omega
  · intro hlt
    exact ⟨e.1.1, hlt, e.1.2, e.2, by ext <;> rfl⟩

/-- The finite set of `(t + 2)`-cliques of `zipperSimpleGraph Z` contained in `{0, ..., M - 1}`. -/
noncomputable def windowCliques (Z : ZipperCode) (M t : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range M).powersetCard (t + 2)).filter fun K ↦
    (zipperSimpleGraph Z).IsNClique (t + 2) K

@[simp]
theorem mem_windowCliques (Z : ZipperCode) (M t : ℕ) (K : Finset ℕ) :
    K ∈ windowCliques Z M t ↔
      (∀ u ∈ K, u < M) ∧ (zipperSimpleGraph Z).IsNClique (t + 2) K := by
  classical
  simp only [windowCliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_range]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hsub, hcl⟩ ↦ ⟨⟨hsub, hcl.2⟩, hcl⟩⟩

/-- The finite set of genuine `t`-stall patterns `S` of minimum size `2 * |S| = (t + 1)(t + 2)`
whose affected rows `π(S^*)` all lie in the `M`-row decoding window `{0, ..., M - 1}`. -/
noncomputable def minStallPatternsInWindow (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (M t : ℕ) : Finset (Finset Z.RealPos) := by
  classical
  exact ((windowRealPositions Z M).powerset).filter fun S ↦
    (∀ i ∈ affectedRows Z hbij S, i < M) ∧
      IsStallPattern Z hbij t S ∧
      2 * S.card = (t + 1) * (t + 2)

@[simp]
theorem mem_minStallPatternsInWindow (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (M t : ℕ) (S : Finset Z.RealPos) :
    S ∈ minStallPatternsInWindow Z hbij M t ↔
      (∀ i ∈ affectedRows Z hbij S, i < M) ∧
        IsStallPattern Z hbij t S ∧
        2 * S.card = (t + 1) * (t + 2) := by
  classical
  simp only [minStallPatternsInWindow, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    mem_windowRealPositions]
  refine ⟨fun h ↦ h.2, fun ⟨haff, hst, hcard⟩ ↦ ⟨fun e he ↦ ?_, haff, hst, hcard⟩⟩
  exact haff e.1.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))

private lemma two_mul_card_filter_lt_ef (K : Finset ℕ) :
    2 * #((K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.1 < p.2) = K.card * K.card - K.card := by
  let P := (K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  have hswap : P.image Prod.swap = (K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.2 < p.1 := by
    ext ⟨x, y⟩; simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hab⟩
    · rintro ⟨⟨hx, hy⟩, hyx⟩
      exact ⟨y, x, ⟨⟨hy, hx⟩, hyx⟩, rfl, rfl⟩
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left, hswap]; rintro ⟨x, y⟩ h1 h2
    simp only [P, Finset.mem_filter] at h1 h2; omega
  have hunion : P ∪ P.image Prod.swap = K.offDiag := by
    rw [hswap]; ext ⟨x, y⟩
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simp only [hx, hy, true_and]; omega
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  have hoff := K.offDiag_card
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective P Prod.swap_injective, ← two_mul] at hoff
  exact hoff

/-- The affected rows `π(S^*)` of any minimum-size `t`-stall pattern `S`
(`2 * |S| = (t + 1)(t + 2)`) in a bijective scattering zipper code form a `(t + 2)`-clique in
`zipperSimpleGraph Z`. -/
theorem min_stall_affectedRows_isClique (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) {t : ℕ} {S : Finset Z.RealPos}
    (hstall : IsStallPattern Z hbij t S) (hcard : 2 * S.card = (t + 1) * (t + 2)) :
    (zipperSimpleGraph Z).IsNClique (t + 2) (affectedRows Z hbij S) := by
  classical
  let K := affectedRows Z hbij S
  let G_S := errorSimpleGraph Z hbij S
  obtain ⟨⟨e₀, he₀⟩, hdeg⟩ := hstall
  have hv₀ : e₀.1.1 ∈ K := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀)
  have hsum_le : (t + 1) * K.card ≤ 2 * S.card := by
    calc (t + 1) * K.card
        = ∑ _ ∈ K, (t + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ K, rowErrorCount Z hbij S i := Finset.sum_le_sum hdeg
      _ = 2 * S.card := sum_rowErrorCount_affectedRows Z hbij S
  have hK_ge : t + 2 ≤ K.card := by
    have hsub : insert e₀.1.1 (G_S.neighborFinset e₀.1.1) ⊆ K := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwN
      · exact hv₀
      · exact (errorSimpleGraph_adj_mem_affectedRows
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hwN)).2
    have hv_deg : t + 1 ≤ G_S.degree e₀.1.1 := by
      rw [errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S e₀.1.1]
      exact hdeg e₀.1.1 hv₀
    calc t + 2 = (t + 1) + 1 := by omega
      _ ≤ #(G_S.neighborFinset e₀.1.1) + 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      _ = #(insert e₀.1.1 (G_S.neighborFinset e₀.1.1)) :=
          (Finset.card_insert_of_notMem (G_S.notMem_neighborFinset_self _)).symm
      _ ≤ K.card := Finset.card_le_card hsub
  have hK_card : K.card = t + 2 := le_antisymm
    (Nat.le_of_mul_le_mul_left (hsum_le.trans hcard.le) (Nat.succ_pos t)) hK_ge
  refine ⟨fun u hu v hv huv ↦ ?_, hK_card⟩
  have hN_sub : G_S.neighborFinset u ⊆ K.erase u := fun w hw ↦ by
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm, (errorSimpleGraph_adj_mem_affectedRows hadj).2⟩
  have hN_card : (K.erase u).card ≤ #(G_S.neighborFinset u) := by
    rw [Finset.card_erase_of_mem hu, hK_card, SimpleGraph.card_neighborFinset_eq_degree,
      errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S u]
    have h1 := hdeg u hu; omega
  have hN_eq : G_S.neighborFinset u = K.erase u := Finset.eq_of_subset_of_card_le hN_sub hN_card
  exact errorSimpleGraph_le_zipperSimpleGraph Z hbij hsc S
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (hN_eq ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩))

/-- A minimum-size `t`-stall pattern (`2 * |S| = (t + 1)(t + 2)`) in a bijective scattering zipper
code is uniquely determined by its affected rows `affectedRows Z hbij S`. -/
theorem min_stall_eq_of_affectedRows_eq (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) {t : ℕ} {S₁ S₂ : Finset Z.RealPos}
    (hst₁ : IsStallPattern Z hbij t S₁) (hc₁ : 2 * S₁.card = (t + 1) * (t + 2))
    (hst₂ : IsStallPattern Z hbij t S₂) (hc₂ : 2 * S₂.card = (t + 1) * (t + 2))
    (haff : affectedRows Z hbij S₁ = affectedRows Z hbij S₂) :
    S₁ = S₂ := by
  have hsimp := zipperMultigraph_simple Z hbij hsc
  have hK₁ := min_stall_affectedRows_isClique Z hbij hsc hst₁ hc₁
  have hsub : S₁ ⊆ S₂ := by
    intro e he₁
    let u := e.1.1
    let v := (realPreimage hbij e.1.1 e.1.2 e.2).1
    have hu₁ : u ∈ affectedRows Z hbij S₁ :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₁)
    have hv₁ : v ∈ affectedRows Z hbij S₁ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₁)
    have huv : u ≠ v := zipperMultigraph_ne_of_isLink hsc.strictlyCausal
      ((zipperMultigraph_isLink Z hbij e u v).mpr (Or.inl ⟨rfl, rfl⟩))
    have hu₂ : u ∈ affectedRows Z hbij S₂ := haff ▸ hu₁
    have hv₂ : v ∈ affectedRows Z hbij S₂ := haff ▸ hv₁
    let G₂ := errorSimpleGraph Z hbij S₂
    let K₂ := affectedRows Z hbij S₂
    have hN_sub : G₂.neighborFinset u ⊆ K₂.erase u := fun w hw ↦ by
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm, (errorSimpleGraph_adj_mem_affectedRows hadj).2⟩
    have hN_card : (K₂.erase u).card ≤ #(G₂.neighborFinset u) := by
      rw [Finset.card_erase_of_mem hu₂, ← haff, hK₁.2,
        SimpleGraph.card_neighborFinset_eq_degree,
        errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S₂ u]
      have h1 := hst₂.2 u hu₂; omega
    have hN_eq : G₂.neighborFinset u = K₂.erase u :=
      Finset.eq_of_subset_of_card_le hN_sub hN_card
    have hadj₂ : G₂.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp
      (hN_eq ▸ Finset.mem_erase.mpr ⟨huv.symm, hv₂⟩)
    obtain ⟨_, f, hf₂, hlink_f⟩ := hadj₂
    have he_link : (zipperMultigraph Z hbij).IsLink e u v :=
      (zipperMultigraph_isLink Z hbij e u v).mpr (Or.inl ⟨rfl, rfl⟩)
    have hf_link : (zipperMultigraph Z hbij).IsLink f u v :=
      (zipperMultigraph_isLink Z hbij f u v).mpr hlink_f
    rwa [hsimp.eq_of_isLink he_link hf_link]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- For a bijective scattering zipper code, the number of minimal `t`-stall patterns of size
`(t + 1)(t + 2) / 2` whose affected rows lie in `{0, ..., M - 1}` equals the number of
`(t + 2)`-cliques of `zipperSimpleGraph Z` in `{0, ..., M - 1}`. -/
theorem card_minStallPatternsInWindow_eq_cliques (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (M t : ℕ) :
    (minStallPatternsInWindow Z hbij M t).card = (windowCliques Z M t).card := by
  classical
  refine Finset.card_bij (fun S _ ↦ affectedRows Z hbij S)
    (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun K hK ↦ ?_)
  · obtain ⟨haff, hst, hcard⟩ := (mem_minStallPatternsInWindow Z hbij M t S).mp hS
    exact (mem_windowCliques Z M t _).mpr
      ⟨haff, min_stall_affectedRows_isClique Z hbij hsc hst hcard⟩
  · obtain ⟨_, hst₁, hc₁⟩ := (mem_minStallPatternsInWindow Z hbij M t S₁).mp hS₁
    obtain ⟨_, hst₂, hc₂⟩ := (mem_minStallPatternsInWindow Z hbij M t S₂).mp hS₂
    exact min_stall_eq_of_affectedRows_eq Z hbij hsc hst₁ hc₁ hst₂ hc₂ heq
  · obtain ⟨hKM, hclique, hKcard⟩ := (mem_windowCliques Z M t K).mp hK
    let P := (K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
    have hadj_P : ∀ p ∈ P, ∃ e : Z.RealPos, (zipperMultigraph Z hbij).IsLink e p.1 p.2 := by
      intro p hp
      obtain ⟨hpK, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpK
      exact (zipperSimpleGraph_adj_iff_multigraph Z hbij hsc p.1 p.2).mp (hclique hp1 hp2 hlt.ne)
    let S : Finset Z.RealPos := P.attach.image fun p ↦ (hadj_P p.1 p.2).choose
    have hS_inj : Function.Injective (fun p : P ↦ (hadj_P p.1 p.2).choose) := by
      rintro ⟨⟨u₁, v₁⟩, hp₁⟩ ⟨⟨u₂, v₂⟩, hp₂⟩ heq
      have hlink₁ := (hadj_P (u₁, v₁) hp₁).choose_spec
      have hlink₂ := (hadj_P (u₂, v₂) hp₂).choose_spec
      dsimp only at heq; rw [heq] at hlink₁
      rcases hlink₁.eq_and_eq_or_eq_and_eq hlink₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2)
          (lt_irrefl _)
    have htwo_mul : 2 * S.card = (t + 1) * (t + 2) := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_attach,
        two_mul_card_filter_lt_ef K, hKcard]
      zify [show t + 2 ≤ (t + 2) * (t + 2) by nlinarith]; ring
    have hS_ne : S.Nonempty := by
      rw [← Finset.card_pos]
      have hpos : 0 < (t + 1) * (t + 2) := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos (t + 1))
      omega
    have haff_sub : affectedRows Z hbij S ⊆ K := fun i hi ↦ by
      rw [mem_affectedRows] at hi
      rcases hi with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
      · obtain ⟨⟨⟨u, v⟩, hp⟩, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hlink := (hadj_P (u, v) hp).choose_spec; rw [zipperMultigraph_isLink] at hlink
        rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact h1 ▸ hu | exact h2 ▸ hv
    have hstall : IsStallPattern Z hbij t S := by
      refine ⟨hS_ne, fun u hu ↦ ?_⟩
      have huK : u ∈ K := haff_sub hu
      rw [← errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S u,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      have hK_erase_sub : K.erase u ⊆ (errorSimpleGraph Z hbij S).neighborFinset u := by
        intro v hv; obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
        rw [SimpleGraph.mem_neighborFinset, errorSimpleGraph_adj]; refine ⟨hvu.symm, ?_⟩
        rcases lt_or_gt_of_ne hvu.symm with huv | hvu_lt
        · have hp : (u, v) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huK, hvK⟩, huv⟩
          exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach P ⟨(u, v), hp⟩),
            (zipperMultigraph_isLink Z hbij _ u v).mp (hadj_P (u, v) hp).choose_spec⟩
        · have hp : (v, u) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvK, huK⟩, hvu_lt⟩
          exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach P ⟨(v, u), hp⟩),
            (zipperMultigraph_isLink Z hbij _ u v).mp (hadj_P (v, u) hp).choose_spec.symm⟩
      have hle := Finset.card_le_card hK_erase_sub
      rw [Finset.card_erase_of_mem huK, hKcard] at hle; omega
    have haff_card := (min_stall_affectedRows_isClique Z hbij hsc hstall htwo_mul).2
    have haff_eq : affectedRows Z hbij S = K :=
      Finset.eq_of_subset_of_card_le haff_sub (by omega)
    exact ⟨S, (mem_minStallPatternsInWindow Z hbij M t S).mpr
      ⟨fun i hi ↦ hKM i (haff_eq ▸ hi), hstall, htwo_mul⟩, haff_eq⟩

/-! ### Eliminating Small-Sized Stall Patterns: Tiled Diagonal Zipper Codes -/

/-- Exact adjacency characterization in `zipperSimpleGraph (tiledDiagonalCode w L ...)`: two
rows `u` and `v` are adjacent if and only if their tile-row indices `u / w` and `v / w` differ by
at least `1` and at most `L`. -/
theorem tiledDiagonalCode_zipperSimpleGraph_adj_iff (w L : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I)
    (u v : ℕ) :
    (zipperSimpleGraph (tiledDiagonalCode w L hw hL C I hI hAI)).Adj u v ↔
      (u / w < v / w ∧ v / w ≤ u / w + L) ∨ (v / w < u / w ∧ u / w ≤ v / w + L) := by
  have hinter_imp : ∀ a b : ℕ,
      (∃ j ∈ (tiledDiagonalCode w L hw hL C I hI hAI).virtualPos a,
        ((tiledDiagonalCode w L hw hL C I hI hAI).interleaver a j.1).1 = (b : ℤ)) →
      b / w < a / w ∧ a / w ≤ b / w + L := by
    rintro a b ⟨j, hj, heq⟩
    have hj_lt : j.1 < L * w := hj
    simp only [tiledDiagonalCode_interleaver] at heq
    have hs_lt : j.1 / w < L := Nat.div_lt_of_lt_mul (by rw [mul_comm w L]; exact hj_lt)
    have hdiv_b : ((b / w : ℕ) : ℤ) * w + (b % w : ℕ) = (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod' b w
    have hb_mod : ((b % w : ℕ) : ℤ) < w := by exact_mod_cast Nat.mod_lt b hw
    have hj_mod : ((j.1 % w : ℕ) : ℤ) < w := by exact_mod_cast Nat.mod_lt j.1 hw
    have hw_pos : (0 : ℤ) < w := by exact_mod_cast hw
    have hdiff : (((a / w : ℕ) : ℤ) - (j.1 / w : ℕ) - 1 - (b / w : ℕ)) * w =
        (b % w : ℕ) - (j.1 % w : ℕ) := by linarith
    have hq_zero : ((a / w : ℕ) : ℤ) - (j.1 / w : ℕ) - 1 - (b / w : ℕ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (((a / w : ℕ) : ℤ) - (j.1 / w : ℕ) - 1 - (b / w : ℕ)) * w ≤ -1 * w :=
          mul_le_mul_of_nonneg_right (by omega) hw_pos.le
        linarith
      · have h1 : 1 * (w : ℤ) ≤ (((a / w : ℕ) : ℤ) - (j.1 / w : ℕ) - 1 - (b / w : ℕ)) * w :=
          mul_le_mul_of_nonneg_right (by omega) hw_pos.le
        linarith
    have hq_nat : a / w = b / w + j.1 / w + 1 := by
      have h1 : ((a / w : ℕ) : ℤ) = ((b / w : ℕ) : ℤ) + ((j.1 / w : ℕ) : ℤ) + 1 := by linarith
      exact_mod_cast h1
    refine ⟨by rw [hq_nat, add_assoc]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _),
      by rw [hq_nat]; exact Nat.add_le_add_left hs_lt (b / w)⟩
  rw [zipperSimpleGraph_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact Or.inr (hinter_imp u v h1)
    · exact Or.inl (hinter_imp v u h2)
  · rintro (⟨huv, hvu⟩ | ⟨hvu, huv⟩)
    · refine ⟨fun h ↦ by subst h; exact lt_irrefl _ huv, Or.inr ?_⟩
      let qu := u / w; let qv := v / w
      change qu < qv at huv; change qv ≤ qu + L at hvu
      let s := qv - qu - 1
      have hs_lt : s < L := by dsimp only [s]; omega
      have hcol_lt_Lw : s * w + u % w < L * w := by
        have h1 : s * w + u % w < s * w + w := by have := Nat.mod_lt u hw; omega
        have h2 : s * w + w = (s + 1) * w := by ring
        have h3 : (s + 1) * w ≤ L * w := Nat.mul_le_mul_right w (by omega)
        omega
      have hcol_lt : s * w + u % w < 2 * L * w := by
        have : 2 * L * w = L * w + L * w := by ring
        omega
      refine ⟨⟨s * w + u % w, hcol_lt⟩, hcol_lt_Lw, ?_⟩
      simp only [tiledDiagonalCode_interleaver]
      have hdiv_col : (s * w + u % w) / w = s := by
        rw [Nat.mul_comm s w, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt u hw), add_zero]
      have hmod_col : (s * w + u % w) % w = u % w := by
        rw [Nat.mul_comm s w, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt u hw)]
      rw [hdiv_col, hmod_col]
      have hdiv_u : ((qu : ℕ) : ℤ) * w + (u % w : ℕ) = (u : ℤ) := by
        exact_mod_cast Nat.div_add_mod' u w
      have hs_eq : ((qv : ℕ) : ℤ) - (s : ℤ) - 1 = (qu : ℕ) := by dsimp only [s]; omega
      change (((qv : ℕ) : ℤ) - (s : ℤ) - 1) * w + (u % w : ℕ) = (u : ℤ)
      rw [hs_eq]; exact hdiv_u
    · refine ⟨fun h ↦ by subst h; exact lt_irrefl _ hvu, Or.inl ?_⟩
      let qu := u / w; let qv := v / w
      change qv < qu at hvu; change qu ≤ qv + L at huv
      let s := qu - qv - 1
      have hs_lt : s < L := by dsimp only [s]; omega
      have hcol_lt_Lw : s * w + v % w < L * w := by
        have h1 : s * w + v % w < s * w + w := by have := Nat.mod_lt v hw; omega
        have h2 : s * w + w = (s + 1) * w := by ring
        have h3 : (s + 1) * w ≤ L * w := Nat.mul_le_mul_right w (by omega)
        omega
      have hcol_lt : s * w + v % w < 2 * L * w := by
        have : 2 * L * w = L * w + L * w := by ring
        omega
      refine ⟨⟨s * w + v % w, hcol_lt⟩, hcol_lt_Lw, ?_⟩
      simp only [tiledDiagonalCode_interleaver]
      have hdiv_col : (s * w + v % w) / w = s := by
        rw [Nat.mul_comm s w, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt v hw), add_zero]
      have hmod_col : (s * w + v % w) % w = v % w := by
        rw [Nat.mul_comm s w, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt v hw)]
      rw [hdiv_col, hmod_col]
      have hdiv_v : ((qv : ℕ) : ℤ) * w + (v % w : ℕ) = (v : ℤ) := by
        exact_mod_cast Nat.div_add_mod' v w
      have hs_eq : ((qu : ℕ) : ℤ) - (s : ℤ) - 1 = (qv : ℕ) := by dsimp only [s]; omega
      change (((qu : ℕ) : ℤ) - (s : ℤ) - 1) * w + (v % w : ℕ) = (v : ℤ)
      rw [hs_eq]; exact hdiv_v

/-- In `tiledDiagonalCode 1 m` (`w = 1`, `m > 0`) with any constituent code `C` of length
`2 * m * 1`, every vertex `i ≥ m` has multigraph degree `2 * m`. -/
theorem example1_tiledDiagonalCode_one_degree (m : ℕ) (hm : 0 < m)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m * 1))) (I : Set (Fin (2 * m * 1)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m * 1) | j.1 < m * 1} ⊆ I)
    {i : ℕ} (hi : m ≤ i) :
    (zipperMultigraph (tiledDiagonalCode 1 m Nat.one_pos hm C I hI hAI)
      (isBijectiveInterleaver_tiledDiagonalCode 1 m Nat.one_pos hm C I hI hAI)).degree i =
      2 * m := by
  rw [zipperMultigraph_degree_eq]
  let Z := tiledDiagonalCode 1 m Nat.one_pos hm C I hI hAI
  have hempty :
      ({j : Fin (Z.rowLen i) |
        j ∈ Z.virtualPos i ∧ (Z.interleaver i j.1).1 < 0} :
          Set (Fin (Z.rowLen i))) = ∅ := by
    ext j
    simp only [Z, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      tiledDiagonalCode_virtualPos, tiledDiagonalCode_interleaver, Nat.div_one, Nat.mod_one]
    intro hjm
    change j.1 < m * 1 at hjm
    omega
  change Z.rowLen i -
    ({j : Fin (Z.rowLen i) | j ∈ Z.virtualPos i ∧ (Z.interleaver i j.1).1 < 0}).ncard = 2 * m
  rw [hempty, Set.ncard_empty, Nat.sub_zero]
  simp [Z]

/-- When `L ≤ t`, `tiledDiagonalCode w L` admits no `t`-stall pattern of minimum size
`(t + 1)(t + 2) / 2`. -/
theorem no_min_stall_tiledDiagonalCode_of_le (w L t : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I)
    (hLt : L ≤ t) :
    ¬ ∃ S : Finset (tiledDiagonalCode w L hw hL C I hI hAI).RealPos,
      IsStallPattern (tiledDiagonalCode w L hw hL C I hI hAI)
        (isBijectiveInterleaver_tiledDiagonalCode w L hw hL C I hI hAI) t S ∧
      2 * S.card = (t + 1) * (t + 2) := by
  rw [prop1_min_stall_iff_clique _ (isBijectiveInterleaver_tiledDiagonalCode w L hw hL C I hI hAI)
    (isScattering_tiledDiagonalCode w L hw hL C I hI hAI) t]
  rintro ⟨K, hclique, hcard⟩
  have hinj : Set.InjOn (fun u ↦ u / w) (K : Set ℕ) := by
    intro u hu v hv huv
    dsimp only at huv
    by_contra hne
    have hadj := (tiledDiagonalCode_zipperSimpleGraph_adj_iff w L hw hL C I hI hAI u v).mp
      (hclique hu hv hne)
    rw [huv] at hadj
    exact hadj.elim (fun h ↦ lt_irrefl _ h.1) (fun h ↦ lt_irrefl _ h.1)
  let Q : Finset ℕ := K.image (fun u ↦ u / w)
  have hQ_card : Q.card = t + 2 := (Finset.card_image_of_injOn hinj).trans hcard
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
  let qMin := Q.min' hQ_ne
  let qMax := Q.max' hQ_ne
  have hQ_sub : Q ⊆ Finset.Icc qMin qMax := fun q hq ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le Q q hq, Finset.le_max' Q q hq⟩
  have hspan : t + 2 ≤ qMax + 1 - qMin := by
    have hle := Finset.card_le_card hQ_sub
    rw [hQ_card, Nat.card_Icc] at hle
    exact hle
  obtain ⟨uMin, huMinK, huMinQ⟩ := Finset.mem_image.mp (Finset.min'_mem Q hQ_ne)
  obtain ⟨uMax, huMaxK, huMaxQ⟩ := Finset.mem_image.mp (Finset.max'_mem Q hQ_ne)
  have hu_ne : uMin ≠ uMax := by
    rintro rfl
    have heq : qMin = qMax := huMinQ.symm.trans huMaxQ
    omega
  have hadj := (tiledDiagonalCode_zipperSimpleGraph_adj_iff w L hw hL C I hI hAI uMin uMax).mp
    (hclique huMinK huMaxK hu_ne)
  rw [huMinQ, huMaxQ] at hadj
  omega

/-- The finite set of `(t + 2)`-cliques of a tiled diagonal zipper code (`w`, `L`) contained in a
decoding window of `K` tile rows `{0, ..., w * K - 1}`. -/
def tiledDiagonalWindowCliques (w L K t : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (w * K)).powersetCard (t + 2)).filter fun U ↦
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      (u / w < v / w ∧ v / w ≤ u / w + L) ∨ (v / w < u / w ∧ u / w ≤ v / w + L)

theorem mem_tiledDiagonalWindowCliques_iff (w L K t : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I)
    (U : Finset ℕ) :
    U ∈ tiledDiagonalWindowCliques w L K t ↔
      (∀ u ∈ U, u < w * K) ∧
        (zipperSimpleGraph (tiledDiagonalCode w L hw hL C I hI hAI)).IsNClique (t + 2) U := by
  simp only [tiledDiagonalWindowCliques, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_range, SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
    Set.Pairwise, Finset.mem_coe,
    tiledDiagonalCode_zipperSimpleGraph_adj_iff w L hw hL C I hI hAI]
  tauto

theorem windowCliques_tiledDiagonalCode_eq (w L K t : ℕ) (hw : 0 < w) (hL : 0 < L)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    windowCliques (tiledDiagonalCode w L hw hL C I hI hAI) (w * K) t =
      tiledDiagonalWindowCliques w L K t := by
  ext U
  rw [mem_windowCliques, mem_tiledDiagonalWindowCliques_iff w L K t hw hL C I hI hAI]

private def validTileRowSets (L K t : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range K).powersetCard (t + 2)).filter fun Q ↦
    ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
      (q₁ < q₂ ∧ q₂ ≤ q₁ + L) ∨ (q₂ < q₁ ∧ q₁ ≤ q₂ + L)

private lemma card_validTileRowSets (L K t : ℕ) (hL : 0 < L) (hLK : L < K) :
    (validTileRowSets L K t).card =
      ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) := by
  let P := (Finset.Icc t (L - 1)).sigma fun s ↦
    (Finset.range (K - s - 1)).sigma fun q₀ ↦
      (Finset.Ioo q₀ (q₀ + s + 1)).powersetCard t
  have hP_card : P.card = ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) := by
    simp only [P, Finset.card_sigma, Finset.card_powersetCard, Nat.card_Ioo]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_ge : t ≤ s := (Finset.mem_Icc.mp hs).1
    have hsub : ∀ q₀, q₀ + s + 1 - q₀ - 1 = s := fun q₀ ↦ by omega
    simp only [hsub, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  suffices h : P.card = (validTileRowSets L K t).card from h.symm.trans hP_card
  refine Finset.card_bij
    (fun p _ ↦ insert p.2.1 (insert (p.2.1 + p.1 + 1) p.2.2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
  · dsimp only [P] at hp
    obtain ⟨hs, hq₀M⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hq₀_lt, hM⟩ := Finset.mem_sigma.mp hq₀M
    obtain ⟨hM_sub, hM_len⟩ := Finset.mem_powersetCard.mp hM
    have hs_bounds := Finset.mem_Icc.mp hs
    have hq₀_bound : p.2.1 < K - p.1 - 1 := Finset.mem_range.mp hq₀_lt
    have hM_ioo : ∀ x ∈ p.2.2, p.2.1 < x ∧ x < p.2.1 + p.1 + 1 := fun x hx ↦
      Finset.mem_Ioo.mp (hM_sub hx)
    have hnot1 : p.2.1 ∉ insert (p.2.1 + p.1 + 1) p.2.2 := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, fun h ↦ by have := (hM_ioo _ h).1; omega⟩
    have hnot2 : p.2.1 + p.1 + 1 ∉ p.2.2 := fun h ↦ by
      have := (hM_ioo _ h).2; omega
    simp only [validTileRowSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_range, Finset.mem_insert]
    refine ⟨⟨fun x hx ↦ ?_, ?_⟩, fun q₁ hq₁ q₂ hq₂ _ ↦ ?_⟩
    · rcases hx with rfl | rfl | hxM
      · omega
      · omega
      · have := (hM_ioo x hxM).2; omega
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2, hM_len]
    · have hbounds : ∀ q, q = p.2.1 ∨ q = p.2.1 + p.1 + 1 ∨ q ∈ p.2.2 →
          p.2.1 ≤ q ∧ q ≤ p.2.1 + p.1 + 1 := by
        rintro q (rfl | rfl | hqM)
        · exact ⟨le_rfl, by omega⟩
        · exact ⟨by omega, le_rfl⟩
        · have := hM_ioo q hqM; exact ⟨by omega, by omega⟩
      have hb1 := hbounds q₁ hq₁; have hb2 := hbounds q₂ hq₂
      omega
  · dsimp only [P] at hp₁ hp₂
    obtain ⟨hs₁, hq₀M₁⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨_, hM₁⟩ := Finset.mem_sigma.mp hq₀M₁
    obtain ⟨hM₁_sub, _⟩ := Finset.mem_powersetCard.mp hM₁
    obtain ⟨hs₂, hq₀M₂⟩ := Finset.mem_sigma.mp hp₂
    obtain ⟨_, hM₂⟩ := Finset.mem_sigma.mp hq₀M₂
    obtain ⟨hM₂_sub, _⟩ := Finset.mem_powersetCard.mp hM₂
    let Q₁ := insert p₁.2.1 (insert (p₁.2.1 + p₁.1 + 1) p₁.2.2)
    let Q₂ := insert p₂.2.1 (insert (p₂.2.1 + p₂.1 + 1) p₂.2.2)
    have hQ₁_ne : Q₁.Nonempty := Finset.insert_nonempty _ _
    have hQ₂_ne : Q₂.Nonempty := Finset.insert_nonempty _ _
    have hmin₁ : Q₁.min' hQ₁_ne = p₁.2.1 := by
      refine le_antisymm (Finset.min'_le Q₁ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' Q₁ hQ₁_ne _ fun x hx ↦ ?_)
      simp only [Q₁, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxM
      · exact le_rfl
      · omega
      · exact le_of_lt (Finset.mem_Ioo.mp (hM₁_sub hxM)).1
    have hmin₂ : Q₂.min' hQ₂_ne = p₂.2.1 := by
      refine le_antisymm (Finset.min'_le Q₂ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' Q₂ hQ₂_ne _ fun x hx ↦ ?_)
      simp only [Q₂, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxM
      · exact le_rfl
      · omega
      · exact le_of_lt (Finset.mem_Ioo.mp (hM₂_sub hxM)).1
    have hmax₁ : Q₁.max' hQ₁_ne = p₁.2.1 + p₁.1 + 1 := by
      refine le_antisymm (Finset.max'_le Q₁ hQ₁_ne _ fun x hx ↦ ?_)
        (Finset.le_max' Q₁ _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))))
      simp only [Q₁, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxM
      · omega
      · exact le_rfl
      · exact le_of_lt (Finset.mem_Ioo.mp (hM₁_sub hxM)).2
    have hmax₂ : Q₂.max' hQ₂_ne = p₂.2.1 + p₂.1 + 1 := by
      refine le_antisymm (Finset.max'_le Q₂ hQ₂_ne _ fun x hx ↦ ?_)
        (Finset.le_max' Q₂ _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))))
      simp only [Q₂, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxM
      · omega
      · exact le_rfl
      · exact le_of_lt (Finset.mem_Ioo.mp (hM₂_sub hxM)).2
    have hmin_eq : Q₁.min' hQ₁_ne = Q₂.min' hQ₂_ne := by congr 1
    have hmax_eq : Q₁.max' hQ₁_ne = Q₂.max' hQ₂_ne := by congr 1
    rw [hmin₁, hmin₂] at hmin_eq
    rw [hmax₁, hmax₂] at hmax_eq
    have hs_eq : p₁.1 = p₂.1 := by omega
    have hM_eq : p₁.2.2 = p₂.2.2 := by
      ext x
      have hx_iff := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert, hmin_eq, hs_eq] at hx_iff
      have hnot₁ : x = p₂.2.1 ∨ x = p₂.2.1 + p₂.1 + 1 → x ∉ p₁.2.2 ∧ x ∉ p₂.2.2 := by
        rintro (rfl | rfl)
        · exact ⟨fun h ↦ by have := (Finset.mem_Ioo.mp (hM₁_sub h)).1; omega,
            fun h ↦ by have := (Finset.mem_Ioo.mp (hM₂_sub h)).1; omega⟩
        · exact ⟨fun h ↦ by have := (Finset.mem_Ioo.mp (hM₁_sub h)).2; omega,
            fun h ↦ by have := (Finset.mem_Ioo.mp (hM₂_sub h)).2; omega⟩
      by_cases h1 : x = p₂.2.1 ∨ x = p₂.2.1 + p₂.1 + 1
      · obtain ⟨hn1, hn2⟩ := hnot₁ h1; exact iff_of_false hn1 hn2
      · push Not at h1; tauto
    rcases p₁ with ⟨s₁, q₀₁, M₁⟩; rcases p₂ with ⟨s₂, q₀₂, M₂⟩
    dsimp only at hs_eq hmin_eq hM_eq; subst hs_eq hmin_eq hM_eq; rfl
  · obtain ⟨hQ_pow, hadj⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ_pow
    have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q₀ := Q.min' hQ_ne
    let qMax := Q.max' hQ_ne
    have hQ_icc : Q ⊆ Finset.Icc q₀ qMax := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le Q x hx, Finset.le_max' Q x hx⟩
    have hcard_le := Finset.card_le_card hQ_icc
    rw [hQ_card, Nat.card_Icc] at hcard_le
    have hq₀_lt_max : q₀ < qMax := by omega
    have hadj_mm := hadj q₀ (Finset.min'_mem Q hQ_ne) qMax (Finset.max'_mem Q hQ_ne) hq₀_lt_max.ne
    have hqMax_le_L : qMax ≤ q₀ + L := by
      rcases hadj_mm with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact h1
      · omega
    let s := qMax - q₀ - 1
    have hqMax_eq : qMax = q₀ + s + 1 := by dsimp only [s]; omega
    have hqMax_lt_K : qMax < K := Finset.mem_range.mp (hQ_sub (Finset.max'_mem Q hQ_ne))
    let M := (Q.erase q₀).erase qMax
    have hM_sub : M ⊆ Finset.Ioo q₀ (q₀ + s + 1) := fun x hx ↦ by
      dsimp only [M] at hx
      have h1 := Finset.mem_erase.mp hx
      have h2 := Finset.mem_erase.mp h1.2
      have hge := Finset.min'_le Q x h2.2
      have hle := Finset.le_max' Q x h2.2
      have hne_max : x ≠ qMax := h1.1
      have hne_min : x ≠ q₀ := h2.1
      dsimp only [s, q₀, qMax] at *
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hM_card : M.card = t := by
      have h1 : qMax ∈ Q.erase q₀ :=
        Finset.mem_erase.mpr ⟨hq₀_lt_max.ne', Finset.max'_mem Q hQ_ne⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.min'_mem Q hQ_ne),
        hQ_card]; omega
    have hs_bounds : t ≤ s ∧ s ≤ L - 1 := by dsimp only [s]; omega
    have hq₀_bound : q₀ < K - s - 1 := by dsimp only [s]; omega
    refine ⟨⟨s, q₀, M⟩, ?_, ?_⟩
    · dsimp only [P]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr hs_bounds,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq₀_bound,
          Finset.mem_powersetCard.mpr ⟨hM_sub, hM_card⟩⟩⟩
    · ext x
      dsimp only [M]
      simp only [Finset.mem_insert, Finset.mem_erase, ← hqMax_eq]
      constructor
      · rintro (rfl | rfl | ⟨_, _, hxQ⟩)
        · exact Finset.min'_mem Q hQ_ne
        · exact Finset.max'_mem Q hQ_ne
        · exact hxQ
      · intro hxQ
        by_cases h1 : x = q₀
        · exact Or.inl h1
        · by_cases h2 : x = qMax
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, hxQ⟩)

/-- In a decoding window of `K` tile rows (`M = w * K` rows, `0 < w`, `0 < L < K`), the number of
`(t + 2)`-cliques in `tiledDiagonalCode w L` equals
`∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) * w ^ (t + 2)`. -/
theorem card_tiledDiagonalWindowCliques (w L K t : ℕ) (hw : 0 < w) (hL : 0 < L)
    (hLK : L < K) :
    (tiledDiagonalWindowCliques w L K t).card =
      ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) * w ^ (t + 2) := by
  classical
  let Fiber := (validTileRowSets L K t).sigma fun Q ↦ (Finset.univ : Finset (Q → Fin w))
  have hFiber_card : Fiber.card =
      ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) * w ^ (t + 2) := by
    simp only [Fiber, Finset.card_sigma, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
    have hq_card : ∀ Q ∈ validTileRowSets L K t, w ^ Q.card = w ^ (t + 2) := fun Q hQ ↦ by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2]
    rw [Finset.sum_congr rfl hq_card, Finset.sum_const, nsmul_eq_mul,
      card_validTileRowSets L K t hL hLK]
    exact @Finset.sum_mul _ _ _ (Finset.Icc t (L - 1))
      (fun s ↦ Nat.choose s t * (K - s - 1)) (w ^ (t + 2))
  suffices h : Fiber.card = (tiledDiagonalWindowCliques w L K t).card from
    h.symm.trans hFiber_card
  refine Finset.card_bij
    (fun p _ ↦ p.1.attach.image fun q ↦ w * q.1 + (p.2 q).1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun U hU ↦ ?_)
  · obtain ⟨hQ, _⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hQ_pow, hadj⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hQ_sub, hQ_card⟩ := Finset.mem_powersetCard.mp hQ_pow
    have hmap_inj : Function.Injective (fun q : p.1 ↦ w * q.1 + (p.2 q).1) := by
      intro q₁ q₂ hq
      have hdiv : (w * q₁.1 + (p.2 q₁).1) / w = (w * q₂.1 + (p.2 q₂).1) / w := congrArg (· / w) hq
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (p.2 q₁).2, add_zero,
        Nat.mul_add_div hw, Nat.div_eq_of_lt (p.2 q₂).2, add_zero] at hdiv
      exact Subtype.ext hdiv
    simp only [tiledDiagonalWindowCliques, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro u ⟨q, hqQ, rfl⟩
      have hqK : q < K := Finset.mem_range.mp (hQ_sub hqQ)
      have hi_lt : (p.2 ⟨q, hqQ⟩).1 < w := (p.2 ⟨q, hqQ⟩).2
      calc w * q + (p.2 ⟨q, hqQ⟩).1 < w * q + w := by omega
        _ = w * (q + 1) := by ring
        _ ≤ w * K := Nat.mul_le_mul_left w (by omega)
    · rw [Finset.card_image_of_injective _ hmap_inj, Finset.card_attach, hQ_card]
    · rintro u ⟨q₁, hq₁Q, rfl⟩ v ⟨q₂, hq₂Q, rfl⟩ huv
      have hdiv₁ : (w * q₁ + (p.2 ⟨q₁, hq₁Q⟩).1) / w = q₁ := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (p.2 ⟨q₁, hq₁Q⟩).2, add_zero]
      have hdiv₂ : (w * q₂ + (p.2 ⟨q₂, hq₂Q⟩).1) / w = q₂ := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (p.2 ⟨q₂, hq₂Q⟩).2, add_zero]
      rw [hdiv₁, hdiv₂]
      refine hadj q₁ hq₁Q q₂ hq₂Q ?_
      rintro rfl
      exact huv rfl
  · obtain ⟨hQ₁, _⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hQ₂, _⟩ := Finset.mem_sigma.mp hp₂
    have hQ_eq : p₁.1 = p₂.1 := by
      have himg := congrArg (Finset.image (fun u ↦ u / w)) heq
      ext q
      have hq := Finset.ext_iff.mp himg q
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hq
      have hsimp : ∀ (Q : Finset ℕ) (f : Q → Fin w),
          (∃ a, (∃ a_1, ∃ (h : a_1 ∈ Q), w * a_1 + (f ⟨a_1, h⟩).1 = a) ∧ a / w = q) ↔
            q ∈ Q := fun Q f ↦ by
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hdiv⟩
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (f ⟨a, ha⟩).2, add_zero] at hdiv
          rwa [← hdiv]
        · intro hqQ
          refine ⟨w * q + (f ⟨q, hqQ⟩).1, ⟨q, hqQ, rfl⟩, ?_⟩
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (f ⟨q, hqQ⟩).2, add_zero]
      rw [← hsimp p₁.1 p₁.2, ← hsimp p₂.1 p₂.2]
      exact hq
    rcases p₁ with ⟨Q₁, f₁⟩; rcases p₂ with ⟨Q₂, f₂⟩
    dsimp only at hQ_eq; subst hQ_eq
    congr 1
    ext ⟨q, hqQ⟩
    have hmem : w * q + (f₁ ⟨q, hqQ⟩).1 ∈
        Q₁.attach.image fun q' ↦ w * q'.1 + (f₂ q').1 := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨⟨q, hqQ⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨⟨q', hq'Q⟩, _, hval⟩ := Finset.mem_image.mp hmem
    have hdiv : (w * q' + (f₂ ⟨q', hq'Q⟩).1) / w = (w * q + (f₁ ⟨q, hqQ⟩).1) / w :=
      congrArg (· / w) hval
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (f₂ ⟨q', hq'Q⟩).2, add_zero,
      Nat.mul_add_div hw, Nat.div_eq_of_lt (f₁ ⟨q, hqQ⟩).2, add_zero] at hdiv
    subst q'
    have hmod : (w * q + (f₂ ⟨q, hqQ⟩).1) % w = (w * q + (f₁ ⟨q, hqQ⟩).1) % w :=
      congrArg (· % w) hval
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (f₂ ⟨q, hqQ⟩).2,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (f₁ ⟨q, hqQ⟩).2] at hmod
    exact hmod.symm
  · obtain ⟨hU_pow, hadjU⟩ := Finset.mem_filter.mp hU
    obtain ⟨hU_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU_pow
    let Q := U.image (fun u ↦ u / w)
    have hinjU : Set.InjOn (fun u ↦ u / w) (U : Set ℕ) := by
      intro u hu v hv huv
      dsimp only at huv
      by_contra hne
      have h := hadjU u hu v hv hne
      rw [huv] at h
      exact h.elim (fun h' ↦ lt_irrefl _ h'.1) (fun h' ↦ lt_irrefl _ h'.1)
    have hQ_card : Q.card = t + 2 := (Finset.card_image_of_injOn hinjU).trans hU_card
    have hQ_valid : Q ∈ validTileRowSets L K t := by
      simp only [validTileRowSets, Q, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_iff, Finset.mem_image, Finset.mem_range]
      refine ⟨⟨?_, hQ_card⟩, ?_⟩
      · rintro _ ⟨u, huU, rfl⟩
        have hu_lt : u < w * K := Finset.mem_range.mp (hU_sub huU)
        exact Nat.div_lt_of_lt_mul hu_lt
      · rintro _ ⟨u, huU, rfl⟩ _ ⟨v, hvU, rfl⟩ hq_ne
        have hu_ne : u ≠ v := fun h ↦ hq_ne (congrArg (· / w) h)
        exact hadjU u huU v hvU hu_ne
    have hex_u : ∀ q ∈ Q, ∃ u ∈ U, u / w = q := fun q hq ↦ Finset.mem_image.mp hq
    let f : Q → Fin w := fun q ↦ ⟨(hex_u q.1 q.2).choose % w, Nat.mod_lt _ hw⟩
    refine ⟨⟨Q, f⟩, Finset.mem_sigma.mpr ⟨hQ_valid, Finset.mem_univ f⟩, ?_⟩
    ext u
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, f]
    constructor
    · rintro ⟨q, hqQ, rfl⟩
      obtain ⟨huU, hdiv⟩ := (hex_u q hqQ).choose_spec
      have heq_u : w * q + (hex_u q hqQ).choose % w = (hex_u q hqQ).choose := by
        conv_lhs => arg 1; arg 2; rw [← hdiv]
        rw [mul_comm w ((hex_u q hqQ).choose / w)]
        exact Nat.div_add_mod' _ w
      rwa [heq_u]
    · intro huU
      have hqQ : u / w ∈ Q := Finset.mem_image_of_mem _ huU
      obtain ⟨hchooseU, hdiv⟩ := (hex_u (u / w) hqQ).choose_spec
      have heq_choose : (hex_u (u / w) hqQ).choose = u :=
        hinjU hchooseU huU hdiv
      refine ⟨u / w, hqQ, ?_⟩
      rw [heq_choose, mul_comm w (u / w)]
      exact Nat.div_add_mod' u w

/-- In a decoding window of `M = w * K` rows (`0 < w`, `0 < L < K`), the number of genuine
`t`-stall patterns of minimum size `(t + 1)(t + 2) / 2` in `tiledDiagonalCode w L` equals
`∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) * w ^ (t + 2)`. -/
theorem card_minStallPatternsInWindow_tiledDiagonalCode (w L K t : ℕ) (hw : 0 < w) (hL : 0 < L)
    (hLK : L < K)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    (minStallPatternsInWindow (tiledDiagonalCode w L hw hL C I hI hAI)
        (isBijectiveInterleaver_tiledDiagonalCode w L hw hL C I hI hAI) (w * K) t).card =
      ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) * w ^ (t + 2) := by
  rw [card_minStallPatternsInWindow_eq_cliques _
    (isBijectiveInterleaver_tiledDiagonalCode w L hw hL C I hI hAI)
    (isScattering_tiledDiagonalCode w L hw hL C I hI hAI) (w * K) t,
    windowCliques_tiledDiagonalCode_eq w L K t hw hL C I hI hAI,
    card_tiledDiagonalWindowCliques w L K t hw hL hLK]

/-- Binomial upper bound on `(t + 2)`-cliques in a `K`-tile-row window (`0 < w`, `0 < L < K`):
`(tiledDiagonalWindowCliques w L K t).card ≤ Nat.choose L (t + 1) * K * w ^ (t + 2)`. -/
theorem card_tiledDiagonalWindowCliques_le (w L K t : ℕ) (hw : 0 < w) (hL : 0 < L)
    (hLK : L < K) :
    (tiledDiagonalWindowCliques w L K t).card ≤ Nat.choose L (t + 1) * K * w ^ (t + 2) := by
  rw [card_tiledDiagonalWindowCliques w L K t hw hL hLK]
  have hrec : ∀ n : ℕ, ∑ i ∈ Finset.range n, Nat.choose i t = Nat.choose n (t + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  have hsum_choose : ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t = Nat.choose L (t + 1) := by
    have h1 : Finset.Icc t (L - 1) = (Finset.range L).filter (fun s ↦ t ≤ s) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [h1, Finset.sum_filter]
    have hcongr : (∑ x ∈ Finset.range L, if t ≤ x then x.choose t else 0) =
        ∑ x ∈ Finset.range L, x.choose t := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with htx
      · rfl
      · exact (Nat.choose_eq_zero_of_lt (not_le.mp htx)).symm
    rw [hcongr, hrec L]
  calc ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * (K - s - 1) * w ^ (t + 2)
      ≤ ∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t * K * w ^ (t + 2) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        gcongr; omega
    _ = (∑ s ∈ Finset.Icc t (L - 1), Nat.choose s t) * K * w ^ (t + 2) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = Nat.choose L (t + 1) * K * w ^ (t + 2) := by rw [hsum_choose]

/-- Binomial upper bound on minimal `t`-stall patterns in a decoding window of `M = w * K` rows
(`0 < w`, `0 < L < K`): the count in `tiledDiagonalCode w L` is at most
`Nat.choose L (t + 1) * K * w ^ (t + 2)`. -/
theorem card_minStallPatternsInWindow_tiledDiagonalCode_le (w L K t : ℕ) (hw : 0 < w)
    (hL : 0 < L) (hLK : L < K)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * L * w))) (I : Set (Fin (2 * L * w)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * L * w) | j.1 < L * w} ⊆ I) :
    (minStallPatternsInWindow (tiledDiagonalCode w L hw hL C I hI hAI)
        (isBijectiveInterleaver_tiledDiagonalCode w L hw hL C I hI hAI) (w * K) t).card ≤
      Nat.choose L (t + 1) * K * w ^ (t + 2) := by
  rw [card_minStallPatternsInWindow_tiledDiagonalCode w L K t hw hL hLK C I hI hAI,
    ← card_tiledDiagonalWindowCliques w L K t hw hL hLK]
  exact card_tiledDiagonalWindowCliques_le w L K t hw hL hLK

end Papers.arxiv_2203_10120
