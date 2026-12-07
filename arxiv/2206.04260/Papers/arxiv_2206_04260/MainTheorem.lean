module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, "On the Erd\H{o}s-Tuza-Valtr
   Conjecture", arXiv:2206.04260, https://arxiv.org/abs/2206.04260. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Position.Defs
public import PaperLib.Geometry.Convex.Position.ErdosSzekeres
public import PaperLib.Geometry.Convex.Position.Extremal
public import Papers.arxiv_2206_04260.LacedCups
public import Papers.arxiv_2206_04260.Realization

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Planar and Set-Theoretic Erdős–Tuza–Valtr Theorems and Realizable Benchmarks

This module establishes in Lean with standard axioms the main planar and set-theoretic theorems of
Jineon Baek (`arXiv:2206.04260`) on the Erdős–Tuza–Valtr conjecture, together with exact extremal
values, intended-domain non-vacuity witnesses, and concrete realizable planar benchmarks:

1. **Exact set-theoretic extremal theorems**: the exact maximum size
   `maxCapCupFreeSize a b = (a + b - 4).choose (a - 2)` of $a$-cap, $b$-cup free configurations,
   bounds, attainment, and small values ($\widehat{N}(3) = 2$, $\widehat{N}(4) = 4$) for
   `setErdosSzekeresNumber`, bounds and boundary identities ($n = a + b - 2$ and $n = a + b - 3$)
   for `setErdosTuzaValtrNumber`, and the exact evaluation
   $\widehat{N}(n, 4, n) = \binom{n - 1}{2} + 1 = \sum_{i = n + 2 - n}^{4} \binom{n - 2}{i - 2}$
   for all $n \ge 3$.
2. **Main planar theorem and pyramid consequences**: any planar `x`-distinct general-position set
   of at least $\binom{n - 1}{2} + 2$ points ($n \ge 3$) contains either a planar 4-cap or a convex
   $n$-gon (`exists_planarCap_four_or_planarNGon_of_le_card`,
   `exists_planarCap_four_or_planarNGon`), its vertically reflected 4-cup counterpart
   (`exists_planarCup_four_or_planarNGon`), horizontal shear reduction from arbitrary planar
   general position, the exact Erdős–Tuza–Valtr statements $P(n, 4, n)$ (`etvStatement_four`) and
   $P(n, n, 4)$ (`etvStatement_four_right`), and downward monotonicity to all Erdős–Tuza–Valtr
   triplets with $a \le 4$ or $b \le 4$.
3. **Intended-domain joint non-vacuity witnesses**: for every $n \ge 3$ (and concretely at $n = 5$
   with 8 points), existence of a planar `x`-distinct general-position set of size
   $\binom{n - 1}{2} + 2$ avoiding both 4-caps and $n$-cups whose induced realizable configuration
   contains interweaved laced $(n - 1)$-cups and forces a convex $n$-gon.
4. **Concrete realizable benchmarks and errata witnesses**: the 6-point planar configuration
   `figExampleConfig` (`A, B, C, D, E, F`), verifying 4-cap and 4-cup freeness, highlighted slope
   labels, all six $(\alpha, \beta)$-plane coordinates, and realizable counterexamples for both
   source discrepancy items.

## Main declarations

- `Papers.arxiv_2206_04260.maxCapCupFreeSize`,
  `Papers.arxiv_2206_04260.maxCapCupFreeSize_eq_choose`: exact set-theoretic cups-caps maximum.
- `Papers.arxiv_2206_04260.setErdosSzekeresNumber_bounds`,
  `Papers.arxiv_2206_04260.setErdosSzekeresNumber_three`,
  `Papers.arxiv_2206_04260.setErdosSzekeresNumber_four`,
  `Papers.arxiv_2206_04260.setErdosTuzaValtrNumber_bounds`,
  `Papers.arxiv_2206_04260.setErdosTuzaValtrNumber_add_sub_two`,
  `Papers.arxiv_2206_04260.setErdosTuzaValtrNumber_add_sub_three`,
  `Papers.arxiv_2206_04260.setErdosTuzaValtrNumber_four_eq_choose`,
  `Papers.arxiv_2206_04260.setErdosTuzaValtrNumber_four`: bounds, boundary cases, and main
  set-theoretic evaluation at $(n, 4, n)$.
- `Papers.arxiv_2206_04260.exists_planarCap_four_or_planarNGon_of_le_card`,
  `Papers.arxiv_2206_04260.exists_planarCap_four_or_planarNGon`,
  `Papers.arxiv_2206_04260.exists_planarCup_four_or_planarNGon`,
  `Papers.arxiv_2206_04260.etvNumber_four_eq_choose`,
  `Papers.arxiv_2206_04260.etvStatement_four`,
  `Papers.arxiv_2206_04260.etvStatement_four_right`,
  `Papers.arxiv_2206_04260.etvStatement_of_le_four`,
  `Papers.arxiv_2206_04260.etvStatement_of_le_four_right`: main planar theorem and pyramid
  implications.
- `Papers.arxiv_2206_04260.exists_planar_realizable_witness_all_n`,
  `Papers.arxiv_2206_04260.exists_planar_witness_five`: non-vacuity witnesses for all $n \ge 3$
  and $n = 5$.
- `Papers.arxiv_2206_04260.figExamplePts`, `Papers.arxiv_2206_04260.figExampleConfig`,
  `Papers.arxiv_2206_04260.figExample_highlighted_labels`,
  `Papers.arxiv_2206_04260.figExample_alpha_beta_coords`,
  `Papers.arxiv_2206_04260.figExample_alphaCoord_max_ne_one`,
  `Papers.arxiv_2206_04260.realizable_counterexample_lem_david_three`: concrete 6-point planar
  benchmark and realizable errata witnesses.

## Source correspondence

- Section 1:
  `exists_planarCap_four_or_planarNGon_of_le_card`, `exists_planarCap_four_or_planarNGon`,
  `exists_planarCup_four_or_planarNGon`, `etvNumber_four_eq_choose`, `etvStatement_four`,
  `etvStatement_four_right`, `etvStatement_of_le_four`, `etvStatement_of_le_four_right`.
- Section `\label{sec:set}`:
  `maxCapCupFreeSize`, `maxCapCupFreeSize_eq_choose`, `setErdosSzekeresNumber_bounds`,
  `setErdosSzekeresNumber_three`, `setErdosSzekeresNumber_four`, `setErdosTuzaValtrNumber_bounds`,
  `setErdosTuzaValtrNumber_add_sub_two`, `setErdosTuzaValtrNumber_add_sub_three`,
  `setErdosTuzaValtrNumber_four_eq_choose`, `setErdosTuzaValtrNumber_four`.
- Section `\label{sec:statistic}` and Section `\label{sec:alpha-beta}`: `figExamplePts`,
  `figExampleConfig`, `figExample_highlighted_labels`,
  `figExample_alpha_beta_coords`.

## Formalization Notes

- Realizable planar witness for the Section `\label{sec:statistic}` (`arXiv:2206.04260v2`, line 605)
  rightmost-vs-leftmost remark: on the 6-point 4-cap, 4-cup free configuration `figExampleConfig`,
  the rightmost point `planarToLex figPtF` has $\alpha = 3 \ne 1$ and $\beta = 3 \ne 1$, whereas the
  leftmost point `planarToLex figPtA` has $\alpha = 1$ and $\beta = 1$
  (`figExample_alphaCoord_max_ne_one`).
- Realizable planar witness for the missing $n \ge 4$ hypothesis in `\label{lem:david}`
  (`arXiv:2206.04260v2`, lines 1000–1014): at $n = 3$, the 2-point planar configuration
  `lemDavidCounterexampleConfig` has size $\binom{3 - 1}{2} + 1 = 2$, is 4-cap and 3-cup free, and
  admits 1-cups ending at $p_S$ and starting at $q_S$, yet contains no pair of interweaved cups
  (`realizable_counterexample_lem_david_three`).
-/

public section

namespace EuclideanSpace
export PaperLib.EuclideanSpace (IsInGeneralPositionSet isInGeneralPositionSet_iff
  isInGeneralPositionSet_map_affineEquiv_iff)
end EuclideanSpace

namespace Papers.arxiv_2206_04260

/-! ### Binomial sum identities for $(n, 4, n)$ and $(n, n, 4)$ -/

section BinomialIdentities

private lemma choose_two_pred_split {n : ℕ} (hn : 3 ≤ n) :
    (n - 1).choose 2 = (n - 2).choose 1 + (n - 2).choose 2 := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have h := Nat.choose_succ_succ (n - 2) 1
  change ((n - 2) + 1).choose 2 = (n - 2).choose 1 + (n - 2).choose 2 at h
  rwa [← hn1] at h

private lemma sum_Icc_zero_two_choose {n : ℕ} (hn : 3 ≤ n) :
    ∑ i ∈ Finset.Icc (n - n) (4 - 2), (n - 2).choose i = (n - 1).choose 2 + 1 := by
  have hIcc : Finset.Icc (n - n) (4 - 2) = {0, 1, 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    choose_two_pred_split hn, Nat.choose_zero_right]
  omega

private lemma sum_Icc_sub_two_four_choose {n : ℕ} (hn : 3 ≤ n) :
    ∑ i ∈ Finset.Icc (n + 2 - n) 4, (n - 2).choose (i - 2) = (n - 1).choose 2 + 1 := by
  have hIcc : Finset.Icc (n + 2 - n) 4 = {2, 3, 4} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    choose_two_pred_split hn]
  change (n - 2).choose 0 + ((n - 2).choose 1 + (n - 2).choose 2) =
    (n - 2).choose 1 + (n - 2).choose 2 + 1
  rw [Nat.choose_zero_right]; omega

private lemma sum_Icc_four_right_choose {n : ℕ} (hn : 3 ≤ n) :
    ∑ i ∈ Finset.Icc (n - 4) (n - 2), (n - 2).choose i = (n - 1).choose 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · decide
  · rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn5
    · decide
    · have hIcc : Finset.Icc (n - 4) (n - 2) = {n - 4, n - 3, n - 2} := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hne1 : n - 4 ∉ ({n - 3, n - 2} : Finset ℕ) := by simp; omega
      have hne2 : n - 3 ∉ ({n - 2} : Finset ℕ) := by simp; omega
      rw [hIcc, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      have hs1 : (n - 2).choose (n - 4) = (n - 2).choose 2 :=
        (congrArg (Nat.choose (n - 2)) (by omega : n - 4 = (n - 2) - 2)).trans
          (Nat.choose_symm (by omega))
      have hs2 : (n - 2).choose (n - 3) = (n - 2).choose 1 :=
        (congrArg (Nat.choose (n - 2)) (by omega : n - 3 = (n - 2) - 1)).trans
          (Nat.choose_symm (by omega))
      rw [hs1, hs2, Nat.choose_self, choose_two_pred_split hn]; omega

private lemma choose_two_add_two_le_choose_two {n : ℕ} (hn : 3 ≤ n) :
    (n - 1).choose 2 + 2 ≤ n.choose 2 := by
  have h := choose_two_pred_split (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  have h1 : (n + 1 - 2) = n - 1 := by omega
  rw [h1, Nat.choose_one_right] at h; omega

end BinomialIdentities

/-! ### Exact set-theoretic extremal theorems -/

section SetExtremalTheorems

/-- The maximum size of a configuration that is simultaneously `a`-cap free and `b`-cup free. -/
noncomputable def maxCapCupFreeSize (a b : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ S : Configuration (Fin k),
    S.verts = Finset.univ ∧ S.IsCapFree a ∧ S.IsCupFree b }

/-- Unfolding equality for `maxCapCupFreeSize`. -/
lemma maxCapCupFreeSize_def (a b : ℕ) :
    maxCapCupFreeSize a b =
      sSup { k : ℕ | ∃ S : Configuration (Fin k),
        S.verts = Finset.univ ∧ S.IsCapFree a ∧ S.IsCupFree b } := by rfl

private lemma bddAbove_capCupFreeSizes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    BddAbove { k : ℕ | ∃ S : Configuration (Fin k),
      S.verts = Finset.univ ∧ S.IsCapFree a ∧ S.IsCupFree b } := by
  refine ⟨(a + b - 4).choose (a - 2), fun k ⟨S, hverts, hcap, hcup⟩ ↦ ?_⟩
  have hk : S.card = k := by rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  exact hk ▸ S.card_le_choose_of_isCapFree_isCupFree ha hb hcap hcup

/-- Universe-polymorphic bound comparing any `a`-cap, `b`-cup free configuration (`a, b ≥ 2`)
against `maxCapCupFreeSize a b`. -/
theorem Configuration.card_le_maxCapCupFreeSize {V : Type*} [LinearOrder V]
    {S : Configuration V} {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcap : S.IsCapFree a) (hcup : S.IsCupFree b) :
    S.card ≤ maxCapCupFreeSize a b := by
  rw [maxCapCupFreeSize_def]
  obtain ⟨S', hverts, hc1, hc2, _, _⟩ := S.exists_fin_eq_univ
  exact le_csSup (bddAbove_capCupFreeSizes ha hb)
    ⟨S', hverts, (hc1 a).mpr hcap, (hc2 b).mpr hcup⟩

/-- Exact set-theoretic cups-caps theorem: for all $a, b \ge 2$, the maximum size of an $a$-cap and
$b$-cup free configuration equals $\binom{a + b - 4}{a - 2}$. -/
theorem maxCapCupFreeSize_eq_choose {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    maxCapCupFreeSize a b = (a + b - 4).choose (a - 2) := by
  rw [maxCapCupFreeSize_def]
  obtain ⟨S, _, hverts, hcap, hcup⟩ := exists_realizable_capFree_cupFree ha hb
  have hm : (a + b - 4).choose (a - 2) ∈ { k : ℕ | ∃ S' : Configuration (Fin k),
      S'.verts = Finset.univ ∧ S'.IsCapFree a ∧ S'.IsCupFree b } := ⟨S, hverts, hcap, hcup⟩
  refine le_antisymm (csSup_le ⟨_, hm⟩ fun k ⟨S', hv', hca, hcu⟩ ↦ ?_)
    (le_csSup (bddAbove_capCupFreeSizes ha hb) hm)
  have hk : S'.card = k := by rw [Configuration.card_def, hv', Finset.card_univ, Fintype.card_fin]
  exact hk ▸ S'.card_le_choose_of_isCapFree_isCupFree ha hb hca hcu

/-- Attainment of `maxCapCupFreeSize a b` (`a, b ≥ 2`) by a realizable configuration. -/
theorem exists_configuration_maxCapCupFreeSize {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ S : Configuration (Fin (maxCapCupFreeSize a b)),
      S.IsRealizable ∧ S.verts = Finset.univ ∧ S.IsCapFree a ∧ S.IsCupFree b := by
  rw [maxCapCupFreeSize_eq_choose ha hb]; exact exists_realizable_capFree_cupFree ha hb

/-- Every weak `n`-gon free configuration (`2 ≤ n`) has size at most `setErdosSzekeresNumber n`. -/
theorem Configuration.card_le_setErdosSzekeresNumber {V : Type*} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 2 ≤ n) (hfree : S.IsWeakNGonFree n) :
    S.card ≤ setErdosSzekeresNumber n := by
  rw [setErdosSzekeresNumber_def]; exact S.card_le_sSup_weakNGonFreeSizes hn hfree

/-- Attainment of $\widehat{N}(n)$ (`2 ≤ n`) by a weak `n`-gon free configuration on
`Fin (setErdosSzekeresNumber n)`. -/
theorem exists_configuration_setErdosSzekeresNumber {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Configuration (Fin (setErdosSzekeresNumber n)),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n := by
  let A := { k : ℕ | ∃ S : Configuration (Fin k), S.verts = Finset.univ ∧ S.IsWeakNGonFree n }
  obtain ⟨S₀, _, hv₀, hf₀⟩ := exists_realizable_weakNGonFree hn
  have hmem := Nat.sSup_mem (s := A) ⟨2 ^ (n - 2), S₀, hv₀, hf₀⟩ (bddAbove_weakNGonFreeSizes hn)
  rwa [← setErdosSzekeresNumber_def] at hmem

/-- Exponential lower bound and binomial upper bound for $\widehat{N}(n)$ (`2 ≤ n`):
$2^{n - 2} \le \widehat{N}(n) \le \binom{2n - 4}{n - 2}$. -/
theorem setErdosSzekeresNumber_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) ≤ setErdosSzekeresNumber n ∧
      setErdosSzekeresNumber n ≤ (2 * n - 4).choose (n - 2) := by
  refine ⟨?_, by rw [setErdosSzekeresNumber_def]; exact sSup_weakNGonFreeSizes_le_choose hn⟩
  obtain ⟨S, _, hverts, hfree⟩ := exists_realizable_weakNGonFree hn
  have hcard : S.card = 2 ^ (n - 2) := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ S.card_le_setErdosSzekeresNumber hn hfree

/-- Exact set-theoretic Erdős–Szekeres value $\widehat{N}(3) = 2$. -/
theorem setErdosSzekeresNumber_three : setErdosSzekeresNumber 3 = 2 := by
  obtain ⟨hlb, hub⟩ := setErdosSzekeresNumber_bounds (by decide : 2 ≤ 3)
  have h1 : 2 ^ (3 - 2) = 2 := by decide
  have h2 : (2 * 3 - 4).choose (3 - 2) = 2 := by decide
  omega

/-- Exact set-theoretic Erdős–Szekeres value $\widehat{N}(4) = 4$: any configuration of 5 vertices
contains either a 4-cap (hence a weak 4-gon) or a weak 4-gon directly. -/
theorem setErdosSzekeresNumber_four : setErdosSzekeresNumber 4 = 4 := by
  obtain ⟨hlb, _⟩ := setErdosSzekeresNumber_bounds (by decide : 2 ≤ 4)
  refine le_antisymm ?_ (by simpa using hlb)
  rw [setErdosSzekeresNumber_def]
  obtain ⟨S₀, _, hv₀, hf₀⟩ := exists_realizable_weakNGonFree (by decide : 2 ≤ 4)
  refine csSup_le ⟨2 ^ (4 - 2), S₀, hv₀, hf₀⟩ fun k ⟨S, hverts, hfree⟩ ↦ ?_
  by_contra hgt
  have hcard : (4 - 1).choose 2 + 2 ≤ S.card := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
    have hc : (4 - 1).choose 2 + 2 = 5 := by decide
    omega
  rcases S.exists_four_cap_or_weakNGon_of_le_card (by decide : 3 ≤ 4) hcard with ⟨C, hC⟩ | hgon
  · exact (Configuration.isWeakNGonFree_iff.mp hfree) (hC.hasWeakNGon (by decide))
  · exact (Configuration.isWeakNGonFree_iff.mp hfree) hgon

/-- Every weak `n`-gon, `a`-cap, `b`-cup free configuration (`a, b ≥ 2`) has size at most
`setErdosTuzaValtrNumber n a b`. -/
theorem Configuration.card_le_setErdosTuzaValtrNumber {V : Type*} [LinearOrder V]
    {S : Configuration V} {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hfree : S.IsWeakNGonFree n) (hcap : S.IsCapFree a) (hcup : S.IsCupFree b) :
    S.card ≤ setErdosTuzaValtrNumber n a b := by
  rw [setErdosTuzaValtrNumber_def]; exact S.card_le_sSup_etvFreeSizes ha hb hfree hcap hcup

private lemma small_mem_setETVSizes (k n a b : ℕ) (hk : 2 * k ≤ n + 1) (ha : k < a) (hb : k < b) :
    k ∈ { m : ℕ | ∃ S : Configuration (Fin m),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b } := by
  refine ⟨⟨Finset.univ, fun _ ↦ False, fun _ hf ↦ hf.elim⟩, rfl, ?_, ?_, ?_⟩
  · rw [Configuration.isWeakNGonFree_iff, Configuration.hasWeakNGon_iff]; rintro ⟨C₁, C₂, hwn⟩
    obtain ⟨a', b', hab, hg⟩ := Configuration.isWeakNGon_iff.mp hwn
    obtain ⟨_, _, h₁, h₂⟩ := Configuration.isWeakABGon_iff.mp hg
    have hc₁ : a' ≤ k := h₁.card_eq ▸ (by simpa using Finset.card_le_univ C₁)
    have hc₂ : b' ≤ k := h₂.card_eq ▸ (by simpa using Finset.card_le_univ C₂)
    omega
  · rw [Configuration.isCapFree_iff]; rintro ⟨C, hC⟩
    have hc : a ≤ k := hC.card_eq ▸ (by simpa using Finset.card_le_univ C); omega
  · rw [Configuration.isCupFree_iff]; rintro ⟨C, hC⟩
    have hc : b ≤ k := hC.card_eq ▸ (by simpa using Finset.card_le_univ C); omega

/-- Attainment of $\widehat{N}(n, a, b)$ (`a, b ≥ 2`) by a configuration on
`Fin (setErdosTuzaValtrNumber n a b)`. -/
theorem exists_configuration_setErdosTuzaValtrNumber {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ S : Configuration (Fin (setErdosTuzaValtrNumber n a b)),
      S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b := by
  let A := { m : ℕ | ∃ S : Configuration (Fin m),
    S.verts = Finset.univ ∧ S.IsWeakNGonFree n ∧ S.IsCapFree a ∧ S.IsCupFree b }
  have hmem := Nat.sSup_mem (s := A)
    ⟨0, small_mem_setETVSizes 0 n a b (by omega) (by omega) (by omega)⟩
    (bddAbove_etvFreeSizes ha hb)
  rwa [← setErdosTuzaValtrNumber_def] at hmem

/-- Lower and upper bounds for $\widehat{N}(n, a, b)$ on any admissible triplet $(n, a, b)$:
$\sum_{i = n + 2 - b}^{a} \binom{n - 2}{i - 2} \le \widehat{N}(n, a, b) \le
\binom{a + b - 4}{a - 2}$. -/
theorem setErdosTuzaValtrNumber_bounds {n a b : ℕ} (ht : IsTriplet n a b) :
    (∑ i ∈ Finset.Icc (n + 2 - b) a, (n - 2).choose (i - 2)) ≤ setErdosTuzaValtrNumber n a b ∧
      setErdosTuzaValtrNumber n a b ≤ (a + b - 4).choose (a - 2) := by
  obtain ⟨ha2, hb2, _, hbn, _⟩ := isTriplet_iff.mp ht
  refine ⟨?_, by rw [setErdosTuzaValtrNumber_def]; exact sSup_etvFreeSizes_le_choose ha2 hb2⟩
  obtain ⟨S, _, hverts, hngon, hcap, hcup⟩ := exists_realizable_weakNGonFree_capFree_cupFree ht
  have hcard : S.card = ∑ j ∈ Finset.Icc (n - b) (a - 2), (n - 2).choose j := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  rw [sum_Icc_choose_sub_two_eq ha2 hbn, ← hcard]
  exact S.card_le_setErdosTuzaValtrNumber ha2 hb2 hngon hcap hcup

/-- Set-theoretic boundary identity $\widehat{N}(a + b - 2, a, b) = \binom{a + b - 4}{a - 2}$
for all $a, b \ge 2$. -/
theorem setErdosTuzaValtrNumber_add_sub_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    setErdosTuzaValtrNumber (a + b - 2) a b = (a + b - 4).choose (a - 2) := by
  have ht : IsTriplet (a + b - 2) a b := isTriplet_iff.mpr ⟨ha, hb, by omega, by omega, le_rfl⟩
  obtain ⟨hlb, hub⟩ := setErdosTuzaValtrNumber_bounds ht
  have heq : (a + b - 2) + 2 - b = a := by omega
  have hn2 : (a + b - 2) - 2 = a + b - 4 := by omega
  rw [heq, Finset.Icc_self, Finset.sum_singleton, hn2] at hlb
  exact le_antisymm hub hlb

/-- Set-theoretic Erdős–Tuza–Valtr conjecture equality at $n = a + b - 2$ for all $a, b \ge 2$. -/
theorem setErdosTuzaValtrNumber_add_sub_two_eq_sum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    setErdosTuzaValtrNumber (a + b - 2) a b =
      ∑ i ∈ Finset.Icc ((a + b - 2) + 2 - b) a, (a + b - 2 - 2).choose (i - 2) := by
  have heq : (a + b - 2) + 2 - b = a := by omega
  have hn2 : a + b - 2 - 2 = a + b - 4 := by omega
  rw [setErdosTuzaValtrNumber_add_sub_two ha hb, heq, Finset.Icc_self, Finset.sum_singleton, hn2]

/-- Set-theoretic boundary identity $\widehat{N}(a + b - 3, a, b) = \binom{a + b - 4}{a - 2}$
for all $a, b \ge 2$. -/
theorem setErdosTuzaValtrNumber_add_sub_three {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    setErdosTuzaValtrNumber (a + b - 3) a b = (a + b - 4).choose (a - 2) := by
  rcases eq_or_lt_of_le ha with rfl | ha3
  · rw [setErdosTuzaValtrNumber_def]
    have h1 := small_mem_setETVSizes 1 (2 + b - 3) 2 b (by omega) (by decide) hb
    have hub := sSup_etvFreeSizes_le_choose (n := 2 + b - 3) le_rfl hb
    have hlb := le_csSup (bddAbove_etvFreeSizes (n := 2 + b - 3) le_rfl hb) h1
    have hch : (2 + b - 4).choose (2 - 2) = 1 := by simp
    omega
  · rcases eq_or_lt_of_le hb with rfl | hb3
    · rw [setErdosTuzaValtrNumber_def]
      have h1 := small_mem_setETVSizes 1 (a + 2 - 3) a 2 (by omega) ha (by decide)
      have hub := sSup_etvFreeSizes_le_choose (n := a + 2 - 3) ha le_rfl
      have hlb := le_csSup (bddAbove_etvFreeSizes (n := a + 2 - 3) ha le_rfl) h1
      have hch : (a + 2 - 4).choose (a - 2) = 1 :=
        (congrArg (·.choose (a - 2)) (by omega : a + 2 - 4 = a - 2)).trans (Nat.choose_self _)
      omega
    · have ht : IsTriplet (a + b - 3) a b :=
        isTriplet_iff.mpr ⟨ha, hb, by omega, by omega, by omega⟩
      obtain ⟨hlb, hub⟩ := setErdosTuzaValtrNumber_bounds ht
      have hlo : (a + b - 3) + 2 - b = a - 1 := by omega
      have hn2 : (a + b - 3) - 2 = a + b - 5 := by omega
      have hIcc : Finset.Icc (a - 1) a = {a - 1, a} := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hpascal : (a + b - 4).choose (a - 2) =
          (a + b - 5).choose (a - 1 - 2) + (a + b - 5).choose (a - 2) := by
        have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
        have h2 : a - 2 = (a - 3) + 1 := by omega
        have h3 : a - 1 - 2 = a - 3 := by omega
        rw [h1, h3, h2, Nat.choose_succ_succ]
      rw [hlo, hn2, hIcc, Finset.sum_pair (by omega), ← hpascal] at hlb
      exact le_antisymm hub hlb

/-- Set-theoretic Erdős–Tuza–Valtr conjecture equality at $n = a + b - 3$ for all $a, b \ge 3$
(where $(a + b - 3, a, b)$ is an admissible triplet). -/
theorem setErdosTuzaValtrNumber_add_sub_three_eq_sum {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    setErdosTuzaValtrNumber (a + b - 3) a b =
      ∑ i ∈ Finset.Icc ((a + b - 3) + 2 - b) a, (a + b - 3 - 2).choose (i - 2) := by
  rw [setErdosTuzaValtrNumber_add_sub_three (by omega) (by omega)]
  have hlo : (a + b - 3) + 2 - b = a - 1 := by omega
  have hn2 : a + b - 3 - 2 = a + b - 5 := by omega
  have hIcc : Finset.Icc (a - 1) a = {a - 1, a} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hlo, hn2, hIcc, Finset.sum_pair (by omega)]
  have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
  have h2 : a - 2 = (a - 3) + 1 := by omega
  have h3 : a - 1 - 2 = a - 3 := by omega
  rw [h1, h3, h2, Nat.choose_succ_succ]

/-- Exact set-theoretic main theorem (binomial form): for all $n \ge 3$,
$\widehat{N}(n, 4, n) = \binom{n - 1}{2} + 1$. -/
theorem setErdosTuzaValtrNumber_four_eq_choose {n : ℕ} (hn : 3 ≤ n) :
    setErdosTuzaValtrNumber n 4 n = (n - 1).choose 2 + 1 := by
  have hub : setErdosTuzaValtrNumber n 4 n ≤ (n - 1).choose 2 + 1 := by
    rw [setErdosTuzaValtrNumber_def]
    refine csSup_le ⟨0, small_mem_setETVSizes 0 n 4 n (by omega) (by decide) (by omega)⟩
      fun k ⟨S, hverts, hngon, hcap, _⟩ ↦ ?_
    by_contra hgt
    have hcard : (n - 1).choose 2 + 2 ≤ S.card := by
      rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]; omega
    rcases S.exists_four_cap_or_weakNGon_of_le_card hn hcard with h4 | hgon
    · exact (Configuration.isCapFree_iff.mp hcap) h4
    · exact (Configuration.isWeakNGonFree_iff.mp hngon) hgon
  refine le_antisymm hub ?_
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [setErdosTuzaValtrNumber_def]
    have hle := le_csSup (bddAbove_etvFreeSizes (n := 3) (a := 4) (b := 3) (by decide) (by decide))
      (small_mem_setETVSizes 2 3 4 3 (by decide) (by decide) (by decide))
    have hch : (3 - 1).choose 2 + 1 = 2 := by decide
    omega
  · have ht : IsTriplet n 4 n := isTriplet_iff.mpr ⟨by decide, by omega, hn4, le_rfl, by omega⟩
    have hlb := (setErdosTuzaValtrNumber_bounds ht).1
    rwa [sum_Icc_sub_two_four_choose hn] at hlb

/-- Exact set-theoretic Erdős–Tuza–Valtr conjecture evaluation at $(n, 4, n)$ for all $n \ge 3$:
$\widehat{N}(n, 4, n) = \sum_{i = n + 2 - n}^{4} \binom{n - 2}{i - 2}$. -/
theorem setErdosTuzaValtrNumber_four {n : ℕ} (hn : 3 ≤ n) :
    setErdosTuzaValtrNumber n 4 n =
      ∑ i ∈ Finset.Icc (n + 2 - n) 4, (n - 2).choose (i - 2) := by
  rw [setErdosTuzaValtrNumber_four_eq_choose hn, sum_Icc_sub_two_four_choose hn]

end SetExtremalTheorems

/-! ### Main planar theorem and pyramid consequences -/

section MainPlanarTheorem

/-- Main planar theorem (monotone cardinality form): for any $n \ge 3$, every planar `x`-distinct
general-position finite point set `P` of size at least $\binom{n - 1}{2} + 2$ contains either a
planar 4-cap or a convex $n$-gon. -/
theorem exists_planarCap_four_or_planarNGon_of_le_card {n : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 3 ≤ n)
    (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    (hcard : (n - 1).choose 2 + 2 ≤ P.card) :
    EuclideanSpace.HasPlanarCap 4 P ∨ EuclideanSpace.HasPlanarNGon n P := by
  have hS_card : (n - 1).choose 2 + 2 ≤ (planarConfig P).card := by
    rwa [planarConfig_card]
  rcases (planarConfig P).exists_four_cap_or_weakNGon_of_le_card hn hS_card with hcap | hgon
  · exact .inl ((exists_isACap_planarConfig_iff hP (by decide)).mp hcap)
  · exact .inr ((hasWeakNGon_planarConfig_iff hP hn).mp hgon)

/-- Main planar theorem: for any $n \ge 3$, every planar `x`-distinct general-position set `P` of
exact size $\binom{n - 1}{2} + 2$ determines either a planar 4-cap or a convex $n$-gon. -/
theorem exists_planarCap_four_or_planarNGon {n : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 3 ≤ n)
    (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    (hcard : P.card = (n - 1).choose 2 + 2) :
    EuclideanSpace.HasPlanarCap 4 P ∨ EuclideanSpace.HasPlanarNGon n P :=
  exists_planarCap_four_or_planarNGon_of_le_card hn hP hcard.symm.le

private lemma isPlanarGeneralPosition_map_planarReflectY_iff
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.IsPlanarGeneralPosition
        (P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding) ↔
      EuclideanSpace.IsPlanarGeneralPosition P := by
  have hgp : EuclideanSpace.IsInGeneralPositionSet
        (P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding) ↔
      EuclideanSpace.IsInGeneralPositionSet P :=
    EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff
      EuclideanSpace.planarReflectY.toAffineEquiv P
  rw [EuclideanSpace.isPlanarGeneralPosition_iff, EuclideanSpace.isPlanarGeneralPosition_iff]
  refine and_congr hgp ⟨fun hinj p hp q hq hpq0 ↦
    EuclideanSpace.planarReflectY.injective (hinj
      (Finset.mem_map.mpr ⟨p, hp, rfl⟩) (Finset.mem_map.mpr ⟨q, hq, rfl⟩) (by simp [hpq0])),
    fun hinj u hu v hv huv0 ↦ ?_⟩
  rcases Finset.mem_map.mp hu with ⟨p, hp, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨q, hq, rfl⟩
  congr 1; exact hinj hp hq huv0

private lemma hasPlanarNGon_map_planarReflectY_iff (n : ℕ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.HasPlanarNGon n (P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding) ↔
      EuclideanSpace.HasPlanarNGon n P := by
  have hfwd : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), EuclideanSpace.HasPlanarNGon n S →
      EuclideanSpace.HasPlanarNGon n
        (S.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding) := by
    intro S hS; rw [EuclideanSpace.hasPlanarNGon_def] at hS ⊢
    rcases hS with ⟨Q, hQS, hQcard, hQconv⟩
    exact ⟨Q.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding,
      Finset.map_subset_map.mpr hQS, by simp [hQcard],
      (EuclideanSpace.isInConvexPositionSet_map_affineEquiv_iff
        EuclideanSpace.planarReflectY.toAffineEquiv Q).mpr hQconv⟩
  exact ⟨fun h ↦ EuclideanSpace.map_planarReflectY_map_planarReflectY P ▸ hfwd _ h, hfwd P⟩

private lemma hasPlanarCap_map_planarReflectY_iff (a : ℕ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.HasPlanarCap a (P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding) ↔
      EuclideanSpace.HasPlanarCup a P := by
  rw [EuclideanSpace.hasPlanarCap_def, EuclideanSpace.hasPlanarCup_def]
  constructor
  · rintro ⟨A', hA'P, hA'⟩
    let B := A'.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding
    have hBA' : B.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding = A' :=
      EuclideanSpace.map_planarReflectY_map_planarReflectY A'
    have hBP : B ⊆ P := by
      simpa [B] using Finset.map_subset_map
        (f := EuclideanSpace.planarReflectY.toEquiv.toEmbedding) |>.mpr hA'P
    exact ⟨B, hBP, EuclideanSpace.isPlanarCup_iff_isPlanarCap_planarReflectY.mpr (hBA' ▸ hA')⟩
  · rintro ⟨B, hBP, hB⟩
    exact ⟨B.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding,
      Finset.map_subset_map.mpr hBP,
      EuclideanSpace.isPlanarCup_iff_isPlanarCap_planarReflectY.mp hB⟩

private lemma hasPlanarCup_map_planarReflectY_iff (b : ℕ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.HasPlanarCup b (P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding) ↔
      EuclideanSpace.HasPlanarCap b P := by
  have h := hasPlanarCap_map_planarReflectY_iff b
    (P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding)
  rw [EuclideanSpace.map_planarReflectY_map_planarReflectY] at h
  exact h.symm

/-- Vertically reflected main planar theorem (monotone cardinality form): for any $n \ge 3$, every
planar `x`-distinct general-position set `P` of size at least $\binom{n - 1}{2} + 2$ contains
either a planar 4-cup or a convex $n$-gon. -/
theorem exists_planarCup_four_or_planarNGon_of_le_card {n : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 3 ≤ n)
    (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    (hcard : (n - 1).choose 2 + 2 ≤ P.card) :
    EuclideanSpace.HasPlanarCup 4 P ∨ EuclideanSpace.HasPlanarNGon n P := by
  let P' := P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding
  have hP' : EuclideanSpace.IsPlanarGeneralPosition P' :=
    (isPlanarGeneralPosition_map_planarReflectY_iff P).mpr hP
  have hcard' : (n - 1).choose 2 + 2 ≤ P'.card := by simpa [P'] using hcard
  rcases exists_planarCap_four_or_planarNGon_of_le_card hn hP' hcard' with hcap | hgon
  · exact .inl ((hasPlanarCap_map_planarReflectY_iff 4 P).mp hcap)
  · exact .inr ((hasPlanarNGon_map_planarReflectY_iff n P).mp hgon)

/-- Vertically reflected main planar theorem (exact cardinality form): for any $n \ge 3$, every
planar `x`-distinct general-position set `P` of size $\binom{n - 1}{2} + 2$ determines either a
planar 4-cup or a convex $n$-gon. -/
theorem exists_planarCup_four_or_planarNGon {n : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 3 ≤ n)
    (hP : EuclideanSpace.IsPlanarGeneralPosition P)
    (hcard : P.card = (n - 1).choose 2 + 2) :
    EuclideanSpace.HasPlanarCup 4 P ∨ EuclideanSpace.HasPlanarNGon n P :=
  exists_planarCup_four_or_planarNGon_of_le_card hn hP hcard.symm.le

/-- Shear-perturbation corollary for general-position sets without `x`-distinctness: for $n \ge 3$
and any finite general-position set `P` of size at least $\binom{n - 1}{2} + 2$, either `P`
contains a convex $n$-gon directly or some invertible linear shear of `P` is in `x`-distinct
general position and contains a planar 4-cap. -/
theorem exists_shear_planarCap_four_or_planarNGon_of_le_card {n : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 3 ≤ n)
    (hP : EuclideanSpace.IsInGeneralPositionSet P)
    (hcard : (n - 1).choose 2 + 2 ≤ P.card) :
    (∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.IsPlanarGeneralPosition (P.map L.toEquiv.toEmbedding) ∧
      EuclideanSpace.HasPlanarCap 4 (P.map L.toEquiv.toEmbedding)) ∨
    EuclideanSpace.HasPlanarNGon n P := by
  obtain ⟨L, hL_gp, hL_card, hL_conv⟩ :=
    EuclideanSpace.exists_linearEquiv_isPlanarGeneralPosition hP
  rcases exists_planarCap_four_or_planarNGon_of_le_card hn hL_gp (hL_card.symm ▸ hcard) with
    hcap | hgon
  · exact .inl ⟨L, hL_gp, hcap⟩
  · rw [EuclideanSpace.hasPlanarNGon_def] at hgon ⊢
    rcases hgon with ⟨Q', hQ'P, hQ'card, hQ'conv⟩
    let Q := Q'.map L.symm.toEquiv.toEmbedding
    have hQQ' : Q.map L.toEquiv.toEmbedding = Q' := by ext y; simp [Q]
    have hQP : Q ⊆ P := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hQ'P hy) with ⟨x, hxP, rfl⟩
      simpa using hxP
    exact .inr ⟨Q, hQP, by simpa [Q] using hQ'card, (hL_conv Q).mp (hQQ' ▸ hQ'conv)⟩

/-- Symmetry of the planar Erdős–Tuza–Valtr extremal number under swapping `a` and `b` via vertical
reflection `EuclideanSpace.planarReflectY`. -/
theorem etvNumber_symm (n a b : ℕ) :
    EuclideanSpace.etvNumber n a b = EuclideanSpace.etvNumber n b a := by
  let E₁ := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    EuclideanSpace.IsPlanarGeneralPosition P ∧
      ¬ EuclideanSpace.HasPlanarNGon n P ∧ ¬ EuclideanSpace.HasPlanarCap a P ∧
      ¬ EuclideanSpace.HasPlanarCup b P ∧ P.card = m}
  let E₂ := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    EuclideanSpace.IsPlanarGeneralPosition P ∧
      ¬ EuclideanSpace.HasPlanarNGon n P ∧ ¬ EuclideanSpace.HasPlanarCap b P ∧
      ¬ EuclideanSpace.HasPlanarCup a P ∧ P.card = m}
  have hEq : E₁ = E₂ := by
    ext m; constructor
    · rintro ⟨P, hP, hng, hcap, hcup, rfl⟩
      exact ⟨P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding,
        (isPlanarGeneralPosition_map_planarReflectY_iff P).mpr hP,
        mt (hasPlanarNGon_map_planarReflectY_iff n P).mp hng,
        mt (hasPlanarCap_map_planarReflectY_iff b P).mp hcup,
        mt (hasPlanarCup_map_planarReflectY_iff a P).mp hcap,
        Finset.card_map _⟩
    · rintro ⟨P, hP, hng, hcap, hcup, rfl⟩
      exact ⟨P.map EuclideanSpace.planarReflectY.toEquiv.toEmbedding,
        (isPlanarGeneralPosition_map_planarReflectY_iff P).mpr hP,
        mt (hasPlanarNGon_map_planarReflectY_iff n P).mp hng,
        mt (hasPlanarCap_map_planarReflectY_iff a P).mp hcup,
        mt (hasPlanarCup_map_planarReflectY_iff b P).mp hcap,
        Finset.card_map _⟩
  change sSup E₁ = sSup E₂
  rw [hEq]

/-- Exact planar Erdős–Tuza–Valtr evaluation $N(n, 4, n) = \binom{n - 1}{2} + 1$ for all
$n \ge 3$. -/
theorem etvNumber_four_eq_choose {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace.etvNumber n 4 n = (n - 1).choose 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · let E := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.IsPlanarGeneralPosition P ∧
        ¬ EuclideanSpace.HasPlanarNGon 3 P ∧ ¬ EuclideanSpace.HasPlanarCap 4 P ∧
        ¬ EuclideanSpace.HasPlanarCup 3 P ∧ P.card = m}
    change sSup E = (3 - 1).choose 2 + 1
    have hch : (3 - 1).choose 2 + 1 = 2 := by decide
    rw [hch]
    obtain ⟨P₀, hP₀_gp, hP₀_card, hP₀_ng⟩ :=
      EuclideanSpace.exists_planar_no_nGon (by decide : 3 ≤ 3)
    have hP₀_card2 : P₀.card = 2 := by simpa using hP₀_card
    have h2 : 2 ∈ E := by
      refine ⟨P₀, hP₀_gp, hP₀_ng, ?_, ?_, hP₀_card2⟩
      · rw [EuclideanSpace.hasPlanarCap_def]; rintro ⟨A, hAP₀, hA⟩
        have hAc : A.card = 4 := (EuclideanSpace.isPlanarCap_def 4 A ▸ hA).1
        have hle := Finset.card_le_card hAP₀; omega
      · rw [EuclideanSpace.hasPlanarCup_def]; rintro ⟨B, hBP₀, hB⟩
        have hBc : B.card = 3 := (EuclideanSpace.isPlanarCup_def 3 B ▸ hB).1
        have hle := Finset.card_le_card hBP₀; omega
    have hub : ∀ m ∈ E, m ≤ 2 := by
      rintro m ⟨P, hPgp, hPng, hPcap, _, rfl⟩
      by_contra hgt
      have hge3 : (3 - 1).choose 2 + 2 ≤ P.card := by
        have hc3 : (3 - 1).choose 2 + 2 = 3 := by decide
        omega
      rcases exists_planarCap_four_or_planarNGon_of_le_card (by decide : 3 ≤ 3) hPgp hge3 with
        hcap | hng
      · exact hPcap hcap
      · exact hPng hng
    exact le_antisymm (csSup_le ⟨2, h2⟩ hub) (le_csSup ⟨2, hub⟩ h2)
  · have ht : IsTriplet n 4 n := isTriplet_iff.mpr ⟨by decide, by omega, hn4, le_rfl, by omega⟩
    have hst : EuclideanSpace.etvStatement n 4 n := by
      refine etvStatement_of_configuration_bound ht fun k S hverts hngon hcap _ ↦ ?_
      rw [sum_Icc_zero_two_choose hn]
      by_contra hgt
      have hcard : (n - 1).choose 2 + 2 ≤ S.card := by
        rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]; omega
      rcases S.exists_four_cap_or_weakNGon_of_le_card hn hcard with h4 | hgon
      · exact (Configuration.isCapFree_iff.mp hcap) h4
      · exact (Configuration.isWeakNGonFree_iff.mp hngon) hgon
    rw [EuclideanSpace.etvStatement_def] at hst
    exact hst.trans (sum_Icc_zero_two_choose hn)

/-- Main Erdős–Tuza–Valtr equality statement: for any $n \ge 3$, $P(n, 4, n)$ holds. -/
theorem etvStatement_four {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace.etvStatement n 4 n := by
  rw [EuclideanSpace.etvStatement_def, etvNumber_four_eq_choose hn, sum_Icc_zero_two_choose hn]

/-- Exact planar Erdős–Tuza–Valtr evaluation $N(n, n, 4) = \binom{n - 1}{2} + 1$ for all
$n \ge 3$. -/
theorem etvNumber_four_right_eq_choose {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace.etvNumber n n 4 = (n - 1).choose 2 + 1 := by
  rw [etvNumber_symm n n 4, etvNumber_four_eq_choose hn]

/-- Mirror-symmetric Erdős–Tuza–Valtr equality statement: for any $n \ge 3$, $P(n, n, 4)$ holds. -/
theorem etvStatement_four_right {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace.etvStatement n n 4 := by
  rw [EuclideanSpace.etvStatement_def, etvNumber_four_right_eq_choose hn,
    sum_Icc_four_right_choose hn]

/-- Downward pyramid corollary on the left branch: for every Erdős–Tuza–Valtr triplet $(n, a, b)$
with $a \le 4$, the equality $P(n, a, b)$ holds unconditionally. -/
theorem etvStatement_of_le_four {n a b : ℕ} (ht : EuclideanSpace.IsETVTriplet n a b)
    (ha : a ≤ 4) : EuclideanSpace.etvStatement n a b := by
  obtain ⟨ha2, han, hb2, hbn, hsum⟩ := EuclideanSpace.isETVTriplet_def n a b |>.mp ht
  by_cases hn4 : 4 ≤ n
  · have ht4 : EuclideanSpace.IsETVTriplet n 4 n :=
      (EuclideanSpace.isETVTriplet_def n 4 n).mpr ⟨by decide, hn4, by omega, le_rfl, by omega⟩
    exact EuclideanSpace.etvStatement_mono ht4 ht ha hbn (etvStatement_four (by omega))
  · by_cases hn2 : n = a + b - 2
    · rw [hn2]; exact EuclideanSpace.etvStatement_add_sub_two ha2 hb2
    · have hn3 : n = a + b - 3 := by omega
      rw [hn3]; exact EuclideanSpace.etvStatement_add_sub_three (by omega) (by omega)

/-- Downward pyramid corollary on the right branch: for every Erdős–Tuza–Valtr triplet $(n, a, b)$
with $b \le 4$, the equality $P(n, a, b)$ holds unconditionally. -/
theorem etvStatement_of_le_four_right {n a b : ℕ} (ht : EuclideanSpace.IsETVTriplet n a b)
    (hb : b ≤ 4) : EuclideanSpace.etvStatement n a b := by
  obtain ⟨ha2, han, hb2, hbn, hsum⟩ := EuclideanSpace.isETVTriplet_def n a b |>.mp ht
  by_cases hn4 : 4 ≤ n
  · have ht4 : EuclideanSpace.IsETVTriplet n n 4 :=
      (EuclideanSpace.isETVTriplet_def n n 4).mpr ⟨by omega, le_rfl, by decide, hn4, by omega⟩
    exact EuclideanSpace.etvStatement_mono ht4 ht han hb (etvStatement_four_right (by omega))
  · by_cases hn2 : n = a + b - 2
    · rw [hn2]; exact EuclideanSpace.etvStatement_add_sub_two ha2 hb2
    · have hn3 : n = a + b - 3 := by omega
      rw [hn3]; exact EuclideanSpace.etvStatement_add_sub_three (by omega) (by omega)

end MainPlanarTheorem

/-! ### Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Intended-domain joint non-vacuity for every $n \ge 3$: there exists a planar `x`-distinct
general-position set `P` of size $\binom{n - 1}{2} + 2$ avoiding both planar 4-caps and planar
$n$-cups, so `planarConfig P` is a realizable configuration simultaneously satisfying all
hypotheses of the main laced-cup theorem (`IsCapFree 4`, `IsCupFree n`,
`card = (n - 1).choose 2 + 2`) and forcing both a pair of interweaved laced $(n - 1)$-cups and a
convex $n$-gon in `P`. -/
theorem exists_planar_realizable_witness_all_n {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.IsPlanarGeneralPosition P ∧
      P.card = (n - 1).choose 2 + 2 ∧
      ¬ EuclideanSpace.HasPlanarCap 4 P ∧
      ¬ EuclideanSpace.HasPlanarCup n P ∧
      (planarConfig P).IsRealizable ∧
      (planarConfig P).card = (n - 1).choose 2 + 2 ∧
      (planarConfig P).IsCapFree 4 ∧
      (planarConfig P).IsCupFree n ∧
      (∃ C₁ C₂, (planarConfig P).AreInterweaved C₁ C₂ ∧
        (planarConfig P).IsLaced n C₁ ∧ (planarConfig P).IsLaced n C₂) ∧
      EuclideanSpace.HasPlanarNGon n P := by
  obtain ⟨E, hEgp, hEcard, hEcap, hEcup⟩ :=
    EuclideanSpace.exists_planar_no_cap_no_cup (by decide : 2 ≤ 4) (by omega : 2 ≤ n)
  have h4n : 4 + n - 4 = n := by omega
  have h42 : 4 - 2 = 2 := rfl
  rw [h4n, h42] at hEcard
  have hle : (n - 1).choose 2 + 2 ≤ E.card := hEcard ▸ choose_two_add_two_le_choose_two hn
  obtain ⟨P, hPE, hPcard⟩ := Finset.exists_subset_card_eq hle
  have hP : EuclideanSpace.IsPlanarGeneralPosition P := hEgp.subset hPE
  have hPcap : ¬ EuclideanSpace.HasPlanarCap 4 P := by
    rw [EuclideanSpace.hasPlanarCap_def] at hEcap ⊢
    exact fun ⟨A, hAP, hA⟩ ↦ hEcap ⟨A, hAP.trans hPE, hA⟩
  have hPcup : ¬ EuclideanSpace.HasPlanarCup n P := by
    rw [EuclideanSpace.hasPlanarCup_def] at hEcup ⊢
    exact fun ⟨B, hBP, hB⟩ ↦ hEcup ⟨B, hBP.trans hPE, hB⟩
  have hScard : (planarConfig P).card = (n - 1).choose 2 + 2 := (planarConfig_card P).trans hPcard
  have hScap : (planarConfig P).IsCapFree 4 := (isCapFree_planarConfig_iff hP (by decide)).mpr hPcap
  have hScup : (planarConfig P).IsCupFree n := (isCupFree_planarConfig_iff hP (by omega)).mpr hPcup
  have hinter := (planarConfig P).exists_interweaved_laced_of_card_eq hn hScap hScup hScard
  have hngon : EuclideanSpace.HasPlanarNGon n P :=
    (exists_planarCap_four_or_planarNGon hn hP hPcard).resolve_left hPcap
  exact ⟨P, hP, hPcard, hPcap, hPcup, isRealizable_planarConfig hP, hScard, hScap, hScup,
    hinter, hngon⟩

/-- Concrete $n = 5$ intended-domain witness: 8 points in planar `x`-distinct general position in
`EuclideanSpace ℝ (Fin 2)` avoiding both 4-caps and 5-cups, whose realizable configuration contains
interweaved laced 4-cups and determines a convex pentagon. -/
theorem exists_planar_witness_five :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.IsPlanarGeneralPosition P ∧
      P.card = 8 ∧
      ¬ EuclideanSpace.HasPlanarCap 4 P ∧
      ¬ EuclideanSpace.HasPlanarCup 5 P ∧
      (planarConfig P).IsRealizable ∧
      (∃ C₁ C₂, (planarConfig P).AreInterweaved C₁ C₂ ∧
        (planarConfig P).IsLaced 5 C₁ ∧ (planarConfig P).IsLaced 5 C₂) ∧
      EuclideanSpace.HasPlanarNGon 5 P := by
  obtain ⟨P, hP, hcard, hcap, hcup, hreal, _, _, _, hinter, hngon⟩ :=
    exists_planar_realizable_witness_all_n (by decide : 3 ≤ 5)
  have h8 : (5 - 1).choose 2 + 2 = 8 := by decide
  exact ⟨P, hP, hcard.trans h8, hcap, hcup, hreal, hinter, hngon⟩

end NonVacuityWitnesses

/-! ### Concrete realizable 6-point benchmark and realizable errata witnesses -/

section ConcreteBenchmarksAndErrata

private lemma isPlanarGeneralPosition_of_planarSlope_ne {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hsl : ∀ ⦃p q r : EuclideanSpace ℝ (Fin 2)⦄, p ∈ P → q ∈ P → r ∈ P →
      p 0 < q 0 → q 0 < r 0 → EuclideanSpace.planarSlope p q ≠ EuclideanSpace.planarSlope q r) :
    EuclideanSpace.IsPlanarGeneralPosition P := by
  classical
  rw [EuclideanSpace.isPlanarGeneralPosition_iff]
  refine ⟨EuclideanSpace.isInGeneralPositionSet_iff.mpr fun s hsP hscard ↦ ?_, hinj⟩
  rcases le_or_gt s.card 2 with hs2 | hs3
  · rcases le_or_gt s.card 1 with hs1 | hs_eq2
    · have hsub : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hs1)
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
      exact EuclideanSpace.isInGeneralPositionSet_iff.mp
        (EuclideanSpace.isInConvexPositionSet_pair u v).isInGeneralPositionSet
        {u, v} Finset.Subset.rfl hscard
  · have hs_eq3 : s.card = 3 := by omega
    let e := (s.map planarToLex).orderEmbOfFin (by rw [Finset.card_map, hs_eq3])
    have hmem : ∀ i : Fin 3, ∃ p ∈ s, planarToLex p = e i := fun i ↦
      Finset.mem_map.mp (Finset.orderEmbOfFin_mem _ _ i)
    choose pt hpt_s hpt_eq using hmem
    have hlt0 : ∀ {i j : Fin 3}, i < j → pt i 0 < pt j 0 := fun {i j} hij ↦ by
      have hlex : planarToLex (pt i) < planarToLex (pt j) := by
        rw [hpt_eq i, hpt_eq j]; exact e.lt_iff_lt.mpr hij
      rw [planarToLex_apply, planarToLex_apply, Prod.Lex.toLex_lt_toLex] at hlex
      rcases hlex with h | ⟨h0, h1⟩
      · exact h
      · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
          (hinj (hsP (hpt_s i)) (hsP (hpt_s j)) h0)) h1.ne
    have h01 : pt 0 0 < pt 1 0 := hlt0 Nat.zero_lt_one
    have h12 : pt 1 0 < pt 2 0 := hlt0 (Nat.lt_succ_self 1)
    have haf3 : AffineIndependent ℝ ![pt 0, pt 1, pt 2] :=
      (EuclideanSpace.affineIndependent_three_iff_planarSlope_ne h01 h12).mpr
        (hsl (hsP (hpt_s 0)) (hsP (hpt_s 1)) (hsP (hpt_s 2)) h01 h12)
    let f : Fin 3 → s := fun i ↦ ⟨pt i, hpt_s i⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have h0 : pt i 0 = pt j 0 := congrArg (fun z : s ↦ z.1 0) hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd h0 (hlt0 hlt).ne
      · rfl
      · exact absurd h0 (hlt0 hgt).ne'
    let eqv : Fin 3 ≃ s := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_coe, hs_eq3]⟩)
    have hcomp : ((![pt 0, pt 1, pt 2] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ∘
        eqv.symm.toEmbedding) = ((↑) : s → EuclideanSpace ℝ (Fin 2)) := by
      ext x k
      have hx : eqv (eqv.symm x) = x := eqv.apply_symm_apply x
      have hpt : (![pt 0, pt 1, pt 2] : Fin 3 → EuclideanSpace ℝ (Fin 2)) (eqv.symm x) =
          (f (eqv.symm x)).1 := by
        rcases eqv.symm x with ⟨iv, hi⟩
        match iv with | 0 => rfl | 1 => rfl | 2 => rfl
      change (![pt 0, pt 1, pt 2] (eqv.symm x)) k = x.1 k
      rw [hpt]; exact congrArg (fun z : s ↦ z.1 k) hx
    simpa only [hcomp] using haf3.comp_embedding eqv.symm.toEmbedding

/-- Benchmark point $A = (-4, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def figPtA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
/-- Benchmark point $B = (-3/2, -1)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def figPtB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 2, -1]
/-- Benchmark point $C = (-1/2, -3)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def figPtC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -3]
/-- Benchmark point $D = (1/2, 3)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def figPtD : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 3]
/-- Benchmark point $E = (3/2, 1)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def figPtE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 1]
/-- Benchmark point $F = (4, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def figPtF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]

/-- Unfolding equality for `figPtA`. -/
lemma figPtA_def : figPtA = WithLp.toLp 2 ![-4, 0] := by rfl
/-- Unfolding equality for `figPtB`. -/
lemma figPtB_def : figPtB = WithLp.toLp 2 ![-3 / 2, -1] := by rfl
/-- Unfolding equality for `figPtC`. -/
lemma figPtC_def : figPtC = WithLp.toLp 2 ![-1 / 2, -3] := by rfl
/-- Unfolding equality for `figPtD`. -/
lemma figPtD_def : figPtD = WithLp.toLp 2 ![1 / 2, 3] := by rfl
/-- Unfolding equality for `figPtE`. -/
lemma figPtE_def : figPtE = WithLp.toLp 2 ![3 / 2, 1] := by rfl
/-- Unfolding equality for `figPtF`. -/
lemma figPtF_def : figPtF = WithLp.toLp 2 ![4, 0] := by rfl

/-- The 6-point planar set `{figPtA, figPtB, figPtC, figPtD, figPtE, figPtF}`. -/
noncomputable def figExamplePts : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {figPtA, figPtB, figPtC, figPtD, figPtE, figPtF}

/-- Unfolding equality for `figExamplePts`. -/
lemma figExamplePts_def :
    figExamplePts = {figPtA, figPtB, figPtC, figPtD, figPtE, figPtF} := by rfl

/-- The realizable 6-vertex configuration induced by `figExamplePts`. -/
noncomputable def figExampleConfig : Configuration (ℝ ×ₗ ℝ) :=
  planarConfig figExamplePts

/-- Unfolding equality for `figExampleConfig`. -/
lemma figExampleConfig_def : figExampleConfig = planarConfig figExamplePts := by rfl

private noncomputable def figPt : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![figPtA, figPtB, figPtC, figPtD, figPtE, figPtF]

@[simp] private lemma figPt_0 : figPt 0 = figPtA := rfl
@[simp] private lemma figPt_1 : figPt 1 = figPtB := rfl
@[simp] private lemma figPt_2 : figPt 2 = figPtC := rfl
@[simp] private lemma figPt_3 : figPt 3 = figPtD := rfl
@[simp] private lemma figPt_4 : figPt 4 = figPtE := rfl
@[simp] private lemma figPt_5 : figPt 5 = figPtF := rfl

private lemma figPt_zero_strictMono : StrictMono (fun i : Fin 6 ↦ figPt i 0) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;> norm_num [figPt, figPtA, figPtB, figPtC, figPtD, figPtE, figPtF]

private lemma figPt_injective : Function.Injective figPt :=
  fun _ _ h ↦ figPt_zero_strictMono.injective (congrArg (fun p ↦ p 0) h)

private lemma figExamplePts_eq_image : figExamplePts = Finset.univ.image figPt := by
  classical
  ext p; simp only [figExamplePts, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

/-- `figExamplePts` consists of 6 distinct points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem card_figExamplePts : figExamplePts.card = 6 := by
  classical
  rw [figExamplePts_eq_image, Finset.card_image_of_injective _ figPt_injective,
    Finset.card_univ, Fintype.card_fin]

private lemma figSlope_neg_left {i j : Fin 6} (hij : i < j) (hj : (j : ℕ) ≤ 2) :
    EuclideanSpace.planarSlope (figPt i) (figPt j) < 0 := by
  fin_cases i <;> fin_cases j <;> dsimp at hij hj <;>
    first | omega | norm_num [EuclideanSpace.planarSlope_def, figPtA, figPtB, figPtC]

private lemma figSlope_neg_right {j k : Fin 6} (hjk : j < k) (hj : 3 ≤ (j : ℕ)) :
    EuclideanSpace.planarSlope (figPt j) (figPt k) < 0 := by
  fin_cases j <;> fin_cases k <;> dsimp at hjk hj <;>
    first | omega | norm_num [EuclideanSpace.planarSlope_def, figPtD, figPtE, figPtF]

private lemma figPt_one_nonpos {i : Fin 6} (hi : (i : ℕ) ≤ 2) : figPt i 1 ≤ 0 := by
  fin_cases i <;> simp at hi <;> norm_num [figPtA, figPtB, figPtC]

private lemma figPt_one_nonneg {j : Fin 6} (hj : 3 ≤ (j : ℕ)) : 0 ≤ figPt j 1 := by
  fin_cases j <;> simp at hj <;> norm_num [figPtD, figPtE, figPtF]

private lemma figSlope_cross_nonneg {i j : Fin 6} (hi : (i : ℕ) ≤ 2) (hj : 3 ≤ (j : ℕ)) :
    0 ≤ EuclideanSpace.planarSlope (figPt i) (figPt j) := by
  have hij : i < j := by change (i : ℕ) < (j : ℕ); omega
  have hdx : 0 < figPt j 0 - figPt i 0 := sub_pos.mpr (figPt_zero_strictMono hij)
  have hdy : 0 ≤ figPt j 1 - figPt i 1 := by linarith [figPt_one_nonpos hi, figPt_one_nonneg hj]
  rw [EuclideanSpace.planarSlope_def]
  exact div_nonneg hdy hdx.le

private lemma figTriple_slope_trichotomy {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    (((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨ ((i : ℕ) ≤ 2 ∧ 3 ≤ (j : ℕ))) ∧
      EuclideanSpace.planarSlope (figPt j) (figPt k) <
        EuclideanSpace.planarSlope (figPt i) (figPt j) ∨
    ¬ (((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨ ((i : ℕ) ≤ 2 ∧ 3 ≤ (j : ℕ))) ∧
      EuclideanSpace.planarSlope (figPt i) (figPt j) <
        EuclideanSpace.planarSlope (figPt j) (figPt k) := by
  change (i : ℕ) < (j : ℕ) at hij; change (j : ℕ) < (k : ℕ) at hjk
  by_cases hj2 : (j : ℕ) ≤ 2
  · by_cases hk2 : (k : ℕ) ≤ 2
    · have hi0 : i = 0 := Fin.ext (by omega)
      have hj1 : j = 1 := Fin.ext (by omega)
      have hk2_eq : k = 2 := Fin.ext (by omega)
      subst hi0; subst hj1; subst hk2_eq
      refine .inl ⟨.inl ⟨rfl, rfl, rfl⟩, ?_⟩
      norm_num [EuclideanSpace.planarSlope_def, figPtA, figPtB, figPtC]
    · have hk3 : 3 ≤ (k : ℕ) := by omega
      exact .inr ⟨by omega, (figSlope_neg_left hij hj2).trans_le (figSlope_cross_nonneg hj2 hk3)⟩
  · have hj3 : 3 ≤ (j : ℕ) := by omega
    by_cases hi2 : (i : ℕ) ≤ 2
    · exact .inl ⟨.inr ⟨hi2, hj3⟩,
        (figSlope_neg_right hjk hj3).trans_le (figSlope_cross_nonneg hi2 hj3)⟩
    · have := k.isLt
      have hi3 : i = 3 := Fin.ext (by omega)
      have hj4 : j = 4 := Fin.ext (by omega)
      have hk5 : k = 5 := Fin.ext (by omega)
      subst hi3; subst hj4; subst hk5
      refine .inr ⟨by decide, ?_⟩
      norm_num [EuclideanSpace.planarSlope_def, figPtD, figPtE, figPtF]

/-- `figExamplePts` is in planar `x`-distinct general position. -/
theorem isPlanarGeneralPosition_figExamplePts :
    EuclideanSpace.IsPlanarGeneralPosition figExamplePts := by
  classical
  have hmem_idx : ∀ p ∈ figExamplePts, ∃ i : Fin 6, figPt i = p := fun p hp ↦ by
    rw [figExamplePts_eq_image, Finset.mem_image] at hp
    rcases hp with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  refine isPlanarGeneralPosition_of_planarSlope_ne ?_ ?_
  · intro p hp q hq hpq0
    obtain ⟨i, rfl⟩ := hmem_idx p hp; obtain ⟨j, rfl⟩ := hmem_idx q hq
    exact congrArg figPt (figPt_zero_strictMono.injective hpq0)
  · intro p q r hp hq hr hpq hqr
    obtain ⟨i, rfl⟩ := hmem_idx p hp
    obtain ⟨j, rfl⟩ := hmem_idx q hq
    obtain ⟨k, rfl⟩ := hmem_idx r hr
    rcases figTriple_slope_trichotomy (figPt_zero_strictMono.lt_iff_lt.mp hpq)
      (figPt_zero_strictMono.lt_iff_lt.mp hqr) with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · exact hlt.ne'
    · exact hgt.ne

/-- `figExampleConfig` is realizable. -/
theorem isRealizable_figExampleConfig : figExampleConfig.IsRealizable :=
  isRealizable_planarConfig isPlanarGeneralPosition_figExamplePts

private lemma figExample_verts_eq_image :
    figExampleConfig.verts = Finset.univ.image (fun i : Fin 6 ↦ planarToLex (figPt i)) := by
  classical
  rw [figExampleConfig_def, planarConfig_verts, figExamplePts_eq_image]
  ext v; simp [Finset.mem_map, Finset.mem_image]

private lemma figPt_mem_examplePts (i : Fin 6) : figPt i ∈ figExamplePts := by
  classical
  rw [figExamplePts_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma figPt_lex_mem_verts (i : Fin 6) :
    planarToLex (figPt i) ∈ figExampleConfig.verts := by
  rw [figExampleConfig_def, planarConfig_verts]
  exact Finset.mem_map_of_mem _ (figPt_mem_examplePts i)

private lemma figPt_lex_strictMono : StrictMono (fun i : Fin 6 ↦ planarToLex (figPt i)) :=
  fun i j hij ↦ (planarToLex_lt_iff isPlanarGeneralPosition_figExamplePts
    (figPt_mem_examplePts i) (figPt_mem_examplePts j)).mpr (figPt_zero_strictMono hij)

private lemma isOrderedCap3_figPt_iff {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    figExampleConfig.IsOrderedCap3 (planarToLex (figPt i)) (planarToLex (figPt j))
        (planarToLex (figPt k)) ↔
      ((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨ ((i : ℕ) ≤ 2 ∧ 3 ≤ (j : ℕ)) := by
  rw [figExampleConfig_def, isOrderedCap3_planarConfig_iff isPlanarGeneralPosition_figExamplePts
    (figPt_mem_examplePts i) (figPt_mem_examplePts j) (figPt_mem_examplePts k)
    (figPt_zero_strictMono hij) (figPt_zero_strictMono hjk)]
  rcases figTriple_slope_trichotomy hij hjk with ⟨hc, hlt⟩ | ⟨hnc, hgt⟩
  · exact ⟨fun _ ↦ hc, fun _ ↦ hlt⟩
  · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hgt.le), fun hc ↦ (hnc hc).elim⟩

private lemma isOrderedCup3_figPt_iff {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    figExampleConfig.IsOrderedCup3 (planarToLex (figPt i)) (planarToLex (figPt j))
        (planarToLex (figPt k)) ↔
      ¬ (((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨ ((i : ℕ) ≤ 2 ∧ 3 ≤ (j : ℕ))) := by
  rw [figExampleConfig.isOrderedCup3_iff_not_isOrderedCap3
    (figPt_lex_mem_verts i) (figPt_lex_mem_verts j) (figPt_lex_mem_verts k)
    (figPt_lex_strictMono hij) (figPt_lex_strictMono hjk), isOrderedCap3_figPt_iff hij hjk]

private lemma exists_fin4_idx_of_subset {C : Finset (ℝ ×ₗ ℝ)} (hsub : C ⊆ figExampleConfig.verts)
    (hc4 : C.card = 4) :
    ∃ idx : Fin 4 → Fin 6, StrictMono idx ∧
      ∀ (r : ℕ) (hr : r < 4),
        C.orderEmbOfFin rfl ⟨r, hr.trans_eq hc4.symm⟩ = planarToLex (figPt (idx ⟨r, hr⟩)) := by
  have hmem : ∀ r : Fin 4, ∃ i : Fin 6,
      planarToLex (figPt i) = C.orderEmbOfFin rfl ⟨r.1, r.2.trans_eq hc4.symm⟩ := fun r ↦ by
    have hv := hsub (Finset.orderEmbOfFin_mem C rfl ⟨r.1, r.2.trans_eq hc4.symm⟩)
    rw [figExample_verts_eq_image, Finset.mem_image] at hv
    rcases hv with ⟨i, _, heq⟩; exact ⟨i, heq⟩
  choose idx hidx using hmem
  refine ⟨idx, fun r s hrs ↦ figPt_lex_strictMono.lt_iff_lt.mp ?_,
    fun r hr ↦ (hidx ⟨r, hr⟩).symm⟩
  rw [hidx r, hidx s]
  exact (C.orderEmbOfFin rfl).lt_iff_lt.mpr (by simpa using hrs)

/-- `figExampleConfig` is 4-cap free. -/
theorem isCapFree_figExampleConfig : figExampleConfig.IsCapFree 4 := by
  rw [Configuration.isCapFree_iff]; rintro ⟨C, hC⟩
  obtain ⟨_, hsub, h3⟩ := Configuration.isCap_iff_orderEmbOfFin.mp hC.isCap
  obtain ⟨idx, hmono, hidx⟩ := exists_fin4_idx_of_subset hsub hC.card_eq
  have h01 : idx ⟨0, by decide⟩ < idx ⟨1, by decide⟩ := hmono (by decide)
  have h12 : idx ⟨1, by decide⟩ < idx ⟨2, by decide⟩ := hmono (by decide)
  have h23 : idx ⟨2, by decide⟩ < idx ⟨3, by decide⟩ := hmono (by decide)
  have hcap1 := h3 1 le_rfl (by have := hC.card_eq; omega)
  have hcap2 := h3 2 (by decide) (by have := hC.card_eq; omega)
  change figExampleConfig.isThreeCap
    {C.orderEmbOfFin rfl ⟨0, _⟩, C.orderEmbOfFin rfl ⟨1, _⟩, C.orderEmbOfFin rfl ⟨2, _⟩} at hcap1
  change figExampleConfig.isThreeCap
    {C.orderEmbOfFin rfl ⟨1, _⟩, C.orderEmbOfFin rfl ⟨2, _⟩, C.orderEmbOfFin rfl ⟨3, _⟩} at hcap2
  rw [hidx 0 (by decide), hidx 1 (by decide), hidx 2 (by decide)] at hcap1
  rw [hidx 1 (by decide), hidx 2 (by decide), hidx 3 (by decide)] at hcap2
  have hc1 := (isOrderedCap3_figPt_iff h01 h12).mp (Configuration.isOrderedCap3_iff.mpr
    ⟨figPt_lex_mem_verts _, figPt_lex_mem_verts _, figPt_lex_mem_verts _,
     figPt_lex_strictMono h01, figPt_lex_strictMono h12, hcap1⟩)
  have hc2 := (isOrderedCap3_figPt_iff h12 h23).mp (Configuration.isOrderedCap3_iff.mpr
    ⟨figPt_lex_mem_verts _, figPt_lex_mem_verts _, figPt_lex_mem_verts _,
     figPt_lex_strictMono h12, figPt_lex_strictMono h23, hcap2⟩)
  change (idx ⟨0, _⟩ : ℕ) < (idx ⟨1, _⟩ : ℕ) at h01
  change (idx ⟨1, _⟩ : ℕ) < (idx ⟨2, _⟩ : ℕ) at h12
  change (idx ⟨2, _⟩ : ℕ) < (idx ⟨3, _⟩ : ℕ) at h23
  omega

/-- `figExampleConfig` is 4-cup free. -/
theorem isCupFree_figExampleConfig : figExampleConfig.IsCupFree 4 := by
  rw [Configuration.isCupFree_iff]; rintro ⟨C, hC⟩
  obtain ⟨_, hsub, h3⟩ := Configuration.isCup_iff_orderEmbOfFin.mp hC.isCup
  obtain ⟨idx, hmono, hidx⟩ := exists_fin4_idx_of_subset hsub hC.card_eq
  have h01 : idx ⟨0, by decide⟩ < idx ⟨1, by decide⟩ := hmono (by decide)
  have h12 : idx ⟨1, by decide⟩ < idx ⟨2, by decide⟩ := hmono (by decide)
  have h23 : idx ⟨2, by decide⟩ < idx ⟨3, by decide⟩ := hmono (by decide)
  have hcup1 := h3 1 le_rfl (by have := hC.card_eq; omega)
  have hcup2 := h3 2 (by decide) (by have := hC.card_eq; omega)
  change figExampleConfig.IsThreeCup
    {C.orderEmbOfFin rfl ⟨0, _⟩, C.orderEmbOfFin rfl ⟨1, _⟩, C.orderEmbOfFin rfl ⟨2, _⟩} at hcup1
  change figExampleConfig.IsThreeCup
    {C.orderEmbOfFin rfl ⟨1, _⟩, C.orderEmbOfFin rfl ⟨2, _⟩, C.orderEmbOfFin rfl ⟨3, _⟩} at hcup2
  rw [hidx 0 (by decide), hidx 1 (by decide), hidx 2 (by decide)] at hcup1
  rw [hidx 1 (by decide), hidx 2 (by decide), hidx 3 (by decide)] at hcup2
  have hc1 := (isOrderedCup3_figPt_iff h01 h12).mp (Configuration.isOrderedCup3_iff.mpr
    ⟨figPt_lex_mem_verts _, figPt_lex_mem_verts _, figPt_lex_mem_verts _,
     figPt_lex_strictMono h01, figPt_lex_strictMono h12, hcup1⟩)
  have hc2 := (isOrderedCup3_figPt_iff h12 h23).mp (Configuration.isOrderedCup3_iff.mpr
    ⟨figPt_lex_mem_verts _, figPt_lex_mem_verts _, figPt_lex_mem_verts _,
     figPt_lex_strictMono h12, figPt_lex_strictMono h23, hcup2⟩)
  have := (idx ⟨3, by decide⟩).isLt
  change (idx ⟨0, _⟩ : ℕ) < (idx ⟨1, _⟩ : ℕ) at h01
  change (idx ⟨1, _⟩ : ℕ) < (idx ⟨2, _⟩ : ℕ) at h12
  change (idx ⟨2, _⟩ : ℕ) < (idx ⟨3, _⟩ : ℕ) at h23
  omega

/-- The canonical 4-cap free slope labeling on `figExampleConfig`. -/
noncomputable def figExampleLabeling : figExampleConfig.SlopeLabeling 4 :=
  figExampleConfig.canonicalSlopeLabeling (by decide) isCapFree_figExampleConfig

/-- Unfolding equality for `figExampleLabeling`. -/
lemma figExampleLabeling_def :
    figExampleLabeling =
      figExampleConfig.canonicalSlopeLabeling (by decide) isCapFree_figExampleConfig := by rfl

private lemma startsWithEdge_triple {V : Type*} [LinearOrder V] {x y z : V}
    (hxy : x < y) (hyz : y < z) : StartsWithEdge x y {x, y, z} := by
  have hxz : x < z := hxy.trans hyz
  rw [startsWithEdge_iff]
  refine ⟨by simp, by simp, hxy, fun w hw ↦ ?_, fun w hw hwne ↦ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · rcases hw with rfl | rfl | rfl; exacts [le_rfl, hxy.le, hxz.le]
  · rcases hw with rfl | rfl | rfl; exacts [(hwne rfl).elim, le_rfl, hyz.le]

private lemma endsWithEdge_triple {V : Type*} [LinearOrder V] {x y z : V}
    (hxy : x < y) (hyz : y < z) : EndsWithEdge y z {x, y, z} := by
  have hxz : x < z := hxy.trans hyz
  rw [endsWithEdge_iff]
  refine ⟨by simp, by simp, hyz, fun w hw ↦ ?_, fun w hw hwne ↦ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · rcases hw with rfl | rfl | rfl; exacts [hxz.le, hyz.le, le_rfl]
  · rcases hw with rfl | rfl | rfl; exacts [hxy.le, le_rfl, (hwne rfl).elim]

private lemma figExampleLabeling_eq_two_of_cap3 {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (hcap : ((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨ ((i : ℕ) ≤ 2 ∧ 3 ≤ (j : ℕ))) :
    figExampleLabeling (planarToLex (figPt i)) (planarToLex (figPt j)) = 2 := by
  let x := planarToLex (figPt i); let y := planarToLex (figPt j); let z := planarToLex (figPt k)
  have hx := figPt_lex_mem_verts i; have hy := figPt_lex_mem_verts j
  have hz := figPt_lex_mem_verts k
  have hxy := figPt_lex_strictMono hij; have hyz := figPt_lex_strictMono hjk
  have he : figExampleConfig.IsEdge x y := Configuration.isEdge_iff.mpr ⟨hx, hy, hxy⟩
  have hacap : figExampleConfig.IsACap 3 {x, y, z} :=
    (figExampleConfig.isACap_three_iff hx hy hz hxy hyz).mpr
      ((isOrderedCap3_figPt_iff hij hjk).mpr hcap)
  have hge3 := figExampleConfig.le_maxCapLenStartingWithEdge hacap (startsWithEdge_triple hxy hyz)
  have hle3 :=
    (figExampleConfig.maxCapLenStartingWithEdge_le_sub_one (by decide) isCapFree_figExampleConfig
      he).2
  have happ : figExampleLabeling x y = figExampleConfig.maxCapLenStartingWithEdge x y - 1 := by
    rw [figExampleLabeling_def]
    exact figExampleConfig.canonicalSlopeLabeling_apply_of_isEdge (by decide)
      isCapFree_figExampleConfig he
  change figExampleLabeling x y = 2
  rw [happ]; omega

private lemma figExample_le_ptF {v : ℝ ×ₗ ℝ} (hv : v ∈ figExampleConfig.verts) :
    v ≤ planarToLex figPtF := by
  classical
  rw [figExample_verts_eq_image, Finset.mem_image] at hv
  rcases hv with ⟨i, _, rfl⟩
  exact figPt_5 ▸ figPt_lex_strictMono.monotone (Fin.le_last i)

private lemma figExample_ptA_le {v : ℝ ×ₗ ℝ} (hv : v ∈ figExampleConfig.verts) :
    planarToLex figPtA ≤ v := by
  classical
  rw [figExample_verts_eq_image, Finset.mem_image] at hv
  rcases hv with ⟨i, _, rfl⟩
  exact figPt_0 ▸ figPt_lex_strictMono.monotone (Fin.zero_le i)

private lemma figExampleLabeling_to_ptF {i : Fin 6} (hi : i < 5) :
    figExampleLabeling (planarToLex (figPt i)) (planarToLex figPtF) = 1 := by
  have hx := figPt_lex_mem_verts i
  have hy : planarToLex figPtF ∈ figExampleConfig.verts := figPt_5 ▸ figPt_lex_mem_verts 5
  have hxy : planarToLex (figPt i) < planarToLex figPtF := figPt_5 ▸ figPt_lex_strictMono hi
  let x := planarToLex (figPt i); let y := planarToLex figPtF
  have he : figExampleConfig.IsEdge x y := Configuration.isEdge_iff.mpr ⟨hx, hy, hxy⟩
  obtain ⟨C, hC, hstart⟩ := figExampleConfig.exists_isACap_maxCapLenStartingWithEdge he
  obtain ⟨_, _, _, _, hysec⟩ := startsWithEdge_iff.mp hstart
  have hsub_pair : C ⊆ {x, y} := fun w hw ↦ by
    by_cases hwx : w = x
    · exact Finset.mem_insert.mpr (.inl hwx)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
        (le_antisymm (figExample_le_ptF (hC.subset hw)) (hysec w hw hwx))))
  have hc_le : figExampleConfig.maxCapLenStartingWithEdge x y ≤ 2 :=
    hC.card_eq ▸ (Finset.card_le_card hsub_pair).trans (by rw [Finset.card_pair hxy.ne])
  have hc_ge := figExampleConfig.two_le_maxCapLenStartingWithEdge he
  have happ : figExampleLabeling x y = figExampleConfig.maxCapLenStartingWithEdge x y - 1 := by
    rw [figExampleLabeling_def]
    exact figExampleConfig.canonicalSlopeLabeling_apply_of_isEdge (by decide)
      isCapFree_figExampleConfig he
  change figExampleLabeling x y = 1
  rw [happ]; omega

/-- Verification of the four highlighted canonical slope labels on `figExampleConfig`:
`AF = 1`, `BD = 2`, `CD = 2`, and `CE = 2`. -/
theorem figExample_highlighted_labels :
    figExampleLabeling (planarToLex figPtA) (planarToLex figPtF) = 1 ∧
    figExampleLabeling (planarToLex figPtB) (planarToLex figPtD) = 2 ∧
    figExampleLabeling (planarToLex figPtC) (planarToLex figPtD) = 2 ∧
    figExampleLabeling (planarToLex figPtC) (planarToLex figPtE) = 2 :=
  ⟨figExampleLabeling_to_ptF (i := 0) (by decide),
   figExampleLabeling_eq_two_of_cap3 (i := 1) (j := 3) (k := 4) (by decide) (by decide)
     (.inr ⟨by decide, by decide⟩),
   figExampleLabeling_eq_two_of_cap3 (i := 2) (j := 3) (k := 4) (by decide) (by decide)
     (.inr ⟨by decide, by decide⟩),
   figExampleLabeling_eq_two_of_cap3 (i := 2) (j := 4) (k := 5) (by decide) (by decide)
     (.inr ⟨by decide, by decide⟩)⟩

private lemma isCupEndingAt_figTriple {i j k : Fin 6} (hij : i < j) (hjk : j < k)
    (hcup : ¬ (((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ (k : ℕ) = 2) ∨ ((i : ℕ) ≤ 2 ∧ 3 ≤ (j : ℕ)))) :
    figExampleConfig.IsCupEndingAt (planarToLex (figPt k))
      {planarToLex (figPt i), planarToLex (figPt j), planarToLex (figPt k)} ∧
    ({planarToLex (figPt i), planarToLex (figPt j), planarToLex (figPt k)} :
      Finset (ℝ ×ₗ ℝ)).card = 3 := by
  let x := planarToLex (figPt i); let y := planarToLex (figPt j); let z := planarToLex (figPt k)
  have hxy := figPt_lex_strictMono hij; have hyz := figPt_lex_strictMono hjk
  have hacup : figExampleConfig.IsACup 3 {x, y, z} :=
    (figExampleConfig.isACup_three_iff (figPt_lex_mem_verts i) (figPt_lex_mem_verts j)
      (figPt_lex_mem_verts k) hxy hyz).mpr ((isOrderedCup3_figPt_iff hij hjk).mpr hcup)
  have hne : ({x, y, z} : Finset (ℝ ×ₗ ℝ)).Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
  exact ⟨Configuration.isCupEndingAt_iff.mpr
    ⟨hacup.isCup, hne, (endsWithEdge_triple hxy hyz).max'_eq hne⟩, hacup.card_eq⟩

private lemma figExample_verts_nonempty : figExampleConfig.verts.Nonempty :=
  ⟨planarToLex figPtA, figPt_0 ▸ figPt_lex_mem_verts 0⟩

private lemma figExample_min_eq_ptA :
    figExampleConfig.verts.min' figExample_verts_nonempty = planarToLex figPtA :=
  (Finset.min'_eq_iff _ figExample_verts_nonempty _).mpr
    ⟨figPt_0 ▸ figPt_lex_mem_verts 0, fun _ hv ↦ figExample_ptA_le hv⟩

private lemma figExample_max_eq_ptF :
    figExampleConfig.verts.max' figExample_verts_nonempty = planarToLex figPtF :=
  (Finset.max'_eq_iff _ figExample_verts_nonempty _).mpr
    ⟨figPt_5 ▸ figPt_lex_mem_verts 5, fun _ hv ↦ figExample_le_ptF hv⟩

/-- Exact $(\alpha, \beta)$-plane coordinates of all 6 benchmark vertices in `figExampleConfig`:
`A ↦ (1, 1)`, `B ↦ (1, 2)`, `C ↦ (2, 2)`, `D ↦ (1, 3)`, `E ↦ (2, 3)`, and `F ↦ (3, 3)`. -/
theorem figExample_alpha_beta_coords :
    (figExampleLabeling.alpha (planarToLex figPtA),
      figExampleLabeling.beta (planarToLex figPtA)) = (1, 1) ∧
    (figExampleLabeling.alpha (planarToLex figPtB),
      figExampleLabeling.beta (planarToLex figPtB)) = (1, 2) ∧
    (figExampleLabeling.alpha (planarToLex figPtC),
      figExampleLabeling.beta (planarToLex figPtC)) = (2, 2) ∧
    (figExampleLabeling.alpha (planarToLex figPtD),
      figExampleLabeling.beta (planarToLex figPtD)) = (1, 3) ∧
    (figExampleLabeling.alpha (planarToLex figPtE),
      figExampleLabeling.beta (planarToLex figPtE)) = (2, 3) ∧
    (figExampleLabeling.alpha (planarToLex figPtF),
      figExampleLabeling.beta (planarToLex figPtF)) = (3, 3) := by
  classical
  let s := figExampleLabeling
  have hαA : s.alpha (planarToLex figPtA) = 1 := by
    rw [SlopeLabeling.alpha_def, ← figExample_min_eq_ptA]
    exact s.alphaCoord_min_eq_one 1 figExample_verts_nonempty
  have hβA : s.beta (planarToLex figPtA) = 1 := by
    rw [SlopeLabeling.beta_def, ← figExample_min_eq_ptA]
    exact s.alphaCoord_min_eq_one 2 figExample_verts_nonempty
  have hβ_ub : ∀ p, s.beta p ≤ 3 :=
    fun p ↦ s.beta_le_sub_one (by decide : 2 ≤ 4) isCupFree_figExampleConfig p
  have hDE_lt : planarToLex figPtD < planarToLex figPtE :=
    figPt_lex_strictMono (by decide : (3 : Fin 6) < 4)
  have hEF_lt : planarToLex figPtE < planarToLex figPtF :=
    figPt_lex_strictMono (by decide : (4 : Fin 6) < 5)
  obtain ⟨hABD_end, hABD_card⟩ :=
    isCupEndingAt_figTriple (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
  have hβD : s.beta (planarToLex figPtD) = 3 := by
    have hge := s.card_le_beta_of_isCupEndingAt hABD_end
    rw [hABD_card, figPt_3] at hge
    have hle := hβ_ub (planarToLex figPtD); omega
  obtain ⟨hABE_end, hABE_card⟩ :=
    isCupEndingAt_figTriple (i := 0) (j := 1) (k := 4) (by decide) (by decide) (by decide)
  have hβE : s.beta (planarToLex figPtE) = 3 := by
    have hge := s.card_le_beta_of_isCupEndingAt hABE_end
    rw [hABE_card, figPt_4] at hge
    have hle := hβ_ub (planarToLex figPtE); omega
  obtain ⟨hDEF_end, hDEF_card⟩ :=
    isCupEndingAt_figTriple (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)
  have hs_EF : s (planarToLex figPtE) (planarToLex figPtF) = 1 :=
    figExampleLabeling_to_ptF (i := 4) (by decide)
  have hαF_ge3 : 3 ≤ s.alpha (planarToLex figPtF) := by
    rw [figPt_3, figPt_4, figPt_5] at hDEF_end hDEF_card
    have hge := s.card_le_alphaCoord_of_endsWithEdge hDEF_end (endsWithEdge_triple hDE_lt hEF_lt)
      hs_EF.le
    rwa [hDEF_card, ← SlopeLabeling.alpha_def] at hge
  have hβF : s.beta (planarToLex figPtF) = 3 := by
    have := s.alpha_le_beta (planarToLex figPtF); have := hβ_ub (planarToLex figPtF); omega
  have hαF : s.alpha (planarToLex figPtF) = 3 := by
    have := s.alpha_le_beta (planarToLex figPtF); omega
  have hαD_lt_E : s.alpha (planarToLex figPtD) < s.alpha (planarToLex figPtE) :=
    (s.lt_iff_alpha_lt_of_beta_eq (figPt_3 ▸ figPt_lex_mem_verts 3)
      (figPt_4 ▸ figPt_lex_mem_verts 4) (hβD.trans hβE.symm)).mp hDE_lt
  have hαE_lt_F : s.alpha (planarToLex figPtE) < s.alpha (planarToLex figPtF) :=
    (s.lt_iff_alpha_lt_of_beta_eq (figPt_4 ▸ figPt_lex_mem_verts 4)
      (figPt_5 ▸ figPt_lex_mem_verts 5) (hβE.trans hβF.symm)).mp hEF_lt
  have hαD : s.alpha (planarToLex figPtD) = 1 := by
    have := s.one_le_alpha (planarToLex figPtD); omega
  have hαE : s.alpha (planarToLex figPtE) = 2 := by omega
  have hAB_lt : planarToLex figPtA < planarToLex figPtB :=
    figPt_lex_strictMono (by decide : (0 : Fin 6) < 1)
  have hBC_lt : planarToLex figPtB < planarToLex figPtC :=
    figPt_lex_strictMono (by decide : (1 : Fin 6) < 2)
  have hAC_lt : planarToLex figPtA < planarToLex figPtC :=
    figPt_lex_strictMono (by decide : (0 : Fin 6) < 2)
  have hne_AB : ({planarToLex figPtA, planarToLex figPtB} : Finset (ℝ ×ₗ ℝ)).Nonempty :=
    ⟨planarToLex figPtA, Finset.mem_insert_self _ _⟩
  have hAB_end : figExampleConfig.IsCupEndingAt (planarToLex figPtB)
      {planarToLex figPtA, planarToLex figPtB} :=
    Configuration.isCupEndingAt_iff.mpr
      ⟨figExampleConfig.isCup_pair (figPt_0 ▸ figPt_lex_mem_verts 0)
        (figPt_1 ▸ figPt_lex_mem_verts 1) hAB_lt,
       hne_AB, (endsWithEdge_pair hAB_lt).max'_eq hne_AB⟩
  have hβB_ge2 : 2 ≤ s.beta (planarToLex figPtB) := by
    have hge := s.card_le_beta_of_isCupEndingAt hAB_end
    rwa [Finset.card_pair hAB_lt.ne] at hge
  have hβB_le2 : s.beta (planarToLex figPtB) ≤ 2 := by
    obtain ⟨C, hC_a, hC_end⟩ := s.exists_isACup_beta_endingAt (figPt_1 ▸ figPt_lex_mem_verts 1)
    obtain ⟨hC_cup, _, hmax_C⟩ := Configuration.isCupEndingAt_iff.mp hC_end
    have hsub_AB : C ⊆ {planarToLex figPtA, planarToLex figPtB} := fun w hw ↦ by
      have hw_le : w ≤ planarToLex (figPt 1) := hmax_C ▸ C.le_max' w hw
      have hw_verts := hC_cup.subset hw
      rw [figExample_verts_eq_image, Finset.mem_image] at hw_verts
      rcases hw_verts with ⟨i, _, rfl⟩
      have hi1 : (i : ℕ) ≤ 1 := figPt_lex_strictMono.le_iff_le.mp hw_le
      fin_cases i <;> dsimp at hi1 ⊢
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      all_goals omega
    rw [← hC_a.card_eq]
    exact (Finset.card_le_card hsub_AB).trans (by rw [Finset.card_pair hAB_lt.ne])
  have hβB : s.beta (planarToLex figPtB) = 2 := by omega
  have hne_AC : ({planarToLex figPtA, planarToLex figPtC} : Finset (ℝ ×ₗ ℝ)).Nonempty :=
    ⟨planarToLex figPtA, Finset.mem_insert_self _ _⟩
  have hAC_end : figExampleConfig.IsCupEndingAt (planarToLex figPtC)
      {planarToLex figPtA, planarToLex figPtC} :=
    Configuration.isCupEndingAt_iff.mpr
      ⟨figExampleConfig.isCup_pair (figPt_0 ▸ figPt_lex_mem_verts 0)
        (figPt_2 ▸ figPt_lex_mem_verts 2) hAC_lt,
       hne_AC, (endsWithEdge_pair hAC_lt).max'_eq hne_AC⟩
  have hβC_ge2 : 2 ≤ s.beta (planarToLex figPtC) := by
    have hge := s.card_le_beta_of_isCupEndingAt hAC_end
    rwa [Finset.card_pair hAC_lt.ne] at hge
  have hβC_le2 : s.beta (planarToLex figPtC) ≤ 2 := by
    obtain ⟨C, hC_a, hC_end⟩ := s.exists_isACup_beta_endingAt (figPt_2 ▸ figPt_lex_mem_verts 2)
    obtain ⟨hC_cup, _, hmax_C⟩ := Configuration.isCupEndingAt_iff.mp hC_end
    have hsub_ABC : C ⊆ {planarToLex figPtA, planarToLex figPtB, planarToLex figPtC} :=
      fun w hw ↦ by
        have hw_le : w ≤ planarToLex (figPt 2) := hmax_C ▸ C.le_max' w hw
        have hw_verts := hC_cup.subset hw
        rw [figExample_verts_eq_image, Finset.mem_image] at hw_verts
        rcases hw_verts with ⟨i, _, rfl⟩
        have hi2 : (i : ℕ) ≤ 2 := figPt_lex_strictMono.le_iff_le.mp hw_le
        fin_cases i <;> dsimp at hi2 ⊢
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        all_goals omega
    by_contra hgt2
    have hcard3 : C.card = 3 := by
      have hle3 := (Finset.card_le_card hsub_ABC).trans (card_triple_of_lt hAB_lt hBC_lt).le
      rw [hC_a.card_eq] at hle3 ⊢; omega
    have hC_eq : C = {planarToLex figPtA, planarToLex figPtB, planarToLex figPtC} :=
      Finset.eq_of_subset_of_card_le hsub_ABC (by rw [card_triple_of_lt hAB_lt hBC_lt, hcard3])
    have hABC_cup : figExampleConfig.IsOrderedCup3
        (planarToLex figPtA) (planarToLex figPtB) (planarToLex figPtC) :=
      (figExampleConfig.isACup_three_iff (figPt_0 ▸ figPt_lex_mem_verts 0)
        (figPt_1 ▸ figPt_lex_mem_verts 1) (figPt_2 ▸ figPt_lex_mem_verts 2) hAB_lt hBC_lt).mp
        (Configuration.isACup_iff.mpr ⟨hC_eq ▸ hC_cup, card_triple_of_lt hAB_lt hBC_lt⟩)
    exact ((isOrderedCup3_figPt_iff (i := 0) (j := 1) (k := 2) (by decide) (by decide)).mp
      hABC_cup) (.inl ⟨rfl, rfl, rfl⟩)
  have hβC : s.beta (planarToLex figPtC) = 2 := by omega
  have hαB_lt_C : s.alpha (planarToLex figPtB) < s.alpha (planarToLex figPtC) :=
    (s.lt_iff_alpha_lt_of_beta_eq (figPt_1 ▸ figPt_lex_mem_verts 1)
      (figPt_2 ▸ figPt_lex_mem_verts 2) (hβB.trans hβC.symm)).mp hBC_lt
  have hαB : s.alpha (planarToLex figPtB) = 1 := by
    have := s.one_le_alpha (planarToLex figPtB)
    have := s.alpha_le_beta (planarToLex figPtC); omega
  have hαC : s.alpha (planarToLex figPtC) = 2 := by
    have := s.alpha_le_beta (planarToLex figPtC); omega
  exact ⟨Prod.ext hαA hβA, Prod.ext hαB hβB, Prod.ext hαC hβC,
    Prod.ext hαD hβD, Prod.ext hαE hβE, Prod.ext hαF hβF⟩

/-- Realizable planar witness distinguishing rightmost and leftmost $(\alpha, \beta)$ values: on
the 6-point realizable 4-cap, 4-cup free configuration `figExampleConfig`, the rightmost vertex
`verts.max'` is `planarToLex figPtF` with $\alpha = 3 \ne 1$ and $\beta = 3 \ne 1$, whereas the
leftmost vertex `verts.min'` is `planarToLex figPtA` with $\alpha = 1$ and $\beta = 1$. -/
theorem figExample_alphaCoord_max_ne_one :
    ∃ hne : figExampleConfig.verts.Nonempty,
      figExampleConfig.IsRealizable ∧
      figExampleConfig.IsCapFree 4 ∧
      figExampleConfig.IsCupFree 4 ∧
      figExampleConfig.verts.max' hne = planarToLex figPtF ∧
      figExampleConfig.verts.min' hne = planarToLex figPtA ∧
      figExampleLabeling.alpha (figExampleConfig.verts.max' hne) = 3 ∧
      figExampleLabeling.beta (figExampleConfig.verts.max' hne) = 3 ∧
      figExampleLabeling.alpha (figExampleConfig.verts.max' hne) ≠ 1 ∧
      figExampleLabeling.beta (figExampleConfig.verts.max' hne) ≠ 1 ∧
      figExampleLabeling.alpha (figExampleConfig.verts.min' hne) = 1 ∧
      figExampleLabeling.beta (figExampleConfig.verts.min' hne) = 1 := by
  obtain ⟨hA, _, _, _, _, hF⟩ := figExample_alpha_beta_coords
  refine ⟨figExample_verts_nonempty, isRealizable_figExampleConfig, isCapFree_figExampleConfig,
    isCupFree_figExampleConfig, figExample_max_eq_ptF, figExample_min_eq_ptA, ?_⟩
  rw [figExample_max_eq_ptF, figExample_min_eq_ptA, (Prod.mk.inj hF).1, (Prod.mk.inj hF).2,
    (Prod.mk.inj hA).1, (Prod.mk.inj hA).2]
  decide

/-- The 2-point planar set `{(0, 0), (1, 0)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lemDavidCounterexamplePts : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]}

/-- Unfolding equality for `lemDavidCounterexamplePts`. -/
lemma lemDavidCounterexamplePts_def :
    lemDavidCounterexamplePts = {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]} := by rfl

/-- The realizable 2-vertex configuration induced by `lemDavidCounterexamplePts`. -/
noncomputable def lemDavidCounterexampleConfig : Configuration (ℝ ×ₗ ℝ) :=
  planarConfig lemDavidCounterexamplePts

/-- Unfolding equality for `lemDavidCounterexampleConfig`. -/
lemma lemDavidCounterexampleConfig_def :
    lemDavidCounterexampleConfig = planarConfig lemDavidCounterexamplePts := by rfl

/-- Realizable planar counterexample showing that $n \ge 4$ is essential in the $p_S, q_S$
flanking-cup lemma: at $n = 3$, the 2-point realizable configuration `lemDavidCounterexampleConfig`
has size $2 = \binom{3 - 1}{2} + 1$, is 4-cap and 3-cup free, and admits $(3 - 2)$-cups ending at
$p_S$ and starting at $q_S$, yet contains no pair of interweaved cups. -/
theorem realizable_counterexample_lem_david_three :
    ∃ (hn : 3 ≤ 3) (hcap : lemDavidCounterexampleConfig.IsCapFree 4)
      (hcard : (3 - 1).choose 2 + 1 ≤ lemDavidCounterexampleConfig.card),
      lemDavidCounterexampleConfig.IsRealizable ∧
      lemDavidCounterexampleConfig.card = (3 - 1).choose 2 + 1 ∧
      lemDavidCounterexampleConfig.IsCupFree 3 ∧
      (∃ Cp, lemDavidCounterexampleConfig.IsACup (3 - 2) Cp ∧
        lemDavidCounterexampleConfig.IsCupEndingAt
          (lemDavidCounterexampleConfig.pS hn hcap hcard) Cp) ∧
      (∃ Cq, lemDavidCounterexampleConfig.IsACup (3 - 2) Cq ∧
        lemDavidCounterexampleConfig.IsCupStartingAt
          (lemDavidCounterexampleConfig.qS hn hcap hcard) Cq) ∧
      ¬ ∃ C₁ C₂, lemDavidCounterexampleConfig.AreInterweaved C₁ C₂ := by
  classical
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num [u₀, u₁] at h0
  have hpts_card : lemDavidCounterexamplePts.card = 2 := Finset.card_pair hu_ne
  have hgp : EuclideanSpace.IsPlanarGeneralPosition lemDavidCounterexamplePts := by
    rw [EuclideanSpace.isPlanarGeneralPosition_iff]
    refine ⟨(EuclideanSpace.isInConvexPositionSet_pair u₀ u₁).isInGeneralPositionSet,
      fun p hp q hq hpq0 ↦ ?_⟩
    simp only [lemDavidCounterexamplePts, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | rfl | (exfalso; norm_num [u₀, u₁] at hpq0)
  have hcard_eq : lemDavidCounterexampleConfig.card = (3 - 1).choose 2 + 1 := by
    rw [lemDavidCounterexampleConfig_def, planarConfig_card, hpts_card]; decide
  have hv_card : lemDavidCounterexampleConfig.verts.card = 2 := by
    rw [Configuration.card_verts, hcard_eq]; decide
  have hcap : lemDavidCounterexampleConfig.IsCapFree 4 := by
    rw [Configuration.isCapFree_iff]; rintro ⟨C, hC⟩
    have hc := Finset.card_le_card hC.subset; rw [hC.card_eq, hv_card] at hc; omega
  have hcup : lemDavidCounterexampleConfig.IsCupFree 3 := by
    rw [Configuration.isCupFree_iff]; rintro ⟨C, hC⟩
    have hc := Finset.card_le_card hC.subset; rw [hC.card_eq, hv_card] at hc; omega
  have hn : 3 ≤ 3 := le_rfl
  have hcard : (3 - 1).choose 2 + 1 ≤ lemDavidCounterexampleConfig.card := hcard_eq.symm.le
  let p := lemDavidCounterexampleConfig.pS hn hcap hcard
  let q := lemDavidCounterexampleConfig.qS hn hcap hcard
  have hp : p ∈ lemDavidCounterexampleConfig.verts :=
    lemDavidCounterexampleConfig.pS_mem_verts hn hcap hcard
  have hq : q ∈ lemDavidCounterexampleConfig.verts :=
    lemDavidCounterexampleConfig.qS_mem_verts hn hcap hcard
  refine ⟨hn, hcap, hcard, isRealizable_planarConfig hgp, hcard_eq, hcup,
    ⟨{p}, lemDavidCounterexampleConfig.isACup_one_singleton hp,
      Configuration.isCupEndingAt_iff.mpr ⟨lemDavidCounterexampleConfig.isCup_singleton hp,
        Finset.singleton_nonempty p, Finset.max'_singleton p⟩⟩,
    ⟨{q}, lemDavidCounterexampleConfig.isACup_one_singleton hq,
      Configuration.isCupStartingAt_iff.mpr ⟨lemDavidCounterexampleConfig.isCup_singleton hq,
        Finset.singleton_nonempty q, Finset.min'_singleton q⟩⟩, ?_⟩
  rintro ⟨C₁, C₂, hinter⟩
  obtain ⟨hc₁, hc₂, hne₁, hne₂, hlt₁, hle, hlt₂⟩ := Configuration.areInterweaved_iff.mp hinter
  have hlt₃ : C₂.min' hne₂ < C₂.max' hne₂ := hle.trans_lt hlt₂
  have hsub3 : ({C₁.min' hne₁, C₂.min' hne₂, C₂.max' hne₂} : Finset (ℝ ×ₗ ℝ)) ⊆
      lemDavidCounterexampleConfig.verts :=
    subset_triple (hc₁.subset (C₁.min'_mem hne₁)) (hc₂.subset (C₂.min'_mem hne₂))
      (hc₂.subset (C₂.max'_mem hne₂))
  have hc3 := Finset.card_le_card hsub3
  rw [card_triple_of_lt hlt₁ hlt₃, hv_card] at hc3; omega

end ConcreteBenchmarksAndErrata

end Papers.arxiv_2206_04260
