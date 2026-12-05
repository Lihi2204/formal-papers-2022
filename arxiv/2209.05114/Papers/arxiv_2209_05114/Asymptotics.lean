module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2209_05114.BallDegrees
public import Papers.arxiv_2209_05114.MDSConstructedSpaces
public import Papers.arxiv_2209_05114.RookTrailingDegree
public import Papers.arxiv_2209_05114.SubspaceMoments
public import Papers.arxiv_2209_05114.TwoRowThreshold

/-!
# Rook-Theoretic Asymptotics and Sparseness of Diagonally MDS-Constructed Spaces

This module assembles the rook-theoretic asymptotic solution to the Etzion–Silberstein problem over
large finite fields, the equivalence between asymptotic density `1` and MDS-constructibility, the
combinatorial large-`q` optimality proof, the rectangular MRD sparseness specialization (with its
`n = 2` boundary resolution), and the `O(q^{-κ(|B| - κ - d + 1)})` asymptotic sparseness of
diagonally MDS-constructed spaces from `arXiv:2209.05114` (`main.tex`, `\label{sec:3}` and
`\label{sec:existence}`):

1. **Rook-trailing-degree asymptotic trichotomy (`ferrersRankDensityAt_asymptotic_trichotomy`)**:
   density (`→ 1`) for `k ≤ τ(B, d - 1)`, sparseness (`→ 0`) for `k ≥ τ(B, d - 1) + 2`, and
   `limsup ≤ 1 / 2` at the critical dimension `k = τ(B, d - 1) + 1`.
2. **Characterization of asymptotic optimality (`isMDSConstructibleOrig_row_iff_tendsto_density`,
   `tendsto_ferrersRankDensityAt_iff_isMDSConstructible`,
   `exists_card_le_etzionSilbersteinConjectureAt_of_isMDSConstructible`)**: optimal
   `[B, d]_q`-spaces are asymptotically dense if and only if `(B, d)` is MDS-constructible,
   yielding a purely combinatorial proof of `EtzionSilbersteinConjectureAt F B d` for sufficiently
   large finite fields `F`.
3. **Rectangular MRD sparseness (`natTrailingDegree_qRookPoly_full`,
   `not_etzionSilbersteinBound_full_ge_add_two_two_row`,
   `tendsto_ferrersRankDensityAt_full_zero`)**: closed trailing-degree formula
   `τ(full n m, d - 1) = (m - d + 1)(n - d + 1)`, refutation of the `n ≥ 2` inequality at
   `n = 2, d = 2`, and sharp sparseness of optimal `[full n m, d]_q`-spaces (MRD codes) for all
   `3 ≤ min n m` and `2 ≤ d ≤ min n m`.
4. **Asymptotic sparseness of MDS-constructed spaces (`isBigO_mdsConstructedSpaces_div_optimal`,
   `isBigO_mdsConstructedSpaces_div_optimal_orig`,
   `tendsto_mdsConstructedSpaces_div_optimal_zero`)**: big-`O` bound
   `|MC(B, d)| / (qBinom q |B| κ * δ_q(B, κ, d)) = O(q^{-κ(|B| - κ - d + 1)})` as `q → +∞` and
   strict decay `→ 0` whenever `2 ≤ d` and `1 ≤ κ`.

## Main declarations

- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_one_of_le_natTrailingDegree`
- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_zero_of_natTrailingDegree_add_two_le`
- `Papers.«arxiv-2209.05114».limsup_ferrersRankDensityAt_le_half_of_eq_natTrailingDegree_add_one`
- `Papers.«arxiv-2209.05114».ferrersRankDensityAt_asymptotic_trichotomy`
- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_of_isMDSConstructible`
- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_of_isMDSConstructibleOrig`
- `Papers.«arxiv-2209.05114».isMDSConstructibleOrig_row_iff_tendsto_density`
- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_iff_isMDSConstructible`
- `Papers.«arxiv-2209.05114».exists_card_le_etzionSilbersteinConjectureAt_of_isMDSConstructible`
- `Papers.«arxiv-2209.05114».natTrailingDegree_qRookPoly_full`
- `Papers.«arxiv-2209.05114».not_etzionSilbersteinBound_full_ge_add_two_two_row`
- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_full_zero`
- `Papers.«arxiv-2209.05114».isBigO_mdsConstructedSpaces_div_optimal`
- `Papers.«arxiv-2209.05114».tendsto_mdsConstructedSpaces_div_optimal_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.05114`, `\label{sec:3}` and
`\label{sec:existence}`):

- `\label{thm:heide1}` (`main.tex:1118–1121`) and `\label{thm:heide2}` (`main.tex:1125–1127`):
  `tendsto_ferrersRankDensityAt_of_isMDSConstructibleOrig`,
  `isMDSConstructibleOrig_row_iff_tendsto_density`.
- `\label{thm:sparsedense}` (`main.tex:1147–1155` & `1197–1199`):
  `tendsto_ferrersRankDensityAt_one_of_le_natTrailingDegree`,
  `tendsto_ferrersRankDensityAt_zero_of_natTrailingDegree_add_two_le`,
  `limsup_ferrersRankDensityAt_le_half_of_eq_natTrailingDegree_add_one`,
  `ferrersRankDensityAt_asymptotic_trichotomy`.
- Remark on MRD sparseness (`main.tex:1207–1210`) & Example (`main.tex:1220–1223`):
  `natTrailingDegree_qRookPoly_full`, `not_etzionSilbersteinBound_full_ge_add_two_two_row`,
  `etzionSilbersteinBound_full_ge_natTrailingDegree_add_two`,
  `tendsto_ferrersRankDensityAt_full_zero` (together with `TwoRowThreshold.lean`).
- `\label{cor:ans}` (`main.tex:1233–1240`) and Remark (`main.tex:1245–1249`):
  `tendsto_ferrersRankDensityAt_iff_isMDSConstructible`,
  `eventually_etzionSilbersteinConjectureAt_primePowField_of_isMDSConstructible`,
  `exists_card_le_etzionSilbersteinConjectureAt_of_isMDSConstructible`.
- `\label{cor:constrsparse}` (`main.tex:1412–1437`):
  `isBigO_mdsConstructedSpaces_div_optimal_orig`, `isBigO_mdsConstructedSpaces_div_optimal`,
  `tendsto_mdsConstructedSpaces_div_optimal_zero`.
-/

public section

open Filter Topology Asymptotics

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric

private lemma etzionSilbersteinBound_le_card_cells {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) :
    B.etzionSilbersteinBound d ≤ B.cells.card := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (B.etzionSilbersteinBound_anti le_rfl hd).trans B.etzionSilbersteinBound_one.le

/-! ### Rook-trailing-degree asymptotic trichotomy -/

/-- Whenever `1 ≤ d`, `1 ≤ B.etzionSilbersteinBound d`, and
`k ≤ (qRookPoly B (d - 1)).natTrailingDegree`, `k`-dimensional `[B, d]_q`-spaces are asymptotically
dense (`ferrersRankDensityAt q B k d → 1` as `q → +∞`). -/
theorem tendsto_ferrersRankDensityAt_one_of_le_natTrailingDegree {n m k d : ℕ}
    {B : FerrersBoard n m} (hd : 1 ≤ d) (hκ : 1 ≤ B.etzionSilbersteinBound d)
    (hk : k ≤ (qRookPoly B (d - 1)).natTrailingDegree) :
    Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) atTop (nhds 1) := by
  have hnz := qRookPoly_pred_ne_zero_of_one_le_etzionSilbersteinBound B hd hκ
  have htau := natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly B (d - 1) hnz
  have hdeg := haglundBallPoly_natDegree_le_card B (d - 1)
  exact tendsto_ferrersRankDensityAt_one_of_natDegree_add_le (by omega)

/-- Whenever `1 ≤ d`, `1 ≤ B.etzionSilbersteinBound d`, `k ≤ B.cells.card`, and
`(qRookPoly B (d - 1)).natTrailingDegree + 2 ≤ k`, `k`-dimensional `[B, d]_q`-spaces are
asymptotically sparse (`ferrersRankDensityAt q B k d → 0` as `q → +∞`). -/
theorem tendsto_ferrersRankDensityAt_zero_of_natTrailingDegree_add_two_le {n m k d : ℕ}
    {B : FerrersBoard n m} (hd : 1 ≤ d) (hκ : 1 ≤ B.etzionSilbersteinBound d)
    (hk_le : k ≤ B.cells.card) (hk : (qRookPoly B (d - 1)).natTrailingDegree + 2 ≤ k) :
    Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) atTop (nhds 0) := by
  have hnz := qRookPoly_pred_ne_zero_of_one_le_etzionSilbersteinBound B hd hκ
  have htau := natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly B (d - 1) hnz
  have hdeg := haglundBallPoly_natDegree_le_card B (d - 1)
  exact tendsto_ferrersRankDensityAt_zero_of_add_two_le hk_le (by omega)

/-- Whenever `1 ≤ d`, `1 ≤ B.etzionSilbersteinBound d`, `k ≤ B.cells.card`, and
`k = (qRookPoly B (d - 1)).natTrailingDegree + 1`, the upper asymptotic density of `k`-dimensional
`[B, d]_q`-spaces is at most `1 / 2`. -/
theorem limsup_ferrersRankDensityAt_le_half_of_eq_natTrailingDegree_add_one {n m k d : ℕ}
    {B : FerrersBoard n m} (hd : 1 ≤ d) (hκ : 1 ≤ B.etzionSilbersteinBound d)
    (hk_le : k ≤ B.cells.card) (hk : k = (qRookPoly B (d - 1)).natTrailingDegree + 1) :
    limsup (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) atTop ≤ 1 / 2 := by
  have hnz := qRookPoly_pred_ne_zero_of_one_le_etzionSilbersteinBound B hd hκ
  have htau := natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly B (d - 1) hnz
  have hdeg := haglundBallPoly_natDegree_le_card B (d - 1)
  exact limsup_ferrersRankDensityAt_le_half_of_add_one_eq hk_le (by omega)

/-- **Rook-Theoretic Asymptotic Density Trichotomy**: for `1 ≤ d`, `k ≤ |B|`, and
`1 ≤ B.etzionSilbersteinBound d`, comparing `k` against `(qRookPoly B (d - 1)).natTrailingDegree`
yields density (`→ 1`) below `τ`, sparseness (`→ 0`) from `τ + 2` upward, and `limsup ≤ 1 / 2` at
`τ + 1`. -/
theorem ferrersRankDensityAt_asymptotic_trichotomy {n m k d : ℕ} {B : FerrersBoard n m}
    (hd : 1 ≤ d) (hk_le : k ≤ B.cells.card) (hκ : 1 ≤ B.etzionSilbersteinBound d) :
    (k ≤ (qRookPoly B (d - 1)).natTrailingDegree →
        Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) atTop (nhds 1)) ∧
      ((qRookPoly B (d - 1)).natTrailingDegree + 2 ≤ k →
        Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) atTop (nhds 0)) ∧
      (k = (qRookPoly B (d - 1)).natTrailingDegree + 1 →
        limsup (fun q : PrimePow ↦ ferrersRankDensityAt q B k d) atTop ≤ 1 / 2) :=
  ⟨tendsto_ferrersRankDensityAt_one_of_le_natTrailingDegree hd hκ,
    tendsto_ferrersRankDensityAt_zero_of_natTrailingDegree_add_two_le hd hκ hk_le,
    limsup_ferrersRankDensityAt_le_half_of_eq_natTrailingDegree_add_one hd hκ hk_le⟩

/-! ### Equivalence between asymptotic optimality and MDS-constructibility -/

/-- If `[B.IsProper]` and `IsMDSConstructible B d`, then optimal `[B, d]_q`-spaces are
asymptotically dense (`ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d → 1`). -/
theorem tendsto_ferrersRankDensityAt_of_isMDSConstructible {n m d : ℕ}
    {B : FerrersBoard n m} [B.IsProper] (hmds : IsMDSConstructible B d) :
    Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d)
      atTop (nhds 1) := by
  have hd1 : 1 ≤ d := (isMDSConstructible_iff.mp hmds).1
  rcases Nat.eq_zero_or_pos (B.etzionSilbersteinBound d) with hκ0 | hκ_pos
  · simp [hκ0, ferrersRankDensityAt_zero_dim]
  · have hκ : 1 ≤ B.etzionSilbersteinBound d := hκ_pos
    have htau :=
      (isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree B hd1 hκ).mp hmds
    exact tendsto_ferrersRankDensityAt_one_of_le_natTrailingDegree hd1 hκ htau.le

/-- Asymmetric MDS-constructibility (`n ≤ m`, `1 ≤ d ≤ n`) implies asymptotic density `1` of
optimal `[B, d]_q`-spaces. -/
theorem tendsto_ferrersRankDensityAt_of_isMDSConstructibleOrig {n m d : ℕ}
    {B : FerrersBoard n m} [B.IsProper] (horig : IsMDSConstructibleOrig B d) :
    Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d)
      atTop (nhds 1) := by
  rcases isMDSConstructibleOrig_iff.mp horig with ⟨hmn, hd1, hdn, _⟩
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · exact tendsto_ferrersRankDensityAt_of_isMDSConstructible (isMDSConstructible_one B)
  · have hmds := (isMDSConstructibleOrig_iff_isMDSConstructible B hmn hd2 hdn).mp horig
    exact tendsto_ferrersRankDensityAt_of_isMDSConstructible hmds

/-- **Asymptotic Characterization of MDS-Constructibility**: for a proper `n × m` Ferrers diagram
`B` and `1 ≤ d ≤ min n m`, optimal `[B, d]_q`-spaces have asymptotic density `1` as `q → +∞` if
and only if `(B, d)` is MDS-constructible. -/
theorem tendsto_ferrersRankDensityAt_iff_isMDSConstructible_of_le_min
    {n m d : ℕ} (B : FerrersBoard n m) [B.IsProper] (hd : 1 ≤ d) (hmin : d ≤ min n m) :
    Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d)
        atTop (nhds 1) ↔
      IsMDSConstructible B d := by
  refine ⟨fun hlim ↦ ?_, tendsto_ferrersRankDensityAt_of_isMDSConstructible⟩
  rcases Nat.eq_zero_or_pos (B.etzionSilbersteinBound d) with hκ0 | hκ_pos
  · refine isMDSConstructible_iff.mpr ⟨hd, hmin, ?_⟩
    have hle := sum_diagCard_sub_le_etzionSilbersteinBound B hd
    omega
  · have hκ : 1 ≤ B.etzionSilbersteinBound d := hκ_pos
    rcases eq_or_lt_of_le hd with rfl | hd2
    · exact isMDSConstructible_one B
    · have hκ_le : B.etzionSilbersteinBound d ≤ B.cells.card :=
        etzionSilbersteinBound_le_card_cells B d
      have hκ_prev : 1 ≤ B.etzionSilbersteinBound (d - 1) :=
        Nat.le_trans hκ (B.etzionSilbersteinBound_anti (by omega) (by omega))
      have htau_eq := natTrailingDegree_qRookPoly_eq_sum_diagCard_sub B (by omega) hκ_prev
      have htau_le : (qRookPoly B (d - 1)).natTrailingDegree ≤ B.etzionSilbersteinBound d := by
        rw [htau_eq]; exact sum_diagCard_sub_le_etzionSilbersteinBound B hd
      set τ := (qRookPoly B (d - 1)).natTrailingDegree
      set κ := B.etzionSilbersteinBound d
      by_cases h_eq : κ = τ
      · exact (isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree B hd hκ).mpr h_eq
      · by_cases h_one : κ = τ + 1
        · have hls :=
            limsup_ferrersRankDensityAt_le_half_of_eq_natTrailingDegree_add_one hd hκ hκ_le h_one
          rw [hlim.limsup_eq] at hls
          norm_num at hls
        · have h_two : τ + 2 ≤ κ := by omega
          have h0 :=
            tendsto_ferrersRankDensityAt_zero_of_natTrailingDegree_add_two_le hd hκ hκ_le h_two
          have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim h0
          norm_num at h10

/-- **Asymptotic Solution to the Etzion–Silberstein Problem**: for a proper `n × m` Ferrers diagram
`B` and `1 ≤ d` with `1 ≤ B.etzionSilbersteinBound d`, optimal `[B, d]_q`-spaces have asymptotic
density `1` as `q → +∞` if and only if `(B, d)` is MDS-constructible. -/
theorem tendsto_ferrersRankDensityAt_iff_isMDSConstructible {n m d : ℕ}
    (B : FerrersBoard n m) [B.IsProper] (hd : 1 ≤ d) (hκ : 1 ≤ B.etzionSilbersteinBound d) :
    Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d)
        atTop (nhds 1) ↔
      IsMDSConstructible B d :=
  tendsto_ferrersRankDensityAt_iff_isMDSConstructible_of_le_min B hd
    (B.le_min_of_etzionSilbersteinBound_pos hd hκ)

/-- At maximum rank `d = n` on a proper `n × m` Ferrers diagram with `n ≤ m`, asymmetric
MDS-constructibility holds if and only if `ferrersRankDensityAt q B (B.etzionSilbersteinBound n) n`
tends to `1` as `q → +∞`. -/
theorem isMDSConstructibleOrig_row_iff_tendsto_density {n m : ℕ}
    (B : FerrersBoard n m) [B.IsProper] (hmn : n ≤ m) :
    IsMDSConstructibleOrig B n ↔
      Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q B (B.etzionSilbersteinBound n) n)
        atTop (nhds 1) := by
  have hn1 : 1 ≤ n := B.row_pos
  have hmin : n ≤ min n m := le_min le_rfl hmn
  rw [tendsto_ferrersRankDensityAt_iff_isMDSConstructible_of_le_min B hn1 hmin]
  rcases eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1
    refine ⟨fun _ ↦ isMDSConstructible_one B, fun _ ↦ ?_⟩
    rw [isMDSConstructibleOrig_iff]
    refine ⟨hmn, le_rfl, le_rfl, ?_⟩
    rw [B.etzionSilbersteinBound_one]
    have htot := sum_diagCard_eq_card_cells B
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at htot
    simpa using htot.symm
  · exact isMDSConstructibleOrig_iff_isMDSConstructible B hmn hn2 le_rfl

/-- **Combinatorial Large-`q` Optimality on Prime-Power Fields**: if `[B.IsProper]` and
`IsMDSConstructible B d`, then `EtzionSilbersteinConjectureAt (PrimePowField q) B d` holds for all
sufficiently large prime powers `q` (proved purely from the moment bound without diagonal MDS code
constructions). -/
theorem eventually_etzionSilbersteinConjectureAt_primePowField_of_isMDSConstructible {n m d : ℕ}
    {B : FerrersBoard n m} [B.IsProper] (hmds : IsMDSConstructible B d) :
    ∀ᶠ q : PrimePow in atTop, EtzionSilbersteinConjectureAt (PrimePowField q) B d := by
  have hlim := tendsto_ferrersRankDensityAt_of_isMDSConstructible hmds
  have hev : ∀ᶠ q : PrimePow in atTop,
      0 < ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d :=
    hlim.eventually (lt_mem_nhds zero_lt_one)
  refine hev.mono fun q hpos ↦ ?_
  rw [ferrersRankDensityAt_def, ferrersRankDensity_def] at hpos
  have hcnt : 0 < ferrersRankSpaceCount (PrimePowField q) B (B.etzionSilbersteinBound d) d := by
    by_contra h0
    push Not at h0
    have hzero : ferrersRankSpaceCount (PrimePowField q) B (B.etzionSilbersteinBound d) d = 0 :=
      Nat.eq_zero_of_le_zero h0
    simp [hzero] at hpos
  rw [← card_ferrersRankSpaces] at hcnt
  obtain ⟨C, hCmem⟩ := Finset.card_pos.mp hcnt
  rcases mem_ferrersRankSpaces.mp hCmem with ⟨hC, hdim⟩
  exact ⟨C, hC, hdim⟩

/-- **Combinatorial Large-`q` Optimality over Arbitrary Finite Fields**: if `[B.IsProper]` and
`IsMDSConstructible B d`, there exists a threshold `Q : ℕ` such that every finite field `F` of
cardinality `Q ≤ Fintype.card F` admits an optimal `[B, d]`-space. -/
theorem exists_card_le_etzionSilbersteinConjectureAt_of_isMDSConstructible {n m d : ℕ}
    {B : FerrersBoard n m} [B.IsProper] (hmds : IsMDSConstructible B d) :
    ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F], Q ≤ Fintype.card F →
      EtzionSilbersteinConjectureAt F B d := by
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.mp
    (eventually_etzionSilbersteinConjectureAt_primePowField_of_isMDSConstructible hmds)
  refine ⟨q₀.1, fun F _ _ hF ↦ ?_⟩
  have hpp : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
  let q : PrimePow := ⟨Fintype.card F, hpp⟩
  have hqq₀ : q₀ ≤ q := hF
  have hES := hq₀ q hqq₀
  have hcard : Fintype.card (PrimePowField q) = Fintype.card F := card_primePowField q
  exact (etzionSilbersteinConjectureAt_congr_ringEquiv
    (FiniteField.ringEquivOfCardEq hcard)).mp hES

/-! ### Rectangular MRD sparseness and the `n = 2` boundary counterexample -/

private lemma card_boardDiag_full {n m i : ℕ} (hi1 : 1 ≤ i) :
    diagCard (FerrersBoard.full n m) i = min (min i (m + n - i)) (min n m) := by
  rw [diagCard_def, diagCells_def]
  have hinter : boardDiag n m i ∩ (FerrersBoard.full n m).cells = boardDiag n m i := by
    rw [FerrersBoard.cells_full, Finset.inter_univ]
  rw [hinter]
  have hbij : (boardDiag n m i).card =
      (Finset.univ.filter fun r : Fin n ↦ i ≤ r.1 + m ∧ r.1 + 1 ≤ i).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun r hr ↦ ?_)
    · rw [mem_boardDiag] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by omega, by omega⟩
    · rw [mem_boardDiag] at hp₁ hp₂
      ext
      · exact congrArg Fin.val h
      · have h1 := congrArg Fin.val h; omega
    · rw [Finset.mem_filter] at hr
      refine ⟨(r, ⟨r.1 + m - i, by omega⟩), ?_, rfl⟩
      simp only [mem_boardDiag]
      omega
  rw [hbij]
  have hrange : (Finset.univ.filter fun r : Fin n ↦ i ≤ r.1 + m ∧ r.1 + 1 ≤ i).card =
      ((Finset.range n).filter fun r : ℕ ↦ i ≤ r + m ∧ r + 1 ≤ i).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ?_)
    · rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_range.mpr r.2, hr.2⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩
  rw [hrange]
  have hIco : (Finset.range n).filter (fun r : ℕ ↦ i ≤ r + m ∧ r + 1 ≤ i) =
      Finset.Ico (i - m) (min n i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
    omega
  rw [hIco, Nat.card_Ico]
  omega

private lemma sum_Icc_diagCard_full_sub {n m r : ℕ} (hr : r ≤ min n m) :
    ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard (FerrersBoard.full n m) i - r) =
      (m - r) * (n - r) := by
  rcases eq_or_ne (min n m) 0 with h0 | hpos
  · have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.sub_zero]
    rw [sum_diagCard_eq_card_cells, FerrersBoard.card_cells_full]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hm0 : m = 0 := by omega
      subst hm0; simp
  · set a := min n m
    set b := max n m
    have hab : a + b = m + n := (min_add_max n m).trans (add_comm n m)
    have hprod : (m - r) * (n - r) = (b - r) * (a - r) := by
      rcases le_total n m with hnm | hmn
      · simp [a, b, min_eq_left hnm, max_eq_right hnm]
      · simp [a, b, min_eq_right hmn, max_eq_left hmn, mul_comm]
    rw [hprod]
    have hcongr : ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard (FerrersBoard.full n m) i - r) =
        ∑ i ∈ Finset.Icc 1 (a + b - 1), (min (min i (a + b - i)) a - r) := by
      have hlim : m + n - 1 = a + b - 1 := by omega
      rw [hlim]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [card_boardDiag_full hi.1, ← hab]
    rw [hcongr]
    have hab_ge : a ≤ b := min_le_max
    have ha1 : 1 ≤ a := by omega
    have hsplit1 : Finset.Icc 1 (a + b - 1) =
        Finset.Icc 1 b ∪ Finset.Icc (b + 1) (a + b - 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 b) (Finset.Icc (b + 1) (a + b - 1)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
    have hsplit2 : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    have hmid : ∑ i ∈ Finset.Icc a b, (min (min i (a + b - i)) a - r) =
        (b - a + 1) * (a - r) := by
      have heq : ∀ i ∈ Finset.Icc a b, min (min i (a + b - i)) a - r = a - r := by
        intro i hi; rw [Finset.mem_Icc] at hi; omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hlen : b + 1 - a = b - a + 1 := by omega
      rw [hlen]
    have hright : ∑ i ∈ Finset.Icc (b + 1) (a + b - 1), (min (min i (a + b - i)) a - r) =
        ∑ j ∈ Finset.Icc 1 (a - 1), (min (min j (a + b - j)) a - r) := by
      refine Finset.sum_bij (fun i _ ↦ a + b - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun i hi ↦ ?_)
      · rw [Finset.mem_Icc] at hi ⊢; omega
      · rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨a + b - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hi
        have hsub : a + b - (a + b - i) = i := by omega
        rw [hsub, min_comm (a + b - i) i]
    rw [hmid, hright]
    have hleft : ∀ j ∈ Finset.Icc 1 (a - 1), min (min j (a + b - j)) a - r = j - r := by
      intro j hj; rw [Finset.mem_Icc] at hj; omega
    rw [Finset.sum_congr rfl hleft]
    set k := a - r
    have hsum_k : ∑ j ∈ Finset.Icc 1 (a - 1), (j - r) = ∑ t ∈ Finset.range k, t := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have h0' : ∀ j ∈ Finset.Icc 1 (a - 1), j - r = 0 := by
          intro j hj; rw [Finset.mem_Icc] at hj; omega
        rw [hk0, Finset.sum_range_zero, Finset.sum_eq_zero h0']
      · have hsplit_r : Finset.Icc 1 (a - 1) =
            Finset.Icc 1 r ∪ Finset.Icc (r + 1) (a - 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_r : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (a - 1)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
        rw [hsplit_r, Finset.sum_union hdisj_r]
        have hz : ∑ j ∈ Finset.Icc 1 r, (j - r) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega
        rw [hz, zero_add]
        have hrange_k : Finset.range k = {0} ∪ Finset.Icc 1 (k - 1) := by
          ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Icc]; omega
        have hdisj_k : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 (k - 1)) := by simp
        rw [hrange_k, Finset.sum_union hdisj_k, Finset.sum_singleton, zero_add]
        refine Finset.sum_bij (fun j _ ↦ j - r) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at hj ⊢; omega
        · rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · rw [Finset.mem_Icc] at ht
          exact ⟨t + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hsum_k]
    have hgauss := Finset.sum_range_id_mul_two k
    have hcalc : 2 * ∑ t ∈ Finset.range k, t = k * (k - 1) := by linarith
    have halg : k * (k - 1) + (b - a + 1) * k = (b - r) * k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0]
      · have h1 : k - 1 + (b - a + 1) = b - r := by omega
        calc k * (k - 1) + (b - a + 1) * k
            = (k - 1 + (b - a + 1)) * k := by ring
          _ = (b - r) * k := by rw [h1]
    linarith

/-- On the full rectangular `n × m` Ferrers diagram `FerrersBoard.full n m`, for every
`1 ≤ d ≤ min n m`, the trailing degree of `qRookPoly (FerrersBoard.full n m) (d - 1)` equals
`(m - d + 1) * (n - d + 1)`. -/
theorem natTrailingDegree_qRookPoly_full {n m d : ℕ} (hd : 1 ≤ d) (hmin : d ≤ min n m) :
    (qRookPoly (FerrersBoard.full n m) (d - 1)).natTrailingDegree =
      (m - d + 1) * (n - d + 1) := by
  have hn1 : 0 < n := by omega
  have hm1 : 0 < m := by omega
  have hprop : (FerrersBoard.full n m).IsProper :=
    ⟨hn1, hm1, FerrersBoard.mem_full n m _, FerrersBoard.mem_full n m _⟩
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [Nat.sub_self, qRookPoly_zero, Polynomial.natTrailingDegree_X_pow,
      FerrersBoard.card_cells_full]
    have hm_eq : m - 1 + 1 = m := by omega
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hm_eq, hn_eq, mul_comm]
  · have hκ : 1 ≤ (FerrersBoard.full n m).etzionSilbersteinBound (d - 1) := by
      rw [FerrersBoard.etzionSilbersteinBound_full (by omega) (by omega)]
      have hmax : 1 ≤ max n m := by omega
      have hsub : 1 ≤ min n m + 1 - (d - 1) := by omega
      exact Nat.mul_pos hmax hsub
    have htrai := @natTrailingDegree_qRookPoly_eq_sum_diagCard_sub n m (FerrersBoard.full n m)
      hprop (d - 1) (by omega) hκ
    rw [htrai, sum_Icc_diagCard_full_sub (by omega)]
    have hm_sub : m - (d - 1) = m - d + 1 := by omega
    have hn_sub : n - (d - 1) = n - d + 1 := by omega
    rw [hm_sub, hn_sub]

/-- **Counterexample to the `n ≥ 2` MRD-Sparseness Inequality at `n = 2, d = 2`**: for every
`2 ≤ m`, on `FerrersBoard.full 2 m` at `d = 2`, `(FerrersBoard.full 2 m).etzionSilbersteinBound 2`
equals `m < (m - 2 + 1) * (2 - 2 + 1) + 2`, and optimal `[full 2 m, 2]_q`-spaces are not
asymptotically sparse (`¬ Tendsto ... (nhds 0)`). -/
theorem not_etzionSilbersteinBound_full_ge_add_two_two_row {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ min 2 m ∧
      (FerrersBoard.full 2 m).etzionSilbersteinBound 2 = m ∧
      (qRookPoly (FerrersBoard.full 2 m) 1).natTrailingDegree = m - 1 ∧
      ¬ ((qRookPoly (FerrersBoard.full 2 m) 1).natTrailingDegree + 2 ≤
          (FerrersBoard.full 2 m).etzionSilbersteinBound 2) ∧
      ¬ Tendsto (fun q : PrimePow ↦
          ferrersRankDensityAt q (FerrersBoard.full 2 m)
            ((FerrersBoard.full 2 m).etzionSilbersteinBound 2) 2) atTop (nhds 0) := by
  have hmin : 2 ≤ min 2 m := le_min le_rfl hm
  have hκ : (FerrersBoard.full 2 m).etzionSilbersteinBound 2 = m :=
    etzionSilbersteinBound_full_two_row hm
  have htau : (qRookPoly (FerrersBoard.full 2 m) 1).natTrailingDegree = m - 1 := by
    have h := natTrailingDegree_qRookPoly_full (n := 2) (m := m) (d := 2) (by decide) hmin
    have h1 : (m - 2 + 1) * (2 - 2 + 1) = m - 1 := by omega
    exact h.trans h1
  refine ⟨hmin, hκ, htau, by omega, ?_⟩
  rw [hκ]
  exact (neither_sparse_nor_dense_full_two_row hm).1

/-- Whenever `3 ≤ min n m` and `2 ≤ d ≤ min n m`, the Etzion–Silberstein bound of
`FerrersBoard.full n m` exceeds `(qRookPoly (FerrersBoard.full n m) (d - 1)).natTrailingDegree` by
at least `2`. -/
theorem etzionSilbersteinBound_full_ge_natTrailingDegree_add_two {n m d : ℕ}
    (h3 : 3 ≤ min n m) (hd2 : 2 ≤ d) (hmin : d ≤ min n m) :
    (qRookPoly (FerrersBoard.full n m) (d - 1)).natTrailingDegree + 2 ≤
      (FerrersBoard.full n m).etzionSilbersteinBound d := by
  rw [natTrailingDegree_qRookPoly_full (by omega) hmin,
    FerrersBoard.etzionSilbersteinBound_full (by omega) hmin]
  set a := min n m
  set b := max n m
  have hprod : (m - d + 1) * (n - d + 1) = (b - d + 1) * (a - d + 1) := by
    rcases le_total n m with hnm | hmn
    · have h1 : m - d + 1 = b - d + 1 := by simp [b, max_eq_right hnm]
      have h2 : n - d + 1 = a - d + 1 := by simp [a, min_eq_left hnm]
      rw [h1, h2]
    · have h1 : m - d + 1 = a - d + 1 := by simp [a, min_eq_right hmn]
      have h2 : n - d + 1 = b - d + 1 := by simp [b, max_eq_left hmn]
      rw [h1, h2, mul_comm]
  rw [hprod]
  have hab : a ≤ b := min_le_max
  have ha_sub : a + 1 - d = a - d + 1 := by omega
  rw [ha_sub]
  have hb_split : b = (b - d + 1) + (d - 1) := by omega
  have hdiff : b * (a - d + 1) = (b - d + 1) * (a - d + 1) + (d - 1) * (a - d + 1) := by
    conv_lhs => rw [hb_split]
    ring
  have hge2 : 2 ≤ (d - 1) * (a - d + 1) := by
    rcases eq_or_lt_of_le hd2 with rfl | hd3
    · have : 2 ≤ a - 2 + 1 := by omega
      simpa using this
    · have h1 : 2 ≤ d - 1 := by omega
      have h2 : 1 ≤ a - d + 1 := by omega
      nlinarith
  omega

/-- **Sparseness of Rectangular MRD Codes**: for all `3 ≤ min n m` and `2 ≤ d ≤ min n m`, optimal
`[FerrersBoard.full n m, d]_q`-spaces (linear `n × m` MRD codes of minimum rank `d`) are
asymptotically sparse (`ferrersRankDensityAt q (full n m) κ d → 0` as `q → +∞`). -/
theorem tendsto_ferrersRankDensityAt_full_zero {n m d : ℕ} (h3 : 3 ≤ min n m) (hd2 : 2 ≤ d)
    (hmin : d ≤ min n m) :
    Tendsto (fun q : PrimePow ↦
        ferrersRankDensityAt q (FerrersBoard.full n m)
          ((FerrersBoard.full n m).etzionSilbersteinBound d) d)
      atTop (nhds 0) := by
  have hgap := etzionSilbersteinBound_full_ge_natTrailingDegree_add_two h3 hd2 hmin
  have hκ : 1 ≤ (FerrersBoard.full n m).etzionSilbersteinBound d := by omega
  have hκ_le : (FerrersBoard.full n m).etzionSilbersteinBound d ≤
      (FerrersBoard.full n m).cells.card :=
    etzionSilbersteinBound_le_card_cells _ _
  exact tendsto_ferrersRankDensityAt_zero_of_natTrailingDegree_add_two_le (by omega) hκ hκ_le hgap

/-! ### Asymptotic sparseness of diagonally MDS-constructed spaces -/

private lemma tendsto_prod_one {ι : Type*} (s : Finset ι)
    (f : ι → PrimePow → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 1)) :
    Tendsto (fun q : PrimePow ↦ ∏ i ∈ s, f i q) atTop (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmul : Tendsto (fun q : PrimePow ↦ f a q * ∏ i ∈ s, f i q) atTop (nhds (1 * 1)) :=
        ha'.mul hs'
      rw [mul_one] at hmul
      exact hmul.congr fun q ↦ (Finset.prod_insert ha).symm

private lemma tendsto_prod_activeDiags_qBinom_div_pow {n m d : ℕ} (B : FerrersBoard n m) :
    Tendsto (fun q : PrimePow ↦
        (∏ i ∈ activeDiags B d,
            qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1))) /
          (q.1 : ℝ) ^ ((d - 1) * ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))))
      atTop (nhds 1) := by
  have hsum_exp : (d - 1) * ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) =
      ∑ i ∈ activeDiags B d,
        (diagCard B i - (d - 1)) * (diagCard B i - (diagCard B i - (d - 1))) := by
    rw [← sum_activeDiags_diagCard_sub B d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdi : d ≤ diagCard B i := (mem_activeDiags.mp hi).2
    have hsub : diagCard B i - (diagCard B i - (d - 1)) = d - 1 := by omega
    rw [hsub, mul_comm]
  rw [hsum_exp]
  have hprod := tendsto_prod_one (activeDiags B d)
    (fun i q ↦ qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1)) /
      (q.1 : ℝ) ^ ((diagCard B i - (d - 1)) * (diagCard B i - (diagCard B i - (d - 1)))))
    (fun i _ ↦ tendsto_qBinom_div_pow_primePow (Nat.sub_le _ _))
  refine hprod.congr fun q ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Big-`O` Sparseness of Diagonally MDS-Constructed Spaces (Asymmetric Hypothesis)**: for a
proper `n × m` Ferrers diagram `B` (`n ≤ m`, `1 ≤ d ≤ n`) with `IsMDSConstructibleOrig B d` and
`κ = B.etzionSilbersteinBound d`,
`|MC(B, d)| / (qBinom q |B| κ * δ_q(B, κ, d)) = O(q^{-κ(|B| - κ - d + 1)})` as `q → +∞`. -/
theorem isBigO_mdsConstructedSpaces_div_optimal_orig {n m d : ℕ} {B : FerrersBoard n m}
    [B.IsProper] (horig : IsMDSConstructibleOrig B d) :
    (fun q : PrimePow ↦
        (Nat.card (mdsConstructedSpaces (PrimePowField q) B d) : ℝ) /
          (qBinom (q.1 : ℝ) B.cells.card (B.etzionSilbersteinBound d) *
            ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d)) =O[atTop]
      (fun q : PrimePow ↦
        (q.1 : ℝ) ^ (-(B.etzionSilbersteinBound d : ℤ) *
          ((B.cells.card : ℤ) - (B.etzionSilbersteinBound d : ℤ) - (d : ℤ) + 1))) := by
  rcases isMDSConstructibleOrig_iff.mp horig with ⟨_, hd1, _, hκ_eq⟩
  set κ := B.etzionSilbersteinBound d
  have hκ_le : κ ≤ B.cells.card := etzionSilbersteinBound_le_card_cells B d
  have hnum := tendsto_prod_activeDiags_qBinom_div_pow (d := d) B
  rw [← hκ_eq] at hnum
  have hden_qb := tendsto_qBinom_div_pow_primePow hκ_le
  have hden_δ := tendsto_ferrersRankDensityAt_of_isMDSConstructibleOrig horig
  have hden : Tendsto (fun q : PrimePow ↦
      (qBinom (q.1 : ℝ) B.cells.card κ / (q.1 : ℝ) ^ (κ * (B.cells.card - κ))) *
        ferrersRankDensityAt q B κ d) atTop (nhds 1) := by
    simpa using hden_qb.mul hden_δ
  have hrat : Tendsto (fun q : PrimePow ↦
      ((∏ i ∈ activeDiags B d,
          qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1))) /
        (q.1 : ℝ) ^ ((d - 1) * κ)) /
      ((qBinom (q.1 : ℝ) B.cells.card κ / (q.1 : ℝ) ^ (κ * (B.cells.card - κ))) *
        ferrersRankDensityAt q B κ d)) atTop (nhds 1) := by
    have hdiv := hnum.div hden (by norm_num)
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hev_rat : ∀ᶠ q : PrimePow in atTop,
      ((∏ i ∈ activeDiags B d,
          qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1))) /
        (q.1 : ℝ) ^ ((d - 1) * κ)) /
      ((qBinom (q.1 : ℝ) B.cells.card κ / (q.1 : ℝ) ^ (κ * (B.cells.card - κ))) *
        ferrersRankDensityAt q B κ d) < 2 :=
    hrat.eventually (gt_mem_nhds one_lt_two)
  have hev_δ : ∀ᶠ q : PrimePow in atTop, 0 < ferrersRankDensityAt q B κ d :=
    hden_δ.eventually (lt_mem_nhds zero_lt_one)
  refine IsBigO.of_bound 2 ((hev_rat.and hev_δ).mono fun q ⟨hrat_lt, hδ_pos⟩ ↦ ?_)
  have hx_pos : (0 : ℝ) < (q.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
  have hqb_pos_nat : 0 < qBinom q.1 B.cells.card κ := Nat.qBinom_pos q.1 hκ_le
  have hqb_real_eq : ((qBinom q.1 B.cells.card κ : ℕ) : ℝ) = qBinom (q.1 : ℝ) B.cells.card κ := by
    simpa using (RingHom.map_qBinom (Nat.castRingHom ℝ) q.1 B.cells.card κ)
  have hqb_pos : 0 < qBinom (q.1 : ℝ) B.cells.card κ := by
    rw [← hqb_real_eq]; exact Nat.cast_pos.mpr hqb_pos_nat
  have hcard_le : (Nat.card (mdsConstructedSpaces (PrimePowField q) B d) : ℝ) ≤
      ∏ i ∈ activeDiags B d, qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1)) := by
    have hnat := natCard_mdsConstructedSpaces_le (F := PrimePowField q) B hd1
    rw [card_primePowField] at hnat
    have hcast : ((∏ i ∈ activeDiags B d,
        qBinom q.1 (diagCard B i) (diagCard B i - (d - 1)) : ℕ) : ℝ) =
        ∏ i ∈ activeDiags B d, qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1)) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simpa using
        (RingHom.map_qBinom (Nat.castRingHom ℝ) q.1 (diagCard B i) (diagCard B i - (d - 1)))
    rw [← hcast]
    exact Nat.cast_le.mpr hnat
  set E : ℤ := -(κ : ℤ) * ((B.cells.card : ℤ) - (κ : ℤ) - (d : ℤ) + 1)
  have hexp : (((d - 1) * κ : ℕ) : ℤ) - ((κ * (B.cells.card - κ) : ℕ) : ℤ) = E := by
    have hd_cast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hB_cast : ((B.cells.card - κ : ℕ) : ℤ) = (B.cells.card : ℤ) - (κ : ℤ) := by omega
    push_cast
    rw [hd_cast, hB_cast]
    dsimp [E]; ring
  have hzpow : (q.1 : ℝ) ^ ((d - 1) * κ) / (q.1 : ℝ) ^ (κ * (B.cells.card - κ)) =
      (q.1 : ℝ) ^ E := by
    rw [← hexp, zpow_sub₀ hx_pos.ne', zpow_natCast, zpow_natCast]
  have hprod_div :
      (∏ i ∈ activeDiags B d, qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1))) /
        (qBinom (q.1 : ℝ) B.cells.card κ * ferrersRankDensityAt q B κ d) =
      (((∏ i ∈ activeDiags B d,
            qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1))) /
          (q.1 : ℝ) ^ ((d - 1) * κ)) /
        ((qBinom (q.1 : ℝ) B.cells.card κ / (q.1 : ℝ) ^ (κ * (B.cells.card - κ))) *
          ferrersRankDensityAt q B κ d)) * (q.1 : ℝ) ^ E := by
    rw [← hzpow]
    have hp1 : (q.1 : ℝ) ^ ((d - 1) * κ) ≠ 0 := pow_ne_zero _ hx_pos.ne'
    have hp2 : (q.1 : ℝ) ^ (κ * (B.cells.card - κ)) ≠ 0 := pow_ne_zero _ hx_pos.ne'
    field_simp [hqb_pos.ne', hδ_pos.ne', hp1, hp2]
  have hden_prod_pos : 0 < qBinom (q.1 : ℝ) B.cells.card κ * ferrersRankDensityAt q B κ d :=
    mul_pos hqb_pos hδ_pos
  have hzpow_pos : 0 < (q.1 : ℝ) ^ E := zpow_pos hx_pos E
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_prod_pos.le),
    Real.norm_of_nonneg hzpow_pos.le]
  calc (Nat.card (mdsConstructedSpaces (PrimePowField q) B d) : ℝ) /
        (qBinom (q.1 : ℝ) B.cells.card κ * ferrersRankDensityAt q B κ d)
      ≤ (∏ i ∈ activeDiags B d, qBinom (q.1 : ℝ) (diagCard B i) (diagCard B i - (d - 1))) /
          (qBinom (q.1 : ℝ) B.cells.card κ * ferrersRankDensityAt q B κ d) :=
        div_le_div_of_nonneg_right hcard_le hden_prod_pos.le
    _ ≤ 2 * (q.1 : ℝ) ^ E := by
        rw [hprod_div]
        nlinarith [hrat_lt.le, hzpow_pos]

/-- **Big-`O` Sparseness of Diagonally MDS-Constructed Spaces**: for a proper `n × m` Ferrers
diagram `B` with `n ≤ m` and `IsMDSConstructible B d`, setting `κ = B.etzionSilbersteinBound d`,
`|MC(B, d)| / (qBinom q |B| κ * δ_q(B, κ, d)) = O(q^{-κ(|B| - κ - d + 1)})` as `q → +∞`. -/
theorem isBigO_mdsConstructedSpaces_div_optimal {n m d : ℕ} {B : FerrersBoard n m} [B.IsProper]
    (hmn : n ≤ m) (hmds : IsMDSConstructible B d) :
    (fun q : PrimePow ↦
        (Nat.card (mdsConstructedSpaces (PrimePowField q) B d) : ℝ) /
          (qBinom (q.1 : ℝ) B.cells.card (B.etzionSilbersteinBound d) *
            ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d)) =O[atTop]
      (fun q : PrimePow ↦
        (q.1 : ℝ) ^ (-(B.etzionSilbersteinBound d : ℤ) *
          ((B.cells.card : ℤ) - (B.etzionSilbersteinBound d : ℤ) - (d : ℤ) + 1))) := by
  rcases isMDSConstructible_iff.mp hmds with ⟨hd1, hmin, _⟩
  have hdn : d ≤ n := hmin.trans (min_le_left n m)
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [B.etzionSilbersteinBound_one, qBinom_self, ferrersRankDensityAt_dist_one q B le_rfl]
    have hcard_le : Nat.card (mdsConstructedSpaces (PrimePowField q) B 1) ≤ 1 := by
      have hle := natCard_mdsConstructedSpaces_le (F := PrimePowField q) B le_rfl
      have hprod1 : ∏ i ∈ activeDiags B 1,
          qBinom (Fintype.card (PrimePowField q)) (diagCard B i) (diagCard B i - (1 - 1)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [qBinom_self]
      omega
    have hnum_le : (Nat.card (mdsConstructedSpaces (PrimePowField q) B 1) : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le
    have hexp0 :
        -(B.cells.card : ℤ) * ((B.cells.card : ℤ) - (B.cells.card : ℤ) - ((1 : ℕ) : ℤ) + 1) =
          0 := by push_cast; ring
    rw [hexp0, zpow_zero, mul_one, div_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_one, mul_one]
    exact hnum_le
  · exact isBigO_mdsConstructedSpaces_div_optimal_orig
      ((isMDSConstructibleOrig_iff_isMDSConstructible B hmn hd2 hdn).mpr hmds)

/-- Whenever `n ≤ m`, `2 ≤ d`, `1 ≤ B.etzionSilbersteinBound d`, and `IsMDSConstructible B d`, the
proportion of diagonally MDS-constructed spaces among all optimal `[B, d]_q`-spaces tends to `0` as
`q → +∞`. -/
theorem tendsto_mdsConstructedSpaces_div_optimal_zero {n m d : ℕ} {B : FerrersBoard n m}
    [B.IsProper] (hmn : n ≤ m) (hd2 : 2 ≤ d) (hκ : 1 ≤ B.etzionSilbersteinBound d)
    (hmds : IsMDSConstructible B d) :
    Tendsto (fun q : PrimePow ↦
        (Nat.card (mdsConstructedSpaces (PrimePowField q) B d) : ℝ) /
          (qBinom (q.1 : ℝ) B.cells.card (B.etzionSilbersteinBound d) *
            ferrersRankDensityAt q B (B.etzionSilbersteinBound d) d))
      atTop (nhds 0) := by
  have hbigO := isBigO_mdsConstructedSpaces_div_optimal hmn hmds
  set κ := B.etzionSilbersteinBound d
  set E : ℤ := -(κ : ℤ) * ((B.cells.card : ℤ) - (κ : ℤ) - (d : ℤ) + 1)
  have hsum_cells := sum_diagCard_eq_card_cells B
  have hsum_mds := (isMDSConstructible_iff.mp hmds).2.2
  have hex_active : ∃ i₀ ∈ Finset.Icc 1 (m + n - 1), d ≤ diagCard B i₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by have := hall i hi; omega
    omega
  obtain ⟨i₀, hi₀_mem, hi₀_ge⟩ := hex_active
  have h1_mem : 1 ∈ Finset.Icc 1 (m + n - 1) := by
    have hn1 : 1 ≤ n := B.row_pos
    rw [Finset.mem_Icc]; omega
  have hd1_eq : diagCard B 1 = 1 := diagCard_one_of_isProper B
  have hi₀_ne : i₀ ≠ 1 := by intro h; subst h; omega
  have hdiff_ge : d ≤ B.cells.card - κ := by
    have hdiff_sum : B.cells.card - κ =
        ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (diagCard B i - (d - 1))) := by
      have hadd : ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (diagCard B i - (d - 1))) +
          ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) =
          ∑ i ∈ Finset.Icc 1 (m + n - 1), diagCard B i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by omega
      omega
    rw [hdiff_sum]
    have hpair : ({1, i₀} : Finset ℕ) ⊆ Finset.Icc 1 (m + n - 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1_mem
      · rw [Finset.mem_singleton.mp hx']; exact hi₀_mem
    have hle := Finset.sum_le_sum_of_subset hpair
      (f := fun i ↦ diagCard B i - (diagCard B i - (d - 1)))
    rw [Finset.sum_pair hi₀_ne.symm] at hle
    omega
  have hE_neg : E ≤ -1 := by
    have hpos1 : (1 : ℤ) ≤ (κ : ℤ) := by omega
    have hpos2 : (1 : ℤ) ≤ (B.cells.card : ℤ) - (κ : ℤ) - (d : ℤ) + 1 := by omega
    have hmul : (1 : ℤ) ≤ (κ : ℤ) * ((B.cells.card : ℤ) - (κ : ℤ) - (d : ℤ) + 1) :=
      one_le_mul_of_one_le_of_one_le hpos1 hpos2
    dsimp [E]; linarith
  obtain ⟨c, hc⟩ := isBigO_iff.mp hbigO
  let C : ℝ := max c 0
  have hC_ev : ∀ᶠ q : PrimePow in atTop,
      ‖(Nat.card (mdsConstructedSpaces (PrimePowField q) B d) : ℝ) /
        (qBinom (q.1 : ℝ) B.cells.card κ * ferrersRankDensityAt q B κ d)‖ ≤
        C * (q.1 : ℝ) ^ E := by
    refine hc.mono fun q hq ↦ ?_
    have hx_pos : (0 : ℝ) < (q.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
    have hz_pos : 0 < (q.1 : ℝ) ^ E := zpow_pos hx_pos E
    rw [Real.norm_of_nonneg hz_pos.le] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hz_pos.le)
  have hzpow_zero : Tendsto (fun q : PrimePow ↦ C * (q.1 : ℝ) ^ E) atTop (nhds 0) := by
    have hinv : Tendsto (fun q : PrimePow ↦ (q.1 : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
    have hle_inv : ∀ q : PrimePow, 0 ≤ (q.1 : ℝ) ^ E ∧ (q.1 : ℝ) ^ E ≤ (q.1 : ℝ)⁻¹ := by
      intro q
      have hx1 : (1 : ℝ) ≤ (q.1 : ℝ) := by
        have := two_le_primePow q; exact_mod_cast (by omega : 1 ≤ q.1)
      have hx0 : (0 : ℝ) < (q.1 : ℝ) :=
        Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
      refine ⟨(zpow_pos hx0 E).le, ?_⟩
      simpa [zpow_neg_one] using zpow_le_zpow_right₀ hx1 hE_neg
    have hz0 : Tendsto (fun q : PrimePow ↦ (q.1 : ℝ) ^ E) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun q ↦ (hle_inv q).1) (fun q ↦ (hle_inv q).2)
    simpa using hz0.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzpow_zero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hC_ev)

end Papers.arxiv_2209_05114
