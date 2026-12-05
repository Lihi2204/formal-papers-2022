module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Shrivastava, "Littlewood-Richardson
   coefficients as a signed sum of Kostka numbers", arXiv:2211.10669,
   https://arxiv.org/abs/2211.10669. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import Papers.arxiv_2211_10669.Defs
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Yamanouchi

/-!
# Dominance Criterion for Kostka Numbers and the King–Tollu–Toumazet Identity (`arXiv:2211.10669`)

This module formalizes two results from Sections 1 and 2 of Sagar Shrivastava,
*"Littlewood-Richardson coefficients as a signed sum of Kostka numbers"* (`arXiv:2211.10669`),
proved under standard Lean axioms:

1. **Section 2, Proposition 1** (`proposition1_kostka_ne_zero_iff`): for partitions $\mu, \xi$ of
   $n$, $K_{\mu \xi} \neq 0$ if and only if $\sum_{i < k} \xi_i \le \sum_{i < k} \mu_i$ for all
   $k$ (equivalently $\xi \trianglelefteq \mu$). Both directions are proved directly via the
   paper's arguments:
   - Forward (`kostka_ne_zero_implies_partial_sums`): in a semistandard Young tableau, every entry
     at row $i$ is at least $i$, so entries $< k$ lie in the first $k$ rows.
   - Converse (`exists_ssyt_of_dominates_greedy`): bottom-up greedy threshold-row reduction
     (`greedyThresholdRow`, `greedyReducedDiagram`), removing a horizontal strip of size
     $\xi_{k-1}$ from $\mu$ while preserving dominance over the truncated shape $\xi'$,
     illustrated on the worked example $\mu = (14, 11, 6, 5, 3)$, $\xi = (9, 8, 8, 7, 7)$
     (`muEx14`, `xiEx9`).
2. **Section 1, King–Tollu–Toumazet identity** (`kostkaNumber_eq_littlewoodRichardsonCoeff_ktt`):
   $K_{\lambda \mu} = c_{\sigma \lambda}^\tau$ where
   $\tau_i = \sum_{j \ge i} \mu_j$ and $\sigma_i = \sum_{j \ge i + 1} \mu_j$, established via an
   explicit bijection `lrTableauKttEquivSSYT` between Littlewood–Richardson tableaux of skew shape
   $\tau / \sigma$ and content $\lambda$ and semistandard Young tableaux of shape $\lambda$ and
   content $\mu$.

## Main declarations

- `Papers.arxiv_2211_10669.kostka_ne_zero_implies_partial_sums`
- `Papers.arxiv_2211_10669.greedyThresholdRow`
- `Papers.arxiv_2211_10669.greedyReducedRowLen`
- `Papers.arxiv_2211_10669.greedyReducedDiagram`
- `Papers.arxiv_2211_10669.greedyReducedDiagram_interlacedBy`
- `Papers.arxiv_2211_10669.greedyReducedDiagram_dominates`
- `Papers.arxiv_2211_10669.exists_ssyt_of_dominates_greedy`
- `Papers.arxiv_2211_10669.proposition1_kostka_ne_zero_iff`
- `Papers.arxiv_2211_10669.muEx14`
- `Papers.arxiv_2211_10669.xiEx9`
- `Papers.arxiv_2211_10669.kttOuterRowLen`
- `Papers.arxiv_2211_10669.kttInnerRowLen`
- `Papers.arxiv_2211_10669.kttOuterPart`
- `Papers.arxiv_2211_10669.kttInnerPart`
- `Papers.arxiv_2211_10669.lrTableauKttEquivSSYT`
- `Papers.arxiv_2211_10669.kostkaNumber_eq_littlewoodRichardsonCoeff_ktt`
-/

public section

namespace Papers.arxiv_2211_10669

open Finset TauCeti YoungDiagram

/-! ### Part 1: Section 2, Proposition 1 — Forward Direction (`main.tex:179–181`) -/

/-- In a semistandard Young tableau `T` on `μ`, column strictness forces `i ≤ T i j` for every
cell `(i, j) ∈ μ` (in 0-indexed notation, entry `a` occurs in at most row `a`). -/
theorem ssyt_row_le_entry {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {i j : ℕ} (h : (i, j) ∈ μ) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hprev : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl h
    have hlt : T i j < T (i + 1) j := T.col_strict (Nat.lt_succ_self i) h
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) hlt)

/-- For any semistandard Young tableau `T` of shape `μ` and any `k : ℕ`, the total number of
entries strictly less than `k` is at most the number of cells in the first `k` rows of `μ`. -/
theorem sum_content_le_sum_rowLen_of_ssyt {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (k : ℕ) :
    ∑ i ∈ Finset.range k, SemistandardYoungTableau.content T i ≤
      ∑ i ∈ Finset.range k, μ.rowLen i := by
  rw [SemistandardYoungTableau.sum_content_eq_card_filter,
    YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  refine Finset.card_le_card fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, lt_of_le_of_lt (ssyt_row_le_entry T hc.1) hc.2⟩

/-- **Forward direction of Proposition 1 (`main.tex:179–181`)**: if $K_{\mu \xi} \neq 0$, then
the partial row sums of $\xi$ are bounded above by those of $\mu$. -/
theorem kostka_ne_zero_implies_partial_sums {n : ℕ} {μ ξ : n.Partition}
    (h : kostkaNumber μ ξ ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range k, (ofPartition ξ).rowLen i ≤
      ∑ i ∈ Finset.range k, (ofPartition μ).rowLen i := by
  obtain ⟨T, hT⟩ := kostkaNumber_ne_zero_iff.mp h
  have hsum := sum_content_le_sum_rowLen_of_ssyt T k
  simpa only [hT] using hsum

/-! ### Part 1: Greedy Threshold-Row Reduction (`main.tex:183–201`) -/

/-- The unique threshold row index `r` such that `μ.rowLen (r + 1) < val ≤ μ.rowLen r` when
`0 < val ≤ μ.rowLen 0`, computed as the number of rows of `μ` of length at least `val` minus one
(`main.tex:185`). -/
def greedyThresholdRow (μ : YoungDiagram) (val : ℕ) : ℕ :=
  ((Finset.range (μ.colLen 0)).filter fun i => val ≤ μ.rowLen i).card - 1

/-- Unfolding lemma for `greedyThresholdRow`. -/
theorem greedyThresholdRow_def (μ : YoungDiagram) (val : ℕ) :
    greedyThresholdRow μ val =
      ((Finset.range (μ.colLen 0)).filter fun i => val ≤ μ.rowLen i).card - 1 := by
  rfl

private theorem filter_rowLen_ge_eq_range {μ : YoungDiagram} {val : ℕ} :
    ∃ c ≤ μ.colLen 0,
      ((Finset.range (μ.colLen 0)).filter fun i => val ≤ μ.rowLen i) = Finset.range c := by
  classical
  let S := (Finset.range (μ.colLen 0)).filter fun i => val ≤ μ.rowLen i
  refine ⟨S.card, (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (Finset.card_range _), ?_⟩
  have hdown : ∀ a b, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.1, le_trans hb.2 (μ.rowLen_anti _ _ (le_of_lt hab))⟩
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    rw [Finset.mem_range]
    have hlt : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
      · exact hdown y x hlt hx
      · exact hx
    have hcard := Finset.card_le_card hlt
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

/-- When `0 < val ≤ μ.rowLen 0`, `greedyThresholdRow μ val` is strictly less than `μ.colLen 0`
and satisfies the characterizing inequalities `μ.rowLen (r + 1) < val ≤ μ.rowLen r`. -/
theorem greedyThresholdRow_spec {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) :
    greedyThresholdRow μ val < μ.colLen 0 ∧
      μ.rowLen (greedyThresholdRow μ val + 1) < val ∧
      val ≤ μ.rowLen (greedyThresholdRow μ val) := by
  obtain ⟨c, hc_le, hc_eq⟩ := filter_rowLen_ge_eq_range (μ := μ) (val := val)
  have h0_col : 0 < μ.colLen 0 := by
    have h00 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hpos hle)
    exact YoungDiagram.lt_colLen_zero_of_mem h00
  have h0_mem : 0 ∈ Finset.range c := by
    rw [← hc_eq, Finset.mem_filter, Finset.mem_range]
    exact ⟨h0_col, hle⟩
  have hc_pos : 0 < c := Finset.mem_range.mp h0_mem
  have hr_eq : greedyThresholdRow μ val = c - 1 := by
    rw [greedyThresholdRow_def, hc_eq, Finset.card_range]
  rw [hr_eq]
  refine ⟨by omega, ?_, ?_⟩
  · have hsucc : c - 1 + 1 = c := by omega
    rw [hsucc]
    by_cases hlt : c < μ.colLen 0
    · by_contra hge
      have hge' : val ≤ μ.rowLen c := Nat.le_of_not_lt hge
      have hcmem : c ∈ Finset.range c := by
        rw [← hc_eq, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, hge'⟩
      exact (Finset.mem_range.mp hcmem).false
    · have heq : μ.rowLen c = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_of_not_lt hlt)
      omega
  · have hrmem : c - 1 ∈ (Finset.range (μ.colLen 0)).filter fun i => val ≤ μ.rowLen i := by
      rw [hc_eq, Finset.mem_range]
      omega
    exact (Finset.mem_filter.mp hrmem).2

/-- Uniqueness of `greedyThresholdRow μ val`: any row index `r` with
`μ.rowLen (r + 1) < val ≤ μ.rowLen r` equals `greedyThresholdRow μ val`. -/
theorem eq_greedyThresholdRow {μ : YoungDiagram} {val r : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0)
    (hnext : μ.rowLen (r + 1) < val) (hcur : val ≤ μ.rowLen r) :
    r = greedyThresholdRow μ val := by
  obtain ⟨_, hnext0, hcur0⟩ := greedyThresholdRow_spec hpos hle
  set r₀ := greedyThresholdRow μ val
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : μ.rowLen r₀ ≤ μ.rowLen (r + 1) := μ.rowLen_anti _ _ (Nat.succ_le_of_lt hlt)
    omega
  · have h1 : μ.rowLen r ≤ μ.rowLen (r₀ + 1) := μ.rowLen_anti _ _ (Nat.succ_le_of_lt hgt)
    omega

/-- The row lengths of the reduced diagram $\mu'$ obtained by greedily removing `val` boxes
from the bottom of `μ` upward to the threshold row `r = greedyThresholdRow μ val`
(`main.tex:195`). -/
def greedyReducedRowLen (μ : YoungDiagram) (val : ℕ) (i : ℕ) : ℕ :=
  let r := greedyThresholdRow μ val
  if i < r then μ.rowLen i
  else if i = r then μ.rowLen r + μ.rowLen (r + 1) - val
  else μ.rowLen (i + 1)

/-- Unfolding lemma for `greedyReducedRowLen`. -/
theorem greedyReducedRowLen_def (μ : YoungDiagram) (val : ℕ) :
    greedyReducedRowLen μ val = fun i =>
      let r := greedyThresholdRow μ val
      if i < r then μ.rowLen i
      else if i = r then μ.rowLen r + μ.rowLen (r + 1) - val
      else μ.rowLen (i + 1) := by
  rfl

/-- Evaluation of `greedyReducedRowLen` at row `i`. -/
@[simp, grind =]
theorem greedyReducedRowLen_apply (μ : YoungDiagram) (val i : ℕ) :
    greedyReducedRowLen μ val i =
      if i < greedyThresholdRow μ val then μ.rowLen i
      else if i = greedyThresholdRow μ val then
        μ.rowLen (greedyThresholdRow μ val) + μ.rowLen (greedyThresholdRow μ val + 1) - val
      else μ.rowLen (i + 1) := by
  rfl

/-- When `0 < val ≤ μ.rowLen 0`, the reduced row lengths `greedyReducedRowLen μ val` are
weakly decreasing. -/
theorem antitone_greedyReducedRowLen {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) :
    Antitone (greedyReducedRowLen μ val) := by
  obtain ⟨_, hnext, hcur⟩ := greedyThresholdRow_spec hpos hle
  refine antitone_nat_of_succ_le fun i => ?_
  by_cases h1 : i + 1 < greedyThresholdRow μ val
  · have hi : i < greedyThresholdRow μ val := by omega
    simp only [greedyReducedRowLen_apply, h1, hi, ↓reduceIte]
    exact μ.rowLen_anti _ _ (Nat.le_succ i)
  · by_cases h2 : i + 1 = greedyThresholdRow μ val
    · have hi : i < greedyThresholdRow μ val := by omega
      simp only [greedyReducedRowLen_apply, h2, hi, lt_irrefl, ↓reduceIte]
      have hri : μ.rowLen (greedyThresholdRow μ val) ≤ μ.rowLen i :=
        μ.rowLen_anti _ _ (by omega)
      omega
    · by_cases h3 : i = greedyThresholdRow μ val
      · have hnot1 : ¬ greedyThresholdRow μ val + 1 < greedyThresholdRow μ val := by omega
        have hnot2 : greedyThresholdRow μ val + 1 ≠ greedyThresholdRow μ val := by omega
        simp only [greedyReducedRowLen_apply, h3, hnot1, hnot2, lt_irrefl, ↓reduceIte]
        have h12 : μ.rowLen (greedyThresholdRow μ val + 1 + 1) ≤
            μ.rowLen (greedyThresholdRow μ val + 1) :=
          μ.rowLen_anti _ _ (Nat.le_succ _)
        omega
      · have hnot : ¬ i < greedyThresholdRow μ val := by omega
        simp only [greedyReducedRowLen_apply, h1, h2, hnot, h3, ↓reduceIte]
        exact μ.rowLen_anti _ _ (Nat.le_succ (i + 1))

private theorem antitone_greedyReducedRowLen_fin {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) :
    Antitone (fun i : Fin (μ.colLen 0) => greedyReducedRowLen μ val i) :=
  fun _ _ hij => antitone_greedyReducedRowLen hpos hle hij

/-- The Young diagram $\mu'$ remaining after greedily placing `val` copies of the largest entry
along a horizontal strip from the bottom of `μ` up to `greedyThresholdRow μ val`
(`main.tex:185–195`). Defaults to `⊥` outside `0 < val ≤ μ.rowLen 0`. -/
def greedyReducedDiagram (μ : YoungDiagram) (val : ℕ) : YoungDiagram :=
  if h : 0 < val ∧ val ≤ μ.rowLen 0 then
    YoungDiagram.ofRowLensFin
      (fun i : Fin (μ.colLen 0) => greedyReducedRowLen μ val i)
      (antitone_greedyReducedRowLen_fin h.1 h.2)
  else
    ⊥

/-- Row lengths of `greedyReducedDiagram μ val` when `0 < val ≤ μ.rowLen 0`. -/
@[simp]
theorem rowLen_greedyReducedDiagram {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) (i : ℕ) :
    (greedyReducedDiagram μ val).rowLen i = greedyReducedRowLen μ val i := by
  rw [greedyReducedDiagram]
  split_ifs with hcond
  · by_cases hi : i < μ.colLen 0
    · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · have hi_ge : μ.colLen 0 ≤ i := Nat.le_of_not_lt hi
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi_ge]
      obtain ⟨hr_lt, _, _⟩ := greedyThresholdRow_spec hpos hle
      have hnot1 : ¬ i < greedyThresholdRow μ val := by omega
      have hnot2 : i ≠ greedyThresholdRow μ val := by omega
      simp only [greedyReducedRowLen_apply, hnot1, hnot2, ↓reduceIte]
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)).symm
  · exact absurd ⟨hpos, hle⟩ hcond

/-- `greedyReducedDiagram μ val` has at most `μ.colLen 0` rows. -/
theorem colLen_zero_greedyReducedDiagram_le (μ : YoungDiagram) (val : ℕ) :
    (greedyReducedDiagram μ val).colLen 0 ≤ μ.colLen 0 := by
  rw [greedyReducedDiagram]
  split_ifs with h
  · exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  · simp

/-- `greedyReducedDiagram μ val` is a subdiagram of `μ`. -/
theorem greedyReducedDiagram_le {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) :
    greedyReducedDiagram μ val ≤ μ := by
  obtain ⟨_, hnext, _⟩ := greedyThresholdRow_spec hpos hle
  refine YoungDiagram.le_of_forall_rowLen_le fun i => ?_
  rw [rowLen_greedyReducedDiagram hpos hle, greedyReducedRowLen_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [h2]; omega
  · exact μ.rowLen_anti _ _ (Nat.le_succ i)

/-- **Horizontal strip property**: `μ` is interlaced by `greedyReducedDiagram μ val`, i.e.
`μ.rowLen (i + 1) ≤ (greedyReducedDiagram μ val).rowLen i ≤ μ.rowLen i` for every `i`, so no
two removed cells lie in the same column (`main.tex:185–195`). -/
theorem greedyReducedDiagram_interlacedBy {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) :
    μ.InterlacedBy (greedyReducedDiagram μ val) := by
  obtain ⟨_, hnext, hcur⟩ := greedyThresholdRow_spec hpos hle
  rw [YoungDiagram.interlacedBy_iff]
  intro i
  rw [rowLen_greedyReducedDiagram hpos hle, greedyReducedRowLen_apply]
  split_ifs with h1 h2
  · exact ⟨μ.rowLen_anti _ _ (Nat.le_succ i), le_rfl⟩
  · rw [h2]; constructor <;> omega
  · exact ⟨le_rfl, μ.rowLen_anti _ _ (Nat.le_succ i)⟩

/-- Partial row sums of `greedyReducedDiagram μ val` up to `s ≤ greedyThresholdRow μ val` agree
with those of `μ`. -/
theorem sum_range_greedyReducedDiagram_of_le {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) {s : ℕ}
    (hs : s ≤ greedyThresholdRow μ val) :
    ∑ i ∈ Finset.range s, (greedyReducedDiagram μ val).rowLen i =
      ∑ i ∈ Finset.range s, μ.rowLen i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i < greedyThresholdRow μ val := lt_of_lt_of_le (Finset.mem_range.mp hi) hs
  simp only [rowLen_greedyReducedDiagram hpos hle, greedyReducedRowLen_apply, hir, ↓reduceIte]

/-- Partial row sums of `greedyReducedDiagram μ val` beyond `greedyThresholdRow μ val` satisfy
`(∑ i ∈ range s, μ'.rowLen i) + val = ∑ i ∈ range (s + 1), μ.rowLen i` (`main.tex:199`). -/
theorem sum_range_greedyReducedDiagram_add_val {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) {s : ℕ}
    (hs : greedyThresholdRow μ val < s) :
    (∑ i ∈ Finset.range s, (greedyReducedDiagram μ val).rowLen i) + val =
      ∑ i ∈ Finset.range (s + 1), μ.rowLen i := by
  obtain ⟨_, _, hcur⟩ := greedyThresholdRow_spec hpos hle
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hgt | heq
    · have hih := ih hgt
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := s + 1)]
      have hnot1 : ¬ s < greedyThresholdRow μ val := by omega
      have hnot2 : s ≠ greedyThresholdRow μ val := by omega
      have hlast : (greedyReducedDiagram μ val).rowLen s = μ.rowLen (s + 1) := by
        simp only [rowLen_greedyReducedDiagram hpos hle, greedyReducedRowLen_apply,
          hnot1, hnot2, ↓reduceIte]
      rw [hlast]
      omega
    · rw [← heq, Finset.sum_range_succ,
        sum_range_greedyReducedDiagram_of_le hpos hle le_rfl,
        rowLen_greedyReducedDiagram hpos hle, greedyReducedRowLen_apply,
        Finset.sum_range_succ (n := greedyThresholdRow μ val + 1),
        Finset.sum_range_succ (n := greedyThresholdRow μ val)]
      simp only [lt_irrefl, ↓reduceIte]
      omega

/-- The greedy reduction removes exactly `val` boxes from `μ`. -/
theorem greedyReducedDiagram_card {μ : YoungDiagram} {val : ℕ}
    (hpos : 0 < val) (hle : val ≤ μ.rowLen 0) :
    (greedyReducedDiagram μ val).card + val = μ.card := by
  obtain ⟨hr_lt, _, _⟩ := greedyThresholdRow_spec hpos hle
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_zero_greedyReducedDiagram_le μ val),
    sum_range_greedyReducedDiagram_add_val hpos hle hr_lt,
    ← YoungDiagram.card_eq_sum_range_rowLen μ (Nat.le_succ _)]

private theorem antitone_dropLastRow_fin (ξ : YoungDiagram) :
    Antitone (fun i : Fin (ξ.colLen 0 - 1) => ξ.rowLen i) :=
  fun _ _ h => ξ.rowLen_anti _ _ h

/-- Drop the bottom (last nonempty) row of a Young diagram `ξ`, leaving rows `0 .. ξ.colLen 0 - 2`
(`main.tex:195`). -/
def dropLastRow (ξ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (ξ.colLen 0 - 1) => ξ.rowLen i)
    (antitone_dropLastRow_fin ξ)

/-- Row lengths of `dropLastRow ξ`. -/
@[simp]
theorem rowLen_dropLastRow (ξ : YoungDiagram) (i : ℕ) :
    (dropLastRow ξ).rowLen i = if i < ξ.colLen 0 - 1 then ξ.rowLen i else 0 := by
  rw [dropLastRow]
  split_ifs with hi
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)

/-- `dropLastRow ξ` has at most `ξ.colLen 0 - 1` rows. -/
theorem colLen_zero_dropLastRow_le (ξ : YoungDiagram) :
    (dropLastRow ξ).colLen 0 ≤ ξ.colLen 0 - 1 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Dropping the last row of a nonempty diagram `ξ` reduces its cardinality by
`ξ.rowLen (ξ.colLen 0 - 1)`. -/
theorem card_dropLastRow_add_last {ξ : YoungDiagram} (hξ : 0 < ξ.colLen 0) :
    (dropLastRow ξ).card + ξ.rowLen (ξ.colLen 0 - 1) = ξ.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_zero_dropLastRow_le ξ),
    YoungDiagram.card_eq_sum_range_rowLen ξ le_rfl]
  have hsum : ∑ i ∈ Finset.range (ξ.colLen 0 - 1), (dropLastRow ξ).rowLen i =
      ∑ i ∈ Finset.range (ξ.colLen 0 - 1), ξ.rowLen i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [rowLen_dropLastRow, Finset.mem_range.mp hi, ↓reduceIte]
  rw [hsum]
  have hk : ξ.colLen 0 - 1 + 1 = ξ.colLen 0 := by omega
  conv_rhs => rw [← hk, Finset.sum_range_succ]

/-- **Dominance preservation under greedy reduction (`main.tex:195–199`)**: if `μ` and `ξ` have
the same size, `μ.Dominates ξ`, and `ξ` has `k = ξ.colLen 0 ≥ 1` rows with bottom row length
`val = ξ.rowLen (k - 1)`, then `greedyReducedDiagram μ val` and `dropLastRow ξ` have the same
size and `greedyReducedDiagram μ val` dominates `dropLastRow ξ`. -/
theorem greedyReducedDiagram_dominates {μ ξ : YoungDiagram}
    (hcard : μ.card = ξ.card) (hdom : μ.Dominates ξ) (hξ : 0 < ξ.colLen 0) :
    let val := ξ.rowLen (ξ.colLen 0 - 1)
    (greedyReducedDiagram μ val).card = (dropLastRow ξ).card ∧
      (greedyReducedDiagram μ val).Dominates (dropLastRow ξ) := by
  intro val
  have hval_pos : 0 < val := by
    have hmem : (ξ.colLen 0 - 1, 0) ∈ ξ := by
      rw [YoungDiagram.mem_iff_lt_colLen]
      omega
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hval_le : val ≤ μ.rowLen 0 := by
    have h1 : val ≤ ξ.rowLen 0 := ξ.rowLen_anti _ _ (Nat.zero_le _)
    have hdom1 := YoungDiagram.dominates_iff.mp hdom 1
    simp only [Finset.sum_range_one] at hdom1
    exact le_trans h1 hdom1
  have hcard' : (greedyReducedDiagram μ val).card = (dropLastRow ξ).card := by
    have h1 := greedyReducedDiagram_card hval_pos hval_le
    have h2 := card_dropLastRow_add_last hξ
    omega
  refine ⟨hcard', YoungDiagram.dominates_iff.mpr fun s => ?_⟩
  by_cases hs : s ≤ greedyThresholdRow μ val
  · rw [sum_range_greedyReducedDiagram_of_le hval_pos hval_le hs]
    refine le_trans ?_ (YoungDiagram.dominates_iff.mp hdom s)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rowLen_dropLastRow]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  · have hgt : greedyThresholdRow μ val < s := Nat.lt_of_not_le hs
    have hrhs := sum_range_greedyReducedDiagram_add_val hval_pos hval_le hgt
    have hdom_s1 := YoungDiagram.dominates_iff.mp hdom (s + 1)
    suffices hstep : (∑ i ∈ Finset.range s, (dropLastRow ξ).rowLen i) + val ≤
        ∑ i ∈ Finset.range (s + 1), ξ.rowLen i by
      omega
    by_cases hsk : s < ξ.colLen 0
    · have hsum_eq : ∑ i ∈ Finset.range s, (dropLastRow ξ).rowLen i =
          ∑ i ∈ Finset.range s, ξ.rowLen i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < ξ.colLen 0 - 1 := by
          have := Finset.mem_range.mp hi; omega
        simp only [rowLen_dropLastRow, hi', ↓reduceIte]
      rw [hsum_eq, Finset.sum_range_succ]
      have hle_last : val ≤ ξ.rowLen s := ξ.rowLen_anti _ _ (by omega)
      omega
    · have hs_ge : ξ.colLen 0 ≤ s := Nat.le_of_not_lt hsk
      have h1 : ∑ i ∈ Finset.range s, (dropLastRow ξ).rowLen i = (dropLastRow ξ).card :=
        (YoungDiagram.card_eq_sum_range_rowLen _
          (le_trans (colLen_zero_dropLastRow_le ξ) (by omega))).symm
      have h2 : ∑ i ∈ Finset.range (s + 1), ξ.rowLen i = ξ.card :=
        (YoungDiagram.card_eq_sum_range_rowLen ξ (by omega)).symm
      rw [h1, h2, card_dropLastRow_add_last hξ]

/-! ### Part 1: Greedy Inductive Construction & Proposition 1 (`main.tex:172–202`) -/

private theorem boundedSSYT_extend_content {k : ℕ} {μ μ' : YoungDiagram}
    (hinter : μ.InterlacedBy μ') (T' : BoundedSSYT k μ') (i : ℕ) :
    SemistandardYoungTableau.content (BoundedSSYT.extend hinter T').1 i =
      if i < k then SemistandardYoungTableau.content T'.1 i
      else if i = k then μ.card - μ'.card
      else 0 := by
  classical
  split_ifs with hlt heq
  · have hres := BoundedSSYT.content_restrict (BoundedSSYT.extend hinter T')
      (BoundedSSYT.restrictShape_extend hinter T') hlt
    have hfib : BoundedSSYT.restrict (BoundedSSYT.extend hinter T') μ'
        (BoundedSSYT.restrictShape_extend hinter T') = T' := by
      have h := (BoundedSSYT.fiberEquiv hinter).apply_symm_apply T'
      rw [BoundedSSYT.fiberEquiv_symm_apply, BoundedSSYT.fiberEquiv_apply] at h
      exact h
    rw [← hres, hfib]
  · rw [heq, SemistandardYoungTableau.content_apply]
    have hfilt : (μ.cells.filter fun c => (BoundedSSYT.extend hinter T').1 c.1 c.2 = k) =
        μ.cells \ μ'.cells := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]
      constructor
      · rintro ⟨hcμ, hval⟩
        refine ⟨hcμ, fun hcμ' => ?_⟩
        simp only [BoundedSSYT.extend_apply, hcμ', ↓reduceIte] at hval
        exact ne_of_lt (T'.entry_lt hcμ') hval
      · rintro ⟨hcμ, hnotμ'⟩
        refine ⟨hcμ, ?_⟩
        simp only [BoundedSSYT.extend_apply, hnotμ', hcμ, ↓reduceIte]
    rw [hfilt, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinter.le)]
  · exact BoundedSSYT.content_eq_zero (BoundedSSYT.extend hinter T') (by omega)

/-- Bounded version of the paper's greedy inductive construction (`main.tex:183–201`):
for any `k` with `ξ.colLen 0 ≤ k`, `μ.card = ξ.card`, and `μ.Dominates ξ`, there exists a
`k`-bounded semistandard Young tableau on `μ` of content `ξ.rowLen`. -/
theorem exists_boundedSSYT_of_dominates_greedy :
    ∀ (k : ℕ) (μ ξ : YoungDiagram),
      ξ.colLen 0 ≤ k → μ.card = ξ.card → μ.Dominates ξ →
      ∃ T : BoundedSSYT k μ, ⇑(SemistandardYoungTableau.content T.1) = ξ.rowLen
  | 0, μ, ξ, hcol, hcard, _ => by
    have hξ : ξ = ⊥ := by
      apply YoungDiagram.rowLen_injective
      funext i
      rw [YoungDiagram.rowLen_bot]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    subst hξ
    have hμ : μ = ⊥ := by
      have h0 : μ.cells.card = 0 := by simpa [YoungDiagram.card] using hcard
      have hempty : μ.cells = ∅ := Finset.card_eq_zero.mp h0
      ext c
      simp [hempty]
    subst hμ
    refine ⟨default, ?_⟩
    funext i
    rw [SemistandardYoungTableau.content_apply, YoungDiagram.rowLen_bot]
    simp
  | k + 1, μ, ξ, hcol, hcard, hdom => by
    by_cases hlt : ξ.colLen 0 ≤ k
    · obtain ⟨T, hT⟩ := exists_boundedSSYT_of_dominates_greedy k μ ξ hlt hcard hdom
      refine ⟨⟨T.1, fun i j hij => Nat.lt_succ_of_lt (T.entry_lt hij)⟩, hT⟩
    · have hk : ξ.colLen 0 = k + 1 := by omega
      have hξ_pos : 0 < ξ.colLen 0 := by omega
      set val := ξ.rowLen (ξ.colLen 0 - 1)
      have hval_pos : 0 < val := by
        have hmem : (ξ.colLen 0 - 1, 0) ∈ ξ := by
          rw [YoungDiagram.mem_iff_lt_colLen]; omega
        exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have hval_le : val ≤ μ.rowLen 0 := by
        have h1 : val ≤ ξ.rowLen 0 := ξ.rowLen_anti _ _ (Nat.zero_le _)
        have hdom1 := YoungDiagram.dominates_iff.mp hdom 1
        simp only [Finset.sum_range_one] at hdom1
        exact le_trans h1 hdom1
      obtain ⟨hcard', hdom'⟩ := greedyReducedDiagram_dominates hcard hdom hξ_pos
      have hcol' : (dropLastRow ξ).colLen 0 ≤ k :=
        le_trans (colLen_zero_dropLastRow_le ξ) (by omega)
      obtain ⟨T', hT'⟩ := exists_boundedSSYT_of_dominates_greedy k
        (greedyReducedDiagram μ val) (dropLastRow ξ) hcol' hcard' hdom'
      have hinter := greedyReducedDiagram_interlacedBy hval_pos hval_le
      refine ⟨BoundedSSYT.extend hinter T', ?_⟩
      funext i
      rw [boundedSSYT_extend_content hinter T' i]
      split_ifs with hi1 hi2
      · have hilt : i < ξ.colLen 0 - 1 := by omega
        simp only [congrFun hT' i, rowLen_dropLastRow, hilt, ↓reduceIte]
      · rw [hi2]
        have hcard_red := greedyReducedDiagram_card hval_pos hval_le
        have hval_k : val = ξ.rowLen k := by simp [val, hk]
        omega
      · exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)).symm

/-- **Converse of Proposition 1 via greedy reduction (`main.tex:183–201`)**: if `μ.card = ξ.card`
and `μ.Dominates ξ`, there exists a semistandard Young tableau on `μ` of content `ξ.rowLen`. -/
theorem exists_ssyt_of_dominates_greedy {μ ξ : YoungDiagram}
    (hcard : μ.card = ξ.card) (hdom : μ.Dominates ξ) :
    ∃ T : SemistandardYoungTableau μ, ⇑(SemistandardYoungTableau.content T) = ξ.rowLen := by
  obtain ⟨T, hT⟩ := exists_boundedSSYT_of_dominates_greedy (ξ.colLen 0) μ ξ le_rfl hcard hdom
  exact ⟨T.1, hT⟩

/-- **Section 2, Proposition 1 (`main.tex:172–174`)**: for partitions $\mu, \xi \vdash n$,
$K_{\mu \xi} \neq 0$ if and only if $\sum_{i < k} \xi_i \le \sum_{i < k} \mu_i$ for all $k$. -/
theorem proposition1_kostka_ne_zero_iff {n : ℕ} (μ ξ : n.Partition) :
    kostkaNumber μ ξ ≠ 0 ↔
      ∀ k : ℕ, ∑ i ∈ Finset.range k, (ofPartition ξ).rowLen i ≤
        ∑ i ∈ Finset.range k, (ofPartition μ).rowLen i := by
  constructor
  · exact kostka_ne_zero_implies_partial_sums
  · intro h
    rw [kostkaNumber_ne_zero_iff]
    exact exists_ssyt_of_dominates_greedy (by simp) (YoungDiagram.dominates_iff.mpr h)

/-- Equivalence of Proposition 1 with the dominance order $\xi \trianglelefteq \mu$
(`main.tex:176`). -/
theorem proposition1_iff_dominates {n : ℕ} (μ ξ : n.Partition) :
    kostkaNumber μ ξ ≠ 0 ↔ μ.Dominates ξ := by
  rw [proposition1_kostka_ne_zero_iff, ← YoungDiagram.dominates_iff,
    YoungDiagram.dominates_ofPartition_iff]

/-! ### Part 1: Worked Example from `main.tex:185–195` -/

/-- The Young diagram $\mu = (14, 11, 6, 5, 3)$ from the worked example in `main.tex:185`. -/
def muEx14 : YoungDiagram :=
  YoungDiagram.ofRowLens [14, 11, 6, 5, 3] (by decide)

/-- The Young diagram $\xi = (9, 8, 8, 7, 7)$ from the worked example in `main.tex:185`. -/
def xiEx9 : YoungDiagram :=
  YoungDiagram.ofRowLens [9, 8, 8, 7, 7] (by decide)

/-- Row lengths of `muEx14`. -/
theorem rowLens_muEx14 : muEx14.rowLens = [14, 11, 6, 5, 3] := by
  rw [muEx14, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]

/-- Row lengths of `xiEx9`. -/
theorem rowLens_xiEx9 : xiEx9.rowLens = [9, 8, 8, 7, 7] := by
  rw [xiEx9, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]

private theorem rowLen_muEx14 (i : ℕ) :
    muEx14.rowLen i = [14, 11, 6, 5, 3].getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, rowLens_muEx14]

private theorem rowLen_xiEx9 (i : ℕ) :
    xiEx9.rowLen i = [9, 8, 8, 7, 7].getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, rowLens_xiEx9]

/-- Cardinality of `muEx14` is `39`. -/
theorem muEx14_card : muEx14.card = 39 := by
  have hcol : muEx14.colLen 0 ≤ 5 := by
    have h5 : muEx14.rowLen 5 = 0 := by rw [rowLen_muEx14]; decide
    by_contra hgt
    have hmem : (5, 0) ∈ muEx14 := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hpos : 0 < muEx14.rowLen 5 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega
  rw [YoungDiagram.card_eq_sum_range_rowLen muEx14 hcol]
  simp only [rowLen_muEx14]
  decide

/-- Cardinality of `xiEx9` is `39`. -/
theorem xiEx9_card : xiEx9.card = 39 := by
  have hcol : xiEx9.colLen 0 ≤ 5 := by
    have h5 : xiEx9.rowLen 5 = 0 := by rw [rowLen_xiEx9]; decide
    by_contra hgt
    have hmem : (5, 0) ∈ xiEx9 := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hpos : 0 < xiEx9.rowLen 5 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega
  rw [YoungDiagram.card_eq_sum_range_rowLen xiEx9 hcol]
  simp only [rowLen_xiEx9]
  decide

/-- Dominance $\xi = (9, 8, 8, 7, 7) \trianglelefteq (14, 11, 6, 5, 3) = \mu$ (`main.tex:185`). -/
theorem muEx14_dominates_xiEx9 : muEx14.Dominates xiEx9 := by
  rw [YoungDiagram.dominates_iff]
  intro k
  have hbound : ∀ m, (∑ i ∈ Finset.range m, xiEx9.rowLen i) =
      ∑ i ∈ Finset.range m, [9, 8, 8, 7, 7].getD i 0 := fun m =>
    Finset.sum_congr rfl fun i _ => rowLen_xiEx9 i
  have hbound' : ∀ m, (∑ i ∈ Finset.range m, muEx14.rowLen i) =
      ∑ i ∈ Finset.range m, [14, 11, 6, 5, 3].getD i 0 := fun m =>
    Finset.sum_congr rfl fun i _ => rowLen_muEx14 i
  rw [hbound, hbound']
  by_cases hk : k ≤ 5
  · interval_cases k <;> decide
  · have hge : 5 ≤ k := by omega
    have hsplit : ∀ (L : List ℕ), L.length = 5 →
        ∑ i ∈ Finset.range k, L.getD i 0 = ∑ i ∈ Finset.range 5, L.getD i 0 := by
      intro L hL
      rw [← Finset.sum_range_add_sum_Ico _ hge]
      have hzero : ∑ i ∈ Finset.Ico 5 k, L.getD i 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi5 : 5 ≤ i := (Finset.mem_Ico.mp hi).1
        simp [List.getD, List.getElem?_eq_none (by omega : L.length ≤ i)]
      rw [hzero, add_zero]
    rw [hsplit [9, 8, 8, 7, 7] rfl, hsplit [14, 11, 6, 5, 3] rfl]
    decide

/-- For `muEx14 = (14, 11, 6, 5, 3)` and `val = 7`, the 0-indexed threshold row is `1`
(2nd row, since `6 < 7 ≤ 11`, `main.tex:185`). -/
theorem greedyThresholdRow_muEx14_seven : greedyThresholdRow muEx14 7 = 1 := by
  symm
  refine eq_greedyThresholdRow (by decide) ?_ ?_ ?_
  · rw [rowLen_muEx14]; decide
  · rw [rowLen_muEx14]; decide
  · rw [rowLen_muEx14]; decide

/-- Removing seven `5`s from `muEx14 = (14, 11, 6, 5, 3)` by the greedy rule yields
`(14, 10, 5, 3)` (`main.tex:195`). -/
theorem rowLens_greedyReducedDiagram_muEx14_seven :
    (greedyReducedDiagram muEx14 7).rowLens = [14, 10, 5, 3] := by
  have hle : 7 ≤ muEx14.rowLen 0 := by rw [rowLen_muEx14]; decide
  let target : YoungDiagram := YoungDiagram.ofRowLens [14, 10, 5, 3] (by decide)
  have htarget_lens : target.rowLens = [14, 10, 5, 3] :=
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  have htarget_row : ∀ i, target.rowLen i = [14, 10, 5, 3].getD i 0 := fun i => by
    rw [← YoungDiagram.getD_rowLens, htarget_lens]
  have hdiag : greedyReducedDiagram muEx14 7 = target := by
    apply YoungDiagram.rowLen_injective
    funext i
    rw [rowLen_greedyReducedDiagram (by decide) hle, greedyReducedRowLen_apply,
      greedyThresholdRow_muEx14_seven, htarget_row]
    match i with
    | 0 => simp [rowLen_muEx14, List.getD]
    | 1 => simp [rowLen_muEx14, List.getD]
    | 2 => simp [rowLen_muEx14, List.getD]
    | 3 => simp [rowLen_muEx14, List.getD]
    | i + 4 =>
      have hnot1 : ¬ i + 4 < 1 := by omega
      have hnot2 : i + 4 ≠ 1 := by omega
      simp only [hnot1, hnot2, ↓reduceIte, rowLen_muEx14]
      simp [List.getD]
  rw [hdiag, htarget_lens]

/-! ### Part 2: Section 1 — King–Tollu–Toumazet Identity (`main.tex:90–97`) -/

/-- The outer row length $\tau_i = \sum_{j \ge i} \mu_j$ in the King–Tollu–Toumazet
construction (`main.tex:93`). -/
def kttOuterRowLen {m : ℕ} (μ : m.Partition) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico i ((ofPartition μ).colLen 0), (ofPartition μ).rowLen j

/-- Unfolding lemma for `kttOuterRowLen`. -/
theorem kttOuterRowLen_def {m : ℕ} (μ : m.Partition) :
    kttOuterRowLen μ = fun i =>
      ∑ j ∈ Finset.Ico i ((ofPartition μ).colLen 0), (ofPartition μ).rowLen j := by
  rfl

/-- Evaluation of `kttOuterRowLen`. -/
@[simp, grind =]
theorem kttOuterRowLen_apply {m : ℕ} (μ : m.Partition) (i : ℕ) :
    kttOuterRowLen μ i =
      ∑ j ∈ Finset.Ico i ((ofPartition μ).colLen 0), (ofPartition μ).rowLen j := by
  rfl

/-- The inner row length $\sigma_i = \sum_{j \ge i + 1} \mu_j$ in the King–Tollu–Toumazet
construction (`main.tex:94`). -/
def kttInnerRowLen {m : ℕ} (μ : m.Partition) (i : ℕ) : ℕ :=
  kttOuterRowLen μ (i + 1)

/-- Unfolding lemma for `kttInnerRowLen`. -/
theorem kttInnerRowLen_def {m : ℕ} (μ : m.Partition) :
    kttInnerRowLen μ = fun i => kttOuterRowLen μ (i + 1) := by
  rfl

/-- Evaluation of `kttInnerRowLen` as a tail sum $\sigma_i = \sum_{j \ge i + 1} \mu_j$
(`main.tex:94`). -/
@[simp, grind =]
theorem kttInnerRowLen_apply {m : ℕ} (μ : m.Partition) (i : ℕ) :
    kttInnerRowLen μ i =
      ∑ j ∈ Finset.Ico (i + 1) ((ofPartition μ).colLen 0), (ofPartition μ).rowLen j := by
  rfl

/-- Fundamental recurrence $\tau_i = \mu_i + \sigma_i$ relating the outer and inner KTT row
lengths (`main.tex:92–95`). -/
theorem kttOuterRowLen_eq_add_kttInnerRowLen {m : ℕ} (μ : m.Partition) (i : ℕ) :
    kttOuterRowLen μ i = (ofPartition μ).rowLen i + kttInnerRowLen μ i := by
  rw [kttOuterRowLen_apply, kttInnerRowLen_apply]
  by_cases hi : i < (ofPartition μ).colLen 0
  · exact Finset.sum_eq_sum_Ico_succ_bot hi (fun j => (ofPartition μ).rowLen j)
  · have hi_ge : (ofPartition μ).colLen 0 ≤ i := Nat.le_of_not_lt hi
    rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_le hi_ge]
    simp

/-- `kttOuterRowLen μ` is weakly decreasing. -/
theorem antitone_kttOuterRowLen {m : ℕ} (μ : m.Partition) :
    Antitone (kttOuterRowLen μ) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hij)

/-- `kttInnerRowLen μ` is weakly decreasing. -/
theorem antitone_kttInnerRowLen {m : ℕ} (μ : m.Partition) :
    Antitone (kttInnerRowLen μ) := by
  intro i j hij
  exact antitone_kttOuterRowLen μ (Nat.add_le_add_right hij 1)

/-- `kttOuterRowLen μ i` vanishes for `i ≥ (ofPartition μ).colLen 0`. -/
theorem kttOuterRowLen_eq_zero_of_le {m : ℕ} (μ : m.Partition) {i : ℕ}
    (hi : (ofPartition μ).colLen 0 ≤ i) : kttOuterRowLen μ i = 0 := by
  rw [kttOuterRowLen_apply, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- `kttInnerRowLen μ i` vanishes for `i ≥ (ofPartition μ).colLen 0`. -/
theorem kttInnerRowLen_eq_zero_of_le {m : ℕ} (μ : m.Partition) {i : ℕ}
    (hi : (ofPartition μ).colLen 0 ≤ i) : kttInnerRowLen μ i = 0 :=
  kttOuterRowLen_eq_zero_of_le μ (by omega)

private theorem antitone_kttOuterRowLen_fin {m : ℕ} (μ : m.Partition) :
    Antitone (fun i : Fin ((ofPartition μ).colLen 0) => kttOuterRowLen μ i) :=
  fun _ _ hij => antitone_kttOuterRowLen μ hij

private theorem antitone_kttInnerRowLen_fin {m : ℕ} (μ : m.Partition) :
    Antitone (fun i : Fin ((ofPartition μ).colLen 0) => kttInnerRowLen μ i) :=
  fun _ _ hij => antitone_kttInnerRowLen μ hij

/-- The outer Young diagram $\tau$ with row lengths $\tau_i = \sum_{j \ge i} \mu_j$
(`main.tex:93`). -/
def kttOuterDiagram {m : ℕ} (μ : m.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin ((ofPartition μ).colLen 0) => kttOuterRowLen μ i)
    (antitone_kttOuterRowLen_fin μ)

/-- The inner Young diagram $\sigma$ with row lengths $\sigma_i = \sum_{j \ge i + 1} \mu_j$
(`main.tex:94`). -/
def kttInnerDiagram {m : ℕ} (μ : m.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin ((ofPartition μ).colLen 0) => kttInnerRowLen μ i)
    (antitone_kttInnerRowLen_fin μ)

/-- Row lengths of `kttOuterDiagram μ`. -/
@[simp, grind =]
theorem rowLen_kttOuterDiagram {m : ℕ} (μ : m.Partition) (i : ℕ) :
    (kttOuterDiagram μ).rowLen i = kttOuterRowLen μ i := by
  by_cases hi : i < (ofPartition μ).colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi_ge : (ofPartition μ).colLen 0 ≤ i := Nat.le_of_not_lt hi
    rw [kttOuterDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi_ge,
      kttOuterRowLen_eq_zero_of_le μ hi_ge]

/-- Row lengths of `kttInnerDiagram μ`. -/
@[simp, grind =]
theorem rowLen_kttInnerDiagram {m : ℕ} (μ : m.Partition) (i : ℕ) :
    (kttInnerDiagram μ).rowLen i = kttInnerRowLen μ i := by
  by_cases hi : i < (ofPartition μ).colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi_ge : (ofPartition μ).colLen 0 ≤ i := Nat.le_of_not_lt hi
    rw [kttInnerDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi_ge,
      kttInnerRowLen_eq_zero_of_le μ hi_ge]

/-- Adjacent-row alignment $\tau_{i+1} = \sigma_i$: no two rows of the skew diagram $\tau / \sigma$
share a column. -/
theorem rowLen_kttOuterDiagram_succ {m : ℕ} (μ : m.Partition) (i : ℕ) :
    (kttOuterDiagram μ).rowLen (i + 1) = (kttInnerDiagram μ).rowLen i := by
  rw [rowLen_kttOuterDiagram, rowLen_kttInnerDiagram, kttInnerRowLen]

/-- `kttInnerDiagram μ` is contained in `kttOuterDiagram μ`. -/
theorem kttInnerDiagram_le_kttOuterDiagram {m : ℕ} (μ : m.Partition) :
    kttInnerDiagram μ ≤ kttOuterDiagram μ := by
  refine YoungDiagram.le_of_forall_rowLen_le fun i => ?_
  rw [rowLen_kttInnerDiagram, rowLen_kttOuterDiagram, kttOuterRowLen_eq_add_kttInnerRowLen]
  exact Nat.le_add_left _ _

/-- The skew diagram $\tau / \sigma$ has cardinality `m`:
`(kttOuterDiagram μ).card = (kttInnerDiagram μ).card + m`. -/
theorem card_kttOuterDiagram {m : ℕ} (μ : m.Partition) :
    (kttOuterDiagram μ).card = (kttInnerDiagram μ).card + m := by
  have hcolO : (kttOuterDiagram μ).colLen 0 ≤ (ofPartition μ).colLen 0 :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hcolI : (kttInnerDiagram μ).colLen 0 ≤ (ofPartition μ).colLen 0 :=
    YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  rw [YoungDiagram.card_eq_sum_range_rowLen _ hcolO,
    YoungDiagram.card_eq_sum_range_rowLen _ hcolI]
  have hμcard : ∑ i ∈ Finset.range ((ofPartition μ).colLen 0), (ofPartition μ).rowLen i = m := by
    rw [← YoungDiagram.card_eq_sum_range_rowLen _ le_rfl, YoungDiagram.card_ofPartition]
  calc
    ∑ i ∈ Finset.range ((ofPartition μ).colLen 0), (kttOuterDiagram μ).rowLen i
        = ∑ i ∈ Finset.range ((ofPartition μ).colLen 0),
            ((ofPartition μ).rowLen i + (kttInnerDiagram μ).rowLen i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [rowLen_kttOuterDiagram, rowLen_kttInnerDiagram, kttOuterRowLen_eq_add_kttInnerRowLen]
    _ = (∑ i ∈ Finset.range ((ofPartition μ).colLen 0), (ofPartition μ).rowLen i) +
          ∑ i ∈ Finset.range ((ofPartition μ).colLen 0), (kttInnerDiagram μ).rowLen i :=
        Finset.sum_add_distrib
    _ = (∑ i ∈ Finset.range ((ofPartition μ).colLen 0), (kttInnerDiagram μ).rowLen i) + m := by
        rw [hμcard, add_comm]

/-- The inner partition $\sigma$ of `(kttInnerDiagram μ).card` in the KTT identity
(`main.tex:90–95`). -/
def kttInnerPart {m : ℕ} (μ : m.Partition) : (kttInnerDiagram μ).card.Partition :=
  (kttInnerDiagram μ).toPartition rfl

/-- The outer partition $\tau$ of `(kttInnerDiagram μ).card + m` in the KTT identity
(`main.tex:90–95`). -/
def kttOuterPart {m : ℕ} (μ : m.Partition) : ((kttInnerDiagram μ).card + m).Partition :=
  (kttOuterDiagram μ).toPartition (card_kttOuterDiagram μ)

/-- The Young diagram of `kttInnerPart μ` is `kttInnerDiagram μ`. -/
@[simp]
theorem ofPartition_kttInnerPart {m : ℕ} (μ : m.Partition) :
    ofPartition (kttInnerPart μ) = kttInnerDiagram μ :=
  YoungDiagram.ofPartition_toPartition rfl

/-- The Young diagram of `kttOuterPart μ` is `kttOuterDiagram μ`. -/
@[simp]
theorem ofPartition_kttOuterPart {m : ℕ} (μ : m.Partition) :
    ofPartition (kttOuterPart μ) = kttOuterDiagram μ :=
  YoungDiagram.ofPartition_toPartition (card_kttOuterDiagram μ)

/-- Every semistandard Young tableau `T` of content `μ.rowLen` is automatically
`(kttInnerDiagram μ)`-Yamanouchi, because the row-length step
$\sigma_k - \sigma_{k+1} = \mu_{k+1}$ absorbs the entire content of entry `k + 1`. -/
theorem isYamanouchi_kttInnerDiagram_of_content_eq {m : ℕ} {lam : YoungDiagram}
    (μ : m.Partition) {T : SemistandardYoungTableau lam}
    (hT : ⇑(SemistandardYoungTableau.content T) = (ofPartition μ).rowLen) :
    T.IsYamanouchi (kttInnerDiagram μ) := by
  rw [SemistandardYoungTableau.isYamanouchi_iff]
  intro j k
  have hle : T.contentFromCol j (k + 1) ≤ SemistandardYoungTableau.content T (k + 1) := by
    rw [SemistandardYoungTableau.contentFromCol_def, SemistandardYoungTableau.content_apply]
    refine Finset.card_le_card fun c hc => ?_
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.2⟩
  have hcont : SemistandardYoungTableau.content T (k + 1) = (ofPartition μ).rowLen (k + 1) :=
    congrFun hT (k + 1)
  have hstep : (kttInnerDiagram μ).rowLen k =
      (ofPartition μ).rowLen (k + 1) + (kttInnerDiagram μ).rowLen (k + 1) := by
    rw [rowLen_kttInnerDiagram, rowLen_kttInnerDiagram, kttInnerRowLen, kttInnerRowLen,
      kttOuterRowLen_eq_add_kttInnerRowLen]
    rfl
  omega

/-- **Exact King–Tollu–Toumazet bijection (`main.tex:90–96`)**: Littlewood–Richardson tableaux of
skew shape $\tau / \sigma$ and content $\lambda$ are in canonical bijection with semistandard
Young tableaux of shape $\lambda$ and content $\mu$. -/
noncomputable def lrTableauKttEquivSSYT {m : ℕ} (lam μ : m.Partition) :
    LRTableau (ofPartition (kttInnerPart μ)) (ofPartition (kttOuterPart μ)) (ofPartition lam) ≃
      {T : SemistandardYoungTableau (ofPartition lam) //
        ⇑(SemistandardYoungTableau.content T) = (ofPartition μ).rowLen} :=
  (TauCeti.lrTableauEquivYamanouchi
      (ofPartition (kttInnerPart μ)) (ofPartition (kttOuterPart μ)) (ofPartition lam)).trans
    { toFun := fun T => ⟨T.1, by
        funext i
        have hi := T.2.2 i
        have hI : (ofPartition (kttInnerPart μ)).rowLen i = kttInnerRowLen μ i := by
          rw [ofPartition_kttInnerPart, rowLen_kttInnerDiagram]
        have hO : (ofPartition (kttOuterPart μ)).rowLen i = kttOuterRowLen μ i := by
          rw [ofPartition_kttOuterPart, rowLen_kttOuterDiagram]
        rw [hI, hO, kttOuterRowLen_eq_add_kttInnerRowLen] at hi
        omega⟩
      invFun := fun T => ⟨T.1, by
        rw [ofPartition_kttInnerPart]
        refine ⟨isYamanouchi_kttInnerDiagram_of_content_eq μ T.2, fun i => ?_⟩
        rw [ofPartition_kttOuterPart, rowLen_kttInnerDiagram, rowLen_kttOuterDiagram,
          kttOuterRowLen_eq_add_kttInnerRowLen, congrFun T.2 i]
        omega⟩
      left_inv := fun T => Subtype.ext rfl
      right_inv := fun T => Subtype.ext rfl }

/-- **Section 1, King–Tollu–Toumazet identity (`main.tex:90–97`, `[KTT04]`)**: for any partitions
$\lambda, \mu \vdash m$, $K_{\lambda \mu} = c_{\sigma \lambda}^\tau$ where
$\tau_i = \mu_i + \mu_{i+1} + \cdots$ and $\sigma_i = \mu_{i+1} + \mu_{i+2} + \cdots$. -/
theorem kostkaNumber_eq_littlewoodRichardsonCoeff_ktt {m : ℕ} (lam μ : m.Partition) :
    kostkaNumber lam μ =
      littlewoodRichardsonCoeff (kttInnerPart μ) lam (kttOuterPart μ) := by
  rw [kostkaNumber_def, diagramKostkaNumber_def, littlewoodRichardsonCoeff_def]
  exact (Nat.card_congr (lrTableauKttEquivSSYT lam μ)).symm

end Papers.arxiv_2211_10669
