module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveCoverage
public import Papers.arxiv_2205_07225.CaseFiveExtraction
public import Papers.arxiv_2205_07225.CaseFiveZones00

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1.3 ($k = 5$) and Illustrative Five-Interval Examples

This module completes Section 1 and Section 2 of Yihan Wang's preprint (`arXiv:2205.07225v1`),
formalized under standard Lean axioms:

1. **Five-interval covering theorem (`exists_periodicPt_of_isIntervalCovering_le_five`,
   `exists_periodicPt_of_isIntervalCovering_five`)**: combines the $k = 1$ base case
   (`exists_periodicPt_of_isIntervalCovering_one`), minimal ordered covering decomposition
   (`exists_minimalOrderedCovering_or_periodicPt`), and exhaustive verified zone layouts for
   $k \in \{2, 3, 4, 5\}$ (`checkAllZones_two`..`checkAllZones_five`) via
   `exists_periodicPt_of_minimalOrderedCovering`.
2. **Illustrative five-interval examples**: formalizes Example 2.6 (`example26_periodicPt`),
   Example 2.7 Cases (1)--(3) (`example27_caseOne`, `example27_caseTwo`, `example27_caseThree`,
   `example27_periodicPt`), and Example 2.8 (`example28_periodicPt`), together with explicit
   continuous piecewise-linear interval covering witnesses (`example26_witness`,
   `example27_witness`, `example28_witness`).

## Main declarations

- `Papers.arxiv_2205_07225.exists_periodicPt_of_isIntervalCovering_le_five`: periodic-point
  existence of period at most $k$ for all $1 \le k \le 5$.
- `Papers.arxiv_2205_07225.exists_periodicPt_of_isIntervalCovering_five`: Theorem 1.3 ($k = 5$).
- `Papers.arxiv_2205_07225.example26_periodicPt`,
  `Papers.arxiv_2205_07225.example26_witness`: Example 2.6 and piecewise-linear witness.
- `Papers.arxiv_2205_07225.example27_caseOne`, `Papers.arxiv_2205_07225.example27_caseTwo`,
  `Papers.arxiv_2205_07225.example27_caseThree`,
  `Papers.arxiv_2205_07225.example27_periodicPt`,
  `Papers.arxiv_2205_07225.example27_witness`: Example 2.7 (Cases 1--3) and witness.
- `Papers.arxiv_2205_07225.example28_periodicPt`,
  `Papers.arxiv_2205_07225.example28_witness`: Example 2.8 ($k = 2$ iterate reduction) and
  piecewise-linear witness.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 1, Theorem 1.3 & Section 2, Remark 2.9: `exists_periodicPt_of_isIntervalCovering_five`,
    `exists_periodicPt_of_isIntervalCovering_le_five`.
  - Section 2, Example 2.6 (`example2.6.png`): `example26_periodicPt`, `example26_witness`.
  - Section 2, Example 2.7 (`example2.7.png`): `example27_caseOne`, `example27_caseTwo`,
    `example27_caseThree`, `example27_periodicPt`, `example27_witness`.
  - Section 2, Example 2.8 (`example2.8.png`): `example28_periodicPt`, `example28_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Periodic-point existence for covering systems with 1 ≤ k ≤ 5 -/

/-- Every continuous interval covering family $(I_0, \dots, I_{k-1}; f)$ on $\mathbb{R}$ with
$1 \le k \le 5$ admits a point $x_0 \in \bigcup_i I_i$ and a period $1 \le l \le k$ such that
$f^{[l]}(x_0) = x_0$. -/
theorem exists_periodicPt_of_isIntervalCovering_le_five {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    {I : Fin k → Set ℝ} {f : ℝ → ℝ} (h : IsIntervalCovering I f) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    have ih' : ∀ ⦃k' : ℕ⦄, 1 ≤ k' → k' < k →
        ∀ (J : Fin k' → Set ℝ) (g : ℝ → ℝ), IsIntervalCovering J g →
          ∃ x₀ ∈ ⋃ j, J j, ∃ l, 1 ≤ l ∧ l ≤ k' ∧ g^[l] x₀ = x₀ :=
      fun k' hk1' hlt J g hJ ↦ ih k' hlt hk1' (hlt.le.trans hk5) hJ
    rcases exists_minimalOrderedCovering_or_periodicPt hk1 h ih' with
        hper | ⟨a, b, c, d, π, ori, hsub, hmin⟩
    · exact hper
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · exact exists_periodicPt_of_isIntervalCovering_one h
      · obtain ⟨x₀, hx₀, l, hl1, hlk, hper⟩ :=
          exists_periodicPt_of_minimalOrderedCovering (k := 2) le_rfl false (by intro hf; cases hf)
            hmin (fun z hz ↦ allTree_eq_true checkAllZones_two z hz)
        exact ⟨x₀, hsub hx₀, l, hl1, hlk, hper⟩
      · obtain ⟨x₀, hx₀, l, hl1, hlk, hper⟩ :=
          exists_periodicPt_of_minimalOrderedCovering (k := 3) (by decide) false
            (by intro hf; cases hf) hmin (fun z hz ↦ allTree_eq_true checkAllZones_three z hz)
        exact ⟨x₀, hsub hx₀, l, hl1, hlk, hper⟩
      · obtain ⟨x₀, hx₀, l, hl1, hlk, hper⟩ :=
          exists_periodicPt_of_minimalOrderedCovering (k := 4) (by decide) true (fun _ ↦ le_rfl)
            hmin checkAllZones_four
        exact ⟨x₀, hsub hx₀, l, hl1, hlk, hper⟩
      · obtain ⟨x₀, hx₀, l, hl1, hlk, hper⟩ :=
          exists_periodicPt_of_minimalOrderedCovering (k := 5) (by decide) true
            (fun _ ↦ by decide) hmin checkAllZones_five
        exact ⟨x₀, hsub hx₀, l, hl1, hlk, hper⟩

/-- Every continuous five-interval covering family $(I_0, \dots, I_4; f)$ on $\mathbb{R}$ admits
a periodic point $x_0 \in \bigcup_{i=0}^4 I_i$ of period $1 \le l \le 5$. -/
theorem exists_periodicPt_of_isIntervalCovering_five {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ 5 ∧ f^[l] x₀ = x₀ :=
  exists_periodicPt_of_isIntervalCovering_le_five (by decide) le_rfl h

/-! ### 2. Illustrative five-interval examples -/

private lemma icc_subset_image_iterate {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ}
    {n : ℕ} {x y : ℝ} (hx : x ∈ f^[n] '' Set.Icc u v) (hy : y ∈ f^[n] '' Set.Icc u v) :
    Set.Icc x y ⊆ f^[n] '' Set.Icc u v :=
  (isPreconnected_Icc.image _ (hf.iterate n).continuousOn).Icc_subset hx hy

private lemma iterate_succ_image_subset {f : ℝ → ℝ} (n : ℕ) {s t : Set ℝ}
    (h : t ⊆ f^[n] '' s) : f '' t ⊆ f^[n + 1] '' s := by
  rw [Function.iterate_succ', Set.image_comp]
  exact Set.image_mono h

private lemma mem_iterate_succ_image {f : ℝ → ℝ} (n : ℕ) {s : Set ℝ} {x : ℝ}
    (h : x ∈ f^[n] '' s) : f x ∈ f^[n + 1] '' s := by
  rw [Function.iterate_succ', Set.image_comp]
  exact Set.mem_image_of_mem f h

/-- First illustrative overlapping five-interval configuration: if $I_0 = [a, b]$ maps its endpoints
onto $\{c, d\}$ ($a < c \le b < d$), and the rightmost interval $I_4 = [a_5, d]$ maps into
$(-\infty, c]$, then $I_0$ contains a periodic point of period at most $2$. -/
theorem example26_periodicPt {a b c d a₅ : ℝ} {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (hac : a < c) (hcb : c ≤ b) (hbd : b < d) (ha₅ : a₅ ≤ d)
    (hI0 : I 0 = Set.Icc a b) (hI4 : I 4 = Set.Icc a₅ d) (hf : Continuous f)
    (hend : (f a = c ∧ f b = d) ∨ (f a = d ∧ f b = c))
    (hf4 : ∀ x ∈ I 4, f x ≤ c) :
    ∃ x₀ ∈ I 0, ∃ l, 1 ≤ l ∧ l ≤ 2 ∧ f^[l] x₀ = x₀ := by
  have hd_mem : d ∈ I 4 := hI4 ▸ Set.right_mem_Icc.mpr ha₅
  have hfd : f d ≤ b := (hf4 d hd_mem).trans hcb
  obtain ⟨x₀, hx₀, hper⟩ := exists_periodicPt_le_two_of_right_overlap hac hcb hbd hf hend hfd
  rcases hper with h1 | h2
  · exact ⟨x₀, hI0 ▸ hx₀, 1, le_rfl, by decide, by simpa using h1⟩
  · exact ⟨x₀, hI0 ▸ hx₀, 2, by decide, le_rfl, h2⟩

/-- Case (1) of the second five-interval configuration: when $f(d) = a$ and $f(q) = c$, four
iterates of $f$ on $I_4 = [a_5, b_5]$ cover $I_4$, yielding a point $x_0 \in I_4$ of period at most
$4$. -/
theorem example27_caseOne {a₁ p b₁ b d e c h a₄ a a₅ b₅ : ℝ} {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (hb₁b : b₁ < b) (hbd : b < d)
    (hde : d < e) (hec : e < c) (hch : c < h) (hha₄ : h < a₄) (ha₄a : a₄ < a)
    (ha₅b₅ : a₅ < b₅)
    (hI0 : I 0 = Set.Icc a₁ b₁) (hI2 : I 2 = Set.Icc e h)
    (hI3 : I 3 = Set.Icc a₄ a) (hI4 : I 4 = Set.Icc a₅ b₅)
    (hf : Continuous f) (him0 : f '' I 0 = I 4) (him2 : f '' I 2 = Set.Icc p b)
    (him3 : f '' I 3 = Set.Icc a₁ p) (him4 : f '' I 4 = Set.Icc b c)
    (hfd : f d = a) :
    ∃ x₀ ∈ I 4, f^[4] x₀ = x₀ := by
  have hd_mem : d ∈ f '' I 4 := him4 ▸ ⟨hbd.le, (hde.trans hec).le⟩
  have he_mem : e ∈ f '' I 4 := him4 ▸ ⟨(hbd.trans hde).le, hec.le⟩
  have hfd2 : a ∈ f^[2] '' I 4 :=
    hfd ▸ mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact hd_mem)
  have hfe2 : f e ∈ f^[2] '' I 4 :=
    mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact he_mem)
  have hfe_le : f e ≤ b := by
    have : f e ∈ f '' I 2 := Set.mem_image_of_mem f (hI2 ▸ Set.left_mem_Icc.mpr (hec.trans hch).le)
    rw [him2] at this; exact this.2
  have hI4_le : a₅ ≤ b₅ := ha₅b₅.le
  have hba_sub : Set.Icc b a ⊆ f^[2] '' I 4 := by
    rw [hI4] at hfd2 hfe2 ⊢
    exact (Set.Icc_subset_Icc_left hfe_le).trans (icc_subset_image_iterate hf hfe2 hfd2)
  have hI2_sub : I 2 ⊆ f^[2] '' I 4 := by
    rw [hI2]
    exact (Set.Icc_subset_Icc (hbd.trans hde).le (hha₄.trans ha₄a).le).trans hba_sub
  have hI3_sub : I 3 ⊆ f^[2] '' I 4 := by
    rw [hI3]
    exact (Set.Icc_subset_Icc_left (hbd.trans (hde.trans (hec.trans (hch.trans hha₄)))).le).trans
      hba_sub
  have hI0_sub : I 0 ⊆ f^[3] '' I 4 := by
    rw [hI0]
    refine (Set.Icc_subset_Icc_right hb₁b.le).trans ?_
    intro y hy
    rcases le_or_gt y p with hyp | hpy
    · exact iterate_succ_image_subset 2 hI3_sub (him3 ▸ ⟨hy.1, hyp⟩)
    · exact iterate_succ_image_subset 2 hI2_sub (him2 ▸ ⟨hpy.le, hy.2⟩)
  have hI4_cov : I 4 ⊆ f^[4] '' I 4 :=
    him0.symm.subset.trans (iterate_succ_image_subset 3 hI0_sub)
  exact exists_fixedPt_of_Icc_subset_image hI4_le (hf.iterate 4).continuousOn
    (hI4 ▸ hI4_cov) |>.imp fun x₀ hx ↦ ⟨hI4 ▸ hx.1, hx.2⟩

/-- Case (2) of the second five-interval configuration: when $f(e) = p$ and $f(h) = b$, five
iterates of $f$ on $I_4 = [a_5, b_5]$ cover $I_4$, yielding a point $x_0 \in I_4$ of period at most
$5$. -/
theorem example27_caseTwo {a₁ p b₁ q b d e c h a₄ a a₅ b₅ : ℝ} {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (ha₁p : a₁ < p) (hpb₁ : p < b₁) (hb₁q : b₁ < q) (hqb : q < b) (hbd : b < d)
    (hde : d < e) (hec : e < c) (hch : c < h) (hha₄ : h < a₄) (ha₄a : a₄ < a)
    (ha₅b₅ : a₅ < b₅)
    (hI0 : I 0 = Set.Icc a₁ b₁) (hI1 : I 1 = Set.Icc q d)
    (hI3 : I 3 = Set.Icc a₄ a) (hI4 : I 4 = Set.Icc a₅ b₅)
    (hf : Continuous f) (him0 : f '' I 0 = I 4) (him1 : f '' I 1 = Set.Icc c a)
    (him3 : f '' I 3 = Set.Icc a₁ p) (him4 : f '' I 4 = Set.Icc b c)
    (hfe : f e = p) (hfh : f h = b) :
    ∃ x₀ ∈ I 4, f^[5] x₀ = x₀ := by
  have hd_mem : d ∈ f '' I 4 := him4 ▸ ⟨hbd.le, (hde.trans hec).le⟩
  have he_mem : e ∈ f '' I 4 := him4 ▸ ⟨(hbd.trans hde).le, hec.le⟩
  have hfd2 : f d ∈ f^[2] '' I 4 :=
    mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact hd_mem)
  have hfe2 : p ∈ f^[2] '' I 4 :=
    hfe ▸ mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact he_mem)
  have hcfd : c ≤ f d := by
    have : f d ∈ f '' I 1 := Set.mem_image_of_mem f (hI1 ▸ Set.right_mem_Icc.mpr (hqb.trans hbd).le)
    rw [him1] at this; exact this.1
  have hI4_le : a₅ ≤ b₅ := ha₅b₅.le
  have hpc_sub : Set.Icc p c ⊆ f^[2] '' I 4 := by
    rw [hI4] at hfd2 hfe2 ⊢
    exact (Set.Icc_subset_Icc_right hcfd).trans (icc_subset_image_iterate hf hfe2 hfd2)
  have hI1_sub : I 1 ⊆ f^[2] '' I 4 := by
    rw [hI1]
    exact (Set.Icc_subset_Icc (hpb₁.trans hb₁q).le (hde.trans hec).le).trans hpc_sub
  have hca_sub : Set.Icc c a ⊆ f^[3] '' I 4 :=
    him1 ▸ iterate_succ_image_subset 2 hI1_sub
  have hh3 : h ∈ f^[3] '' I 4 := hca_sub ⟨hch.le, (hha₄.trans ha₄a).le⟩
  have hI3_sub : I 3 ⊆ f^[3] '' I 4 := by
    rw [hI3]
    exact (Set.Icc_subset_Icc_left (hch.trans hha₄).le).trans hca_sub
  have hb4 : b ∈ f^[4] '' I 4 := hfh ▸ mem_iterate_succ_image 3 hh3
  have ha₁4 : a₁ ∈ f^[4] '' I 4 :=
    iterate_succ_image_subset 3 hI3_sub (him3 ▸ Set.left_mem_Icc.mpr ha₁p.le)
  have hI0_sub : I 0 ⊆ f^[4] '' I 4 := by
    rw [hI4] at ha₁4 hb4 ⊢
    rw [hI0]
    exact (Set.Icc_subset_Icc_right (hb₁q.trans hqb).le).trans
      (icc_subset_image_iterate hf ha₁4 hb4)
  have hI4_cov : I 4 ⊆ f^[5] '' I 4 :=
    him0.symm.subset.trans (iterate_succ_image_subset 4 hI0_sub)
  exact exists_fixedPt_of_Icc_subset_image hI4_le (hf.iterate 5).continuousOn
    (hI4 ▸ hI4_cov) |>.imp fun x₀ hx ↦ ⟨hI4 ▸ hx.1, hx.2⟩

/-- Case (3) of the second five-interval configuration: when neither Case (1) nor Case (2) holds,
if $q \le f(c)$ then $f^{[4]}(I_1) \supseteq I_1$, whereas if $f(c) < q$ then
$f^{[5]}(I_4) \supseteq I_4$; in either case a periodic point of period at most $5$ exists. -/
theorem example27_caseThree {a₁ p b₁ q b d c a₄ a a₅ b₅ : ℝ} {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (ha₁p : a₁ < p) (hpb₁ : p < b₁) (hb₁q : b₁ < q) (hqb : q < b) (hbd : b < d)
    (hdc : d < c) (hca₄ : c < a₄) (ha₄a : a₄ < a)
    (ha₅b₅ : a₅ < b₅)
    (hI0 : I 0 = Set.Icc a₁ b₁) (hI1 : I 1 = Set.Icc q d)
    (hI3 : I 3 = Set.Icc a₄ a) (hI4 : I 4 = Set.Icc a₅ b₅)
    (hf : Continuous f) (him0 : f '' I 0 = I 4) (him1 : f '' I 1 = Set.Icc c a)
    (him3 : f '' I 3 = Set.Icc a₁ p) (him4 : f '' I 4 = Set.Icc b c)
    (hfq : f q = a) (hfd : f d = c) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ 5 ∧ f^[l] x₀ = x₀ := by
  by_cases hfc : q ≤ f c
  · have hc1 : c ∈ f '' I 1 := him1 ▸ Set.left_mem_Icc.mpr (hca₄.trans ha₄a).le
    have hI3_sub1 : I 3 ⊆ f '' I 1 := by
      rw [hI3]
      exact (Set.Icc_subset_Icc_left hca₄.le).trans him1.symm.subset
    have ha₁2 : a₁ ∈ f^[2] '' I 1 :=
      iterate_succ_image_subset 1 hI3_sub1 (him3 ▸ Set.left_mem_Icc.mpr ha₁p.le)
    have hfc2 : f c ∈ f^[2] '' I 1 :=
      mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact hc1)
    have hqd : q ≤ d := (hqb.trans hbd).le
    have ha₁q_sub : Set.Icc a₁ q ⊆ f^[2] '' I 1 := by
      rw [hI1] at ha₁2 hfc2 ⊢
      exact (Set.Icc_subset_Icc_right hfc).trans (icc_subset_image_iterate hf ha₁2 hfc2)
    have hI0_sub2 : I 0 ⊆ f^[2] '' I 1 := by
      rw [hI0]
      exact (Set.Icc_subset_Icc_right hb₁q.le).trans ha₁q_sub
    have hq2 : q ∈ f^[2] '' I 1 := ha₁q_sub ⟨(ha₁p.trans (hpb₁.trans hb₁q)).le, le_rfl⟩
    have hI4_sub3 : I 4 ⊆ f^[3] '' I 1 := by
      rw [← him0]
      exact iterate_succ_image_subset 2 hI0_sub2
    have ha3 : a ∈ f^[3] '' I 1 := hfq ▸ mem_iterate_succ_image 2 hq2
    have hc4 : c ∈ f^[4] '' I 1 :=
      iterate_succ_image_subset 3 hI4_sub3 (him4 ▸ Set.right_mem_Icc.mpr (hbd.trans hdc).le)
    have hfa4 : f a ∈ f^[4] '' I 1 := mem_iterate_succ_image 3 ha3
    have hfa_le : f a ≤ p := by
      have : f a ∈ f '' I 3 := Set.mem_image_of_mem f (hI3 ▸ Set.right_mem_Icc.mpr ha₄a.le)
      rw [him3] at this; exact this.2
    have hI1_cov : I 1 ⊆ f^[4] '' I 1 := by
      rw [hI1] at hc4 hfa4 ⊢
      exact (Set.Icc_subset_Icc (hpb₁.trans hb₁q).le hdc.le).trans
        ((Set.Icc_subset_Icc_left hfa_le).trans (icc_subset_image_iterate hf hfa4 hc4))
    obtain ⟨x₀, hx₀, hfix⟩ :=
      exists_fixedPt_of_Icc_subset_image hqd (hf.iterate 4).continuousOn (hI1 ▸ hI1_cov)
    exact ⟨x₀, Set.mem_iUnion.mpr ⟨1, hI1 ▸ hx₀⟩, 4, by decide, by decide, hfix⟩
  · have hfc_lt : f c < q := lt_of_not_ge hfc
    have hc1 : c ∈ f '' I 4 := him4 ▸ Set.right_mem_Icc.mpr (hbd.trans hdc).le
    have hd1 : d ∈ f '' I 4 := him4 ▸ ⟨hbd.le, hdc.le⟩
    have hfc2 : f c ∈ f^[2] '' I 4 :=
      mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact hc1)
    have hfdc2 : c ∈ f^[2] '' I 4 :=
      hfd ▸ mem_iterate_succ_image 1 (by rw [Function.iterate_one]; exact hd1)
    have hI4_le : a₅ ≤ b₅ := ha₅b₅.le
    have hfcc_sub : Set.Icc (f c) c ⊆ f^[2] '' I 4 := by
      rw [hI4] at hfc2 hfdc2 ⊢; exact icc_subset_image_iterate hf hfc2 hfdc2
    have hI1_sub2 : I 1 ⊆ f^[2] '' I 4 := by
      rw [hI1]
      exact (Set.Icc_subset_Icc hfc_lt.le hdc.le).trans hfcc_sub
    have hca3 : Set.Icc c a ⊆ f^[3] '' I 4 := him1 ▸ iterate_succ_image_subset 2 hI1_sub2
    have hI3_sub3 : I 3 ⊆ f^[3] '' I 4 := by
      rw [hI3]
      exact (Set.Icc_subset_Icc_left hca₄.le).trans hca3
    have ha₁4 : a₁ ∈ f^[4] '' I 4 :=
      iterate_succ_image_subset 3 hI3_sub3 (him3 ▸ Set.left_mem_Icc.mpr ha₁p.le)
    have hI0_sub4 : I 0 ⊆ f^[4] '' I 4 := by
      by_cases hfc_b₁ : b₁ ≤ f c
      · have hc4 : f c ∈ f^[4] '' I 4 :=
          mem_iterate_succ_image 3 (hca3 ⟨le_rfl, (hca₄.trans ha₄a).le⟩)
        rw [hI4] at ha₁4 hc4 ⊢
        rw [hI0]
        exact (Set.Icc_subset_Icc_right hfc_b₁).trans (icc_subset_image_iterate hf ha₁4 hc4)
      · have hb₁_ge : f c ≤ b₁ := (lt_of_not_ge hfc_b₁).le
        have hb₁2 : b₁ ∈ f^[2] '' I 4 :=
          hfcc_sub ⟨hb₁_ge, (hb₁q.trans (hqb.trans (hbd.trans hdc))).le⟩
        have hfb₁3 : f b₁ ∈ f^[3] '' I 4 := mem_iterate_succ_image 2 hb₁2
        have hfb₁_mem : f b₁ ∈ I 4 :=
          him0 ▸ Set.mem_image_of_mem f (hI0 ▸ Set.right_mem_Icc.mpr (ha₁p.trans hpb₁).le)
        have hffb₁4 : f (f b₁) ∈ f^[4] '' I 4 := mem_iterate_succ_image 3 hfb₁3
        have hffb₁_ge : b ≤ f (f b₁) := by
          have : f (f b₁) ∈ f '' I 4 := Set.mem_image_of_mem f hfb₁_mem
          rw [him4] at this; exact this.1
        rw [hI4] at ha₁4 hffb₁4 ⊢
        rw [hI0]
        exact (Set.Icc_subset_Icc_right
          ((hb₁q.trans hqb).le.trans hffb₁_ge)).trans
          (icc_subset_image_iterate hf ha₁4 hffb₁4)
    have hI4_cov : I 4 ⊆ f^[5] '' I 4 :=
      him0.symm.subset.trans (iterate_succ_image_subset 4 hI0_sub4)
    obtain ⟨x₀, hx₀, hfix⟩ :=
      exists_fixedPt_of_Icc_subset_image hI4_le (hf.iterate 5).continuousOn (hI4 ▸ hI4_cov)
    exact ⟨x₀, Set.mem_iUnion.mpr ⟨4, hI4 ▸ hx₀⟩, 5, by decide, le_rfl, hfix⟩

/-- Full statement of the second five-interval configuration across all three endpoint-orientation
cases. -/
theorem example27_periodicPt {a₁ p b₁ q b d e c h a₄ a a₅ b₅ : ℝ} {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (ha₁p : a₁ < p) (hpb₁ : p < b₁) (hb₁q : b₁ < q) (hqb : q < b) (hbd : b < d)
    (hde : d < e) (hec : e < c) (hch : c < h) (hha₄ : h < a₄) (ha₄a : a₄ < a)
    (ha₅b₅ : a₅ < b₅)
    (hI0 : I 0 = Set.Icc a₁ b₁) (hI1 : I 1 = Set.Icc q d) (hI2 : I 2 = Set.Icc e h)
    (hI3 : I 3 = Set.Icc a₄ a) (hI4 : I 4 = Set.Icc a₅ b₅)
    (hf : Continuous f) (him0 : f '' I 0 = I 4) (him1 : f '' I 1 = Set.Icc c a)
    (him2 : f '' I 2 = Set.Icc p b) (him3 : f '' I 3 = Set.Icc a₁ p)
    (him4 : f '' I 4 = Set.Icc b c)
    (hend1 : (f q = c ∧ f d = a) ∨ (f q = a ∧ f d = c))
    (hend2 : (f e = p ∧ f h = b) ∨ (f e = b ∧ f h = p)) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ 5 ∧ f^[l] x₀ = x₀ := by
  rcases hend1 with ⟨_, hfd⟩ | ⟨hfq, hfd⟩
  · obtain ⟨x₀, hx₀, hfix⟩ := example27_caseOne (hb₁q.trans hqb) hbd hde hec hch hha₄ ha₄a
      ha₅b₅ hI0 hI2 hI3 hI4 hf him0 him2 him3 him4 hfd
    exact ⟨x₀, Set.mem_iUnion.mpr ⟨4, hx₀⟩, 4, by decide, by decide, hfix⟩
  · rcases hend2 with ⟨hfe, hfh⟩ | ⟨_, _⟩
    · obtain ⟨x₀, hx₀, hfix⟩ := example27_caseTwo ha₁p hpb₁ hb₁q hqb hbd hde hec hch hha₄ ha₄a
        ha₅b₅ hI0 hI1 hI3 hI4 hf him0 him1 him3 him4 hfe hfh
      exact ⟨x₀, Set.mem_iUnion.mpr ⟨4, hx₀⟩, 5, by decide, le_rfl, hfix⟩
    · exact example27_caseThree ha₁p hpb₁ hb₁q hqb hbd (hde.trans hec) (hch.trans hha₄) ha₄a
        ha₅b₅ hI0 hI1 hI3 hI4 hf him0 him1 him3 him4 hfq hfd

/-- Third illustrative five-interval configuration: if $I_0 \cup I_1 \subseteq f(I_2 \cup I_3 \cup
I_4)$ and $I_2 \cup I_3 \cup I_4 \subseteq f(I_0 \cup I_1)$, then $(I_0, I_1; f^{[2]})$ is a
two-interval covering family and $f$ admits a periodic point of period at most $4$ in $\bigcup_i
I_i$. -/
theorem example28_periodicPt {I : Fin 5 → Set ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hI : ∀ i, IsClosedInterval (I i))
    (hcov12 : I 0 ∪ I 1 ⊆ f '' (I 2 ∪ I 3 ∪ I 4))
    (hcov345 : I 2 ∪ I 3 ∪ I 4 ⊆ f '' (I 0 ∪ I 1)) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ 4 ∧ f^[l] x₀ = x₀ := by
  let K : Fin 2 → Set ℝ := ![I 0, I 1]
  have hK_union : (⋃ j, K j) = I 0 ∪ I 1 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, K]
    constructor
    · rintro ⟨j, hj⟩; fin_cases j <;> [exact Or.inl hj; exact Or.inr hj]
    · rintro (h0 | h1) <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩]
  have hK_cov : IsIntervalCovering K (f^[2]) := by
    refine isIntervalCovering_iff.mpr ⟨hf.iterate 2, fun j ↦ ?_, ?_⟩
    · fin_cases j <;> [exact hI 0; exact hI 1]
    · rw [hK_union, Function.iterate_succ, Function.iterate_one, Set.image_comp]
      exact hcov12.trans (Set.image_mono hcov345)
  obtain ⟨x₀, hx₀, l, hl1, hl2, hper⟩ :=
    exists_periodicPt_of_isIntervalCovering_le_five (by decide : 1 ≤ 2) (by decide : 2 ≤ 5) hK_cov
  rw [hK_union] at hx₀
  refine ⟨x₀, ?_, 2 * l, by omega, by omega, by rwa [Function.iterate_mul]⟩
  rcases hx₀ with h0 | h1
  · exact Set.mem_iUnion.mpr ⟨0, h0⟩
  · exact Set.mem_iUnion.mpr ⟨1, h1⟩

/-! ### 3. Concrete piecewise-linear witnesses for Examples 2.6--2.8 -/

private noncomputable def clampRamp (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (v - u)))

private lemma continuous_clampRamp (u v : ℝ) : Continuous (clampRamp u v) := by
  unfold clampRamp; fun_prop

private lemma clampRamp_of_le {u v x : ℝ} (huv : u < v) (hx : x ≤ u) :
    clampRamp u v x = 0 := by
  dsimp only [clampRamp]
  have h0 : (x - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma clampRamp_of_ge {u v x : ℝ} (huv : u < v) (hx : v ≤ x) :
    clampRamp u v x = 1 := by
  dsimp only [clampRamp]
  have h1 : 1 ≤ (x - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma clampRamp_mem_Icc {u v x : ℝ} : clampRamp u v x ∈ Set.Icc 0 1 := by
  dsimp only [clampRamp]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma image_Icc_of_affine_ramp {f : ℝ → ℝ} (hf : Continuous f) {u v y₀ Δ lo hi : ℝ}
    (huv : u ≤ v) (hlo : lo = min y₀ (y₀ + Δ)) (hhi : hi = max y₀ (y₀ + Δ))
    (hform : ∀ x ∈ Set.Icc u v, f x = y₀ + Δ * clampRamp u v x)
    (hfu : f u = y₀) (hfv : f v = y₀ + Δ) :
    f '' Set.Icc u v = Set.Icc lo hi := by
  rw [hlo, hhi]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [hform x hx]
    rcases clampRamp_mem_Icc (u := u) (v := v) (x := x) with ⟨hr0, hr1⟩
    rcases le_total 0 Δ with hΔ | hΔ
    · have h1 : 0 ≤ Δ * clampRamp u v x := mul_nonneg hΔ hr0
      have h2 : Δ * clampRamp u v x ≤ Δ := mul_le_of_le_one_right hΔ hr1
      exact ⟨le_trans (min_le_left _ _) (by linarith),
        le_trans (by linarith) (le_max_right _ _)⟩
    · have h1 : Δ ≤ Δ * clampRamp u v x := by nlinarith
      have h2 : Δ * clampRamp u v x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΔ hr0
      exact ⟨le_trans (min_le_right _ _) (by linarith),
        le_trans (by linarith) (le_max_left _ _)⟩
  · have hu_mem : f u ∈ f '' Set.Icc u v := Set.mem_image_of_mem f (Set.left_mem_Icc.mpr huv)
    have hv_mem : f v ∈ f '' Set.Icc u v := Set.mem_image_of_mem f (Set.right_mem_Icc.mpr huv)
    have hpre := (isPreconnected_Icc (a := u) (b := v)).image f hf.continuousOn
    rw [hfu] at hu_mem; rw [hfv] at hv_mem
    rintro y ⟨hy1, hy2⟩
    rcases le_total 0 Δ with hΔ | hΔ
    · rw [min_eq_left (by linarith)] at hy1; rw [max_eq_right (by linarith)] at hy2
      exact hpre.Icc_subset hu_mem hv_mem ⟨hy1, hy2⟩
    · rw [min_eq_right (by linarith)] at hy1; rw [max_eq_left (by linarith)] at hy2
      exact hpre.Icc_subset hv_mem hu_mem ⟨hy1, hy2⟩

private noncomputable def example26Map (x : ℝ) : ℝ :=
  4 + 10 * clampRamp 0 5 x - 14 * clampRamp 5 6 x + clampRamp 6 7 x + clampRamp 8 9 x +
    clampRamp 10 11 x + clampRamp 12 14 x

private lemma continuous_example26Map : Continuous example26Map := by
  unfold example26Map
  exact (((((((continuous_const.add (continuous_const.mul (continuous_clampRamp 0 5))).sub
    (continuous_const.mul (continuous_clampRamp 5 6))).add
    (continuous_clampRamp 6 7)).add (continuous_clampRamp 8 9)).add
    (continuous_clampRamp 10 11)).add (continuous_clampRamp 12 14)))

/-- Concrete continuous five-interval covering family witnessing that `example26_periodicPt` and
`IsIntervalCovering` hold jointly on a non-degenerate family on $\mathbb{R}$. -/
theorem example26_witness :
    ∃ (I : Fin 5 → Set ℝ) (f : ℝ → ℝ),
      IsIntervalCovering I f ∧
      I 0 = Set.Icc 0 5 ∧ I 4 = Set.Icc 12 14 ∧
      f '' I 0 = Set.Icc 4 14 ∧ f 0 = 4 ∧ f 5 = 14 ∧ ∀ x ∈ I 4, f x ≤ 4 := by
  let I : Fin 5 → Set ℝ :=
    ![Set.Icc 0 5, Set.Icc 6 7, Set.Icc 8 9, Set.Icc 10 11, Set.Icc 12 14]
  have hf := continuous_example26Map
  have hI0_im : example26Map '' I 0 = Set.Icc 4 14 := by
    change example26Map '' Set.Icc 0 5 = Set.Icc 4 14
    exact image_Icc_of_affine_ramp hf (u := 0) (v := 5) (y₀ := 4) (Δ := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example26Map, clampRamp_of_le (by norm_num : (5 : ℝ) < 6) hx.2,
          clampRamp_of_le (by norm_num : (6 : ℝ) < 7) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (8 : ℝ) < 9) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (12 : ℝ) < 14) (hx.2.trans (by norm_num))]; ring)
      (by unfold example26Map clampRamp; norm_num)
      (by unfold example26Map clampRamp; norm_num)
  have hI1_im : example26Map '' I 1 = Set.Icc 0 1 := by
    change example26Map '' Set.Icc 6 7 = Set.Icc 0 1
    exact image_Icc_of_affine_ramp hf (u := 6) (v := 7) (y₀ := 0) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example26Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) hx.1,
          clampRamp_of_le (by norm_num : (8 : ℝ) < 9) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (12 : ℝ) < 14) (hx.2.trans (by norm_num))]; ring)
      (by unfold example26Map clampRamp; norm_num)
      (by unfold example26Map clampRamp; norm_num)
  have hI2_im : example26Map '' I 2 = Set.Icc 1 2 := by
    change example26Map '' Set.Icc 8 9 = Set.Icc 1 2
    exact image_Icc_of_affine_ramp hf (u := 8) (v := 9) (y₀ := 1) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example26Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) ((by norm_num : (6 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_ge (by norm_num : (6 : ℝ) < 7) ((by norm_num : (7 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (12 : ℝ) < 14) (hx.2.trans (by norm_num))]; ring)
      (by unfold example26Map clampRamp; norm_num)
      (by unfold example26Map clampRamp; norm_num)
  have hI3_im : example26Map '' I 3 = Set.Icc 2 3 := by
    change example26Map '' Set.Icc 10 11 = Set.Icc 2 3
    exact image_Icc_of_affine_ramp hf (u := 10) (v := 11) (y₀ := 2) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example26Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 10).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) ((by norm_num : (6 : ℝ) ≤ 10).trans hx.1),
          clampRamp_of_ge (by norm_num : (6 : ℝ) < 7) ((by norm_num : (7 : ℝ) ≤ 10).trans hx.1),
          clampRamp_of_ge (by norm_num : (8 : ℝ) < 9) ((by norm_num : (9 : ℝ) ≤ 10).trans hx.1),
          clampRamp_of_le (by norm_num : (12 : ℝ) < 14) (hx.2.trans (by norm_num))]; ring)
      (by unfold example26Map clampRamp; norm_num)
      (by unfold example26Map clampRamp; norm_num)
  have hI4_im : example26Map '' I 4 = Set.Icc 3 4 := by
    change example26Map '' Set.Icc 12 14 = Set.Icc 3 4
    exact image_Icc_of_affine_ramp hf (u := 12) (v := 14) (y₀ := 3) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example26Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 12).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) ((by norm_num : (6 : ℝ) ≤ 12).trans hx.1),
          clampRamp_of_ge (by norm_num : (6 : ℝ) < 7) ((by norm_num : (7 : ℝ) ≤ 12).trans hx.1),
          clampRamp_of_ge (by norm_num : (8 : ℝ) < 9) ((by norm_num : (9 : ℝ) ≤ 12).trans hx.1),
          clampRamp_of_ge (by norm_num : (10 : ℝ) < 11) ((by norm_num : (11 : ℝ) ≤ 12).trans hx.1)]
        ring)
      (by unfold example26Map clampRamp; norm_num)
      (by unfold example26Map clampRamp; norm_num)
  refine ⟨I, example26Map, isIntervalCovering_iff.mpr ⟨hf, fun i ↦ ?_, ?_⟩, rfl, rfl, hI0_im,
    by unfold example26Map clampRamp; norm_num,
    by unfold example26Map clampRamp; norm_num, fun x hx ↦ ?_⟩
  · fin_cases i <;> exact isClosedInterval_Icc (by norm_num)
  · intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    have hy014 : y ∈ Set.Icc (0 : ℝ) 14 := by
      fin_cases i <;> exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have him_mem : ∀ {j : Fin 5} {c d : ℝ}, example26Map '' I j = Set.Icc c d →
        y ∈ Set.Icc c d → y ∈ example26Map '' ⋃ k, I k := fun hIm hycd ↦ by
      rcases hIm ▸ hycd with ⟨x, hx, rfl⟩
      exact ⟨x, Set.mem_iUnion.mpr ⟨_, hx⟩, rfl⟩
    rcases le_or_gt y 1 with h1 | h1
    · exact him_mem hI1_im ⟨hy014.1, h1⟩
    · rcases le_or_gt y 2 with h2 | h2
      · exact him_mem hI2_im ⟨h1.le, h2⟩
      · rcases le_or_gt y 3 with h3 | h3
        · exact him_mem hI3_im ⟨h2.le, h3⟩
        · rcases le_or_gt y 4 with h4 | h4
          · exact him_mem hI4_im ⟨h3.le, h4⟩
          · exact him_mem hI0_im ⟨h4.le, hy014.2⟩
  · have : example26Map x ∈ example26Map '' I 4 := Set.mem_image_of_mem _ hx
    rw [hI4_im] at this; exact this.2

private noncomputable def example27Map (x : ℝ) : ℝ :=
  11 + clampRamp 0 2 x - 2 * clampRamp 2 3 x - 3 * clampRamp 3 5 x - 3 * clampRamp 5 6 x -
    3 * clampRamp 6 8 x - clampRamp 9 10 x + 4 * clampRamp 10 11 x + 3 * clampRamp 11 12 x

private lemma continuous_example27Map : Continuous example27Map := by
  unfold example27Map
  exact (((((((((continuous_const.add (continuous_clampRamp 0 2)).sub
    (continuous_const.mul (continuous_clampRamp 2 3))).sub
    (continuous_const.mul (continuous_clampRamp 3 5))).sub
    (continuous_const.mul (continuous_clampRamp 5 6))).sub
    (continuous_const.mul (continuous_clampRamp 6 8))).sub
    (continuous_clampRamp 9 10)).add
    (continuous_const.mul (continuous_clampRamp 10 11))).add
    (continuous_const.mul (continuous_clampRamp 11 12))))

/-- Concrete continuous five-interval covering family witnessing that `example27_periodicPt` and
`IsIntervalCovering` hold jointly on a non-degenerate family on $\mathbb{R}$. -/
theorem example27_witness :
    ∃ (I : Fin 5 → Set ℝ) (f : ℝ → ℝ),
      IsIntervalCovering I f ∧
      I 0 = Set.Icc 0 2 ∧ I 1 = Set.Icc 3 5 ∧ I 2 = Set.Icc 6 8 ∧
      I 3 = Set.Icc 9 10 ∧ I 4 = Set.Icc 11 12 ∧
      f '' I 0 = I 4 ∧ f '' I 1 = Set.Icc 7 10 ∧ f '' I 2 = Set.Icc 1 4 ∧
      f '' I 3 = Set.Icc 0 1 ∧ f '' I 4 = Set.Icc 4 7 ∧
      f 3 = 10 ∧ f 5 = 7 ∧ f 6 = 4 ∧ f 8 = 1 := by
  let I : Fin 5 → Set ℝ :=
    ![Set.Icc 0 2, Set.Icc 3 5, Set.Icc 6 8, Set.Icc 9 10, Set.Icc 11 12]
  have hf := continuous_example27Map
  have hI0_im : example27Map '' I 0 = I 4 := by
    change example27Map '' Set.Icc 0 2 = Set.Icc 11 12
    exact image_Icc_of_affine_ramp hf (u := 0) (v := 2) (y₀ := 11) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example27Map,
          clampRamp_of_le (by norm_num : (2 : ℝ) < 3) hx.2,
          clampRamp_of_le (by norm_num : (3 : ℝ) < 5) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (5 : ℝ) < 6) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (6 : ℝ) < 8) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (9 : ℝ) < 10) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (11 : ℝ) < 12) (hx.2.trans (by norm_num))]; ring)
      (by unfold example27Map clampRamp; norm_num)
      (by unfold example27Map clampRamp; norm_num)
  have hI1_im : example27Map '' I 1 = Set.Icc 7 10 := by
    change example27Map '' Set.Icc 3 5 = Set.Icc 7 10
    exact image_Icc_of_affine_ramp hf (u := 3) (v := 5) (y₀ := 10) (Δ := -3)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example27Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 2) ((by norm_num : (2 : ℝ) ≤ 3).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) hx.1,
          clampRamp_of_le (by norm_num : (5 : ℝ) < 6) hx.2,
          clampRamp_of_le (by norm_num : (6 : ℝ) < 8) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (9 : ℝ) < 10) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (11 : ℝ) < 12) (hx.2.trans (by norm_num))]; ring)
      (by unfold example27Map clampRamp; norm_num)
      (by unfold example27Map clampRamp; norm_num)
  have hI2_im : example27Map '' I 2 = Set.Icc 1 4 := by
    change example27Map '' Set.Icc 6 8 = Set.Icc 1 4
    exact image_Icc_of_affine_ramp hf (u := 6) (v := 8) (y₀ := 4) (Δ := -3)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example27Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 2) ((by norm_num : (2 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) ((by norm_num : (3 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (3 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) hx.1,
          clampRamp_of_le (by norm_num : (9 : ℝ) < 10) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (11 : ℝ) < 12) (hx.2.trans (by norm_num))]; ring)
      (by unfold example27Map clampRamp; norm_num)
      (by unfold example27Map clampRamp; norm_num)
  have hI3_im : example27Map '' I 3 = Set.Icc 0 1 := by
    change example27Map '' Set.Icc 9 10 = Set.Icc 0 1
    exact image_Icc_of_affine_ramp hf (u := 9) (v := 10) (y₀ := 1) (Δ := -1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example27Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 2) ((by norm_num : (2 : ℝ) ≤ 9).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) ((by norm_num : (3 : ℝ) ≤ 9).trans hx.1),
          clampRamp_of_ge (by norm_num : (3 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 9).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) ((by norm_num : (6 : ℝ) ≤ 9).trans hx.1),
          clampRamp_of_ge (by norm_num : (6 : ℝ) < 8) ((by norm_num : (8 : ℝ) ≤ 9).trans hx.1),
          clampRamp_of_le (by norm_num : (10 : ℝ) < 11) hx.2,
          clampRamp_of_le (by norm_num : (11 : ℝ) < 12) (hx.2.trans (by norm_num))]; ring)
      (by unfold example27Map clampRamp; norm_num)
      (by unfold example27Map clampRamp; norm_num)
  have hI4_im : example27Map '' I 4 = Set.Icc 4 7 := by
    change example27Map '' Set.Icc 11 12 = Set.Icc 4 7
    exact image_Icc_of_affine_ramp hf (u := 11) (v := 12) (y₀ := 4) (Δ := 3)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example27Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 2) ((by norm_num : (2 : ℝ) ≤ 11).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) ((by norm_num : (3 : ℝ) ≤ 11).trans hx.1),
          clampRamp_of_ge (by norm_num : (3 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 11).trans hx.1),
          clampRamp_of_ge (by norm_num : (5 : ℝ) < 6) ((by norm_num : (6 : ℝ) ≤ 11).trans hx.1),
          clampRamp_of_ge (by norm_num : (6 : ℝ) < 8) ((by norm_num : (8 : ℝ) ≤ 11).trans hx.1),
          clampRamp_of_ge (by norm_num : (9 : ℝ) < 10) ((by norm_num : (10 : ℝ) ≤ 11).trans hx.1),
          clampRamp_of_ge (by norm_num : (10 : ℝ) < 11) hx.1]; ring)
      (by unfold example27Map clampRamp; norm_num)
      (by unfold example27Map clampRamp; norm_num)
  refine ⟨I, example27Map, isIntervalCovering_iff.mpr ⟨hf, fun i ↦ ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, hI0_im, hI1_im, hI2_im, hI3_im, hI4_im,
    by unfold example27Map clampRamp; norm_num,
    by unfold example27Map clampRamp; norm_num,
    by unfold example27Map clampRamp; norm_num,
    by unfold example27Map clampRamp; norm_num⟩
  · fin_cases i <;> exact isClosedInterval_Icc (by norm_num)
  · intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    have him_mem : ∀ {j : Fin 5} {s : Set ℝ}, example27Map '' I j = s →
        y ∈ s → y ∈ example27Map '' ⋃ k, I k := fun hIm hys ↦ by
      rcases hIm ▸ hys with ⟨x, hx, rfl⟩
      exact ⟨x, Set.mem_iUnion.mpr ⟨_, hx⟩, rfl⟩
    fin_cases i
    · rcases le_or_gt y 1 with hy1 | hy1
      · exact him_mem hI3_im ⟨hi.1, hy1⟩
      · exact him_mem hI2_im ⟨hy1.le, by linarith [hi.2]⟩
    · rcases le_or_gt y 4 with hy4 | hy4
      · exact him_mem hI2_im ⟨by linarith [hi.1], hy4⟩
      · exact him_mem hI4_im ⟨hy4.le, by linarith [hi.2]⟩
    · rcases le_or_gt y 7 with hy7 | hy7
      · exact him_mem hI4_im ⟨by linarith [hi.1], hy7⟩
      · exact him_mem hI1_im ⟨hy7.le, by linarith [hi.2]⟩
    · exact him_mem hI1_im ⟨by linarith [hi.1], hi.2⟩
    · exact him_mem hI0_im hi

private noncomputable def example28Map (x : ℝ) : ℝ :=
  4 + 3 * clampRamp 0 1 x + 2 * clampRamp 2 3 x - 9 * clampRamp 3 4 x + clampRamp 4 5 x +
    clampRamp 6 7 x + clampRamp 8 9 x

private lemma continuous_example28Map : Continuous example28Map := by
  unfold example28Map
  exact (((((((continuous_const.add (continuous_const.mul (continuous_clampRamp 0 1))).add
    (continuous_const.mul (continuous_clampRamp 2 3))).sub
    (continuous_const.mul (continuous_clampRamp 3 4))).add
    (continuous_clampRamp 4 5)).add (continuous_clampRamp 6 7)).add (continuous_clampRamp 8 9)))

/-- Concrete continuous five-interval covering family witnessing that `example28_periodicPt` and
`IsIntervalCovering` hold jointly on a non-degenerate family on $\mathbb{R}$. -/
theorem example28_witness :
    ∃ (I : Fin 5 → Set ℝ) (f : ℝ → ℝ),
      IsIntervalCovering I f ∧
      (I 0 ∪ I 1 ⊆ f '' (I 2 ∪ I 3 ∪ I 4)) ∧
      (I 2 ∪ I 3 ∪ I 4 ⊆ f '' (I 0 ∪ I 1)) := by
  let I : Fin 5 → Set ℝ :=
    ![Set.Icc 0 1, Set.Icc 2 3, Set.Icc 4 5, Set.Icc 6 7, Set.Icc 8 9]
  have hf := continuous_example28Map
  have hI0_im : example28Map '' I 0 = Set.Icc 4 7 := by
    change example28Map '' Set.Icc 0 1 = Set.Icc 4 7
    exact image_Icc_of_affine_ramp hf (u := 0) (v := 1) (y₀ := 4) (Δ := 3)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example28Map,
          clampRamp_of_le (by norm_num : (2 : ℝ) < 3) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (3 : ℝ) < 4) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (4 : ℝ) < 5) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (6 : ℝ) < 7) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (8 : ℝ) < 9) (hx.2.trans (by norm_num))]; ring)
      (by unfold example28Map clampRamp; norm_num)
      (by unfold example28Map clampRamp; norm_num)
  have hI1_im : example28Map '' I 1 = Set.Icc 7 9 := by
    change example28Map '' Set.Icc 2 3 = Set.Icc 7 9
    exact image_Icc_of_affine_ramp hf (u := 2) (v := 3) (y₀ := 7) (Δ := 2)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example28Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 1) ((by norm_num : (1 : ℝ) ≤ 2).trans hx.1),
          clampRamp_of_le (by norm_num : (3 : ℝ) < 4) hx.2,
          clampRamp_of_le (by norm_num : (4 : ℝ) < 5) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (6 : ℝ) < 7) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (8 : ℝ) < 9) (hx.2.trans (by norm_num))]; ring)
      (by unfold example28Map clampRamp; norm_num)
      (by unfold example28Map clampRamp; norm_num)
  have hI2_im : example28Map '' I 2 = Set.Icc 0 1 := by
    change example28Map '' Set.Icc 4 5 = Set.Icc 0 1
    exact image_Icc_of_affine_ramp hf (u := 4) (v := 5) (y₀ := 0) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example28Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 1) ((by norm_num : (1 : ℝ) ≤ 4).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) ((by norm_num : (3 : ℝ) ≤ 4).trans hx.1),
          clampRamp_of_ge (by norm_num : (3 : ℝ) < 4) hx.1,
          clampRamp_of_le (by norm_num : (6 : ℝ) < 7) (hx.2.trans (by norm_num)),
          clampRamp_of_le (by norm_num : (8 : ℝ) < 9) (hx.2.trans (by norm_num))]; ring)
      (by unfold example28Map clampRamp; norm_num)
      (by unfold example28Map clampRamp; norm_num)
  have hI3_im : example28Map '' I 3 = Set.Icc 1 2 := by
    change example28Map '' Set.Icc 6 7 = Set.Icc 1 2
    exact image_Icc_of_affine_ramp hf (u := 6) (v := 7) (y₀ := 1) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example28Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 1) ((by norm_num : (1 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) ((by norm_num : (3 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (3 : ℝ) < 4) ((by norm_num : (4 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_ge (by norm_num : (4 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 6).trans hx.1),
          clampRamp_of_le (by norm_num : (8 : ℝ) < 9) (hx.2.trans (by norm_num))]; ring)
      (by unfold example28Map clampRamp; norm_num)
      (by unfold example28Map clampRamp; norm_num)
  have hI4_im : example28Map '' I 4 = Set.Icc 2 3 := by
    change example28Map '' Set.Icc 8 9 = Set.Icc 2 3
    exact image_Icc_of_affine_ramp hf (u := 8) (v := 9) (y₀ := 2) (Δ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx ↦ by
        simp only [example28Map,
          clampRamp_of_ge (by norm_num : (0 : ℝ) < 1) ((by norm_num : (1 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_ge (by norm_num : (2 : ℝ) < 3) ((by norm_num : (3 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_ge (by norm_num : (3 : ℝ) < 4) ((by norm_num : (4 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_ge (by norm_num : (4 : ℝ) < 5) ((by norm_num : (5 : ℝ) ≤ 8).trans hx.1),
          clampRamp_of_ge (by norm_num : (6 : ℝ) < 7) ((by norm_num : (7 : ℝ) ≤ 8).trans hx.1)]
        ring)
      (by unfold example28Map clampRamp; norm_num)
      (by unfold example28Map clampRamp; norm_num)
  have hcov12 : I 0 ∪ I 1 ⊆ example28Map '' (I 2 ∪ I 3 ∪ I 4) := by
    rintro y (hy0 | hy1)
    · change y ∈ Set.Icc 0 1 at hy0
      rw [← hI2_im] at hy0
      rcases hy0 with ⟨x, hx, rfl⟩
      exact ⟨x, Or.inl (Or.inl hx), rfl⟩
    · change y ∈ Set.Icc 2 3 at hy1
      rw [← hI4_im] at hy1
      rcases hy1 with ⟨x, hx, rfl⟩
      exact ⟨x, Or.inr hx, rfl⟩
  have hcov345 : I 2 ∪ I 3 ∪ I 4 ⊆ example28Map '' (I 0 ∪ I 1) := by
    rintro y ((hy2 | hy3) | hy4)
    · change y ∈ Set.Icc 4 5 at hy2
      have hy' : y ∈ Set.Icc (4 : ℝ) 7 := Set.Icc_subset_Icc le_rfl (by norm_num) hy2
      rw [← hI0_im] at hy'
      rcases hy' with ⟨x, hx, rfl⟩
      exact ⟨x, Or.inl hx, rfl⟩
    · change y ∈ Set.Icc 6 7 at hy3
      have hy' : y ∈ Set.Icc (4 : ℝ) 7 := Set.Icc_subset_Icc (by norm_num) le_rfl hy3
      rw [← hI0_im] at hy'
      rcases hy' with ⟨x, hx, rfl⟩
      exact ⟨x, Or.inl hx, rfl⟩
    · change y ∈ Set.Icc 8 9 at hy4
      have hy' : y ∈ Set.Icc (7 : ℝ) 9 := Set.Icc_subset_Icc (by norm_num) le_rfl hy4
      rw [← hI1_im] at hy'
      rcases hy' with ⟨x, hx, rfl⟩
      exact ⟨x, Or.inr hx, rfl⟩
  refine ⟨I, example28Map, isIntervalCovering_iff.mpr ⟨hf, fun i ↦ ?_, ?_⟩, hcov12, hcov345⟩
  · fin_cases i <;> exact isClosedInterval_Icc (by norm_num)
  · intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    have hi_sub : y ∈ (I 0 ∪ I 1) ∪ (I 2 ∪ I 3 ∪ I 4) := by
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inl (Or.inl hi))
      · exact Or.inr (Or.inl (Or.inr hi))
      · exact Or.inr (Or.inr hi)
    rcases hi_sub with h12 | h345
    · obtain ⟨x, hx, rfl⟩ := hcov12 h12
      refine ⟨x, ?_, rfl⟩
      rcases hx with (hx2 | hx3) | hx4
      · exact Set.mem_iUnion.mpr ⟨2, hx2⟩
      · exact Set.mem_iUnion.mpr ⟨3, hx3⟩
      · exact Set.mem_iUnion.mpr ⟨4, hx4⟩
    · obtain ⟨x, hx, rfl⟩ := hcov345 h345
      refine ⟨x, ?_, rfl⟩
      rcases hx with hx0 | hx1
      · exact Set.mem_iUnion.mpr ⟨0, hx0⟩
      · exact Set.mem_iUnion.mpr ⟨1, hx1⟩

end Papers.arxiv_2205_07225
