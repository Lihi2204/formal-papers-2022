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

public import PaperLib.Dynamics.PeriodicPts.CompactIterateStability
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2205_07225.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discretization of Interval Covering Families and Reduction to Transitive Permutations

This module formalizes Section 3 of Yihan Wang's preprint (`arXiv:2205.07225v1`), connecting the
continuous interval covering problem to finite set-valued covering maps and transitive permutations,
formalized under standard Lean axioms:

1. **$C^0$-perturbation stability**: `exists_uniform_delta_no_periodicPt_le` and
   `exists_c0Ball_no_periodicPt_le` prove that absence of periodic points of period $\le k$ on
   $\bigcup_i I_i$ persists under sufficiently small $C^0$ perturbations.
2. **Discretization theorem**: `intervalCoveringConjecture_of_discreteCoveringConjecture` proves
   `DiscreteCoveringConjecture → IntervalCoveringConjecture` by reducing to disjoint ordered
   intervals, stabilizing endpoint orbits, perturbing on the stabilized grid via tent maps, and
   extracting an elementary subinterval covering map.
3. **Transitive-permutation reduction**: `TransitivePermCoveringConjecture` and
   `discreteCoveringConjecture_iff_transitivePermCoveringConjecture` establish equivalence between
   the discrete covering conjecture and its restriction to transitive permutations.
4. **Concrete $10$-piece example**: `example33Map`, `example33Partition`, `example33Perm`,
   `example33Embed`, `example33Perm_return`, and `example33Map_return` verify the $10$-piece
   example, its $S_9$ reduction, and its $4$-step return property.

## Main declarations

- `Papers.arxiv_2205_07225.exists_uniform_delta_no_periodicPt_le`,
  `Papers.arxiv_2205_07225.exists_c0Ball_no_periodicPt_le`
- `Papers.arxiv_2205_07225.intervalCoveringConjecture_of_discreteCoveringConjecture`
- `Papers.arxiv_2205_07225.TransitivePermCoveringConjecture`,
  `Papers.arxiv_2205_07225.discreteCoveringConjecture_iff_transitivePermCoveringConjecture`
- `Papers.arxiv_2205_07225.example33Map`, `Papers.arxiv_2205_07225.example33Partition`,
  `Papers.arxiv_2205_07225.example33Perm`, `Papers.arxiv_2205_07225.example33Embed`,
  `Papers.arxiv_2205_07225.isDiscreteSurjective_example33Map`,
  `Papers.arxiv_2205_07225.isContiguousPartition_example33Partition`,
  `Papers.arxiv_2205_07225.example33Partition_blocks`,
  `Papers.arxiv_2205_07225.isTransitivePerm_example33Perm`,
  `Papers.arxiv_2205_07225.example33Perm_return`,
  `Papers.arxiv_2205_07225.example33Map_return`

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 3, Lemma 3.1: `exists_uniform_delta_no_periodicPt_le`, `exists_c0Ball_no_periodicPt_le`.
  - Section 1, Theorem 1.5 & Section 3: `intervalCoveringConjecture_of_discreteCoveringConjecture`.
  - Section 3, Proposition 3.2: `TransitivePermCoveringConjecture`,
    `discreteCoveringConjecture_iff_transitivePermCoveringConjecture`.
  - Section 3, Example 3.3: `example33Map`, `example33Partition`, `example33Perm`,
    `example33Embed`, `isDiscreteSurjective_example33Map`,
    `isContiguousPartition_example33Partition`, `example33Partition_blocks`,
    `isTransitivePerm_example33Perm`, `example33Perm_return`, `example33Map_return`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

open PaperLib

/-! ### 1. C⁰-perturbation stability of period-free covering families -/

/-- If a continuous interval covering family $(I_0, \dots, I_{k-1}; f)$ has no periodic point of
period $1 \le l \le k$ in $\bigcup_i I_i$, then there exists $\delta > 0$ such that every map
$g : \mathbb{R} \to \mathbb{R}$ with $|g(x) - f(x)| < \delta$ everywhere also has no periodic
point of period $1 \le l \le k$ in $\bigcup_i I_i$. -/
theorem exists_uniform_delta_no_periodicPt_le {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (hI : IsIntervalCovering I f)
    (hno : ∀ x ∈ ⋃ i, I i, ∀ l, 1 ≤ l → l ≤ k → f^[l] x ≠ x) :
    ∃ δ > 0, ∀ g : ℝ → ℝ, (∀ x, |g x - f x| < δ) →
      ∀ x ∈ ⋃ i, I i, ∀ l, 1 ≤ l → l ≤ k → g^[l] x ≠ x := by
  let U : Set ℝ := ⋃ i, I i
  have hU_comp : IsCompact U := isCompact_iUnion fun i ↦ (hI.isClosedInterval i).isCompact
  have hcont_iter : ∀ l ∈ Finset.Icc 1 k, ContinuousOn (f^[l]) U :=
    fun l _ ↦ (hI.continuous.iterate l).continuousOn
  have hdisj : (⋃ l ∈ Finset.Icc 1 k, Function.fixedPoints (f^[l])) ∩ U = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hxPer, hxU⟩
    rcases Set.mem_iUnion₂.mp hxPer with ⟨l, hl, hfl⟩
    rw [Finset.mem_Icc] at hl; exact hno x hxU l hl.1 hl.2 hfl
  obtain ⟨ε, hε_pos, hε⟩ :=
    Dynamics.exists_pos_le_norm_sub_iterate_Icc_of_disjoint hU_comp hcont_iter hdisj
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Dynamics.exists_pos_forall_Icc_norm_iterate_sub_lt hI.continuous hU_comp k hε_pos
  refine ⟨δ, hδ_pos, fun g hg x hx l hl1 hlk hgl ↦ ?_⟩
  have hg_norm : ∀ y, ‖g y - f y‖ < δ := fun y ↦ by simpa [Real.norm_eq_abs] using hg y
  have hl_mem : l ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hl1, hlk⟩
  have hlt := hδ g hg_norm l hl_mem x hx; have hge := hε l hl_mem x hx
  rw [hgl] at hlt; exact lt_irrefl _ (lt_of_lt_of_le hlt hge)

/-- Bridge to `Dynamics.c0Ball`: under the hypotheses of `exists_uniform_delta_no_periodicPt_le`,
there exists $\delta > 0$ such that every continuous map $g \in \mathrm{c0Ball}\ f\ \delta$ has no
periodic point of period $1 \le l \le k$ in $\bigcup_i I_i$. -/
theorem exists_c0Ball_no_periodicPt_le {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (hI : IsIntervalCovering I f)
    (hno : ∀ x ∈ ⋃ i, I i, ∀ l, 1 ≤ l → l ≤ k → f^[l] x ≠ x) :
    ∃ δ > 0, ∀ g ∈ Dynamics.c0Ball f δ,
      ∀ x ∈ ⋃ i, I i, ∀ l, 1 ≤ l → l ≤ k → g^[l] x ≠ x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_uniform_delta_no_periodicPt_le hI hno
  refine ⟨δ, hδ_pos, fun g hg x hx l hl1 hlk ↦ ?_⟩
  rw [Dynamics.mem_c0Ball] at hg
  exact hδ g (fun y ↦ by simpa [Real.norm_eq_abs] using hg.2 y) x hx l hl1 hlk

/-! ### 2. Discretization theorem: discrete covering implies interval covering -/

private theorem exists_fixedPt_of_Icc_subset_image_continuous {a b : ℝ} {h : ℝ → ℝ}
    (hab : a ≤ b) (hh : Continuous h) (hsub : Set.Icc a b ⊆ h '' Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, h x = x := by
  obtain ⟨xa, hxa, _⟩ := hsub (Set.left_mem_Icc.mpr hab)
  obtain ⟨xb, hxb, _⟩ := hsub (Set.right_mem_Icc.mpr hab)
  let φ : ℝ → ℝ := fun x ↦ h x - x; have hφ : Continuous φ := hh.sub continuous_id
  have hφa : φ xa ≤ 0 := by change h xa - xa ≤ 0; linarith [hxa.1]
  have hφb : 0 ≤ φ xb := by change 0 ≤ h xb - xb; linarith [hxb.2]
  have hzero : ∃ x ∈ Set.Icc a b, φ x = 0 := by
    rcases le_total xa xb with hle | hle
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hle hφ.continuousOn ⟨hφa, hφb⟩
      exact ⟨x, ⟨hxa.1.trans hx.1, hx.2.trans hxb.2⟩, hx0⟩
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle hφ.continuousOn ⟨hφa, hφb⟩
      exact ⟨x, ⟨hxb.1.trans hx.1, hx.2.trans hxa.2⟩, hx0⟩
  rcases hzero with ⟨x, hx, hx0⟩; exact ⟨x, hx, by change h x - x = 0 at hx0; linarith⟩

private theorem image_Icc_eq_Icc {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ} (hf : Continuous f) :
    f '' Set.Icc u v = Set.Icc (sInf (f '' Set.Icc u v)) (sSup (f '' Set.Icc u v)) := by
  let S := f '' Set.Icc u v
  have hne : S.Nonempty := (Set.nonempty_Icc.mpr huv).image f
  have hcomp : IsCompact S := isCompact_Icc.image hf
  have hord : S.OrdConnected := (isPreconnected_Icc.image f hf.continuousOn).ordConnected
  exact Set.Subset.antisymm (fun y hy ↦ ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩)
    (hord.out (hcomp.isClosed.csInf_mem hne hcomp.bddBelow)
      (hcomp.isClosed.csSup_mem hne hcomp.bddAbove))

private theorem isClosedInterval_union_of_nonempty_inter {s t : Set ℝ}
    (hs : IsClosedInterval s) (ht : IsClosedInterval t) (hne : (s ∩ t).Nonempty) :
    IsClosedInterval (s ∪ t) := by
  rw [isClosedInterval_iff] at hs ht ⊢
  rcases hs with ⟨a₁, b₁, _, rfl⟩; rcases ht with ⟨a₂, b₂, _, rfl⟩
  rcases hne with ⟨z, ⟨hz₁a, hz₁b⟩, ⟨hz₂a, hz₂b⟩⟩
  refine ⟨min a₁ a₂, max b₁ b₂,
    le_trans (min_le_left _ _) (hz₁a.trans (hz₁b.trans (le_max_left _ _))), ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_Icc]; constructor
  · rintro (⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩)
    · exact ⟨(min_le_left _ _).trans hx₁, hx₂.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans hx₁, hx₂.trans (le_max_right _ _)⟩
  · rintro ⟨hmin, hmax⟩; rcases le_total x z with hxz | hzx
    · rcases le_total a₁ a₂ with ha | ha
      · rw [min_eq_left ha] at hmin; exact Or.inl ⟨hmin, hxz.trans hz₁b⟩
      · rw [min_eq_right ha] at hmin; exact Or.inr ⟨hmin, hxz.trans hz₂b⟩
    · rcases le_total b₁ b₂ with hb | hb
      · rw [max_eq_right hb] at hmax; exact Or.inr ⟨hz₂a.trans hzx, hmax⟩
      · rw [max_eq_left hb] at hmax; exact Or.inl ⟨hz₁a.trans hzx, hmax⟩

private theorem Icc_subset_closure_diff_finite {a b : ℝ} (hab : a < b) {T : Set ℝ}
    (hT : T.Finite) : Set.Icc a b ⊆ closure (Set.Icc a b \ T) := by
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  have huv : max a (x - ε) < min b (x + ε) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  rcases ((Set.Ioo_infinite huv).sdiff hT).nonempty with ⟨y, ⟨hyu, hyv⟩, hyT⟩
  refine ⟨y, ⟨⟨(le_max_left a (x - ε)).trans hyu.le,
    hyv.le.trans (min_le_left b (x + ε))⟩, hyT⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hyv.trans_le (min_le_right b (x + ε))],
    by linarith [(le_max_right a (x - ε)).trans_lt hyu]⟩

private theorem exists_stabilizing_step_of_isCompact {U : Set ℝ} (hU : IsCompact U)
    (M : ℕ → Finset ℝ) (hmono : ∀ t, M t ⊆ M (t + 1)) (hsub : ∀ t x, x ∈ M t → x ∈ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, 2 ≤ N ∧ ∀ y ∈ M N \ M (N - 1), ∃ z ∈ M (N - 1), |y - z| < δ / 2 := by
  have hmono_le : ∀ {s t : ℕ}, s ≤ t → M s ⊆ M t := fun hst ↦ by
    induction hst with | refl => exact Finset.Subset.rfl | step _ ih => exact ih.trans (hmono _)
  by_contra hcontra; push Not at hcontra
  choose y hy_mem hy_dist using fun t : ℕ ↦ by
    simpa [Nat.add_sub_cancel] using hcontra (t + 2) (by omega)
  obtain ⟨_, _, φ, hφ, htend⟩ := hU.tendsto_subseq (fun t ↦ hsub (t + 2) _ (hy_mem t).1)
  have hcauchy := htend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N₀, hN₀⟩ := hcauchy (δ / 2) (half_pos hδ)
  have hdist_lt := hN₀ (N₀ + 1) (Nat.le_succ N₀) N₀ le_rfl
  have hφ_lt : φ N₀ < φ (N₀ + 1) := hφ (Nat.lt_succ_self N₀)
  have hdist_ge := hy_dist (φ (N₀ + 1)) (y (φ N₀)) (hmono_le (by omega) (hy_mem (φ N₀)).1)
  rw [Real.dist_eq] at hdist_lt; dsimp only [Function.comp_apply] at hdist_lt; linarith

private theorem exists_continuous_ext_abs_lt (A : Finset ℝ) (g₀ : ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg₀ : ∀ x, |g₀ x| < δ / 2) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ p ∈ A, g p = g₀ p) ∧ (∀ x, |g x| < δ) := by
  classical
  let D : Finset ℝ := A.offDiag.image (fun pq ↦ |pq.1 - pq.2|)
  let η : ℝ := if hD : D.Nonempty then D.min' hD / 3 else 1
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs with hD
    · have hD_pos : 0 < D.min' hD := (Finset.lt_min'_iff _ _).mpr fun d hd ↦ by
        rcases Finset.mem_image.mp hd with ⟨pq, hpq, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hpq).2.2)
      linarith
    · norm_num
  have hη_sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 3 * η ≤ |p - q| := fun p hp q hq hpq ↦ by
    have hmem_D : |p - q| ∈ D :=
      Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩
    have hD : D.Nonempty := ⟨|p - q|, hmem_D⟩
    have hη_eq : η = D.min' hD / 3 := by dsimp [η]; split_ifs; rfl
    linarith [Finset.min'_le D |p - q| hmem_D]
  let tent : ℝ → ℝ → ℝ := fun p x ↦ max 0 (1 - |x - p| / η)
  let g : ℝ → ℝ := fun x ↦ ∑ p ∈ A, g₀ p * tent p x
  have htent_cont : ∀ p : ℝ, Continuous (fun x ↦ g₀ p * tent p x) := fun p ↦
    continuous_const.mul (continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const η)))
  have hg_cont : Continuous g := by
    suffices ∀ S : Finset ℝ, Continuous (fun x ↦ ∑ p ∈ S, g₀ p * tent p x) from this A
    intro S; induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert p s hps ih => simp_rw [Finset.sum_insert hps]; exact (htent_cont p).add ih
  have htent_nonneg : ∀ p x, 0 ≤ tent p x := fun p x ↦ le_max_left 0 _
  have htent_le_one : ∀ p x, tent p x ≤ 1 := fun p x ↦
    max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (x - p)) hη_pos.le])
  have htent_self : ∀ p, tent p p = 1 := fun p ↦ by simp [tent]
  have htent_ne_zero : ∀ {p x}, tent p x ≠ 0 → |x - p| < η := fun {p x} hne ↦ by
    have h1 : 0 < 1 - |x - p| / η := by
      by_contra hle; push Not at hle; exact hne (max_eq_left hle)
    rwa [sub_pos, div_lt_one hη_pos] at h1
  have htent_unique : ∀ {p q x}, p ∈ A → q ∈ A → tent p x ≠ 0 → tent q x ≠ 0 → p = q := by
    intro p q x hp hq hpx hqx; by_contra hpq
    have htri : |p - q| ≤ |x - p| + |x - q| := by
      rw [show p - q = -(x - p) + (x - q) by ring]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [htent_ne_zero hpx, htent_ne_zero hqx, hη_sep p hp q hq hpq]
  refine ⟨g, hg_cont, ?_, ?_⟩
  · intro p hp
    have hsingle : g p = g₀ p * tent p p := Finset.sum_eq_single p (fun q hq hqp ↦ by
      have hzero : tent q p = 0 := by
        by_contra hne; exact hqp (htent_unique hq hp hne (by rw [htent_self]; norm_num))
      rw [hzero, mul_zero]) (fun hnot ↦ False.elim (hnot hp))
    rw [hsingle, htent_self, mul_one]
  · intro x; by_cases hex : ∃ p ∈ A, tent p x ≠ 0
    · rcases hex with ⟨p, hp, hpx⟩
      have hsingle : g x = g₀ p * tent p x := Finset.sum_eq_single p (fun q hq hqp ↦ by
        have hzero : tent q x = 0 := by
          by_contra hne; exact hqp (htent_unique hq hp hne hpx)
        rw [hzero, mul_zero]) (fun hnot ↦ False.elim (hnot hp))
      rw [hsingle, abs_mul, abs_of_nonneg (htent_nonneg p x)]
      have := mul_le_mul_of_nonneg_left (htent_le_one p x) (abs_nonneg (g₀ p)); linarith [hg₀ p]
    · push Not at hex; dsimp [g]
      rw [Finset.sum_eq_zero (fun p hp ↦ by rw [hex p hp, mul_zero]), abs_zero]; exact hδ

private theorem exists_adj_step_bracket {r : ℕ} (h : Fin (r + 1) → ℝ) {L R : ℝ} (hLR : L < R)
    (havoid : ∀ u : Fin (r + 1), h u ≤ L ∨ R ≤ h u) {u₁ u₂ : Fin (r + 1)}
    (hu₁ : h u₁ ≤ L) (hu₂ : R ≤ h u₂) :
    ∃ t : Fin r, (h t.castSucc ≤ L ∧ R ≤ h t.succ) ∨ (h t.succ ≤ L ∧ R ≤ h t.castSucc) := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · let S := Finset.univ.filter (fun u : Fin (r + 1) ↦ u ≤ u₂ ∧ h u ≤ L)
    have hS : S.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le, hu₁⟩⟩
    let u₀ := S.max' hS
    have hu₀_mem : u₀ ∈ S := S.max'_mem hS; rw [Finset.mem_filter] at hu₀_mem
    have hu₀_ne : u₀ ≠ u₂ := fun heq ↦ by rw [heq] at hu₀_mem; linarith
    have hu₀_lt : u₀ < u₂ := lt_of_le_of_ne hu₀_mem.2.1 hu₀_ne
    have hu₀_val_lt : u₀.1 < u₂.1 := hu₀_lt
    let t : Fin r := ⟨u₀.1, by have := Nat.lt_succ_iff.mp u₂.isLt; omega⟩
    have hcast : t.castSucc = u₀ := Fin.ext rfl
    have hnot : ¬ h t.succ ≤ L := fun hle ↦ by
      have hle_max : t.succ ≤ u₀ := S.le_max' t.succ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp [t]; omega), hle⟩)
      rw [← hcast] at hle_max; exact (not_le_of_gt Fin.castSucc_lt_succ) hle_max
    exact ⟨t, Or.inl ⟨hcast ▸ hu₀_mem.2.2, (havoid t.succ).resolve_left hnot⟩⟩
  · linarith
  · let S := Finset.univ.filter (fun u : Fin (r + 1) ↦ u₂ ≤ u ∧ h u ≤ L)
    have hS : S.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le, hu₁⟩⟩
    let u₀ := S.min' hS
    have hu₀_mem : u₀ ∈ S := S.min'_mem hS; rw [Finset.mem_filter] at hu₀_mem
    have hu₀_ne : u₂ ≠ u₀ := fun heq ↦ by rw [← heq] at hu₀_mem; linarith
    have hu₀_gt : u₂ < u₀ := lt_of_le_of_ne hu₀_mem.2.1 hu₀_ne
    have hu₀_val_gt : u₂.1 < u₀.1 := hu₀_gt
    let t : Fin r := ⟨u₀.1 - 1, by have := u₀.isLt; omega⟩
    have hsucc : t.succ = u₀ := Fin.ext (by dsimp [t]; omega)
    have hnot : ¬ h t.castSucc ≤ L := fun hle ↦ by
      have hmin_le : u₀ ≤ t.castSucc := S.min'_le t.castSucc (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp [t]; omega), hle⟩)
      rw [← hsucc] at hmin_le; exact (not_le_of_gt Fin.castSucc_lt_succ) hmin_le
    exact ⟨t, Or.inr ⟨hsucc ▸ hu₀_mem.2.2, (havoid t.castSucc).resolve_left hnot⟩⟩

private def realHull {n : ℕ} (L R : Fin n → ℝ) (B : Finset (Fin n)) : Set ℝ :=
  if hB : B.Nonempty then Set.Icc (L (B.min' hB)) (R (B.max' hB)) else ∅

private theorem realHull_of_nonempty {n : ℕ} {L R : Fin n → ℝ} {B : Finset (Fin n)}
    (hB : B.Nonempty) : realHull L R B = Set.Icc (L (B.min' hB)) (R (B.max' hB)) := by
  dsimp [realHull]; split_ifs; rfl

private theorem realHull_iterate_convStep_subset {n : ℕ} {L R : Fin n → ℝ}
    (hLR_mono : ∀ ⦃q₁ q₂ : Fin n⦄, q₁ ≤ q₂ → L q₁ ≤ L q₂ ∧ R q₁ ≤ R q₂)
    (hLR_le : ∀ q, L q ≤ R q) {F : Fin n → Finset (Fin n)} {f1 : ℝ → ℝ}
    (hf1 : Continuous f1)
    (hF_spec : ∀ q q', q' ∈ F q → Set.Icc (L q') (R q') ⊆ f1 '' Set.Icc (L q) (R q))
    (B : Finset (Fin n)) (m : ℕ) :
    realHull L R ((convStep F)^[m] B) ⊆ f1^[m] '' realHull L R B := by
  classical
  have hstep : ∀ D : Finset (Fin n), realHull L R (convStep F D) ⊆ f1 '' realHull L R D := by
    intro D; by_cases hCD : (convStep F D).Nonempty
    · have hC : (D.biUnion F).Nonempty := nonempty_discreteHull_iff.mp (by rwa [← convStep_def])
      have hD : D.Nonempty := by
        rcases hC with ⟨_, hy⟩; rcases Finset.mem_biUnion.mp hy with ⟨d, hd, _⟩; exact ⟨d, hd⟩
      rw [realHull_of_nonempty hCD, realHull_of_nonempty hD]
      have hq_min : (convStep F D).min' hCD ∈ discreteHull (D.biUnion F) :=
        convStep_def F D ▸ (convStep F D).min'_mem hCD
      have hq_max : (convStep F D).max' hCD ∈ discreteHull (D.biUnion F) :=
        convStep_def F D ▸ (convStep F D).max'_mem hCD
      rcases mem_discreteHull_iff.mp hq_min with ⟨c₁, hc₁, _, _, hc₁_le, _⟩
      rcases mem_discreteHull_iff.mp hq_max with ⟨_, _, c₂, hc₂, _, hc₂_ge⟩
      rcases Finset.mem_biUnion.mp hc₁ with ⟨q₁, hq₁, hc₁F⟩
      rcases Finset.mem_biUnion.mp hc₂ with ⟨q₂, hq₂, hc₂F⟩
      have hLc₁ := Set.image_mono (Set.Icc_subset_Icc (hLR_mono (D.min'_le q₁ hq₁)).1
        (hLR_mono (D.le_max' q₁ hq₁)).2) (hF_spec q₁ c₁ hc₁F (Set.left_mem_Icc.mpr (hLR_le c₁)))
      have hRc₂ := Set.image_mono (Set.Icc_subset_Icc (hLR_mono (D.min'_le q₂ hq₂)).1
        (hLR_mono (D.le_max' q₂ hq₂)).2) (hF_spec q₂ c₂ hc₂F (Set.right_mem_Icc.mpr (hLR_le c₂)))
      have hord : (f1 '' Set.Icc (L (D.min' hD)) (R (D.max' hD))).OrdConnected :=
        (isPreconnected_Icc.image f1 hf1.continuousOn).ordConnected
      exact (Set.Icc_subset_Icc (hLR_mono hc₁_le).1 (hLR_mono hc₂_ge).2).trans (hord.out hLc₁ hRc₂)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCD]; simp [realHull]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ']
    exact (hstep _).trans (by rw [Set.image_comp]; exact Set.image_mono ih)

private theorem exists_periodicPt_ordered_covering (hdisc : DiscreteCoveringConjecture)
    {k : ℕ} (hk : 1 ≤ k) (a b : Fin k → ℝ) (hab : ∀ i, a i < b i)
    (hgap : ∀ ⦃i j : Fin k⦄, i < j → b i < a j) {f : ℝ → ℝ}
    (hcov : IsIntervalCovering (fun i ↦ Set.Icc (a i) (b i)) f) :
    ∃ x₀ ∈ ⋃ i, Set.Icc (a i) (b i), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  classical
  by_contra hno_ex; push Not at hno_ex
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_uniform_delta_no_periodicPt_le hcov
    (fun x hx l hl1 hlk hfix ↦ hno_ex x hx l hl1 hlk hfix)
  let U : Set ℝ := ⋃ i, Set.Icc (a i) (b i)
  have hU_comp : IsCompact U := isCompact_iUnion fun _ ↦ isCompact_Icc
  let uImg := fun i ↦ sInf (f '' Set.Icc (a i) (b i))
  let vImg := fun i ↦ sSup (f '' Set.Icc (a i) (b i))
  have hImg_eq : ∀ i, f '' Set.Icc (a i) (b i) = Set.Icc (uImg i) (vImg i) :=
    fun i ↦ image_Icc_eq_Icc (hab i).le hcov.continuous
  let α : Fin k → Fin k → ℝ := fun i m ↦ max (a m) (uImg i)
  let β : Fin k → Fin k → ℝ := fun i m ↦ min (b m) (vImg i)
  have hK_eq : ∀ i m, Set.Icc (a m) (b m) ∩ (f '' Set.Icc (a i) (b i)) =
      Set.Icc (α i m) (β i m) := fun i m ↦ by rw [hImg_eq i, Set.Icc_inter_Icc]
  have hw_ex : ∀ i m : Fin k, ∃ u v, u ∈ Set.Icc (a i) (b i) ∧ v ∈ Set.Icc (a i) (b i) ∧
      (α i m ≤ β i m → f u = α i m) ∧ (α i m ≤ β i m → f v = β i m) := fun i m ↦ by
    by_cases h : α i m ≤ β i m
    · rcases (hK_eq i m ▸ Set.left_mem_Icc.mpr h).2 with ⟨u, huI, hfu⟩
      rcases (hK_eq i m ▸ Set.right_mem_Icc.mpr h).2 with ⟨v, hvI, hfv⟩
      exact ⟨u, v, huI, hvI, fun _ ↦ hfu, fun _ ↦ hfv⟩
    · exact ⟨a i, b i, Set.left_mem_Icc.mpr (hab i).le, Set.right_mem_Icc.mpr (hab i).le,
        fun hle ↦ False.elim (h hle), fun hle ↦ False.elim (h hle)⟩
  choose wMin wMax hwMin_mem hwMax_mem hwMin_eq hwMax_eq using hw_ex
  let M₀ : Finset ℝ := (Finset.univ.image a) ∪ (Finset.univ.image b) ∪
    (Finset.univ.biUnion fun i ↦ Finset.univ.image (wMin i)) ∪
    (Finset.univ.biUnion fun i ↦ Finset.univ.image (wMax i))
  let M : ℕ → Finset ℝ := Nat.rec M₀ (fun _ S ↦ S ∪ (S.image f).filter (fun y ↦ y ∈ U))
  have hM_mono : ∀ t, M t ⊆ M (t + 1) := fun t _ hx ↦ Finset.mem_union_left _ hx
  have hM_mono_le : ∀ {s t}, s ≤ t → M s ⊆ M t := fun hst ↦ by
    induction hst with | refl => exact Finset.Subset.rfl | step _ ih => exact ih.trans (hM_mono _)
  have hM_sub : ∀ t x, x ∈ M t → x ∈ U := fun t ↦ by
    induction t with
    | zero =>
      intro x hx; change x ∈ M₀ at hx
      simp only [M₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at hx
      rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, m, rfl⟩) | ⟨i, m, rfl⟩)
      · exact Set.mem_iUnion.mpr ⟨i, Set.left_mem_Icc.mpr (hab i).le⟩
      · exact Set.mem_iUnion.mpr ⟨i, Set.right_mem_Icc.mpr (hab i).le⟩
      · exact Set.mem_iUnion.mpr ⟨i, hwMin_mem i m⟩
      · exact Set.mem_iUnion.mpr ⟨i, hwMax_mem i m⟩
    | succ t ih =>
      intro x hx; change x ∈ M t ∪ ((M t).image f).filter (fun y ↦ y ∈ U) at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ih x hx
      · exact (Finset.mem_filter.mp hx).2
  obtain ⟨N, hN2, hN_stab⟩ := exists_stabilizing_step_of_isCompact hU_comp M hM_mono hM_sub hδ_pos
  let A : Finset ℝ := M (N - 1); let A_prev : Finset ℝ := M (N - 2)
  have hM0_sub_prev : M 0 ⊆ A_prev := hM_mono_le (Nat.zero_le _)
  have hM1_sub_A : M 1 ⊆ A := hM_mono_le (show 1 ≤ N - 1 by omega)
  have hprev_sub_A : A_prev ⊆ A := hM_mono_le (show N - 2 ≤ N - 1 by omega)
  have g₀_ex : ∀ x : ℝ, ∃ v : ℝ, |v| < δ / 2 ∧
      (x ∈ A_prev ∨ f x ∉ U ∨ f x ∈ A → v = 0) ∧ (x ∈ A → f x ∈ U → f x + v ∈ A) := fun x ↦ by
    by_cases hcond : x ∈ A ∧ x ∉ A_prev ∧ f x ∈ U ∧ f x ∉ A
    · have hfx_MN : f x ∈ M N := by
        rw [show N = (N - 1) + 1 by omega]
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hcond.1, hcond.2.2.1⟩)
      obtain ⟨z, hzA, hz_lt⟩ := hN_stab (f x) (Finset.mem_sdiff.mpr ⟨hfx_MN, hcond.2.2.2⟩)
      exact ⟨z - f x, by rwa [abs_sub_comm], fun hor ↦ False.elim (by
        rcases hor with h1 | h2 | h3 <;> [exact hcond.2.1 h1; exact h2 hcond.2.2.1;
          exact hcond.2.2.2 h3]), fun _ _ ↦ by simpa [sub_eq_add_neg] using hzA⟩
    · refine ⟨0, by simpa using half_pos hδ_pos, fun _ ↦ rfl, fun hxA hfxU ↦ ?_⟩
      rw [add_zero]
      by_cases hxprev : x ∈ A_prev
      · change f x ∈ M (N - 1); rw [show N - 1 = (N - 2) + 1 by omega]
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hxprev, hfxU⟩)
      · by_contra hfx_notA; exact hcond ⟨hxA, hxprev, hfxU, hfx_notA⟩
  choose g₀ hg₀_abs hg₀_zero hg₀_step using g₀_ex
  obtain ⟨g, hg_cont, hg_eq, hg_abs⟩ := exists_continuous_ext_abs_lt A g₀ hδ_pos hg₀_abs
  let f1 : ℝ → ℝ := fun x ↦ f x + g x
  have hf1_cont : Continuous f1 := hcov.continuous.add hg_cont
  have hf1_no := hδ f1 (fun x ↦ by simpa [f1] using hg_abs x)
  have hf1_M0 : ∀ x ∈ M 0, f1 x = f x := fun x hx ↦ by
    simp [f1, hg_eq x (hprev_sub_A (hM0_sub_prev hx)), hg₀_zero x (Or.inl (hM0_sub_prev hx))]
  have hf1_A : ∀ x ∈ A, f1 x ∈ U → f1 x ∈ A := fun x hxA hfxU ↦ by
    have hfx_origU : f x ∈ U := by
      by_contra hnotU
      exact hnotU ((by simp [f1, hg_eq x hxA, hg₀_zero x (Or.inr (Or.inl hnotU))] : f1 x = f x)
        ▸ hfxU)
    simpa [f1, hg_eq x hxA] using hg₀_step x hxA hfx_origU
  let S_sub : Fin k → Finset ℝ := fun m ↦ A.filter (fun x ↦ x ∈ Set.Icc (a m) (b m))
  have hS_ab : ∀ m : Fin k, a m ∈ S_sub m ∧ b m ∈ S_sub m := fun m ↦
    ⟨Finset.mem_filter.mpr ⟨hprev_sub_A (hM0_sub_prev (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem a (Finset.mem_univ m)))))),
        Set.left_mem_Icc.mpr (hab m).le⟩,
      Finset.mem_filter.mpr ⟨hprev_sub_A (hM0_sub_prev (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem b (Finset.mem_univ m)))))),
        Set.right_mem_Icc.mpr (hab m).le⟩⟩
  have hS_card : ∀ m : Fin k, 2 ≤ (S_sub m).card := fun m ↦ by
    have hpair : ({a m, b m} : Finset ℝ) ⊆ S_sub m := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (hS_ab m).1
      · rw [Finset.mem_singleton.mp hx']; exact (hS_ab m).2
    simpa [Finset.card_pair (ne_of_lt (hab m))] using Finset.card_le_card hpair
  let r : Fin k → ℕ := fun m ↦ (S_sub m).card - 1
  have hr_pos : ∀ m : Fin k, 1 ≤ r m := fun m ↦ by have := hS_card m; dsimp [r]; omega
  let z : ∀ m : Fin k, Fin (r m + 1) ≃o S_sub m :=
    fun m ↦ (S_sub m).orderIsoOfFin (by have := hS_card m; dsimp [r]; omega)
  let cut : Fin (k + 1) → ℕ := fun j ↦ ∑ m : Fin k, if m.1 < j.1 then r m else 0
  have hcut_zero : cut 0 = 0 := by simp [cut]
  have hcut_succ : ∀ j : Fin k, cut j.succ = cut j.castSucc + r j := fun j ↦ by
    dsimp [cut]
    have hsplit : (∑ m : Fin k, if m.1 < j.succ.1 then r m else 0) =
        ∑ m : Fin k, ((if m.1 < j.castSucc.1 then r m else 0) + (if m = j then r j else 0)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fin.val_succ, Fin.val_castSucc]; by_cases hm_eq : m = j
      · rw [hm_eq]; simp
      · have hiff : m.1 < j.1 + 1 ↔ m.1 < j.1 := by
          have : m.1 ≠ j.1 := fun h ↦ hm_eq (Fin.ext h); omega
        simp [hm_eq, hiff]
    rw [Fin.val_succ, Fin.val_castSucc] at hsplit
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hcut_mono : StrictMono cut :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by rw [hcut_succ j]; have := hr_pos j; omega
  let n : ℕ := cut (Fin.last k)
  have hn_pos : 1 ≤ n := by
    have hlt := hcut_mono (Fin.pos_iff_ne_zero.mpr (fun h0 ↦ by
      have hval : (Fin.last k).1 = (0 : Fin (k + 1)).1 := congrArg Fin.val h0
      rw [Fin.val_last, Fin.val_zero] at hval; omega))
    rwa [hcut_zero] at hlt
  let P : Fin k → Finset (Fin n) := partitionOfBounds (n := n) cut
  have hP : IsContiguousPartition P :=
    isContiguousPartition_partitionOfBounds hcut_mono hcut_zero rfl
  have blockBound : ∀ (m : Fin k) {q : Fin n}, q ∈ P m → q.1 - cut m.castSucc < r m := by
    intro m q hq; rw [mem_partitionOfBounds_iff] at hq; have := hcut_succ m; omega
  let L : Fin n → ℝ := fun q ↦ ∑ m : Fin k,
    if hq : q ∈ P m then (z m ⟨q.1 - cut m.castSucc, by have := blockBound m hq; omega⟩).1 else 0
  let R : Fin n → ℝ := fun q ↦ ∑ m : Fin k,
    if hq : q ∈ P m then (z m ⟨q.1 - cut m.castSucc + 1, by
      have := blockBound m hq; omega⟩).1 else 0
  have hL_at : ∀ {m : Fin k} {q : Fin n} (hq : q ∈ P m),
      L q = (z m ⟨q.1 - cut m.castSucc, by have := blockBound m hq; omega⟩).1 := by
    intro m q hq; dsimp [L]
    refine (Finset.sum_eq_single m (fun m' _ hm' ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))).trans (by simp [hq])
    have hnot : q ∉ P m' := Finset.disjoint_left.mp (hP.disjoint hm'.symm) hq; simp [hnot]
  have hR_at : ∀ {m : Fin k} {q : Fin n} (hq : q ∈ P m),
      R q = (z m ⟨q.1 - cut m.castSucc + 1, by have := blockBound m hq; omega⟩).1 := by
    intro m q hq; dsimp [R]
    refine (Finset.sum_eq_single m (fun m' _ hm' ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))).trans (by simp [hq])
    have hnot : q ∉ P m' := Finset.disjoint_left.mp (hP.disjoint hm'.symm) hq; simp [hnot]
  let mkIdx : ∀ (m : Fin k), Fin (r m) → Fin n := fun m s ↦
    ⟨cut m.castSucc + s.1, by
      have := hcut_mono.monotone (Fin.le_last m.succ); have := hcut_succ m; omega⟩
  have hmkIdx_mem : ∀ m (s : Fin (r m)), mkIdx m s ∈ P m := fun m s ↦
    mem_partitionOfBounds_iff.mpr ⟨Nat.le_add_right _ _, by
      have := hcut_succ m; dsimp [mkIdx]; omega⟩
  have hL_mkIdx : ∀ m (s : Fin (r m)), L (mkIdx m s) = (z m s.castSucc).1 := fun m s ↦ by
    rw [hL_at (hmkIdx_mem m s)]; exact congrArg (fun t ↦ (z m t).1) (Fin.ext (by simp [mkIdx]))
  have hR_mkIdx : ∀ m (s : Fin (r m)), R (mkIdx m s) = (z m s.succ).1 := fun m s ↦ by
    rw [hR_at (hmkIdx_mem m s)]; exact congrArg (fun t ↦ (z m t).1) (Fin.ext (by simp [mkIdx]))
  have hq_block : ∀ q : Fin n, ∃ m : Fin k, q ∈ P m := fun q ↦ by
    rcases Finset.mem_biUnion.mp (hP.2.2.2 ▸ Finset.mem_univ q) with ⟨m, _, hm⟩; exact ⟨m, hm⟩
  have hLR_lt : ∀ q : Fin n, L q < R q := fun q ↦ by
    obtain ⟨m, hq⟩ := hq_block q; rw [hL_at hq, hR_at hq]
    exact (z m).strictMono (by simp [Fin.lt_def])
  have hLR_Icc_sub : ∀ {m : Fin k} {q : Fin n}, q ∈ P m →
      Set.Icc (L q) (R q) ⊆ Set.Icc (a m) (b m) := fun {m q} hq ↦ by
    rw [hL_at hq, hR_at hq]
    exact Set.Icc_subset_Icc
      (Finset.mem_filter.mp (z m _).2).2.1 (Finset.mem_filter.mp (z m _).2).2.2
  have hLR_Ioo_disj : ∀ q : Fin n, ∀ x ∈ Set.Ioo (L q) (R q), x ∉ A := fun q x ⟨hxL, hxR⟩ hxA ↦ by
    obtain ⟨m, hq⟩ := hq_block q
    have hxS : x ∈ S_sub m := Finset.mem_filter.mpr ⟨hxA, hLR_Icc_sub hq ⟨hxL.le, hxR.le⟩⟩
    let idx := (z m).symm ⟨x, hxS⟩
    have hzx : (z m idx).1 = x := congrArg Subtype.val ((z m).apply_symm_apply ⟨x, hxS⟩)
    rw [hL_at hq] at hxL; rw [hR_at hq] at hxR; rw [← hzx] at hxL hxR
    have h1 := (z m).strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hxL)
    have h2 := (z m).strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hxR)
    change q.1 - cut m.castSucc < idx.1 at h1; change idx.1 < q.1 - cut m.castSucc + 1 at h2; omega
  have hLR_chain : ∀ ⦃q₁ q₂ : Fin n⦄, q₁ < q₂ → R q₁ ≤ L q₂ := fun q₁ q₂ hlt ↦ by
    obtain ⟨m₁, hq₁⟩ := hq_block q₁; obtain ⟨m₂, hq₂⟩ := hq_block q₂
    rcases lt_trichotomy m₁ m₂ with hm_lt | rfl | hm_gt
    · exact le_trans (hLR_Icc_sub hq₁ (Set.right_mem_Icc.mpr (hLR_lt q₁).le)).2
        (le_trans (hgap hm_lt).le (hLR_Icc_sub hq₂ (Set.left_mem_Icc.mpr (hLR_lt q₂).le)).1)
    · rw [hR_at hq₁, hL_at hq₂]; refine Subtype.coe_le_coe.mpr ((z m₁).monotone (Fin.le_def.mpr ?_))
      change q₁.1 - cut m₁.castSucc + 1 ≤ q₂.1 - cut m₁.castSucc
      have := (mem_partitionOfBounds_iff.mp hq₁).1; have : q₁.1 < q₂.1 := hlt; omega
    · exact False.elim (lt_irrefl q₁ (lt_trans hlt (hP.2.2.1 hm_gt q₂ hq₂ q₁ hq₁)))
  have hLR_mono : ∀ ⦃q₁ q₂ : Fin n⦄, q₁ ≤ q₂ → L q₁ ≤ L q₂ ∧ R q₁ ≤ R q₂ := fun q₁ q₂ hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have hRL := hLR_chain hlt; exact ⟨(hLR_lt q₁).le.trans hRL, hRL.trans (hLR_lt q₂).le⟩
  let F : Fin n → Finset (Fin n) := fun q ↦
    Finset.univ.filter (fun q' : Fin n ↦ Set.Icc (L q') (R q') ⊆ f1 '' Set.Icc (L q) (R q))
  have hF_surj : IsDiscreteSurjective F := isDiscreteSurjective_iff.mpr fun q' ↦ by
    obtain ⟨m, hq'm⟩ := hq_block q'; let c : ℝ := (L q' + R q') / 2
    have hc_Ioo : c ∈ Set.Ioo (L q') (R q') := by
      have := hLR_lt q'; dsimp [c]; exact ⟨by linarith, by linarith⟩
    have hc_Jm : c ∈ Set.Icc (a m) (b m) := hLR_Icc_sub hq'm ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
    rcases hcov.subset_image (Set.mem_iUnion.mpr ⟨m, hc_Jm⟩) with ⟨x_pre, hx_pre, hfx_pre⟩
    rcases Set.mem_iUnion.mp hx_pre with ⟨i, hi_mem⟩
    have hc_K : c ∈ Set.Icc (α i m) (β i m) := by
      rw [← hK_eq i m]; exact ⟨hc_Jm, x_pre, hi_mem, hfx_pre⟩
    have hαβ : α i m ≤ β i m := hc_K.1.trans hc_K.2
    have hwMin_M0 : wMin i m ∈ M 0 := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩))
    have hwMax_M0 : wMax i m ∈ M 0 := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩)
    have hα_mem : α i m ∈ A := hM1_sub_A (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨by rw [← hwMin_eq i m hαβ]; exact Finset.mem_image_of_mem f hwMin_M0,
        Set.mem_iUnion.mpr ⟨m, (hK_eq i m ▸ Set.left_mem_Icc.mpr hαβ).1⟩⟩))
    have hβ_mem : β i m ∈ A := hM1_sub_A (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨by rw [← hwMax_eq i m hαβ]; exact Finset.mem_image_of_mem f hwMax_M0,
        Set.mem_iUnion.mpr ⟨m, (hK_eq i m ▸ Set.right_mem_Icc.mpr hαβ).1⟩⟩))
    have hα_le : α i m ≤ L q' := by
      by_contra hlt; push Not at hlt
      exact hLR_Ioo_disj q' (α i m) ⟨hlt, hc_K.1.trans_lt hc_Ioo.2⟩ hα_mem
    have hβ_ge : R q' ≤ β i m := by
      by_contra hlt; push Not at hlt
      exact hLR_Ioo_disj q' (β i m) ⟨hc_Ioo.1.trans_le hc_K.2, hlt⟩ hβ_mem
    have hwMin_S : wMin i m ∈ S_sub i :=
      Finset.mem_filter.mpr ⟨hprev_sub_A (hM0_sub_prev hwMin_M0), hwMin_mem i m⟩
    have hwMax_S : wMax i m ∈ S_sub i :=
      Finset.mem_filter.mpr ⟨hprev_sub_A (hM0_sub_prev hwMax_M0), hwMax_mem i m⟩
    let u₁ := (z i).symm ⟨wMin i m, hwMin_S⟩; let u₂ := (z i).symm ⟨wMax i m, hwMax_S⟩
    let hvals : Fin (r i + 1) → ℝ := fun u ↦ f1 (z i u).1
    have hu₁_le : hvals u₁ ≤ L q' := by
      dsimp [hvals]; rw [congrArg Subtype.val ((z i).apply_symm_apply ⟨wMin i m, hwMin_S⟩),
        hf1_M0 _ hwMin_M0, hwMin_eq i m hαβ]; exact hα_le
    have hu₂_ge : R q' ≤ hvals u₂ := by
      dsimp [hvals]; rw [congrArg Subtype.val ((z i).apply_symm_apply ⟨wMax i m, hwMax_S⟩),
        hf1_M0 _ hwMax_M0, hwMax_eq i m hαβ]; exact hβ_ge
    have havoid : ∀ u : Fin (r i + 1), hvals u ≤ L q' ∨ R q' ≤ hvals u := fun u ↦ by
      by_contra hnot; push Not at hnot
      exact hLR_Ioo_disj q' (f1 (z i u).1) hnot (hf1_A _ (Finset.mem_filter.mp (z i u).2).1
        (Set.mem_iUnion.mpr ⟨m, hLR_Icc_sub hq'm ⟨hnot.1.le, hnot.2.le⟩⟩))
    obtain ⟨t, ht⟩ := exists_adj_step_bracket hvals (hLR_lt q') havoid hu₁_le hu₂_ge
    refine ⟨mkIdx i t, Finset.mem_filter.mpr ⟨Finset.mem_univ q', ?_⟩⟩
    rw [hL_mkIdx i t, hR_mkIdx i t]
    have hle_step : (z i t.castSucc).1 ≤ (z i t.succ).1 :=
      Subtype.coe_le_coe.mpr ((z i).monotone Fin.castSucc_lt_succ.le)
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Set.Icc_subset_Icc h1 h2).trans (intermediate_value_Icc hle_step hf1_cont.continuousOn)
    · exact (Set.Icc_subset_Icc h1 h2).trans
        (intermediate_value_Icc' hle_step hf1_cont.continuousOn)
  obtain ⟨j, r₀, hr₀, s₀, hs₀, l, hl1, hlk, hret⟩ := hdisc hn_pos hk F P hF_surj hP
  have hpush := realHull_iterate_convStep_subset hLR_mono (fun q ↦ (hLR_lt q).le) hf1_cont
    (F := F) (fun q q' hmem ↦ (Finset.mem_filter.mp hmem).2) {r₀, s₀} l
  have hne₁ : ({r₀, s₀} : Finset (Fin n)).Nonempty := ⟨r₀, by simp⟩
  let pmin := ({r₀, s₀} : Finset (Fin n)).min' hne₁
  let pmax := ({r₀, s₀} : Finset (Fin n)).max' hne₁
  have hIcc_sub : Set.Icc (L pmin) (R pmax) ⊆ f1^[l] '' Set.Icc (L pmin) (R pmax) := by
    have hhull_sub : realHull L R {r₀, s₀} ⊆ realHull L R ((convStep F)^[l] {r₀, s₀}) := by
      rw [realHull_of_nonempty hne₁, realHull_of_nonempty (hne₁.mono hret)]
      exact Set.Icc_subset_Icc (hLR_mono (Finset.min'_le _ _ (hret (Finset.min'_mem _ hne₁)))).1
        (hLR_mono (Finset.le_max' _ _ (hret (Finset.max'_mem _ hne₁)))).2
    rw [realHull_of_nonempty hne₁] at hhull_sub hpush; exact hhull_sub.trans hpush
  obtain ⟨x₀, hx₀_Icc, hx₀_fix⟩ := exists_fixedPt_of_Icc_subset_image_continuous
    ((hLR_lt pmin).le.trans (hLR_mono (Finset.min'_le _ _ (Finset.max'_mem _ hne₁))).2)
    (hf1_cont.iterate l) hIcc_sub
  have hpair_Pj : ∀ u ∈ ({r₀, s₀} : Finset (Fin n)), u ∈ P j := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact hr₀
    · rw [Finset.mem_singleton.mp h]; exact hs₀
  exact hf1_no x₀ (Set.mem_iUnion.mpr ⟨j,
    (hLR_Icc_sub (hpair_Pj pmin (Finset.min'_mem _ hne₁))
      (Set.left_mem_Icc.mpr (hLR_lt _).le)).1.trans hx₀_Icc.1,
    hx₀_Icc.2.trans (hLR_Icc_sub (hpair_Pj pmax (Finset.max'_mem _ hne₁))
      (Set.right_mem_Icc.mpr (hLR_lt _).le)).2⟩) l hl1 hlk hx₀_fix

/-- If `DiscreteCoveringConjecture` holds, then `IntervalCoveringConjecture` holds as well: every
continuous interval covering family of $k \ge 1$ closed intervals on $\mathbb{R}$ admits a
periodic point of period at most $k$ in the union of the intervals. -/
theorem intervalCoveringConjecture_of_discreteCoveringConjecture
    (hdisc : DiscreteCoveringConjecture) : IntervalCoveringConjecture := by
  classical
  rw [intervalCoveringConjecture_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk I f hI
    by_cases hoverlap : ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ (I i₁ ∩ I i₂).Nonempty
    · rcases hoverlap with ⟨i₁, i₂, hne, hinter⟩
      have hk2 : 2 ≤ k := by
        by_contra hk_lt; have hk1 : k = 1 := by omega
        subst hk1; exact hne (Subsingleton.elim i₁ i₂)
      cases k with
      | zero => omega
      | succ k' =>
        let i₀ : Fin (k' + 1) := min i₁ i₂; let j₀ : Fin (k' + 1) := max i₁ i₂
        have hij : i₀ < j₀ := lt_of_le_of_ne min_le_max fun heq ↦ by
          rcases min_choice i₁ i₂ with h1 | h1 <;> rcases max_choice i₁ i₂ with h2 | h2 <;>
            exact hne (by simp_all [i₀, j₀])
        let I' : Fin k' → Set ℝ := fun m ↦
          if j₀.succAbove m = i₀ then I i₀ ∪ I j₀ else I (j₀.succAbove m)
        have hunion : (⋃ m : Fin k', I' m) = ⋃ i : Fin (k' + 1), I i := by
          ext x; simp only [Set.mem_iUnion]; constructor
          · rintro ⟨m, hm⟩; dsimp [I'] at hm; split_ifs at hm
            · rcases hm with h | h <;> [exact ⟨i₀, h⟩; exact ⟨j₀, h⟩]
            · exact ⟨j₀.succAbove m, hm⟩
          · rintro ⟨i, hi⟩; by_cases hj : i = j₀
            · subst hj; obtain ⟨m₀, hm₀⟩ := Fin.exists_succAbove_eq hij.ne
              refine ⟨m₀, ?_⟩; dsimp [I']; split_ifs; exact Or.inr hi
            · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj
              refine ⟨m, ?_⟩; dsimp [I']; split_ifs with heq
              · rw [← heq, hm]; exact Or.inl hi
              · exact hm ▸ hi
        have hI' : IsIntervalCovering I' f := by
          rw [isIntervalCovering_iff]
          refine ⟨hI.continuous, fun m ↦ ?_, hunion ▸ hI.subset_image⟩
          dsimp [I']; split_ifs
          · have hinter' : (I i₀ ∩ I j₀).Nonempty := by
              rcases le_total i₁ i₂ with hle | hle
              · simpa [i₀, j₀, min_eq_left hle, max_eq_right hle] using hinter
              · simpa [i₀, j₀, min_eq_right hle, max_eq_left hle, Set.inter_comm] using hinter
            exact isClosedInterval_union_of_nonempty_inter
              (hI.isClosedInterval i₀) (hI.isClosedInterval j₀) hinter'
          · exact hI.isClosedInterval _
        obtain ⟨x₀, hx₀, l, hl1, hlk', hfix⟩ := ih k' (Nat.lt_succ_self k') (by omega) I' f hI'
        exact ⟨x₀, hunion ▸ hx₀, l, hl1, hlk'.trans (Nat.le_succ k'), hfix⟩
    · have hdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (I i₁) (I i₂) := fun i₁ i₂ hne ↦ by
        rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
        exact fun x hx ↦ hoverlap ⟨i₁, i₂, hne, ⟨x, hx⟩⟩
      let N : Finset (Fin k) := Finset.univ.filter (fun i ↦ ∃ a b : ℝ, a < b ∧ I i = Set.Icc a b)
      let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ ∃ a : ℝ, I i = {a})
      have hNS_union : N ∪ S = Finset.univ := by
        ext i; dsimp [N, S]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases isClosedInterval_iff.mp (hI.isClosedInterval i) with ⟨a, b, hab, heq⟩
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact Or.inr ⟨a, by simpa using heq⟩
        · exact Or.inl ⟨a, b, hlt, heq⟩
      have hNS_disj : Disjoint N S := Finset.disjoint_left.mpr fun i hiN hiS ↦ by
        rcases (Finset.mem_filter.mp hiN).2 with ⟨a, b, hab, hIab⟩
        rcases (Finset.mem_filter.mp hiS).2 with ⟨c, hIc⟩
        have h1 : a ∈ ({c} : Set ℝ) := hIc ▸ hIab ▸ Set.left_mem_Icc.mpr hab.le
        have h2 : b ∈ ({c} : Set ℝ) := hIc ▸ hIab ▸ Set.right_mem_Icc.mpr hab.le
        rw [Set.mem_singleton_iff] at h1 h2; linarith
      by_cases hN_empty : N = ∅
      · have hS_univ : S = Finset.univ := by rwa [hN_empty, Finset.empty_union] at hNS_union
        choose c hc using fun i : Fin k ↦ (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ i)).2
        let A : Finset ℝ := Finset.univ.image c
        have hA_eq : (A : Set ℝ) = ⋃ i, I i := by ext x; simp [A, hc]
        have hA_sub : A ⊆ A.image f := fun x hx ↦ by
          rcases hI.subset_image (hA_eq ▸ Finset.mem_coe.mpr hx) with ⟨y, hy, hfy⟩
          exact Finset.mem_image.mpr ⟨y, Finset.mem_coe.mp (hA_eq ▸ hy), hfy⟩
        have hA_img_eq := Finset.eq_of_subset_of_card_le hA_sub Finset.card_image_le
        have hfA_maps : ∀ x ∈ A, f x ∈ A := fun x hx ↦ hA_img_eq ▸ Finset.mem_image_of_mem f hx
        let fA : A → A := fun x ↦ ⟨f x.1, hfA_maps x.1 x.2⟩
        have hfA_inj : Function.Injective fA := Finite.injective_iff_surjective.mpr fun ⟨y, hy⟩ ↦ by
          rcases Finset.mem_image.mp (hA_img_eq.symm ▸ hy) with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        let x₀ : A := ⟨c ⟨0, hk⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
        obtain ⟨t₁, ht₁, t₂, ht₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (by simp : (Finset.univ : Finset A).card < (Finset.range (A.card + 1)).card)
          (fun _ _ ↦ Finset.mem_univ _)
        wlog hlt : t₁ < t₂ generalizing t₁ t₂
        · exact this t₂ ht₂ t₁ ht₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
        rw [Finset.mem_range] at ht₁ ht₂
        have hper_fA : (fA^[t₂ - t₁]) x₀ = x₀ := hfA_inj.iterate t₁ (by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact heq.symm)
        have hval : ∀ t : ℕ, ((fA^[t]) x₀).1 = (f^[t]) x₀.1 := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t ih_t =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            change f ((fA^[t]) x₀).1 = f ((f^[t]) x₀.1); rw [ih_t]
        have hA_le_k : A.card ≤ k := Finset.card_image_le.trans (by simp)
        refine ⟨x₀.1, hA_eq ▸ Finset.mem_coe.mpr x₀.2, t₂ - t₁, by omega, by omega, ?_⟩
        rw [← hval (t₂ - t₁), hper_fA]
      · have hN_ne := Finset.nonempty_iff_ne_empty.mpr hN_empty
        by_cases hS_ne : S.Nonempty
        · let m' := N.card; have hm'_pos : 1 ≤ m' := Finset.one_le_card.mpr hN_ne
          have hm'_lt : m' < k := by
            have hadd : N.card + S.card = k := by
              rw [← Finset.card_union_of_disjoint hNS_disj, hNS_union, Finset.card_fin]
            have := Finset.one_le_card.mpr hS_ne; omega
          let eN : Fin m' ≃o N := N.orderIsoOfFin rfl; let I' : Fin m' → Set ℝ := fun j ↦ I (eN j).1
          have hunion_N : (⋃ j : Fin m', I' j) = ⋃ n ∈ N, I n := by
            ext x; simp only [Set.mem_iUnion]; constructor
            · rintro ⟨j, hj⟩; exact ⟨(eN j).1, (eN j).2, hj⟩
            · rintro ⟨n, hn, hx⟩; refine ⟨eN.symm ⟨n, hn⟩, ?_⟩
              have happ : (eN (eN.symm ⟨n, hn⟩)).1 = n :=
                congrArg Subtype.val (eN.apply_symm_apply ⟨n, hn⟩)
              dsimp [I']; rwa [happ]
          have hT_fin : (f '' ⋃ s ∈ S, I s).Finite :=
            Set.Finite.image f (Set.Finite.biUnion S.finite_toSet fun s hs ↦ by
              rcases (Finset.mem_filter.mp hs).2 with ⟨a, ha⟩
              rw [ha]; exact Set.finite_singleton a)
          have hK_img_closed : IsClosed (f '' ⋃ n ∈ N, I n) :=
            ((N.finite_toSet.isCompact_biUnion fun n _ ↦
              (hI.isClosedInterval n).isCompact).image hI.continuous).isClosed
          have hI'_cov : IsIntervalCovering I' f := by
            rw [isIntervalCovering_iff]; refine ⟨hI.continuous, fun j ↦ hI.isClosedInterval _, ?_⟩
            rw [hunion_N]; intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨n, hnN, hxn⟩
            rcases (Finset.mem_filter.mp hnN).2 with ⟨a, b, hab, hIab⟩
            have hsub_cl : I n \ (f '' ⋃ s ∈ S, I s) ⊆ f '' ⋃ n ∈ N, I n := by
              rintro y ⟨hyn, hy_not⟩
              rcases hI.subset_image (Set.mem_iUnion.mpr ⟨n, hyn⟩) with ⟨w, hw, rfl⟩
              rcases Set.mem_iUnion.mp hw with ⟨i, hi⟩
              rcases Finset.mem_union.mp (hNS_union ▸ Finset.mem_univ i) with hiN | hiS
              · exact ⟨w, Set.mem_iUnion₂.mpr ⟨i, hiN, hi⟩, rfl⟩
              · exact False.elim (hy_not ⟨w, Set.mem_iUnion₂.mpr ⟨i, hiS, hi⟩, rfl⟩)
            exact closure_minimal hsub_cl hK_img_closed
              (by rw [hIab] at hxn ⊢; exact Icc_subset_closure_diff_finite hab hT_fin hxn)
          obtain ⟨x₀, hx₀, l, hl1, hlm', hfix⟩ := ih m' hm'_lt hm'_pos I' f hI'_cov
          rw [hunion_N] at hx₀; rcases Set.mem_iUnion₂.mp hx₀ with ⟨n, _, hxn⟩
          exact ⟨x₀, Set.mem_iUnion.mpr ⟨n, hxn⟩, l, hl1, hlm'.trans hm'_lt.le, hfix⟩
        · have hN_univ : N = Finset.univ := by
            rwa [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.union_empty] at hNS_union
          choose u v huv hIuv using fun i : Fin k ↦
            (Finset.mem_filter.mp (hN_univ ▸ Finset.mem_univ i)).2
          let π := Tuple.sort u; let a := fun i ↦ u (π i); let b := fun i ↦ v (π i)
          have hab : ∀ i, a i < b i := fun i ↦ huv (π i)
          have hgap : ∀ ⦃i j : Fin k⦄, i < j → b i < a j := fun i j hij ↦ by
            by_contra hnot; push Not at hnot
            have hdisj_ij := hdisj (π i) (π j) (π.injective.ne hij.ne)
            rw [hIuv (π i), hIuv (π j)] at hdisj_ij
            exact Set.disjoint_left.mp hdisj_ij
              ⟨Tuple.monotone_sort u hij.le, hnot⟩ (Set.left_mem_Icc.mpr (hab j).le)
          have hunion_perm : (⋃ i : Fin k, Set.Icc (a i) (b i)) = ⋃ i : Fin k, I i := by
            ext x; simp only [Set.mem_iUnion]; constructor
            · rintro ⟨i, hi⟩; exact ⟨π i, (hIuv (π i)).symm ▸ hi⟩
            · rintro ⟨i, hi⟩; exact ⟨π.symm i, by simpa [a, b, ← hIuv i] using hi⟩
          obtain ⟨x₀, hx₀, l, hl1, hlk, hfix⟩ := exists_periodicPt_ordered_covering hdisc hk a b
            hab hgap (isIntervalCovering_iff.mpr ⟨hI.continuous,
              fun i ↦ isClosedInterval_Icc (hab i).le, hunion_perm ▸ hI.subset_image⟩)
          exact ⟨x₀, hunion_perm ▸ hx₀, l, hl1, hlk, hfix⟩

/-! ### 3. Reduction of the discrete covering conjecture to transitive permutations -/

/-- Transitive-permutation specialization of the discrete covering conjecture: for every
$n, k \ge 1$, every transitive permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, and every
contiguous partition $P : \mathrm{Fin}\,k \to \mathrm{Finset}(\mathrm{Fin}\,n)$, some block $P_j$
contains elements $r, s \in P_j$ such that
$\{r, s\} \subseteq (\mathrm{convPerm}\,\sigma)^{[l]}(\{r, s\})$ for some $1 \le l \le k$. -/
def TransitivePermCoveringConjecture : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
    ∀ (σ : Equiv.Perm (Fin n)) (P : Fin k → Finset (Fin n)),
      IsTransitivePerm σ → IsContiguousPartition P →
        ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
          1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin n)) ⊆ (convPerm σ)^[l] {r, s}

/-- Definitional unfolding of `TransitivePermCoveringConjecture`. -/
lemma transitivePermCoveringConjecture_def :
    TransitivePermCoveringConjecture =
      (∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
        ∀ (σ : Equiv.Perm (Fin n)) (P : Fin k → Finset (Fin n)),
          IsTransitivePerm σ → IsContiguousPartition P →
            ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
              1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin n)) ⊆ (convPerm σ)^[l] {r, s}) :=
  rfl

/-- Equivalence characterization of `TransitivePermCoveringConjecture`. -/
lemma transitivePermCoveringConjecture_iff :
    TransitivePermCoveringConjecture ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
        ∀ (σ : Equiv.Perm (Fin n)) (P : Fin k → Finset (Fin n)),
          IsTransitivePerm σ → IsContiguousPartition P →
            ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
              1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin n)) ⊆ (convPerm σ)^[l] {r, s} :=
  Iff.rfl

private theorem exists_periodicPt_of_fin {n : ℕ} (hn : 1 ≤ n) (g : Fin n → Fin n) :
    ∃ y₀ : Fin n, ∃ d, 1 ≤ d ∧ Function.IsPeriodicPt g d y₀ := by
  let x₀ : Fin n := ⟨0, hn⟩
  obtain ⟨t₁, _, t₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (Finset.univ : Finset (Fin n)).card < (Finset.range (n + 1)).card)
    (fun _ _ ↦ Finset.mem_univ _)
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ (by assumption) t₁ (by assumption) hne.symm heq.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  exact ⟨(g^[t₁]) x₀, t₂ - t₁, by omega, by
    change (g^[t₂ - t₁]) ((g^[t₁]) x₀) = (g^[t₁]) x₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact heq.symm⟩

private theorem iterate_injOn_range_minimalPeriod {α : Type*} {g : α → α} {y₀ : α} :
    Set.InjOn (fun t ↦ (g^[t]) y₀) ↑(Finset.range (Function.minimalPeriod g y₀)) := by
  let m := Function.minimalPeriod g y₀
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  wlog hlt : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ heq.symm (not_le.mp hlt).le).symm
  by_contra hne
  have hfix : (g^[m - (t₂ - t₁)]) y₀ = y₀ := by
    calc (g^[m - (t₂ - t₁)]) y₀ = (g^[m - t₂ + t₁]) y₀ := by
          rw [show m - t₂ + t₁ = m - (t₂ - t₁) by omega]
      _ = (g^[m - t₂]) ((g^[t₁]) y₀) := Function.iterate_add_apply _ _ _ _
      _ = (g^[m - t₂]) ((g^[t₂]) y₀) := by rw [heq]
      _ = (g^[m]) y₀ := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht₂.le]
      _ = y₀ := Function.iterate_minimalPeriod
  exact absurd (Function.IsPeriodicPt.minimalPeriod_le (by omega) hfix) (by omega)

private theorem perm_symm_iterate_cancel {α : Type*} (p : Equiv.Perm α) (t : ℕ) (x : α) :
    (p.symm^[t]) ((p^[t]) x) = x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', p.symm_apply_apply, ih]

private theorem perm_conj_iterate {α β : Type*} (e : α ≃ β) (p : Equiv.Perm β) (t : ℕ) (i : α) :
    ((e.trans (p.trans e.symm))^[t]) i = e.symm ((p^[t]) (e i)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp

private theorem image_iterate_convPerm_subset_iterate_convStep {n m : ℕ}
    (e : Fin m → Fin n) (he : Monotone e) (σ : Equiv.Perm (Fin m))
    (F : Fin n → Finset (Fin n)) (hstep : ∀ i : Fin m, e (σ i) ∈ F (e i))
    (A : Finset (Fin m)) (B : Finset (Fin n)) (hAB : A.image e ⊆ B) (t : ℕ) :
    ((convPerm σ)^[t] A).image e ⊆ (convStep F)^[t] B := by
  induction t with
  | zero => simpa using hAB
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      convPerm_eq_discreteHull_image, convStep_def]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [mem_discreteHull_iff] at hu ⊢
    rcases hu with ⟨a, ha, b, hb, hau, hub⟩
    rcases Finset.mem_image.mp ha with ⟨ia, hia, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨ib, hib, rfl⟩
    exact ⟨e (σ ia), Finset.mem_biUnion.mpr ⟨e ia, ih (Finset.mem_image_of_mem e hia), hstep ia⟩,
      e (σ ib), Finset.mem_biUnion.mpr ⟨e ib, ih (Finset.mem_image_of_mem e hib), hstep ib⟩,
      he hau, he hub⟩

/-- `DiscreteCoveringConjecture` holds if and only if its restriction
`TransitivePermCoveringConjecture` to transitive permutations holds. -/
theorem discreteCoveringConjecture_iff_transitivePermCoveringConjecture :
    DiscreteCoveringConjecture ↔ TransitivePermCoveringConjecture := by
  classical
  constructor
  · intro hdisc n k hn hk σ P _ hP
    have hsurj : IsDiscreteSurjective (fun x : Fin n ↦ ({σ x} : Finset (Fin n))) :=
      isDiscreteSurjective_iff.mpr fun y ↦ ⟨σ.symm y, by simp⟩
    simpa only [convPerm_def] using hdisc hn hk (fun x ↦ {σ x}) P hsurj hP
  · intro htrans n k hn hk F P hF hP
    choose g hg using isDiscreteSurjective_iff.mp hF
    obtain ⟨y₀, d, hd_pos, hd_per⟩ := exists_periodicPt_of_fin hn g
    let m : ℕ := Function.minimalPeriod g y₀
    have hm_pos : 1 ≤ m := hd_per.minimalPeriod_pos hd_pos
    have hm_per : (g^[m]) y₀ = y₀ := Function.iterate_minimalPeriod
    let C : Finset (Fin n) := (Finset.range m).image (fun t ↦ (g^[t]) y₀)
    have hC_card : C.card = m := by
      rw [Finset.card_image_of_injOn iterate_injOn_range_minimalPeriod, Finset.card_range]
    have hC_step : ∀ x ∈ C, g x ∈ C := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht; rw [← Function.iterate_succ_apply' g t y₀]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt | heq
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
      · rw [heq, hm_per]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩
    let gC : C → C := fun x ↦ ⟨g x.1, hC_step x.1 x.2⟩
    have hgC_surj : Function.Surjective gC := fun ⟨x, hx⟩ ↦ by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨⟨(g^[m - 1]) y₀, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩, ?_⟩
        ext; dsimp [gC]; rw [← Function.iterate_succ_apply' g (m - 1) y₀,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos, hm_per]
      · refine ⟨⟨(g^[t - 1]) y₀, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩, ?_⟩
        ext; dsimp [gC]; rw [← Function.iterate_succ_apply' g (t - 1) y₀,
          Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    let gPerm : Equiv.Perm C :=
      Equiv.ofBijective gC ⟨Finite.injective_iff_surjective.mpr hgC_surj, hgC_surj⟩
    let σC : Equiv.Perm C := gPerm.symm; let e : Fin m ≃o C := C.orderIsoOfFin hC_card
    let σ : Equiv.Perm (Fin m) := e.toEquiv.trans (σC.trans e.toEquiv.symm)
    have hy₀C : y₀ ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩
    have hgPerm_iter : ∀ t : ℕ, ((gPerm^[t]) ⟨y₀, hy₀C⟩).1 = (g^[t]) y₀ := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change g ((gPerm^[t]) ⟨y₀, hy₀C⟩).1 = g ((g^[t]) y₀); rw [ih]
    have hgPerm_period : (gPerm^[m]) ⟨y₀, hy₀C⟩ = ⟨y₀, hy₀C⟩ := Subtype.ext (hgPerm_iter m ▸ hm_per)
    have hσC_trans : ∀ x y : C, ∃ t : ℕ, (σC^[t]) x = y := fun x y ↦ by
      rcases Finset.mem_image.mp x.2 with ⟨a, ha, hxa⟩
      rcases Finset.mem_image.mp y.2 with ⟨b, hb, hyb⟩
      rw [Finset.mem_range] at ha hb; refine ⟨m + a - b, ?_⟩
      have hg_step : (gPerm^[m + a - b]) y = x := by
        have hy_eq : y = (gPerm^[b]) ⟨y₀, hy₀C⟩ :=
          (Subtype.ext (by rw [hgPerm_iter b, hyb]) : (gPerm^[b]) ⟨y₀, hy₀C⟩ = y).symm
        rw [hy_eq, ← Function.iterate_add_apply, show m + a - b + b = a + m by omega,
          Function.iterate_add_apply, hgPerm_period]; exact Subtype.ext (by rw [hgPerm_iter a, hxa])
      rw [← hg_step]; exact perm_symm_iterate_cancel gPerm (m + a - b) y
    have hσ_trans : IsTransitivePerm σ := isTransitivePerm_iff.mpr fun i₁ i₂ ↦ by
      obtain ⟨t, ht⟩ := hσC_trans (e i₁) (e i₂); refine ⟨t, ?_⟩
      change ((e.toEquiv.trans (σC.trans e.toEquiv.symm))^[t]) i₁ = i₂
      rw [perm_conj_iterate e.toEquiv σC t i₁]; exact e.symm_apply_eq.mpr ht
    have hstep : ∀ i : Fin m, (e (σ i)).1 ∈ F (e i).1 := fun i ↦ by
      have he_eq : e (σ i) = σC (e i) := e.apply_symm_apply _
      have hg_eq : g (e (σ i)).1 = (e i).1 := by
        rw [he_eq]; exact congrArg Subtype.val (gPerm.apply_symm_apply (e i))
      simpa [hg_eq] using hg (e (σ i)).1
    let J : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ (P j ∩ C).Nonempty)
    have hJ_ne : J.Nonempty := by
      rcases Finset.mem_biUnion.mp (hP.2.2.2 ▸ Finset.mem_univ y₀) with ⟨j₀, _, hj₀⟩
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨y₀, Finset.mem_inter.mpr ⟨hj₀, hy₀C⟩⟩⟩⟩
    let k' := J.card; have hk'k : k' ≤ k := (Finset.card_le_univ J).trans (by simp)
    let eJ : Fin k' ≃o J := J.orderIsoOfFin rfl
    let P' : Fin k' → Finset (Fin m) :=
      fun j' ↦ Finset.univ.filter (fun i : Fin m ↦ (e i).1 ∈ P (eJ j').1)
    have hP' : IsContiguousPartition P' := by
      rw [isContiguousPartition_iff]; refine ⟨?_, ?_, ?_, ?_⟩
      · intro j'
        rcases (Finset.mem_filter.mp (eJ j').2).2 with ⟨x, hx⟩; rw [Finset.mem_inter] at hx
        exact ⟨e.symm ⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.2⟩)]; exact hx.1⟩⟩
      · intro j'; refine Finset.Subset.antisymm (fun i hi ↦ ?_) (subset_discreteHull _)
        rcases mem_discreteHull_iff.mp hi with ⟨i₁, hi₁, i₂, hi₂, h1, h2⟩
        rw [Finset.mem_filter] at hi₁ hi₂ ⊢
        exact ⟨Finset.mem_univ _, hP.mem_of_le_of_le hi₁.2 hi₂.2 (e.monotone h1) (e.monotone h2)⟩
      · intro j₁' j₂' hj i₁ hi₁ i₂ hi₂; rw [Finset.mem_filter] at hi₁ hi₂
        exact e.strictMono.lt_iff_lt.mp (hP.2.2.1 (eJ.strictMono hj) _ hi₁.2 _ hi₂.2)
      · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        rcases Finset.mem_biUnion.mp (hP.2.2.2 ▸ Finset.mem_univ (e i).1) with ⟨j, _, hj⟩
        have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          ⟨(e i).1, Finset.mem_inter.mpr ⟨hj, (e i).2⟩⟩⟩
        exact ⟨eJ.symm ⟨j, hjJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hjJ⟩)]; exact hj⟩⟩
    obtain ⟨j', r', hr', s', hs', l, hl1, hlk', hret⟩ :=
      htrans hm_pos (Finset.one_le_card.mpr hJ_ne) σ P' hσ_trans hP'
    rw [Finset.mem_filter] at hr' hs'
    let e_val : Fin m → Fin n := fun i ↦ (e i).1
    refine ⟨(eJ j').1, e_val r', hr'.2, e_val s', hs'.2, l, hl1, hlk'.trans hk'k, ?_⟩
    have hpush := image_iterate_convPerm_subset_iterate_convStep e_val (fun _ _ h ↦ e.monotone h)
      σ F hstep {r', s'} {e_val r', e_val s'} (fun y hy ↦ by
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with ⟨_, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]) l
    intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hpush (Finset.mem_image.mpr ⟨r', hret (by simp), rfl⟩)
    · rw [Finset.mem_singleton.mp hy']; exact hpush (Finset.mem_image.mpr ⟨s', hret (by simp), rfl⟩)

/-! ### 4. Concrete 10-piece discrete covering map and transitive 9-cycle witness -/

/-- Concrete $10$-piece discrete set-valued map on `Fin 10` (corresponding in $1$-indexed notation
to $f(1) = \{8, 9\}$, $f(2) = \{10\}$, $f(3) = \{7\}$, $f(4) = \{6\}$, $f(5) = \{3\}$,
$f(6) = \{2\}$, $f(7) = \{1\}$, $f(8) = \{4\}$, $f(9) = \emptyset$, and $f(10) = \{5\}$). -/
def example33Map (i : Fin 10) : Finset (Fin 10) :=
  ![{7, 8}, {9}, {6}, {5}, {2}, {1}, {0}, {3}, ∅, {4}] i

/-- Definitional unfolding of `example33Map`. -/
lemma example33Map_def (i : Fin 10) :
    example33Map i = ![{7, 8}, {9}, {6}, {5}, {2}, {1}, {0}, {3}, ∅, {4}] i :=
  rfl

/-- `example33Map` satisfies `IsDiscreteSurjective`. -/
theorem isDiscreteSurjective_example33Map : IsDiscreteSurjective example33Map := by
  rw [isDiscreteSurjective_iff]; decide

/-- Contiguous $5$-block partition of `Fin 10` into $\{0, 1\}$, $\{2, 3\}$, $\{4, 5\}$, $\{6\}$,
and $\{7, 8, 9\}$ (matching $I_1 = \{1, 2\}, \dots, I_4 = \{7\}, I_5 = \{8, 9, 10\}$ in
Figure 5). -/
def example33Partition : Fin 5 → Finset (Fin 10) :=
  partitionOfBounds ![0, 2, 4, 6, 7, 10]

/-- Definitional unfolding of `example33Partition`. -/
lemma example33Partition_def :
    example33Partition = partitionOfBounds (n := 10) ![0, 2, 4, 6, 7, 10] :=
  rfl

/-- `example33Partition` is a contiguous order partition of `Fin 10`. -/
theorem isContiguousPartition_example33Partition :
    IsContiguousPartition example33Partition :=
  isContiguousPartition_partitionOfBounds (by decide) (by decide) (by decide)

/-- Explicit block decomposition of `example33Partition` matching Figure 5. -/
theorem example33Partition_blocks :
    example33Partition 0 = {0, 1} ∧
    example33Partition 1 = {2, 3} ∧
    example33Partition 2 = {4, 5} ∧
    example33Partition 3 = {6} ∧
    example33Partition 4 = {7, 8, 9} := by
  decide

/-- The $9$-cycle permutation $(0 \to 7 \to 3 \to 5 \to 1 \to 8 \to 4 \to 2 \to 6 \to 0)$ on `Fin 9`
obtained from `example33Map` by dropping the empty-image index `8` (index `9` in $1$-based
coordinates). -/
def example33Perm : Equiv.Perm (Fin 9) where
  toFun := ![7, 8, 6, 5, 2, 1, 0, 3, 4]
  invFun := ![6, 5, 4, 7, 8, 3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- Pointwise evaluation of `example33Perm`. -/
@[simp, grind =]
lemma example33Perm_apply (i : Fin 9) :
    example33Perm i = ![7, 8, 6, 5, 2, 1, 0, 3, 4] i :=
  rfl

/-- Embedding of `Fin 9` into `Fin 10` skipping index `8`. -/
def example33Embed (i : Fin 9) : Fin 10 :=
  if i.1 < 8 then ⟨i.1, by omega⟩ else 9

/-- Definitional unfolding of `example33Embed`. -/
lemma example33Embed_def (i : Fin 9) :
    example33Embed i = if i.1 < 8 then ⟨i.1, by omega⟩ else 9 :=
  rfl

/-- `example33Perm` is compatible with `example33Map` along `example33Embed`. -/
theorem example33Embed_mem_example33Map :
    ∀ i : Fin 9, example33Embed (example33Perm i) ∈ example33Map (example33Embed i) := by
  decide

/-- `example33Perm` is a transitive permutation on `Fin 9`. -/
theorem isTransitivePerm_example33Perm : IsTransitivePerm example33Perm := by
  rw [isTransitivePerm_iff]
  have hreach : ∀ y : Fin 9, ∃ t : ℕ, t < 9 ∧ (example33Perm^[t]) 0 = y := fun y ↦ by
    fin_cases y <;> first
      | exact ⟨0, by decide, by decide⟩ | exact ⟨4, by decide, by decide⟩
      | exact ⟨7, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      | exact ⟨6, by decide, by decide⟩ | exact ⟨3, by decide, by decide⟩
      | exact ⟨8, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
      | exact ⟨5, by decide, by decide⟩
  have h9 : (example33Perm^[9]) 0 = 0 := by decide
  intro x y
  rcases hreach x with ⟨a, _, rfl⟩
  rcases hreach y with ⟨b, _, rfl⟩
  exact ⟨(9 - a) + b, by
    rw [← Function.iterate_add_apply, show 9 - a + b + a = b + 9 by omega,
      Function.iterate_add_apply, h9]⟩

/-- On the reduced fifth block $\{7, 8\} \subseteq \mathrm{Fin}\,9$, four iterates of `convPerm`
cover $\{7, 8\}$ (within $5$ steps). -/
theorem example33Perm_return :
    ({7, 8} : Finset (Fin 9)) ⊆ (convPerm example33Perm)^[4] {7, 8} := by
  have hpair : ∀ u v a b : Fin 9, example33Perm u = a → example33Perm v = b →
      ({a, b} : Finset (Fin 9)) ⊆ convPerm example33Perm {u, v} := fun u v a b hua hvb x hx ↦ by
    rw [convPerm_eq_discreteHull_image]; refine subset_discreteHull _ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_image.mpr ⟨u, by simp, hua⟩
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_image.mpr ⟨v, by simp, hvb⟩
  have h1 : ({3, 4} : Finset (Fin 9)) ⊆ convPerm example33Perm {7, 8} :=
    hpair 7 8 3 4 (by simp) (by simp)
  have h2 : ({2, 5} : Finset (Fin 9)) ⊆ convPerm example33Perm {3, 4} := by
    rw [Finset.pair_comm 3 4]; exact hpair 4 3 2 5 (by simp) (by simp)
  have h3 : ({1, 6} : Finset (Fin 9)) ⊆ convPerm example33Perm {2, 5} := by
    rw [Finset.pair_comm 2 5]; exact hpair 5 2 1 6 (by simp) (by simp)
  have h4 : ({7, 8} : Finset (Fin 9)) ⊆ convPerm example33Perm {1, 6} := fun x hx ↦ by
    rw [convPerm_eq_discreteHull_image, mem_discreteHull_iff]
    refine ⟨0, Finset.mem_image.mpr ⟨6, by simp, by simp⟩,
      8, Finset.mem_image.mpr ⟨1, by simp, by simp⟩, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · rw [Finset.mem_singleton.mp hx']; simp
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_one, convPerm_def] at *
  exact h4.trans (convStep_mono (h3.trans (convStep_mono (h2.trans (convStep_mono h1)))))

/-- Pushing `example33Perm_return` along `example33Embed` yields a $4$-step return inside the fifth
block `example33Partition 4` for `example33Map`. -/
theorem example33Map_return :
    (7 : Fin 10) ∈ example33Partition 4 ∧ (9 : Fin 10) ∈ example33Partition 4 ∧
      ({7, 9} : Finset (Fin 10)) ⊆ (convStep example33Map)^[4] {7, 9} := by
  refine ⟨by decide, by decide, ?_⟩
  have hmono : Monotone example33Embed := by decide
  have hsub : ({7, 8} : Finset (Fin 9)).image example33Embed ⊆ {7, 9} := by decide
  have hpush := image_iterate_convPerm_subset_iterate_convStep example33Embed hmono example33Perm
    example33Map example33Embed_mem_example33Map {7, 8} {7, 9} hsub 4
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hpush (Finset.mem_image.mpr ⟨7, example33Perm_return (by simp), by decide⟩)
  · rw [Finset.mem_singleton.mp hy']
    exact hpush (Finset.mem_image.mpr ⟨8, example33Perm_return (by simp), by decide⟩)

end Papers.arxiv_2205_07225
