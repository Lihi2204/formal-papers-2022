module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2204_10309.Defs

import PaperLib.Probability.Distributions.BinomialMedian

/-!
# Uniform Subsampling, Set-Bernoulli Slice Conditioning, and Selector Expectations

This module develops the unconditional combinatorial subsampling, slice-conditioning, and binomial
cardinality-tail comparisons connecting `Papers.arxiv_2204_10309.uniformSubsetMeasure` and
`setBer(Set.univ, p)` for Section 2.1 of Jinyoung Park and Huy Tuan Pham, *On a conjecture of
Talagrand on selector processes and a consequence on positive empirical processes*
(`main.tex`), inside `namespace Papers.arxiv_2204_10309` without
`[DecidableEq X]` assumptions in public signatures:

1. **Subset-size monotonicity and $(n / w)$ subsampling lower bound for
   `Papers.arxiv_2204_10309.uniformSubsetMeasure`**: double counting nested subset pairs
   $(W', W)$ with $|W'| = n \le w = |W|$ and $W' \subseteq W$ yields subset-size expectation
   monotonicity `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure_mono` for monotone
   functions and the fractional subsampling inequality
   `Papers.arxiv_2204_10309.div_mul_integral_uniformSubsetMeasure_sSup_le` for nonnegative
   selector suprema.
2. **Set-Bernoulli singleton mass, binomial cardinality law, and slice conditioning**: exact real
   singleton probability `Papers.arxiv_2204_10309.setBernoulli_univ_real_singleton`, exact
   cardinality distribution identities `Papers.arxiv_2204_10309.setBernoulli_univ_real_ncard_eq`
   and `Papers.arxiv_2204_10309.setBernoulli_univ_real_ncard_ge` matching `Bin(|X|, p)`, the
   slice-conditioning expectation decomposition
   `Papers.arxiv_2204_10309.integral_setBernoulli_univ_eq_sum_uniformSubsetMeasure`, and the
   monotone tail lower bound
   `Papers.arxiv_2204_10309.tail_mul_integral_uniformSubsetMeasure_le_integral_setBernoulli`.
3. **Binomial tail lower bounds and unified $1 / (4 K)$ selector comparison**: the Kaas–Buhrman /
   Lord median-floor tail bound
   `Papers.arxiv_2204_10309.one_half_le_setBernoulli_univ_real_floor_le_ncard` ($\ge 1 / 2$), the
   small-mean nonemptiness bound
   `Papers.arxiv_2204_10309.one_fourth_lt_setBernoulli_univ_real_one_le_ncard` ($> 1 / 4$ when
   $1 / 2 \le |X| p$), the unified reduction inequality `Papers.arxiv_2204_10309`.
   `one_div_four_mul_integral_uniformSubsetMeasure_min_le_integral_setBernoulli` for $K \ge 2$ and
   $1 / 2 < |X| p$, and concrete `[Nontrivial]` evaluations and strictness witnesses on `Fin 2`.

## Main declarations

- `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure_mono`,
  `Papers.arxiv_2204_10309.div_mul_integral_uniformSubsetMeasure_sSup_le`.
- `Papers.arxiv_2204_10309.setBernoulli_univ_real_singleton`,
  `Papers.arxiv_2204_10309.setBernoulli_univ_real_ncard_eq`,
  `Papers.arxiv_2204_10309.setBernoulli_univ_real_ncard_ge`,
  `Papers.arxiv_2204_10309.integral_setBernoulli_univ_eq_sum_uniformSubsetMeasure`,
  `Papers.arxiv_2204_10309.tail_mul_integral_uniformSubsetMeasure_le_integral_setBernoulli`.
- `Papers.arxiv_2204_10309.one_half_le_setBernoulli_univ_real_floor_le_ncard`,
  `Papers.arxiv_2204_10309.one_fourth_lt_setBernoulli_univ_real_one_le_ncard`,
  `Papers.arxiv_2204_10309`.
  `one_div_four_mul_integral_uniformSubsetMeasure_min_le_integral_setBernoulli`.
- `Papers.arxiv_2204_10309.setBernoulli_univ_real_singleton_fin_two`,
  `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure_indicator_fin_two`,
  `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure_strict_lt_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`line 251`): `Papers.arxiv_2204_10309.setBernoulli_univ_real_singleton`,
  `Papers.arxiv_2204_10309.setBernoulli_univ_real_ncard_eq`,
  `Papers.arxiv_2204_10309.setBernoulli_univ_real_ncard_ge`,
  `Papers.arxiv_2204_10309.integral_setBernoulli_univ_eq_sum_uniformSubsetMeasure`.
- Section 2.1 (`lines 372–386`):
  `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure_mono`,
  `Papers.arxiv_2204_10309.div_mul_integral_uniformSubsetMeasure_sSup_le`,
  `Papers.arxiv_2204_10309.tail_mul_integral_uniformSubsetMeasure_le_integral_setBernoulli`,
  `Papers.arxiv_2204_10309.one_half_le_setBernoulli_univ_real_floor_le_ncard`,
  `Papers.arxiv_2204_10309.one_fourth_lt_setBernoulli_univ_real_one_le_ncard`,
  `Papers.arxiv_2204_10309`.
  `one_div_four_mul_integral_uniformSubsetMeasure_min_le_integral_setBernoulli`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal ProbabilityTheory unitInterval

/-! ### 1. Subset-Size Monotonicity and $(n / w)$ Subsampling for `uniformSubsetMeasure` -/

section Subsampling

private lemma integral_uniformSubsetMeasure_eq_sum_powersetCard {X : Type*} [Fintype X]
    (w : ℕ) (f : Set X → ℝ) :
    ∫ W, f W ∂uniformSubsetMeasure X w =
      ((Fintype.card X).choose w : ℝ)⁻¹ *
        ∑ s ∈ (Finset.univ : Finset X).powersetCard w, f (s : Set X) := by
  classical
  rw [integral_uniformSubsetMeasure]
  congr 1
  refine (Finset.sum_nbij (fun s : Finset X ↦ (s : Set X)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro s hs
    rw [Set.mem_toFinset, Set.mem_ofPred_eq, Set.ncard_coe_finset]
    exact (Finset.mem_powersetCard.mp hs).2
  · intro s₁ _ s₂ _ hEq
    exact Finset.coe_inj.mp hEq
  · intro W hW
    rw [Finset.mem_coe, Set.mem_toFinset, Set.mem_ofPred_eq] at hW
    refine ⟨W.toFinset, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩),
      Set.coe_toFinset W⟩
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact hW

private lemma sum_powersetCard_sum_powersetCard_eq {X : Type*} [Fintype X] [DecidableEq X]
    (n w : ℕ) (g : Finset X → Finset X → ℝ) :
    ∑ s ∈ (Finset.univ : Finset X).powersetCard w, ∑ t ∈ s.powersetCard n, g t s =
      ∑ t ∈ (Finset.univ : Finset X).powersetCard n,
        ∑ s ∈ ((Finset.univ : Finset X).powersetCard w).filter (t ⊆ ·), g t s := by
  have hinner : ∀ s ∈ (Finset.univ : Finset X).powersetCard w,
      s.powersetCard n = ((Finset.univ : Finset X).powersetCard n).filter (· ⊆ s) := by
    intro s _
    ext t
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and, and_comm]
  calc ∑ s ∈ (Finset.univ : Finset X).powersetCard w, ∑ t ∈ s.powersetCard n, g t s
      = ∑ s ∈ (Finset.univ : Finset X).powersetCard w,
          ∑ t ∈ ((Finset.univ : Finset X).powersetCard n).filter (· ⊆ s), g t s :=
        Finset.sum_congr rfl fun s hs ↦ by rw [hinner s hs]
    _ = ∑ s ∈ (Finset.univ : Finset X).powersetCard w,
          ∑ t ∈ (Finset.univ : Finset X).powersetCard n, if t ⊆ s then g t s else 0 := by
        simp_rw [Finset.sum_filter]
    _ = ∑ t ∈ (Finset.univ : Finset X).powersetCard n,
          ∑ s ∈ (Finset.univ : Finset X).powersetCard w, if t ⊆ s then g t s else 0 :=
        Finset.sum_comm
    _ = ∑ t ∈ (Finset.univ : Finset X).powersetCard n,
          ∑ s ∈ ((Finset.univ : Finset X).powersetCard w).filter (t ⊆ ·), g t s := by
        simp_rw [Finset.sum_filter]

private lemma sSup_sum_indicator_nonneg {X : Type*} [Fintype X] {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} (hnn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) (W : Set X) :
    0 ≤ sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
  · simp
  · have h0 : 0 ≤ ∑ i : X, (S ∩ W).indicator (lam S) i :=
      Finset.sum_nonneg fun i _ ↦ Set.indicator_apply_nonneg fun hi ↦ hnn S hS i hi.1
    exact h0.trans (le_csSup (Set.toFinite _).bddAbove ⟨S, hS, rfl⟩)

private lemma monotone_sSup_sum_indicator {X : Type*} [Fintype X] {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} (hnn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) :
    Monotone (fun W : Set X ↦ sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)) := by
  intro W₁ W₂ hW
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  · refine csSup_le (hℱ.image _) ?_
    rintro _ ⟨S, hS, rfl⟩
    have hle : ∑ i : X, (S ∩ W₁).indicator (lam S) i ≤ ∑ i : X, (S ∩ W₂).indicator (lam S) i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi₁ : i ∈ S ∩ W₁
      · have hi₂ : i ∈ S ∩ W₂ := ⟨hi₁.1, hW hi₁.2⟩
        simp [hi₁, hi₂]
      · rw [Set.indicator_of_notMem hi₁]
        exact Set.indicator_apply_nonneg fun hi₂ ↦ hnn S hS i hi₂.1
    exact hle.trans (le_csSup (Set.toFinite _).bddAbove ⟨S, hS, rfl⟩)

/-- Subset-size monotonicity for `uniformSubsetMeasure`: if $n \le w \le |X|$ and
$f : \mathrm{Set}\;X \to \mathbb{R}$ is monotone with respect to inclusion, then the expectation of
$f$ over a uniformly random $n$-subset is at most its expectation over a uniformly random
$w$-subset. -/
theorem integral_uniformSubsetMeasure_mono {X : Type*} [Fintype X] {n w : ℕ}
    (hnw : n ≤ w) (hw : w ≤ Fintype.card X) {f : Set X → ℝ} (hmono : Monotone f) :
    ∫ W', f W' ∂uniformSubsetMeasure X n ≤ ∫ W, f W ∂uniformSubsetMeasure X w := by
  classical
  set M := Fintype.card X
  have hnM : n ≤ M := hnw.trans hw
  rw [integral_uniformSubsetMeasure_eq_sum_powersetCard,
    integral_uniformSubsetMeasure_eq_sum_powersetCard]
  have hpair : ∑ s ∈ (Finset.univ : Finset X).powersetCard w,
        ∑ t ∈ s.powersetCard n, f (t : Set X) ≤
      ∑ s ∈ (Finset.univ : Finset X).powersetCard w,
        ∑ _t ∈ s.powersetCard n, f (s : Set X) :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t ht ↦
      hmono (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp ht).1)
  have hlhs : ∑ s ∈ (Finset.univ : Finset X).powersetCard w,
        ∑ t ∈ s.powersetCard n, f (t : Set X) =
      ((M - n).choose (w - n) : ℝ) *
        ∑ t ∈ (Finset.univ : Finset X).powersetCard n, f (t : Set X) := by
    rw [sum_powersetCard_sum_powersetCard_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hcard : #(((Finset.univ : Finset X).powersetCard w).filter (t ⊆ ·)) =
        (M - n).choose (w - n) := by
      have ht_card : #t = n := (Finset.mem_powersetCard.mp ht).2
      simpa [ht_card, M] using
        Finset.card_filter_powersetCard_subset t Finset.univ w (Finset.subset_univ t)
          (ht_card.le.trans hnw)
    simp [Finset.sum_const, hcard, nsmul_eq_mul]
  have hrhs : ∑ s ∈ (Finset.univ : Finset X).powersetCard w,
        ∑ _t ∈ s.powersetCard n, f (s : Set X) =
      (w.choose n : ℝ) * ∑ s ∈ (Finset.univ : Finset X).powersetCard w, f (s : Set X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_card : #s = w := (Finset.mem_powersetCard.mp hs).2
    simp [Finset.sum_const, Finset.card_powersetCard, hs_card, nsmul_eq_mul]
  rw [hlhs, hrhs] at hpair
  have hchoose : (M.choose w : ℝ) * (w.choose n : ℝ) =
      (M.choose n : ℝ) * ((M - n).choose (w - n) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := M) hnw
  have hMw_pos : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hwn_pos : (0 : ℝ) < (w.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnw)
  have hMn_pos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
  have hsub_pos : (0 : ℝ) < ((M - n).choose (w - n) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hw n))
  have hdiv := div_le_div_of_nonneg_right hpair (mul_pos hMw_pos hwn_pos).le
  have hlhs_div : (((M - n).choose (w - n) : ℝ) *
        ∑ t ∈ (Finset.univ : Finset X).powersetCard n, f (t : Set X)) /
      ((M.choose w : ℝ) * (w.choose n : ℝ)) =
      (M.choose n : ℝ)⁻¹ * ∑ t ∈ (Finset.univ : Finset X).powersetCard n, f (t : Set X) := by
    rw [hchoose]
    field_simp [hMn_pos.ne', hsub_pos.ne']
  have hrhs_div : ((w.choose n : ℝ) *
        ∑ s ∈ (Finset.univ : Finset X).powersetCard w, f (s : Set X)) /
      ((M.choose w : ℝ) * (w.choose n : ℝ)) =
      (M.choose w : ℝ)⁻¹ * ∑ s ∈ (Finset.univ : Finset X).powersetCard w, f (s : Set X) := by
    field_simp [hMw_pos.ne', hwn_pos.ne']
  rwa [hlhs_div, hrhs_div] at hdiv

private lemma sum_powersetCard_sum_indicator_eq {X : Type*} [Fintype X]
    {n w : ℕ} (hn : 1 ≤ n) {s : Finset X} (hs : #s = w) (S : Set X) (g : X → ℝ) :
    ∑ t ∈ s.powersetCard n, ∑ i : X, (S ∩ (t : Set X)).indicator g i =
      ((w - 1).choose (n - 1) : ℝ) * ∑ i : X, (S ∩ (s : Set X)).indicator g i := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S ∩ (s : Set X)
  · have hiS : i ∈ S := hi.1
    have his' : i ∈ s := Finset.mem_coe.mp hi.2
    have hterm : ∀ t ∈ s.powersetCard n,
        (S ∩ (t : Set X)).indicator g i = if {i} ⊆ t then g i else 0 := by
      intro t _
      by_cases hit : i ∈ t
      · have hmem : i ∈ S ∩ (t : Set X) := ⟨hiS, Finset.mem_coe.mpr hit⟩
        simp [hmem, Finset.singleton_subset_iff, hit]
      · have hmem : i ∉ S ∩ (t : Set X) := fun h ↦ hit (Finset.mem_coe.mp h.2)
        simp [hmem, Finset.singleton_subset_iff, hit]
    have hcard : #((s.powersetCard n).filter ({i} ⊆ ·)) = (w - 1).choose (n - 1) := by
      simpa [hs] using Finset.card_filter_powersetCard_subset {i} s n
        (Finset.singleton_subset_iff.mpr his') (by simpa using hn)
    have hind : (S ∩ (s : Set X)).indicator g i = g i := Set.indicator_of_mem hi g
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, hcard, hind,
      nsmul_eq_mul]
  · have hzero : ∀ t ∈ s.powersetCard n, (S ∩ (t : Set X)).indicator g i = 0 := by
      intro t ht
      have hts : (t : Set X) ⊆ (s : Set X) :=
        Finset.coe_subset.mpr (Finset.mem_powersetCard.mp ht).1
      exact Set.indicator_of_notMem (fun (h : i ∈ S ∩ (t : Set X)) ↦ hi ⟨h.1, hts h.2⟩) g
    rw [Finset.sum_eq_zero hzero, Set.indicator_of_notMem hi, mul_zero]

/-- Fractional uniform-subsampling lower bound for nonnegative selector suprema: for
$n \le w \le |X|$ with $1 \le w$ and nonnegative weights $\lambda^S(i) \ge 0$ on $i \in S$ for all
$S \in \mathcal{F}$, sampling a uniformly random $n$-subset $\mathbf{W}'$ recovers at least an
$(n / w)$-fraction in expectation of the supremum over a uniformly random $w$-subset
$\mathbf{W}$. -/
theorem div_mul_integral_uniformSubsetMeasure_sSup_le {X : Type*} [Fintype X] {n w : ℕ}
    (hnw : n ≤ w) (hw_pos : 1 ≤ w) (hw : w ≤ Fintype.card X) {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} (hnn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) :
    ((n : ℝ) / (w : ℝ)) *
        ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
          ∂uniformSubsetMeasure X w ≤
      ∫ W', sSup ((fun S ↦ ∑ i : X, (S ∩ W').indicator (lam S) i) '' ℱ)
        ∂uniformSubsetMeasure X n := by
  let F : Set X → ℝ := fun W ↦ sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
  have hw_pos' : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hw_pos']
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (integral_nonneg fun W' ↦ sSup_sum_indicator_nonneg hnn W') hw_pos'.le
  · rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
    · simp
    · classical
      set M := Fintype.card X
      have hn1 : 1 ≤ n := hn_pos
      have hnM : n ≤ M := hnw.trans hw
      have hlocal : ∀ s ∈ (Finset.univ : Finset X).powersetCard w,
          ((w - 1).choose (n - 1) : ℝ) * F (s : Set X) ≤
            ∑ t ∈ s.powersetCard n, F (t : Set X) := by
        intro s hs
        have hs_card : #s = w := (Finset.mem_powersetCard.mp hs).2
        have hc_pos : (0 : ℝ) < ((w - 1).choose (n - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hnw 1))
        rw [← le_div_iff₀' hc_pos]
        refine csSup_le (hℱ.image _) ?_
        rintro _ ⟨S, hS, rfl⟩
        rw [le_div_iff₀' hc_pos, ← sum_powersetCard_sum_indicator_eq hn1 hs_card S (lam S)]
        exact Finset.sum_le_sum fun t _ ↦ le_csSup (Set.toFinite _).bddAbove ⟨S, hS, rfl⟩
      have hsum := Finset.sum_le_sum hlocal
      rw [← Finset.mul_sum, sum_powersetCard_sum_powersetCard_eq] at hsum
      have hrhs : ∑ t ∈ (Finset.univ : Finset X).powersetCard n,
            ∑ _s ∈ ((Finset.univ : Finset X).powersetCard w).filter (t ⊆ ·), F (t : Set X) =
          ((M - n).choose (w - n) : ℝ) *
            ∑ t ∈ (Finset.univ : Finset X).powersetCard n, F (t : Set X) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht_card : #t = n := (Finset.mem_powersetCard.mp ht).2
        have hcard : #(((Finset.univ : Finset X).powersetCard w).filter (t ⊆ ·)) =
            (M - n).choose (w - n) := by
          simpa [ht_card, M] using
            Finset.card_filter_powersetCard_subset t Finset.univ w (Finset.subset_univ t)
              (ht_card.le.trans hnw)
        simp [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hrhs] at hsum
      have hw_choose : w * (w - 1).choose (n - 1) = n * w.choose n := by
        have h := Nat.add_one_mul_choose_eq (w - 1) (n - 1)
        rw [Nat.sub_add_cancel hw_pos, Nat.sub_add_cancel hn1] at h
        linarith
      have hcoeff : (n : ℝ) * (M.choose n : ℝ) * ((M - n).choose (w - n) : ℝ) =
          (w : ℝ) * (M.choose w : ℝ) * ((w - 1).choose (n - 1) : ℝ) := by
        norm_cast
        calc n * M.choose n * (M - n).choose (w - n)
            = n * (M.choose n * (M - n).choose (w - n)) := by ring
          _ = n * (M.choose w * w.choose n) := by rw [← Nat.choose_mul (n := M) hnw]
          _ = M.choose w * (n * w.choose n) := by ring
          _ = M.choose w * (w * (w - 1).choose (n - 1)) := by rw [← hw_choose]
          _ = w * M.choose w * (w - 1).choose (n - 1) := by ring
      have hMw_pos : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
      have hMn_pos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
      have hsub_pos : (0 : ℝ) < ((M - n).choose (w - n) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hw n))
      change (n : ℝ) * ∫ W, F W ∂uniformSubsetMeasure X w ≤
        (∫ W', F W' ∂uniformSubsetMeasure X n) * (w : ℝ)
      rw [integral_uniformSubsetMeasure_eq_sum_powersetCard,
        integral_uniformSubsetMeasure_eq_sum_powersetCard]
      have hcross : (n : ℝ) * (M.choose n : ℝ) *
            ∑ s ∈ (Finset.univ : Finset X).powersetCard w, F (s : Set X) ≤
          (w : ℝ) * (M.choose w : ℝ) *
            ∑ t ∈ (Finset.univ : Finset X).powersetCard n, F (t : Set X) := by
        have hc_pos : (0 : ℝ) < ((w - 1).choose (n - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hnw 1))
        refine le_of_mul_le_mul_left ?_ (mul_pos hc_pos hsub_pos)
        calc ((w - 1).choose (n - 1) : ℝ) * ((M - n).choose (w - n) : ℝ) *
              ((n : ℝ) * (M.choose n : ℝ) *
                ∑ s ∈ (Finset.univ : Finset X).powersetCard w, F (s : Set X))
            = ((n : ℝ) * (M.choose n : ℝ) * ((M - n).choose (w - n) : ℝ)) *
                (((w - 1).choose (n - 1) : ℝ) *
                  ∑ s ∈ (Finset.univ : Finset X).powersetCard w, F (s : Set X)) := by ring
          _ = ((w : ℝ) * (M.choose w : ℝ) * ((w - 1).choose (n - 1) : ℝ)) *
                (((w - 1).choose (n - 1) : ℝ) *
                  ∑ s ∈ (Finset.univ : Finset X).powersetCard w, F (s : Set X)) := by rw [hcoeff]
          _ ≤ ((w : ℝ) * (M.choose w : ℝ) * ((w - 1).choose (n - 1) : ℝ)) *
                (((M - n).choose (w - n) : ℝ) *
                  ∑ t ∈ (Finset.univ : Finset X).powersetCard n, F (t : Set X)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = ((w - 1).choose (n - 1) : ℝ) * ((M - n).choose (w - n) : ℝ) *
                ((w : ℝ) * (M.choose w : ℝ) *
                  ∑ t ∈ (Finset.univ : Finset X).powersetCard n, F (t : Set X)) := by ring
      have hdiv := div_le_div_of_nonneg_right hcross (mul_pos hMw_pos hMn_pos).le
      have hl : ((n : ℝ) * (M.choose n : ℝ) *
            ∑ s ∈ (Finset.univ : Finset X).powersetCard w, F (s : Set X)) /
          ((M.choose w : ℝ) * (M.choose n : ℝ)) =
          (n : ℝ) * ((M.choose w : ℝ)⁻¹ *
            ∑ s ∈ (Finset.univ : Finset X).powersetCard w, F (s : Set X)) := by
        field_simp [hMw_pos.ne', hMn_pos.ne']
      have hr : ((w : ℝ) * (M.choose w : ℝ) *
            ∑ t ∈ (Finset.univ : Finset X).powersetCard n, F (t : Set X)) /
          ((M.choose w : ℝ) * (M.choose n : ℝ)) =
          ((M.choose n : ℝ)⁻¹ *
            ∑ t ∈ (Finset.univ : Finset X).powersetCard n, F (t : Set X)) * (w : ℝ) := by
        field_simp [hMw_pos.ne', hMn_pos.ne']
      rwa [hl, hr] at hdiv

end Subsampling

/-! ### 2. Set-Bernoulli Singleton Mass, Binomial Cardinality Law, and Slice Conditioning -/

section SliceConditioning

/-- Exact real singleton probability under `setBer(Set.univ, p)` on a finite ground type $X$:
$\mathbb{P}(X_p = A) = p^{|A|} (1 - p)^{|X| - |A|}$. -/
theorem setBernoulli_univ_real_singleton {X : Type*} [Fintype X] (p : unitInterval) (A : Set X) :
    (setBer((Set.univ : Set X), p)).real {A} =
      (p : ℝ) ^ A.ncard * (1 - (p : ℝ)) ^ (Fintype.card X - A.ncard) := by
  classical
  let B : Finset X := A.toFinset
  let C : Finset X := Aᶜ.toFinset
  have heq : ({A} : Set (Set X)) =
      {S : Set X | (B : Set X) ⊆ S ∧ Disjoint (C : Set X) S} := by
    ext S
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, B, C, Set.coe_toFinset,
      Set.disjoint_compl_left_iff_subset]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ Set.Subset.antisymm h2 h1⟩
  have hBC : Disjoint B C :=
    Finset.disjoint_coe.mp (by simp [B, C, disjoint_compl_right])
  have hcardB : #B = A.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hC_eq : C = Finset.univ \ B := by
    ext x; simp [B, C]
  have hcardC : #C = Fintype.card X - A.ncard := by
    rw [hC_eq, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hcardB]
  rw [heq, setBernoulli_real_subset_inter_disjoint_finset p (Set.subset_univ _) (Set.subset_univ _)
    hBC, hcardB, hcardC]

private lemma map_ncard_setBernoulli_univ {X : Type*} [Fintype X] (p : unitInterval) :
    (setBer((Set.univ : Set X), p)).map Set.ncard = Bin(Fintype.card X, p) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [map_ncard_setBernoulli_singleton Set.finite_univ, binomial_singleton, Set.ncard_univ,
    Nat.card_eq_fintype_card]

private lemma setBernoulli_univ_real_ncard_mem {X : Type*} [Fintype X] (p : unitInterval)
    (s : Set ℕ) :
    (setBer((Set.univ : Set X), p)).real {A : Set X | A.ncard ∈ s} =
      (Bin(Fintype.card X, p)).real s := by
  rw [← map_ncard_setBernoulli_univ (X := X) p]
  simp_rw [measureReal_def]
  rw [map_ncard_setBernoulli_apply]
  simp

/-- Under `setBer(Set.univ, p)` on a finite ground type $X$, the probability that the random subset
has cardinality $k$ equals the binomial point mass $\mathrm{Bin}(|X|, p)\{k\}$. -/
theorem setBernoulli_univ_real_ncard_eq {X : Type*} [Fintype X] (p : unitInterval) (k : ℕ) :
    (setBer((Set.univ : Set X), p)).real {A : Set X | A.ncard = k} =
      (Bin(Fintype.card X, p)).real {k} :=
  setBernoulli_univ_real_ncard_mem p {k}

/-- Under `setBer(Set.univ, p)` on a finite ground type $X$, the upper cardinality tail
$\{A \subseteq X \mid N \le |A|\}$ has probability $\mathrm{Bin}(|X|, p)([N, \infty))$. -/
theorem setBernoulli_univ_real_ncard_ge {X : Type*} [Fintype X] (p : unitInterval) (N : ℕ) :
    (setBer((Set.univ : Set X), p)).real {A : Set X | N ≤ A.ncard} =
      (Bin(Fintype.card X, p)).real (Set.Ici N) :=
  setBernoulli_univ_real_ncard_mem p (Set.Ici N)

/-- Slice-conditioning identity for `setBer(Set.univ, p)`: the expectation of any function
$f : \mathrm{Set}\;X \to \mathbb{R}$ decomposes across cardinality slices $0 \le k \le |X|$ as the
binomial weight $\mathrm{Bin}(|X|, p)\{k\}$ times the uniform $k$-subset expectation of $f$. -/
theorem integral_setBernoulli_univ_eq_sum_uniformSubsetMeasure {X : Type*} [Fintype X]
    (p : unitInterval) (f : Set X → ℝ) :
    ∫ A, f A ∂setBer(Set.univ, p) =
      ∑ k ∈ Finset.range (Fintype.card X + 1),
        (Bin(Fintype.card X, p)).real {k} * ∫ W, f W ∂uniformSubsetMeasure X k := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Set X)),
      A.ncard ∈ Finset.range (Fintype.card X + 1) := by
    intro A _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ A)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ Fintype.card X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfilter : Finset.univ.filter (fun A : Set X ↦ A.ncard = k) =
      {W : Set X | W.ncard = k}.toFinset := by
    ext W; simp
  have hterm : ∀ A ∈ {W : Set X | W.ncard = k}.toFinset,
      (setBer((Set.univ : Set X), p)).real {A} * f A =
        ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (Fintype.card X - k)) * f A := by
    intro A hA
    have hAk : A.ncard = k := by simpa using hA
    rw [setBernoulli_univ_real_singleton, hAk]
  have hchoose_ne : ((Fintype.card X).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  rw [hfilter, Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_real_singleton,
    integral_uniformSubsetMeasure]
  field_simp [hchoose_ne]

/-- Monotone slice-conditioning tail lower bound: if $N \le |X|$ and
$f : \mathrm{Set}\;X \to \mathbb{R}$ is nonnegative and monotone, then the expectation of $f$ under
`setBer(Set.univ, p)` is bounded below by $\mathbb{P}(|X_p| \ge N)$ times the expectation of $f$
under `uniformSubsetMeasure X N`. -/
theorem tail_mul_integral_uniformSubsetMeasure_le_integral_setBernoulli {X : Type*} [Fintype X]
    (p : unitInterval) {N : ℕ} (hN : N ≤ Fintype.card X) {f : Set X → ℝ}
    (hnn : ∀ A, 0 ≤ f A) (hmono : Monotone f) :
    (setBer((Set.univ : Set X), p)).real {A : Set X | N ≤ A.ncard} *
        ∫ W, f W ∂uniformSubsetMeasure X N ≤
      ∫ A, f A ∂setBer(Set.univ, p) := by
  classical
  set M := Fintype.card X
  have htail_eq : (setBer((Set.univ : Set X), p)).real {A : Set X | N ≤ A.ncard} =
      ∑ k ∈ Finset.Ico N (M + 1), (Bin(M, p)).real {k} := by
    have hset : {A : Set X | N ≤ A.ncard} =
        ⋃ k ∈ Finset.Ico N (M + 1), {A : Set X | A.ncard = k} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico, exists_prop]
      refine ⟨fun hNA ↦ ⟨A.ncard, ⟨hNA, Nat.lt_succ_of_le ?_⟩, rfl⟩, ?_⟩
      · simpa [M, Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ A)
      · rintro ⟨k, ⟨hNk, -⟩, rfl⟩; exact hNk
    have hdisj : (Finset.Ico N (M + 1) : Set ℕ).PairwiseDisjoint
        (fun k : ℕ ↦ {A : Set X | A.ncard = k}) := by
      intro i _ j _ hij
      change Disjoint {A : Set X | A.ncard = i} {A : Set X | A.ncard = j}
      rw [Set.disjoint_left]
      intro A hAi hAj
      exact hij (hAi.symm.trans hAj)
    rw [hset, measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete)]
    exact Finset.sum_congr rfl fun k _ ↦ setBernoulli_univ_real_ncard_eq p k
  rw [htail_eq, Finset.sum_mul, integral_setBernoulli_univ_eq_sum_uniformSubsetMeasure,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hN)]
  have hhead_nn : 0 ≤ ∑ k ∈ Finset.range N,
      (Bin(M, p)).real {k} * ∫ W, f W ∂uniformSubsetMeasure X k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg measureReal_nonneg (integral_nonneg hnn)
  have htail_le : ∑ k ∈ Finset.Ico N (M + 1),
        (Bin(M, p)).real {k} * ∫ W, f W ∂uniformSubsetMeasure X N ≤
      ∑ k ∈ Finset.Ico N (M + 1),
        (Bin(M, p)).real {k} * ∫ W, f W ∂uniformSubsetMeasure X k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    exact mul_le_mul_of_nonneg_left
      (integral_uniformSubsetMeasure_mono hk.1 (Nat.lt_succ_iff.mp hk.2) hmono)
      measureReal_nonneg
  linarith

end SliceConditioning

/-! ### 3. Cardinality Tail Bounds and Unified $1 / (4 K)$ Selector Comparison -/

section TailAndComparison

/-- Under `setBer(Set.univ, p)` on any finite ground type $X$, at least half the probability mass
lies in $\{A \subseteq X \mid \lfloor |X| p \rfloor \le |A|\}$. -/
theorem one_half_le_setBernoulli_univ_real_floor_le_ncard {X : Type*} [Fintype X]
    (p : unitInterval) :
    1 / 2 ≤ (setBer((Set.univ : Set X), p)).real
      {A : Set X | ⌊(Fintype.card X : ℝ) * (p : ℝ)⌋₊ ≤ A.ncard} := by
  rw [setBernoulli_univ_real_ncard_ge]
  exact one_half_le_binomial_real_Ici_floor (Fintype.card X) p

/-- When $1 / 2 \le |X| p$, a random subset $X_p \sim \mathrm{setBer}(\mathrm{univ}, p)$ is
nonempty with probability strictly greater than $1 / 4$. -/
theorem one_fourth_lt_setBernoulli_univ_real_one_le_ncard {X : Type*} [Fintype X]
    {p : unitInterval} (hnp : 1 / 2 ≤ (Fintype.card X : ℝ) * (p : ℝ)) :
    1 / 4 < (setBer((Set.univ : Set X), p)).real {A : Set X | 1 ≤ A.ncard} := by
  have hcompl : {A : Set X | 1 ≤ A.ncard} = ({(∅ : Set X)} : Set (Set X))ᶜ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Nat.one_le_iff_ne_zero]
    exact not_congr (Set.ncard_eq_zero (hs := Set.toFinite A))
  rw [hcompl, measureReal_compl (measurableSet_singleton_set ∅), probReal_univ,
    setBernoulli_univ_real_singleton]
  simp only [Set.ncard_empty, pow_zero, one_mul, tsub_zero]
  set M := Fintype.card X
  have hpow_le : (1 - (p : ℝ)) ^ M ≤ Real.exp (-(M : ℝ) * (p : ℝ)) := by
    calc (1 - (p : ℝ)) ^ M
        ≤ (Real.exp (-(p : ℝ))) ^ M :=
          pow_le_pow_left₀ (unitInterval.one_sub_nonneg p)
            (by linarith [Real.add_one_le_exp (-(p : ℝ))]) M
      _ = Real.exp (-(M : ℝ) * (p : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  have hexp_le : Real.exp (-(M : ℝ) * (p : ℝ)) ≤ Real.exp (-1 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_half : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
    nlinarith
  linarith

/-- Unified $1 / (4 K)$ subsampling and slice-conditioning lower bound: for $K \ge 2$,
$1 / 2 < |X| p$, and nonnegative selector weights $\lambda^S(i) \ge 0$ on $i \in S$ for all
$S \in \mathcal{F}$, the `setBer(Set.univ, p)` expected supremum is at least $1 / (4 K)$ times the
`uniformSubsetMeasure` expected supremum at subset size $\min(\lfloor K |X| p \rfloor, |X|)$. -/
theorem one_div_four_mul_integral_uniformSubsetMeasure_min_le_integral_setBernoulli
    {X : Type*} [Fintype X] {p : unitInterval} {K : ℝ} (hK : 2 ≤ K)
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ} (hnn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hnp : 1 / 2 < (Fintype.card X : ℝ) * (p : ℝ)) :
    (1 / (4 * K)) *
        ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
          ∂uniformSubsetMeasure X (min ⌊K * (Fintype.card X : ℝ) * (p : ℝ)⌋₊ (Fintype.card X)) ≤
      ∫ A, sSup ((fun S ↦ ∑ i : X, (S ∩ A).indicator (lam S) i) '' ℱ)
        ∂setBer(Set.univ, p) := by
  set M := Fintype.card X
  set w := min ⌊K * (M : ℝ) * (p : ℝ)⌋₊ M
  let F : Set X → ℝ := fun W ↦ sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
  have hK_pos : 0 < K := by linarith
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    have h0 : M = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at hnp
    norm_num at hnp
  have hKMp_gt1 : 1 < K * (M : ℝ) * (p : ℝ) := by nlinarith
  have hfloor_pos : 1 ≤ ⌊K * (M : ℝ) * (p : ℝ)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hKMp_gt1.le)
  have hw_pos : 1 ≤ w := le_min hfloor_pos hM_pos
  have hw_pos' : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
  have hw_le_M : w ≤ M := min_le_right _ _
  have hw_real_le : (w : ℝ) ≤ K * (M : ℝ) * (p : ℝ) := by
    have h1 : (w : ℝ) ≤ (⌊K * (M : ℝ) * (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    exact h1.trans (Nat.floor_le (by linarith))
  have hIw_nn : 0 ≤ ∫ W, F W ∂uniformSubsetMeasure X w :=
    integral_nonneg fun W ↦ sSup_sum_indicator_nonneg hnn W
  by_cases hnp1 : 1 ≤ (M : ℝ) * (p : ℝ)
  · set N := ⌊(M : ℝ) * (p : ℝ)⌋₊
    have hN_pos : 1 ≤ N := Nat.le_floor (by exact_mod_cast hnp1)
    have hN_le_floor : N ≤ ⌊K * (M : ℝ) * (p : ℝ)⌋₊ :=
      Nat.floor_mono (by nlinarith)
    have hN_le_M : N ≤ M := by
      refine Nat.floor_le_of_le ?_
      simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one p) (Nat.cast_nonneg M)
    have hNw : N ≤ w := le_min hN_le_floor hN_le_M
    have hMp_lt_twoN : (M : ℝ) * (p : ℝ) < 2 * (N : ℝ) := by
      have hlt : (M : ℝ) * (p : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      linarith
    have hratio : 1 / (2 * K) ≤ (N : ℝ) / (w : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hw_pos']
      nlinarith
    have hIN_nn : 0 ≤ ∫ W', F W' ∂uniformSubsetMeasure X N :=
      integral_nonneg fun W' ↦ sSup_sum_indicator_nonneg hnn W'
    calc (1 / (4 * K)) * ∫ W, F W ∂uniformSubsetMeasure X w
        = (1 / 2) * ((1 / (2 * K)) * ∫ W, F W ∂uniformSubsetMeasure X w) := by ring
      _ ≤ (1 / 2) * (((N : ℝ) / (w : ℝ)) * ∫ W, F W ∂uniformSubsetMeasure X w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hIw_nn) (by norm_num)
      _ ≤ (1 / 2) * ∫ W', F W' ∂uniformSubsetMeasure X N :=
          mul_le_mul_of_nonneg_left
            (div_mul_integral_uniformSubsetMeasure_sSup_le hNw hw_pos hw_le_M hnn) (by norm_num)
      _ ≤ (setBer((Set.univ : Set X), p)).real {A : Set X | N ≤ A.ncard} *
            ∫ W', F W' ∂uniformSubsetMeasure X N :=
          mul_le_mul_of_nonneg_right (one_half_le_setBernoulli_univ_real_floor_le_ncard p) hIN_nn
      _ ≤ ∫ A, F A ∂setBer(Set.univ, p) :=
          tail_mul_integral_uniformSubsetMeasure_le_integral_setBernoulli p hN_le_M
            (fun A ↦ sSup_sum_indicator_nonneg hnn A) (monotone_sSup_sum_indicator hnn)
  · have hnp_lt1 : (M : ℝ) * (p : ℝ) < 1 := not_le.mp hnp1
    have hratio : 1 / K ≤ (1 : ℝ) / (w : ℝ) := by
      rw [div_le_div_iff₀ hK_pos hw_pos']
      nlinarith
    have hI1_nn : 0 ≤ ∫ W', F W' ∂uniformSubsetMeasure X 1 :=
      integral_nonneg fun W' ↦ sSup_sum_indicator_nonneg hnn W'
    calc (1 / (4 * K)) * ∫ W, F W ∂uniformSubsetMeasure X w
        = (1 / 4) * ((1 / K) * ∫ W, F W ∂uniformSubsetMeasure X w) := by ring
      _ ≤ (1 / 4) * (((1 : ℕ) : ℝ) / (w : ℝ) * ∫ W, F W ∂uniformSubsetMeasure X w) := by
          rw [Nat.cast_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hIw_nn) (by norm_num)
      _ ≤ (1 / 4) * ∫ W', F W' ∂uniformSubsetMeasure X 1 :=
          mul_le_mul_of_nonneg_left
            (div_mul_integral_uniformSubsetMeasure_sSup_le hw_pos hw_pos hw_le_M hnn)
            (by norm_num)
      _ ≤ (setBer((Set.univ : Set X), p)).real {A : Set X | 1 ≤ A.ncard} *
            ∫ W', F W' ∂uniformSubsetMeasure X 1 :=
          mul_le_mul_of_nonneg_right
            (one_fourth_lt_setBernoulli_univ_real_one_le_ncard hnp.le).le hI1_nn
      _ ≤ ∫ A, F A ∂setBer(Set.univ, p) :=
          tail_mul_integral_uniformSubsetMeasure_le_integral_setBernoulli p hM_pos
            (fun A ↦ sSup_sum_indicator_nonneg hnn A) (monotone_sSup_sum_indicator hnn)

end TailAndComparison

/-! ### 4. Concrete `[Nontrivial]` Evaluations and Strictness Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `[Nontrivial]` evaluation of `setBernoulli_univ_real_singleton` on `Fin 2` at
$p = 1 / 3$ and $A = \{0\}$: $(1 / 3)^1 (1 - 1 / 3)^{2 - 1} = 2 / 9$. -/
theorem setBernoulli_univ_real_singleton_fin_two :
    (setBer((Set.univ : Set (Fin 2)), ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩)).real
      {{(0 : Fin 2)}} = 2 / 9 := by
  rw [setBernoulli_univ_real_singleton]
  simp only [Set.ncard_singleton, Fintype.card_fin]
  norm_num

/-- Concrete `[Nontrivial]` evaluation of `integral_uniformSubsetMeasure` on `Fin 2` for the
coordinate indicator $W \mapsto \mathbf{1}_{0 \in W}$ at subset sizes $w = 1$ and $w = 2$. -/
theorem integral_uniformSubsetMeasure_indicator_fin_two :
    (∫ W : Set (Fin 2), W.indicator (fun _ ↦ (1 : ℝ)) 0 ∂uniformSubsetMeasure (Fin 2) 1 = 1 / 2) ∧
      (∫ W : Set (Fin 2), W.indicator (fun _ ↦ (1 : ℝ)) 0 ∂uniformSubsetMeasure (Fin 2) 2 = 1) := by
  refine ⟨?_, ?_⟩
  · rw [integral_uniformSubsetMeasure_eq_sum_powersetCard]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    rw [hpow, Finset.sum_pair hne]
    simp [Fintype.card_fin]
  · rw [integral_uniformSubsetMeasure_eq_sum_powersetCard]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    rw [hpow, Finset.sum_singleton]
    simp [Fintype.card_fin]

/-- Strict subset-size expectation witness on `Fin 2` demonstrating that the inequality in
`integral_uniformSubsetMeasure_mono` can be strict. -/
theorem integral_uniformSubsetMeasure_strict_lt_fin_two :
    ∫ W' : Set (Fin 2), W'.indicator (fun _ ↦ (1 : ℝ)) 0 ∂uniformSubsetMeasure (Fin 2) 1 <
      ∫ W : Set (Fin 2), W.indicator (fun _ ↦ (1 : ℝ)) 0 ∂uniformSubsetMeasure (Fin 2) 2 := by
  obtain ⟨h1, h2⟩ := integral_uniformSubsetMeasure_indicator_fin_two
  linarith

end Witnesses

end Papers.arxiv_2204_10309
