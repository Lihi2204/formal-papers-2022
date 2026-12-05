module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.HoudayerDistributions
public import Papers.arxiv_2211_11556.Percolation1D
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Expected Number of Flips, Unordered Reachable Pairs, and 1D Path Asymptotics

Formalization of unordered reachable pairs, independent coin-flip realization of the uniform
cluster-combination distribution, true flip count and expected flip count of generalized Houdayer
moves, constant-cluster-size derivations, and exact finite-size and asymptotic expected-flip
analysis on `SimpleGraph.pathGraph n` from `arXiv:2211.11556v1` under standard Lean axioms.

## Main declarations
- **Unordered pairs & Bernoulli selection**: `unorderedReachablePairs`, `sym2_houdayerMove_sdiff`,
  `two_mul_card_unorderedReachablePairs`, `card_unorderedReachablePairs_of_ne`,
  `card_unorderedReachablePairs_of_eq`, `bernoulliSelectClusters`,
  `bernoulliHomMeasure_half_selectClusters_eq_uccDist`.
- **True & expected flips**: `trueFlipCount`, `trueFlipCount_sdiff`, `two_mul_trueFlipCount_le`,
  `trueFlipCount_le_div_two`, `trueFlipCount_eq_min_hammingDistance`, `pairExpectedFlips`,
  `expectedFlips`, `uniformPairDist`, `isProbDist_uniformPairDist`,
  `pairExpectedFlips_le_half_clusterFlipCount`, `sum_uniformPairDist_mul_clusterFlipCount`,
  `expectedFlips_uniformPairDist_le_quarter_card`.
- **Constant cluster size `3`**: `pairExpectedFlips_of_card_eq_three`,
  `pairExpectedFlips_origDist_of_card_eq_one`, `pairExpectedFlips_origDist_of_card_eq_three`,
  `pairExpectedFlips_uccDist_of_card_eq_three`, `pairExpectedFlips_uccDist_of_card_eq_three_bounds`.
- **1D path graph (`SimpleGraph.pathGraph n`)**: `sum_powerset_sub_clusterFlipCount_sq`,
  `pairExpectedFlips_uccDist_ge`, `sum_uniformPairDist_sq_card_pathGraph`,
  `expectedFlips_pathGraph_uccDist_bounds`, `tendsto_expectedFlips_pathGraph_origDist`,
  `witnessPair4`, `pathGraph4_witness_properties`.

## Source correspondence
- `houdayer_moves/generalized_houdayer_move.tex`
  (`arXiv:2211.11556v1`):
  Remark 4.1(1) (L49–55): `unorderedReachablePairs`, `card_unorderedReachablePairs_of_ne`,
  `card_unorderedReachablePairs_of_eq`; Section 4.2 (L61): `bernoulliSelectClusters`,
  `bernoulliHomMeasure_half_selectClusters_eq_uccDist`; Section 4.3 Eq. (8)–(9) (L82–93):
  `trueFlipCount`, `pairExpectedFlips`, `expectedFlips`, `uniformPairDist`,
  `expectedFlips_uniformPairDist_le_quarter_card`; Example 4.1 (L94–114):
  `expectedFlips_pathGraph_uccDist_bounds`, `tendsto_expectedFlips_pathGraph_origDist`,
  `pathGraph4_witness_properties`.
- `tail/appendix.tex` (`arXiv:2211.11556v1`):
  Remark B.2 (L44–46): `two_mul_trueFlipCount_le`, `trueFlipCount_le_div_two`; Appendix E
  (L155–194): `pairExpectedFlips_of_card_eq_three`, `pairExpectedFlips_origDist_of_card_eq_three`,
  `pairExpectedFlips_uccDist_of_card_eq_three`, `pairExpectedFlips_uccDist_of_card_eq_three_bounds`.
-/

public section

namespace Papers.arxiv_2211_11556

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Topology

/-! ### Unordered reachable pairs and independent Bernoulli cluster selection -/

section UnorderedPairsAndBernoulli

/-- Finite set of unordered configuration pairs reachable from `p` via a Houdayer move on `G`. -/
noncomputable def unorderedReachablePairs {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : Finset (Sym2 (V → α)) :=
  let _ : DecidableEq (Sym2 (V → α)) := Classical.decEq _
  (houdayerClusters G p).powerset.image (fun T ↦ s((houdayerMove p T).1, (houdayerMove p T).2))

/-- Definitional unfolding of `unorderedReachablePairs`. -/
theorem unorderedReachablePairs_def {V α : Type*} [Fintype V] [DecidableEq (Sym2 (V → α))]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    unorderedReachablePairs G p = (houdayerClusters G p).powerset.image
      (fun T ↦ s((houdayerMove p T).1, (houdayerMove p T).2)) := by
  ext q; dsimp only [unorderedReachablePairs]; simp only [Finset.mem_image]

/-- Membership characterization for `unorderedReachablePairs G p`. -/
@[simp, grind =] theorem mem_unorderedReachablePairs_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (q : Sym2 (V → α)) :
    q ∈ unorderedReachablePairs G p ↔
      ∃ T ⊆ houdayerClusters G p, s((houdayerMove p T).1, (houdayerMove p T).2) = q := by
  classical rw [unorderedReachablePairs_def, Finset.mem_image]; simp only [Finset.mem_powerset]

/-- Complementary cluster combinations produce the same unordered configuration pair. -/
theorem sym2_houdayerMove_sdiff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ⊆ houdayerClusters G p) :
    s((houdayerMove p (houdayerClusters G p \ T)).1,
      (houdayerMove p (houdayerClusters G p \ T)).2) =
      s((houdayerMove p T).1, (houdayerMove p T).2) := by
  rw [houdayerMove_sdiff_eq_swap G p hT, Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]

private lemma sym2_houdayerMove_eq_iff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) {T₁ T₂ : Finset (Finset V)}
    (hT₁ : T₁ ⊆ houdayerClusters G p) (hT₂ : T₂ ⊆ houdayerClusters G p) :
    s((houdayerMove p T₁).1, (houdayerMove p T₁).2) =
        s((houdayerMove p T₂).1, (houdayerMove p T₂).2) ↔
      T₁ = T₂ ∨ T₁ = houdayerClusters G p \ T₂ := by
  rw [Sym2.eq_iff]; refine ⟨?_, by
    rintro (rfl | rfl) <;> [exact Or.inl ⟨rfl, rfl⟩;
      exact (houdayerMove_sdiff_eq_swap G p hT₂).symm ▸ Or.inr ⟨rfl, rfl⟩]⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl (houdayerMove_injOn_powerset G p
      (mem_powerset.mpr hT₁) (mem_powerset.mpr hT₂) (Prod.ext h1 h2))
  · exact Or.inr (houdayerMove_injOn_powerset G p (mem_powerset.mpr hT₁)
      (mem_powerset.mpr sdiff_subset)
      ((Prod.ext h1 h2).trans (houdayerMove_sdiff_eq_swap G p hT₂).symm))

/-- When `p.1 ≠ p.2`, `2 * (unorderedReachablePairs G p).card = 2 ^ (houdayerClusters G p).card`. -/
theorem two_mul_card_unorderedReachablePairs {V α : Type*} [Fintype V]
    (G : SimpleGraph V) {p : (V → α) × (V → α)} (hp : p.1 ≠ p.2) :
    2 * (unorderedReachablePairs G p).card = 2 ^ (houdayerClusters G p).card := by
  classical
  let C := houdayerClusters G p
  let f : Finset (Finset V) → Sym2 (V → α) := fun T ↦ s((houdayerMove p T).1, (houdayerMove p T).2)
  have hC_ne : C.Nonempty :=
    nonempty_iff_ne_empty.mpr (mt (houdayerClusters_eq_empty_iff G p).mp hp)
  have hf_fiber : ∀ q ∈ unorderedReachablePairs G p,
      (C.powerset.filter (fun T ↦ f T = q)).card = 2 := fun q hq ↦ by
    rw [unorderedReachablePairs_def] at hq; obtain ⟨T₀, hT₀P, rfl⟩ := mem_image.mp hq
    have hT₀ : T₀ ⊆ C := mem_powerset.mp hT₀P
    have hset : C.powerset.filter (fun T ↦ f T = f T₀) = {T₀, C \ T₀} := by
      ext T; simp only [mem_filter, mem_powerset, mem_insert, mem_singleton]
      exact ⟨fun ⟨hT, heq⟩ ↦ (sym2_houdayerMove_eq_iff G p hT hT₀).mp heq, by
        rintro (rfl | rfl) <;>
          [exact ⟨hT₀, rfl⟩; exact ⟨sdiff_subset, sym2_houdayerMove_sdiff G p hT₀⟩]⟩
    have hne : T₀ ≠ C \ T₀ := fun heq ↦ by
      obtain ⟨D, hDC⟩ := hC_ne
      by_cases hDT : D ∈ T₀
      · exact (Finset.mem_sdiff.mp (heq ▸ hDT)).2 hDT
      · exact hDT (heq.symm ▸ Finset.mem_sdiff.mpr ⟨hDC, hDT⟩)
    rw [hset, card_pair hne]
  have hsum := Finset.card_eq_sum_card_image f C.powerset
  change C.powerset.card = ∑ q ∈ C.powerset.image f, _ at hsum
  rw [← unorderedReachablePairs_def, card_powerset, sum_congr rfl hf_fiber, sum_const,
    smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

/-- When `p.1 ≠ p.2`, the Houdayer move reaches `2 ^ ((houdayerClusters G p).card - 1)` unordered
pairs. -/
theorem card_unorderedReachablePairs_of_ne {V α : Type*} [Fintype V]
    (G : SimpleGraph V) {p : (V → α) × (V → α)} (hp : p.1 ≠ p.2) :
    (unorderedReachablePairs G p).card = 2 ^ ((houdayerClusters G p).card - 1) := by
  have hC_pos : 1 ≤ (houdayerClusters G p).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mt (houdayerClusters_eq_empty_iff G p).mp hp))
  have h2 := two_mul_card_unorderedReachablePairs G hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hC_pos
  rw [hk, pow_succ'] at h2; rw [hk, Nat.add_sub_cancel]; omega

/-- When `p.1 = p.2`, `unorderedReachablePairs G p` has cardinality `1`. -/
theorem card_unorderedReachablePairs_of_eq {V α : Type*} [Fintype V]
    (G : SimpleGraph V) {p : (V → α) × (V → α)} (hp : p.1 = p.2) :
    (unorderedReachablePairs G p).card = 1 := by
  classical rw [unorderedReachablePairs_def, (houdayerClusters_eq_empty_iff G p).mpr hp]; simp

/-- Subset of `C` selected by a Boolean indicator `ω : C → Bool` on the clusters of `C`. -/
def bernoulliSelectClusters {V : Type*} (C : Finset (Finset V)) (ω : C → Bool) :
    Finset (Finset V) :=
  (Finset.univ.filter (fun D : C ↦ ω D = true)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `bernoulliSelectClusters`. -/
theorem bernoulliSelectClusters_def {V : Type*} (C : Finset (Finset V)) (ω : C → Bool) :
    bernoulliSelectClusters C ω =
      (Finset.univ.filter (fun D : C ↦ ω D = true)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

/-- Membership characterization for `bernoulliSelectClusters C ω`. -/
@[simp, grind =] theorem mem_bernoulliSelectClusters_iff {V : Type*} (C : Finset (Finset V))
    (ω : C → Bool) (D : Finset V) :
    D ∈ bernoulliSelectClusters C ω ↔ ∃ hD : D ∈ C, ω ⟨D, hD⟩ = true := by
  simp [bernoulliSelectClusters_def]

/-- Selecting each cluster of `houdayerClusters G p` independently with probability `1/2` realizes
`uccDist G p`. -/
theorem bernoulliHomMeasure_half_selectClusters_eq_uccDist {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (T : Finset (Finset V)) :
    (bernoulliHomMeasure (houdayerClusters G p) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {ω | bernoulliSelectClusters (houdayerClusters G p) ω = T} = uccDist G p T := by
  classical
  let C := houdayerClusters G p
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  by_cases hT : T ∈ C.powerset
  · have hTC : T ⊆ C := mem_powerset.mp hT
    let ω₀ : C → Bool := fun D ↦ decide (D.1 ∈ T)
    have hset : {ω : C → Bool | bernoulliSelectClusters C ω = T} = {ω₀} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.ext_iff,
        mem_bernoulliSelectClusters_iff, funext_iff, Subtype.forall]
      refine ⟨fun h D hD ↦ ?_, fun h D ↦ ⟨fun ⟨hD, hω⟩ ↦ by simpa [ω₀, hω] using (h D hD).symm,
        fun hDT ↦ ⟨hTC hDT, by simpa [ω₀, hDT] using h D (hTC hDT)⟩⟩⟩
      by_cases hDT : D ∈ T
      · obtain ⟨_, hω⟩ := (h D).mpr hDT; simp [ω₀, hDT, hω]
      · cases hω : ω ⟨D, hD⟩ <;> [simp [ω₀, hDT]; exact absurd ((h D).mp ⟨hD, hω⟩) hDT]
    change (bernoulliHomMeasure C half).real {ω | bernoulliSelectClusters C ω = T} = _
    rw [hset, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton,
      uccDist_apply_of_mem G p hT, prod_congr rfl fun i _ ↦ (by cases ω₀ i <;> norm_num [half] :
        (if ω₀ i = true then (half : ℝ) else 1 - (half : ℝ)) = 1 / 2),
      prod_const, card_univ, Fintype.card_coe, one_div_pow]
  · have hempty : {ω : C → Bool | bernoulliSelectClusters C ω = T} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro ω hω; apply hT; rw [mem_powerset]
      intro D hDT; rw [← hω, mem_bernoulliSelectClusters_iff] at hDT; exact hDT.1
    change (bernoulliHomMeasure C half).real {ω | bernoulliSelectClusters C ω = T} = _
    rw [hempty, measureReal_empty, uccDist_apply_of_notMem G p hT]

end UnorderedPairsAndBernoulli

/-! ### True flip count, expected flips, and general upper bounds -/

section ExpectedFlipsGeneral

/-- True number of flips performed by cluster combination `T` relative to `C`. -/
noncomputable def trueFlipCount {V : Type*} (C T : Finset (Finset V)) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  min (clusterFlipCount T) (clusterFlipCount (C \ T))

/-- Definitional unfolding of `trueFlipCount`. -/
theorem trueFlipCount_def {V : Type*} [DecidableEq V] (C T : Finset (Finset V)) :
    trueFlipCount C T = min (clusterFlipCount T) (clusterFlipCount (C \ T)) := by
  classical dsimp only [trueFlipCount]; congr 2
  exact congrArg (fun inst ↦ @SDiff.sdiff (Finset (Finset V))
    (@Finset.instSDiff _ (@Finset.decidableEq _ inst)) C T) (Subsingleton.elim _ _)

/-- Selecting the empty combination performs zero flips. -/
@[simp, grind =] theorem trueFlipCount_empty {V : Type*} (C : Finset (Finset V)) :
    trueFlipCount C ∅ = 0 := by classical rw [trueFlipCount_def]; simp

/-- Selecting all clusters `C` performs zero true flips because it swaps the input pair. -/
@[simp, grind =] theorem trueFlipCount_self {V : Type*} (C : Finset (Finset V)) :
    trueFlipCount C C = 0 := by classical rw [trueFlipCount_def]; simp

/-- Complement symmetry: for `T ⊆ C`, `C \ T` has the same true flip count as `T`. -/
theorem trueFlipCount_sdiff {V : Type*} [DecidableEq V] {C T : Finset (Finset V)} (hT : T ⊆ C) :
    trueFlipCount C (C \ T) = trueFlipCount C T := by
  rw [trueFlipCount_def, trueFlipCount_def, Finset.sdiff_sdiff_eq_self hT, min_comm]

/-- Twice `trueFlipCount C T` is at most `clusterFlipCount C` whenever `T ⊆ C`. -/
theorem two_mul_trueFlipCount_le {V : Type*} {C T : Finset (Finset V)} (hT : T ⊆ C) :
    2 * trueFlipCount C T ≤ clusterFlipCount C := by
  classical rw [trueFlipCount_def]; have := clusterFlipCount_add_sdiff hT; omega

/-- For `T ⊆ C`, `trueFlipCount C T ≤ clusterFlipCount C / 2`. -/
theorem trueFlipCount_le_div_two {V : Type*} {C T : Finset (Finset V)} (hT : T ⊆ C) :
    trueFlipCount C T ≤ clusterFlipCount C / 2 := by have := two_mul_trueFlipCount_le hT; omega

/-- For `T ⊆ houdayerClusters G p`, `trueFlipCount` equals the minimum Hamming distance from `p.1`
to `(houdayerMove p T).1` and `(houdayerMove p T).2`. -/
theorem trueFlipCount_eq_min_hammingDistance {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ⊆ houdayerClusters G p) :
    trueFlipCount (houdayerClusters G p) T =
      min (hammingDistance p.1 (houdayerMove p T).1)
        (hammingDistance p.1 (houdayerMove p T).2) := by
  classical
  rw [trueFlipCount_def, hammingDistance_houdayerMove_fst_eq_clusterFlipCount hT]
  have hsnd : (houdayerMove p T).2 = (houdayerMove p (houdayerClusters G p \ T)).1 := by
    rw [houdayerMove_sdiff_eq_swap G p hT, Prod.fst_swap]
  rw [hsnd, hammingDistance_houdayerMove_fst_eq_clusterFlipCount sdiff_subset]

/-- Expected number of true flips for a fixed input pair `p` under cluster-selection rule `ν`. -/
noncomputable def pairExpectedFlips {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (ν : (V → α) × (V → α) → Finset (Finset V) → ℝ) (p : (V → α) × (V → α)) : ℝ :=
  ∑ T ∈ (houdayerClusters G p).powerset, ν p T * (trueFlipCount (houdayerClusters G p) T : ℝ)

/-- Definitional unfolding of `pairExpectedFlips`. -/
theorem pairExpectedFlips_def {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (ν : (V → α) × (V → α) → Finset (Finset V) → ℝ) (p : (V → α) × (V → α)) :
    pairExpectedFlips G ν p = ∑ T ∈ (houdayerClusters G p).powerset,
      ν p T * (trueFlipCount (houdayerClusters G p) T : ℝ) := by rfl

/-- Nonnegativity of `pairExpectedFlips` under nonnegative weights `ν p`. -/
theorem pairExpectedFlips_nonneg {V α : Type*} [Fintype V] (G : SimpleGraph V)
    {ν : (V → α) × (V → α) → Finset (Finset V) → ℝ} {p : (V → α) × (V → α)}
    (hν : ∀ T ∈ (houdayerClusters G p).powerset, 0 ≤ ν p T) :
    0 ≤ pairExpectedFlips G ν p := by
  rw [pairExpectedFlips_def]; exact sum_nonneg fun T hT ↦ mul_nonneg (hν T hT) (Nat.cast_nonneg _)

/-- Expected number of true flips under an input pair distribution `μ`. -/
noncomputable def expectedFlips {V α : Type*} [Fintype V] [Fintype α] (G : SimpleGraph V)
    (ν : (V → α) × (V → α) → Finset (Finset V) → ℝ) (μ : (V → α) × (V → α) → ℝ) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  ∑ p : (V → α) × (V → α), μ p * pairExpectedFlips G ν p

/-- Definitional unfolding of `expectedFlips`. -/
theorem expectedFlips_def {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) (ν : (V → α) × (V → α) → Finset (Finset V) → ℝ)
    (μ : (V → α) × (V → α) → ℝ) :
    expectedFlips G ν μ = ∑ p : (V → α) × (V → α), μ p * pairExpectedFlips G ν p := by
  classical dsimp only [expectedFlips]; congr 1
  exact congrArg (@Finset.univ ((V → α) × (V → α))) (Subsingleton.elim _ _)

/-- Nonnegativity of `expectedFlips` under nonnegative `μ` and `ν`. -/
theorem expectedFlips_nonneg {V α : Type*} [Fintype V] [Fintype α] (G : SimpleGraph V)
    {ν : (V → α) × (V → α) → Finset (Finset V) → ℝ} {μ : (V → α) × (V → α) → ℝ}
    (hν : ∀ p T, T ∈ (houdayerClusters G p).powerset → 0 ≤ ν p T) (hμ : ∀ p, 0 ≤ μ p) :
    0 ≤ expectedFlips G ν μ := by
  classical rw [expectedFlips_def]
  exact sum_nonneg fun p _ ↦ mul_nonneg (hμ p) (pairExpectedFlips_nonneg G (hν p))

/-- Uniform probability distribution $\mu(p) = 2^{-2|V|}$ on `(V → Bool) × (V → Bool)`. -/
noncomputable def uniformPairDist (V : Type*) [Fintype V] (_p : (V → Bool) × (V → Bool)) : ℝ :=
  1 / (2 : ℝ) ^ (2 * Fintype.card V)

/-- Definitional unfolding of `uniformPairDist`. -/
theorem uniformPairDist_def (V : Type*) [Fintype V] :
    uniformPairDist V = fun _ ↦ 1 / (2 : ℝ) ^ (2 * Fintype.card V) := by rfl

/-- Pointwise evaluation of `uniformPairDist`. -/
@[simp, grind =] theorem uniformPairDist_apply (V : Type*) [Fintype V]
    (p : (V → Bool) × (V → Bool)) :
    uniformPairDist V p = 1 / (2 : ℝ) ^ (2 * Fintype.card V) := by rfl

/-- Nonnegativity of `uniformPairDist`. -/
theorem uniformPairDist_nonneg (V : Type*) [Fintype V] (p : (V → Bool) × (V → Bool)) :
    0 ≤ uniformPairDist V p := by rw [uniformPairDist_apply]; positivity

/-- The weights `uniformPairDist V p` sum to `1` over all Boolean configuration pairs. -/
theorem sum_uniformPairDist_eq_one (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ p : (V → Bool) × (V → Bool), uniformPairDist V p = 1 := by
  have hcard : Fintype.card ((V → Bool) × (V → Bool)) = 2 ^ (2 * Fintype.card V) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, two_mul, pow_add]
  simp_rw [uniformPairDist_apply]; rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast
  exact mul_one_div_cancel (pow_ne_zero _ (by norm_num))

/-- `uniformPairDist V` is a valid probability distribution on `(V → Bool) × (V → Bool)`. -/
theorem isProbDist_uniformPairDist (V : Type*) [Fintype V] [DecidableEq V] :
    ProbabilityTheory.IsProbDist (uniformPairDist V) :=
  isProbDist_iff.mpr ⟨uniformPairDist_nonneg V, sum_uniformPairDist_eq_one V⟩

private lemma sum_uniformPairDist_forall_ne {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    ∑ p : (V → Bool) × (V → Bool),
        uniformPairDist V p * (if ∀ k ∈ S, p.1 k ≠ p.2 k then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero,
      sum_congr rfl fun p _ ↦ by split_ifs with h <;> [exact mul_one _; simp at h]]
    exact sum_uniformPairDist_eq_one V
  | @insert a S ha ih =>
    let e : ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) :=
      { toFun := fun p ↦ (p.1, Function.update p.2 a (!p.2 a))
        invFun := fun p ↦ (p.1, Function.update p.2 a (!p.2 a))
        left_inv := fun p ↦ by ext j <;> by_cases hj : j = a <;> simp [hj]
        right_inv := fun p ↦ by ext j <;> by_cases hj : j = a <;> simp [hj] }
    have h2 : 2 * ∑ p : (V → Bool) × (V → Bool),
        uniformPairDist V p * (if ∀ k ∈ insert a S, p.1 k ≠ p.2 k then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) ^ S.card := by
      rw [two_mul]; nth_rw 2 [← Equiv.sum_comp e]; rw [← sum_add_distrib]
      have hpair : ∀ p : (V → Bool) × (V → Bool),
          uniformPairDist V p * (if ∀ k ∈ insert a S, p.1 k ≠ p.2 k then (1 : ℝ) else 0) +
            uniformPairDist V (e p) *
              (if ∀ k ∈ insert a S, (e p).1 k ≠ (e p).2 k then (1 : ℝ) else 0) =
          uniformPairDist V p * (if ∀ k ∈ S, p.1 k ≠ p.2 k then (1 : ℝ) else 0) := fun p ↦ by
        have hS_eq : (∀ k ∈ S, (e p).1 k ≠ (e p).2 k) ↔ ∀ k ∈ S, p.1 k ≠ p.2 k :=
          forall₂_congr fun k hk ↦ by simp [e, show k ≠ a from fun h ↦ ha (h ▸ hk)]
        simp only [forall_mem_insert, hS_eq, uniformPairDist_apply]
        have ha_flip : (e p).1 a ≠ (e p).2 a ↔ ¬(p.1 a ≠ p.2 a) := by
          simp only [e, Equiv.coe_fn_mk, Function.update_self]; cases p.1 a <;> cases p.2 a <;> simp
        by_cases hSp : ∀ k ∈ S, p.1 k ≠ p.2 k <;> by_cases hap : p.1 a ≠ p.2 a <;>
          simp [hSp, hap, ha_flip]
      rw [sum_congr rfl fun p _ ↦ hpair p, ih]
    rw [card_insert_of_notMem ha, pow_succ]; linarith

/-- General upper bound: `pairExpectedFlips G ν p ≤ clusterFlipCount (houdayerClusters G p) / 2`. -/
theorem pairExpectedFlips_le_half_clusterFlipCount {V α : Type*} [Fintype V]
    (G : SimpleGraph V) {ν : (V → α) × (V → α) → Finset (Finset V) → ℝ} {p : (V → α) × (V → α)}
    (hν_nonneg : ∀ T ∈ (houdayerClusters G p).powerset, 0 ≤ ν p T)
    (hν_sum : ∑ T ∈ (houdayerClusters G p).powerset, ν p T ≤ 1) :
    pairExpectedFlips G ν p ≤ (clusterFlipCount (houdayerClusters G p) : ℝ) / 2 := by
  rw [pairExpectedFlips_def]
  refine (sum_le_sum (g := fun T ↦ ν p T * ((clusterFlipCount (houdayerClusters G p) : ℝ) / 2))
    fun T hT ↦ ?_).trans ?_
  · have hreal : (2 : ℝ) * (trueFlipCount (houdayerClusters G p) T : ℝ) ≤
        (clusterFlipCount (houdayerClusters G p) : ℝ) := by
      exact_mod_cast two_mul_trueFlipCount_le (mem_powerset.mp hT)
    exact mul_le_mul_of_nonneg_left (by linarith) (hν_nonneg T hT)
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hν_sum

/-- Under `uniformPairDist V`, the expected total disagreement count equals `|V| / 2`. -/
theorem sum_uniformPairDist_mul_clusterFlipCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∑ p : (V → Bool) × (V → Bool),
        uniformPairDist V p * (clusterFlipCount (houdayerClusters G p) : ℝ) =
      (Fintype.card V : ℝ) / 2 := by
  have hflip : ∀ p : (V → Bool) × (V → Bool), (clusterFlipCount (houdayerClusters G p) : ℝ) =
      ∑ i : V, if ∀ k ∈ ({i} : Finset V), p.1 k ≠ p.2 k then (1 : ℝ) else 0 := fun p ↦ by
    rw [clusterFlipCount_def, sum_card_houdayerClusters_eq_disagree_card, card_filter]
    push_cast; simp
  simp_rw [hflip, mul_sum]; rw [sum_comm]
  simp_rw [sum_uniformPairDist_forall_ne, card_singleton, pow_one, sum_const, card_univ,
    nsmul_eq_mul]; ring

/-- Universal upper bound: `expectedFlips G ν (uniformPairDist V) ≤ |V| / 4`. -/
theorem expectedFlips_uniformPairDist_le_quarter_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) {ν : (V → Bool) × (V → Bool) → Finset (Finset V) → ℝ}
    (hν_nonneg : ∀ p T, T ∈ (houdayerClusters G p).powerset → 0 ≤ ν p T)
    (hν_sum : ∀ p, ∑ T ∈ (houdayerClusters G p).powerset, ν p T ≤ 1) :
    expectedFlips G ν (uniformPairDist V) ≤ (Fintype.card V : ℝ) / 4 := by
  classical
  rw [expectedFlips_def]
  have hle : ∑ p : (V → Bool) × (V → Bool), uniformPairDist V p * pairExpectedFlips G ν p ≤
      (∑ p : (V → Bool) × (V → Bool),
        uniformPairDist V p * (clusterFlipCount (houdayerClusters G p) : ℝ)) / 2 := by
    rw [sum_div]; refine sum_le_sum fun p _ ↦ ?_
    have := mul_le_mul_of_nonneg_left
      (pairExpectedFlips_le_half_clusterFlipCount G (hν_nonneg p) (hν_sum p))
      (uniformPairDist_nonneg V p)
    linarith
  rw [sum_uniformPairDist_mul_clusterFlipCount G] at hle; linarith

end ExpectedFlipsGeneral

/-! ### Constant-cluster-size (`|C| = 3`) derivations and bounds -/

section ConstantClusterSizeThree

private lemma clusterFlipCount_of_forall_card_eq_three {V : Type*} {C T : Finset (Finset V)}
    (h3 : ∀ D ∈ C, D.card = 3) (hT : T ⊆ C) : clusterFlipCount T = 3 * T.card := by
  rw [clusterFlipCount_def, sum_congr rfl fun D hD ↦ h3 D (hT hD), sum_const, smul_eq_mul, mul_comm]

/-- When every Houdayer cluster of `p` has cardinality `3`, `pairExpectedFlips G ν p` groups by
subset cardinality `i = |T|`. -/
theorem pairExpectedFlips_of_card_eq_three {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (ν : (V → α) × (V → α) → Finset (Finset V) → ℝ) (p : (V → α) × (V → α))
    (h3 : ∀ D ∈ houdayerClusters G p, D.card = 3) :
    pairExpectedFlips G ν p =
      3 * ∑ i ∈ Finset.range ((houdayerClusters G p).card + 1),
        (∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ T.card = i), ν p T) *
          ((min i ((houdayerClusters G p).card - i) : ℕ) : ℝ) := by
  classical
  let C := houdayerClusters G p
  rw [pairExpectedFlips_def]
  have htrue : ∀ T ∈ C.powerset,
      (trueFlipCount C T : ℝ) = 3 * ((min T.card (C.card - T.card) : ℕ) : ℝ) := fun T hTP ↦ by
    have hT : T ⊆ C := mem_powerset.mp hTP
    rw [trueFlipCount_def, clusterFlipCount_of_forall_card_eq_three h3 hT,
      clusterFlipCount_of_forall_card_eq_three h3 sdiff_subset, card_sdiff_of_subset hT,
      Nat.mul_min_mul_left]; push_cast; rfl
  change ∑ T ∈ C.powerset, ν p T * (trueFlipCount C T : ℝ) = _
  rw [sum_congr rfl fun T hT ↦ by rw [htrue T hT]]
  have hpart : C.powerset = (range (C.card + 1)).biUnion
      (fun i ↦ C.powerset.filter (fun T ↦ T.card = i)) := by
    ext T; simp only [mem_biUnion, mem_range, mem_filter, mem_powerset]
    exact ⟨fun hT ↦ ⟨T.card, Nat.lt_succ_of_le (card_le_card hT), hT, rfl⟩, fun ⟨_, _, hT, _⟩ ↦ hT⟩
  have hdisj : (range (C.card + 1) : Set ℕ).PairwiseDisjoint
      (fun i ↦ C.powerset.filter (fun T ↦ T.card = i)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun T hTi hTj ↦
      hij ((mem_filter.mp hTi).2.symm.trans (mem_filter.mp hTj).2)
  nth_rw 1 [hpart]; rw [sum_biUnion hdisj, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  symm; rw [sum_mul, mul_sum]; exact sum_congr rfl fun T hT ↦ by rw [(mem_filter.mp hT).2]; ring

/-- When `(houdayerClusters G p).card = 1`, the original Houdayer move performs `0` true flips. -/
theorem pairExpectedFlips_origDist_of_card_eq_one {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (hcard : (houdayerClusters G p).card = 1) :
    pairExpectedFlips G (origDist G) p = 0 := by
  rw [pairExpectedFlips_def]; refine sum_eq_zero fun T hT ↦ ?_
  by_cases h1 : T.card = 1
  · rw [eq_of_subset_of_card_le (mem_powerset.mp hT) (by omega), trueFlipCount_self, Nat.cast_zero,
      mul_zero]
  · rw [origDist_eq_zero_of_card_ne_one G p h1, zero_mul]

/-- When `2 ≤ (houdayerClusters G p).card` and every Houdayer cluster has cardinality `3`, the
original Houdayer move performs `3` true flips in expectation. -/
theorem pairExpectedFlips_origDist_of_card_eq_three {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (hc : 2 ≤ (houdayerClusters G p).card)
    (h3 : ∀ D ∈ houdayerClusters G p, D.card = 3) :
    pairExpectedFlips G (origDist G) p = 3 := by
  classical
  have hp : p.1 ≠ p.2 := fun heq ↦ by
    rw [(houdayerClusters_eq_empty_iff G p).mpr heq, card_empty] at hc; omega
  rw [pairExpectedFlips_of_card_eq_three G (origDist G) p h3, sum_eq_single 1]
  · have htot := sum_powerset_origDist_eq_one G hp
    rw [← sum_filter_add_sum_filter_not ((houdayerClusters G p).powerset) (fun T ↦ T.card = 1),
      sum_eq_zero fun T hT ↦ origDist_eq_zero_of_card_ne_one G p (mem_filter.mp hT).2,
      add_zero] at htot
    rw [htot, Nat.min_eq_left (by omega)]; norm_num
  · intro i _ hi1
    rw [sum_eq_zero fun T hT ↦ origDist_eq_zero_of_card_ne_one G p
      (by rw [(mem_filter.mp hT).2]; exact hi1), zero_mul]
  · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot

/-- When every Houdayer cluster of `p` has cardinality `3`, `pairExpectedFlips G (uccDist G) p`
equals `(3 / 2 ^ c) * ∑ i ∈ range (c + 1), choose c i * min i (c - i)`. -/
theorem pairExpectedFlips_uccDist_of_card_eq_three {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (h3 : ∀ D ∈ houdayerClusters G p, D.card = 3) :
    pairExpectedFlips G (uccDist G) p =
      (3 / (2 : ℝ) ^ (houdayerClusters G p).card) *
        ∑ i ∈ Finset.range ((houdayerClusters G p).card + 1),
          (Nat.choose (houdayerClusters G p).card i : ℝ) *
            (min i ((houdayerClusters G p).card - i) : ℝ) := by
  classical
  let c := (houdayerClusters G p).card
  rw [pairExpectedFlips_of_card_eq_three G (uccDist G) p h3]
  change 3 * ∑ i ∈ range (c + 1), _ = (3 / (2 : ℝ) ^ c) * _
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
  have hpc : (houdayerClusters G p).powerset.filter (fun T ↦ T.card = i) =
      (houdayerClusters G p).powersetCard i := by ext T; simp [mem_powersetCard, mem_powerset]
  have hslice : (∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ T.card = i),
      uccDist G p T) = (Nat.choose c i : ℝ) * (1 / (2 : ℝ) ^ c) := by
    rw [sum_congr rfl fun T hT ↦ uccDist_apply_of_mem G p (mem_filter.mp hT).1,
      hpc, sum_const, card_powersetCard, nsmul_eq_mul]
  rw [hslice, Nat.cast_min, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]; ring

/-- Under `∀ D ∈ houdayerClusters G p, D.card = 3`, `1 ≤ c`, and `vCard = 6 * c`,
`pairExpectedFlips G (uccDist G) p` lies in `[(vCard / 4) * (1 - √(6 / vCard)), vCard / 4]`. -/
theorem pairExpectedFlips_uccDist_of_card_eq_three_bounds {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (h3 : ∀ D ∈ houdayerClusters G p, D.card = 3)
    (hc : 1 ≤ (houdayerClusters G p).card)
    {vCard : ℝ} (hvCard : vCard = 6 * ((houdayerClusters G p).card : ℝ)) :
    (vCard / 4) * (1 - Real.sqrt (6 / vCard)) ≤ pairExpectedFlips G (uccDist G) p ∧
      pairExpectedFlips G (uccDist G) p ≤ vCard / 4 := by
  obtain ⟨hlow, hupp⟩ := three_div_two_pow_sum_choose_min_bounds hc
  rw [pairExpectedFlips_uccDist_of_card_eq_three G p h3]
  have hc_pos : (0 : ℝ) < ((houdayerClusters G p).card : ℝ) := by exact_mod_cast hc
  have hsqrt : Real.sqrt (6 / vCard) = 1 / Real.sqrt ((houdayerClusters G p).card : ℝ) := by
    rw [show 6 / vCard = 1 / ((houdayerClusters G p).card : ℝ) by rw [hvCard]; field_simp,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h3c : (3 * ((houdayerClusters G p).card : ℝ)) / 2 = vCard / 4 := by rw [hvCard]; ring
  exact ⟨by rw [← h3c, hsqrt]; exact hlow, hupp.trans_eq h3c⟩

end ConstantClusterSizeThree

/-! ### Exact finite-path UCC bounds, asymptotic limit, and path-of-length-4 witness -/

section PathGraph1D

/-- Rademacher second-moment identity over all cluster subsets `T ⊆ C`. -/
theorem sum_powerset_sub_clusterFlipCount_sq {V : Type*} [DecidableEq V]
    (C : Finset (Finset V)) :
    ∑ T ∈ C.powerset, ((clusterFlipCount T : ℝ) - (clusterFlipCount (C \ T) : ℝ)) ^ 2 =
      (2 : ℝ) ^ C.card * ∑ D ∈ C, (D.card : ℝ) ^ 2 := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert D C hD ih =>
    rw [sum_powerset_insert hD, ← sum_add_distrib]
    have hpair : ∀ T ∈ C.powerset,
        ((clusterFlipCount T : ℝ) - (clusterFlipCount (insert D C \ T) : ℝ)) ^ 2 +
          ((clusterFlipCount (insert D T) : ℝ) -
            (clusterFlipCount (insert D C \ insert D T) : ℝ)) ^ 2 =
        2 * ((clusterFlipCount T : ℝ) - (clusterFlipCount (C \ T) : ℝ)) ^ 2 +
          2 * (D.card : ℝ) ^ 2 := fun T hTP ↦ by
      have hDT : D ∉ T := fun h ↦ hD (mem_powerset.mp hTP h)
      have hDC : D ∉ C \ T := fun h ↦ hD (sdiff_subset h)
      have hs1 : insert D C \ T = insert D (C \ T) := by
        ext X; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hXC ↦ Or.inr ⟨hXC, h2⟩,
          fun h ↦ h.elim (fun hXD ↦ ⟨Or.inl hXD, hXD ▸ hDT⟩) fun ⟨hXC, h2⟩ ↦ ⟨Or.inr hXC, h2⟩⟩
      have hs2 : insert D C \ insert D T = C \ T := by
        ext X; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun hXD ↦ h2 (Or.inl hXD),
          fun hXT ↦ h2 (Or.inr hXT)⟩,
          fun ⟨hXC, hXT⟩ ↦ ⟨Or.inr hXC, by rintro (rfl | h) <;> [exact hD hXC; exact hXT h]⟩⟩
      rw [hs1, hs2, clusterFlipCount_insert hDC, clusterFlipCount_insert hDT]; push_cast; ring
    rw [sum_congr rfl hpair, sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset,
      nsmul_eq_mul, card_insert_of_notMem hD, sum_insert hD, pow_succ]; push_cast; ring

private lemma sum_powerset_trueFlipCount_ge {V : Type*} (C : Finset (Finset V)) :
    (((clusterFlipCount C : ℝ) - Real.sqrt (∑ D ∈ C, (D.card : ℝ) ^ 2)) / 2) *
        (2 : ℝ) ^ C.card ≤ ∑ T ∈ C.powerset, (trueFlipCount C T : ℝ) := by
  classical
  let S : ℝ := ∑ D ∈ C, (D.card : ℝ) ^ 2
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  let diff : Finset (Finset V) → ℝ :=
    fun T ↦ |(clusterFlipCount T : ℝ) - (clusterFlipCount (C \ T) : ℝ)|
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq C.powerset diff (fun _ ↦ (1 : ℝ))
  have hf2 : ∑ T ∈ C.powerset, diff T ^ 2 = (2 : ℝ) ^ C.card * S := by
    rw [sum_congr rfl fun _ _ ↦ sq_abs _]; exact sum_powerset_sub_clusterFlipCount_sq C
  have hg2 : ∑ _T ∈ C.powerset, (1 : ℝ) ^ 2 = (2 : ℝ) ^ C.card := by
    rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  rw [sum_congr rfl fun _ _ ↦ mul_one _, hf2, hg2] at hcs
  have habs_le : ∑ T ∈ C.powerset, diff T ≤ (2 : ℝ) ^ C.card * Real.sqrt S :=
    le_of_sq_le_sq (hcs.trans_eq (by rw [mul_pow, Real.sq_sqrt hS_nn]; ring))
      (mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _))
  have hmin : ∀ T ∈ C.powerset,
      (trueFlipCount C T : ℝ) = ((clusterFlipCount C : ℝ) - diff T) / 2 := fun T hTP ↦ by
    have hadd : (clusterFlipCount T : ℝ) + (clusterFlipCount (C \ T) : ℝ) =
        (clusterFlipCount C : ℝ) := by
      exact_mod_cast clusterFlipCount_add_sdiff (mem_powerset.mp hTP)
    rw [trueFlipCount_def, Nat.cast_min]; dsimp only [diff]
    rcases le_total (clusterFlipCount T : ℝ) (clusterFlipCount (C \ T) : ℝ) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  have hsum : ∑ T ∈ C.powerset, (trueFlipCount C T : ℝ) =
      ((2 : ℝ) ^ C.card * (clusterFlipCount C : ℝ) - ∑ T ∈ C.powerset, diff T) / 2 := by
    rw [sum_congr rfl hmin, ← sum_div, sum_sub_distrib, sum_const, card_powerset, nsmul_eq_mul]
    push_cast; rfl
  rw [hsum]; dsimp only [S] at habs_le; linarith

/-- Universal Cauchy–Schwarz lower bound on `pairExpectedFlips G (uccDist G) p`. -/
theorem pairExpectedFlips_uccDist_ge {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ((clusterFlipCount (houdayerClusters G p) : ℝ) -
        Real.sqrt (∑ D ∈ houdayerClusters G p, (D.card : ℝ) ^ 2)) / 2 ≤
      pairExpectedFlips G (uccDist G) p := by
  have h := sum_powerset_trueFlipCount_ge (houdayerClusters G p)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (houdayerClusters G p).card := pow_pos (by norm_num) _
  have hrhs : pairExpectedFlips G (uccDist G) p = (1 / (2 : ℝ) ^ (houdayerClusters G p).card) *
      ∑ T ∈ (houdayerClusters G p).powerset, (trueFlipCount (houdayerClusters G p) T : ℝ) := by
    rw [pairExpectedFlips_def, mul_sum]
    exact sum_congr rfl fun T hT ↦ by rw [uccDist_apply_of_mem G p hT]
  rw [hrhs]; exact le_trans (by field_simp; rfl) (mul_le_mul_of_nonneg_left h (by positivity))

private lemma reachable_disagreeGraph_pathGraph_of_forall_ne {n : ℕ} {α : Type*}
    {p : (Fin n → α) × (Fin n → α)} :
    ∀ (d : ℕ) {a b : Fin n}, a ≤ b → b.1 - a.1 = d →
      (∀ k : Fin n, a ≤ k → k ≤ b → p.1 k ≠ p.2 k) → (disagreeGraph (pathGraph n) p).Reachable a b
  | 0, a, b, hab, _, _ =>
    (Fin.ext (by have : a.1 ≤ b.1 := hab; omega) : a = b) ▸ SimpleGraph.Reachable.refl a
  | d + 1, a, b, hab, _, hall => by
    have hlt : a.1 + 1 ≤ b.1 := by have : a.1 ≤ b.1 := hab; omega
    let a' : Fin n := ⟨a.1 + 1, lt_of_le_of_lt hlt b.2⟩
    have ha'_le : a ≤ a' := Fin.le_def.mpr (Nat.le_succ a.1)
    have hadj : (disagreeGraph (pathGraph n) p).Adj a a' :=
      ⟨pathGraph_adj.mpr (Or.inl rfl), hall a le_rfl hab, hall a' ha'_le (Fin.le_def.mpr hlt)⟩
    exact hadj.reachable.trans (reachable_disagreeGraph_pathGraph_of_forall_ne d
      (Fin.le_def.mpr hlt) (by dsimp only [a']; omega)
      (fun k hk1 hk2 ↦ hall k (le_trans ha'_le hk1) hk2))

private lemma walk_disagreeGraph_ne {V α : Type*} {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {u v : V} (hu : p.1 u ≠ p.2 u) :
    ∀ (w : (disagreeGraph G p).Walk u v) {x : V}, x ∈ w.support → p.1 x ≠ p.2 x
  | .nil, x, hx => by simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | .cons hadj q, x, hx =>
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hu) (walk_disagreeGraph_ne hadj.2.2 q)

private lemma exists_mem_houdayerClusters_pathGraph_iff {n : ℕ} {α : Type*}
    (p : (Fin n → α) × (Fin n → α)) (i j : Fin n) :
    (∃ C ∈ houdayerClusters (pathGraph n) p, i ∈ C ∧ j ∈ C) ↔
      ∀ k : Fin n, min i j ≤ k → k ≤ max i j → p.1 k ≠ p.2 k := by
  constructor
  · rintro ⟨C, hC, hi, hj⟩ k hk1 hk2
    obtain ⟨c, _, hsupp⟩ := (mem_houdayerClusters_iff_component (pathGraph n) p C).mp hC
    have hreach : (disagreeGraph (pathGraph n) p).Reachable i j := by
      have hi' : i ∈ c.supp := hsupp ▸ Finset.mem_coe.mpr hi
      have hj' : j ∈ c.supp := hsupp ▸ Finset.mem_coe.mpr hj
      rw [ConnectedComponent.mem_supp_iff] at hi' hj'
      exact ConnectedComponent.exact (hi'.trans hj'.symm)
    obtain ⟨w⟩ : (disagreeGraph (pathGraph n) p).Reachable (min i j) (max i j) := by
      rcases le_total i j with hij | hji
      · simpa [min_eq_left hij, max_eq_right hij] using hreach
      · simpa [min_eq_right hji, max_eq_left hji] using hreach.symm
    have hmin_ne : p.1 (min i j) ≠ p.2 (min i j) := by
      rcases min_choice i j with h | h <;> rw [h] <;>
        [exact ne_of_mem_houdayerClusters hC hi; exact ne_of_mem_houdayerClusters hC hj]
    have hle : disagreeGraph (pathGraph n) p ≤ hasse (Fin n) := disagreeGraph_le (pathGraph n) p
    have hmem' := Walk.mem_support_hasse_of_ge_of_le (Fin n)
      (w.map (SimpleGraph.Hom.ofLE hle)) hk1 hk2
    rw [SimpleGraph.Walk.support_map] at hmem'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem'
    exact walk_disagreeGraph_ne hmin_ne w hz
  · intro hall
    have hi_ne : p.1 i ≠ p.2 i := hall i (min_le_left i j) (le_max_left i j)
    have hreach_mm := reachable_disagreeGraph_pathGraph_of_forall_ne _ min_le_max rfl hall
    have hreach : (disagreeGraph (pathGraph n) p).Reachable i j := by
      rcases le_total i j with hij | hji
      · simpa [min_eq_left hij, max_eq_right hij] using hreach_mm
      · exact (by simpa [min_eq_right hji, max_eq_left hji] using hreach_mm :
          (disagreeGraph (pathGraph n) p).Reachable j i).symm
    let c := (disagreeGraph (pathGraph n) p).connectedComponentMk i
    refine ⟨(Set.toFinite c.supp).toFinset,
      (mem_houdayerClusters_iff_component (pathGraph n) p _).mpr
        ⟨c, ⟨i, ConnectedComponent.connectedComponentMk_mem, hi_ne⟩, Set.Finite.coe_toFinset _⟩,
      (Set.Finite.mem_toFinset _).mpr ConnectedComponent.connectedComponentMk_mem,
      (Set.Finite.mem_toFinset _).mpr ?_⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hreach.symm

private lemma sum_sq_card_houdayerClusters_eq {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ∑ D ∈ houdayerClusters G p, (D.card : ℝ) ^ 2 =
      ∑ x : V × V, if (∃ D ∈ houdayerClusters G p, x.1 ∈ D ∧ x.2 ∈ D) then (1 : ℝ) else 0 := by
  classical
  let C := houdayerClusters G p
  have hdisj : (C : Set (Finset V)).PairwiseDisjoint (fun D ↦ D ×ˢ D) :=
    fun D₁ h₁ D₂ h₂ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ huv₁ huv₂ ↦
      Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters h₁ h₂ hne)
        (mem_product.mp huv₁).1 (mem_product.mp huv₂).1
  have hunion : C.biUnion (fun D ↦ D ×ˢ D) =
      univ.filter (fun x : V × V ↦ ∃ D ∈ C, x.1 ∈ D ∧ x.2 ∈ D) := by
    ext ⟨u, v⟩; simp [mem_biUnion, mem_product]
  have hnat : ∑ D ∈ C, D.card ^ 2 =
      (univ.filter (fun x : V × V ↦ ∃ D ∈ C, x.1 ∈ D ∧ x.2 ∈ D)).card := by
    rw [← hunion, card_biUnion hdisj]; exact sum_congr rfl fun D _ ↦ by rw [card_product, sq]
  calc
    ∑ D ∈ C, (D.card : ℝ) ^ 2 = ((∑ D ∈ C, D.card ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    _ = ∑ x : V × V, if (∃ D ∈ C, x.1 ∈ D ∧ x.2 ∈ D) then (1 : ℝ) else 0 := by
        rw [hnat, card_filter]; push_cast; simp

private lemma sum_geom_half (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m]; ring

private lemma sum_lt_interval_prob {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      (1 / 2 : ℝ) ^ (max i.1 j.1 - min i.1 j.1 + 1) = 1 / 2 - (1 / 2 : ℝ) ^ (i.1 + 1) := by
  have hbij : ∑ j ∈ univ.filter (fun j : Fin n ↦ j < i),
      (1 / 2 : ℝ) ^ (max i.1 j.1 - min i.1 j.1 + 1) =
      ∑ k ∈ range i.1, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
    sum_bij (fun j _ ↦ i.1 - 1 - j.1)
      (fun j hj ↦ by
        have : j.1 < i.1 := (mem_filter.mp hj).2
        exact mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        have : j₁.1 < i.1 := (mem_filter.mp hj₁).2
        have : j₂.1 < i.1 := (mem_filter.mp hj₂).2; exact Fin.ext (by omega))
      (fun k hk ↦ by rw [mem_range] at hk; exact ⟨⟨i.1 - 1 - k, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩, by dsimp; omega⟩)
      (fun j hj ↦ by
        have : j.1 < i.1 := (mem_filter.mp hj).2
        rw [show max i.1 j.1 - min i.1 j.1 + 1 = (i.1 - 1 - j.1) + 2 by omega, pow_add]; ring)
  rw [hbij, ← mul_sum, sum_geom_half, pow_succ]; ring

private lemma sum_fin_interval_prob {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, (1 / 2 : ℝ) ^ (max i.1 j.1 - min i.1 j.1 + 1) =
      3 / 2 - (1 / 2 : ℝ) ^ (i.1 + 1) - (1 / 2 : ℝ) ^ (n - i.1) := by
  have hpart : (univ : Finset (Fin n)) =
      ({i} ∪ univ.filter (fun j : Fin n ↦ j < i)) ∪ univ.filter (fun j : Fin n ↦ i < j) := by
    ext j; simp only [mem_univ, mem_union, mem_singleton, mem_filter, true_and, true_iff]
    rcases lt_trichotomy j i with h | rfl | h <;>
      [exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h]
  have hdisj : Disjoint (({i} : Finset (Fin n)) ∪ univ.filter (fun j : Fin n ↦ j < i))
      (univ.filter (fun j : Fin n ↦ i < j)) := by
    rw [Finset.disjoint_left]; simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and]
    rintro j (rfl | h1) h2 <;> omega
  have hright : ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j),
      (1 / 2 : ℝ) ^ (max i.1 j.1 - min i.1 j.1 + 1) = 1 / 2 - (1 / 2 : ℝ) ^ (n - i.1) := by
    have hbij : ∑ j ∈ univ.filter (fun j : Fin n ↦ i < j),
        (1 / 2 : ℝ) ^ (max i.1 j.1 - min i.1 j.1 + 1) =
        ∑ j ∈ univ.filter (fun j : Fin n ↦ j < i.rev),
          (1 / 2 : ℝ) ^ (max i.rev.1 j.1 - min i.rev.1 j.1 + 1) :=
      sum_bij (fun j _ ↦ j.rev)
        (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, Fin.rev_lt_rev.mpr (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j hj ↦ ⟨j.rev, mem_filter.mpr ⟨mem_univ _,
          by simpa using Fin.rev_lt_rev.mpr (mem_filter.mp hj).2⟩, Fin.rev_rev j⟩)
        (fun j _ ↦ congrArg _ (by simp [Fin.val_rev]; omega))
    rw [hbij, sum_lt_interval_prob, show i.rev.1 + 1 = n - i.1 by simp [Fin.val_rev]; omega]
  rw [hpart, sum_union hdisj, sum_union (by simp), sum_singleton, max_self, min_self, Nat.sub_self,
    zero_add, pow_one, sum_lt_interval_prob, hright]; ring

/-- Exact expected sum of squared Houdayer cluster sizes on `pathGraph n` under
`uniformPairDist (Fin n)`. -/
theorem sum_uniformPairDist_sq_card_pathGraph (n : ℕ) :
    ∑ p : (Fin n → Bool) × (Fin n → Bool),
        uniformPairDist (Fin n) p *
          ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 =
      (3 / 2 : ℝ) * (n : ℝ) - 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  simp_rw [sum_sq_card_houdayerClusters_eq, mul_sum]; rw [sum_comm]
  have hpair : ∀ x : Fin n × Fin n, ∑ p : (Fin n → Bool) × (Fin n → Bool),
      uniformPairDist (Fin n) p *
        (if ∃ D ∈ houdayerClusters (pathGraph n) p, x.1 ∈ D ∧ x.2 ∈ D then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ (max x.1.1 x.2.1 - min x.1.1 x.2.1 + 1) := fun ⟨i, j⟩ ↦ by
    let S : Finset (Fin n) := Icc (min i j) (max i j)
    have hcard : S.card = max i.1 j.1 - min i.1 j.1 + 1 := by
      dsimp [S]; rw [Fin.card_Icc]; change (max i.1 j.1) + 1 - (min i.1 j.1) = _; omega
    rw [← hcard, ← sum_uniformPairDist_forall_ne S]
    refine sum_congr rfl fun p _ ↦ congrArg (uniformPairDist (Fin n) p * ·) ?_
    have hiff : (∃ D ∈ houdayerClusters (pathGraph n) p, i ∈ D ∧ j ∈ D) ↔
        ∀ k ∈ S, p.1 k ≠ p.2 k := by
      rw [exists_mem_houdayerClusters_pathGraph_iff]; simp only [S, mem_Icc, and_imp]
    split_ifs with h1 h2 h2 <;>
      [rfl; exact absurd (hiff.mp h1) h2; exact absurd (hiff.mpr h2) h1; rfl]
  rw [sum_congr rfl fun x _ ↦ hpair x, Fintype.sum_prod_type]
  simp_rw [sum_fin_interval_prob]
  have hsum1 : ∑ i : Fin n, (1 / 2 : ℝ) ^ (i.1 + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ (k + 1))]
    simp_rw [pow_succ, ← sum_mul, sum_geom_half]; ring
  have hsum2 : ∑ i : Fin n, (1 / 2 : ℝ) ^ (n - i.1) = 1 - (1 / 2 : ℝ) ^ n := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine (sum_congr rfl fun i _ ↦ congrArg _ ?_).trans hsum1
    simp [Fin.revPerm_apply, Fin.val_rev]; omega
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum1, hsum2]
  ring

/-- Exact finite-path UCC expected-flip bounds on `pathGraph n` for all `1 ≤ n`. -/
theorem expectedFlips_pathGraph_uccDist_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 4) * (1 - Real.sqrt (6 / (n : ℝ))) ≤
        expectedFlips (pathGraph n) (uccDist (pathGraph n)) (uniformPairDist (Fin n)) ∧
      expectedFlips (pathGraph n) (uccDist (pathGraph n)) (uniformPairDist (Fin n)) ≤
        (n : ℝ) / 4 := by
  refine ⟨?_, ?_⟩
  swap
  · have hq := expectedFlips_uniformPairDist_le_quarter_card (pathGraph n)
      (fun p T _ ↦ uccDist_nonneg (pathGraph n) p T)
      (fun p ↦ (sum_powerset_uccDist_eq_one (pathGraph n) p).le)
    rwa [Fintype.card_fin] at hq
  rw [expectedFlips_def]
  let A : (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun p ↦ ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2
  have hA_le : ∑ p, uniformPairDist (Fin n) p * A p ≤ (3 / 2 : ℝ) * (n : ℝ) := by
    have := sum_uniformPairDist_sq_card_pathGraph n
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  let f := fun p : (Fin n → Bool) × (Fin n → Bool) ↦
    Real.sqrt (uniformPairDist (Fin n) p) * Real.sqrt (A p)
  let g := fun p : (Fin n → Bool) × (Fin n → Bool) ↦ Real.sqrt (uniformPairDist (Fin n) p)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ f g
  have hfg : ∑ p, f p * g p = ∑ p, uniformPairDist (Fin n) p * Real.sqrt (A p) :=
    sum_congr rfl fun p _ ↦ by
      dsimp [f, g]; rw [mul_right_comm, Real.mul_self_sqrt (uniformPairDist_nonneg (Fin n) p)]
  have hf2 : ∑ p, f p ^ 2 = ∑ p, uniformPairDist (Fin n) p * A p :=
    sum_congr rfl fun p _ ↦ by
      dsimp [f]; rw [mul_pow, Real.sq_sqrt (uniformPairDist_nonneg (Fin n) p),
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hg2 : ∑ p, g p ^ 2 = 1 :=
    (sum_congr rfl fun p _ ↦ Real.sq_sqrt (uniformPairDist_nonneg (Fin n) p)).trans
      (sum_uniformPairDist_eq_one (Fin n))
  rw [hfg, hf2, hg2, mul_one] at hcs
  have hsqrt_sum : ∑ p, uniformPairDist (Fin n) p * Real.sqrt (A p) ≤
      Real.sqrt ((3 / 2 : ℝ) * (n : ℝ)) :=
    le_of_sq_le_sq ((hcs.trans hA_le).trans_eq (Real.sq_sqrt (by positivity)).symm) (by positivity)
  have hlow_sum : ((n : ℝ) / 2 - ∑ p, uniformPairDist (Fin n) p * Real.sqrt (A p)) / 2 ≤
      ∑ p, uniformPairDist (Fin n) p *
        pairExpectedFlips (pathGraph n) (uccDist (pathGraph n)) p := by
    have hn2 := sum_uniformPairDist_mul_clusterFlipCount (pathGraph n)
    rw [Fintype.card_fin] at hn2
    rw [← hn2, ← sum_sub_distrib, sum_div]
    refine sum_le_sum fun p _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (pairExpectedFlips_uccDist_ge (pathGraph n) p)
      (uniformPairDist_nonneg (Fin n) p)
    dsimp [A]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n : ℝ) / 4) * Real.sqrt (6 / (n : ℝ)) = Real.sqrt ((3 / 2 : ℝ) * (n : ℝ)) / 2 := by
    rw [show ((n : ℝ) / 4) * Real.sqrt (6 / (n : ℝ)) =
          Real.sqrt (((n : ℝ) / 4) ^ 2 * (6 / (n : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)],
      show Real.sqrt ((3 / 2 : ℝ) * (n : ℝ)) / 2 = Real.sqrt ((3 / 2 : ℝ) * (n : ℝ) / 4) by
        rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    congr 1; field_simp; ring
  linarith

private lemma pairExpectedFlips_origDist_eq_sum {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    pairExpectedFlips G (origDist G) p =
      ∑ D ∈ houdayerClusters G p, origClusterSelectProb G p D *
        ((min D.card (clusterFlipCount (houdayerClusters G p) - D.card) : ℕ) : ℝ) := by
  classical
  let C := houdayerClusters G p
  have h0 : ∑ T ∈ C.powerset.filter (fun T ↦ ¬T.card = 1),
      origDist G p T * (trueFlipCount C T : ℝ) = 0 :=
    sum_eq_zero fun T hT ↦ by
      rw [origDist_eq_zero_of_card_ne_one G p (mem_filter.mp hT).2, zero_mul]
  rw [pairExpectedFlips_def, ← sum_filter_add_sum_filter_not C.powerset (fun T ↦ T.card = 1)]
  change ∑ T ∈ C.powerset.filter (fun T ↦ T.card = 1), origDist G p T * (trueFlipCount C T : ℝ) +
      ∑ T ∈ C.powerset.filter (fun T ↦ ¬T.card = 1), origDist G p T * (trueFlipCount C T : ℝ) = _
  rw [h0, add_zero]
  have himg : C.powerset.filter (fun T ↦ T.card = 1) =
      C.image (fun D ↦ ({D} : Finset (Finset V))) := by
    ext T; simp only [mem_filter, mem_powerset, mem_image, card_eq_one]
    exact ⟨fun ⟨hT, D, hTD⟩ ↦ ⟨D, hT (hTD ▸ mem_singleton_self D), hTD.symm⟩,
      fun ⟨D, hD, hTD⟩ ↦ ⟨hTD ▸ singleton_subset_iff.mpr hD, D, hTD.symm⟩⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  refine sum_congr rfl fun D hD ↦ ?_
  have hsdiff : clusterFlipCount (C \ {D}) = clusterFlipCount C - D.card := by
    have := clusterFlipCount_add_sdiff (C := C) (singleton_subset_iff.mpr hD)
    rw [clusterFlipCount_singleton] at this; omega
  change origDist G p {D} * (trueFlipCount C {D} : ℝ) =
    origClusterSelectProb G p D * ((min D.card (clusterFlipCount C - D.card) : ℕ) : ℝ)
  rw [origDist_singleton G p hD, trueFlipCount_def, clusterFlipCount_singleton, hsdiff]

private lemma pairExpectedFlips_origDist_le_of_forall_card_le {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) {m : ℕ}
    (hm : ∀ D ∈ houdayerClusters G p, D.card ≤ m) :
    pairExpectedFlips G (origDist G) p ≤ m := by
  rw [pairExpectedFlips_origDist_eq_sum]
  by_cases hp : p.1 = p.2
  · rw [(houdayerClusters_eq_empty_iff G p).mpr hp, sum_empty]; exact Nat.cast_nonneg m
  · refine (sum_le_sum (g := fun D ↦ origClusterSelectProb G p D * (m : ℝ))
        fun D hD ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Nat.min_le_left _ _).trans (hm D hD)) ?_).trans ?_
    · rw [origClusterSelectProb_apply]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rw [← sum_mul, sum_origClusterSelectProb_eq_one G hp, one_mul]

private lemma pairExpectedFlips_origDist_eq_div_of_two_mul_le {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) {m : ℕ}
    (hm : ∀ D ∈ houdayerClusters G p, D.card ≤ m)
    (hL : 2 * m ≤ clusterFlipCount (houdayerClusters G p)) :
    pairExpectedFlips G (origDist G) p =
      (∑ D ∈ houdayerClusters G p, (D.card : ℝ) ^ 2) /
        (clusterFlipCount (houdayerClusters G p) : ℝ) := by
  rw [pairExpectedFlips_origDist_eq_sum, sum_div]
  refine sum_congr rfl fun D hD ↦ ?_
  rw [Nat.min_eq_left (by have := hm D hD; omega), origClusterSelectProb_apply,
    ← clusterFlipCount_def]; ring

private lemma sum_uniformPairDist_clusterFlipCount_sub_half_sq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    ∑ p : (V → Bool) × (V → Bool),
        uniformPairDist V p *
          ((clusterFlipCount (houdayerClusters G p) : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 =
      (Fintype.card V : ℝ) / 4 := by
  have hsq : ∑ p : (V → Bool) × (V → Bool),
      uniformPairDist V p * (clusterFlipCount (houdayerClusters G p) : ℝ) ^ 2 =
      (Fintype.card V : ℝ) ^ 2 / 4 + (Fintype.card V : ℝ) / 4 := by
    have hflip2 : ∀ p : (V → Bool) × (V → Bool),
        (clusterFlipCount (houdayerClusters G p) : ℝ) ^ 2 =
          ∑ i : V, ∑ j : V, if ∀ k ∈ ({i, j} : Finset V), p.1 k ≠ p.2 k then (1 : ℝ) else 0 :=
      fun p ↦ by
        rw [clusterFlipCount_def, sum_card_houdayerClusters_eq_disagree_card, card_filter,
          Nat.cast_sum, sq, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, forall_mem_insert,
          Finset.mem_singleton, forall_eq]
        split_ifs <;> simp_all
    simp_rw [hflip2, mul_sum]; rw [sum_comm]
    have hrow : ∀ i : V, ∑ p : (V → Bool) × (V → Bool), ∑ j : V,
        uniformPairDist V p * (if ∀ k ∈ ({i, j} : Finset V), p.1 k ≠ p.2 k then (1 : ℝ) else 0) =
        (Fintype.card V : ℝ) / 4 + 1 / 4 := fun i ↦ by
      rw [sum_comm]; simp_rw [sum_uniformPairDist_forall_ne]
      have hterm : ∀ j : V, (1 / 2 : ℝ) ^ ({i, j} : Finset V).card =
          1 / 4 + if j = i then (1 / 4 : ℝ) else 0 := fun j ↦ by
        by_cases hij : j = i
        · subst hij; simp; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, card_pair (Ne.symm hij)]; norm_num
      simp_rw [hterm]
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
        ↓reduceIte]
      ring
    simp_rw [hrow, sum_const, card_univ, nsmul_eq_mul]; ring
  have hexp : ∀ p : (V → Bool) × (V → Bool),
      uniformPairDist V p *
          ((clusterFlipCount (houdayerClusters G p) : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 =
        uniformPairDist V p * (clusterFlipCount (houdayerClusters G p) : ℝ) ^ 2 -
          (Fintype.card V : ℝ) *
            (uniformPairDist V p * (clusterFlipCount (houdayerClusters G p) : ℝ)) +
          ((Fintype.card V : ℝ) ^ 2 / 4) * uniformPairDist V p := fun _ ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hsq, sum_uniformPairDist_mul_clusterFlipCount G, sum_uniformPairDist_eq_one V]; ring

private lemma sum_uniformPairDist_exists_card_ge_le (n m : ℕ) :
    ∑ p : (Fin n → Bool) × (Fin n → Bool),
        uniformPairDist (Fin n) p *
          (if ∃ D ∈ houdayerClusters (pathGraph n) p, m + 1 ≤ D.card then (1 : ℝ) else 0) ≤
      (n : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
  by_cases hmn : m + 1 ≤ n
  · let seg : Fin (n - m) → Finset (Fin n) :=
      fun r ↦ Icc ⟨r.1, by omega⟩ ⟨r.1 + m, by omega⟩
    have hpt : ∀ p : (Fin n → Bool) × (Fin n → Bool),
        (if ∃ D ∈ houdayerClusters (pathGraph n) p, m + 1 ≤ D.card then (1 : ℝ) else 0) ≤
          ∑ r : Fin (n - m), if ∀ k ∈ seg r, p.1 k ≠ p.2 k then (1 : ℝ) else 0 := fun p ↦ by
      split_ifs with hex
      · obtain ⟨D, hD, hm⟩ := hex
        have hD_ne := mem_houdayerClusters_nonempty hD
        let a := D.min' hD_ne; let b := D.max' hD_ne
        have hsub : D ⊆ Icc a b := fun x hx ↦ mem_Icc.mpr ⟨min'_le D x hx, le_max' D x hx⟩
        have hcard := hm.trans ((card_le_card hsub).trans_eq (Fin.card_Icc a b))
        have hab_val : b.1 + 1 - a.1 = (Icc a b).card := (Fin.card_Icc a b).symm
        let r : Fin (n - m) := ⟨a.1, by have := b.2; omega⟩
        have hall : ∀ k ∈ seg r, p.1 k ≠ p.2 k := fun k hk ↦ by
          have hk' := mem_Icc.mp hk
          have hab : a ≤ b := min'_le D b (max'_mem D hD_ne)
          exact (exists_mem_houdayerClusters_pathGraph_iff p a b).mp
            ⟨D, hD, min'_mem D hD_ne, max'_mem D hD_ne⟩ k
            ((min_eq_left hab).trans_le hk'.1)
            (hk'.2.trans ((Fin.le_def.mpr (by dsimp [r]; omega)).trans (le_max_right a b)))
        refine le_trans ?_ (single_le_sum
          (f := fun x : Fin (n - m) ↦ if ∀ k ∈ seg x, p.1 k ≠ p.2 k then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (mem_univ r))
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot]
      · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    calc
      _ ≤ ∑ p, uniformPairDist (Fin n) p *
            ∑ r : Fin (n - m), if ∀ k ∈ seg r, p.1 k ≠ p.2 k then (1 : ℝ) else 0 :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt p) (uniformPairDist_nonneg _ p)
      _ = ∑ r : Fin (n - m), (1 / 2 : ℝ) ^ (seg r).card := by
          simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun r _ ↦ by convert sum_uniformPairDist_forall_ne (seg r)
      _ = ((n - m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
          have hsc : ∀ r : Fin (n - m), (seg r).card = m + 1 := fun r ↦ by
            dsimp [seg]; rw [Fin.card_Icc]; change (r.1 + m) + 1 - r.1 = m + 1; omega
          simp_rw [hsc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n m) (by positivity)
  · rw [sum_eq_zero fun p _ ↦ by
      rw [ite_eq_right_iff.mpr]; · exact mul_zero _
      rintro ⟨D, _, hm⟩
      exact absurd (hm.trans ((card_le_univ D).trans_eq (Fintype.card_fin n))) hmn]
    positivity

private lemma abs_pairExpectedFlips_origDist_sub_le {n m : ℕ} (hm4 : 4 ≤ m) (hmn : m ^ 4 ≤ n)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    |pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p -
        (2 / (n : ℝ)) * ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2| ≤
      1 / (m : ℝ) +
        (2 / ((m : ℝ) * (n : ℝ))) *
          ((clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2) ^ 2 +
        2 * (n : ℝ) *
          (if ∃ D ∈ houdayerClusters (pathGraph n) p, m + 1 ≤ D.card then (1 : ℝ) else 0) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hmn_r : (m : ℝ) ^ 4 ≤ n := by exact_mod_cast hmn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (pow_pos hm_pos 4) hmn_r
  have hη_nn : 0 ≤ pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p :=
    pairExpectedFlips_nonneg _ fun T _ ↦ origDist_nonneg _ p T
  have hη_half : pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p ≤
      (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) / 2 :=
    pairExpectedFlips_le_half_clusterFlipCount _ (fun T _ ↦ origDist_nonneg _ p T)
      (by by_cases hp : p.1 = p.2
          · rw [(houdayerClusters_eq_empty_iff _ p).mpr hp, powerset_empty, sum_singleton,
              origDist_eq_zero_of_card_ne_one _ p (by simp)]; norm_num
          · exact (sum_powerset_origDist_eq_one _ hp).le)
  have hL_le : (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) ≤ n := by
    have : clusterFlipCount (houdayerClusters (pathGraph n) p) ≤ n := by
      rw [clusterFlipCount_def, sum_card_houdayerClusters_eq_disagree_card]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    exact_mod_cast this
  have hA_nn : (0 : ℝ) ≤ ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_bound : ∀ k : ℕ, (∀ D ∈ houdayerClusters (pathGraph n) p, D.card ≤ k) →
      ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 ≤
        (k : ℝ) * (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) := fun k hk ↦ by
    rw [clusterFlipCount_def, Nat.cast_sum, mul_sum]; refine sum_le_sum fun D hD ↦ ?_
    have hDk : (D.card : ℝ) ≤ k := by exact_mod_cast hk D hD
    nlinarith [Nat.cast_nonneg (α := ℝ) D.card]
  split_ifs with hbad
  · have hA_n : ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) :=
      (hA_bound n fun D _ ↦ (card_le_univ D).trans_eq (Fintype.card_fin n)).trans
        (mul_le_mul_of_nonneg_left hL_le hn_pos.le)
    have h2A : (2 / (n : ℝ)) * ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 ≤
        2 * (n : ℝ) := by rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; nlinarith
    have h2A_nn : 0 ≤ (2 / (n : ℝ)) * ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 :=
      mul_nonneg (div_nonneg zero_le_two hn_pos.le) hA_nn
    have h1m : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
    have h2mn : (0 : ℝ) ≤ (2 / ((m : ℝ) * (n : ℝ))) *
        ((clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2) ^ 2 :=
      mul_nonneg (div_nonneg zero_le_two (mul_nonneg hm_pos.le hn_pos.le)) (sq_nonneg _)
    rw [abs_le]; constructor <;> linarith
  · have hall : ∀ D ∈ houdayerClusters (pathGraph n) p, D.card ≤ m :=
      fun D hD ↦ Nat.lt_succ_iff.mp (not_le.mp fun hge ↦ hbad ⟨D, hD, hge⟩)
    have hη_m := pairExpectedFlips_origDist_le_of_forall_card_le (pathGraph n) p hall
    have hA_mL := hA_bound m hall
    have h16m2 : 16 * (m : ℝ) ^ 2 ≤ n := by nlinarith [sq_nonneg ((m : ℝ) ^ 2 - 16)]
    by_cases hdev : |(clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2| ≤
        (n : ℝ) / 4
    · have hL_low : (n : ℝ) / 4 ≤ (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) := by
        linarith [(abs_le.mp hdev).1]
      have h2m_L : 2 * m ≤ clusterFlipCount (houdayerClusters (pathGraph n) p) := by
        have : (2 * (m : ℝ)) ≤ (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) := by
          nlinarith
        exact_mod_cast this
      have hη_eq := pairExpectedFlips_origDist_eq_div_of_two_mul_le (pathGraph n) p hall h2m_L
      generalize pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p = η at hη_eq
      generalize (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ)
        = L at hL_low hA_mL hdev hη_eq
      generalize ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2
        = A at hA_nn hA_mL hη_eq
      have hL_pos : 0 < L := by linarith
      have hAL_le : A / L ≤ m := (div_le_iff₀ hL_pos).mpr hA_mL
      have habs1 : |η - (2 / (n : ℝ)) * A| ≤ (2 * (m : ℝ) / (n : ℝ)) * |L - (n : ℝ) / 2| := by
        rw [show η - (2 / (n : ℝ)) * A = (A / L) * (2 / (n : ℝ)) * ((n : ℝ) / 2 - L) by
              rw [hη_eq]; field_simp,
          abs_mul, abs_mul, abs_of_nonneg (div_nonneg hA_nn hL_pos.le),
          abs_of_nonneg (div_nonneg zero_le_two hn_pos.le), abs_sub_comm]
        exact mul_le_mul_of_nonneg_right
          ((mul_div_assoc' _ _ _).trans_le (div_le_div_of_nonneg_right (by linarith) hn_pos.le))
          (abs_nonneg _)
      have hmn_pos : 0 < (m : ℝ) * (n : ℝ) := mul_pos hm_pos hn_pos
      have hamgm : (2 * (m : ℝ) / (n : ℝ)) * |L - (n : ℝ) / 2| ≤
          1 / (m : ℝ) + (2 / ((m : ℝ) * (n : ℝ))) * (L - (n : ℝ) / 2) ^ 2 := by
        have hsq0 : 2 * (m : ℝ) ^ 2 * |L - (n : ℝ) / 2| ≤
            (n : ℝ) + 2 * (L - (n : ℝ) / 2) ^ 2 := by
          nlinarith [sq_nonneg (|L - (n : ℝ) / 2| - (m : ℝ) ^ 2), sq_abs (L - (n : ℝ) / 2),
            sq_nonneg (L - (n : ℝ) / 2)]
        calc
          _ = (2 * (m : ℝ) ^ 2 * |L - (n : ℝ) / 2|) / ((m : ℝ) * (n : ℝ)) := by field_simp
          _ ≤ ((n : ℝ) + 2 * (L - (n : ℝ) / 2) ^ 2) / ((m : ℝ) * (n : ℝ)) :=
              div_le_div_of_nonneg_right hsq0 hmn_pos.le
          _ = 1 / (m : ℝ) + (2 / ((m : ℝ) * (n : ℝ))) * (L - (n : ℝ) / 2) ^ 2 := by field_simp
      linarith
    · push Not at hdev
      generalize pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p = η at hη_nn hη_m
      generalize (clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ)
        = L at hL_le hA_mL hdev
      generalize ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2 = A at hA_nn hA_mL
      have h2A_m : (2 / (n : ℝ)) * A ≤ 2 * (m : ℝ) := by
        have hAn := hA_mL.trans (mul_le_mul_of_nonneg_left hL_le hm_pos.le)
        rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; nlinarith
      have h2A_nn : 0 ≤ (2 / (n : ℝ)) * A := mul_nonneg (div_nonneg zero_le_two hn_pos.le) hA_nn
      have habs_2m : |η - (2 / (n : ℝ)) * A| ≤ 2 * (m : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have hsq_dev : ((n : ℝ) / 4) ^ 2 ≤ (L - (n : ℝ) / 2) ^ 2 := by
        simpa [sq, sq_abs] using mul_self_le_mul_self (by positivity) hdev.le
      have hmn_pos : 0 < (m : ℝ) * (n : ℝ) := mul_pos hm_pos hn_pos
      have hcheb : 2 * (m : ℝ) ≤ (2 / ((m : ℝ) * (n : ℝ))) * (L - (n : ℝ) / 2) ^ 2 :=
        le_trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hmn_pos]; nlinarith)
          (mul_le_mul_of_nonneg_left hsq_dev (div_nonneg zero_le_two hmn_pos.le))
      have h1m : 0 ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
      linarith

/-- On the 1D path graph `SimpleGraph.pathGraph n`, the expected number of true flips of the
original Houdayer move under `uniformPairDist (Fin n)` converges to `3` as `n → ∞`. -/
theorem tendsto_expectedFlips_pathGraph_origDist :
    Tendsto (fun n : ℕ ↦
        expectedFlips (pathGraph n) (origDist (pathGraph n)) (uniformPairDist (Fin n)))
      atTop (nhds 3) := by
  let m : ℕ → ℕ := fun n ↦ Nat.sqrt (Nat.sqrt n)
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b * b) * (b * b),
      fun n hn ↦ Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)⟩
  have hm1_top : Tendsto (fun n ↦ m n + 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (tendsto_atTop.mp hm_top b).mono fun n hn ↦ by omega
  have h_rhs : Tendsto (fun n : ℕ ↦ (11 / 2 : ℝ) * (1 / (m n : ℝ)) +
      (2 : ℝ) * (((m n + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (m n + 1))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (11 / 2 : ℝ) * (1 / (m n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (11 / 2 : ℝ))).mul
        (tendsto_one_div_atTop_nhds_zero_nat.comp hm_top)
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (((m n + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (m n + 1)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_pow_const_div_const_pow_of_one_lt 8 one_lt_two).comp hm1_top)
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_rhs
  filter_upwards [eventually_ge_atTop 256] with n hn
  have hm4 : 4 ≤ m n := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hmn : (m n) ^ 4 ≤ n := by
    have h1 : m n * m n ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
    exact (show (m n) ^ 4 = (m n * m n) * (m n * m n) by ring).trans_le
      ((Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le n))
  have hn_le_m1 : n ≤ (m n + 1) ^ 4 := by
    have h2 : n ≤ (Nat.sqrt n + 1) ^ 2 := by have := Nat.lt_succ_sqrt n; nlinarith
    have h1s : Nat.sqrt n + 1 ≤ (m n + 1) ^ 2 := by
      have hlt : Nat.sqrt n < (m n).succ * (m n).succ := Nat.lt_succ_sqrt (Nat.sqrt n)
      nlinarith
    exact h2.trans ((Nat.pow_le_pow_left h1s 2).trans_eq (by ring))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < m n := by exact_mod_cast (show 0 < m n by omega)
  let EA : ℝ := ∑ p : (Fin n → Bool) × (Fin n → Bool), uniformPairDist (Fin n) p *
      ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2
  have hdiff1 : |expectedFlips (pathGraph n) (origDist (pathGraph n)) (uniformPairDist (Fin n)) -
      (2 / (n : ℝ)) * EA| ≤
      (3 / 2 : ℝ) * (1 / (m n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m n) := by
    rw [expectedFlips_def, show ∑ p, uniformPairDist (Fin n) p *
          pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p - (2 / (n : ℝ)) * EA =
        ∑ p, uniformPairDist (Fin n) p *
          (pairExpectedFlips (pathGraph n) (origDist (pathGraph n)) p -
            (2 / (n : ℝ)) * ∑ D ∈ houdayerClusters (pathGraph n) p, (D.card : ℝ) ^ 2) by
      dsimp only [EA]; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun p ↦ uniformPairDist (Fin n) p *
        (1 / (m n : ℝ) + (2 / ((m n : ℝ) * (n : ℝ))) *
          ((clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2) ^ 2 +
          2 * (n : ℝ) *
            (if ∃ D ∈ houdayerClusters (pathGraph n) p, m n + 1 ≤ D.card then 1 else 0)))
        fun p _ ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (uniformPairDist_nonneg _ p)]
      exact mul_le_mul_of_nonneg_left (abs_pairExpectedFlips_origDist_sub_le hm4 hmn p)
        (uniformPairDist_nonneg _ p)
    · simp_rw [mul_add]; rw [sum_add_distrib, sum_add_distrib]
      have ht1 : ∑ p : (Fin n → Bool) × (Fin n → Bool),
          uniformPairDist (Fin n) p * (1 / (m n : ℝ)) = 1 / (m n : ℝ) := by
        rw [← sum_mul, sum_uniformPairDist_eq_one (Fin n), one_mul]
      have ht2 : ∑ p : (Fin n → Bool) × (Fin n → Bool), uniformPairDist (Fin n) p *
          ((2 / ((m n : ℝ) * (n : ℝ))) *
            ((clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2) ^ 2) =
          (1 / 2 : ℝ) * (1 / (m n : ℝ)) := by
        rw [sum_congr rfl fun p _ ↦ (by ring :
            uniformPairDist (Fin n) p * ((2 / ((m n : ℝ) * (n : ℝ))) *
              ((clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2) ^ 2) =
            (2 / ((m n : ℝ) * (n : ℝ))) * (uniformPairDist (Fin n) p *
              ((clusterFlipCount (houdayerClusters (pathGraph n) p) : ℝ) - (n : ℝ) / 2) ^ 2)),
          ← mul_sum]
        have hvar := sum_uniformPairDist_clusterFlipCount_sub_half_sq (pathGraph n)
        rw [Fintype.card_fin] at hvar; rw [hvar]; field_simp; ring
      have ht3 : ∑ p : (Fin n → Bool) × (Fin n → Bool), uniformPairDist (Fin n) p *
          (2 * (n : ℝ) *
            (if ∃ D ∈ houdayerClusters (pathGraph n) p, m n + 1 ≤ D.card then 1 else 0)) ≤
          (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m n) := by
        rw [sum_congr rfl fun p _ ↦ (by ring :
            uniformPairDist (Fin n) p * (2 * (n : ℝ) *
              (if ∃ D ∈ houdayerClusters (pathGraph n) p, m n + 1 ≤ D.card then 1 else 0)) =
            (2 * (n : ℝ)) * (uniformPairDist (Fin n) p *
              (if ∃ D ∈ houdayerClusters (pathGraph n) p, m n + 1 ≤ D.card then 1 else 0))),
          ← mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_uniformPairDist_exists_card_ge_le n (m n))
          (by positivity)).trans_eq (by rw [pow_succ]; ring)
      linarith
  have hdiff2 : |(2 / (n : ℝ)) * EA - 3| ≤ 4 * (1 / (m n : ℝ)) := by
    have h01 : 0 ≤ 1 - (1 / 2 : ℝ) ^ n ∧ 1 - (1 / 2 : ℝ) ^ n ≤ 1 :=
      ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
        sub_le_self _ (pow_nonneg (by norm_num) _)⟩
    have heq : (2 / (n : ℝ)) * EA - 3 = -(4 * (1 - (1 / 2 : ℝ) ^ n) / (n : ℝ)) := by
      rw [show EA = _ from sum_uniformPairDist_sq_card_pathGraph n]; field_simp; ring
    have hmn_le : (m n : ℝ) ≤ n := by
      have : m n ≤ n := le_trans (by nlinarith) hmn; exact_mod_cast this
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
    exact (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans
      ((mul_one_div (4 : ℝ) (m n : ℝ)).symm ▸
        div_le_div_of_nonneg_left (by norm_num) hm_pos hmn_le)
  have hexp_le : (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m n) ≤
      (2 : ℝ) * (((m n + 1 : ℕ) : ℝ) ^ 8 / (2 : ℝ) ^ (m n + 1)) := by
    have hn2 : (n : ℝ) ^ 2 ≤ ((m n + 1 : ℕ) : ℝ) ^ 8 := by
      exact_mod_cast (Nat.pow_le_pow_left hn_le_m1 2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hn2 (pow_nonneg (by norm_num) _)).trans_eq
      (by rw [one_div_pow, pow_succ]; field_simp; ring)
  rw [Real.norm_eq_abs]
  have habs := abs_sub_le
    (expectedFlips (pathGraph n) (origDist (pathGraph n)) (uniformPairDist (Fin n)))
    ((2 / (n : ℝ)) * EA) 3
  linarith

/-! ### Concrete non-vacuity witness on `SimpleGraph.pathGraph 4` -/

/-- Concrete configuration pair on `Fin 4` with two Houdayer clusters `{0}` and `{2, 3}` on
`SimpleGraph.pathGraph 4`. -/
def witnessPair4 : (Fin 4 → Bool) × (Fin 4 → Bool) :=
  (fun i ↦ decide (i.1 ≠ 1), fun _ ↦ false)

/-- Definitional unfolding of `witnessPair4`. -/
theorem witnessPair4_def :
    witnessPair4 = (fun i : Fin 4 ↦ decide (i.1 ≠ 1), fun _ ↦ false) := by rfl

private def hasSplit4 (p : (Fin 4 → Bool) × (Fin 4 → Bool)) : Bool :=
  decide (∃ i k j : Fin 4, i < k ∧ k < j ∧ p.1 i ≠ p.2 i ∧ p.1 k = p.2 k ∧ p.1 j ≠ p.2 j)

private lemma hasSplit4_eq_true_iff (p : (Fin 4 → Bool) × (Fin 4 → Bool)) :
    hasSplit4 p = true ↔ 2 ≤ (houdayerClusters (pathGraph 4) p).card := by
  rw [hasSplit4, decide_eq_true_eq]; constructor
  · rintro ⟨i, k, j, hik, hkj, hi, hk, hj⟩
    obtain ⟨D₁, hD₁, hiD₁⟩ := (exists_mem_houdayerClusters_pathGraph_iff p i i).mpr
      fun x hx1 hx2 ↦ by simpa [le_antisymm hx2 hx1] using hi
    obtain ⟨D₂, hD₂, hjD₂⟩ := (exists_mem_houdayerClusters_pathGraph_iff p j j).mpr
      fun x hx1 hx2 ↦ by simpa [le_antisymm hx2 hx1] using hj
    have hne : D₁ ≠ D₂ := fun heq ↦ ((exists_mem_houdayerClusters_pathGraph_iff p i j).mp
      ⟨D₁, hD₁, hiD₁.1, heq ▸ hjD₂.1⟩ k
      ((min_eq_left (hik.trans hkj).le).trans_le hik.le)
      (hkj.le.trans (max_eq_right (hik.trans hkj).le).ge)) hk
    exact (card_pair hne).symm.trans_le
      (card_le_card (insert_subset hD₁ (singleton_subset_iff.mpr hD₂)))
  · intro h2
    obtain ⟨D₁, D₂, hD₁, hD₂, hne⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < (houdayerClusters (pathGraph 4) p).card)
    obtain ⟨u, hu⟩ := mem_houdayerClusters_nonempty hD₁
    obtain ⟨v, hv⟩ := mem_houdayerClusters_nonempty hD₂
    have hnot : ¬ ∀ k : Fin 4, min u v ≤ k → k ≤ max u v → p.1 k ≠ p.2 k := fun hall ↦ by
      obtain ⟨D, hD, huD, hvD⟩ := (exists_mem_houdayerClusters_pathGraph_iff p u v).mpr hall
      have h1 : D₁ = D := not_ne_iff.mp fun h ↦
        Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hD₁ hD h) hu huD
      have h2' : D₂ = D := not_ne_iff.mp fun h ↦
        Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hD₂ hD h) hv hvD
      exact hne (h1.trans h2'.symm)
    push Not at hnot; obtain ⟨k, hk1, hk2, hk_eq⟩ := hnot
    have hmin_ne : p.1 (min u v) ≠ p.2 (min u v) := by
      rcases min_choice u v with h | h <;> rw [h] <;>
        [exact ne_of_mem_houdayerClusters hD₁ hu; exact ne_of_mem_houdayerClusters hD₂ hv]
    have hmax_ne : p.1 (max u v) ≠ p.2 (max u v) := by
      rcases max_choice u v with h | h <;> rw [h] <;>
        [exact ne_of_mem_houdayerClusters hD₁ hu; exact ne_of_mem_houdayerClusters hD₂ hv]
    exact ⟨min u v, k, max u v, lt_of_le_of_ne hk1 fun h ↦ hmin_ne (h ▸ hk_eq),
      lt_of_le_of_ne hk2 fun h ↦ hmax_ne (h ▸ hk_eq), hmin_ne, hk_eq, hmax_ne⟩

private lemma card_houdayerClusters_pathGraph4_le_two (p : (Fin 4 → Bool) × (Fin 4 → Bool)) :
    (houdayerClusters (pathGraph 4) p).card ≤ 2 := by
  by_contra! hc3
  obtain ⟨s, hsC, hs3⟩ := exists_subset_card_eq hc3
  obtain ⟨D₁, D₂, D₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hs3
  have hD₁ : D₁ ∈ houdayerClusters (pathGraph 4) p := hsC (by simp)
  have hD₂ : D₂ ∈ houdayerClusters (pathGraph 4) p := hsC (by simp)
  have hD₃ : D₃ ∈ houdayerClusters (pathGraph 4) p := hsC (by simp)
  have hgap : ∀ {Da Db : Finset (Fin 4)} (hDa : Da ∈ houdayerClusters (pathGraph 4) p)
      (hDb : Db ∈ houdayerClusters (pathGraph 4) p), Da ≠ Db →
      (Da.min' (mem_houdayerClusters_nonempty hDa)).1 + 2 ≤
        (Db.min' (mem_houdayerClusters_nonempty hDb)).1 ∨
      (Db.min' (mem_houdayerClusters_nonempty hDb)).1 + 2 ≤
        (Da.min' (mem_houdayerClusters_nonempty hDa)).1 := fun {Da Db} hDa hDb hne ↦ by
    by_contra hclose
    let u := Da.min' (mem_houdayerClusters_nonempty hDa)
    let v := Db.min' (mem_houdayerClusters_nonempty hDb)
    have hu : u ∈ Da := min'_mem Da _; have hv : v ∈ Db := min'_mem Db _
    obtain ⟨D, hD, huD, hvD⟩ := (exists_mem_houdayerClusters_pathGraph_iff p u v).mpr
      fun k hk1 hk2 ↦ by
        have hkuv : k = u ∨ k = v := by
          rcases le_total u v with huv | hvu
          · rw [min_eq_left huv] at hk1; rw [max_eq_right huv] at hk2
            have : u.1 ≤ k.1 := hk1; have : k.1 ≤ v.1 := hk2
            exact ((by omega : k.1 = u.1 ∨ k.1 = v.1).imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h))
          · rw [min_eq_right hvu] at hk1; rw [max_eq_left hvu] at hk2
            have : v.1 ≤ k.1 := hk1; have : k.1 ≤ u.1 := hk2
            exact ((by omega : k.1 = u.1 ∨ k.1 = v.1).imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h))
        exact hkuv.elim (fun h ↦ h ▸ ne_of_mem_houdayerClusters hDa hu)
          (fun h ↦ h ▸ ne_of_mem_houdayerClusters hDb hv)
    have h1 : Da = D := not_ne_iff.mp fun h ↦
      Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hDa hD h) hu huD
    have h2 : Db = D := not_ne_iff.mp fun h ↦
      Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hDb hD h) hv hvD
    exact hne (h1.trans h2.symm)
  have g12 := hgap hD₁ hD₂ h12; have g13 := hgap hD₁ hD₃ h13; have g23 := hgap hD₂ hD₃ h23
  have b1 := (D₁.min' (mem_houdayerClusters_nonempty hD₁)).2
  have b2 := (D₂.min' (mem_houdayerClusters_nonempty hD₂)).2
  have b3 := (D₃.min' (mem_houdayerClusters_nonempty hD₃)).2
  omega

private lemma pairExpectedFlips_pathGraph4_eq (p : (Fin 4 → Bool) × (Fin 4 → Bool)) :
    pairExpectedFlips (pathGraph 4) (origDist (pathGraph 4)) p =
        (if hasSplit4 p then 1 else 0) ∧
      pairExpectedFlips (pathGraph 4) (uccDist (pathGraph 4)) p =
        (if hasSplit4 p then (1 / 2 : ℝ) else 0) := by
  classical
  let C := houdayerClusters (pathGraph 4) p
  cases hs : hasSplit4 p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hc1 : C.card ≤ 1 := by
      have := mt (hasSplit4_eq_true_iff p).mpr (by simp [hs]); dsimp only [C]; omega
    have hzero : ∀ ν : (Fin 4 → Bool) × (Fin 4 → Bool) → Finset (Finset (Fin 4)) → ℝ,
        pairExpectedFlips (pathGraph 4) ν p = 0 := fun ν ↦ by
      rw [pairExpectedFlips_def]; refine sum_eq_zero fun T hTP ↦ ?_
      change ν p T * (trueFlipCount C T : ℝ) = 0
      have hT : T ⊆ C := mem_powerset.mp hTP
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((card_le_card hT).trans hc1) with h0 | h1
      · rw [card_eq_zero.mp h0, trueFlipCount_empty, Nat.cast_zero, mul_zero]
      · rw [eq_of_subset_of_card_le hT (by omega), trueFlipCount_self, Nat.cast_zero, mul_zero]
    exact ⟨hzero _, hzero _⟩
  · simp only [↓reduceIte]
    have hc2 : C.card = 2 := le_antisymm (card_houdayerClusters_pathGraph4_le_two p)
      ((hasSplit4_eq_true_iff p).mp hs)
    obtain ⟨_, k₀, _, _, _, _, hk₀, _⟩ := decide_eq_true_eq.mp hs
    have hflip_le : clusterFlipCount C ≤ 3 := by
      rw [clusterFlipCount_def, sum_card_houdayerClusters_eq_disagree_card]
      have hsub : univ.filter (fun x : Fin 4 ↦ p.1 x ≠ p.2 x) ⊆ univ.erase k₀ :=
        fun x hx ↦ mem_erase.mpr ⟨fun h ↦ (mem_filter.mp hx).2 (h ▸ hk₀), mem_univ x⟩
      exact (card_le_card hsub).trans (by simp)
    obtain ⟨D₁, D₂, h12, hC_eq⟩ := card_eq_two.mp hc2
    have hD₁ : D₁ ∈ C := hC_eq ▸ mem_insert_self D₁ {D₂}
    have hD₂ : D₂ ∈ C := hC_eq ▸ mem_insert_of_mem (mem_singleton_self D₂)
    have hcards : 1 ≤ D₁.card ∧ 1 ≤ D₂.card ∧ D₁.card + D₂.card = clusterFlipCount C :=
      ⟨card_pos.mpr (mem_houdayerClusters_nonempty hD₁),
        card_pos.mpr (mem_houdayerClusters_nonempty hD₂), by
          rw [hC_eq, clusterFlipCount_insert (notMem_singleton.mpr h12),
            clusterFlipCount_singleton]⟩
    have hmin1 : min D₁.card (clusterFlipCount C - D₁.card) = 1 ∧
        min D₂.card (clusterFlipCount C - D₂.card) = 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [pairExpectedFlips_origDist_eq_sum]
      have hp : p.1 ≠ p.2 := fun heq ↦ by
        dsimp only [C] at hc2
        rw [(houdayerClusters_eq_empty_iff _ p).mpr heq, card_empty] at hc2; omega
      have htot := sum_origClusterSelectProb_eq_one (pathGraph 4) hp
      change ∑ D ∈ C, origClusterSelectProb (pathGraph 4) p D *
        ((min D.card (clusterFlipCount C - D.card) : ℕ) : ℝ) = 1
      change ∑ D ∈ C, origClusterSelectProb (pathGraph 4) p D = 1 at htot
      rw [hC_eq, sum_pair h12] at htot ⊢
      rw [← hC_eq, hmin1.1, hmin1.2]; push_cast; linarith
    · rw [pairExpectedFlips_def]
      change ∑ T ∈ C.powerset, uccDist (pathGraph 4) p T * (trueFlipCount C T : ℝ) = 1 / 2
      have hucc : ∀ T ∈ C.powerset, uccDist (pathGraph 4) p T = 1 / 4 := fun T hT ↦ by
        rw [uccDist_apply_of_mem _ p hT]; change 1 / (2 : ℝ) ^ C.card = 1 / 4; rw [hc2]; norm_num
      rw [sum_congr rfl fun T hT ↦ by rw [hucc T hT], ← mul_sum]
      have ht1 : trueFlipCount C {D₁} = 1 := by
        rw [trueFlipCount_def, clusterFlipCount_singleton]
        have := clusterFlipCount_add_sdiff (C := C) (singleton_subset_iff.mpr hD₁)
        rw [clusterFlipCount_singleton] at this
        rw [show clusterFlipCount (C \ {D₁}) = clusterFlipCount C - D₁.card by omega, hmin1.1]
      have ht2 : trueFlipCount C {D₂} = 1 := by
        rw [trueFlipCount_def, clusterFlipCount_singleton]
        have := clusterFlipCount_add_sdiff (C := C) (singleton_subset_iff.mpr hD₂)
        rw [clusterFlipCount_singleton] at this
        rw [show clusterFlipCount (C \ {D₂}) = clusterFlipCount C - D₂.card by omega, hmin1.2]
      have hd2 : ({D₂} : Finset (Finset (Fin 4))) = insert D₂ ∅ := rfl
      rw [hC_eq, sum_powerset_insert (notMem_singleton.mpr h12)]
      simp_rw [hd2, sum_powerset_insert (notMem_empty D₂), powerset_empty, sum_singleton, ← hd2]
      rw [← hC_eq]
      change (1 / 4 : ℝ) * (((trueFlipCount C ∅ : ℝ) + (trueFlipCount C {D₂} : ℝ)) +
        ((trueFlipCount C {D₁} : ℝ) + (trueFlipCount C C : ℝ))) = 1 / 2
      rw [trueFlipCount_empty, trueFlipCount_self, ht1, ht2]; norm_num

/-- Exact rational values of `pairExpectedFlips` on `witnessPair4` and of `expectedFlips` on
`SimpleGraph.pathGraph 4` under `uniformPairDist (Fin 4)`. -/
theorem pathGraph4_witness_properties :
    pairExpectedFlips (pathGraph 4) (origDist (pathGraph 4)) witnessPair4 = 1 ∧
      pairExpectedFlips (pathGraph 4) (uccDist (pathGraph 4)) witnessPair4 = 1 / 2 ∧
      expectedFlips (pathGraph 4) (origDist (pathGraph 4)) (uniformPairDist (Fin 4)) = 5 / 16 ∧
      expectedFlips (pathGraph 4) (uccDist (pathGraph 4)) (uniformPairDist (Fin 4)) = 5 / 32 := by
  have hw_split : hasSplit4 witnessPair4 = true := by decide
  have hw := pairExpectedFlips_pathGraph4_eq witnessPair4
  simp only [hw_split, ↓reduceIte] at hw
  have hcount :
      (univ.filter (fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦ hasSplit4 p = true)).card = 80 := by
    decide
  have hsum_split : ∑ p : (Fin 4 → Bool) × (Fin 4 → Bool),
      uniformPairDist (Fin 4) p * (if hasSplit4 p then (1 : ℝ) else 0) = 5 / 16 := by
    simp_rw [uniformPairDist_apply, Fintype.card_fin]
    rw [← mul_sum, ← sum_filter, sum_const, hcount, nsmul_eq_mul]; norm_num
  refine ⟨hw.1, hw.2, ?_, ?_⟩
  · rw [expectedFlips_def, sum_congr rfl fun p _ ↦ by
      rw [(pairExpectedFlips_pathGraph4_eq p).1], hsum_split]
  · rw [expectedFlips_def, sum_congr rfl fun p _ ↦ by
      rw [(pairExpectedFlips_pathGraph4_eq p).2,
        show (if hasSplit4 p then (1 / 2 : ℝ) else 0) =
          (if hasSplit4 p then (1 : ℝ) else 0) * (1 / 2) by
            cases hasSplit4 p <;> norm_num, ← mul_assoc]]
    rw [← sum_mul, hsum_split]; norm_num

end PathGraph1D

end Papers.arxiv_2211_11556
