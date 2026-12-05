module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06858.Defs
public import Papers.arxiv_2208_06858.LoopedGraphDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Looped Kneser Cubes, Partition Lemma `p(t+1)`, Harris's Inequality, and Inequality `(1)`

Formalization of Subsections 2.1–2.3 and `p_{intersecting}(2) ≤ 3/8` from
Alon–Friedgut–Kalai–Kindler (`arXiv:2208.06858`), all under standard Lean axioms:

1. **Looped Kneser cubes and `Kneser2Conjecture` (`main.tex:318–342`)**:
   Using `LoopedGraph`, `kneserCubeGraph`, and `Kneser2Conjecture` from
   `Papers.arxiv_2208_06858.LoopedGraphDefs`, proves
   `pIntersectingFin_eq_barAlpha_kneserCubeGraph`, fixed-`n` decay
   `tendsto_barAlpha_kneserCubeGraph_boxPower_fixed`, and
   `kneserHatConjecture_iff_kneser2Conjecture`.
2. **Partition Lemma `\ref{p(t+1)}` (`main.tex:343–368`)**:
   `lemma_p_succ` via `IndStrategy`, plus `lemma_p_succ_dict` and `lemma_p_succ_intersecting`.
3. **Harris's inequality and `p_{intersecting}(2) ≤ 3/8` (`main.tex:252, 377–380`)**:
   `fkg_cube_upperSet`, `fkg_cube_lowerSet`, `pIntersectingFin_two_le_three_eighths`, and
   `pIntersecting_two_le_three_eighths`.
4. **Maximal intersecting distribution and Inequality `\eqref{1}` (`main.tex:369–394`)**:
   `maxIntersectingFamily`, `InducedMaxInterDist`, `marginal_inducedMaxInterDist`,
   `half_le_cond_inducedMaxInterDist`, `isUpperSet_corr_inducedMaxInterDist`,
   `pIntersectingFin_succ_le`, `pIntersectingFin_succ_le_posCorr`, and `pMonotoneFin_succ_le`.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset Filter

section KneserCubeGame

/-- For `1 ≤ t`, `winningSetFamily (Fin n → Bool) (intersectingFamily n) t` consists precisely
of the finite independent sets of `(kneserCubeGraph n).boxPower t`. -/
theorem mem_winningSetFamily_intersecting_iff_isIndepSet {t n : ℕ} (ht : 1 ≤ t)
    {S : Finset (Fin t → Fin n → Bool)} :
    S ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t ↔
      ((kneserCubeGraph n).boxPower t).IsIndepSet (S : Set (Fin t → Fin n → Bool)) := by
  rw [LoopedGraph.isIndepSet_def]
  constructor
  · intro hS x hx y hy hadj
    obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hS
    rw [Finset.mem_coe, DirectStrategy.mem_winningSet_iff] at hx hy
    obtain ⟨i, hi, heq⟩ := (LoopedGraph.boxPower_adj (kneserCubeGraph n) t x y).mp hadj
    have hfun : (fun j : {j : Fin t // j ≠ i} ↦ x j.1) = fun j ↦ y j.1 :=
      funext fun j ↦ heq j.1 j.2
    let W := f i (fun j ↦ x j.1)
    obtain ⟨k, hxk, hyk⟩ := (isIntersectingCube_def W.1).mp (mem_intersectingFamily_iff.mp W.2)
      (x i) (hx i) (y i) (by simpa [W, hfun] using hy i)
    exact (kneserCubeGraph_adj (x i) (y i)).mp hi k ⟨hxk, hyk⟩
  · intro hS
    let fiber : (i : Fin t) → ({j : Fin t // j ≠ i} → Fin n → Bool) → Finset (Fin n → Bool) :=
      fun i g ↦ Finset.univ.filter fun b ↦
        (fun k : Fin t ↦ if h : k = i then b else g ⟨k, h⟩) ∈ S
    have hfiber : ∀ i g, fiber i g ∈ intersectingFamily n := fun i g ↦ by
      rw [mem_intersectingFamily_iff, isIntersectingCube_def]
      intro b₁ hb₁ b₂ hb₂
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      by_contra hnot; push Not at hnot
      exact hS _ hb₁ _ hb₂ ((LoopedGraph.boxPower_adj (kneserCubeGraph n) t _ _).mpr
        ⟨i, (kneserCubeGraph_adj _ _).mpr (by simpa using hnot), fun j hj ↦ by simp [hj]⟩)
    let f : DirectStrategy (Fin n → Bool) (intersectingFamily n) t :=
      fun i g ↦ ⟨fiber i g, hfiber i g⟩
    refine mem_winningSetFamily_iff.mpr ⟨f, ext fun x ↦ ?_⟩
    rw [DirectStrategy.mem_winningSet_iff]
    constructor
    · intro hx
      have h0 := hx ⟨0, ht⟩
      have hrep : (fun k : Fin t ↦ if h : k = ⟨0, ht⟩ then x ⟨0, ht⟩ else x k) = x :=
        funext fun k ↦ by by_cases h : k = ⟨0, ht⟩ <;> simp [h]
      simp only [f, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h0; rwa [hrep] at h0
    · intro hx i
      have hrep : (fun k : Fin t ↦ if h : k = i then x i else x k) = x :=
        funext fun k ↦ by by_cases h : k = i <;> simp [h]
      simp only [f, fiber, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [hrep]

/-- Observation (`main.tex:333–336`):
`pIntersectingFin t n = ((kneserCubeGraph n).boxPower t).barAlpha` for all `1 ≤ t`. -/
theorem pIntersectingFin_eq_barAlpha_kneserCubeGraph {t n : ℕ} (ht : 1 ≤ t) :
    pIntersectingFin t n = ((kneserCubeGraph n).boxPower t).barAlpha := by
  rw [pIntersectingFin_def, gameProb_def, LoopedGraph.barAlpha_eq_sSup]
  congr 1; ext r; simp [mem_winningSetFamily_intersecting_iff_isIndepSet ht]

/-- For fixed `n` and any `t`, `((kneserCubeGraph n).boxPower t).barAlpha ≤ (1 - 2⁻¹ ^ n) ^ t`. -/
theorem barAlpha_kneserCubeGraph_boxPower_le_pow (t n : ℕ) :
    ((kneserCubeGraph n).boxPower t).barAlpha ≤ (1 - (2⁻¹ : ℝ) ^ n) ^ t := by
  obtain ⟨S, hS, hcard⟩ := ((kneserCubeGraph n).boxPower t).exists_isIndepSet_card_eq_indepNum
  let good : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).erase (fun _ ↦ false)
  have hsub : S ⊆ Fintype.piFinset fun _ : Fin t ↦ good := fun x hx ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_erase.mpr ⟨fun hi ↦ hS.not_adj_self hx
      ((kneserCubeGraph_boxPower_adj_self_iff x).mpr ⟨i, hi⟩), Finset.mem_univ _⟩
  have hcard_good : good.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hle : S.card ≤ (2 ^ n - 1) ^ t := by
    simpa [Fintype.card_piFinset, hcard_good] using Finset.card_le_card hsub
  have hden : (Fintype.card (Fin t → Fin n → Bool) : ℝ) = ((2 : ℝ) ^ n) ^ t := by simp
  have hcast : (S.card : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) ^ t := by exact_mod_cast hle
  have hsub1 : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  rw [LoopedGraph.barAlpha_def, ← hcard, hden]
  calc
    (S.card : ℝ) / ((2 : ℝ) ^ n) ^ t
        ≤ ((2 ^ n - 1 : ℕ) : ℝ) ^ t / ((2 : ℝ) ^ n) ^ t := by gcongr
    _ = (1 - (2⁻¹ : ℝ) ^ n) ^ t := by
      rw [hsub1, ← div_pow, sub_div, div_self (by positivity), one_div, inv_pow]

/-- For every fixed `n`, `((kneserCubeGraph n).boxPower t).barAlpha → 0` as `t → ∞`. -/
theorem tendsto_barAlpha_kneserCubeGraph_boxPower_fixed (n : ℕ) :
    Tendsto (fun t ↦ ((kneserCubeGraph n).boxPower t).barAlpha) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (pow_le_one₀ (by positivity)
      (by norm_num))) (sub_lt_self _ (by positivity)))
    (fun t ↦ ((kneserCubeGraph n).boxPower t).barAlpha_nonneg)
    (fun t ↦ barAlpha_kneserCubeGraph_boxPower_le_pow t n)

/-- Equivalence between `KneserHatConjecture` (`Conjecture \ref{Kneser}`) and `Kneser2Conjecture`
(`Conjecture \ref{Kneser2}`). -/
theorem kneserHatConjecture_iff_kneser2Conjecture :
    KneserHatConjecture ↔ Kneser2Conjecture := by
  rw [kneserHatConjecture_iff, kneser2Conjecture_iff]
  refine tendsto_congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  rw [pIntersecting_def]; congr 1; ext r; simp [pIntersectingFin_eq_barAlpha_kneserCubeGraph ht]

end KneserCubeGame

section PartitionLemma

private theorem unifProb_indStrategy_winningSet_succ {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {k : ℕ} (s : IndStrategy B 𝒲 (k + 2)) :
    unifProb s.winningSet =
      (∑ x₂ : B, unifProb ((s.1 x₂).winningSet ∩
        (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion
          fun W ↦ Finset.univ.filter fun x₁ : Fin (k + 1) → B ↦ s.2 x₁ = W)) /
        (Fintype.card B : ℝ) := by
  let V : {W : Finset B // W ∈ 𝒲} → Finset (Fin (k + 1) → B) :=
    fun W ↦ Finset.univ.filter fun x₁ ↦ s.2 x₁ = W
  let e : (Fin (k + 2) → B) ≃ (Fin (k + 1) → B) × B :=
    { toFun := fun z ↦ (Fin.init z, z (Fin.last (k + 1)))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self
      right_inv := fun _ ↦ by
        refine Prod.ext ?_ ?_ <;> dsimp only
        · exact Fin.init_snoc _ _
        · exact Fin.snoc_last _ _ }
  have hmem_biUnion : ∀ (x₁ : Fin (k + 1) → B) (x₂ : B),
      x₁ ∈ (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V ↔
        x₂ ∈ (s.2 x₁).1 := fun x₁ x₂ ↦ by
    simp only [V, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨W, hW, heq⟩ ↦ heq ▸ hW, fun h ↦ ⟨s.2 x₁, h, rfl⟩⟩
  have hmap : s.winningSet.map e.toEmbedding =
      Finset.univ.biUnion fun x₂ : B ↦
        ((s.1 x₂).winningSet ∩
          (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V) ×ˢ {x₂} := by
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨z, hz, heq⟩
      rw [IndStrategy.mem_winningSet_succ_iff] at hz
      have h1 : Fin.init z = x₁ := congrArg Prod.fst heq
      have h2 : z (Fin.last (k + 1)) = x₂ := congrArg Prod.snd heq
      refine ⟨x₂, Finset.mem_product.mpr ⟨Finset.mem_inter.mpr
        ⟨by simpa [h1, h2] using hz.1, (hmem_biUnion x₁ x₂).mpr (by simpa [h1, h2] using hz.2)⟩,
        Finset.mem_singleton_self _⟩⟩
    · rintro ⟨b, hb⟩
      simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_singleton] at hb
      rcases hb with ⟨⟨hx1, hx2⟩, rfl⟩
      refine ⟨e.symm (x₁, x₂), ?_, e.apply_symm_apply (x₁, x₂)⟩
      change Fin.snoc x₁ x₂ ∈ s.winningSet
      rw [IndStrategy.mem_winningSet_succ_iff, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hx1, (hmem_biUnion x₁ x₂).mp hx2⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset B) : Set B) fun x₂ : B ↦
      ((s.1 x₂).winningSet ∩
        (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V) ×ˢ {x₂} :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun p ha hb ↦ by
      simp only [Finset.mem_product, Finset.mem_singleton] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  have hcard : s.winningSet.card =
      ∑ x₂ : B, ((s.1 x₂).winningSet ∩
        (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V).card := by
    rw [← Finset.card_map e.toEmbedding, hmap, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hcard_dom :
      Fintype.card (Fin (k + 2) → B) = Fintype.card (Fin (k + 1) → B) * Fintype.card B := by
    simpa using Fintype.card_congr e
  rw [unifProb_def, hcard, hcard_dom, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  dsimp only [V]
  simp_rw [unifProb_def, Finset.sum_div, div_div]

private theorem bddAbove_inner_winning {B : Type*} [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) (S : Finset (Fin t → B)) :
    BddAbove {r : ℝ | ∃ W₁ ∈ winningSetFamily B 𝒲 t, r = unifProb (W₁ ∩ S)} :=
  ⟨1, fun _ ⟨W₁, _, h⟩ ↦ h ▸ unifProb_le_one (W₁ ∩ S)⟩

private theorem inner_winning_nonempty {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (h𝒲 : 𝒲.Nonempty) (t : ℕ) (S : Finset (Fin t → B)) :
    {r : ℝ | ∃ W₁ ∈ winningSetFamily B 𝒲 t, r = unifProb (W₁ ∩ S)}.Nonempty :=
  let ⟨W₁, hW₁⟩ := winningSetFamily_nonempty h𝒲 t
  ⟨unifProb (W₁ ∩ S), W₁, hW₁, rfl⟩

/-- **Lemma `\ref{p(t+1)}` (`main.tex:361–366`)**: for finite nonempty `B`, nonempty `𝒲`,
and `1 ≤ t`, `gameProb B 𝒲 (t + 1)` equals the supremum over partitions `V` of `B^t` indexed by
`𝒲` of the expected maximum overlap with `W₁ ∈ winningSetFamily B 𝒲 t`. -/
theorem lemma_p_succ {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {𝒲 : Finset (Finset B)} (h𝒲 : 𝒲.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    gameProb B 𝒲 (t + 1) =
      sSup {x : ℝ | ∃ V : {W : Finset B // W ∈ 𝒲} → Finset (Fin t → B),
        (∀ x₁ : Fin t → B, ∃! W, x₁ ∈ V W) ∧
        x = (∑ x₂ : B, sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily B 𝒲 t,
          r = unifProb (W₁ ∩
            (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V)}) /
          (Fintype.card B : ℝ)} := by
  rcases t with _ | k
  · omega
  let partObj (V : {W : Finset B // W ∈ 𝒲} → Finset (Fin (k + 1) → B)) : ℝ :=
    (∑ x₂ : B, sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily B 𝒲 (k + 1),
      r = unifProb (W₁ ∩
        (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V)}) /
      (Fintype.card B : ℝ)
  let partSet : Set ℝ :=
    {x : ℝ | ∃ V : {W : Finset B // W ∈ 𝒲} → Finset (Fin (k + 1) → B),
      (∀ x₁ : Fin (k + 1) → B, ∃! W, x₁ ∈ V W) ∧ x = partObj V}
  change gameProb B 𝒲 (k + 2) = sSup partSet
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by positivity
  have houter_ne : partSet.Nonempty := by
    obtain ⟨W₀, hW₀⟩ := h𝒲
    let V₀ : {W : Finset B // W ∈ 𝒲} → Finset (Fin (k + 1) → B) :=
      fun W ↦ if W = ⟨W₀, hW₀⟩ then Finset.univ else ∅
    exact ⟨partObj V₀, V₀, fun _ ↦ ⟨⟨W₀, hW₀⟩, by simp [V₀], fun W hW ↦ by
      by_contra hne; simp [V₀, hne] at hW⟩, rfl⟩
  have houter_bdd : BddAbove partSet := by
    refine ⟨1, ?_⟩
    rintro _ ⟨V, _, rfl⟩
    refine (div_le_one hBpos).mpr ?_
    calc
      ∑ x₂ : B, sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily B 𝒲 (k + 1), r = unifProb (W₁ ∩
          (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V)}
          ≤ ∑ _x₂ : B, (1 : ℝ) := Finset.sum_le_sum fun x₂ _ ↦
            csSup_le (inner_winning_nonempty h𝒲 (k + 1) _) fun _ ⟨_, _, h⟩ ↦ h ▸ unifProb_le_one _
      _ = (Fintype.card B : ℝ) := by simp
  refine le_antisymm ?_ (csSup_le houter_ne ?_)
  · obtain ⟨S, hS, hEq⟩ := exists_winningSet_unifProb_eq_gameProb h𝒲 (k + 2)
    obtain ⟨s, rfl⟩ := mem_winningSetFamily_succ_iff.mp hS
    let V : {W : Finset B // W ∈ 𝒲} → Finset (Fin (k + 1) → B) :=
      fun W ↦ Finset.univ.filter fun x₁ ↦ s.2 x₁ = W
    have hV : ∀ x₁ : Fin (k + 1) → B, ∃! W, x₁ ∈ V W := fun x₁ ↦
      ⟨s.2 x₁, by simp [V], fun W hW ↦ (Finset.mem_filter.mp hW).2.symm⟩
    have hle_sum : unifProb s.winningSet ≤ partObj V := by
      rw [unifProb_indStrategy_winningSet_succ s]
      dsimp only [partObj]
      gcongr with x₂ _
      exact le_csSup (bddAbove_inner_winning 𝒲 (k + 1) _)
        ⟨(s.1 x₂).winningSet, mem_winningSetFamily_succ_iff.mpr ⟨s.1 x₂, rfl⟩, rfl⟩
    exact hEq.symm.trans_le (hle_sum.trans (le_csSup houter_bdd ⟨V, hV, rfl⟩))
  · rintro _ ⟨V, hV, rfl⟩
    classical
    let s₂ : (Fin (k + 1) → B) → {W : Finset B // W ∈ 𝒲} :=
      fun x₁ ↦ Classical.choose (hV x₁).exists
    have hs₂_spec : ∀ x₁, x₁ ∈ V (s₂ x₁) := fun x₁ ↦ Classical.choose_spec (hV x₁).exists
    have hV_eq : ∀ W : {W : Finset B // W ∈ 𝒲},
        (Finset.univ.filter fun x₁ ↦ s₂ x₁ = W) = V W := fun W ↦ ext fun x₁ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h ▸ hs₂_spec x₁, fun hx ↦ ((hV x₁).unique hx (hs₂_spec x₁)).symm⟩
    have hmax_each : ∀ x₂ : B, ∃ s₁ : IndStrategy B 𝒲 (k + 1),
        unifProb (s₁.winningSet ∩
          (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V) =
        sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily B 𝒲 (k + 1), r = unifProb (W₁ ∩
          (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V)} := by
      intro x₂
      let Sx₂ := (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion V
      obtain ⟨W₁, hW₁, hmax⟩ := Finset.exists_max_image (winningSetFamily B 𝒲 (k + 1))
        (fun W₁ ↦ unifProb (W₁ ∩ Sx₂)) (winningSetFamily_nonempty h𝒲 (k + 1))
      obtain ⟨s₁, hs₁⟩ := mem_winningSetFamily_succ_iff.mp hW₁
      exact ⟨s₁, le_antisymm
        (le_csSup (bddAbove_inner_winning 𝒲 (k + 1) Sx₂) ⟨s₁.winningSet, hs₁ ▸ hW₁, rfl⟩)
        (csSup_le (inner_winning_nonempty h𝒲 (k + 1) Sx₂) fun _ ⟨W', hW', h⟩ ↦
          h ▸ hs₁ ▸ hmax W' hW')⟩
    choose s₁ hs₁ using hmax_each
    let s : IndStrategy B 𝒲 (k + 2) := (s₁, s₂)
    have hs_eq : partObj V = unifProb s.winningSet := by
      rw [unifProb_indStrategy_winningSet_succ s]
      dsimp only [partObj]
      congr 1; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      change _ = unifProb ((s₁ x₂).winningSet ∩
        (Finset.univ.filter fun W : {W : Finset B // W ∈ 𝒲} ↦ x₂ ∈ W.1).biUnion
          fun W ↦ Finset.univ.filter fun x₁ ↦ s₂ x₁ = W)
      simp_rw [hV_eq, hs₁ x₂]
    rw [hs_eq]
    exact unifProb_le_gameProb (mem_winningSetFamily_succ_iff.mpr ⟨s, rfl⟩)

/-- Specialization of `lemma_p_succ` to `pDictFin (t + 1) n`. -/
theorem lemma_p_succ_dict {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    pDictFin (t + 1) n =
      sSup {x : ℝ | ∃ V : {W : Finset (Fin n → Bool) // W ∈ dictFamily n} →
          Finset (Fin t → Fin n → Bool),
        (∀ x₁ : Fin t → Fin n → Bool, ∃! W, x₁ ∈ V W) ∧
        x = (∑ x₂ : Fin n → Bool, sSup {r : ℝ |
          ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (dictFamily n) t,
            r = unifProb (W₁ ∩
              (Finset.univ.filter fun W : {W : Finset (Fin n → Bool) // W ∈ dictFamily n} ↦
                x₂ ∈ W.1).biUnion V)}) /
          (Fintype.card (Fin n → Bool) : ℝ)} := by
  rw [pDictFin_def]; exact lemma_p_succ (dictFamily_nonempty hn) ht

/-- Specialization of `lemma_p_succ` to `pIntersectingFin (t + 1) n`. -/
theorem lemma_p_succ_intersecting {t n : ℕ} (ht : 1 ≤ t) :
    pIntersectingFin (t + 1) n =
      sSup {x : ℝ | ∃ V : {W : Finset (Fin n → Bool) // W ∈ intersectingFamily n} →
          Finset (Fin t → Fin n → Bool),
        (∀ x₁ : Fin t → Fin n → Bool, ∃! W, x₁ ∈ V W) ∧
        x = (∑ x₂ : Fin n → Bool, sSup {r : ℝ |
          ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
            r = unifProb (W₁ ∩
              (Finset.univ.filter fun W :
                  {W : Finset (Fin n → Bool) // W ∈ intersectingFamily n} ↦
                x₂ ∈ W.1).biUnion V)}) /
          (Fintype.card (Fin n → Bool) : ℝ)} := by
  rw [pIntersectingFin_def]; exact lemma_p_succ (intersectingFamily_nonempty n) ht

end PartitionLemma

section HarrisAndTwoPlayers

private theorem unifProb_sdiff_univ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (S : Finset Ω) : unifProb (Finset.univ \ S) = 1 - unifProb S := by
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  rw [unifProb_def, unifProb_def, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Nat.cast_sub (Finset.card_le_univ S), sub_div, div_self hpos.ne']

/-- **Harris's inequality (FKG)** for upper sets in `{0, 1}^n`:
`unifProb A * unifProb B ≤ unifProb (A ∩ B)`. -/
theorem fkg_cube_upperSet {n : ℕ} {A B : Finset (Fin n → Bool)}
    (hA : IsUpperSet (A : Set (Fin n → Bool)))
    (hB : IsUpperSet (B : Set (Fin n → Bool))) :
    unifProb A * unifProb B ≤ unifProb (A ∩ B) := by
  classical
  let μ : (Fin n → Bool) → ℝ := fun _ ↦ 1
  let f : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  let g : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ B then 1 else 0
  have hmono : ∀ (S : Finset (Fin n → Bool)), IsUpperSet (S : Set (Fin n → Bool)) →
      Monotone (fun x ↦ if x ∈ S then (1 : ℝ) else 0) := fun S hS x y hxy ↦ by
    by_cases hx : x ∈ S
    · simp [hx, Finset.mem_coe.mp (hS hxy (Finset.mem_coe.mpr hx))]
    · simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
  have hfkg := fkg (μ := μ) (f := f) (g := g) (fun _ ↦ by norm_num)
    (fun x ↦ by dsimp [f]; split_ifs <;> norm_num)
    (fun x ↦ by dsimp [g]; split_ifs <;> norm_num)
    (hmono A hA) (hmono B hB) (fun _ _ ↦ by norm_num)
  have hsum_fg : (∑ x : Fin n → Bool, μ x * (f x * g x)) = ((A ∩ B).card : ℝ) := by
    have hmul : ∀ x : Fin n → Bool, μ x * (f x * g x) = if x ∈ A ∩ B then 1 else 0 := fun x ↦ by
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [μ, f, g, hxA, hxB]
    simp_rw [hmul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_f : (∑ x : Fin n → Bool, μ x * f x) = (A.card : ℝ) := by simp [μ, f]
  have hsum_g : (∑ x : Fin n → Bool, μ x * g x) = (B.card : ℝ) := by simp [μ, g]
  have hsum_μ : (∑ x : Fin n → Bool, μ x) = (Fintype.card (Fin n → Bool) : ℝ) := by simp [μ]
  rw [hsum_f, hsum_g, hsum_μ, hsum_fg] at hfkg
  have hNpos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) ^ 2 := by positivity
  rw [unifProb_def, unifProb_def, unifProb_def, div_mul_div_comm, ← sq,
    div_le_div_iff₀ hNpos (by positivity)]
  nlinarith

/-- **Harris's inequality (FKG)** for lower sets in `{0, 1}^n`:
`unifProb A * unifProb B ≤ unifProb (A ∩ B)`. -/
theorem fkg_cube_lowerSet {n : ℕ} {A B : Finset (Fin n → Bool)}
    (hA : IsLowerSet (A : Set (Fin n → Bool)))
    (hB : IsLowerSet (B : Set (Fin n → Bool))) :
    unifProb A * unifProb B ≤ unifProb (A ∩ B) := by
  have hAc : IsUpperSet ((Finset.univ \ A : Finset _) : Set (Fin n → Bool)) := by
    simpa [Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff] using hA.compl
  have hBc : IsUpperSet ((Finset.univ \ B : Finset _) : Set (Fin n → Bool)) := by
    simpa [Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff] using hB.compl
  have hfkg := fkg_cube_upperSet hAc hBc
  have hinter : (Finset.univ \ A) ∩ (Finset.univ \ B) = Finset.univ \ (A ∪ B) := by
    ext x; simp [not_or]
  have hunion : unifProb (A ∪ B) + unifProb (A ∩ B) = unifProb A + unifProb B := by
    rw [unifProb_def, unifProb_def, unifProb_def, unifProb_def, ← add_div, ← add_div]
    congr 1; exact_mod_cast Finset.card_union_add_card_inter A B
  rw [hinter, unifProb_sdiff_univ, unifProb_sdiff_univ, unifProb_sdiff_univ] at hfkg
  nlinarith

/-- Every balanced monotone family on `{0, 1}^n` has uniform probability `1 / 2`. -/
theorem unifProb_eq_half_of_isBalancedMonotoneCube {n : ℕ} {W : Finset (Fin n → Bool)}
    (hW : IsBalancedMonotoneCube W) : unifProb W = 1 / 2 := by
  rw [isBalancedMonotoneCube_def] at hW
  rw [unifProb_def, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcast : (2 : ℝ) * (W.card : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hW.1
  have hpow : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  rw [div_eq_iff hpow.ne']; linarith

/-- Two-player folklore bound (`main.tex:252`): `pIntersectingFin 2 n ≤ 3 / 8` for all `n`. -/
theorem pIntersectingFin_two_le_three_eighths (n : ℕ) : pIntersectingFin 2 n ≤ 3 / 8 := by
  rcases n with _ | m
  · rw [pIntersectingFin_zero_right (by omega)]; norm_num
  have hn : 1 ≤ m + 1 := Nat.succ_pos m
  obtain ⟨S, hS, hEq⟩ :=
    exists_winningSet_unifProb_eq_gameProb (intersectingFamily_nonempty (m + 1)) 2
  obtain ⟨s, rfl⟩ := mem_winningSetFamily_succ_iff.mp hS
  rw [pIntersectingFin_def, ← hEq]
  let complCube : (Fin 1 → Fin (m + 1) → Bool) ≃ (Fin 1 → Fin (m + 1) → Bool) :=
    { toFun := fun x₁ _ i ↦ !(x₁ 0 i), invFun := fun x₁ _ i ↦ !(x₁ 0 i)
      left_inv := fun x₁ ↦ by funext j i; rw [Fin.eq_zero j]; simp
      right_inv := fun x₁ ↦ by funext j i; rw [Fin.eq_zero j]; simp }
  let M : (Fin 1 → Fin (m + 1) → Bool) → Finset (Fin (m + 1) → Bool) := fun x₁ ↦
    (exists_maximal_intersecting_superset hn (mem_intersectingFamily_iff.mp (s.2 x₁).2)).choose
  have hM_spec : ∀ x₁, (s.2 x₁).1 ⊆ M x₁ ∧ IsBalancedMonotoneCube (M x₁) := fun x₁ ↦
    let h := (exists_maximal_intersecting_superset hn
      (mem_intersectingFamily_iff.mp (s.2 x₁).2)).choose_spec
    ⟨h.1, h.2.2.2⟩
  let fiber : (Fin 1 → Fin (m + 1) → Bool) → Finset (Fin (m + 1) → Bool) := fun x₁ ↦
    Finset.univ.filter fun x₂ ↦ Fin.snoc x₁ x₂ ∈ s.winningSet
  have hpair_bound : ∀ x₁ : Fin 1 → Fin (m + 1) → Bool,
      unifProb (fiber x₁) + unifProb (fiber (complCube x₁)) ≤ 3 / 4 := by
    intro x₁
    have hdisj : Disjoint (fiber x₁) (fiber (complCube x₁)) :=
      Finset.disjoint_left.mpr fun x₂ hx1 hx2 ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          IndStrategy.mem_winningSet_succ_iff, Fin.init_snoc, Fin.snoc_last] at hx1 hx2
        obtain ⟨i, hi1, hi2⟩ := (isIntersectingCube_def _).mp
          (mem_intersectingFamily_iff.mp (s.1 x₂).2) _ (by simpa using hx1.1)
          _ (by simpa using hx2.1)
        simp only [complCube, Equiv.coe_fn_mk] at hi2; rw [hi1] at hi2; simp at hi2
    let A : Finset (Fin (m + 1) → Bool) := Finset.univ \ M x₁
    let B : Finset (Fin (m + 1) → Bool) := Finset.univ \ M (complCube x₁)
    have hA_lower : IsLowerSet (A : Set (Fin (m + 1) → Bool)) := by
      simpa [A, Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff] using
        (isBalancedMonotoneCube_iff_isUpperSet.mp (hM_spec x₁).2).2.compl
    have hB_lower : IsLowerSet (B : Set (Fin (m + 1) → Bool)) := by
      simpa [B, Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff] using
        (isBalancedMonotoneCube_iff_isUpperSet.mp (hM_spec (complCube x₁)).2).2.compl
    have hA_prob : unifProb A = 1 / 2 := by
      rw [unifProb_sdiff_univ, unifProb_eq_half_of_isBalancedMonotoneCube (hM_spec x₁).2]; norm_num
    have hB_prob : unifProb B = 1 / 2 := by
      rw [unifProb_sdiff_univ,
        unifProb_eq_half_of_isBalancedMonotoneCube (hM_spec (complCube x₁)).2]; norm_num
    have hfkg : 1 / 4 ≤ unifProb (A ∩ B) := by
      have := fkg_cube_lowerSet hA_lower hB_lower; rw [hA_prob, hB_prob] at this; linarith
    have hsub_union : fiber x₁ ∪ fiber (complCube x₁) ⊆ Finset.univ \ (A ∩ B) := by
      intro x₂ hx₂
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hinter ↦ ?_⟩
      rw [Finset.mem_inter] at hinter
      rcases Finset.mem_union.mp hx₂ with hx1 | hx2
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          IndStrategy.mem_winningSet_succ_iff, Fin.init_snoc, Fin.snoc_last] at hx1
        exact (Finset.mem_sdiff.mp hinter.1).2 ((hM_spec x₁).1 hx1.2)
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          IndStrategy.mem_winningSet_succ_iff, Fin.init_snoc, Fin.snoc_last] at hx2
        exact (Finset.mem_sdiff.mp hinter.2).2 ((hM_spec (complCube x₁)).1 hx2.2)
    have hcard_le :
        (fiber x₁).card + (fiber (complCube x₁)).card ≤ (Finset.univ \ (A ∩ B)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub_union
    have hunif_le : unifProb (fiber x₁) + unifProb (fiber (complCube x₁)) ≤
        unifProb (Finset.univ \ (A ∩ B)) := by
      rw [unifProb_def, unifProb_def, ← add_div, unifProb_def]; gcongr; exact_mod_cast hcard_le
    rw [unifProb_sdiff_univ] at hunif_le; linarith
  let e : (Fin 2 → Fin (m + 1) → Bool) ≃
      (Fin 1 → Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
    { toFun := fun z ↦ (Fin.init z, z (Fin.last 1)), invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self
      right_inv := fun _ ↦ by
        refine Prod.ext ?_ ?_ <;> dsimp only
        · exact Fin.init_snoc _ _
        · exact Fin.snoc_last _ _ }
  have hmap : s.winningSet.map e.toEmbedding =
      Finset.univ.biUnion fun x₁ : Fin 1 → Fin (m + 1) → Bool ↦ ({x₁} ×ˢ fiber x₁) := by
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_product, Finset.mem_singleton, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨z, hz, heq⟩
      have h1 : Fin.init z = x₁ := congrArg Prod.fst heq
      have h2 : z (Fin.last 1) = x₂ := congrArg Prod.snd heq
      refine ⟨x₁, rfl, ?_⟩
      rw [← h1, ← h2, Fin.snoc_init_self]; exact hz
    · rintro ⟨a, rfl, h⟩
      exact ⟨e.symm (x₁, x₂), h, e.apply_symm_apply (x₁, x₂)⟩
  have hdisj_prod : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin 1 → Fin (m + 1) → Bool)) : Set _)
      fun x₁ ↦ ({x₁} ×ˢ fiber x₁) := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun p ha hb ↦ by
      simp only [Finset.mem_product, Finset.mem_singleton] at ha hb
      exact hab (ha.1.symm.trans hb.1)
  have hcard_s : s.winningSet.card = ∑ x₁ : Fin 1 → Fin (m + 1) → Bool, (fiber x₁).card := by
    rw [← Finset.card_map e.toEmbedding, hmap, Finset.card_biUnion hdisj_prod]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hcard_dom : Fintype.card (Fin 2 → Fin (m + 1) → Bool) =
      Fintype.card (Fin 1 → Fin (m + 1) → Bool) * Fintype.card (Fin (m + 1) → Bool) := by
    simpa using Fintype.card_congr e
  have hmul : (Fintype.card (Fin 1 → Fin (m + 1) → Bool) : ℝ) *
      (Fintype.card (Fin (m + 1) → Bool) : ℝ) =
      (Fintype.card (Fin (m + 1) → Bool) : ℝ) *
        (Fintype.card (Fin 1 → Fin (m + 1) → Bool) : ℝ) := mul_comm _ _
  have hunif_s : unifProb s.winningSet =
      (∑ x₁ : Fin 1 → Fin (m + 1) → Bool, unifProb (fiber x₁)) /
        (Fintype.card (Fin 1 → Fin (m + 1) → Bool) : ℝ) := by
    rw [unifProb_def, hcard_s, hcard_dom, Nat.cast_sum, Nat.cast_mul, hmul, Finset.sum_div]
    simp_rw [unifProb_def, Finset.sum_div, div_div]
  have hsum_compl : ∑ x₁ : Fin 1 → Fin (m + 1) → Bool, unifProb (fiber (complCube x₁)) =
      ∑ x₁ : Fin 1 → Fin (m + 1) → Bool, unifProb (fiber x₁) :=
    Equiv.sum_comp complCube (fun x₁ ↦ unifProb (fiber x₁))
  have hsum_le : 2 * (∑ x₁ : Fin 1 → Fin (m + 1) → Bool, unifProb (fiber x₁)) ≤
      (Fintype.card (Fin 1 → Fin (m + 1) → Bool) : ℝ) * (3 / 4) :=
    calc
      2 * (∑ x₁, unifProb (fiber x₁))
          = ∑ x₁, unifProb (fiber x₁) + ∑ x₁, unifProb (fiber (complCube x₁)) := by
            rw [hsum_compl, two_mul]
      _ = ∑ x₁, (unifProb (fiber x₁) + unifProb (fiber (complCube x₁))) :=
            Finset.sum_add_distrib.symm
      _ ≤ ∑ _x₁ : Fin 1 → Fin (m + 1) → Bool, (3 / 4 : ℝ) :=
            Finset.sum_le_sum fun x₁ _ ↦ hpair_bound x₁
      _ = (Fintype.card (Fin 1 → Fin (m + 1) → Bool) : ℝ) * (3 / 4) := by simp
  have hpos1 : (0 : ℝ) < (Fintype.card (Fin 1 → Fin (m + 1) → Bool) : ℝ) := by positivity
  rw [hunif_s, div_le_iff₀ hpos1]; linarith

/-- Two-player asymptotic upper bound (`main.tex:252`): `pIntersecting 2 ≤ 3 / 8`. -/
theorem pIntersecting_two_le_three_eighths : pIntersecting 2 ≤ 3 / 8 := by
  rw [pIntersecting_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
    hn ▸ pIntersectingFin_two_le_three_eighths n

end HarrisAndTwoPlayers

section InducedDistAndInequalityOne

/-- The finset of all maximal intersecting families on `{0, 1}^n` (`∅` for `n = 0`). -/
def maxIntersectingFamily (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  if 1 ≤ n then
    (intersectingFamily n).filter fun W ↦ ∀ T ∈ intersectingFamily n, W ⊆ T → W = T
  else ∅

/-- Definitional expansion of `maxIntersectingFamily`. -/
theorem maxIntersectingFamily_def (n : ℕ) :
    maxIntersectingFamily n =
      if 1 ≤ n then
        (intersectingFamily n).filter fun W ↦ ∀ T ∈ intersectingFamily n, W ⊆ T → W = T
      else ∅ := by rfl

/-- `maxIntersectingFamily 0` is empty. -/
@[simp]
theorem maxIntersectingFamily_zero : maxIntersectingFamily 0 = ∅ := by
  simp [maxIntersectingFamily_def]

/-- Membership characterization for `maxIntersectingFamily`. -/
@[simp]
theorem mem_maxIntersectingFamily_iff {n : ℕ} {W : Finset (Fin n → Bool)} :
    W ∈ maxIntersectingFamily n ↔ 1 ≤ n ∧ IsIntersectingCube W ∧
      ∀ T : Finset (Fin n → Bool), IsIntersectingCube T → W ⊆ T → W = T := by
  rw [maxIntersectingFamily_def]
  split_ifs with hn
  · simp only [Finset.mem_filter, mem_intersectingFamily_iff, hn, true_and]
  · simp only [Finset.notMem_empty, hn, false_and]

/-- Every maximal intersecting family is an intersecting family. -/
theorem maxIntersectingFamily_subset_intersectingFamily (n : ℕ) :
    maxIntersectingFamily n ⊆ intersectingFamily n := fun _ hW ↦
  mem_intersectingFamily_iff.mpr (mem_maxIntersectingFamily_iff.mp hW).2.1

/-- `maxIntersectingFamily n` is nonempty when `1 ≤ n`. -/
theorem maxIntersectingFamily_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (maxIntersectingFamily n).Nonempty := by
  obtain ⟨M, _, hM, hmax, _⟩ :=
    exists_maximal_intersecting_superset hn (isIntersectingCube_dictSet ⟨0, hn⟩)
  exact ⟨M, mem_maxIntersectingFamily_iff.mpr ⟨hn, hM, hmax⟩⟩

/-- Every maximal intersecting family is balanced monotone. -/
theorem isBalancedMonotoneCube_of_mem_maxIntersectingFamily {n : ℕ}
    {W : Finset (Fin n → Bool)} (hW : W ∈ maxIntersectingFamily n) :
    IsBalancedMonotoneCube W := by
  obtain ⟨hn, hM, hmax⟩ := mem_maxIntersectingFamily_iff.mp hW
  exact isBalancedMonotoneCube_of_maximal_intersecting hn hM hmax

/-- Every maximal intersecting family belongs to `balancedMonotoneFamily n`. -/
theorem maxIntersectingFamily_subset_balancedMonotoneFamily (n : ℕ) :
    maxIntersectingFamily n ⊆ balancedMonotoneFamily n := fun _ hW ↦
  mem_balancedMonotoneFamily_iff.mpr (isBalancedMonotoneCube_of_mem_maxIntersectingFamily hW)

/-- Every maximal intersecting family has uniform probability `1 / 2`. -/
theorem unifProb_eq_half_of_mem_maxIntersectingFamily {n : ℕ} {W : Finset (Fin n → Bool)}
    (hW : W ∈ maxIntersectingFamily n) : unifProb W = 1 / 2 :=
  unifProb_eq_half_of_isBalancedMonotoneCube
    (isBalancedMonotoneCube_of_mem_maxIntersectingFamily hW)

/-- The all-`true` vector lies in every balanced monotone family on `{0, 1}^n`. -/
theorem all_true_mem_of_isBalancedMonotoneCube {n : ℕ} {W : Finset (Fin n → Bool)}
    (hW : IsBalancedMonotoneCube W) : (fun _ : Fin n ↦ true) ∈ W := by
  rw [isBalancedMonotoneCube_def] at hW
  have hpos : 0 < W.card := by have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact hW.2 x hx (fun _ ↦ true) fun i ↦ Bool.le_true (x i)

/-- The all-`true` vector lies in every maximal intersecting family on `{0, 1}^n`. -/
theorem all_true_mem_of_mem_maxIntersectingFamily {n : ℕ} {W : Finset (Fin n → Bool)}
    (hW : W ∈ maxIntersectingFamily n) : (fun _ : Fin n ↦ true) ∈ W :=
  all_true_mem_of_isBalancedMonotoneCube (isBalancedMonotoneCube_of_mem_maxIntersectingFamily hW)

private def inducedCubeSet {n : ℕ} (ℱ : Finset (Finset (Fin n → Bool))) (v : Fin n → Bool) :
    Finset ℱ :=
  Finset.univ.filter fun W : ℱ ↦ v ∈ W.1

private theorem monotone_inducedCubeSet {n : ℕ} (ℱ : Finset (Finset (Fin n → Bool)))
    (hℱ : ∀ W ∈ ℱ, IsBalancedMonotoneCube W) : Monotone (inducedCubeSet ℱ) := by
  intro v₁ v₂ hle W hW
  simp only [inducedCubeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
  exact ((isBalancedMonotoneCube_def _).mp (hℱ W.1 W.2)).2 v₁ hW v₂ hle

private theorem sum_filter_inducedCubeDist_eq_unifProb {n : ℕ}
    (ℱ : Finset (Finset (Fin n → Bool))) (U : Finset (Finset ℱ)) :
    (∑ R ∈ U, unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R)) =
      unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v ∈ U) := by
  simp_rw [unifProb_def, ← Finset.sum_div]; congr 1
  exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n → Bool)) U
    (inducedCubeSet ℱ)

private theorem expectation_inducedCubeDist {n : ℕ} (ℱ : Finset (Finset (Fin n → Bool)))
    (F : Finset ℱ → ℝ) :
    (∑ R : Finset ℱ,
        unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R) * F R) =
      (∑ v : Fin n → Bool, F (inducedCubeSet ℱ v)) / (Fintype.card (Fin n → Bool) : ℝ) := by
  simp_rw [unifProb_def, div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
  calc
    ∑ R : Finset ℱ,
        ((Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R).card : ℝ) * F R
        = ∑ R : Finset ℱ, ∑ v : Fin n → Bool, if inducedCubeSet ℱ v = R then F R else 0 :=
          Finset.sum_congr rfl fun R _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ v : Fin n → Bool, ∑ R : Finset ℱ,
          if inducedCubeSet ℱ v = R then F R else 0 := Finset.sum_comm
    _ = ∑ v : Fin n → Bool, F (inducedCubeSet ℱ v) :=
          Finset.sum_congr rfl fun v _ ↦ by simp

private theorem isUpperSet_corr_inducedCubeDist {n : ℕ}
    (ℱ : Finset (Finset (Fin n → Bool))) (hℱ : ∀ W ∈ ℱ, IsBalancedMonotoneCube W)
    {U₁ U₂ : Finset (Finset ℱ)}
    (hU₁ : IsUpperSet (U₁ : Set (Finset ℱ))) (hU₂ : IsUpperSet (U₂ : Set (Finset ℱ))) :
    (∑ R ∈ U₁, unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R)) *
        (∑ R ∈ U₂, unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R)) ≤
      ∑ R ∈ U₁ ∩ U₂,
        unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R) := by
  rw [sum_filter_inducedCubeDist_eq_unifProb, sum_filter_inducedCubeDist_eq_unifProb,
    sum_filter_inducedCubeDist_eq_unifProb]
  have hmono := monotone_inducedCubeSet ℱ hℱ
  have hA : ∀ (U : Finset (Finset ℱ)), IsUpperSet (U : Set (Finset ℱ)) →
      IsUpperSet ((Finset.univ.filter fun v : Fin n → Bool ↦
        inducedCubeSet ℱ v ∈ U : Finset _) : Set (Fin n → Bool)) := fun U hU _ _ hle hv ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hU (hmono hle) (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2⟩)
  have hinter : (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v ∈ U₁) ∩
      (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v ∈ U₂) =
      Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v ∈ U₁ ∩ U₂ := by ext v; simp
  rw [← hinter]
  exact fkg_cube_upperSet (hA U₁ hU₁) (hA U₂ hU₂)

private theorem pos_sum_superset_inducedCubeDist {n : ℕ}
    (ℱ : Finset (Finset (Fin n → Bool))) (hℱ : ∀ W ∈ ℱ, IsBalancedMonotoneCube W)
    (J : Finset ℱ) :
    0 < ∑ R : Finset ℱ with J ⊆ R,
      unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedCubeSet ℱ v = R) := by
  rw [sum_filter_inducedCubeDist_eq_unifProb, unifProb_def]
  have htop : (fun _ : Fin n ↦ true) ∈ Finset.univ.filter fun v : Fin n → Bool ↦
      inducedCubeSet ℱ v ∈ Finset.univ.filter (J ⊆ ·) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro W _
    simp only [inducedCubeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact all_true_mem_of_isBalancedMonotoneCube (hℱ W.1 W.2)
  have hcard : 0 < (Finset.univ.filter fun v : Fin n → Bool ↦
      inducedCubeSet ℱ v ∈ Finset.univ.filter (J ⊆ ·)).card := Finset.card_pos.mpr ⟨_, htop⟩
  have hN : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
  positivity

/-- The random subset `R_v = {W ∈ maxIntersectingFamily n | v ∈ W}` induced by `v`. -/
def inducedMaxInterSet (n : ℕ) (v : Fin n → Bool) : Finset (maxIntersectingFamily n) :=
  Finset.univ.filter fun W ↦ v ∈ W.1

/-- Definitional expansion of `inducedMaxInterSet`. -/
theorem inducedMaxInterSet_def (n : ℕ) (v : Fin n → Bool) :
    inducedMaxInterSet n v =
      Finset.univ.filter fun W : maxIntersectingFamily n ↦ v ∈ W.1 := by rfl

/-- Membership characterization for `inducedMaxInterSet`. -/
@[simp]
theorem mem_inducedMaxInterSet_iff {n : ℕ} {v : Fin n → Bool} {W : maxIntersectingFamily n} :
    W ∈ inducedMaxInterSet n v ↔ v ∈ W.1 := by
  rw [inducedMaxInterSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- `inducedMaxInterSet n` is monotone in `v`. -/
theorem monotone_inducedMaxInterSet (n : ℕ) : Monotone (inducedMaxInterSet n) :=
  monotone_inducedCubeSet (maxIntersectingFamily n)
    fun _ hW ↦ isBalancedMonotoneCube_of_mem_maxIntersectingFamily hW

/-- At the all-`true` vector, `inducedMaxInterSet n` equals `Finset.univ`. -/
theorem inducedMaxInterSet_all_true (n : ℕ) :
    inducedMaxInterSet n (fun _ ↦ true) = Finset.univ := by
  ext W; simp [all_true_mem_of_mem_maxIntersectingFamily W.2]

/-- The distribution `InducedMaxInterDist n` on `Finset (maxIntersectingFamily n)`
(`main.tex:372–380`). -/
noncomputable def InducedMaxInterDist (n : ℕ) (R : Finset (maxIntersectingFamily n)) : ℝ :=
  unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedMaxInterSet n v = R)

/-- Definitional expansion of `InducedMaxInterDist`. -/
theorem inducedMaxInterDist_def (n : ℕ) (R : Finset (maxIntersectingFamily n)) :
    InducedMaxInterDist n R =
      unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedMaxInterSet n v = R) := by rfl

/-- `InducedMaxInterDist n` takes nonnegative values. -/
theorem inducedMaxInterDist_nonneg (n : ℕ) (R : Finset (maxIntersectingFamily n)) :
    0 ≤ InducedMaxInterDist n R := unifProb_nonneg _

/-- Event probability under `InducedMaxInterDist n` equals uniform cube probability. -/
theorem sum_filter_inducedMaxInterDist_eq_unifProb (n : ℕ)
    (U : Finset (Finset (maxIntersectingFamily n))) :
    (∑ R ∈ U, InducedMaxInterDist n R) =
      unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedMaxInterSet n v ∈ U) := by
  simp_rw [inducedMaxInterDist_def]
  exact sum_filter_inducedCubeDist_eq_unifProb (maxIntersectingFamily n) U

/-- `InducedMaxInterDist n` sums to `1`. -/
theorem sum_inducedMaxInterDist_eq_one (n : ℕ) :
    ∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R = 1 := by
  rw [sum_filter_inducedMaxInterDist_eq_unifProb]; simp

/-- Expectation identity for `InducedMaxInterDist n`. -/
theorem expectation_inducedMaxInterDist (n : ℕ)
    (F : Finset (maxIntersectingFamily n) → ℝ) :
    (∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R * F R) =
      (∑ v : Fin n → Bool, F (inducedMaxInterSet n v)) /
        (Fintype.card (Fin n → Bool) : ℝ) := by
  simp_rw [inducedMaxInterDist_def]
  exact expectation_inducedCubeDist (maxIntersectingFamily n) F

/-- Each maximal intersecting family `W₀` has marginal `1 / 2` under `InducedMaxInterDist n`. -/
theorem marginal_inducedMaxInterDist {n : ℕ} (W₀ : maxIntersectingFamily n) :
    ∑ R : Finset (maxIntersectingFamily n) with W₀ ∈ R, InducedMaxInterDist n R = 1 / 2 := by
  rw [sum_filter_inducedMaxInterDist_eq_unifProb]
  have hfilt : (Finset.univ.filter fun v : Fin n → Bool ↦
      inducedMaxInterSet n v ∈ Finset.univ.filter (W₀ ∈ ·)) = W₀.1 := by ext v; simp
  rw [hfilt]; exact unifProb_eq_half_of_mem_maxIntersectingFamily W₀.2

/-- Every finite intersection event `J ⊆ R_v` has positive probability under
`InducedMaxInterDist n`. -/
theorem pos_sum_superset_inducedMaxInterDist {n : ℕ} (J : Finset (maxIntersectingFamily n)) :
    0 < ∑ R : Finset (maxIntersectingFamily n) with J ⊆ R, InducedMaxInterDist n R := by
  simp_rw [inducedMaxInterDist_def]
  exact pos_sum_superset_inducedCubeDist (maxIntersectingFamily n)
    (fun _ hW ↦ isBalancedMonotoneCube_of_mem_maxIntersectingFamily hW) J

/-- Upper-set positive correlation for `InducedMaxInterDist n` via Harris's inequality. -/
theorem isUpperSet_corr_inducedMaxInterDist {n : ℕ}
    {U₁ U₂ : Finset (Finset (maxIntersectingFamily n))}
    (hU₁ : IsUpperSet (U₁ : Set (Finset (maxIntersectingFamily n))))
    (hU₂ : IsUpperSet (U₂ : Set (Finset (maxIntersectingFamily n)))) :
    (∑ R ∈ U₁, InducedMaxInterDist n R) * (∑ R ∈ U₂, InducedMaxInterDist n R) ≤
      ∑ R ∈ U₁ ∩ U₂, InducedMaxInterDist n R := by
  simp_rw [inducedMaxInterDist_def]
  exact isUpperSet_corr_inducedCubeDist (maxIntersectingFamily n)
    (fun _ hW ↦ isBalancedMonotoneCube_of_mem_maxIntersectingFamily hW) hU₁ hU₂

/-- Conditional marginal lower bound (`main.tex:379`): `1 / 2 ≤ Pr[W₀ ∈ R_v | J ⊆ R_v]`. -/
theorem half_le_cond_inducedMaxInterDist {n : ℕ} (W₀ : maxIntersectingFamily n)
    (J : Finset (maxIntersectingFamily n)) :
    1 / 2 ≤ (∑ R : Finset (maxIntersectingFamily n) with insert W₀ J ⊆ R,
      InducedMaxInterDist n R) /
      (∑ R : Finset (maxIntersectingFamily n) with J ⊆ R, InducedMaxInterDist n R) := by
  let U₁ := Finset.univ.filter fun R : Finset (maxIntersectingFamily n) ↦ W₀ ∈ R
  let U₂ := Finset.univ.filter fun R : Finset (maxIntersectingFamily n) ↦ J ⊆ R
  have hU₁ : IsUpperSet (U₁ : Set (Finset (maxIntersectingFamily n))) := fun _ _ hle hR₁ ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hle (Finset.mem_filter.mp (Finset.mem_coe.mp hR₁)).2⟩)
  have hU₂ : IsUpperSet (U₂ : Set (Finset (maxIntersectingFamily n))) := fun _ _ hle hR₂ ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hR₂)).2.trans hle⟩)
  have hcorr := isUpperSet_corr_inducedMaxInterDist hU₁ hU₂
  have hinter : U₁ ∩ U₂ =
      Finset.univ.filter fun R : Finset (maxIntersectingFamily n) ↦ insert W₀ J ⊆ R := by
    ext R; simp [U₁, U₂, Finset.insert_subset_iff]
  rw [hinter, marginal_inducedMaxInterDist W₀] at hcorr
  exact (le_div_iff₀ (pos_sum_superset_inducedMaxInterDist J)).mpr hcorr

/-- Witness-partition form of Inequality `\eqref{1}` (`main.tex:383–386`). -/
theorem exists_partition_pIntersectingFin_succ_le {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    ∃ V : maxIntersectingFamily n → Finset (Fin t → Fin n → Bool),
      (∀ x₁ : Fin t → Fin n → Bool, ∃! W, x₁ ∈ V W) ∧
      pIntersectingFin (t + 1) n ≤
        ∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R *
          sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
            r = unifProb (W₁ ∩ R.biUnion V)} := by
  rcases t with _ | k
  · omega
  obtain ⟨S, hS, hEq⟩ :=
    exists_winningSet_unifProb_eq_gameProb (intersectingFamily_nonempty n) (k + 2)
  obtain ⟨s, rfl⟩ := mem_winningSetFamily_succ_iff.mp hS
  classical
  let M : (Fin (k + 1) → Fin n → Bool) → maxIntersectingFamily n := fun x₁ ↦
    let h := exists_maximal_intersecting_superset hn (mem_intersectingFamily_iff.mp (s.2 x₁).2)
    ⟨h.choose, mem_maxIntersectingFamily_iff.mpr ⟨hn, h.choose_spec.2.1, h.choose_spec.2.2.1⟩⟩
  have hsub_M : ∀ x₁, (s.2 x₁).1 ⊆ (M x₁).1 := fun x₁ ↦
    (exists_maximal_intersecting_superset hn
      (mem_intersectingFamily_iff.mp (s.2 x₁).2)).choose_spec.1
  let V : maxIntersectingFamily n → Finset (Fin (k + 1) → Fin n → Bool) :=
    fun W ↦ Finset.univ.filter fun x₁ ↦ M x₁ = W
  have hV : ∀ x₁ : Fin (k + 1) → Fin n → Bool, ∃! W, x₁ ∈ V W := fun x₁ ↦
    ⟨M x₁, by simp [V], fun W hW ↦ (Finset.mem_filter.mp hW).2.symm⟩
  refine ⟨V, hV, ?_⟩
  rw [pIntersectingFin_def, ← hEq, unifProb_indStrategy_winningSet_succ s,
    expectation_inducedMaxInterDist]
  gcongr with x₂ _
  refine le_trans (unifProb_mono ?_)
    (le_csSup (bddAbove_inner_winning (intersectingFamily n) (k + 1) _)
      ⟨(s.1 x₂).winningSet, mem_winningSetFamily_succ_iff.mpr ⟨s.1 x₂, rfl⟩, rfl⟩)
  intro x₁ hx₁
  rw [Finset.mem_inter] at hx₁ ⊢
  refine ⟨hx₁.1, Finset.mem_biUnion.mpr ⟨M x₁, mem_inducedMaxInterSet_iff.mpr ?_, by simp [V]⟩⟩
  obtain ⟨W, hW, hVx₁⟩ := Finset.mem_biUnion.mp hx₁.2
  rw [Finset.mem_filter] at hW hVx₁
  exact hsub_M x₁ (hVx₁.2 ▸ hW.2)

/-- **Inequality `\eqref{1}` (`main.tex:383–386`)**: `InducedMaxInterDist n` partition-supremum
upper bound on `pIntersectingFin (t + 1) n`. -/
theorem pIntersectingFin_succ_le {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    pIntersectingFin (t + 1) n ≤
      sSup {x : ℝ | ∃ V : maxIntersectingFamily n → Finset (Fin t → Fin n → Bool),
        (∀ x₁ : Fin t → Fin n → Bool, ∃! W, x₁ ∈ V W) ∧
        x = ∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R *
          sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
            r = unifProb (W₁ ∩ R.biUnion V)}} := by
  obtain ⟨V, hV, hle⟩ := exists_partition_pIntersectingFin_succ_le ht hn
  refine hle.trans (le_csSup ⟨1, ?_⟩ ⟨V, hV, rfl⟩)
  rintro _ ⟨V', _, rfl⟩
  calc
    ∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R *
        sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
          r = unifProb (W₁ ∩ R.biUnion V')}
        ≤ ∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R * 1 :=
          Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left
            (csSup_le (inner_winning_nonempty (intersectingFamily_nonempty n) t _)
              fun _ ⟨_, _, h⟩ ↦ h ▸ unifProb_le_one _) (inducedMaxInterDist_nonneg n R)
    _ = 1 := by simp [sum_inducedMaxInterDist_eq_one]

/-- General `𝒟 = ⋃_r 𝒟_r` positively-correlated `1/2`-marginal formulation of
**Inequality `\eqref{1}` (`main.tex:383–386`)**. -/
theorem pIntersectingFin_succ_le_posCorr {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    pIntersectingFin (t + 1) n ≤
      sSup {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ)
          (V : Fin r → Finset (Fin t → Fin n → Bool)),
        (∀ R, 0 ≤ D R) ∧ (∑ R, D R = 1) ∧
        (∀ i : Fin r, ∑ R with i ∈ R, D R = 1 / 2) ∧
        (∀ U₁ U₂ : Finset (Finset (Fin r)),
          IsUpperSet (U₁ : Set (Finset (Fin r))) →
          IsUpperSet (U₂ : Set (Finset (Fin r))) →
          (∑ R ∈ U₁, D R) * (∑ R ∈ U₂, D R) ≤ ∑ R ∈ U₁ ∩ U₂, D R) ∧
        (∀ x₁ : Fin t → Fin n → Bool, ∃! i : Fin r, x₁ ∈ V i) ∧
        x = ∑ R : Finset (Fin r), D R *
          sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
            r' = unifProb (W₁ ∩ R.biUnion V)}} := by
  obtain ⟨V, hV, hle⟩ := exists_partition_pIntersectingFin_succ_le ht hn
  let r := Fintype.card (maxIntersectingFamily n)
  let e : Fin r ≃ maxIntersectingFamily n := (Fintype.equivFin (maxIntersectingFamily n)).symm
  let eSet : Finset (Fin r) ≃ Finset (maxIntersectingFamily n) :=
    { toFun := fun R ↦ R.map e.toEmbedding, invFun := fun R ↦ R.map e.symm.toEmbedding
      left_inv := fun R ↦ by ext i; simp, right_inv := fun R ↦ by ext W; simp }
  let D : Finset (Fin r) → ℝ := fun R ↦ InducedMaxInterDist n (eSet R)
  let V' : Fin r → Finset (Fin t → Fin n → Bool) := fun i ↦ V (e i)
  have hD_sum : ∑ R, D R = 1 := by
    simpa [D] using (Equiv.sum_comp eSet (InducedMaxInterDist n)).trans
      (sum_inducedMaxInterDist_eq_one n)
  have hD_marg : ∀ i : Fin r, ∑ R with i ∈ R, D R = 1 / 2 := fun i ↦ by
    simp_rw [Finset.sum_filter]
    have hcomp :
        (∑ R : Finset (Fin r),
          if e i ∈ eSet R then InducedMaxInterDist n (eSet R) else 0) =
        ∑ R : Finset (maxIntersectingFamily n),
          if e i ∈ R then InducedMaxInterDist n R else 0 :=
      Equiv.sum_comp eSet (fun R ↦ if e i ∈ R then InducedMaxInterDist n R else 0)
    have heq : (∑ R : Finset (Fin r), if i ∈ R then D R else 0) =
        ∑ R : Finset (Fin r), if e i ∈ eSet R then InducedMaxInterDist n (eSet R) else 0 :=
      Finset.sum_congr rfl fun R _ ↦ by simp [eSet, D]
    rw [heq, hcomp, ← Finset.sum_filter]; exact marginal_inducedMaxInterDist (e i)
  have hD_corr : ∀ U₁ U₂ : Finset (Finset (Fin r)),
      IsUpperSet (U₁ : Set (Finset (Fin r))) → IsUpperSet (U₂ : Set (Finset (Fin r))) →
      (∑ R ∈ U₁, D R) * (∑ R ∈ U₂, D R) ≤ ∑ R ∈ U₁ ∩ U₂, D R := by
    intro U₁ U₂ hU₁ hU₂
    have hmap : ∀ (U : Finset (Finset (Fin r))), IsUpperSet (U : Set (Finset (Fin r))) →
        IsUpperSet ((U.map eSet.toEmbedding : Finset _) :
          Set (Finset (maxIntersectingFamily n))) := fun U hU R₁ R₂ hleR hR₁ ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hR₁)
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨eSet.symm R₂, hU (fun i hi ↦
        Finset.mem_map.mpr ⟨e i, hleR (Finset.mem_map.mpr ⟨i, hi, rfl⟩), e.symm_apply_apply i⟩) hA,
        eSet.apply_symm_apply R₂⟩)
    have hs1 : ∑ R ∈ U₁, D R = ∑ R ∈ U₁.map eSet.toEmbedding, InducedMaxInterDist n R := by
      rw [Finset.sum_map]; rfl
    have hs2 : ∑ R ∈ U₂, D R = ∑ R ∈ U₂.map eSet.toEmbedding, InducedMaxInterDist n R := by
      rw [Finset.sum_map]; rfl
    have hs12 : ∑ R ∈ U₁ ∩ U₂, D R =
        ∑ R ∈ U₁.map eSet.toEmbedding ∩ U₂.map eSet.toEmbedding, InducedMaxInterDist n R := by
      rw [← Finset.map_inter U₁ U₂, Finset.sum_map]; rfl
    rw [hs1, hs2, hs12]
    exact isUpperSet_corr_inducedMaxInterDist (hmap U₁ hU₁) (hmap U₂ hU₂)
  have hV' : ∀ x₁ : Fin t → Fin n → Bool, ∃! i : Fin r, x₁ ∈ V' i := fun x₁ ↦
    let ⟨W, hW, huniq⟩ := hV x₁
    ⟨e.symm W, by simpa [V'] using hW, fun i hi ↦ (Equiv.eq_symm_apply e).mpr (huniq (e i) hi)⟩
  have hsum_eq :
      (∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R *
        sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
          r' = unifProb (W₁ ∩ R.biUnion V)}) =
      ∑ R : Finset (Fin r), D R *
        sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
          r' = unifProb (W₁ ∩ R.biUnion V')} := by
    refine (Equiv.sum_comp eSet (fun R ↦ InducedMaxInterDist n R *
      sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
        r' = unifProb (W₁ ∩ R.biUnion V)})).symm.trans ?_
    exact Finset.sum_congr rfl fun R _ ↦ by
      have hbi : (eSet R).biUnion V = R.biUnion V' := by
        ext x₁
        change x₁ ∈ (R.map e.toEmbedding).biUnion V ↔ x₁ ∈ R.biUnion V'
        simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding, V']
        exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨e i, ⟨i, hi, rfl⟩, h⟩⟩
      rw [hbi]
  refine hle.trans (le_csSup ⟨1, ?_⟩ ⟨r, D, V', fun R ↦ inducedMaxInterDist_nonneg n (eSet R),
    hD_sum, hD_marg, hD_corr, hV', hsum_eq⟩)
  rintro _ ⟨r', D', V'', hD'nn, hD'sum, _, _, _, rfl⟩
  calc
    ∑ R : Finset (Fin r'), D' R *
        sSup {r'' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
          r'' = unifProb (W₁ ∩ R.biUnion V'')}
        ≤ ∑ R : Finset (Fin r'), D' R * 1 := Finset.sum_le_sum fun R _ ↦
          mul_le_mul_of_nonneg_left (csSup_le
            (inner_winning_nonempty (intersectingFamily_nonempty n) t _)
            fun _ ⟨_, _, h⟩ ↦ h ▸ unifProb_le_one _) (hD'nn R)
    _ = 1 := by simp [hD'sum]

/-- The random subset `R_v = {W ∈ balancedMonotoneFamily n | v ∈ W}` induced by `v`. -/
def inducedMonotoneSet (n : ℕ) (v : Fin n → Bool) : Finset (balancedMonotoneFamily n) :=
  Finset.univ.filter fun W ↦ v ∈ W.1

/-- Definitional expansion of `inducedMonotoneSet`. -/
theorem inducedMonotoneSet_def (n : ℕ) (v : Fin n → Bool) :
    inducedMonotoneSet n v =
      Finset.univ.filter fun W : balancedMonotoneFamily n ↦ v ∈ W.1 := by rfl

/-- Membership characterization for `inducedMonotoneSet`. -/
@[simp]
theorem mem_inducedMonotoneSet_iff {n : ℕ} {v : Fin n → Bool} {W : balancedMonotoneFamily n} :
    W ∈ inducedMonotoneSet n v ↔ v ∈ W.1 := by
  rw [inducedMonotoneSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Distribution `InducedMonotoneDist n` on `Finset (balancedMonotoneFamily n)`
(`main.tex:392`). -/
noncomputable def InducedMonotoneDist (n : ℕ) (R : Finset (balancedMonotoneFamily n)) : ℝ :=
  unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedMonotoneSet n v = R)

/-- Definitional expansion of `InducedMonotoneDist`. -/
theorem inducedMonotoneDist_def (n : ℕ) (R : Finset (balancedMonotoneFamily n)) :
    InducedMonotoneDist n R =
      unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedMonotoneSet n v = R) := by rfl

/-- `InducedMonotoneDist n` takes nonnegative values. -/
theorem inducedMonotoneDist_nonneg (n : ℕ) (R : Finset (balancedMonotoneFamily n)) :
    0 ≤ InducedMonotoneDist n R := unifProb_nonneg _

/-- Event probability under `InducedMonotoneDist n` equals uniform cube probability. -/
theorem sum_filter_inducedMonotoneDist_eq_unifProb (n : ℕ)
    (U : Finset (Finset (balancedMonotoneFamily n))) :
    (∑ R ∈ U, InducedMonotoneDist n R) =
      unifProb (Finset.univ.filter fun v : Fin n → Bool ↦ inducedMonotoneSet n v ∈ U) := by
  simp_rw [inducedMonotoneDist_def]
  exact sum_filter_inducedCubeDist_eq_unifProb (balancedMonotoneFamily n) U

/-- `InducedMonotoneDist n` sums to `1`. -/
theorem sum_inducedMonotoneDist_eq_one (n : ℕ) :
    ∑ R : Finset (balancedMonotoneFamily n), InducedMonotoneDist n R = 1 := by
  rw [sum_filter_inducedMonotoneDist_eq_unifProb]; simp

/-- Expectation identity for `InducedMonotoneDist n`. -/
theorem expectation_inducedMonotoneDist (n : ℕ)
    (F : Finset (balancedMonotoneFamily n) → ℝ) :
    (∑ R : Finset (balancedMonotoneFamily n), InducedMonotoneDist n R * F R) =
      (∑ v : Fin n → Bool, F (inducedMonotoneSet n v)) /
        (Fintype.card (Fin n → Bool) : ℝ) := by
  simp_rw [inducedMonotoneDist_def]
  exact expectation_inducedCubeDist (balancedMonotoneFamily n) F

/-- Each balanced monotone family `W₀` has marginal `1 / 2` under `InducedMonotoneDist n`. -/
theorem marginal_inducedMonotoneDist {n : ℕ} (W₀ : balancedMonotoneFamily n) :
    ∑ R : Finset (balancedMonotoneFamily n) with W₀ ∈ R, InducedMonotoneDist n R = 1 / 2 := by
  rw [sum_filter_inducedMonotoneDist_eq_unifProb]
  have hfilt : (Finset.univ.filter fun v : Fin n → Bool ↦
      inducedMonotoneSet n v ∈ Finset.univ.filter (W₀ ∈ ·)) = W₀.1 := by ext v; simp
  rw [hfilt]
  exact unifProb_eq_half_of_isBalancedMonotoneCube (mem_balancedMonotoneFamily_iff.mp W₀.2)

/-- Upper-set positive correlation for `InducedMonotoneDist n` via Harris's inequality. -/
theorem isUpperSet_corr_inducedMonotoneDist {n : ℕ}
    {U₁ U₂ : Finset (Finset (balancedMonotoneFamily n))}
    (hU₁ : IsUpperSet (U₁ : Set (Finset (balancedMonotoneFamily n))))
    (hU₂ : IsUpperSet (U₂ : Set (Finset (balancedMonotoneFamily n)))) :
    (∑ R ∈ U₁, InducedMonotoneDist n R) * (∑ R ∈ U₂, InducedMonotoneDist n R) ≤
      ∑ R ∈ U₁ ∩ U₂, InducedMonotoneDist n R := by
  simp_rw [inducedMonotoneDist_def]
  exact isUpperSet_corr_inducedCubeDist (balancedMonotoneFamily n)
    (fun _ hW ↦ mem_balancedMonotoneFamily_iff.mp hW) hU₁ hU₂

/-- Analogous partition-expectation bound for `pMonotoneFin (t + 1) n` (`main.tex:392`). -/
theorem pMonotoneFin_succ_le {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    pMonotoneFin (t + 1) n ≤
      sSup {x : ℝ | ∃ V : balancedMonotoneFamily n → Finset (Fin t → Fin n → Bool),
        (∀ x₁ : Fin t → Fin n → Bool, ∃! W, x₁ ∈ V W) ∧
        x = ∑ R : Finset (balancedMonotoneFamily n), InducedMonotoneDist n R *
          sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (balancedMonotoneFamily n) t,
            r = unifProb (W₁ ∩ R.biUnion V)}} := by
  rcases t with _ | k
  · omega
  obtain ⟨S, hS, hEq⟩ :=
    exists_winningSet_unifProb_eq_gameProb (balancedMonotoneFamily_nonempty hn) (k + 2)
  obtain ⟨s, rfl⟩ := mem_winningSetFamily_succ_iff.mp hS
  let V : balancedMonotoneFamily n → Finset (Fin (k + 1) → Fin n → Bool) :=
    fun W ↦ Finset.univ.filter fun x₁ ↦ s.2 x₁ = W
  have hV : ∀ x₁ : Fin (k + 1) → Fin n → Bool, ∃! W, x₁ ∈ V W := fun x₁ ↦
    ⟨s.2 x₁, by simp [V], fun W hW ↦ (Finset.mem_filter.mp hW).2.symm⟩
  have hle : pMonotoneFin (k + 2) n ≤
      ∑ R : Finset (balancedMonotoneFamily n), InducedMonotoneDist n R *
        sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (balancedMonotoneFamily n) (k + 1),
          r = unifProb (W₁ ∩ R.biUnion V)} := by
    rw [pMonotoneFin_def, ← hEq, unifProb_indStrategy_winningSet_succ s,
      expectation_inducedMonotoneDist]
    gcongr with x₂ _
    exact le_csSup (bddAbove_inner_winning (balancedMonotoneFamily n) (k + 1) _)
      ⟨(s.1 x₂).winningSet, mem_winningSetFamily_succ_iff.mpr ⟨s.1 x₂, rfl⟩, rfl⟩
  refine hle.trans (le_csSup ⟨1, ?_⟩ ⟨V, hV, rfl⟩)
  rintro _ ⟨V', _, rfl⟩
  calc
    ∑ R : Finset (balancedMonotoneFamily n), InducedMonotoneDist n R *
        sSup {r : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (balancedMonotoneFamily n) (k + 1),
          r = unifProb (W₁ ∩ R.biUnion V')}
        ≤ ∑ R : Finset (balancedMonotoneFamily n), InducedMonotoneDist n R * 1 :=
          Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left
            (csSup_le (inner_winning_nonempty (balancedMonotoneFamily_nonempty hn) (k + 1) _)
              fun _ ⟨_, _, h⟩ ↦ h ▸ unifProb_le_one _) (inducedMonotoneDist_nonneg n R)
    _ = 1 := by simp [sum_inducedMonotoneDist_eq_one]

end InducedDistAndInequalityOne

end Papers.arxiv_2208_06858
