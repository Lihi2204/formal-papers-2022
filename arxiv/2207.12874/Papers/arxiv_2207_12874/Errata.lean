module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.PairStructures

/-!
# Statement Discrepancies and Concrete Counterexamples

This module documents and proves genuine counterexamples on canonical carriers for three
compiled-source statement discrepancies in Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`), under standard Lean axioms:

1. **Unbalanced small-part regime in `\ref{main-theorem}` and Section 2 Observation 2**
   (`main.tex` lines 189–191 and 215–220): for `C = 2` and `V₂ = Fin 3`, one has
   `2 * log₂ 3 > 3`, so the empty bipartite graph `⊥ : SimpleGraph (Fin N ⊕ Fin 3)` satisfies
   `IsBipartiteRamsey ⊥ 2` for every `N : ℕ` while `inducedEdgeSizes ⊥ = {0}`. Consequently, for
   every `α > 0` there exists `N : ℕ` with `1 ≤ α * |Fin N| * |Fin 3|` yet
   `1 ∉ inducedEdgeSizes ⊥` (`erratum_main_theorem_counterexample`), and `|Fin N|` is not bounded
   by any function or power of `|Fin 3| = 3` (`erratum_observation_two_counterexample`), showing
   the necessity of lower-part size thresholds.
2. **Literal `(δ, ε)`-bipartite-richness threshold `ε * |V_{3-i}|` vs `ε * |W|`**
   (`main.tex` lines 276–278 vs `\ref{rich-lemma}` and `\ref{rich-properties}`): the literal
   printed definition compares `|N(v) ∩ W|` against `ε * |V_{3-i}|` rather than `ε * |W|`.
   Whenever `2 ≤ |V₂|`, `δ ≤ 1`, and `⌈δ * |V₁|⌉₊ ≤ ε * |V₂|`, no graph on `V₁ ⊕ V₂` satisfies
   `IsLiteralBipartiteRich G δ ε` (`not_isLiteralBipartiteRich_of_ceil_le`), illustrated
   concretely on `Fin 2 ⊕ Fin 32` with `δ = 1 / 2` and `ε = 1 / 10`
   (`erratum_literal_richness_counterexample`).
3. **Sign in pair-matching vertex replacement** (`main.tex` lines 449–455 and 620–630, in the
   proof of `\ref{lem-interval-of-sizes}`): for an ordered pair `(x, y)` in a pair-matching `P`,
   `x ∈ P.head` and `y ∉ P.head`, while `bipDegDiff G W x y = d_G^W(x) - d_G^W(y)`. Removing `x`
   and inserting `y` therefore changes `bipartiteEdgeCount G U₁ W` by `- bipDegDiff G W x y`
   rather than `+ bipDegDiff G W x y` (`bipartiteEdgeCount_pairMatching_replace`,
   `bipartiteEdgeCount_pairMatching_head_replace`), witnessed concretely on `Fin 2 ⊕ Fin 2`
   (`erratum_pairMatching_replace_sign`) and with degree difference `2` on `Fin 2 ⊕ Fin 4`
   (`erratum_pairMatching_replace_sign_degDiff_two`).
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Unbalanced Small-Part Counterexamples (`Fin N ⊕ Fin 3`, `G = ⊥`, `C = 2`) -/

section SmallPartCounterexample

/-- The induced edge-size set of the empty graph `⊥` on `V₁ ⊕ V₂` is `{0}`. -/
theorem inducedEdgeSizes_bot {V₁ V₂ : Type*} :
    inducedEdgeSizes (⊥ : SimpleGraph (V₁ ⊕ V₂)) = {0} := by
  ext m
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ zero_mem_inducedEdgeSizes ⊥⟩
  rcases (inducedEdgeSizes_def ⊥ m).mp hm with ⟨U, rfl⟩
  have hemp : ((⊥ : SimpleGraph (V₁ ⊕ V₂)).induce (U : Set (V₁ ⊕ V₂))).edgeSet = ∅ := by
    ext e
    refine Sym2.ind (fun a b ↦ ?_) e
    simp
  rw [hemp, Set.ncard_empty]

private lemma three_lt_two_mul_logb_two_three :
    (3 : ℝ) < 2 * Real.logb 2 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlt
  push_cast at hlt
  rw [Real.logb, ← mul_div_assoc, lt_div_iff₀ hlog2]
  linarith

/-- For every `N : ℕ`, the empty graph `⊥` on `Fin N ⊕ Fin 3` satisfies `IsBipartiteRamsey ⊥ 2`,
because `2 * log₂ 3 > 3` forces every admissible right-part threshold `t₂` to exceed `|Fin 3|`. -/
theorem bot_fin_three_isBipartiteRamsey (N : ℕ) :
    IsBipartiteRamsey (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) 2 := by
  rw [isBipartiteRamsey_iff]
  intro t₁ t₂ _ _ _ ht₂
  rw [Fintype.card_fin] at ht₂
  have ht₂_gt : (3 : ℝ) < (t₂ : ℝ) :=
    three_lt_two_mul_logb_two_three.trans_le ht₂
  have ht₂_nat : 3 < t₂ := by exact_mod_cast ht₂_gt
  rw [isBipartiteHomoFree_def]
  refine ⟨fun ⟨_, A₂, _, hA₂, _⟩ ↦ ?_, fun ⟨_, A₂, _, hA₂, _⟩ ↦ ?_⟩
  · have hle : A₂.card ≤ 3 := by simpa using A₂.card_le_univ
    omega
  · have hle : A₂.card ≤ 3 := by simpa using A₂.card_le_univ
    omega

/-- Counterexample to the unguarded small-part regime of the main edge-size spectrum statement:
fixing `C = 2` and `V₂ = Fin 3`, for every `α > 0` there exists `N : ℕ` such that the empty
bipartite graph `⊥` on `Fin N ⊕ Fin 3` is `2`-bipartite-Ramsey with `1 ≤ α * |Fin N| * |Fin 3|`,
yet `inducedEdgeSizes ⊥ = {0}` does not contain `1`. -/
theorem erratum_main_theorem_counterexample {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ,
      (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) ≤ completeBipartiteGraph (Fin N) (Fin 3) ∧
        IsBipartiteRamsey (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) 2 ∧
        inducedEdgeSizes (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) = {0} ∧
        (1 : ℝ) ≤ α * (Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin 3) : ℝ) ∧
        1 ∉ inducedEdgeSizes (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) := by
  refine ⟨⌈(3 * α)⁻¹⌉₊, bot_le, bot_fin_three_isBipartiteRamsey _, inducedEdgeSizes_bot, ?_, ?_⟩
  · have hpos : 0 < 3 * α := by positivity
    have hceil : (3 * α)⁻¹ ≤ (⌈(3 * α)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : 1 ≤ (3 * α) * (⌈(3 * α)⁻¹⌉₊ : ℝ) := by
      calc (1 : ℝ) = (3 * α) * (3 * α)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ (3 * α) * (⌈(3 * α)⁻¹⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hpos.le
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  · rw [inducedEdgeSizes_bot]
    simp

/-- Counterexample to an unguarded polynomial bound between vertex-part sizes of `C`-bipartite
Ramsey graphs: for `C = 2` and `V₂ = Fin 3`, for every `N₀ : ℕ` and every exponent `K : ℝ`,
there exists `N : ℕ` such that `⊥` on `Fin N ⊕ Fin 3` is `2`-bipartite-Ramsey with
`|Fin 3| ≤ |Fin N|`, `N₀ < |Fin N|`, and `|Fin 3| ^ K < |Fin N|`. -/
theorem erratum_observation_two_counterexample (N₀ : ℕ) (K : ℝ) :
    ∃ N : ℕ,
      (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) ≤ completeBipartiteGraph (Fin N) (Fin 3) ∧
        Fintype.card (Fin 3) ≤ Fintype.card (Fin N) ∧
        IsBipartiteRamsey (⊥ : SimpleGraph (Fin N ⊕ Fin 3)) 2 ∧
        N₀ < Fintype.card (Fin N) ∧
        (Fintype.card (Fin 3) : ℝ) ^ K < (Fintype.card (Fin N) : ℝ) := by
  let N : ℕ := max (max 3 (N₀ + 1)) (⌊(3 : ℝ) ^ K⌋₊ + 1)
  refine ⟨N, bot_le, ?_, bot_fin_three_isBipartiteRamsey N, ?_, ?_⟩
  · simp only [Fintype.card_fin]
    exact (le_max_left 3 (N₀ + 1)).trans (le_max_left _ _)
  · simp only [Fintype.card_fin]
    have hle : N₀ + 1 ≤ N := (le_max_right 3 (N₀ + 1)).trans (le_max_left _ _)
    omega
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hlt : (3 : ℝ) ^ K < (⌊(3 : ℝ) ^ K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (⌊(3 : ℝ) ^ K⌋₊ + 1 : ℕ) ≤ N := le_max_right _ _
    exact hlt.trans_le (by exact_mod_cast hle)

end SmallPartCounterexample

/-! ### 2. Literal `(δ, ε)`-Bipartite-Richness Threshold (`ε * |V_{3-i}|` vs `ε * |W|`) -/

section LiteralRichness

/-- One-sided literal `(δ, ε)`-bipartite-richness with the printed threshold `ε * |V₁|` in place
of `ε * |W|` (and strict `<` on the bipartite complement): every `W ⊆ V₂` with `|W| ≥ δ |V₂|`
has at most `|V₁| ^ (1 / 5)` vertices `u ∈ V₁` with `d_G^W(u) ≤ ε |V₁|` or
`d_{Gᶜ}^W(u) < ε |V₁|`. -/
@[expose] def IsLiteralBipartiteRichOneSide {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) : Prop :=
  ∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) → ∀ S : Finset V₁,
    (∀ u ∈ S, (bipDeg G W u : ℝ) ≤ ε * (Fintype.card V₁ : ℝ) ∨
      (bipDeg (bipartiteCompl G) W u : ℝ) < ε * (Fintype.card V₁ : ℝ)) →
    (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)

/-- Definitional unfolding of `IsLiteralBipartiteRichOneSide`. -/
theorem isLiteralBipartiteRichOneSide_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsLiteralBipartiteRichOneSide G δ ε =
      (∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) → ∀ S : Finset V₁,
        (∀ u ∈ S, (bipDeg G W u : ℝ) ≤ ε * (Fintype.card V₁ : ℝ) ∨
          (bipDeg (bipartiteCompl G) W u : ℝ) < ε * (Fintype.card V₁ : ℝ)) →
        (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) :=
  rfl

/-- Logical characterization of `IsLiteralBipartiteRichOneSide`. -/
theorem isLiteralBipartiteRichOneSide_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsLiteralBipartiteRichOneSide G δ ε ↔
      ∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) → ∀ S : Finset V₁,
        (∀ u ∈ S, (bipDeg G W u : ℝ) ≤ ε * (Fintype.card V₁ : ℝ) ∨
          (bipDeg (bipartiteCompl G) W u : ℝ) < ε * (Fintype.card V₁ : ℝ)) →
        (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) :=
  Iff.rfl

/-- Two-sided literal `(δ, ε)`-bipartite-richness using the printed threshold `ε * |V_{3-i}|` on
both parts `V₁` and `V₂`. -/
@[expose] def IsLiteralBipartiteRich {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) : Prop :=
  IsLiteralBipartiteRichOneSide G δ ε ∧ IsLiteralBipartiteRichOneSide (bipartiteSwap G) δ ε

/-- Definitional unfolding of `IsLiteralBipartiteRich`. -/
theorem isLiteralBipartiteRich_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsLiteralBipartiteRich G δ ε =
      (IsLiteralBipartiteRichOneSide G δ ε ∧
        IsLiteralBipartiteRichOneSide (bipartiteSwap G) δ ε) :=
  rfl

/-- Logical characterization of `IsLiteralBipartiteRich`. -/
theorem isLiteralBipartiteRich_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsLiteralBipartiteRich G δ ε ↔
      IsLiteralBipartiteRichOneSide G δ ε ∧
        IsLiteralBipartiteRichOneSide (bipartiteSwap G) δ ε :=
  Iff.rfl

/-- Filter-cardinality characterization of `IsLiteralBipartiteRich` on both vertex parts. -/
theorem isLiteralBipartiteRich_iff_filter {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsLiteralBipartiteRich G δ ε ↔
      (∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun u : V₁ ↦
          (bipDeg G W u : ℝ) ≤ ε * (Fintype.card V₁ : ℝ) ∨
            (bipDeg (bipartiteCompl G) W u : ℝ) < ε * (Fintype.card V₁ : ℝ)).card : ℝ) ≤
          (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) ∧
      (∀ W : Finset V₁, δ * (Fintype.card V₁ : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun v : V₂ ↦
          (bipDeg (bipartiteSwap G) W v : ℝ) ≤ ε * (Fintype.card V₂ : ℝ) ∨
            (bipDeg (bipartiteCompl (bipartiteSwap G)) W v : ℝ) <
              ε * (Fintype.card V₂ : ℝ)).card : ℝ) ≤
          (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5)) := by
  rw [isLiteralBipartiteRich_iff, isLiteralBipartiteRichOneSide_iff,
    isLiteralBipartiteRichOneSide_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun W hW ↦ h₁ W hW _ fun u hu ↦ (Finset.mem_filter.mp hu).2,
      fun W hW ↦ h₂ W hW _ fun v hv ↦ (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun W hW S hS ↦ ?_, fun W hW S hS ↦ ?_⟩
    · have hsub : S ⊆ Finset.univ.filter fun u : V₁ ↦
          (bipDeg G W u : ℝ) ≤ ε * (Fintype.card V₁ : ℝ) ∨
            (bipDeg (bipartiteCompl G) W u : ℝ) < ε * (Fintype.card V₁ : ℝ) :=
        fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hS u hu⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h₁ W hW)
    · have hsub : S ⊆ Finset.univ.filter fun v : V₂ ↦
          (bipDeg (bipartiteSwap G) W v : ℝ) ≤ ε * (Fintype.card V₂ : ℝ) ∨
            (bipDeg (bipartiteCompl (bipartiteSwap G)) W v : ℝ) < ε * (Fintype.card V₂ : ℝ) :=
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hS v hv⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h₂ W hW)

/-- Whenever `2 ≤ |V₂|`, `δ ≤ 1`, and `⌈δ * |V₁|⌉₊ ≤ ε * |V₂|`, no graph `G` on `V₁ ⊕ V₂`
satisfies `IsLiteralBipartiteRich G δ ε`: choosing `W ⊆ V₁` of size `⌈δ * |V₁|⌉₊` forces
`|N_G(v) ∩ W| ≤ |W| ≤ ε * |V₂|` for every vertex `v ∈ V₂`, contradicting `|V₂| ≤ |V₂| ^ (1/5)`.
-/
theorem not_isLiteralBipartiteRich_of_ceil_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {δ ε : ℝ}
    (hV₂ : 2 ≤ Fintype.card V₂) (hδ : δ ≤ 1)
    (hceil : (⌈δ * (Fintype.card V₁ : ℝ)⌉₊ : ℝ) ≤ ε * (Fintype.card V₂ : ℝ)) :
    ¬ IsLiteralBipartiteRich G δ ε := by
  intro hrich
  have hceil_le_card : ⌈δ * (Fintype.card V₁ : ℝ)⌉₊ ≤ Fintype.card V₁ := by
    refine Nat.ceil_le.mpr ?_
    calc δ * (Fintype.card V₁ : ℝ) ≤ 1 * (Fintype.card V₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
      _ = (Fintype.card V₁ : ℝ) := one_mul _
  have hceil_le_univ : ⌈δ * (Fintype.card V₁ : ℝ)⌉₊ ≤ (Finset.univ : Finset V₁).card := by
    rw [Finset.card_univ]
    exact hceil_le_card
  obtain ⟨W, -, hWcard⟩ := Finset.exists_subset_card_eq hceil_le_univ
  have hW_ge : δ * (Fintype.card V₁ : ℝ) ≤ (W.card : ℝ) := by
    rw [hWcard]
    exact Nat.le_ceil _
  have hS_le : ((Finset.univ : Finset V₂).card : ℝ) ≤ (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5) := by
    refine hrich.2 W hW_ge Finset.univ fun v _ ↦ Or.inl ?_
    have hdeg : bipDeg (bipartiteSwap G) W v ≤ W.card := bipDeg_le_card _ W v
    exact ((Nat.cast_le.mpr hdeg).trans (by rw [hWcard])).trans hceil
  rw [Finset.card_univ] at hS_le
  have hgt_one : (1 : ℝ) < (Fintype.card V₂ : ℝ) := by
    have : 1 < Fintype.card V₂ := by omega
    exact_mod_cast this
  have hrpow_lt : (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5) < (Fintype.card V₂ : ℝ) := by
    calc (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5)
        < (Fintype.card V₂ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hgt_one (by norm_num)
      _ = (Fintype.card V₂ : ℝ) := Real.rpow_one _
  linarith

/-- Concrete instance of `not_isLiteralBipartiteRich_of_ceil_le`: on `Fin 2 ⊕ Fin 32` with
`δ = 1 / 2` and `ε = 1 / 10`, no graph `G` satisfies `IsLiteralBipartiteRich G (1 / 2) (1 / 10)`.
-/
theorem erratum_literal_richness_counterexample
    (G : SimpleGraph (Fin 2 ⊕ Fin 32)) :
    ¬ IsLiteralBipartiteRich G (1 / 2) (1 / 10) := by
  refine not_isLiteralBipartiteRich_of_ceil_le G (by decide) (by norm_num) ?_
  have hceil : ⌈(1 / 2 : ℝ) * (Fintype.card (Fin 2) : ℝ)⌉₊ = 1 := by
    rw [Fintype.card_fin, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (1 : ℕ) by norm_num]
    exact Nat.ceil_natCast 1
  rw [hceil, Fintype.card_fin]
  norm_num

end LiteralRichness

/-! ### 3. Sign in Pair-Matching Vertex Replacement -/

section PairMatchingReplaceSign

/-- For any pair-matching `P`, replacing `(P.pairs i).1 ∈ U₁` by `(P.pairs i).2 ∉ U₁` changes
`bipartiteEdgeCount G U₁ W` by `- bipDegDiff G W (P.pairs i).1 (P.pairs i).2` (since
`bipDegDiff G W x y = d_G^W(x) - d_G^W(y)` while removing `x` and inserting `y` adds
`d_G^W(y) - d_G^W(x)`). -/
theorem bipartiteEdgeCount_pairMatching_replace {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    {G : SimpleGraph (V₁ ⊕ V₂)} {ε : ℝ} {k : ℕ} (P : PairMatching G ε k)
    (U₁ : Finset V₁) (W : Finset V₂) (i : Fin k)
    (hx : (P.pairs i).1 ∈ U₁) (hy : (P.pairs i).2 ∉ U₁) :
    (bipartiteEdgeCount G (insert (P.pairs i).2 (U₁.erase (P.pairs i).1)) W : ℤ) =
      (bipartiteEdgeCount G U₁ W : ℤ) - bipDegDiff G W (P.pairs i).1 (P.pairs i).2 := by
  rw [bipartiteEdgeCount_replace G U₁ W hx hy, bipDegDiff_swap, sub_eq_add_neg]

/-- Specialization of `bipartiteEdgeCount_pairMatching_replace` to `U₁ = P.head`: replacing the
head vertex `(P.pairs i).1 ∈ P.head` by its partner `(P.pairs i).2 ∉ P.head` changes
`bipartiteEdgeCount G P.head W` by `- bipDegDiff G W (P.pairs i).1 (P.pairs i).2`. -/
theorem bipartiteEdgeCount_pairMatching_head_replace {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₁]
    {G : SimpleGraph (V₁ ⊕ V₂)} {ε : ℝ} {k : ℕ} (P : PairMatching G ε k)
    (W : Finset V₂) (i : Fin k) :
    (bipartiteEdgeCount G (insert (P.pairs i).2 (P.head.erase (P.pairs i).1)) W : ℤ) =
      (bipartiteEdgeCount G P.head W : ℤ) - bipDegDiff G W (P.pairs i).1 (P.pairs i).2 :=
  bipartiteEdgeCount_pairMatching_replace P P.head W i (P.fst_mem_head i) (P.snd_notMem_head i)

/-- On `Fin 2 ⊕ Fin 2`, the `PairMatching` degree-difference bound `deg-diff ≤ √|V₂| = √2` forces
`bipDegDiff G Finset.univ (P.pairs i).1 (P.pairs i).2 ≤ 1`. -/
theorem pairMatching_fin2_degDiff_le_one {G : SimpleGraph (Fin 2 ⊕ Fin 2)} {ε : ℝ} {k : ℕ}
    (P : PairMatching G ε k) (i : Fin k) :
    bipDegDiff G Finset.univ (P.pairs i).1 (P.pairs i).2 ≤ 1 := by
  have hle := P.degDiff_le i
  rw [Fintype.card_fin] at hle
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : (bipDegDiff G Finset.univ (P.pairs i).1 (P.pairs i).2 : ℝ) < (2 : ℤ) := by
    exact_mod_cast hle.trans_lt hsqrt_lt
  have hlt_int : bipDegDiff G Finset.univ (P.pairs i).1 (P.pairs i).2 < 2 :=
    Int.cast_lt.mp hlt
  omega

private def signGraphFin2 : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj
    | .inl u, .inr v => u = 0 ∧ v = 0
    | .inr v, .inl u => u = 0 ∧ v = 0
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

private lemma signGraphFin2_bipDeg (u : Fin 2) :
    bipDeg signGraphFin2 Finset.univ u = if u = 0 then 1 else 0 := by
  rw [bipDeg_def]
  fin_cases u
  · have heq : bipNbr signGraphFin2 Finset.univ 0 = {0} := by
      ext v
      simp only [mem_bipNbr, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    simp [heq]
  · have heq : bipNbr signGraphFin2 Finset.univ 1 = ∅ := by
      ext v
      simp only [mem_bipNbr, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h, -⟩
      exact absurd h (by decide)
    simp [heq]

private def signMatchingFin2 : PairMatching signGraphFin2 1 1 where
  pairs := fun _ ↦ (0, 1)
  distinct_pair := fun _ ↦ by decide
  pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  ordered := fun _ ↦ by
    rw [isOrderedPair_iff, signGraphFin2_bipDeg 0, signGraphFin2_bipDeg 1]
    decide
  degDiff_le := fun _ ↦ by
    rw [bipDegDiff_def, signGraphFin2_bipDeg 0, signGraphFin2_bipDeg 1, Fintype.card_fin]
    simp only [↓reduceIte, Nat.cast_one]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  divb_sdiff_ge := fun i j hij ↦ absurd (Subsingleton.elim i j) hij

/-- Concrete witness on `Fin 2 ⊕ Fin 2` for the negative sign in pair-matching head replacement:
there exist a bipartite graph `G` on `Fin 2 ⊕ Fin 2` and `P : PairMatching G 1 1` with
`P.pairs 0 = (0, 1)` and `P.head = {0}` such that `bipDegDiff G Finset.univ 0 1 = 1` and
`bipartiteEdgeCount G P.head Finset.univ = 1`, while replacing `0` by `1` yields `0 = 1 - 1`
edges rather than `1 + 1 = 2`. -/
theorem erratum_pairMatching_replace_sign :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 2)) (P : PairMatching G 1 1),
      G ≤ completeBipartiteGraph (Fin 2) (Fin 2) ∧
        P.pairs 0 = (0, 1) ∧
        P.head = {0} ∧
        bipDegDiff G Finset.univ 0 1 = 1 ∧
        bipartiteEdgeCount G P.head Finset.univ = 1 ∧
        bipartiteEdgeCount G (insert 1 (P.head.erase 0)) Finset.univ = 0 ∧
        (bipartiteEdgeCount G (insert 1 (P.head.erase 0)) Finset.univ : ℤ) ≠
          (bipartiteEdgeCount G P.head Finset.univ : ℤ) + bipDegDiff G Finset.univ 0 1 := by
  have hle : signGraphFin2 ≤ completeBipartiteGraph (Fin 2) (Fin 2) := by
    rintro (u | v) (u' | v') h <;> simp [signGraphFin2, completeBipartiteGraph_adj] at h ⊢
  have hhead : signMatchingFin2.head = {0} := by
    ext u
    simp [signMatchingFin2, eq_comm]
  have hdiff : bipDegDiff signGraphFin2 Finset.univ 0 1 = 1 := by
    rw [bipDegDiff_def, signGraphFin2_bipDeg 0, signGraphFin2_bipDeg 1]
    decide
  have hcnt₀ : bipartiteEdgeCount signGraphFin2 signMatchingFin2.head Finset.univ = 1 := by
    rw [hhead, bipartiteEdgeCount_eq_sum_bipDeg, Finset.sum_singleton, signGraphFin2_bipDeg 0]
    rfl
  have hcnt₁ :
      bipartiteEdgeCount signGraphFin2 (insert 1 (signMatchingFin2.head.erase 0))
        Finset.univ = 0 := by
    have hins : insert (1 : Fin 2) (({0} : Finset (Fin 2)).erase 0) = {1} := by decide
    rw [hhead, hins, bipartiteEdgeCount_eq_sum_bipDeg, Finset.sum_singleton,
      signGraphFin2_bipDeg 1]
    rfl
  refine ⟨signGraphFin2, signMatchingFin2, hle, rfl, hhead, hdiff, hcnt₀, hcnt₁, ?_⟩
  rw [hcnt₀, hcnt₁, hdiff]
  decide

private def signGraphFin4 : SimpleGraph (Fin 2 ⊕ Fin 4) where
  Adj
    | .inl u, .inr v => u = 0 ∧ (v = 0 ∨ v = 1)
    | .inr v, .inl u => u = 0 ∧ (v = 0 ∨ v = 1)
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

private lemma signGraphFin4_bipDeg (u : Fin 2) :
    bipDeg signGraphFin4 Finset.univ u = if u = 0 then 2 else 0 := by
  rw [bipDeg_def]
  fin_cases u
  · have heq : bipNbr signGraphFin4 Finset.univ 0 = {0, 1} := by
      ext v
      simp only [mem_bipNbr, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    simp [heq, hcard]
  · have heq : bipNbr signGraphFin4 Finset.univ 1 = ∅ := by
      ext v
      simp only [mem_bipNbr, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h, -⟩
      exact absurd h (by decide)
    simp [heq]

private def signMatchingFin4 : PairMatching signGraphFin4 1 1 where
  pairs := fun _ ↦ (0, 1)
  distinct_pair := fun _ ↦ by decide
  pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  ordered := fun _ ↦ by
    rw [isOrderedPair_iff, signGraphFin4_bipDeg 0, signGraphFin4_bipDeg 1]
    decide
  degDiff_le := fun _ ↦ by
    rw [bipDegDiff_def, signGraphFin4_bipDeg 0, signGraphFin4_bipDeg 1, Fintype.card_fin]
    simp only [↓reduceIte, Nat.cast_ofNat]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  divb_sdiff_ge := fun i j hij ↦ absurd (Subsingleton.elim i j) hij

/-- Concrete witness on `Fin 2 ⊕ Fin 4` achieving degree difference `2` (`≤ √4 = 2`):
there exist a bipartite graph `G` on `Fin 2 ⊕ Fin 4` and `P : PairMatching G 1 1` with
`P.pairs 0 = (0, 1)` and `P.head = {0}` such that `bipDegDiff G Finset.univ 0 1 = 2` and
`bipartiteEdgeCount G P.head Finset.univ = 2`, while replacing `0` by `1` yields `0 = 2 - 2`
edges rather than `2 + 2 = 4`. -/
theorem erratum_pairMatching_replace_sign_degDiff_two :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 4)) (P : PairMatching G 1 1),
      G ≤ completeBipartiteGraph (Fin 2) (Fin 4) ∧
        P.pairs 0 = (0, 1) ∧
        P.head = {0} ∧
        bipDegDiff G Finset.univ 0 1 = 2 ∧
        bipartiteEdgeCount G P.head Finset.univ = 2 ∧
        bipartiteEdgeCount G (insert 1 (P.head.erase 0)) Finset.univ = 0 ∧
        (bipartiteEdgeCount G (insert 1 (P.head.erase 0)) Finset.univ : ℤ) ≠
          (bipartiteEdgeCount G P.head Finset.univ : ℤ) + bipDegDiff G Finset.univ 0 1 := by
  have hle : signGraphFin4 ≤ completeBipartiteGraph (Fin 2) (Fin 4) := by
    rintro (u | v) (u' | v') h <;> simp [signGraphFin4, completeBipartiteGraph_adj] at h ⊢
  have hhead : signMatchingFin4.head = {0} := by
    ext u
    simp [signMatchingFin4, eq_comm]
  have hdiff : bipDegDiff signGraphFin4 Finset.univ 0 1 = 2 := by
    rw [bipDegDiff_def, signGraphFin4_bipDeg 0, signGraphFin4_bipDeg 1]
    decide
  have hcnt₀ : bipartiteEdgeCount signGraphFin4 signMatchingFin4.head Finset.univ = 2 := by
    rw [hhead, bipartiteEdgeCount_eq_sum_bipDeg, Finset.sum_singleton, signGraphFin4_bipDeg 0]
    rfl
  have hcnt₁ :
      bipartiteEdgeCount signGraphFin4 (insert 1 (signMatchingFin4.head.erase 0))
        Finset.univ = 0 := by
    have hins : insert (1 : Fin 2) (({0} : Finset (Fin 2)).erase 0) = {1} := by decide
    rw [hhead, hins, bipartiteEdgeCount_eq_sum_bipDeg, Finset.sum_singleton,
      signGraphFin4_bipDeg 1]
    rfl
  refine ⟨signGraphFin4, signMatchingFin4, hle, rfl, hhead, hdiff, hcnt₀, hcnt₁, ?_⟩
  rw [hcnt₀, hcnt₁, hdiff]
  decide

end PairMatchingReplaceSign

end Papers.arxiv_2207_12874
