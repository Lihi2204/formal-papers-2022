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

public import Papers.arxiv_2207_12874.DensityControl

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Richness and Diversity for Bipartite Ramsey Graphs

This module formalizes Section 2.2 ("Richness and diversity") of Eoin Long and Laurențiu
Ploscaru (`main.tex`, `arXiv:2207.12874v2`), proving all results
under standard Lean axioms:

- **Bipartite richness**: `IsBipartiteRichOneSide`, `IsBipartiteRich`, filter characterizations
  (`isBipartiteRichOneSide_iff_filter`, `isBipartiteRich_iff_filter`), and symmetries under
  `bipartiteSwap` and `bipartiteCompl`.
- **Richness lemma** (`\ref{rich-lemma}`): `rich_lemma_uniform` (giving `ε := (200 * max C 1)⁻¹`
  independent of `δ`) and `rich_lemma`, derived from
  `IsBipartiteRamsey.bipartiteInduce_of_rpow_div_le` and `density_lemma`.
- **Vertex and pair diversity**: `IsBipartiteDiverseOneSide`, `IsBipartiteDiverse`,
  `IsPairDiverseOneSide`, `IsPairDiverse`, together with filter, complement, and swap lemmas.
- **Diversity from richness** (`\ref{rich-properties}`): `rich_properties_one`,
  `rich_properties_two`, and `rich_properties`.

## Source correspondence

Corresponds to Section 2.2 of `main.tex` (`arXiv:2207.12874v2`):
- Definition of `(δ, ε)`-bipartite-rich: `IsBipartiteRichOneSide`, `IsBipartiteRich` (repaired
  threshold `ε * |W|` and non-strict inequality on both `N` and `Nᶜ`; see
  `Papers/arxiv_2207_12874/README.md`).
- Lemma `\ref{rich-lemma}`: `rich_lemma_uniform`, `rich_lemma`.
- Definition of `c`-bipartite-diverse: `IsBipartiteDiverseOneSide`, `IsBipartiteDiverse`.
- Definition of `(c, α)`-pair-diverse: `IsPairDiverseOneSide`, `IsPairDiverse`.
- Lemma `\ref{rich-properties}`: `rich_properties_one`, `rich_properties_two`, `rich_properties`.

## Formalization notes

See `Papers/arxiv_2207_12874/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2207_12874/Errata.lean` for the repaired richness threshold `ε * |W|` (replacing
`ε * |V_{3-i}|`) and symmetric `≤` threshold on both `N` and `Nᶜ`.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Bipartite Complement Neighborhood and Degree Helpers -/

section BipartiteHelpers

/-- Taking `bipartiteCompl` twice does not change `bipNbr`. -/
theorem bipNbr_bipartiteCompl_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) :
    bipNbr (bipartiteCompl (bipartiteCompl G)) S u = bipNbr G S u := by
  ext v; simp

/-- Taking `bipartiteCompl` twice does not change `bipDeg`. -/
theorem bipDeg_bipartiteCompl_bipartiteCompl {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (S : Finset V₂) (u : V₁) :
    bipDeg (bipartiteCompl (bipartiteCompl G)) S u = bipDeg G S u := by
  rw [bipDeg_def, bipDeg_def, bipNbr_bipartiteCompl_bipartiteCompl]

/-- Degree of `x : V₁` in `bipartiteCompl G` into `S : Finset V₂` equals `|S \ N_G(x)|`. -/
theorem bipDeg_bipartiteCompl_eq_card_sdiff {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (S : Finset V₂) (x : V₁) :
    bipDeg (bipartiteCompl G) S x = (S \ bipNbr G Finset.univ x).card := by
  rw [bipDeg_def, bipNbr_bipartiteCompl]
  congr 1; ext v; simp only [Finset.mem_sdiff, mem_bipNbr, Finset.mem_univ, true_and]; tauto

end BipartiteHelpers

/-! ### 2. Bipartite Richness -/

section BipartiteRichness

/-- One-sided `(δ, ε)`-bipartite-richness: every `W ⊆ V₂` with `|W| ≥ δ |V₂|` has at most
`|V₁| ^ (1/5)` vertices `u ∈ V₁` with `d_G^W(u) ≤ ε |W|` or `d_{Gᶜ}^W(u) ≤ ε |W|`. -/
@[expose] def IsBipartiteRichOneSide {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) : Prop :=
  ∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) → ∀ S : Finset V₁,
    (∀ u ∈ S, (bipDeg G W u : ℝ) ≤ ε * (W.card : ℝ) ∨
      (bipDeg (bipartiteCompl G) W u : ℝ) ≤ ε * (W.card : ℝ)) →
    (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)

/-- Definitional unfolding of `IsBipartiteRichOneSide`. -/
theorem isBipartiteRichOneSide_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRichOneSide G δ ε =
      (∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) → ∀ S : Finset V₁,
        (∀ u ∈ S, (bipDeg G W u : ℝ) ≤ ε * (W.card : ℝ) ∨
          (bipDeg (bipartiteCompl G) W u : ℝ) ≤ ε * (W.card : ℝ)) →
        (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) := rfl

/-- Logical characterization of `IsBipartiteRichOneSide`. -/
theorem isBipartiteRichOneSide_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRichOneSide G δ ε ↔
      ∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) → ∀ S : Finset V₁,
        (∀ u ∈ S, (bipDeg G W u : ℝ) ≤ ε * (W.card : ℝ) ∨
          (bipDeg (bipartiteCompl G) W u : ℝ) ≤ ε * (W.card : ℝ)) →
        (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := Iff.rfl

/-- Filter-cardinality characterization of `IsBipartiteRichOneSide`. -/
theorem isBipartiteRichOneSide_iff_filter {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRichOneSide G δ ε ↔
      ∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun u : V₁ ↦
          (bipDeg G W u : ℝ) ≤ ε * (W.card : ℝ) ∨
            (bipDeg (bipartiteCompl G) W u : ℝ) ≤ ε * (W.card : ℝ)).card : ℝ) ≤
          (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := by
  rw [isBipartiteRichOneSide_iff]
  refine ⟨fun h W hW ↦ h W hW _ fun u hu ↦ (Finset.mem_filter.mp hu).2, fun h W hW S hS ↦ ?_⟩
  have hsub : S ⊆ Finset.univ.filter fun u : V₁ ↦
      (bipDeg G W u : ℝ) ≤ ε * (W.card : ℝ) ∨
        (bipDeg (bipartiteCompl G) W u : ℝ) ≤ ε * (W.card : ℝ) :=
    fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hS u hu⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h W hW)

/-- Monotonicity of `IsBipartiteRichOneSide`: increasing `δ` and decreasing `ε` preserves
one-sided richness. -/
theorem IsBipartiteRichOneSide.mono {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hε : ε₂ ≤ ε₁)
    (hG : IsBipartiteRichOneSide G δ₁ ε₁) : IsBipartiteRichOneSide G δ₂ ε₂ := by
  intro W hW S hS
  refine hG W ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hW) S fun u hu ↦ ?_
  have hmul : ε₂ * (W.card : ℝ) ≤ ε₁ * (W.card : ℝ) :=
    mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
  exact (hS u hu).imp (fun h1 ↦ h1.trans hmul) (fun h2 ↦ h2.trans hmul)

/-- `IsBipartiteRichOneSide` is invariant under taking the bipartite complement. -/
theorem isBipartiteRichOneSide_bipartiteCompl_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRichOneSide (bipartiteCompl G) δ ε ↔ IsBipartiteRichOneSide G δ ε := by
  simp only [isBipartiteRichOneSide_iff, bipDeg_bipartiteCompl_bipartiteCompl, or_comm]

/-- Taking the bipartite complement preserves `IsBipartiteRichOneSide`. -/
theorem IsBipartiteRichOneSide.bipartiteCompl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hG : IsBipartiteRichOneSide G δ ε) :
    IsBipartiteRichOneSide (bipartiteCompl G) δ ε :=
  (isBipartiteRichOneSide_bipartiteCompl_iff G δ ε).mpr hG

/-- Two-sided `(δ, ε)`-bipartite-richness: `G` satisfies `IsBipartiteRichOneSide` on both parts
`V₁` and `V₂`. -/
@[expose] def IsBipartiteRich {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) : Prop :=
  IsBipartiteRichOneSide G δ ε ∧ IsBipartiteRichOneSide (bipartiteSwap G) δ ε

/-- Definitional unfolding of `IsBipartiteRich`. -/
theorem isBipartiteRich_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRich G δ ε =
      (IsBipartiteRichOneSide G δ ε ∧ IsBipartiteRichOneSide (bipartiteSwap G) δ ε) := rfl

/-- Logical characterization of `IsBipartiteRich`. -/
theorem isBipartiteRich_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRich G δ ε ↔
      IsBipartiteRichOneSide G δ ε ∧ IsBipartiteRichOneSide (bipartiteSwap G) δ ε := Iff.rfl

/-- Filter-cardinality characterization of `IsBipartiteRich` on both vertex parts. -/
theorem isBipartiteRich_iff_filter {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRich G δ ε ↔
      (∀ W : Finset V₂, δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun u : V₁ ↦
          (bipDeg G W u : ℝ) ≤ ε * (W.card : ℝ) ∨
            (bipDeg (bipartiteCompl G) W u : ℝ) ≤ ε * (W.card : ℝ)).card : ℝ) ≤
          (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) ∧
      (∀ W : Finset V₁, δ * (Fintype.card V₁ : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun v : V₂ ↦
          (bipDeg (bipartiteSwap G) W v : ℝ) ≤ ε * (W.card : ℝ) ∨
            (bipDeg (bipartiteCompl (bipartiteSwap G)) W v : ℝ) ≤ ε * (W.card : ℝ)).card : ℝ) ≤
          (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5)) := by
  rw [isBipartiteRich_iff, isBipartiteRichOneSide_iff_filter, isBipartiteRichOneSide_iff_filter]

/-- Monotonicity of `IsBipartiteRich`: increasing `δ` and decreasing `ε` preserves richness. -/
theorem IsBipartiteRich.mono {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hε : ε₂ ≤ ε₁)
    (hG : IsBipartiteRich G δ₁ ε₁) : IsBipartiteRich G δ₂ ε₂ :=
  ⟨hG.1.mono hδ hε, hG.2.mono hδ hε⟩

/-- `IsBipartiteRich` is invariant under swapping the two vertex parts. -/
theorem isBipartiteRich_bipartiteSwap_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRich (bipartiteSwap G) δ ε ↔ IsBipartiteRich G δ ε := by
  simp only [isBipartiteRich_iff, bipartiteSwap_bipartiteSwap, and_comm]

/-- Swapping the two vertex parts preserves `IsBipartiteRich`. -/
theorem IsBipartiteRich.bipartiteSwap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hG : IsBipartiteRich G δ ε) :
    IsBipartiteRich (bipartiteSwap G) δ ε :=
  (isBipartiteRich_bipartiteSwap_iff G δ ε).mpr hG

/-- `IsBipartiteRich` is invariant under taking the bipartite complement. -/
theorem isBipartiteRich_bipartiteCompl_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (δ ε : ℝ) :
    IsBipartiteRich (bipartiteCompl G) δ ε ↔ IsBipartiteRich G δ ε := by
  simp only [isBipartiteRich_iff, bipartiteSwap_bipartiteCompl,
    isBipartiteRichOneSide_bipartiteCompl_iff]

/-- Taking the bipartite complement preserves `IsBipartiteRich`. -/
theorem IsBipartiteRich.bipartiteCompl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hG : IsBipartiteRich G δ ε) :
    IsBipartiteRich (bipartiteCompl G) δ ε :=
  (isBipartiteRich_bipartiteCompl_iff G δ ε).mpr hG

end BipartiteRichness

/-! ### 3. Richness Lemma (`\ref{rich-lemma}`) -/

section RichLemma

private lemma rpow_fifth_le_mul_of_sq_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hn : (max 1 ⌈δ⁻¹⌉₊) ^ 2 ≤ n) :
    (n : ℝ) ^ ((1 : ℝ) / 5) ≤ δ * (n : ℝ) := by
  let M : ℕ := max 1 ⌈δ⁻¹⌉₊
  have hM₁ : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 ⌈δ⁻¹⌉₊
  have hMδ : δ⁻¹ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈δ⁻¹⌉₊)
  have hn_cast : (M : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by
    have hMsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM₁
    exact hMsq.trans hn_cast
  have hsqrt_M : (M : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hn_cast
  have hδ_sqrt : 1 ≤ δ * Real.sqrt (n : ℝ) := by
    calc (1 : ℝ) = δ * δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
      _ ≤ δ * (M : ℝ) := mul_le_mul_of_nonneg_left hMδ hδ.le
      _ ≤ δ * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_M hδ.le
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hsqrt_mul : Real.sqrt (n : ℝ) ≤ δ * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) = 1 * Real.sqrt (n : ℝ) := (one_mul _).symm
      _ ≤ (δ * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ_sqrt (Real.sqrt_nonneg _)
      _ = δ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = δ * (n : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact hrpow_le.trans hsqrt_mul

private lemma rich_branch_false.{u₁, u₂} {C' δ : ℝ} (hC' : 1 ≤ C') (hδ : 0 < δ) {n_dens : ℕ}
    (hdens : ∀ {A₁ : Type u₁} {A₂ : Type u₂} [Fintype A₁] [Fintype A₂]
      (K : SimpleGraph (A₁ ⊕ A₂)),
      K ≤ completeBipartiteGraph A₁ A₂ → IsBipartiteRamsey K (6 * C') →
      n_dens ≤ Fintype.card A₁ → n_dens ≤ Fintype.card A₂ →
      (16 * (6 * C'))⁻¹ ≤ bipartiteEdgeDensity K Finset.univ Finset.univ ∧
        bipartiteEdgeDensity K Finset.univ Finset.univ ≤ 1 - (16 * (6 * C'))⁻¹)
    {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂] (H : SimpleGraph (V₁ ⊕ V₂))
    (hH_le : H ≤ completeBipartiteGraph V₁ V₂) (hH_ram : IsBipartiteRamsey H C')
    (hn₁_dens : ⌈((max n_dens 1 : ℕ) : ℝ) / δ⌉₊ ≤ Fintype.card V₁)
    (hn₁_sqrt : (max 1 ⌈δ⁻¹⌉₊) ^ 2 ≤ Fintype.card V₁)
    (hn₂_230 : (2 : ℝ) ^ (30 : ℕ) ≤ (Fintype.card V₂ : ℝ))
    (hn₂_pow : ((2 * max n_dens 1 : ℕ) : ℝ) ^ (5 : ℕ) ≤ (Fintype.card V₂ : ℝ))
    {W : Finset V₁} (hW : δ * (Fintype.card V₁ : ℝ) ≤ (W.card : ℝ))
    (S₁ : Finset V₂) (hS₁_card : (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5) / 2 ≤ (S₁.card : ℝ))
    (hS₁_deg : ∀ v ∈ S₁,
      (bipDeg (bipartiteSwap H) W v : ℝ) ≤ (200 * C')⁻¹ * (W.card : ℝ)) :
    False := by
  let m : ℕ := max n_dens 1
  have hm_dens : n_dens ≤ m := le_max_left _ _
  have hm_one : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_one
  have hW_rpow : (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) / 1 ≤ (W.card : ℝ) := by
    rw [div_one]
    exact (rpow_fifth_le_mul_of_sq_le hδ hn₁_sqrt).trans hW
  have hW_m : (m : ℝ) ≤ (W.card : ℝ) := by
    have hceil : ((m : ℝ) / δ) ≤ (Fintype.card V₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn₁_dens)
    exact ((div_le_iff₀' hδ).mp hceil).trans hW
  have hS₁_m : (m : ℝ) ≤ (S₁.card : ℝ) := by
    have hrpow : (((2 * m : ℕ) : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤
        (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hn₂_pow (by positivity)
    have hlhs : (((2 * m : ℕ) : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 2 * (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs] at hrpow
    linarith
  have hW_dens : n_dens ≤ Fintype.card W := by
    rw [Fintype.card_coe]
    exact hm_dens.trans (Nat.cast_le.mp hW_m)
  have hS₁_dens : n_dens ≤ Fintype.card S₁ := by
    rw [Fintype.card_coe]
    exact hm_dens.trans (Nat.cast_le.mp hS₁_m)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := hm_pos.trans_le hW_m
  have hS₁_pos : (0 : ℝ) < (S₁.card : ℝ) := hm_pos.trans_le hS₁_m
  have hV₁_one : (1 : ℝ) ^ (1 / ((1 : ℝ) / 5 - 1 / 6)) ≤ (Fintype.card V₁ : ℝ) := by
    rw [Real.one_rpow]
    have h1 : 1 ≤ Fintype.card V₁ :=
      (one_le_pow₀ (le_max_left 1 ⌈δ⁻¹⌉₊)).trans hn₁_sqrt
    exact_mod_cast h1
  have hV₂_230 : (2 : ℝ) ^ (1 / ((1 : ℝ) / 5 - 1 / 6)) ≤ (Fintype.card V₂ : ℝ) := by
    have h30 : (1 / ((1 : ℝ) / 5 - 1 / 6)) = ((30 : ℕ) : ℝ) := by norm_num
    rwa [h30, Real.rpow_natCast]
  have hInd_ram : IsBipartiteRamsey (bipartiteInduce H W S₁) (6 * C') := by
    have hr := hH_ram.bipartiteInduce_of_rpow_div_le (by positivity : 0 < C')
      (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 : ℝ) / 6 < 1 / 5)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      hV₁_one hV₂_230 hW_rpow hS₁_card
    have hc : C' / ((1 : ℝ) / 6) = 6 * C' := by ring
    rwa [hc] at hr
  have hdens_low : (16 * (6 * C'))⁻¹ ≤ bipartiteEdgeDensity H W S₁ := by
    have hd := (hdens (A₁ := W) (A₂ := S₁) (bipartiteInduce H W S₁)
      (bipartiteInduce_le_completeBipartiteGraph hH_le W S₁) hInd_ram hW_dens hS₁_dens).1
    rwa [bipartiteEdgeDensity_bipartiteInduce_univ] at hd
  have hdens_up : bipartiteEdgeDensity H W S₁ ≤ (200 * C')⁻¹ := by
    have hsum : (bipartiteEdgeCount H W S₁ : ℝ) ≤
        (200 * C')⁻¹ * ((W.card : ℝ) * (S₁.card : ℝ)) := by
      rw [bipartiteEdgeCount_eq_sum_bipDeg_right, Nat.cast_sum]
      calc ∑ v ∈ S₁, (bipDeg (bipartiteSwap H) W v : ℝ)
        _ ≤ ∑ _v ∈ S₁, (200 * C')⁻¹ * (W.card : ℝ) := Finset.sum_le_sum hS₁_deg
        _ = (S₁.card : ℝ) * ((200 * C')⁻¹ * (W.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (200 * C')⁻¹ * ((W.card : ℝ) * (S₁.card : ℝ)) := by ring
    rw [bipartiteEdgeDensity_def]
    exact (div_le_iff₀ (mul_pos hW_pos hS₁_pos)).mpr hsum
  have h96_lt : 16 * (6 * C') < 200 * C' := by linarith
  have hinv_lt : (200 * C')⁻¹ < (16 * (6 * C'))⁻¹ :=
    inv_strictAnti₀ (by positivity) h96_lt
  linarith

private lemma rich_oneSide_swap_uniform.{u₁, u₂} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
      (G : SimpleGraph (V₁ ⊕ V₂)),
      G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
      n₀ ≤ Fintype.card V₁ → n₀ ≤ Fintype.card V₂ →
      IsBipartiteRichOneSide (bipartiteSwap G) δ ((200 * max C 1)⁻¹) := by
  let C' : ℝ := max C 1
  have hC_le : C ≤ C' := le_max_left C 1
  have hC'_ge : 1 ≤ C' := le_max_right C 1
  obtain ⟨n_dens, hdens⟩ := density_lemma.{u₁, u₂} (show 1 < 6 * C' by linarith)
  let m : ℕ := max n_dens 1
  let n₀ : ℕ := max
    (max ⌈(2 : ℝ) ^ (30 : ℕ)⌉₊ ⌈((2 * m : ℕ) : ℝ) ^ (5 : ℕ)⌉₊)
    (max ⌈(m : ℝ) / δ⌉₊ ((max 1 ⌈δ⁻¹⌉₊) ^ 2))
  refine ⟨n₀, fun {V₁ V₂} _ _ G hG_le hG_ram hV₁ hV₂ W hW S hS ↦ ?_⟩
  classical
  have hn₁_dens : ⌈(m : ℝ) / δ⌉₊ ≤ Fintype.card V₁ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hV₁
  have hn₁_sqrt : (max 1 ⌈δ⁻¹⌉₊) ^ 2 ≤ Fintype.card V₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hV₁
  have hn₂_230 : (2 : ℝ) ^ (30 : ℕ) ≤ (Fintype.card V₂ : ℝ) := by
    have hnat : ⌈(2 : ℝ) ^ (30 : ℕ)⌉₊ ≤ Fintype.card V₂ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hV₂
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hn₂_pow : ((2 * m : ℕ) : ℝ) ^ (5 : ℕ) ≤ (Fintype.card V₂ : ℝ) := by
    have hnat : ⌈((2 * m : ℕ) : ℝ) ^ (5 : ℕ)⌉₊ ≤ Fintype.card V₂ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hV₂
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  by_contra hlt
  push Not at hlt
  let S_G : Finset V₂ := S.filter fun v ↦
    (bipDeg (bipartiteSwap G) W v : ℝ) ≤ (200 * C')⁻¹ * (W.card : ℝ)
  let S_C : Finset V₂ := S.filter fun v ↦
    (bipDeg (bipartiteCompl (bipartiteSwap G)) W v : ℝ) ≤ (200 * C')⁻¹ * (W.card : ℝ)
  have hS_sub : S ⊆ S_G ∪ S_C := by
    intro v hv
    rcases hS v hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h2⟩)
  have hcard_sum : (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5) < (S_G.card : ℝ) + (S_C.card : ℝ) := by
    have hnat : S.card ≤ S_G.card + S_C.card :=
      (Finset.card_le_card hS_sub).trans (Finset.card_union_le S_G S_C)
    have hcast : (S.card : ℝ) ≤ (S_G.card : ℝ) + (S_C.card : ℝ) := by exact_mod_cast hnat
    exact hlt.trans_le hcast
  have hG_ram' : IsBipartiteRamsey G C' := hG_ram.mono_const hC_le
  rcases le_total (S_G.card : ℝ) (S_C.card : ℝ) with hcmp | hcmp
  · refine rich_branch_false hC'_ge hδ hdens (bipartiteCompl G)
      (bipartiteCompl_le G) hG_ram'.bipartiteCompl
      hn₁_dens hn₁_sqrt hn₂_230 hn₂_pow hW S_C (by linarith) fun v hv ↦ ?_
    rw [bipartiteSwap_bipartiteCompl G]
    exact (Finset.mem_filter.mp hv).2
  · exact rich_branch_false hC'_ge hδ hdens G hG_le hG_ram'
      hn₁_dens hn₁_sqrt hn₂_230 hn₂_pow hW S_G (by linarith) fun v hv ↦
      (Finset.mem_filter.mp hv).2

/-- **Uniform Richness Lemma** (`\ref{rich-lemma}`, uniform in `δ`): for every `C > 0`, taking
`ε = (200 * max C 1)⁻¹ > 0` independent of `δ`, for every `δ > 0` there exists `n₀ : ℕ` such that
every `C`-bipartite-Ramsey graph `G` with `|V₁|, |V₂| ≥ n₀` is `(δ, ε)`-bipartite-rich. -/
theorem rich_lemma_uniform.{u₁, u₂} :
    ∀ {C : ℝ}, 0 < C → ∃ ε > 0, ∀ {δ : ℝ}, 0 < δ → ∃ n₀ : ℕ,
      ∀ {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        n₀ ≤ Fintype.card V₁ → n₀ ≤ Fintype.card V₂ →
        IsBipartiteRich G δ ε := by
  intro C hC
  refine ⟨(200 * max C 1)⁻¹, by positivity, fun {δ} hδ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := rich_oneSide_swap_uniform.{u₁, u₂} hC hδ
  obtain ⟨n₁, hn₁⟩ := rich_oneSide_swap_uniform.{u₂, u₁} hC hδ
  refine ⟨max n₀ n₁, fun {V₁ V₂} _ _ G hG_le hG_ram hV₁ hV₂ ↦ ?_⟩
  have hleft : IsBipartiteRichOneSide G δ ((200 * max C 1)⁻¹) := by
    have hs := hn₁ (bipartiteSwap G) (bipartiteSwap_le_completeBipartiteGraph hG_le)
      hG_ram.bipartiteSwap ((le_max_right _ _).trans hV₂) ((le_max_right _ _).trans hV₁)
    rwa [bipartiteSwap_bipartiteSwap] at hs
  exact ⟨hleft, hn₀ G hG_le hG_ram ((le_max_left _ _).trans hV₁)
    ((le_max_left _ _).trans hV₂)⟩

/-- **Richness Lemma** (`\ref{rich-lemma}`): given `C, δ > 0`, there exist `ε > 0` and `n₀ : ℕ`
such that every `C`-bipartite-Ramsey graph `G` with `|V₁|, |V₂| ≥ n₀` is `(δ, ε)`-bipartite-rich.
-/
theorem rich_lemma :
    ∀ {C δ : ℝ}, 0 < C → 0 < δ → ∃ ε > 0, ∃ n₀ : ℕ,
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        n₀ ≤ Fintype.card V₁ → n₀ ≤ Fintype.card V₂ →
        IsBipartiteRich G δ ε := by
  intro C δ hC hδ
  obtain ⟨ε, hε, hn₀⟩ := rich_lemma_uniform hC
  exact ⟨ε, hε, hn₀ hδ⟩

end RichLemma

/-! ### 4. Bipartite Diversity and Pair Diversity -/

section BipartiteDiversity

/-- One-sided `c`-bipartite-diversity: every vertex `v ∈ V₁` has `|div_G(v, w)| ≤ c |V₂|` for at
most `|V₁| ^ (1/5)` vertices `w ∈ V₁`. -/
@[expose] def IsBipartiteDiverseOneSide {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) : Prop :=
  ∀ (v : V₁) (S : Finset V₁),
    (∀ w ∈ S, ((bipDiv G v w).card : ℝ) ≤ c * (Fintype.card V₂ : ℝ)) →
    (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)

/-- Definitional unfolding of `IsBipartiteDiverseOneSide`. -/
theorem isBipartiteDiverseOneSide_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverseOneSide G c =
      (∀ (v : V₁) (S : Finset V₁),
        (∀ w ∈ S, ((bipDiv G v w).card : ℝ) ≤ c * (Fintype.card V₂ : ℝ)) →
        (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) := rfl

/-- Logical characterization of `IsBipartiteDiverseOneSide`. -/
theorem isBipartiteDiverseOneSide_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverseOneSide G c ↔
      ∀ (v : V₁) (S : Finset V₁),
        (∀ w ∈ S, ((bipDiv G v w).card : ℝ) ≤ c * (Fintype.card V₂ : ℝ)) →
        (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := Iff.rfl

/-- Filter-cardinality characterization of `IsBipartiteDiverseOneSide`. -/
theorem isBipartiteDiverseOneSide_iff_filter {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverseOneSide G c ↔
      ∀ v : V₁,
        ((Finset.univ.filter fun w : V₁ ↦
          ((bipDiv G v w).card : ℝ) ≤ c * (Fintype.card V₂ : ℝ)).card : ℝ) ≤
          (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := by
  rw [isBipartiteDiverseOneSide_iff]
  refine ⟨fun h v ↦ h v _ fun w hw ↦ (Finset.mem_filter.mp hw).2, fun h v S hS ↦ ?_⟩
  have hsub : S ⊆ Finset.univ.filter fun w : V₁ ↦
      ((bipDiv G v w).card : ℝ) ≤ c * (Fintype.card V₂ : ℝ) :=
    fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hS w hw⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h v)

/-- Monotonicity of `IsBipartiteDiverseOneSide` under decreasing `c`. -/
theorem IsBipartiteDiverseOneSide.mono {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hG : IsBipartiteDiverseOneSide G c₂) : IsBipartiteDiverseOneSide G c₁ :=
  fun v S hS ↦ hG v S fun w hw ↦
    (hS w hw).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

/-- `IsBipartiteDiverseOneSide` is invariant under taking the bipartite complement. -/
theorem isBipartiteDiverseOneSide_bipartiteCompl_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverseOneSide (bipartiteCompl G) c ↔ IsBipartiteDiverseOneSide G c := by
  simp only [isBipartiteDiverseOneSide_iff, bipDiv_bipartiteCompl]

/-- Taking the bipartite complement preserves `IsBipartiteDiverseOneSide`. -/
theorem IsBipartiteDiverseOneSide.bipartiteCompl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c : ℝ} (hG : IsBipartiteDiverseOneSide G c) :
    IsBipartiteDiverseOneSide (bipartiteCompl G) c :=
  (isBipartiteDiverseOneSide_bipartiteCompl_iff G c).mpr hG

/-- Two-sided `c`-bipartite-diversity: `G` satisfies `IsBipartiteDiverseOneSide` on both parts
`V₁` and `V₂`. -/
@[expose] def IsBipartiteDiverse {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) : Prop :=
  IsBipartiteDiverseOneSide G c ∧ IsBipartiteDiverseOneSide (bipartiteSwap G) c

/-- Definitional unfolding of `IsBipartiteDiverse`. -/
theorem isBipartiteDiverse_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverse G c =
      (IsBipartiteDiverseOneSide G c ∧ IsBipartiteDiverseOneSide (bipartiteSwap G) c) := rfl

/-- Logical characterization of `IsBipartiteDiverse`. -/
theorem isBipartiteDiverse_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverse G c ↔
      IsBipartiteDiverseOneSide G c ∧ IsBipartiteDiverseOneSide (bipartiteSwap G) c := Iff.rfl

/-- Filter-cardinality characterization of `IsBipartiteDiverse` on both vertex parts. -/
theorem isBipartiteDiverse_iff_filter {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverse G c ↔
      (∀ v : V₁,
        ((Finset.univ.filter fun w : V₁ ↦
          ((bipDiv G v w).card : ℝ) ≤ c * (Fintype.card V₂ : ℝ)).card : ℝ) ≤
          (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) ∧
      (∀ v : V₂,
        ((Finset.univ.filter fun w : V₂ ↦
          ((bipDiv (bipartiteSwap G) v w).card : ℝ) ≤ c * (Fintype.card V₁ : ℝ)).card : ℝ) ≤
          (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 5)) := by
  rw [isBipartiteDiverse_iff, isBipartiteDiverseOneSide_iff_filter,
    isBipartiteDiverseOneSide_iff_filter]

/-- Monotonicity of `IsBipartiteDiverse` under decreasing `c`. -/
theorem IsBipartiteDiverse.mono {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hG : IsBipartiteDiverse G c₂) : IsBipartiteDiverse G c₁ :=
  ⟨hG.1.mono hc, hG.2.mono hc⟩

/-- `IsBipartiteDiverse` is invariant under swapping the two vertex parts. -/
theorem isBipartiteDiverse_bipartiteSwap_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverse (bipartiteSwap G) c ↔ IsBipartiteDiverse G c := by
  simp only [isBipartiteDiverse_iff, bipartiteSwap_bipartiteSwap, and_comm]

/-- Swapping the two vertex parts preserves `IsBipartiteDiverse`. -/
theorem IsBipartiteDiverse.bipartiteSwap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c : ℝ} (hG : IsBipartiteDiverse G c) :
    IsBipartiteDiverse (bipartiteSwap G) c :=
  (isBipartiteDiverse_bipartiteSwap_iff G c).mpr hG

/-- `IsBipartiteDiverse` is invariant under taking the bipartite complement. -/
theorem isBipartiteDiverse_bipartiteCompl_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c : ℝ) :
    IsBipartiteDiverse (bipartiteCompl G) c ↔ IsBipartiteDiverse G c := by
  simp only [isBipartiteDiverse_iff, bipartiteSwap_bipartiteCompl,
    isBipartiteDiverseOneSide_bipartiteCompl_iff]

/-- Taking the bipartite complement preserves `IsBipartiteDiverse`. -/
theorem IsBipartiteDiverse.bipartiteCompl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c : ℝ} (hG : IsBipartiteDiverse G c) :
    IsBipartiteDiverse (bipartiteCompl G) c :=
  (isBipartiteDiverse_bipartiteCompl_iff G c).mpr hG

/-- One-sided `(c, α)`-pair-diversity: for every ordered pair `(u, w)` in `V₁` with
`|div_G(u, w)| ≥ α |V₂|`, every family `P` of pairwise vertex-disjoint pairs `(x, y)` with
`|divb_G(u, w) \ N(x)| ≤ c |V₂|` or `|divb_G(u, w) \ N(y)| ≤ c |V₂|` has cardinality at most
`|V₁| ^ (1/5)`. -/
@[expose] def IsPairDiverseOneSide {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) : Prop :=
  ∀ (u w : V₁), u ≠ w → IsOrderedPair G u w →
    α * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G u w).card : ℝ) →
    ∀ P : Finset (V₁ × V₁), (∀ q ∈ P, q.1 ≠ q.2) →
      (P : Set (V₁ × V₁)).Pairwise
        (fun q₁ q₂ ↦ q₁.1 ≠ q₂.1 ∧ q₁.1 ≠ q₂.2 ∧ q₁.2 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2) →
      (∀ q ∈ P,
        (bipDeg (bipartiteCompl G) (bipDivb G u w) q.1 : ℝ) ≤ c * (Fintype.card V₂ : ℝ) ∨
        (bipDeg (bipartiteCompl G) (bipDivb G u w) q.2 : ℝ) ≤ c * (Fintype.card V₂ : ℝ)) →
      (P.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)

/-- Definitional unfolding of `IsPairDiverseOneSide`. -/
theorem isPairDiverseOneSide_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) :
    IsPairDiverseOneSide G c α =
      (∀ (u w : V₁), u ≠ w → IsOrderedPair G u w →
        α * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G u w).card : ℝ) →
        ∀ P : Finset (V₁ × V₁), (∀ q ∈ P, q.1 ≠ q.2) →
          (P : Set (V₁ × V₁)).Pairwise
            (fun q₁ q₂ ↦ q₁.1 ≠ q₂.1 ∧ q₁.1 ≠ q₂.2 ∧ q₁.2 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2) →
          (∀ q ∈ P,
            (bipDeg (bipartiteCompl G) (bipDivb G u w) q.1 : ℝ) ≤ c * (Fintype.card V₂ : ℝ) ∨
            (bipDeg (bipartiteCompl G) (bipDivb G u w) q.2 : ℝ) ≤ c * (Fintype.card V₂ : ℝ)) →
          (P.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5)) := rfl

/-- Logical characterization of `IsPairDiverseOneSide`. -/
theorem isPairDiverseOneSide_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) :
    IsPairDiverseOneSide G c α ↔
      ∀ (u w : V₁), u ≠ w → IsOrderedPair G u w →
        α * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G u w).card : ℝ) →
        ∀ P : Finset (V₁ × V₁), (∀ q ∈ P, q.1 ≠ q.2) →
          (P : Set (V₁ × V₁)).Pairwise
            (fun q₁ q₂ ↦ q₁.1 ≠ q₂.1 ∧ q₁.1 ≠ q₂.2 ∧ q₁.2 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2) →
          (∀ q ∈ P,
            (bipDeg (bipartiteCompl G) (bipDivb G u w) q.1 : ℝ) ≤ c * (Fintype.card V₂ : ℝ) ∨
            (bipDeg (bipartiteCompl G) (bipDivb G u w) q.2 : ℝ) ≤ c * (Fintype.card V₂ : ℝ)) →
          (P.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := Iff.rfl

/-- Monotonicity of `IsPairDiverseOneSide`: decreasing `c` and increasing `α` preserves one-sided
pair diversity. -/
theorem IsPairDiverseOneSide.mono {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c₁ c₂ α₁ α₂ : ℝ} (hc : c₁ ≤ c₂) (hα : α₁ ≤ α₂)
    (hG : IsPairDiverseOneSide G c₂ α₁) : IsPairDiverseOneSide G c₁ α₂ := by
  intro u w hne hord hdiv P hP_ne hP_disj hP_deg
  have hdiv' : α₁ * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G u w).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans hdiv
  have hcmul : c₁ * (Fintype.card V₂ : ℝ) ≤ c₂ * (Fintype.card V₂ : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  exact hG u w hne hord hdiv' P hP_ne hP_disj fun q hq ↦
    (hP_deg q hq).imp (fun h1 ↦ h1.trans hcmul) (fun h2 ↦ h2.trans hcmul)

/-- Two-sided `(c, α)`-pair-diversity: `G` satisfies `IsPairDiverseOneSide` on both parts
`V₁` and `V₂`. -/
@[expose] def IsPairDiverse {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) : Prop :=
  IsPairDiverseOneSide G c α ∧ IsPairDiverseOneSide (bipartiteSwap G) c α

/-- Definitional unfolding of `IsPairDiverse`. -/
theorem isPairDiverse_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) :
    IsPairDiverse G c α =
      (IsPairDiverseOneSide G c α ∧ IsPairDiverseOneSide (bipartiteSwap G) c α) := rfl

/-- Logical characterization of `IsPairDiverse`. -/
theorem isPairDiverse_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) :
    IsPairDiverse G c α ↔
      IsPairDiverseOneSide G c α ∧ IsPairDiverseOneSide (bipartiteSwap G) c α := Iff.rfl

/-- Monotonicity of `IsPairDiverse`: decreasing `c` and increasing `α` preserves pair
diversity. -/
theorem IsPairDiverse.mono {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c₁ c₂ α₁ α₂ : ℝ} (hc : c₁ ≤ c₂) (hα : α₁ ≤ α₂)
    (hG : IsPairDiverse G c₂ α₁) : IsPairDiverse G c₁ α₂ :=
  ⟨hG.1.mono hc hα, hG.2.mono hc hα⟩

/-- `IsPairDiverse` is invariant under swapping the two vertex parts. -/
theorem isPairDiverse_bipartiteSwap_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (c α : ℝ) :
    IsPairDiverse (bipartiteSwap G) c α ↔ IsPairDiverse G c α := by
  simp only [isPairDiverse_iff, bipartiteSwap_bipartiteSwap, and_comm]

/-- Swapping the two vertex parts preserves `IsPairDiverse`. -/
theorem IsPairDiverse.bipartiteSwap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {c α : ℝ} (hG : IsPairDiverse G c α) :
    IsPairDiverse (bipartiteSwap G) c α :=
  (isPairDiverse_bipartiteSwap_iff G c α).mpr hG

end BipartiteDiversity

/-! ### 5. Diversity Properties of Rich Graphs (`\ref{rich-properties}`) -/

section RichProperties

private lemma rich_properties_one_of_le_deg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hε : 0 ≤ ε)
    (hG : IsBipartiteRichOneSide G δ ε) {v : V₁}
    (hv : (Fintype.card V₂ : ℝ) / 2 ≤ (bipDeg G Finset.univ v : ℝ))
    {S : Finset V₁}
    (hS : ∀ w ∈ S, ((bipDiv G v w).card : ℝ) ≤ (ε / 2) * (Fintype.card V₂ : ℝ)) :
    (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := by
  let W : Finset V₂ := bipNbr G Finset.univ v
  have hW_card : W.card = bipDeg G Finset.univ v := (bipDeg_def G Finset.univ v).symm
  have hW_ge : δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) := by
    rw [hW_card]
    calc δ * (Fintype.card V₂ : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
      _ = (Fintype.card V₂ : ℝ) / 2 := by ring
      _ ≤ (bipDeg G Finset.univ v : ℝ) := hv
  refine hG W hW_ge S fun w hw ↦ Or.inr ?_
  have hsub : bipNbr (bipartiteCompl G) W w ⊆ bipDiv G v w := by
    intro y hy
    rw [mem_bipNbr, bipartiteCompl_adj_inl_inr] at hy
    have hyv : G.Adj (Sum.inl v) (Sum.inr y) :=
      ((mem_bipNbr G Finset.univ v y).mp hy.1).2
    exact (mem_bipDiv G v w y).mpr (Or.inl ⟨hyv, hy.2⟩)
  have hdeg_le : (bipDeg (bipartiteCompl G) W w : ℝ) ≤ ((bipDiv G v w).card : ℝ) := by
    rw [bipDeg_def]
    exact_mod_cast Finset.card_le_card hsub
  calc (bipDeg (bipartiteCompl G) W w : ℝ)
    _ ≤ ((bipDiv G v w).card : ℝ) := hdeg_le
    _ ≤ (ε / 2) * (Fintype.card V₂ : ℝ) := hS w hw
    _ = ε * ((Fintype.card V₂ : ℝ) / 2) := by ring
    _ ≤ ε * (W.card : ℝ) := by
        rw [hW_card]
        exact mul_le_mul_of_nonneg_left hv hε

private lemma rich_properties_one_side {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hε : 0 ≤ ε)
    (hG : IsBipartiteRichOneSide G δ ε) :
    IsBipartiteDiverseOneSide G (ε / 2) := by
  intro v S hS
  have hsum : bipDeg G Finset.univ v + bipDeg (bipartiteCompl G) Finset.univ v =
      Fintype.card V₂ := by
    rw [bipDeg_bipartiteCompl, Finset.card_univ]
    have hle : bipDeg G Finset.univ v ≤ Fintype.card V₂ := by
      simpa using bipDeg_le_card G Finset.univ v
    omega
  have hsum_real : (bipDeg G Finset.univ v : ℝ) +
      (bipDeg (bipartiteCompl G) Finset.univ v : ℝ) = (Fintype.card V₂ : ℝ) := by
    exact_mod_cast hsum
  rcases le_or_gt ((Fintype.card V₂ : ℝ) / 2) (bipDeg G Finset.univ v : ℝ) with hv | hv
  · exact rich_properties_one_of_le_deg hδ hε hG hv hS
  · have hv' : (Fintype.card V₂ : ℝ) / 2 ≤
        (bipDeg (bipartiteCompl G) Finset.univ v : ℝ) := by linarith
    refine rich_properties_one_of_le_deg hδ hε hG.bipartiteCompl hv' fun w hw ↦ ?_
    rw [bipDiv_bipartiteCompl]
    exact hS w hw

/-- **Rich Properties (i)** (`\ref{rich-properties}`): every `(δ, ε)`-bipartite-rich graph with
`δ ≤ 1 / 2` and `0 ≤ ε` is `(ε / 2)`-bipartite-diverse. -/
theorem rich_properties_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hε : 0 ≤ ε)
    (hG : IsBipartiteRich G δ ε) :
    IsBipartiteDiverse G (ε / 2) :=
  ⟨rich_properties_one_side hδ hε hG.1, rich_properties_one_side hδ hε hG.2⟩

private lemma rich_properties_two_side {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε α : ℝ} (hε : 0 ≤ ε) (hα : 2 * δ ≤ α)
    (hG : IsBipartiteRichOneSide G δ ε) :
    IsPairDiverseOneSide G (α * ε / 2) α := by
  intro u w _ _ hdiv P _ hP_disj hP_deg
  let W : Finset V₂ := bipDivb G u w
  have hdiv_le : ((bipDiv G u w).card : ℝ) ≤ 2 * (W.card : ℝ) := by
    exact_mod_cast card_bipDiv_le_two_mul_card_bipDivb G u w
  have hW_half : (α / 2) * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) := by linarith
  have hW_δ : δ * (Fintype.card V₂ : ℝ) ≤ (W.card : ℝ) := by
    have hmul : δ * (Fintype.card V₂ : ℝ) ≤ (α / 2) * (Fintype.card V₂ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact hmul.trans hW_half
  let z : V₁ × V₁ → V₁ := fun q ↦
    if (bipDeg (bipartiteCompl G) W q.1 : ℝ) ≤ (α * ε / 2) * (Fintype.card V₂ : ℝ)
    then q.1 else q.2
  have hz_deg : ∀ q ∈ P,
      (bipDeg (bipartiteCompl G) W (z q) : ℝ) ≤ (α * ε / 2) * (Fintype.card V₂ : ℝ) := by
    intro q hq
    dsimp [z]
    split_ifs with h
    · exact h
    · rcases hP_deg q hq with h1 | h2
      · exact absurd h1 h
      · exact h2
  have hz_mem : ∀ q, z q = q.1 ∨ z q = q.2 := fun q ↦ by
    dsimp [z]; split_ifs <;> simp
  have hz_inj : Set.InjOn z P := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hdisj := hP_disj hq₁ hq₂ hne
    rcases hz_mem q₁ with h1 | h1 <;> rcases hz_mem q₂ with h2 | h2
    · exact hdisj.1 (h1.symm.trans (heq.trans h2))
    · exact hdisj.2.1 (h1.symm.trans (heq.trans h2))
    · exact hdisj.2.2.1 (h1.symm.trans (heq.trans h2))
    · exact hdisj.2.2.2 (h1.symm.trans (heq.trans h2))
  classical
  let S : Finset V₁ := P.image z
  have hS_card : S.card = P.card := Finset.card_image_of_injOn hz_inj
  have hS_rich : (S.card : ℝ) ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 5) := by
    refine hG W hW_δ S fun v hv ↦ Or.inr ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    calc (bipDeg (bipartiteCompl G) W (z q) : ℝ)
      _ ≤ (α * ε / 2) * (Fintype.card V₂ : ℝ) := hz_deg q hq
      _ = ε * ((α / 2) * (Fintype.card V₂ : ℝ)) := by ring
      _ ≤ ε * (W.card : ℝ) := mul_le_mul_of_nonneg_left hW_half hε
  simpa [hS_card] using hS_rich

/-- **Rich Properties (ii)** (`\ref{rich-properties}`): every `(δ, ε)`-bipartite-rich graph with
`0 ≤ ε` is `(α * ε / 2, α)`-pair-diverse for all `α ≥ 2 * δ`. -/
theorem rich_properties_two {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hε : 0 ≤ ε)
    (hG : IsBipartiteRich G δ ε) :
    ∀ {α : ℝ}, 2 * δ ≤ α → IsPairDiverse G (α * ε / 2) α := by
  intro α hα
  exact ⟨rich_properties_two_side hε hα hG.1, rich_properties_two_side hε hα hG.2⟩

/-- **Rich Properties** (`\ref{rich-properties}`): every `(δ, ε)`-bipartite-rich graph with
`δ ≤ 1 / 2` and `0 ≤ ε` is `(ε / 2)`-bipartite-diverse and `(α * ε / 2, α)`-pair-diverse for
all `α ≥ 2 * δ`. -/
theorem rich_properties {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hε : 0 ≤ ε)
    (hG : IsBipartiteRich G δ ε) :
    IsBipartiteDiverse G (ε / 2) ∧ ∀ {α : ℝ}, 2 * δ ≤ α → IsPairDiverse G (α * ε / 2) α :=
  ⟨rich_properties_one hδ hε hG, rich_properties_two hε hG⟩

end RichProperties

end Papers.arxiv_2207_12874
