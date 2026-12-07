module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Xu, Zixiang Xu, Gennian Ge, Min-Qian
   Liu, "A generic framework for coded caching and distributed computation schemes",
   arXiv:2209.04647 (v1), https://arxiv.org/abs/2209.04647. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04647.RainbowFramework

/-!
# Existing Coded Caching Schemes under the Generalized Rainbow Framework

This module formalizes Section IV of Min Xu, Zixiang Xu, Gennian Ge,
and Min-Qian Liu, *"A generic framework for coded caching and distributed computation schemes"*
(`arXiv:2209.04647v1`), under standard Lean axioms:

1. **Placement Delivery Arrays (PDAs) and strong edge coloring** (Section IV.A, lines 270--299):
   - Formal definition of a $(K, F, Z)$ Placement Delivery Array (`IsPlacementDeliveryArray Z P`);
   - Strong edge coloring of a bipartite graph (`IsBipartiteStrongEdgeColoring E φ`) and the two
     rainbow conditions on edge subsets `Ĉ = E ⊆ 𝒜 × ℬ` (`IsPDARainbowEdgeColoring E φ`,
     lines 287--288);
   - **Theorem IV.1 (Yan et al. 2018, lines 273--279)**: An $F \times K$ array $P$ is a PDA if
     and only if every user vertex in $\mathcal{K}$ has constant degree $F - Z$ and the induced
     edge coloring is a strong edge coloring;
   - **Theorem IV.2 (lines 292--294) & Remark IV.1 (lines 296--298)**: Every PDA scheme is
     represented by a rainbow scheme (`pdaToRainbowScheme`) satisfying `IsRainbowColoring`, with
     `deliveryCount ≤ activeColors.card` ($m \le |\Phi|$).
2. **Construction from the union of disjoint subsets** (Section IV.B, lines 301--340):
   - **Definition IV.1 (lines 305--322)**: `disjointSubsetScheme n a b Φ` with
     $\mathcal{A} = \binom{[n]}{a}$, $\mathcal{B} = \binom{[n]}{b}$, and
     $\hat{\mathcal{C}} = \binom{[n]}{a+b}$;
   - **Lemma IV.1 (lines 329--336)**: any coloring $\Phi$ of $\binom{[n]}{a+b}$ satisfying the
     intersection-size condition ($|C_1 \cap C_2| \ge a \implies \Phi(C_1) \ne \Phi(C_2)$ for
     $C_1 \ne C_2$) and the 3-set union condition ($C_1 \subseteq C_2 \cup C_3 \implies$ distinct
     colors) yields a valid `IsRainbowColoring`;
   - **Remark IV.2 (lines 338--340)**: the trivial injective coloring satisfies Lemma IV.1 and
     achieves $(K, F) = (\binom{n}{a}, \binom{n}{b})$ with $|\hat{\mathcal{C}}| = \binom{n}{a+b}$.
3. **Ali--Niesen scheme** (Section IV.C, lines 342--353):
   - **Lemma IV.2 (lines 346--353)**: any coloring $\Phi$ of $\binom{[n]}{t+1}$ satisfying
     non-disjoint distinctness and 3-set union rainbowness yields a valid `IsRainbowColoring` for
     the Maddah-Ali--Niesen rainbow scheme (`aliNiesenScheme n t Φ`), and the trivial coloring
     attains rate $\binom{n}{t+1} / \binom{n}{t} = (n - t) / (t + 1)$.
4. **Tang--Ramamoorthy linear block code scheme** (Section IV.D, lines 357--406):
   - **Definition IV.2 (lines 367--371) and Equation (1) (line 375)**: pair-set cardinality
     `card_insert_codewordPairSet` for any codeword and pairwise intersection cardinality
     `|C_i ∩ C_j| = n` (`card_inter_tangRamamoorthyMemberSet`) given codewords agreeing with `s`
     off coordinates `i` and `j`;
   - **Example IV.1 (lines 381--406)**: concrete verification of the $(q = 2, k = 2, n = 3)$ scheme
     with generator matrix $G = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}$ over
     `ZMod 2`, proving unique codeword completion off any single coordinate
     (`example41_codewords_eq_vecMul`), `IsRainbowColoring` and pairwise intersection size `n = 3`
     (`isRainbowColoring_example41Scheme`), and $(K, F, M/N, R) = (6, 4, 1/2, 1)$ with 4 color
     classes of size 3 (`example41_parameters`).

## Main declarations

- `Papers.«arxiv-2209.04647».IsPlacementDeliveryArray`,
  `Papers.«arxiv-2209.04647».IsBipartiteStrongEdgeColoring`,
  `Papers.«arxiv-2209.04647».IsPDARainbowEdgeColoring`,
  `Papers.«arxiv-2209.04647».isPlacementDeliveryArray_iff_strongEdgeColoring`,
  `Papers.«arxiv-2209.04647».isBipartiteStrongEdgeColoring_iff_isPDARainbowEdgeColoring`,
  `Papers.«arxiv-2209.04647».pdaToRainbowScheme`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_pdaToRainbowScheme`,
  `Papers.«arxiv-2209.04647».deliveryCount_pdaToRainbowScheme_le`
- `Papers.«arxiv-2209.04647».disjointSubsetScheme`,
  `Papers.«arxiv-2209.04647».IsDisjointSubsetProperColoring`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_disjointSubsetScheme`,
  `Papers.«arxiv-2209.04647».isDisjointSubsetProperColoring_id`
- `Papers.«arxiv-2209.04647».aliNiesenScheme`,
  `Papers.«arxiv-2209.04647».IsAliNiesenProperColoring`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_aliNiesenScheme`,
  `Papers.«arxiv-2209.04647».aliNiesen_trivial_rate_eq`,
  `Papers.«arxiv-2209.04647».isAliNiesenProperColoring_const_zero_not_isRainbowColoring`
- `Papers.«arxiv-2209.04647».codewordPairSet`,
  `Papers.«arxiv-2209.04647».tangRamamoorthyMemberSet`,
  `Papers.«arxiv-2209.04647».card_inter_tangRamamoorthyMemberSet`,
  `Papers.«arxiv-2209.04647».example41Generator`,
  `Papers.«arxiv-2209.04647».example41Scheme`,
  `Papers.«arxiv-2209.04647».isRainbowColoring_example41Scheme`,
  `Papers.«arxiv-2209.04647».example41_parameters`

## Source correspondence

- `main.tex` (`arXiv:2209.04647v1`):
  - Theorem IV.1 (Yan et al. 2018, lines 273--279):
    `isPlacementDeliveryArray_iff_strongEdgeColoring`.
  - Lines 285--291 & Theorem IV.2 (lines 292--294) & Remark IV.1 (lines 296--298):
    `isBipartiteStrongEdgeColoring_iff_isPDARainbowEdgeColoring`, `pdaToRainbowScheme`,
    `isRainbowColoring_pdaToRainbowScheme`, `deliveryCount_pdaToRainbowScheme_le`.
  - Definition IV.1 (lines 305--322), Lemma IV.1 (lines 329--336), & Remark IV.2 (lines 338--340):
    `disjointSubsetScheme`, `IsDisjointSubsetProperColoring`,
    `isRainbowColoring_disjointSubsetScheme`, `isDisjointSubsetProperColoring_id`.
  - Lemma IV.2 (lines 346--353): `aliNiesenScheme`, `IsAliNiesenProperColoring`,
    `isRainbowColoring_aliNiesenScheme`, `aliNiesen_trivial_rate_eq`,
    `isAliNiesenProperColoring_const_zero_not_isRainbowColoring`.
  - Definition IV.2 (lines 369--371), Equation (1) (line 375), & Example IV.1
    (lines 381--406): `codewordPairSet`, `tangRamamoorthyMemberSet`,
    `card_inter_tangRamamoorthyMemberSet`, `example41Generator`, `example41Scheme`,
    `isRainbowColoring_example41Scheme`, `example41_parameters`.
-/

public section

namespace Papers.arxiv_2209_04647

open Finset

/-! ### 1. All PDA Schemes Are Rainbow Schemes (Section IV.A, Theorems IV.1 & IV.2) -/

section PDASchemes

/-- An `ℱ × 𝒦` array `P : ℱ → 𝒦 → Option κ` (where `none` represents `*` and `some c` represents
color `c ∈ κ`) is a **Placement Delivery Array (PDA)** with cache parameter `Z` (Yan et al.,
Section IV.A, lines 270--279) if:
1. every user column `k ∈ 𝒦` contains `Z` star (`none`) entries, and
2. whenever two distinct entries `(f₁, k₁) ≠ (f₂, k₂)` share the same non-star color
   `P f₁ k₁ = some c` and `P f₂ k₂ = some c`, we have `f₁ ≠ f₂`, `k₁ ≠ k₂`, `P f₁ k₂ = none`, and
   `P f₂ k₁ = none`. -/
@[expose] def IsPlacementDeliveryArray {𝒦 ℱ κ : Type*} [Fintype ℱ] (Z : ℕ)
    (P : ℱ → 𝒦 → Option κ) : Prop :=
  (∀ k : 𝒦, (Finset.univ.filter (fun f : ℱ ↦ P f k = none)).card = Z) ∧
    ∀ ⦃f₁ f₂ : ℱ⦄ ⦃k₁ k₂ : 𝒦⦄ ⦃c : κ⦄,
      P f₁ k₁ = some c → P f₂ k₂ = some c → (f₁, k₁) ≠ (f₂, k₂) →
        f₁ ≠ f₂ ∧ k₁ ≠ k₂ ∧ P f₁ k₂ = none ∧ P f₂ k₁ = none

lemma isPlacementDeliveryArray_def {𝒦 ℱ κ : Type*} [Fintype ℱ] (Z : ℕ) (P : ℱ → 𝒦 → Option κ) :
    IsPlacementDeliveryArray Z P =
      ((∀ k : 𝒦, (Finset.univ.filter (fun f : ℱ ↦ P f k = none)).card = Z) ∧
        ∀ ⦃f₁ f₂ : ℱ⦄ ⦃k₁ k₂ : 𝒦⦄ ⦃c : κ⦄,
          P f₁ k₁ = some c → P f₂ k₂ = some c → (f₁, k₁) ≠ (f₂, k₂) →
            f₁ ≠ f₂ ∧ k₁ ≠ k₂ ∧ P f₁ k₂ = none ∧ P f₂ k₁ = none) := rfl

/-- The set of non-star edges `ℰ = {(k, f) ∈ 𝒦 × ℱ | P f k ≠ none}` of the bipartite graph
associated to an array `P : ℱ → 𝒦 → Option κ` (Section IV.A, line 281). -/
@[expose] def pdaEdges {𝒦 ℱ κ : Type*} [Fintype 𝒦] [Fintype ℱ]
    (P : ℱ → 𝒦 → Option κ) : Finset (𝒦 × ℱ) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e : 𝒦 × ℱ ↦ (P e.2 e.1).isSome)

lemma pdaEdges_def {𝒦 ℱ κ : Type*} [Fintype 𝒦] [Fintype ℱ] (P : ℱ → 𝒦 → Option κ) :
    pdaEdges P = (Finset.univ ×ˢ Finset.univ).filter (fun e : 𝒦 × ℱ ↦ (P e.2 e.1).isSome) := rfl

@[simp, grind =]
lemma mem_pdaEdges_iff {𝒦 ℱ κ : Type*} [Fintype 𝒦] [Fintype ℱ]
    (P : ℱ → 𝒦 → Option κ) (e : 𝒦 × ℱ) :
    e ∈ pdaEdges P ↔ (P e.2 e.1).isSome := by
  simp [pdaEdges_def]

/-- A coloring `φ : 𝒦 × ℱ → κ` of a bipartite edge set `ℰ ⊆ 𝒦 × ℱ` is a **strong edge coloring**
(Section IV.A, line 271) if any two distinct edges `e₁ ≠ e₂ ∈ ℰ` with `φ e₁ = φ e₂` are neither
adjacent (`e₁.1 ≠ e₂.1` and `e₁.2 ≠ e₂.2`) nor connected by another edge in `ℰ`
(`(e₁.1, e₂.2) ∉ ℰ` and `(e₂.1, e₁.2) ∉ ℰ`). -/
@[expose] def IsBipartiteStrongEdgeColoring {𝒦 ℱ κ : Type*} (ℰ : Finset (𝒦 × ℱ))
    (φ : 𝒦 × ℱ → κ) : Prop :=
  ∀ ⦃e₁ e₂ : 𝒦 × ℱ⦄, e₁ ∈ ℰ → e₂ ∈ ℰ → φ e₁ = φ e₂ → e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧ (e₁.1, e₂.2) ∉ ℰ ∧ (e₂.1, e₁.2) ∉ ℰ

lemma isBipartiteStrongEdgeColoring_def {𝒦 ℱ κ : Type*} (ℰ : Finset (𝒦 × ℱ)) (φ : 𝒦 × ℱ → κ) :
    IsBipartiteStrongEdgeColoring ℰ φ =
      (∀ ⦃e₁ e₂ : 𝒦 × ℱ⦄, e₁ ∈ ℰ → e₂ ∈ ℰ → φ e₁ = φ e₂ → e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧ (e₁.1, e₂.2) ∉ ℰ ∧ (e₂.1, e₁.2) ∉ ℰ) := rfl

/-- The two rainbow edge-coloring conditions on `Ĉ = ℰ ⊆ 𝒦 × ℱ` from Section IV.A (lines 286--289):
1. if `e₁ ≠ e₂ ∈ ℰ` and `e₁.1 = e₂.1` or `e₁.2 = e₂.2`, then `φ e₁ ≠ φ e₂`;
2. if `e₁, e₂, e₃ ∈ ℰ` are pairwise distinct edges with `|{e₁.1, e₂.1, e₃.1}| ≤ 2` and
   `|{e₁.2, e₂.2, e₃.2}| ≤ 2`, then `e₁, e₂, e₃` are rainbow (receive pairwise distinct colors). -/
def IsPDARainbowEdgeColoring {𝒦 ℱ κ : Type*} [DecidableEq 𝒦] [DecidableEq ℱ]
    (ℰ : Finset (𝒦 × ℱ)) (φ : 𝒦 × ℱ → κ) : Prop :=
  (∀ ⦃e₁ e₂ : 𝒦 × ℱ⦄, e₁ ∈ ℰ → e₂ ∈ ℰ → e₁ ≠ e₂ → (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → φ e₁ ≠ φ e₂) ∧
    ∀ ⦃e₁ e₂ e₃ : 𝒦 × ℱ⦄, e₁ ∈ ℰ → e₂ ∈ ℰ → e₃ ∈ ℰ →
      e₁ ≠ e₂ → e₂ ≠ e₃ → e₁ ≠ e₃ →
      ({e₁.1, e₂.1, e₃.1} : Finset 𝒦).card ≤ 2 →
      ({e₁.2, e₂.2, e₃.2} : Finset ℱ).card ≤ 2 →
      φ e₁ ≠ φ e₂ ∧ φ e₂ ≠ φ e₃ ∧ φ e₁ ≠ φ e₃

/-- Equivalence of `IsBipartiteStrongEdgeColoring` and `IsPDARainbowEdgeColoring` (Section IV.A,
lines 291--292: "In fact, any strong edge coloring function satisfies above conditions. It is easy
to check that the first condition means that any two edges with the same color are not adjacent and
the second condition is equivalent to that any two edges with the same color cannot be connected by
another edge"). -/
theorem isBipartiteStrongEdgeColoring_iff_isPDARainbowEdgeColoring
    {𝒦 ℱ κ : Type*} [DecidableEq 𝒦] [DecidableEq ℱ]
    (ℰ : Finset (𝒦 × ℱ)) (φ : 𝒦 × ℱ → κ) :
    IsBipartiteStrongEdgeColoring ℰ φ ↔ IsPDARainbowEdgeColoring ℰ φ := by
  constructor
  · intro hstrong
    refine ⟨fun e₁ e₂ he₁ he₂ hne hadj hcol ↦ ?_,
      fun e₁ e₂ e₃ he₁ he₂ he₃ h12 h23 h13 hA hB ↦ ?_⟩
    · have h := hstrong he₁ he₂ hcol hne
      rcases hadj with ha | hb
      · exact h.1 ha
      · exact h.2.1 hb
    · have hno : ∀ ⦃u v w : 𝒦 × ℱ⦄, u ∈ ℰ → v ∈ ℰ → w ∈ ℰ →
          u ≠ v → v ≠ w → u ≠ w →
          ({u.1, v.1, w.1} : Finset 𝒦).card ≤ 2 →
          ({u.2, v.2, w.2} : Finset ℱ).card ≤ 2 → φ u ≠ φ v := by
        intro u v w hu hv hw huv hvw huw hcardA hcardB hcol
        have h := hstrong hu hv hcol huv
        have hwA : w.1 = u.1 ∨ w.1 = v.1 := by
          by_contra hnot
          push Not at hnot
          have h3 : ({u.1, v.1, w.1} : Finset 𝒦).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hnot.2.symm]
            · simp [h.1, hnot.1.symm]
          omega
        have hwB : w.2 = u.2 ∨ w.2 = v.2 := by
          by_contra hnot
          push Not at hnot
          have h3 : ({u.2, v.2, w.2} : Finset ℱ).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hnot.2.symm]
            · simp [h.2.1, hnot.1.symm]
          omega
        rcases hwA with ha | ha <;> rcases hwB with hb | hb
        · exact huw (Prod.ext ha.symm hb.symm)
        · have hw_eq : w = (u.1, v.2) := Prod.ext ha hb
          exact h.2.2.1 (hw_eq ▸ hw)
        · have hw_eq : w = (v.1, u.2) := Prod.ext ha hb
          exact h.2.2.2 (hw_eq ▸ hw)
        · exact hvw (Prod.ext ha.symm hb.symm)
      refine ⟨hno he₁ he₂ he₃ h12 h23 h13 hA hB, ?_, ?_⟩
      · have hA' : ({e₂.1, e₃.1, e₁.1} : Finset 𝒦).card ≤ 2 := by
          convert hA using 2; ext x; simp [or_comm, or_left_comm]
        have hB' : ({e₂.2, e₃.2, e₁.2} : Finset ℱ).card ≤ 2 := by
          convert hB using 2; ext x; simp [or_comm, or_left_comm]
        exact hno he₂ he₃ he₁ h23 h13.symm h12.symm hA' hB'
      · have hA' : ({e₁.1, e₃.1, e₂.1} : Finset 𝒦).card ≤ 2 := by
          convert hA using 2; ext x; simp [or_comm]
        have hB' : ({e₁.2, e₃.2, e₂.2} : Finset ℱ).card ≤ 2 := by
          convert hB using 2; ext x; simp [or_comm]
        exact hno he₁ he₃ he₂ h13 h23.symm h12 hA' hB'
  · rintro ⟨h1, h2⟩ e₁ e₂ he₁ he₂ hcol hne
    have ha : e₁.1 ≠ e₂.1 := fun h ↦ h1 he₁ he₂ hne (.inl h) hcol
    have hb : e₁.2 ≠ e₂.2 := fun h ↦ h1 he₁ he₂ hne (.inr h) hcol
    refine ⟨ha, hb, fun he₃ ↦ ?_, fun he₃ ↦ ?_⟩
    · have h13 : e₁ ≠ (e₁.1, e₂.2) := fun h ↦ hb (Prod.ext_iff.mp h).2
      have h23 : e₂ ≠ (e₁.1, e₂.2) := fun h ↦ ha (Prod.ext_iff.mp h).1.symm
      have hA : ({e₁.1, e₂.1, (e₁.1, e₂.2).1} : Finset 𝒦).card ≤ 2 := by
        change ({e₁.1, e₂.1, e₁.1} : Finset 𝒦).card ≤ 2
        have hset : ({e₁.1, e₂.1, e₁.1} : Finset 𝒦) = {e₁.1, e₂.1} := by ext x; simp [or_comm]
        rw [hset]; exact card_le_two
      have hB : ({e₁.2, e₂.2, (e₁.1, e₂.2).2} : Finset ℱ).card ≤ 2 := by
        change ({e₁.2, e₂.2, e₂.2} : Finset ℱ).card ≤ 2
        have hset : ({e₁.2, e₂.2, e₂.2} : Finset ℱ) = {e₁.2, e₂.2} := by ext x; simp
        rw [hset]; exact card_le_two
      exact (h2 he₁ he₂ he₃ hne h23 h13 hA hB).1 hcol
    · have h13 : e₁ ≠ (e₂.1, e₁.2) := fun h ↦ ha (Prod.ext_iff.mp h).1
      have h23 : e₂ ≠ (e₂.1, e₁.2) := fun h ↦ hb (Prod.ext_iff.mp h).2.symm
      have hA : ({e₁.1, e₂.1, (e₂.1, e₁.2).1} : Finset 𝒦).card ≤ 2 := by
        change ({e₁.1, e₂.1, e₂.1} : Finset 𝒦).card ≤ 2
        have hset : ({e₁.1, e₂.1, e₂.1} : Finset 𝒦) = {e₁.1, e₂.1} := by ext x; simp
        rw [hset]; exact card_le_two
      have hB : ({e₁.2, e₂.2, (e₂.1, e₁.2).2} : Finset ℱ).card ≤ 2 := by
        change ({e₁.2, e₂.2, e₁.2} : Finset ℱ).card ≤ 2
        have hset : ({e₁.2, e₂.2, e₁.2} : Finset ℱ) = {e₁.2, e₂.2} := by ext x; simp [or_comm]
        rw [hset]; exact card_le_two
      exact (h2 he₁ he₂ he₃ hne h23 h13 hA hB).1 hcol

/-- **Theorem IV.1 (Yan et al. 2018, lines 273--279)**:
An `ℱ × 𝒦` array `P : ℱ → 𝒦 → Option κ` (whose non-star entries `(k, f) ∈ pdaEdges P` are
colored by `φ(k, f)`) is a `(K, F, Z)` Placement Delivery Array if and only if:
1. every user vertex `k ∈ 𝒦` has constant degree `Fintype.card ℱ - Z` in `pdaEdges P` (with
   `Z ≤ Fintype.card ℱ`), and
2. `φ` is a strong edge coloring of `pdaEdges P`. -/
theorem isPlacementDeliveryArray_iff_strongEdgeColoring
    {𝒦 ℱ κ : Type*} [Fintype 𝒦] [Fintype ℱ] [DecidableEq 𝒦] [DecidableEq ℱ]
    (Z : ℕ) (hZ : Z ≤ Fintype.card ℱ)
    (P : ℱ → 𝒦 → Option κ) (φ : 𝒦 × ℱ → κ)
    (hφ : ∀ (k : 𝒦) (f : ℱ) (c : κ), P f k = some c ↔ (k, f) ∈ pdaEdges P ∧ φ (k, f) = c) :
    IsPlacementDeliveryArray Z P ↔
      (∀ k : 𝒦, (Finset.univ.filter (fun f : ℱ ↦ (k, f) ∈ pdaEdges P)).card =
        Fintype.card ℱ - Z) ∧
      IsBipartiteStrongEdgeColoring (pdaEdges P) φ := by
  have hdeg_iff : (∀ k : 𝒦, (Finset.univ.filter (fun f : ℱ ↦ P f k = none)).card = Z) ↔
      ∀ k : 𝒦, (Finset.univ.filter (fun f : ℱ ↦ (k, f) ∈ pdaEdges P)).card =
        Fintype.card ℱ - Z := by
    refine forall_congr' (fun k ↦ ?_)
    have hpart : (Finset.univ.filter (fun f : ℱ ↦ (P f k).isSome)).card +
        (Finset.univ.filter (fun f : ℱ ↦ ¬ (P f k).isSome)).card = Fintype.card ℱ := by
      rw [card_filter_add_card_filter_not, card_univ]
    have hnone : Finset.univ.filter (fun f : ℱ ↦ ¬ (P f k).isSome) =
        Finset.univ.filter (fun f : ℱ ↦ P f k = none) := by
      ext f; simp
    have hsome : Finset.univ.filter (fun f : ℱ ↦ (k, f) ∈ pdaEdges P) =
        Finset.univ.filter (fun f : ℱ ↦ (P f k).isSome) := by
      ext f; simp
    rw [hnone, ← hsome] at hpart
    omega
  rw [isPlacementDeliveryArray_def, hdeg_iff]
  refine and_congr_right' ⟨fun hpda e₁ e₂ he₁ he₂ hcol hne ↦ ?_,
    fun hstrong f₁ f₂ k₁ k₂ c hc₁ hc₂ hne ↦ ?_⟩
  · have hc₁ : P e₁.2 e₁.1 = some (φ e₁) := (hφ e₁.1 e₁.2 (φ e₁)).mpr ⟨he₁, rfl⟩
    have hc₂ : P e₂.2 e₂.1 = some (φ e₁) := (hφ e₂.1 e₂.2 (φ e₁)).mpr ⟨he₂, hcol.symm⟩
    have hne' : (e₁.2, e₁.1) ≠ (e₂.2, e₂.1) := fun h ↦
      hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    rcases hpda hc₁ hc₂ hne' with ⟨hf, hk, hn1, hn2⟩
    refine ⟨hk, hf, ?_, ?_⟩
    · simp [mem_pdaEdges_iff, hn2]
    · simp [mem_pdaEdges_iff, hn1]
  · rcases (hφ k₁ f₁ c).mp hc₁ with ⟨he₁, hφ₁⟩
    rcases (hφ k₂ f₂ c).mp hc₂ with ⟨he₂, hφ₂⟩
    have hne' : (k₁, f₁) ≠ (k₂, f₂) := fun h ↦
      hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    rcases hstrong he₁ he₂ (hφ₁.trans hφ₂.symm) hne' with ⟨hk, hf, hn1, hn2⟩
    refine ⟨hf, hk, ?_, ?_⟩
    · simpa [mem_pdaEdges_iff] using hn2
    · simpa [mem_pdaEdges_iff] using hn1

/-- Representation of an edge-colored bipartite PDA graph `(ℰ, φ)` as a `GeneralizedRainbowScheme`
with `𝒜 = 𝒦`, `ℬ = ℱ`, Cartesian product operation `op a b = (a, b)`, `Ĉ = ℰ`, and `Φ = φ`
(Section IV.A, lines 281--291). -/
def pdaToRainbowScheme {𝒦 ℱ κ : Type*} [DecidableEq 𝒦] [DecidableEq ℱ]
    (ℰ : Finset (𝒦 × ℱ)) (φ : 𝒦 × ℱ → κ) :
    GeneralizedRainbowScheme 𝒦 ℱ (𝒦 × ℱ) κ where
  op a b := (a, b)
  coloredSet := ℰ
  pairColor := φ

/-- **Theorem IV.2 (lines 292--294)**: Any PDA scheme (given by a strong edge coloring `φ` of
`ℰ ⊆ 𝒦 × ℱ`) is represented by `pdaToRainbowScheme ℰ φ` as a valid rainbow scheme satisfying
`IsRainbowColoring`. -/
theorem isRainbowColoring_pdaToRainbowScheme
    {𝒦 ℱ κ : Type*} [DecidableEq 𝒦] [DecidableEq ℱ]
    {ℰ : Finset (𝒦 × ℱ)} {φ : 𝒦 × ℱ → κ}
    (hstrong : IsBipartiteStrongEdgeColoring ℰ φ) :
    (pdaToRainbowScheme ℰ φ).IsRainbowColoring := by
  intro p₁ p₂ hp₁ hp₂ hcol hne
  exact (hstrong hp₁ hp₂ hcol hne).2.2.1

/-- **Remark IV.1 (lines 296--298)**: Taking the local color count `m = deliveryCount` into
consideration never exceeds the total number of colors `|Φ| = activeColors.card` of the PDA
scheme. -/
theorem deliveryCount_pdaToRainbowScheme_le
    {𝒦 ℱ κ : Type*} [Fintype 𝒦] [Fintype ℱ] [DecidableEq 𝒦] [DecidableEq ℱ] [DecidableEq κ]
    (ℰ : Finset (𝒦 × ℱ)) (φ : 𝒦 × ℱ → κ) :
    (pdaToRainbowScheme ℰ φ).deliveryCount ≤ (pdaToRainbowScheme ℰ φ).activeColors.card := by
  rw [GeneralizedRainbowScheme.deliveryCount_def, max_le_iff]
  refine ⟨?_, Nat.sub_le _ _⟩
  rw [GeneralizedRainbowScheme.maxLocalColorCount_def]
  split_ifs with hne
  · refine sup'_le hne _ (fun p _ ↦ ?_)
    exact card_le_card ((pdaToRainbowScheme ℰ φ).localColors_subset_activeColors p.1)
  · exact Nat.zero_le _

end PDASchemes

/-! ### 2. Disjoint-Subset Union Construction (Section IV.B, Definition IV.1 & Lemma IV.1) -/

section DisjointSubsets

/-- The collection `binom([n], k) = (Icc 1 n).powersetCard k` of all `k`-element subsets of
`[n] = Icc 1 n`. -/
@[expose] def nSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powersetCard k

lemma nSubsets_def (n k : ℕ) :
    nSubsets n k = (Icc 1 n).powersetCard k := rfl

@[simp, grind =]
lemma mem_nSubsets_iff {n k : ℕ} {S : Finset ℕ} :
    S ∈ nSubsets n k ↔ S ⊆ Icc 1 n ∧ S.card = k :=
  mem_powersetCard

@[simp]
lemma card_nSubsets (n k : ℕ) :
    (nSubsets n k).card = n.choose k := by
  rw [nSubsets_def, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Definition IV.1 (lines 305--322)**: The disjoint-subset union rainbow scheme with
`𝒜 = binom([n], a)`, `ℬ = binom([n], b)`, set union operation `A ∪ B`, and colored set
`Ĉ = binom([n], a + b)`. -/
def disjointSubsetScheme {κ : Type*} (n a b : ℕ) (Φ : Finset ℕ → κ) :
    GeneralizedRainbowScheme
      {A : Finset ℕ // A ∈ nSubsets n a}
      {B : Finset ℕ // B ∈ nSubsets n b}
      (Finset ℕ) κ :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun A B ↦ A.1 ∪ B.1) (nSubsets n (a + b)) Φ

/-- For `A ∈ binom([n], a)` and `B ∈ binom([n], b)`, `A ∪ B ∈ binom([n], a + b)` if and only if
`A` and `B` are disjoint. -/
theorem union_mem_nSubsets_add_iff {n a b : ℕ} {A B : Finset ℕ}
    (hA : A ∈ nSubsets n a) (hB : B ∈ nSubsets n b) :
    A ∪ B ∈ nSubsets n (a + b) ↔ Disjoint A B := by
  rcases mem_nSubsets_iff.mp hA with ⟨hA_sub, hA_card⟩
  rcases mem_nSubsets_iff.mp hB with ⟨hB_sub, hB_card⟩
  rw [mem_nSubsets_iff]
  refine ⟨fun ⟨_, hcard⟩ ↦ ?_, fun hdisj ↦ ⟨union_subset hA_sub hB_sub, ?_⟩⟩
  · rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have hinter := card_union_add_card_inter A B
    omega
  · rw [card_union_of_disjoint hdisj, hA_card, hB_card]

/-- The two proper coloring conditions of **Lemma IV.1 (lines 329--336)** on a coloring
`Φ : Finset ℕ → κ` of `Ĉ = binom([n], a + b)`:
1. if `C₁ ≠ C₂ ∈ Ĉ` and `|C₁ ∩ C₂| ≥ a`, then `Φ C₁ ≠ Φ C₂`;
2. if `C₁, C₂, C₃ ∈ Ĉ` are pairwise distinct and `C₁ ⊆ C₂ ∪ C₃`, then `C₁, C₂, C₃` receive
   pairwise distinct colors under `Φ`. -/
def IsDisjointSubsetProperColoring {κ : Type*} (n a b : ℕ) (Φ : Finset ℕ → κ) : Prop :=
  (∀ ⦃C₁ C₂ : Finset ℕ⦄, C₁ ∈ nSubsets n (a + b) → C₂ ∈ nSubsets n (a + b) →
    C₁ ≠ C₂ → a ≤ (C₁ ∩ C₂).card → Φ C₁ ≠ Φ C₂) ∧
  (∀ ⦃C₁ C₂ C₃ : Finset ℕ⦄,
    C₁ ∈ nSubsets n (a + b) → C₂ ∈ nSubsets n (a + b) → C₃ ∈ nSubsets n (a + b) →
    C₁ ≠ C₂ → C₂ ≠ C₃ → C₁ ≠ C₃ → C₁ ⊆ C₂ ∪ C₃ →
    Φ C₁ ≠ Φ C₂ ∧ Φ C₂ ≠ Φ C₃ ∧ Φ C₁ ≠ Φ C₃)

/-- **Lemma IV.1 (lines 329--336)**: If `0 < a < b` and `Φ` satisfies
`IsDisjointSubsetProperColoring n a b Φ`, then `disjointSubsetScheme n a b Φ` satisfies
`IsRainbowColoring` (implementing both decodability conditions of lines 325--326). -/
theorem isRainbowColoring_disjointSubsetScheme {κ : Type*} {n a b : ℕ} (hab : a < b)
    {Φ : Finset ℕ → κ} (hΦ : IsDisjointSubsetProperColoring n a b Φ) :
    (disjointSubsetScheme n a b Φ).IsRainbowColoring := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ hC₁ hC₂ hcol hne hC₃
  change A₁.1 ∪ B₁.1 ∈ nSubsets n (a + b) at hC₁
  change A₂.1 ∪ B₂.1 ∈ nSubsets n (a + b) at hC₂
  change Φ (A₁.1 ∪ B₁.1) = Φ (A₂.1 ∪ B₂.1) at hcol
  change A₁.1 ∪ B₂.1 ∈ nSubsets n (a + b) at hC₃
  have hdisj₁ : Disjoint A₁.1 B₁.1 := (union_mem_nSubsets_add_iff A₁.2 B₁.2).mp hC₁
  have hdisj₂ : Disjoint A₂.1 B₂.1 := (union_mem_nSubsets_add_iff A₂.2 B₂.2).mp hC₂
  have hA₁_card : A₁.1.card = a := (mem_nSubsets_iff.mp A₁.2).2
  have hB₂_card : B₂.1.card = b := (mem_nSubsets_iff.mp B₂.2).2
  have hC₁_ne_C₂ : A₁.1 ∪ B₁.1 ≠ A₂.1 ∪ B₂.1 := by
    intro hEq
    have hC₁_ne_C₃ : A₁.1 ∪ B₁.1 ≠ A₁.1 ∪ B₂.1 := by
      intro h13
      have hB₁_eq_B₂ : B₁.1 = B₂.1 := by
        have hdisj₃ : Disjoint A₁.1 B₂.1 := (union_mem_nSubsets_add_iff A₁.2 B₂.2).mp hC₃
        calc B₁.1 = (A₁.1 ∪ B₁.1) \ A₁.1 := (union_sdiff_cancel_left hdisj₁).symm
          _ = (A₁.1 ∪ B₂.1) \ A₁.1 := by rw [h13]
          _ = B₂.1 := union_sdiff_cancel_left hdisj₃
      have hA₁_eq_A₂ : A₁.1 = A₂.1 := by
        calc A₁.1 = (A₁.1 ∪ B₁.1) \ B₁.1 := (union_sdiff_cancel_right hdisj₁).symm
          _ = (A₂.1 ∪ B₂.1) \ B₂.1 := by rw [hEq, hB₁_eq_B₂]
          _ = A₂.1 := union_sdiff_cancel_right hdisj₂
      exact hne (Prod.ext (Subtype.ext hA₁_eq_A₂) (Subtype.ext hB₁_eq_B₂))
    by_cases hA : A₁ = A₂
    · subst hA
      have hB : B₁.1 = B₂.1 := by
        calc B₁.1 = (A₁.1 ∪ B₁.1) \ A₁.1 := (union_sdiff_cancel_left hdisj₁).symm
          _ = (A₁.1 ∪ B₂.1) \ A₁.1 := by rw [hEq]
          _ = B₂.1 := union_sdiff_cancel_left hdisj₂
      exact hne (Prod.ext rfl (Subtype.ext hB))
    · have hsub : A₁.1 ∪ B₂.1 ⊆ A₁.1 ∪ B₁.1 := by
        rw [hEq]; exact union_subset (by rw [← hEq]; exact subset_union_left) subset_union_right
      have hEq13 : A₁.1 ∪ B₂.1 = A₁.1 ∪ B₁.1 :=
        eq_of_subset_of_card_le hsub (by
          rw [(mem_nSubsets_iff.mp hC₁).2, (mem_nSubsets_iff.mp hC₃).2])
      exact hC₁_ne_C₃ hEq13.symm
  have hinter_lt_a : ((A₁.1 ∪ B₁.1) ∩ (A₂.1 ∪ B₂.1)).card < a := by
    by_contra hnot
    push Not at hnot
    exact hΦ.1 hC₁ hC₂ hC₁_ne_C₂ hnot hcol
  have hC₃_ne_C₁ : A₁.1 ∪ B₂.1 ≠ A₁.1 ∪ B₁.1 := by
    intro h31
    have hB₂_sub : B₂.1 ⊆ (A₁.1 ∪ B₁.1) ∩ (A₂.1 ∪ B₂.1) := by
      rw [← h31]
      exact subset_inter subset_union_right subset_union_right
    have := card_le_card hB₂_sub
    omega
  have hC₃_ne_C₂ : A₁.1 ∪ B₂.1 ≠ A₂.1 ∪ B₂.1 := by
    intro h32
    have hA₁_sub : A₁.1 ⊆ (A₁.1 ∪ B₁.1) ∩ (A₂.1 ∪ B₂.1) := by
      rw [← h32]
      exact subset_inter subset_union_left subset_union_left
    have := card_le_card hA₁_sub
    omega
  have hC₃_sub : A₁.1 ∪ B₂.1 ⊆ (A₁.1 ∪ B₁.1) ∪ (A₂.1 ∪ B₂.1) :=
    union_subset (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_right)
  exact (hΦ.2 hC₃ hC₁ hC₂ hC₃_ne_C₁ hC₁_ne_C₂ hC₃_ne_C₂ hC₃_sub).2.1 hcol

/-- **Remark IV.2 (lines 338--340)**: The trivial injective coloring `Φ = id` on
`Ĉ = binom([n], a + b)` satisfies `IsDisjointSubsetProperColoring n a b id`. -/
theorem isDisjointSubsetProperColoring_id (n a b : ℕ) :
    IsDisjointSubsetProperColoring n a b id :=
  ⟨fun _ _ _ _ hne _ ↦ hne, fun _ _ _ _ _ _ h12 h23 h13 _ ↦ ⟨h12, h23, h13⟩⟩

end DisjointSubsets

/-! ### 3. Ali--Niesen Scheme (Section IV.C, Lemma IV.2) -/

section AliNiesen

/-- The Maddah-Ali--Niesen rainbow scheme (Section IV.C, lines 342--353) with
`𝒜 = {x // x ∈ Icc 1 n}`, `ℬ = binom([n], t)`, set insertion `insert a B`, and
`Ĉ = binom([n], t + 1)`. -/
def aliNiesenScheme {κ : Type*} (n t : ℕ) (Φ : Finset ℕ → κ) :
    GeneralizedRainbowScheme
      {a : ℕ // a ∈ Icc 1 n}
      {B : Finset ℕ // B ∈ nSubsets n t}
      (Finset ℕ) κ :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun a B ↦ insert a.1 B.1) (nSubsets n (t + 1)) Φ

/-- The two proper coloring conditions of **Lemma IV.2 (lines 346--353)** on a coloring
`Φ : Finset ℕ → κ` of `Ĉ = binom([n], t + 1)`:
1. if `C₁ ≠ C₂ ∈ Ĉ` and `(C₁ ∩ C₂).Nonempty`, then `Φ C₁ ≠ Φ C₂`;
2. if `C₁, C₂, C₃ ∈ Ĉ` are pairwise distinct and `C₁ ⊆ C₂ ∪ C₃`, then `C₁, C₂, C₃` receive
   pairwise distinct colors under `Φ`. -/
@[expose] def IsAliNiesenProperColoring {κ : Type*} (n t : ℕ) (Φ : Finset ℕ → κ) : Prop :=
  (∀ ⦃C₁ C₂ : Finset ℕ⦄, C₁ ∈ nSubsets n (t + 1) → C₂ ∈ nSubsets n (t + 1) →
    C₁ ≠ C₂ → (C₁ ∩ C₂).Nonempty → Φ C₁ ≠ Φ C₂) ∧
  (∀ ⦃C₁ C₂ C₃ : Finset ℕ⦄,
    C₁ ∈ nSubsets n (t + 1) → C₂ ∈ nSubsets n (t + 1) → C₃ ∈ nSubsets n (t + 1) →
    C₁ ≠ C₂ → C₂ ≠ C₃ → C₁ ≠ C₃ → C₁ ⊆ C₂ ∪ C₃ →
    Φ C₁ ≠ Φ C₂ ∧ Φ C₂ ≠ Φ C₃ ∧ Φ C₁ ≠ Φ C₃)

/-- **Lemma IV.2 (lines 346--353)**: For `1 ≤ t` and any coloring `Φ` satisfying
`IsAliNiesenProperColoring n t Φ`, `aliNiesenScheme n t Φ` satisfies `IsRainbowColoring`. -/
theorem isRainbowColoring_aliNiesenScheme {κ : Type*} {n t : ℕ} (ht : 1 ≤ t)
    {Φ : Finset ℕ → κ} (hΦ : IsAliNiesenProperColoring n t Φ) :
    (aliNiesenScheme n t Φ).IsRainbowColoring := by
  rintro ⟨a₁, B₁⟩ ⟨a₂, B₂⟩ hC₁ hC₂ hcol hne hC₃
  change insert a₁.1 B₁.1 ∈ nSubsets n (t + 1) at hC₁
  change insert a₂.1 B₂.1 ∈ nSubsets n (t + 1) at hC₂
  change Φ (insert a₁.1 B₁.1) = Φ (insert a₂.1 B₂.1) at hcol
  change insert a₁.1 B₂.1 ∈ nSubsets n (t + 1) at hC₃
  have ha₁_notMem_B₁ : a₁.1 ∉ B₁.1 := by
    intro hmem
    rw [insert_eq_of_mem hmem] at hC₁
    have h1 := (mem_nSubsets_iff.mp B₁.2).2
    have h2 := (mem_nSubsets_iff.mp hC₁).2
    omega
  have ha₂_notMem_B₂ : a₂.1 ∉ B₂.1 := by
    intro hmem
    rw [insert_eq_of_mem hmem] at hC₂
    have h1 := (mem_nSubsets_iff.mp B₂.2).2
    have h2 := (mem_nSubsets_iff.mp hC₂).2
    omega
  have ha₁_notMem_B₂ : a₁.1 ∉ B₂.1 := by
    intro hmem
    rw [insert_eq_of_mem hmem] at hC₃
    have h1 := (mem_nSubsets_iff.mp B₂.2).2
    have h2 := (mem_nSubsets_iff.mp hC₃).2
    omega
  have hC₁_ne_C₂ : insert a₁.1 B₁.1 ≠ insert a₂.1 B₂.1 := by
    intro hEq
    by_cases ha : a₁.1 = a₂.1
    · have hB : B₁.1 = B₂.1 := by
        calc B₁.1 = (insert a₁.1 B₁.1).erase a₁.1 := (erase_insert ha₁_notMem_B₁).symm
          _ = (insert a₂.1 B₂.1).erase a₂.1 := by rw [hEq, ha]
          _ = B₂.1 := erase_insert ha₂_notMem_B₂
      exact hne (Prod.ext (Subtype.ext ha) (Subtype.ext hB))
    · have ha₁_in_B₂ : a₁.1 ∈ B₂.1 := by
        have : a₁.1 ∈ insert a₂.1 B₂.1 := hEq ▸ mem_insert_self a₁.1 B₁.1
        rcases mem_insert.mp this with h | h
        · exact False.elim (ha h)
        · exact h
      exact ha₁_notMem_B₂ ha₁_in_B₂
  have hdisj : (insert a₁.1 B₁.1) ∩ (insert a₂.1 B₂.1) = ∅ := by
    by_contra hne_empty
    exact hΦ.1 hC₁ hC₂ hC₁_ne_C₂ (nonempty_iff_ne_empty.mpr hne_empty) hcol
  have ha₁_notMem_C₂ : a₁.1 ∉ insert a₂.1 B₂.1 := by
    intro hmem
    have : a₁.1 ∈ (insert a₁.1 B₁.1) ∩ (insert a₂.1 B₂.1) :=
      mem_inter.mpr ⟨mem_insert_self a₁.1 B₁.1, hmem⟩
    rw [hdisj] at this
    exact notMem_empty a₁.1 this
  have hC₃_ne_C₂ : insert a₁.1 B₂.1 ≠ insert a₂.1 B₂.1 := by
    intro h32
    exact ha₁_notMem_C₂ (h32 ▸ mem_insert_self a₁.1 B₂.1)
  have hC₃_ne_C₁ : insert a₁.1 B₂.1 ≠ insert a₁.1 B₁.1 := by
    intro h31
    have hB₂_nonempty : B₂.1.Nonempty := by
      rw [← card_pos, (mem_nSubsets_iff.mp B₂.2).2]; omega
    rcases hB₂_nonempty with ⟨x, hx⟩
    have hx_in_C₁ : x ∈ insert a₁.1 B₁.1 := h31 ▸ mem_insert_of_mem hx
    have hx_in_C₂ : x ∈ insert a₂.1 B₂.1 := mem_insert_of_mem hx
    have : x ∈ (insert a₁.1 B₁.1) ∩ (insert a₂.1 B₂.1) := mem_inter.mpr ⟨hx_in_C₁, hx_in_C₂⟩
    rw [hdisj] at this
    exact notMem_empty x this
  have hC₃_sub : insert a₁.1 B₂.1 ⊆ (insert a₁.1 B₁.1) ∪ (insert a₂.1 B₂.1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxB₂
    · exact mem_union_left _ (mem_insert_self a₁.1 B₁.1)
    · exact mem_union_right _ (mem_insert_of_mem hxB₂)
  exact (hΦ.2 hC₃ hC₁ hC₂ hC₃_ne_C₁ hC₁_ne_C₂ hC₃_ne_C₂ hC₃_sub).2.1 hcol

/-- Under the trivial coloring of `Ĉ = binom([K], t + 1)` on `ℬ = binom([K], t)` (`t ≤ K`),
the ratio of colors to subpackets equals the Maddah-Ali--Niesen rate `(K - t) / (t + 1)`
(Section IV.C, line 344). -/
theorem aliNiesen_trivial_rate_eq {K t : ℕ} (ht : t ≤ K) :
    ((K.choose (t + 1) : ℝ)) * ((t + 1 : ℕ) : ℝ) =
      ((K.choose t : ℝ)) * ((K : ℝ) - (t : ℝ)) := by
  rw [← Nat.cast_sub ht]
  exact_mod_cast Nat.choose_succ_right_eq K t

/-- Sharpness of `1 ≤ t` in **Lemma IV.2 (`main.tex:346--353`)**: when `t = 0` and `2 ≤ n`, the
constant coloring `fun _ ↦ (0 : Fin 1)` satisfies `IsAliNiesenProperColoring n 0` (distinct
singletons in `binom([n], 1)` are disjoint and no singleton is covered by two other distinct
singletons), yet `aliNiesenScheme n 0` fails `IsRainbowColoring`. -/
theorem isAliNiesenProperColoring_const_zero_not_isRainbowColoring {n : ℕ} (hn : 2 ≤ n) :
    IsAliNiesenProperColoring n 0 (fun _ ↦ (0 : Fin 1)) ∧
      ¬ (aliNiesenScheme n 0 (fun _ ↦ (0 : Fin 1))).IsRainbowColoring := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro C₁ C₂ hC₁ hC₂ hne ⟨x, hx⟩
    rw [mem_nSubsets_iff] at hC₁ hC₂
    rw [mem_inter] at hx
    rw [card_eq_one] at hC₁ hC₂
    rcases hC₁.2 with ⟨a, rfl⟩
    rcases hC₂.2 with ⟨b, rfl⟩
    simp only [mem_singleton] at hx
    exact False.elim (hne (by rw [← hx.1, ← hx.2]))
  · intro C₁ C₂ C₃ hC₁ hC₂ hC₃ h12 _ h13 hsub
    rw [mem_nSubsets_iff] at hC₁ hC₂ hC₃
    rw [card_eq_one] at hC₁ hC₂ hC₃
    rcases hC₁.2 with ⟨a, rfl⟩
    rcases hC₂.2 with ⟨b, rfl⟩
    rcases hC₃.2 with ⟨c, rfl⟩
    have ha : a ∈ ({b} : Finset ℕ) ∪ {c} := hsub (mem_singleton_self a)
    simp only [mem_union, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (h12 rfl)
    · exact False.elim (h13 rfl)
  · intro hrain
    let a₁ : {a : ℕ // a ∈ Icc 1 n} := ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let a₂ : {a : ℕ // a ∈ Icc 1 n} := ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let B : {B : Finset ℕ // B ∈ nSubsets n 0} := ⟨∅, by simp [nSubsets_def]⟩
    have h₁ : (aliNiesenScheme n 0 (fun _ ↦ (0 : Fin 1))).op a₁ B ∈
        (aliNiesenScheme n 0 (fun _ ↦ (0 : Fin 1))).coloredSet := by
      change ({1} : Finset ℕ) ∈ nSubsets n 1
      rw [mem_nSubsets_iff]
      exact ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), card_singleton 1⟩
    have h₂ : (aliNiesenScheme n 0 (fun _ ↦ (0 : Fin 1))).op a₂ B ∈
        (aliNiesenScheme n 0 (fun _ ↦ (0 : Fin 1))).coloredSet := by
      change ({2} : Finset ℕ) ∈ nSubsets n 1
      rw [mem_nSubsets_iff]
      exact ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), card_singleton 2⟩
    have hne : (a₁, B) ≠ (a₂, B) := by
      intro hEq
      have : a₁.1 = a₂.1 := congrArg (fun p ↦ p.1.1) hEq
      dsimp [a₁, a₂] at this
      omega
    exact hrain (p₁ := (a₁, B)) (p₂ := (a₂, B)) h₁ h₂ rfl hne h₁

end AliNiesen

/-! ### 4. Tang--Ramamoorthy Linear Block Code Scheme (Section IV.D, Definition IV.2) -/

section TangRamamoorthy

variable {q : Type*} [DecidableEq q]

/-- For a codeword `b : Fin n → q` of length `n`, its corresponding pair set
`{(0, b₀), (1, b₁), ..., (n - 1, b_{n-1})} ⊆ Fin n × q` of cardinality `n`
(Section IV.D, line 368). -/
@[expose] def codewordPairSet {n : ℕ} (b : Fin n → q) : Finset (Fin n × q) :=
  Finset.univ.image (fun i : Fin n ↦ (i, b i))

lemma codewordPairSet_def {n : ℕ} (b : Fin n → q) :
    codewordPairSet b = Finset.univ.image (fun i : Fin n ↦ (i, b i)) := rfl

@[simp, grind =]
lemma mem_codewordPairSet_iff {n : ℕ} (b : Fin n → q) (p : Fin n × q) :
    p ∈ codewordPairSet b ↔ b p.1 = p.2 := by
  simp only [codewordPairSet_def, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi], fun h ↦ ⟨p.1, Prod.ext rfl h⟩⟩

@[simp]
lemma card_codewordPairSet {n : ℕ} (b : Fin n → q) :
    (codewordPairSet b).card = n := by
  rw [codewordPairSet_def, card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst h),
    card_univ, Fintype.card_fin]

/-- For user `(j, a') ∈ Fin n × q` and codeword `b : Fin n → q`, the union
`insert (j, a') (codewordPairSet b)` has cardinality `n` if `b j = a'` and cardinality `n + 1` if
`b j ≠ a'` (Section IV.D, line 370). -/
theorem card_insert_codewordPairSet {n : ℕ} (j : Fin n) (a' : q) (b : Fin n → q) :
    (if b j = a' then (insert (j, a') (codewordPairSet b)).card = n
      else (insert (j, a') (codewordPairSet b)).card = n + 1) ∧
      ((insert (j, a') (codewordPairSet b)).card = n + 1 ↔ b j ≠ a') := by
  by_cases h : b j = a'
  · have hmem : (j, a') ∈ codewordPairSet b := (mem_codewordPairSet_iff b (j, a')).mpr h
    simp [h, insert_eq_of_mem hmem]
  · have hnot : (j, a') ∉ codewordPairSet b := by
      simpa [mem_codewordPairSet_iff] using h
    simp [h, card_insert_of_notMem hnot]

/-- Given a non-codeword sequence `s : Fin n → q` and a codeword `b : Fin n → q` agreeing with `s`
on all coordinates `i ≠ j` (`b i = s i` for `i ≠ j`) while `b j ≠ s j`, the colored
`(n + 1)`-element set `C_j(s) = insert (j, s j) (codewordPairSet b)` equals
`codewordPairSet s ∪ {(j, b j)}` (Section IV.D, line 379). -/
def tangRamamoorthyMemberSet {n : ℕ} (s b : Fin n → q) (j : Fin n) : Finset (Fin n × q) :=
  insert (j, s j) (codewordPairSet b)

/-- **Equation (1) (line 375)**: For any sequence `s : Fin n → q`, any two
distinct coordinates `i ≠ j ∈ Fin n`, and codewords `b_i, b_j : Fin n → q` such that `b_i` agrees
with `s` outside `{i}` (`b_i i ≠ s i`) and `b_j` agrees with `s` outside `{j}` (`b_j j ≠ s j`),
the sets `C_i(s)` and `C_j(s)` have cardinality `n + 1` and their intersection `C_i(s) ∩ C_j(s)`
equals `codewordPairSet s` of cardinality `n`. -/
theorem card_inter_tangRamamoorthyMemberSet {n : ℕ} (s b_i b_j : Fin n → q) {i j : Fin n}
    (hij : i ≠ j)
    (hi_agree : ∀ l : Fin n, l ≠ i → b_i l = s l) (hi_ne : b_i i ≠ s i)
    (hj_agree : ∀ l : Fin n, l ≠ j → b_j l = s l) (hj_ne : b_j j ≠ s j) :
    (tangRamamoorthyMemberSet s b_i i).card = n + 1 ∧
      (tangRamamoorthyMemberSet s b_j j).card = n + 1 ∧
      tangRamamoorthyMemberSet s b_i i ∩ tangRamamoorthyMemberSet s b_j j = codewordPairSet s ∧
      (tangRamamoorthyMemberSet s b_i i ∩ tangRamamoorthyMemberSet s b_j j).card = n := by
  have hcard_i : (tangRamamoorthyMemberSet s b_i i).card = n + 1 :=
    (card_insert_codewordPairSet i (s i) b_i).2.mpr hi_ne
  have hcard_j : (tangRamamoorthyMemberSet s b_j j).card = n + 1 :=
    (card_insert_codewordPairSet j (s j) b_j).2.mpr hj_ne
  have hinter : tangRamamoorthyMemberSet s b_i i ∩ tangRamamoorthyMemberSet s b_j j =
      codewordPairSet s := by
    ext ⟨l, v⟩
    simp only [tangRamamoorthyMemberSet, mem_inter, mem_insert, Prod.mk.injEq,
      mem_codewordPairSet_iff]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | hbi, ⟨hjl, hjv⟩ | hbj⟩
      · exact False.elim (hij hjl)
      · rfl
      · subst hjl; subst hjv; rfl
      · by_cases hli : l = i
        · subst hli
          rw [← hbj, hj_agree l hij]
        · rw [← hbi, hi_agree l hli]
    · intro hsl
      subst hsl
      refine ⟨?_, ?_⟩
      · by_cases hli : l = i
        · subst hli; exact .inl ⟨rfl, rfl⟩
        · exact .inr (hi_agree l hli)
      · by_cases hlj : l = j
        · subst hlj; exact .inl ⟨rfl, rfl⟩
        · exact .inr (hj_agree l hlj)
  exact ⟨hcard_i, hcard_j, hinter, by rw [hinter, card_codewordPairSet]⟩

end TangRamamoorthy

/-! ### 5. Concrete Example IV.1 (Tang--Ramamoorthy $(q = 2, k = 2, n = 3)$ Scheme) -/

/-- The `2 × 3` generator matrix `G = [[1, 0, 1], [0, 1, 1]]` over `ZMod 2` from Example IV.1
(line 382). -/
def example41Generator : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1

/-- The 4 codewords `B₁, B₂, B₃, B₄ : Fin 3 → ZMod 2` of the `(3, 2)` linear block code generated by
`example41Generator` (Example IV.1, lines 384--389). -/
def example41Codeword (m : Fin 4) : Fin 3 → ZMod 2 :=
  match m with
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ if i = 0 then 0 else 1
  | 2 => fun i ↦ if i = 1 then 0 else 1
  | 3 => fun i ↦ if i = 2 then 0 else 1

/-- Every codeword `example41Codeword m` lies in the row span `example41Generator.vecMul x`, and
for every sequence `s : Fin 3 → ZMod 2` and coordinate `j : Fin 3`, there is a unique codeword
index `m : Fin 4` agreeing with `s` on all `i ≠ j` (reflecting the full rank of every `2 × 2`
column submatrix of `example41Generator`, lines 373--377). -/
theorem example41_codewords_eq_vecMul :
    (∀ m : Fin 4, ∃ x : Fin 2 → ZMod 2,
      ∀ i : Fin 3, example41Generator.vecMul x i = example41Codeword m i) ∧
      ∀ (s : Fin 3 → ZMod 2) (j : Fin 3),
        (Finset.univ.filter
          (fun m : Fin 4 ↦ ∀ i : Fin 3, i ≠ j → example41Codeword m i = s i)).card = 1 := by
  decide

/-- The colored subset `Ĉ` of all `4`-element pair sets formed by `insert a (codewordPairSet B_m)`
in Example IV.1 (lines 390--404). -/
def example41ColoredSet : Finset (Finset (Fin 3 × ZMod 2)) :=
  ((Finset.univ : Finset (Fin 3 × ZMod 2)) ×ˢ (Finset.univ : Finset (Fin 4))).image
    (fun p ↦ insert p.1 (codewordPairSet (example41Codeword p.2))) |>.filter
    (fun C ↦ C.card = 4)

/-- For an uncached pair `(a, m)` with `insert a (codewordPairSet (example41Codeword m)) ∈ Ĉ`, the
non-codeword pair set `{(0, s₀), (1, s₁), (2, s₂)}` obtained by replacing coordinate `a.1` of
`example41Codeword m` with `a.2` defines the color class in Example IV.1 (line 379). -/
def example41PairColor (p : (Fin 3 × ZMod 2) × Fin 4) : Finset (Fin 3 × ZMod 2) :=
  codewordPairSet (Function.update (example41Codeword p.2) p.1.1 p.1.2)

/-- The Tang--Ramamoorthy generalized rainbow scheme of Example IV.1 (lines 381--406) with
`𝒜 = Fin 3 × ZMod 2` (`K = 6`), `ℬ = Fin 4` (`F = 4`), and color function `example41PairColor`. -/
def example41Scheme :
    GeneralizedRainbowScheme (Fin 3 × ZMod 2) (Fin 4) (Finset (Fin 3 × ZMod 2))
      (Finset (Fin 3 × ZMod 2)) where
  op a m := insert a (codewordPairSet (example41Codeword m))
  coloredSet := example41ColoredSet
  pairColor := example41PairColor

/-- `example41Scheme` satisfies `IsRainbowColoring`, and in each of the 4 color classes, any two
distinct 4-element sets intersect in a set of cardinality `n = 3` (Equation (1)). -/
theorem isRainbowColoring_example41Scheme :
    example41Scheme.IsRainbowColoring ∧
      ∀ p₁ ∈ example41Scheme.uncachedPairs, ∀ p₂ ∈ example41Scheme.uncachedPairs,
        example41Scheme.pairColor p₁ = example41Scheme.pairColor p₂ → p₁ ≠ p₂ →
          (example41Scheme.op p₁.1 p₁.2 ∩ example41Scheme.op p₂.1 p₂.2).card = 3 := by
  refine ⟨?_, by decide⟩
  have h : ∀ p₁ ∈ example41Scheme.uncachedPairs, ∀ p₂ ∈ example41Scheme.uncachedPairs,
      example41Scheme.pairColor p₁ = example41Scheme.pairColor p₂ → p₁ ≠ p₂ →
        (p₁.1, p₂.2) ∉ example41Scheme.uncachedPairs := by
    decide
  intro p₁ p₂ hp₁ hp₂ hcol hne
  simpa only [example41Scheme.mem_uncachedPairs_iff] using
    h p₁ ((example41Scheme.mem_uncachedPairs_iff p₁).mpr hp₁)
      p₂ ((example41Scheme.mem_uncachedPairs_iff p₂).mpr hp₂) hcol hne

/-- Verification of the parameters `(K, F, M/N, R) = (6, 4, 1/2, 1)` of Example IV.1 (line 405):
`K = 6` users, `F = 4` subpackets, every user caches `2` of the `4` packets (`M/N = 2/4 = 1/2`),
and there are `4` active colors each of cardinality `3` (`R = 4/4 = 1`). -/
theorem example41_parameters :
    Fintype.card (Fin 3 × ZMod 2) = 6 ∧
      Fintype.card (Fin 4) = 4 ∧
      (∀ a : Fin 3 × ZMod 2, (example41Scheme.cachedPackets a).card = 2) ∧
      (∀ a : Fin 3 × ZMod 2, (example41Scheme.uncachedPackets a).card = 2) ∧
      example41Scheme.activeColors.card = 4 ∧
      ∀ c ∈ example41Scheme.activeColors, (example41Scheme.colorClass c).card = 3 := by
  decide

end Papers.arxiv_2209_04647
