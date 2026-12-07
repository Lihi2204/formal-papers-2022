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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2209_04647.Defs

/-!
# Generalized Rainbow Framework, Index Coding Local Chromatic Number, and MDS Delivery

This module formalizes Section III and Section V.B (Theorem V.3) of Min Xu, Zixiang Xu,
Gennian Ge, and Min-Qian Liu, *"A generic framework for coded caching and distributed
computation schemes"* (`arXiv:2209.04647v1`), under standard Lean axioms:

1. **Generalized rainbow framework** (Definition III.1,
   Remarks III.1--III.2, Theorem III.1, and Section V.B Theorem V.3):
   - User family `𝒜` (`K = Fintype.card 𝒜`), packet family `ℬ` (`F = Fintype.card ℬ`), combination
     operation `op : 𝒜 → ℬ → 𝒰`, colored subset `Ĉ ⊆ 𝒞`, and pair coloring `Φ : 𝒜 × ℬ → κ`;
   - Uncoded placement phase (`cachedPackets a = {b ∈ ℬ | op a b ∉ Ĉ}`) and uncached packets
     (`uncachedPackets a = {b ∈ ℬ | op a b ∈ Ĉ}`);
   - Color-class sum packets `W_c = ∑_{(a, b) ∈ Ĉ, Φ(a, b) = c} W_{d_a}^{(b)}`;
   - Local color set `localColors a`, local color count `m(a, b) = (localColors a).card`, and
     transmission count `m = max (max_{(a, b) ∈ Ĉ} m(a, b)) (|Φ| - 1)`;
   - Maximum distance separable (MDS) column-independence condition (`IsMDSDeliveryMatrix P`) and
     delivery vector `P *ᵥ W_c`;
   - Full linear-algebraic proof of user decodability (Theorem III.1 and Theorem V.3): subtracting
     known color packets `c ∉ localColors a`, inverting the injective MDS column restriction on
     `localColors a`, and subtracting cached terms within color class `Φ(a, b)`.
2. **Index coding local chromatic number** (Definition III.2, Shanmugam et al. 2013, and
   Remark III.3):
   - Closed out-neighborhood `closedOutNeighborhood D i = D.outNeighborSet i ∪ {i}` on a directed
     graph `D : Digraph V`;
   - Local chromatic number `localChromaticNumber D = sInf {k | ∃ n c, ∀ i, (c(N⁺(i))).card ≤ k}`
     minimized over all proper colorings `c` of the underlying undirected graph
     `D.toSimpleGraphInclusive`;
   - Complementary index coding conflict digraph `compIndexDigraph` of a rainbow scheme and proof
     that any rainbow coloring `Φ` is a proper coloring of
     `(compIndexDigraph).toSimpleGraphInclusive` attaining
     `localChromaticNumber ≤ maxLocalColorCount ≤ m` (Remark III.3).
3. **Concrete Example III.1 and Remark V.2**:
   - `𝒜 = Fin 4`, `ℬ = {{0, 1}, {1, 2}, {2, 3}, {3, 0}}`, `Ĉ = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3},
     {1, 2, 3}}`, `|Φ| = 4`, verification that `m(a, b) = 3` for all uncached pairs and `m = 3`,
     proof that the `3 × 4` matrix `P` over `ZMod 2` is an MDS delivery matrix, verification of
     the `3` broadcast linear combinations (lines 220--222), and full user decoding.

## Main declarations

- `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.cachedPackets`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.uncachedPackets`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.uncachedPairs`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.activeColors`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.localColors`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.localColorCount`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.maxLocalColorCount`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.deliveryCount`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.IsRainbowColoring`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.isRainbowColoring_of_injOn`
- `Papers.«arxiv-2209.04647».IsMDSDeliveryMatrix`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.colorPacket`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.mdsBroadcast`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.eq_colorPacket_of_mdsBroadcast_eq`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.eq_demanded_packet_of_mdsBroadcast_eq`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.toCentralizedCachingScheme`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.isCachingScheme_toCentralizedCachingScheme`
- `Papers.«arxiv-2209.04647».closedOutNeighborhood`,
  `Papers.«arxiv-2209.04647».localChromaticNumber`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.compIndexDigraph`,
  `Papers.«arxiv-2209.04647».GeneralizedRainbowScheme.localChromaticNumber_compIndexDigraph_le`
- `Papers.«arxiv-2209.04647».example31Scheme`, `Papers.«arxiv-2209.04647».example31Matrix`,
  `Papers.«arxiv-2209.04647».isMDSDeliveryMatrix_example31Matrix`,
  `Papers.«arxiv-2209.04647».example31_localColorCount_eq_three`,
  `Papers.«arxiv-2209.04647».example31_deliveryCount_eq_three`,
  `Papers.«arxiv-2209.04647».example31_broadcast_formulas`

## Source correspondence

- `main.tex` (`arXiv:2209.04647v1`):
  - Definition III.1 (lines 174--196): `GeneralizedRainbowScheme`,
    `cachedPackets`, `uncachedPackets`, `colorPacket`, `localColors`, `localColorCount`,
    `deliveryCount`, `mdsBroadcast`.
  - Example III.1 (lines 199--225) & Remark V.2 (lines 533--536):
    `example31Scheme`, `example31Matrix`, `isMDSDeliveryMatrix_example31Matrix`,
    `example31_localColorCount_eq_three`, `example31_deliveryCount_eq_three`,
    `example31_broadcast_formulas`.
  - Remark III.1 (lines 227--229): `isRainbowColoring_of_injOn`.
  - Definition III.2 (Shanmugam et al. 2013, lines 240--245) & Remark III.3 (lines 247--249):
    `closedOutNeighborhood`, `localChromaticNumber`, `compIndexDigraph`,
    `localChromaticNumber_compIndexDigraph_le`.
  - Theorem III.1 (lines 254--259) & Theorem V.3 (lines 568--581):
    `eq_colorPacket_of_mdsBroadcast_eq`, `eq_demanded_packet_of_mdsBroadcast_eq`,
    `isCachingScheme_toCentralizedCachingScheme`.
-/

public section

namespace Papers.arxiv_2209_04647

open Finset Matrix

/-! ### 1. Generalized Rainbow Framework (Definition III.1) -/

/-- A generalized rainbow scheme instance (Definition III.1) over
finite user set `𝒜`, packet set `ℬ`, combination space `𝒰`, and color palette `κ`:
- `op a b` represents the combined structure `a ⊎ b ∈ 𝒞`;
- `coloredSet` is the subset `Ĉ ⊆ 𝒞` of colored structures;
- `pairColor (a, b)` is the color `Φ(a, b) ∈ κ` assigned to uncached pairs `(a, b)` with
  `op a b ∈ Ĉ` (often induced by `Φ(a, b) = φ(op a b)` from a coloring `φ : 𝒰 → κ`). -/
structure GeneralizedRainbowScheme (𝒜 ℬ 𝒰 κ : Type*) [DecidableEq 𝒰] where
  /-- Combination operation `a ⊎ b` mapping a user `a ∈ 𝒜` and packet `b ∈ ℬ` to `𝒰`. -/
  op : 𝒜 → ℬ → 𝒰
  /-- Colored subset `Ĉ ⊆ 𝒞` encoding uncached `(user, packet)` pairs. -/
  coloredSet : Finset 𝒰
  /-- Coloring function `Φ : 𝒜 × ℬ → κ` on uncached pairs. -/
  pairColor : 𝒜 × ℬ → κ

namespace GeneralizedRainbowScheme

section Basic

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰]

/-- Constructor building a `GeneralizedRainbowScheme` from a coloring `φ : 𝒰 → κ` on `Ĉ` via
`Φ(a, b) = φ(op a b)`. -/
@[expose] def ofElementColoring (op : 𝒜 → ℬ → 𝒰) (coloredSet : Finset 𝒰) (φ : 𝒰 → κ) :
    GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ where
  op := op
  coloredSet := coloredSet
  pairColor p := φ (op p.1 p.2)

@[simp]
lemma pairColor_ofElementColoring (op : 𝒜 → ℬ → 𝒰) (coloredSet : Finset 𝒰) (φ : 𝒰 → κ)
    (p : 𝒜 × ℬ) :
    (ofElementColoring op coloredSet φ).pairColor p = φ (op p.1 p.2) := rfl

/-- Predicate stating that `(a, b)` is an uncached (colored) pair, i.e., `op a b ∈ Ĉ`. -/
@[expose] def IsUncached (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) : Prop :=
  G.op a b ∈ G.coloredSet

lemma isUncached_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) :
    G.IsUncached a b = (G.op a b ∈ G.coloredSet) := rfl

@[simp, grind =]
lemma isUncached_iff (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) :
    G.IsUncached a b ↔ G.op a b ∈ G.coloredSet := by
  rw [G.isUncached_def]

/-- Decidability of `G.IsUncached a b` from decidable membership in `G.coloredSet`. -/
scoped instance instDecidableIsUncached
    (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) :
    Decidable (G.IsUncached a b) :=
  inferInstanceAs (Decidable (G.op a b ∈ G.coloredSet))

/-- A coloring `Φ` on `G` satisfies the **rainbow decodability condition** (Section IV.B
lines 324--327 and Section V.B line 548) if whenever two distinct uncached pairs
`p₁ ≠ p₂` receive the same color `Φ(p₁) = Φ(p₂)`, user `p₁.1` has cached packet
`p₂.2` (`op p₁.1 p₂.2 ∉ Ĉ`, which also implies `p₁.1 ≠ p₂.1`). -/
@[expose] def IsRainbowColoring (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) : Prop :=
  ∀ ⦃p₁ p₂ : 𝒜 × ℬ⦄, G.op p₁.1 p₁.2 ∈ G.coloredSet → G.op p₂.1 p₂.2 ∈ G.coloredSet →
    G.pairColor p₁ = G.pairColor p₂ → p₁ ≠ p₂ → G.op p₁.1 p₂.2 ∉ G.coloredSet

lemma isRainbowColoring_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    G.IsRainbowColoring =
      (∀ ⦃p₁ p₂ : 𝒜 × ℬ⦄, G.op p₁.1 p₁.2 ∈ G.coloredSet → G.op p₂.1 p₂.2 ∈ G.coloredSet →
        G.pairColor p₁ = G.pairColor p₂ → p₁ ≠ p₂ → G.op p₁.1 p₂.2 ∉ G.coloredSet) := rfl

/-- Under `IsRainbowColoring`, no user `a` has two distinct uncached packets `b₁ ≠ b₂` of the
same color (Section IV.B line 325). -/
theorem IsRainbowColoring.ne_user_of_same_color {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ}
    (hG : G.IsRainbowColoring) {p₁ p₂ : 𝒜 × ℬ}
    (hp₁ : G.op p₁.1 p₁.2 ∈ G.coloredSet) (hp₂ : G.op p₂.1 p₂.2 ∈ G.coloredSet)
    (hcol : G.pairColor p₁ = G.pairColor p₂) (hne : p₁ ≠ p₂) :
    p₁.1 ≠ p₂.1 := by
  intro ha
  have hnot := hG hp₁ hp₂ hcol hne
  rw [ha] at hnot
  exact hnot hp₂

end Basic

section PacketPlacement

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰] [Fintype ℬ]

/-- Placement phase (Definition III.1(1)): user `a` caches packet `b` of all files iff
`op a b ∉ Ĉ`. -/
@[expose] def cachedPackets (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) : Finset ℬ :=
  Finset.univ.filter (fun b : ℬ ↦ G.op a b ∉ G.coloredSet)

lemma cachedPackets_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) :
    G.cachedPackets a = Finset.univ.filter (fun b : ℬ ↦ G.op a b ∉ G.coloredSet) := rfl

@[simp, grind =]
lemma mem_cachedPackets_iff (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) :
    b ∈ G.cachedPackets a ↔ G.op a b ∉ G.coloredSet := by
  simp [G.cachedPackets_def]

/-- The set of packets `b ∈ ℬ` NOT cached by user `a` (`op a b ∈ Ĉ`), whose cardinality is
`Z_a` (Section III, line 251). -/
@[expose] def uncachedPackets (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) : Finset ℬ :=
  Finset.univ.filter (fun b : ℬ ↦ G.op a b ∈ G.coloredSet)

lemma uncachedPackets_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) :
    G.uncachedPackets a = Finset.univ.filter (fun b : ℬ ↦ G.op a b ∈ G.coloredSet) := rfl

@[simp, grind =]
lemma mem_uncachedPackets_iff (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) :
    b ∈ G.uncachedPackets a ↔ G.op a b ∈ G.coloredSet := by
  simp [G.uncachedPackets_def]

/-- For every user `a ∈ 𝒜`, the cached and uncached packets partition `ℬ`, so
`#(cachedPackets a) + #(uncachedPackets a) = Fintype.card ℬ`. -/
theorem card_cachedPackets_add_card_uncachedPackets (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ)
    (a : 𝒜) :
    (G.cachedPackets a).card + (G.uncachedPackets a).card = Fintype.card ℬ := by
  rw [G.cachedPackets_def, G.uncachedPackets_def, add_comm,
    card_filter_add_card_filter_not, card_univ]

end PacketPlacement

section FinitePlacement

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰] [Fintype 𝒜] [Fintype ℬ]

/-- The full combined set `𝒞 = 𝒜 ⊎ ℬ = {op a b | a ∈ 𝒜, b ∈ ℬ}`. -/
@[expose] def combinedSet (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) : Finset 𝒰 :=
  (Finset.univ ×ˢ Finset.univ).image (fun p : 𝒜 × ℬ ↦ G.op p.1 p.2)

lemma combinedSet_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    G.combinedSet = (Finset.univ ×ˢ Finset.univ).image (fun p : 𝒜 × ℬ ↦ G.op p.1 p.2) := rfl

/-- The set of all uncached `(user, packet)` pairs `(a, b) ∈ 𝒜 × ℬ` with `op a b ∈ Ĉ`. -/
@[expose] def uncachedPairs (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) : Finset (𝒜 × ℬ) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p : 𝒜 × ℬ ↦ G.op p.1 p.2 ∈ G.coloredSet)

lemma uncachedPairs_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    G.uncachedPairs =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : 𝒜 × ℬ ↦ G.op p.1 p.2 ∈ G.coloredSet) := rfl

@[simp, grind =]
lemma mem_uncachedPairs_iff (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (p : 𝒜 × ℬ) :
    p ∈ G.uncachedPairs ↔ G.op p.1 p.2 ∈ G.coloredSet := by
  simp [G.uncachedPairs_def]

/-- Remark III.1 (line 227): if `G.pairColor` is injective on
`G.uncachedPairs` (assigning every uncached pair a distinct color), then `G.IsRainbowColoring`
holds vacuously. -/
theorem isRainbowColoring_of_injOn (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ)
    (hinj : Set.InjOn G.pairColor (G.uncachedPairs : Set (𝒜 × ℬ))) :
    G.IsRainbowColoring := by
  intro p₁ p₂ hp₁ hp₂ hcol hne
  have hm₁ : p₁ ∈ (G.uncachedPairs : Set (𝒜 × ℬ)) :=
    mem_coe.mpr ((G.mem_uncachedPairs_iff p₁).mpr hp₁)
  have hm₂ : p₂ ∈ (G.uncachedPairs : Set (𝒜 × ℬ)) :=
    mem_coe.mpr ((G.mem_uncachedPairs_iff p₂).mpr hp₂)
  exact False.elim (hne (hinj hm₁ hm₂ hcol))

end FinitePlacement

section ColorClasses

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰] [Fintype 𝒜] [Fintype ℬ] [DecidableEq κ]

/-- The color class of uncached pairs `(a, b) ∈ uncachedPairs` receiving color `c ∈ κ`. -/
@[expose] def colorClass (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (c : κ) : Finset (𝒜 × ℬ) :=
  G.uncachedPairs.filter (fun p ↦ G.pairColor p = c)

lemma colorClass_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (c : κ) :
    G.colorClass c = G.uncachedPairs.filter (fun p ↦ G.pairColor p = c) := rfl

@[simp, grind =]
lemma mem_colorClass_iff (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (c : κ) (p : 𝒜 × ℬ) :
    p ∈ G.colorClass c ↔ G.op p.1 p.2 ∈ G.coloredSet ∧ G.pairColor p = c := by
  simp [G.colorClass_def]

/-- The set of active colors `Φ(uncachedPairs)` used by `G.pairColor`, whose cardinality is
`|Φ|` in Definition III.1. -/
@[expose] def activeColors (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) : Finset κ :=
  G.uncachedPairs.image G.pairColor

lemma activeColors_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    G.activeColors = G.uncachedPairs.image G.pairColor := rfl

/-- The multiplexed color-sum packet `W_c = ∑_{(a, b) ∈ colorClass c} W_{d_a}^{(b)}` for color
`c ∈ κ`, demand vector `d : 𝒜 → ι`, and file library `W : ι → ℬ → α`
(Definition III.1, line 182). -/
@[expose] def colorPacket (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) {ι α : Type*} [AddCommMonoid α]
    (d : 𝒜 → ι) (W : ι → ℬ → α) (c : κ) : α :=
  ∑ p ∈ G.colorClass c, W (d p.1) p.2

lemma colorPacket_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) {ι α : Type*} [AddCommMonoid α]
    (d : 𝒜 → ι) (W : ι → ℬ → α) (c : κ) :
    G.colorPacket d W c = ∑ p ∈ G.colorClass c, W (d p.1) p.2 := rfl

end ColorClasses

section LocalColors

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰] [Fintype 𝒜] [Fintype ℬ]
  [DecidableEq 𝒜] [DecidableEq κ]

/-- For user `a`, the set of colors `Φ(a', b')` of uncached pairs `(a', b')` such that
`a' = a` or `op a b' ∈ Ĉ` (Definition III.1, line 186, and Section V.B, line 551). -/
@[expose] def localColors (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) : Finset κ :=
  (G.uncachedPairs.filter (fun p ↦ p.1 = a ∨ G.op a p.2 ∈ G.coloredSet)).image G.pairColor

lemma localColors_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) :
    G.localColors a =
      (G.uncachedPairs.filter (fun p ↦ p.1 = a ∨ G.op a p.2 ∈ G.coloredSet)).image G.pairColor :=
  rfl

@[simp, grind =]
lemma mem_localColors_iff (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (c : κ) :
    c ∈ G.localColors a ↔
      ∃ p : 𝒜 × ℬ, G.op p.1 p.2 ∈ G.coloredSet ∧
        (p.1 = a ∨ G.op a p.2 ∈ G.coloredSet) ∧ G.pairColor p = c := by
  simp only [G.localColors_def, mem_image, mem_filter, mem_uncachedPairs_iff, and_assoc]

/-- Note that for any uncached pair `(a', b')`, `a' = a` already implies `op a b' ∈ Ĉ`, so the
condition `a' = a ∨ op a b' ∈ Ĉ` on uncached pairs is equivalent to `op a b' ∈ Ĉ`. -/
theorem mem_localColors_iff_uncached (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (c : κ) :
    c ∈ G.localColors a ↔
      ∃ p : 𝒜 × ℬ, G.op p.1 p.2 ∈ G.coloredSet ∧
        G.op a p.2 ∈ G.coloredSet ∧ G.pairColor p = c := by
  rw [mem_localColors_iff]
  refine ⟨fun ⟨p, hp, hor, hc⟩ ↦ ⟨p, hp, ?_, hc⟩, fun ⟨p, hp, ha, hc⟩ ↦ ⟨p, hp, .inr ha, hc⟩⟩
  rcases hor with rfl | ha
  · exact hp
  · exact ha

/-- If `(a, b)` is an uncached pair (`op a b ∈ Ĉ`), its color `Φ(a, b)` belongs to
`localColors a`. -/
theorem pairColor_mem_localColors (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) {a : 𝒜} {b : ℬ}
    (hab : G.op a b ∈ G.coloredSet) :
    G.pairColor (a, b) ∈ G.localColors a :=
  (G.mem_localColors_iff a (G.pairColor (a, b))).mpr ⟨(a, b), hab, .inl rfl, rfl⟩

/-- Every local color set `G.localColors a` is a subset of `G.activeColors`. -/
theorem localColors_subset_activeColors (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) :
    G.localColors a ⊆ G.activeColors := by
  rw [G.localColors_def, G.activeColors_def]
  exact image_subset_image (filter_subset _ _)

/-- The local color count `m(a, b) = #(localColors a)` for an uncached pair `(a, b)`
(Definition III.1, line 186, and Section V.B, line 551). -/
@[expose] def localColorCount (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (_b : ℬ) : ℕ :=
  (G.localColors a).card

lemma localColorCount_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (a : 𝒜) (b : ℬ) :
    G.localColorCount a b = (G.localColors a).card := rfl

/-- The maximum local color count `max_{(a, b) ∈ uncachedPairs} m(a, b)` (`0` if `uncachedPairs`
is empty; Example III.1 line 202 and Remark III.2). -/
@[expose] def maxLocalColorCount (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) : ℕ :=
  if h : G.uncachedPairs.Nonempty then
    G.uncachedPairs.sup' h (fun p ↦ G.localColorCount p.1 p.2)
  else 0

lemma maxLocalColorCount_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    G.maxLocalColorCount =
      if h : G.uncachedPairs.Nonempty then
        G.uncachedPairs.sup' h (fun p ↦ G.localColorCount p.1 p.2)
      else 0 := rfl

/-- Every uncached pair `(a, b) ∈ uncachedPairs` satisfies `m(a, b) ≤ maxLocalColorCount`. -/
theorem localColorCount_le_maxLocalColorCount (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ)
    {a : 𝒜} {b : ℬ} (hab : G.op a b ∈ G.coloredSet) :
    G.localColorCount a b ≤ G.maxLocalColorCount := by
  have hmem : (a, b) ∈ G.uncachedPairs := (G.mem_uncachedPairs_iff (a, b)).mpr hab
  rw [maxLocalColorCount_def]
  split_ifs with hne
  · exact le_sup' (fun p : 𝒜 × ℬ ↦ G.localColorCount p.1 p.2) hmem
  · exact False.elim (hne ⟨(a, b), hmem⟩)

/-- The delivery transmission constant `m = max (max_{(a, b) ∈ Ĉ} m(a, b)) (|Φ| - 1)` from
Definition III.1 (line 188) and Section V.B (line 555). -/
@[expose] def deliveryCount (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) : ℕ :=
  max G.maxLocalColorCount (G.activeColors.card - 1)

lemma deliveryCount_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    G.deliveryCount = max G.maxLocalColorCount (G.activeColors.card - 1) := rfl

/-- Every uncached pair `(a, b)` satisfies `m(a, b) ≤ deliveryCount`. -/
theorem localColorCount_le_deliveryCount (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ)
    {a : 𝒜} {b : ℬ} (hab : G.op a b ∈ G.coloredSet) :
    G.localColorCount a b ≤ G.deliveryCount :=
  (G.localColorCount_le_maxLocalColorCount hab).trans (le_max_left _ _)

/-- If `c ∉ G.localColors a`, then every pair `p ∈ G.colorClass c` has `p.2 ∈ G.cachedPackets a`,
so user `a` can compute `G.colorPacket d W c` entirely from its locally cached packets. -/
theorem colorPacket_congr_of_notMem_localColors (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ)
    {ι α : Type*} [AddCommMonoid α] (d : 𝒜 → ι) {W₁ W₂ : ι → ℬ → α} {a : 𝒜} {c : κ}
    (hc : c ∉ G.localColors a)
    (hcache : ∀ (i : ι) (b : ℬ), b ∈ G.cachedPackets a → W₁ i b = W₂ i b) :
    G.colorPacket d W₁ c = G.colorPacket d W₂ c := by
  rw [colorPacket_def, colorPacket_def]
  refine sum_congr rfl (fun p hp ↦ ?_)
  rcases (G.mem_colorClass_iff c p).mp hp with ⟨hp_unc, hcol⟩
  apply hcache
  rw [mem_cachedPackets_iff]
  intro ha_unc
  exact hc ((G.mem_localColors_iff a c).mpr ⟨p, hp_unc, .inr ha_unc, hcol⟩)

/-- Under `G.IsRainbowColoring`, for any uncached pair `(a, b)` of color `c = G.pairColor (a, b)`,
`G.colorPacket d W c` decomposes as the demanded packet `W (d a) b` plus a sum over pairs
`p ∈ (G.colorClass c).erase (a, b)` whose packets `p.2` are all cached by user `a`. -/
theorem colorPacket_eq_add_cached_sum [DecidableEq ℬ] {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ}
    (hG : G.IsRainbowColoring) {ι α : Type*} [AddCommMonoid α]
    (d : 𝒜 → ι) (W : ι → ℬ → α) {a : 𝒜} {b : ℬ} (hab : G.op a b ∈ G.coloredSet) :
    G.colorPacket d W (G.pairColor (a, b)) =
      W (d a) b +
        ∑ p ∈ (G.colorClass (G.pairColor (a, b))).erase (a, b), W (d p.1) p.2 ∧
      ∀ p ∈ (G.colorClass (G.pairColor (a, b))).erase (a, b), p.2 ∈ G.cachedPackets a := by
  have hmem : (a, b) ∈ G.colorClass (G.pairColor (a, b)) :=
    (G.mem_colorClass_iff _ (a, b)).mpr ⟨hab, rfl⟩
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [colorPacket_def, ← add_sum_erase _ _ hmem]
  · have hne : p ≠ (a, b) := (mem_erase.mp hp).1
    rcases (G.mem_colorClass_iff _ p).mp (mem_erase.mp hp).2 with ⟨hp_unc, hcol⟩
    rw [mem_cachedPackets_iff]
    exact hG hab hp_unc hcol.symm hne.symm

end LocalColors
end GeneralizedRainbowScheme

/-! ### 2. MDS Delivery Matrix and Solvability (Theorems III.1 & V.3) -/

/-- An `m × |κ|` matrix `P : Matrix ρ κ F` over a semiring `F` is an **MDS delivery matrix** of
height `m` if every subset `S ⊆ κ` of at most `m` columns of `P` is linearly independent over `F`
(Definition III.1 line 189 and Section V.B line 557). -/
@[expose] def IsMDSDeliveryMatrix {ρ κ F : Type*} [Semiring F]
    (m : ℕ) (P : Matrix ρ κ F) : Prop :=
  ∀ S : Finset κ, S.card ≤ m → LinearIndepOn F (fun c r ↦ P r c) (S : Set κ)

lemma isMDSDeliveryMatrix_def {ρ κ F : Type*} [Semiring F] (m : ℕ) (P : Matrix ρ κ F) :
    IsMDSDeliveryMatrix m P =
      (∀ S : Finset κ, S.card ≤ m → LinearIndepOn F (fun c r ↦ P r c) (S : Set κ)) := rfl

/-- If `P : Matrix ρ κ F` is an MDS delivery matrix of height `m`, then for any subset
`S : Finset κ` with `S.card ≤ m` and any two color-packet vectors `w₁ w₂ : κ → F` that agree
outside `S` and yield the same broadcast `P *ᵥ w₁ = P *ᵥ w₂`, we have `w₁ = w₂`. -/
theorem IsMDSDeliveryMatrix.eq_of_mulVec_eq {ρ κ F : Type*} [Fintype κ] [CommRing F]
    {m : ℕ} {P : Matrix ρ κ F} (hP : IsMDSDeliveryMatrix m P)
    {S : Finset κ} (hS : S.card ≤ m) {w₁ w₂ : κ → F}
    (hout : ∀ c : κ, c ∉ S → w₁ c = w₂ c) (hmul : P *ᵥ w₁ = P *ᵥ w₂) :
    w₁ = w₂ := by
  classical
  have hlin := hP S hS
  have hsum : ∑ c ∈ S, (w₁ c - w₂ c) • (fun r ↦ P r c) = 0 := by
    ext r
    have hr := congrFun hmul r
    simp only [mulVec, dotProduct] at hr
    have hdiff : ∑ c : κ, P r c * (w₁ c - w₂ c) = 0 := by
      simp only [mul_sub, sum_sub_distrib, hr, sub_self]
    have hrestrict : ∑ c ∈ S, P r c * (w₁ c - w₂ c) = ∑ c : κ, P r c * (w₁ c - w₂ c) := by
      refine sum_subset (subset_univ S) (fun c _ hc ↦ ?_)
      rw [hout c hc, sub_self, mul_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hcomm : ∑ c ∈ S, (w₁ c - w₂ c) * P r c = ∑ c ∈ S, P r c * (w₁ c - w₂ c) :=
      sum_congr rfl (fun c _ ↦ mul_comm _ _)
    exact hcomm.trans (hrestrict.trans hdiff)
  have hzero := (linearIndepOn_finset_iff.mp hlin) (fun c ↦ w₁ c - w₂ c) hsum
  funext c
  by_cases hc : c ∈ S
  · exact sub_eq_zero.mp (hzero c hc)
  · exact hout c hc

namespace GeneralizedRainbowScheme

section MDSDelivery

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰]
  [Fintype 𝒜] [Fintype ℬ] [Fintype κ] [DecidableEq κ]

/-- The MDS delivery broadcast vector `P *ᵥ (W_{c_1}, ..., W_{c_{|Φ|}})^T` (Definition III.1,
line 192, and Section V.B, line 565). -/
@[expose] def mdsBroadcast (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) {ρ ι F : Type*} [Semiring F]
    (P : Matrix ρ κ F) (d : 𝒜 → ι) (W : ι → ℬ → F) : ρ → F :=
  P *ᵥ G.colorPacket d W

lemma mdsBroadcast_def (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) {ρ ι F : Type*} [Semiring F]
    (P : Matrix ρ κ F) (d : 𝒜 → ι) (W : ι → ℬ → F) :
    G.mdsBroadcast P d W = P *ᵥ G.colorPacket d W := rfl

/-- **MDS Color-Packet Recovery (Proof of Theorem V.3, lines 576--580)**: if `P` is an MDS delivery
matrix of height `m` with `(G.localColors a).card ≤ m`, then user `a`'s cached packets together
with the broadcast `G.mdsBroadcast P d W` uniquely determine every color packet
`G.colorPacket d W c`. -/
theorem eq_colorPacket_of_mdsBroadcast_eq [DecidableEq 𝒜]
    (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ)
    {ρ ι F : Type*} [CommRing F] {m : ℕ} {P : Matrix ρ κ F} (hP : IsMDSDeliveryMatrix m P)
    (d : 𝒜 → ι) {W₁ W₂ : ι → ℬ → F} {a : 𝒜}
    (hloc : (G.localColors a).card ≤ m)
    (hcache : ∀ (i : ι) (b : ℬ), b ∈ G.cachedPackets a → W₁ i b = W₂ i b)
    (hbroad : G.mdsBroadcast P d W₁ = G.mdsBroadcast P d W₂) :
    G.colorPacket d W₁ = G.colorPacket d W₂ :=
  hP.eq_of_mulVec_eq hloc
    (fun _ hc ↦ G.colorPacket_congr_of_notMem_localColors d hc hcache) hbroad

/-- **Full Demanded-Packet Solvability (Theorems III.1 & V.3, lines 254--259 and 568--581)**:
under `G.IsRainbowColoring` and an MDS delivery matrix `P` of height `m` with
`(G.localColors a).card ≤ m`, user `a`'s local cache and the broadcast `G.mdsBroadcast P d W`
uniquely determine every packet `W (d a) b` of user `a`'s demanded file `d a`. -/
theorem eq_demanded_packet_of_mdsBroadcast_eq [DecidableEq 𝒜]
    {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ}
    (hG : G.IsRainbowColoring) {ρ ι F : Type*} [CommRing F] {m : ℕ} {P : Matrix ρ κ F}
    (hP : IsMDSDeliveryMatrix m P) (d : 𝒜 → ι) {W₁ W₂ : ι → ℬ → F} {a : 𝒜}
    (hloc : (G.localColors a).card ≤ m)
    (hcache : ∀ (i : ι) (b : ℬ), b ∈ G.cachedPackets a → W₁ i b = W₂ i b)
    (hbroad : G.mdsBroadcast P d W₁ = G.mdsBroadcast P d W₂) (b : ℬ) :
    W₁ (d a) b = W₂ (d a) b := by
  classical
  by_cases hab : G.op a b ∈ G.coloredSet
  · have hcol_eq := congrFun (G.eq_colorPacket_of_mdsBroadcast_eq hP d hloc hcache hbroad)
      (G.pairColor (a, b))
    have hdec₁ := G.colorPacket_eq_add_cached_sum hG d W₁ hab
    have hdec₂ := G.colorPacket_eq_add_cached_sum hG d W₂ hab
    have hrest_eq :
        ∑ p ∈ (G.colorClass (G.pairColor (a, b))).erase (a, b), W₁ (d p.1) p.2 =
          ∑ p ∈ (G.colorClass (G.pairColor (a, b))).erase (a, b), W₂ (d p.1) p.2 :=
      sum_congr rfl (fun p hp ↦ hcache (d p.1) p.2 (hdec₁.2 p hp))
    rw [hdec₁.1, hdec₂.1, hrest_eq] at hcol_eq
    exact add_right_cancel hcol_eq
  · exact hcache (d a) b ((G.mem_cachedPackets_iff a b).mpr hab)

end MDSDelivery

section CentralizedBridge

variable {𝒰 κ : Type*} [DecidableEq 𝒰] [Fintype κ] [DecidableEq κ]

/-- Construction of a `CentralizedCachingScheme K N F m R` from a `GeneralizedRainbowScheme` on
`𝒜 = Fin K` and `ℬ = Fin F` equipped with an MDS delivery matrix `P : Matrix (Fin m) κ R`
(Theorem III.1, line 254, and Theorem V.3, line 568). -/
@[expose] noncomputable def toCentralizedCachingScheme {K F m : ℕ} (N : ℕ) {R : Type*} [CommRing R]
    (G : GeneralizedRainbowScheme (Fin K) (Fin F) 𝒰 κ) (P : Matrix (Fin m) κ R) :
    CentralizedCachingScheme K N F m R where
  packetUsers p _i := Finset.univ.filter (fun u : Fin K ↦ p ∈ G.cachedPackets u)
  broadcast d W := G.mdsBroadcast P d W
  decode u d cached X p := by
    classical
    exact if h : ∃ W : Fin N → Fin F → R,
        (∀ (p' : Fin F) (i' : Fin N)
          (hu : u ∈ Finset.univ.filter (fun u ↦ p' ∈ G.cachedPackets u)),
          W i' p' = cached p' i' hu) ∧
        G.mdsBroadcast P d W = X
      then (Classical.choose h) (d u) p
      else 0

/-- **Theorem III.1 (lines 254--259) and Theorem V.3 (lines 568--581)**:
For any `GeneralizedRainbowScheme` on `𝒜 = Fin K` and `ℬ = Fin F` satisfying `G.IsRainbowColoring`,
constant uncached packet count `#(G.uncachedPackets u) = Z` for all `u ∈ Fin K` (`Z ≤ F`), and an
MDS delivery matrix `P : Matrix (Fin m) κ R` with `(G.localColors u).card ≤ m` for all `u`,
`G.toCentralizedCachingScheme N P` is a valid `(R = m / F, K, M, N, F)` centralized coded caching
scheme with `M / N = 1 - Z / F` (i.e. `M = (1 - Z / F) * N`). -/
theorem isCachingScheme_toCentralizedCachingScheme {K F m Z : ℕ} (N : ℕ) {R : Type*} [CommRing R]
    (G : GeneralizedRainbowScheme (Fin K) (Fin F) 𝒰 κ) (hG : G.IsRainbowColoring)
    (P : Matrix (Fin m) κ R) (hP : IsMDSDeliveryMatrix m P)
    (hZ : ∀ u : Fin K, (G.uncachedPackets u).card = Z)
    (hloc : ∀ u : Fin K, (G.localColors u).card ≤ m) :
    (G.toCentralizedCachingScheme N P).IsCachingScheme
      ((m : ℝ) / (F : ℝ)) (((F - Z : ℕ) : ℝ) / (F : ℝ) * (N : ℝ)) ∧
      (F ≠ 0 → Z ≤ F →
        (((F - Z : ℕ) : ℝ) / (F : ℝ) * (N : ℝ)) / (N : ℝ) = 1 - (Z : ℝ) / (F : ℝ) ∨ N = 0) := by
  refine ⟨⟨?_, ?_, le_rfl⟩, ?_⟩
  · intro u
    have hpart := G.card_cachedPackets_add_card_uncachedPackets u
    rw [Fintype.card_fin, hZ u] at hpart
    have hcached_card : (G.cachedPackets u).card = F - Z := by omega
    have hprod_eq : (G.toCentralizedCachingScheme N P).userCachedPackets u =
        G.cachedPackets u ×ˢ (Finset.univ : Finset (Fin N)) := by
      ext ⟨p, i⟩
      simp [CentralizedCachingScheme.userCachedPackets_def, toCentralizedCachingScheme]
    rw [hprod_eq, card_product, card_univ, Fintype.card_fin, hcached_card]
    by_cases hF : F = 0
    · subst hF; simp
    · have hFr : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF
      push_cast
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hFr]
  · intro d W u p
    classical
    dsimp [toCentralizedCachingScheme]
    have hex : ∃ W' : Fin N → Fin F → R,
        (∀ (p' : Fin F) (i' : Fin N)
          (hu : u ∈ Finset.univ.filter (fun u ↦ p' ∈ G.cachedPackets u)),
          W' i' p' = W i' p') ∧
        G.mdsBroadcast P d W' = G.mdsBroadcast P d W := ⟨W, fun _ _ _ ↦ rfl, rfl⟩
    split_ifs
    have hspec := Classical.choose_spec hex
    exact G.eq_demanded_packet_of_mdsBroadcast_eq hG hP d (hloc u)
      (fun i' p' hp' ↦ hspec.1 p' i' (mem_filter.mpr ⟨mem_univ u, hp'⟩)) hspec.2 p
  · intro hF hZF
    by_cases hN : N = 0
    · exact .inr hN
    · left
      have hFr : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [mul_div_cancel_right₀ _ hNr, Nat.cast_sub hZF, sub_div, div_self hFr]

end CentralizedBridge
end GeneralizedRainbowScheme

/-! ### 3. Index Coding Local Chromatic Number (Definition III.2 and Remark III.3) -/

/-- The closed out-neighborhood `N⁺(i) = {j ∈ V | D.Adj i j} ∪ {i}` of a vertex `i` in a directed
graph `D : Digraph V` (Section III, line 238). -/
@[expose] def closedOutNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (i : V) : Finset V :=
  insert i (Finset.univ.filter (fun j ↦ D.Adj i j))

lemma closedOutNeighborhood_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (i : V) :
    closedOutNeighborhood D i = insert i (Finset.univ.filter (fun j ↦ D.Adj i j)) := rfl

@[simp, grind =]
lemma mem_closedOutNeighborhood_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (i j : V) :
    j ∈ closedOutNeighborhood D i ↔ j = i ∨ D.Adj i j := by
  simp [closedOutNeighborhood_def]

/-- The local chromatic number `χ_l(D) = min_c max_{i ∈ V} |c(N⁺(i))|` of a directed graph
`D : Digraph V`, minimized over all proper colorings `c` of the underlying undirected graph
`D.toSimpleGraphInclusive` obtained by ignoring edge orientations (Definition III.2,
Shanmugam et al. 2013, lines 240--245). -/
@[expose] noncomputable def localChromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] : ℕ :=
  sInf {k : ℕ | ∃ (n : ℕ) (c : D.toSimpleGraphInclusive.Coloring (Fin n)),
    ∀ i : V, ((closedOutNeighborhood D i).image c).card ≤ k}

lemma localChromaticNumber_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    localChromaticNumber D =
      sInf {k : ℕ | ∃ (n : ℕ) (c : D.toSimpleGraphInclusive.Coloring (Fin n)),
        ∀ i : V, ((closedOutNeighborhood D i).image c).card ≤ k} := rfl

/-- Any proper coloring `c : D.toSimpleGraphInclusive.Coloring α` over a finite color type `α`
whose closed out-neighborhoods each use at most `k` colors witnesses
`localChromaticNumber D ≤ k`. -/
theorem localChromaticNumber_le_of_coloring {V α : Type*} [Fintype V] [DecidableEq V]
    [Finite α] [DecidableEq α] (D : Digraph V) [DecidableRel D.Adj]
    (c : D.toSimpleGraphInclusive.Coloring α)
    {k : ℕ} (hk : ∀ i : V, ((closedOutNeighborhood D i).image c).card ≤ k) :
    localChromaticNumber D ≤ k := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [localChromaticNumber_def]
  apply Nat.sInf_le
  let e := Fintype.equivFin α
  let c' : D.toSimpleGraphInclusive.Coloring (Fin (Fintype.card α)) :=
    SimpleGraph.Coloring.mk (fun v ↦ e (c v))
      (fun {u v} hadj hcol ↦ c.valid hadj (e.injective hcol))
  refine ⟨Fintype.card α, c', fun i ↦ ?_⟩
  have himg : (closedOutNeighborhood D i).image c' =
      ((closedOutNeighborhood D i).image c).image e := by
    ext x
    simp [c', SimpleGraph.Coloring.mk]
  rw [himg, card_image_of_injective _ e.injective]
  exact hk i

namespace GeneralizedRainbowScheme

section IndexCodingBridge

variable {𝒜 ℬ 𝒰 κ : Type*} [DecidableEq 𝒰]
  [Fintype 𝒜] [Fintype ℬ] [DecidableEq 𝒜] [DecidableEq ℬ] [DecidableEq κ]

/-- The complementary index coding directed graph `Ḡ_d` associated to a `GeneralizedRainbowScheme`
on the vertex set of uncached pairs `V = {p : 𝒜 × ℬ // p ∈ G.uncachedPairs}`: a directed arc
`(p, q)` exists in `Ḡ_d` when `p ≠ q` and user `p.1` does NOT have packet `q.2` cached
(`G.op p.1 q.2 ∈ G.coloredSet`, or `p.1 = q.1`). -/
def compIndexDigraph (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    Digraph {p : 𝒜 × ℬ // p ∈ G.uncachedPairs} where
  Adj p q := p ≠ q ∧ (q.1.1 = p.1.1 ∨ G.op p.1.1 q.1.2 ∈ G.coloredSet)

/-- Decidability of adjacency in the complementary index coding digraph `G.compIndexDigraph`. -/
scoped instance instDecidableRelCompIndexDigraph
    (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) :
    DecidableRel G.compIndexDigraph.Adj := fun p q ↦
  inferInstanceAs (Decidable (p ≠ q ∧ (q.1.1 = p.1.1 ∨ G.op p.1.1 q.1.2 ∈ G.coloredSet)))

/-- Under `G.IsRainbowColoring`, the pair coloring `G.pairColor` defines a proper vertex coloring of
the underlying undirected graph `G.compIndexDigraph.toSimpleGraphInclusive`. -/
def toCompIndexColoring {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} (hG : G.IsRainbowColoring) :
    G.compIndexDigraph.toSimpleGraphInclusive.Coloring κ :=
  SimpleGraph.Coloring.mk (fun p ↦ G.pairColor p.1) (by
    intro p q hadj hcol
    rcases hadj with ⟨hne, ⟨_, hor⟩ | ⟨_, hor⟩⟩
    · rcases hor with ha | hunc
      · exact hG.ne_user_of_same_color ((G.mem_uncachedPairs_iff p.1).mp p.2)
          ((G.mem_uncachedPairs_iff q.1).mp q.2) hcol (Subtype.coe_ne_coe.mpr hne) ha.symm
      · exact hG ((G.mem_uncachedPairs_iff p.1).mp p.2) ((G.mem_uncachedPairs_iff q.1).mp q.2)
          hcol (Subtype.coe_ne_coe.mpr hne) hunc
    · rcases hor with ha | hunc
      · exact hG.ne_user_of_same_color ((G.mem_uncachedPairs_iff q.1).mp q.2)
          ((G.mem_uncachedPairs_iff p.1).mp p.2) hcol.symm (Subtype.coe_ne_coe.mpr hne.symm)
          ha.symm
      · exact hG ((G.mem_uncachedPairs_iff q.1).mp q.2) ((G.mem_uncachedPairs_iff p.1).mp p.2)
          hcol.symm (Subtype.coe_ne_coe.mpr hne.symm) hunc)

/-- For every uncached pair `p : {p // p ∈ G.uncachedPairs}`, the set of colors appearing on its
closed out-neighborhood `closedOutNeighborhood G.compIndexDigraph p` under `toCompIndexColoring`
coincides with `G.localColors p.1.1`, and therefore has cardinality `m(p.1.1, p.1.2)`. -/
theorem image_toCompIndexColoring_closedOutNeighborhood_eq
    {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} (hG : G.IsRainbowColoring)
    (p : {p : 𝒜 × ℬ // p ∈ G.uncachedPairs}) :
    (closedOutNeighborhood G.compIndexDigraph p).image (G.toCompIndexColoring hG) =
      G.localColors p.1.1 := by
  ext c
  rw [mem_image, mem_localColors_iff]
  constructor
  · rintro ⟨q, hq_mem, rfl⟩
    rw [mem_closedOutNeighborhood_iff] at hq_mem
    refine ⟨q.1, (G.mem_uncachedPairs_iff q.1).mp q.2, ?_, rfl⟩
    rcases hq_mem with rfl | ⟨_, hor⟩
    · exact .inl rfl
    · exact hor
  · rintro ⟨q, hq_unc, hor, rfl⟩
    let q' : {p : 𝒜 × ℬ // p ∈ G.uncachedPairs} := ⟨q, (G.mem_uncachedPairs_iff q).mpr hq_unc⟩
    refine ⟨q', ?_, rfl⟩
    rw [mem_closedOutNeighborhood_iff]
    by_cases hqp : q' = p
    · exact .inl hqp
    · exact .inr ⟨Ne.symm hqp, hor⟩

/-- **Remark III.3 (lines 247--249)**: Under `G.IsRainbowColoring`, the local chromatic number
`χ_l(Ḡ_d)` of the complementary index coding digraph is bounded above by `G.maxLocalColorCount`
and hence by `G.deliveryCount` (`m`). Remark III.3 states equality `m = χ_l(Ḡ_d)`, which need not
hold when `|Φ| - 1 > maxLocalColorCount` (strict inequality holds on `example62Scheme5`). -/
theorem localChromaticNumber_compIndexDigraph_le [Finite κ] {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ}
    (hG : G.IsRainbowColoring) :
    localChromaticNumber G.compIndexDigraph ≤ G.maxLocalColorCount ∧
      localChromaticNumber G.compIndexDigraph ≤ G.deliveryCount := by
  have hle : localChromaticNumber G.compIndexDigraph ≤ G.maxLocalColorCount := by
    refine localChromaticNumber_le_of_coloring G.compIndexDigraph (G.toCompIndexColoring hG)
      (fun p ↦ ?_)
    rw [G.image_toCompIndexColoring_closedOutNeighborhood_eq hG p]
    exact G.localColorCount_le_maxLocalColorCount ((G.mem_uncachedPairs_iff p.1).mp p.2)
  exact ⟨hle, hle.trans (le_max_left _ _)⟩

end IndexCodingBridge
end GeneralizedRainbowScheme

/-! ### 4. Concrete Example III.1 (lines 199--225) and Remark V.2 -/

/-- The 4 cyclic 2-element packets `ℬ = {{0, 1}, {1, 2}, {2, 3}, {3, 0}}` (representing
`{12, 23, 34, 41}` on `Fin 4`) in Example III.1 (line 200) and Example VI.1 (line 603). -/
@[expose] def example31Packet (j : Fin 4) : Finset (Fin 4) :=
  match j with
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {3, 0}

/-- The 4 colored 3-element subsets `Ĉ = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}`
(representing `{123, 124, 134, 234}`) in Example III.1 (line 200). -/
@[expose] def example31ColoredSet : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

/-- The coloring `φ : Finset (Fin 4) → Fin 4` in Example III.1 (line 218)
mapping `{0, 1, 2} ↦ 0` (`c₁`), `{0, 1, 3} ↦ 1` (`c₂`), `{0, 2, 3} ↦ 2` (`c₃`), and
`{1, 2, 3} ↦ 3` (`c₄`). -/
@[expose] def example31ElementColor (C : Finset (Fin 4)) : Fin 4 :=
  if C = {0, 1, 2} then 0
  else if C = {0, 1, 3} then 1
  else if C = {0, 2, 3} then 2
  else 3

/-- The generalized rainbow scheme of Example III.1 (lines 199--201) with
`𝒜 = Fin 4`, `ℬ = Fin 4` (via `example31Packet`), union operation `{a} ∪ B`, and `Ĉ =
example31ColoredSet`. -/
@[expose] def example31Scheme :
    GeneralizedRainbowScheme (Fin 4) (Fin 4) (Finset (Fin 4)) (Fin 4) :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun a j ↦ insert a (example31Packet j)) example31ColoredSet example31ElementColor

/-- In Example III.1, there are 8 uncached pairs and 4 active colors (`|Φ| = 4`). -/
theorem example31_activeColors_card :
    example31Scheme.uncachedPairs.card = 8 ∧ example31Scheme.activeColors.card = 4 := by
  decide

/-- In Example III.1, every uncached pair `(a, b)` has `m(a, b) = 3` (line 202: "In this example,
`m = 3`"). -/
theorem example31_localColorCount_eq_three :
    ∀ p ∈ example31Scheme.uncachedPairs, example31Scheme.localColorCount p.1 p.2 = 3 := by
  decide

/-- In Example III.1, `maxLocalColorCount = 3` and `deliveryCount = 3` (saving 1 transmission over
the 4 colors, as noted in Remark V.2, lines 533--536). -/
theorem example31_deliveryCount_eq_three :
    example31Scheme.maxLocalColorCount = 3 ∧ example31Scheme.deliveryCount = 3 := by
  decide

/-- `example31Scheme` satisfies `IsRainbowColoring`. -/
theorem isRainbowColoring_example31Scheme : example31Scheme.IsRainbowColoring := by
  intro p₁ p₂ hp₁ hp₂ hcol hne
  revert p₁ p₂ hp₁ hp₂ hcol hne
  decide

/-- The `3 × 4` MDS matrix `P` over `ZMod 2` from Example III.1 (lines 204--208):
`[[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]`. -/
@[expose] def example31Matrix : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if j = 3 ∨ j.1 = i.1 then 1 else 0

/-- `example31Matrix` is a `3 × 4` MDS delivery matrix over `ZMod 2`: every subset of at most `3`
columns of `example31Matrix` is linearly independent over `ZMod 2`. -/
theorem isMDSDeliveryMatrix_example31Matrix :
    IsMDSDeliveryMatrix 3 example31Matrix := by
  intro S hS
  rw [linearIndepOn_finset_iff]
  intro f hf c hc
  have hzero : ∀ (S : Finset (Fin 4)), S.card ≤ 3 →
      ∀ f : Fin 4 → ZMod 2, (∀ r : Fin 3, ∑ j ∈ S, f j * example31Matrix r j = 0) →
        ∀ c ∈ S, f c = 0 := by
    decide
  refine hzero S hS f (fun r ↦ ?_) c hc
  have hr := congrFun hf r
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr

/-- In Example III.1 (lines 220--222), the 3 broadcast transmissions of
`example31Scheme.mdsBroadcast example31Matrix d W` equal the exact 4-term sums from `main.tex`:
- row 0 (`c₁ + c₄`): `W (d 0) 1 + W (d 2) 0 + W (d 1) 2 + W (d 3) 1`,
- row 1 (`c₂ + c₄`): `W (d 1) 3 + W (d 3) 0 + W (d 1) 2 + W (d 3) 1`,
- row 2 (`c₃ + c₄`): `W (d 0) 2 + W (d 2) 3 + W (d 1) 2 + W (d 3) 1`. -/
theorem example31_broadcast_formulas {ι : Type*} (d : Fin 4 → ι)
    (W : ι → Fin 4 → ZMod 2) :
    example31Scheme.mdsBroadcast example31Matrix d W 0 =
        W (d 0) 1 + W (d 2) 0 + (W (d 1) 2 + W (d 3) 1) ∧
      example31Scheme.mdsBroadcast example31Matrix d W 1 =
        W (d 1) 3 + W (d 3) 0 + (W (d 1) 2 + W (d 3) 1) ∧
      example31Scheme.mdsBroadcast example31Matrix d W 2 =
        W (d 0) 2 + W (d 2) 3 + (W (d 1) 2 + W (d 3) 1) := by
  have hc0 : example31Scheme.colorClass 0 = {(0, 1), (2, 0)} := by decide
  have hc1 : example31Scheme.colorClass 1 = {(1, 3), (3, 0)} := by decide
  have hc2 : example31Scheme.colorClass 2 = {(0, 2), (2, 3)} := by decide
  have hc3 : example31Scheme.colorClass 3 = {(1, 2), (3, 1)} := by decide
  have hp0 : example31Scheme.colorPacket d W 0 = W (d 0) 1 + W (d 2) 0 := by
    rw [GeneralizedRainbowScheme.colorPacket_def, hc0]
    simp
  have hp1 : example31Scheme.colorPacket d W 1 = W (d 1) 3 + W (d 3) 0 := by
    rw [GeneralizedRainbowScheme.colorPacket_def, hc1]
    simp
  have hp2 : example31Scheme.colorPacket d W 2 = W (d 0) 2 + W (d 2) 3 := by
    rw [GeneralizedRainbowScheme.colorPacket_def, hc2]
    simp
  have hp3 : example31Scheme.colorPacket d W 3 = W (d 1) 2 + W (d 3) 1 := by
    rw [GeneralizedRainbowScheme.colorPacket_def, hc3]
    simp
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [GeneralizedRainbowScheme.mdsBroadcast_def, mulVec, dotProduct, Fin.sum_univ_four,
      example31Matrix, hp0, hp1, hp2, hp3]

end Papers.arxiv_2209_04647
