module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Rowshan, "The $m$-bipartite Ramsey
   number of the $K_{2,2}$ versus $K_{6,6}$", arXiv:2202.13167,
   https://arxiv.org/abs/2202.13167. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

/-!
# Bipartite and $m$-Bipartite Ramsey Numbers, Structural Toolkit, and Small-$m$ Impossibility

This module formalizes the foundational definitions, bipartite graph infrastructure, extremal
counting toolkit, high-degree lemma, and small-$m$ non-existence theorem from Yaser Rowshan,
*The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$* (`arXiv:2202.13167`), under
standard Lean axioms.

## Main declarations

- `bipartiteRamseyNumber`, `bipartiteRamseyNumber₂`, `mBipartiteRamseyNumber`,
  `mBipartiteRamseyNumber₂`: multicolor and two-color bipartite Ramsey numbers $BR(G_1, \dots, G_n)$
  and $m$-bipartite Ramsey numbers $BR_m(G_1, \dots, G_n)$ valued in `ℕ∞`.
- `completeBipartiteGraph_isContained_mono`, `mBipartiteRamseyNumber_le_coe_iff`,
  `mBipartiteRamseyNumber₂_le_coe_iff`, `coe_lt_mBipartiteRamseyNumber_iff`,
  `coe_lt_mBipartiteRamseyNumber₂_iff`, `mBipartiteRamseyNumber_eq_top_iff`,
  `mBipartiteRamseyNumber₂_eq_top_iff`, `mBipartiteRamseyNumber_ne_top_iff`,
  `mBipartiteRamseyNumber₂_ne_top_iff`, `mBipartiteRamseyNumber_eq_coe_iff`,
  `mBipartiteRamseyNumber₂_eq_coe_iff`, `mBipartiteRamseyNumber_eq_coe_iff_of_one_le`,
  `mBipartiteRamseyNumber₂_eq_coe_iff_of_one_le`, `bipartiteRamseyNumber_le_coe_iff`,
  `bipartiteRamseyNumber₂_le_coe_iff`, `bipartiteRamseyNumber₂_eq_coe_iff`: threshold, divergence,
  and exact finite-value equivalences.
- `mBipartiteRamseyNumber_fin_two`, `mBipartiteRamseyNumber₂_comm`,
  `mBipartiteRamseyNumber_anti_left`, `mBipartiteRamseyNumber₂_anti_left`,
  `mBipartiteRamseyNumber₂_mono_target`, `mBipartiteRamseyNumber₂_eq_of_iso`,
  `mBipartiteRamseyNumber₂_self_le_iff`, `bipartiteRamseyNumber₂_eq_sInf_mBipartiteRamseyNumber₂`,
  `bipartiteRamseyNumber₂_completeBipartiteGraph_eq`: functoriality and compatibility bridges
  linking $BR$ with $BR_m$ and `SimpleGraph.bipartiteRamsey`.
- `IsTwoColorableTo`, `isTwoColorableTo_iff_not_isEdgeRamsey₂`, `isEdgeRamsey₂_iff_forall_le`,
  `bipartiteCompl`, `bipartiteSubgraph`, `leftNeighborFinset`, `rightNeighborFinset`,
  `maxDegreeLeft`, `maxDegreeLeft_le_iff`, `exists_card_leftNeighborFinset_eq_maxDegreeLeft`,
  `maxDegreeRight`, `maxDegreeRight_le_iff`, `exists_card_rightNeighborFinset_eq_maxDegreeRight`:
  relative bipartite complement $\overline{G}$, induced bipartite subgraph $G[X', Y']$, part
  neighborhoods $N_G(v)$, maximum part degrees $\Delta(G_X)$ and $\Delta(G_Y)$, handshaking
  identities, and $2$-colorability $G \to (H, F)$.
- `graphOfLeftSets`, `graphOfRightSets`, `leftNeighborFinset_graphOfLeftSets`,
  `rightNeighborFinset_graphOfRightSets`, `completeBipartiteGraph_same_isContained_iff`,
  `completeBipartiteGraph_same_isContained_bipartiteCompl_iff`,
  `completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_sdiff_ge`,
  `completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le`,
  `completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le`,
  `completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_card_biUnion_add_le`,
  `completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge`,
  `not_k22_isContained_iff_forall_card_inter_le_one`,
  `not_k22_isContained_iff_forall_card_inter_right_le_one`,
  `sum_choose_card_rightNeighborFinset_le`, `sum_choose_sub_card_rightNeighborFinset_le`:
  neighborhood-set graph constructors, bipartite and complement containment characterizations,
  $K_{2,2}$-freeness criteria, and star double-counting inequalities.
- `k22_or_completeBipartite_bipartiteCompl_of_maxDegreeLeft_ge`,
  `k22_or_k66_bipartiteCompl_of_maxDegreeLeft_ge_twelve`: high left-part maximum degree forcing
  $K_{2,2} \subseteq G$ or $K_{6,6} \subseteq \overline{G}$.
- `mBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le`,
  `mBipartiteRamseyNumber₂_k22_k66_eq_top_of_le_six`: star-coloring impossibility establishing
  $BR_m(K_{2,2}, K_{6,6}) = \infty$ for all $m \le 6$.

## Source correspondence

Source file: `BI.tex` (`arXiv:2202.13167`):

- Abstract and Section 1 (`BI.tex` lines 96–106): `bipartiteRamseyNumber`, `bipartiteRamseyNumber₂`,
  `mBipartiteRamseyNumber`, `mBipartiteRamseyNumber₂`, and threshold/compatibility theorems.
- Section 1 notation (`BI.tex` line 163): `IsTwoColorableTo`, `bipartiteCompl`, `bipartiteSubgraph`,
  `leftNeighborFinset`, `rightNeighborFinset`, `maxDegreeLeft`, `maxDegreeRight`.
- Section 2, Lemma 2.1 (, `BI.tex` lines 168–172):
  `k22_or_completeBipartite_bipartiteCompl_of_maxDegreeLeft_ge`,
  `k22_or_k66_bipartiteCompl_of_maxDegreeLeft_ge_twelve`.
- Section 2, Theorem 2.2 (, `BI.tex` lines 174–179):
  `mBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le`,
  `mBipartiteRamseyNumber₂_k22_k66_eq_top_of_le_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_13167

open Finset
open scoped SimpleGraph

universe u

/-! ### 1. Bipartite and $m$-Bipartite Ramsey Numbers -/

section RamseyDefs

/-- The multicolor bipartite Ramsey number $BR(H)$ of a `κ`-indexed family of target graphs `H`,
defined in `ℕ∞` as the infimum of `(b : ℕ∞)` over all `b : ℕ` for which
`completeBipartiteGraph (Fin b) (Fin b)` is edge-Ramsey for `H` (taking value `⊤` when no such `b`
exists). -/
noncomputable def bipartiteRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {b : ℕ | (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H})

/-- Definitional unfolding of `bipartiteRamseyNumber`. -/
lemma bipartiteRamseyNumber_def {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    bipartiteRamseyNumber H =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {b : ℕ | (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H}) := by
  rfl

/-- The two-color bipartite Ramsey number $BR(H_0, H_1)$ of target graphs `H₀` and `H₁`, defined in
`ℕ∞` as the infimum of `(b : ℕ∞)` over all `b : ℕ` for which
`completeBipartiteGraph (Fin b) (Fin b)` satisfies `IsEdgeRamsey₂ H₀ H₁` (taking value `⊤` when no
such `b` exists). -/
noncomputable def bipartiteRamseyNumber₂ {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {b : ℕ | (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁})

/-- Definitional unfolding of `bipartiteRamseyNumber₂`. -/
lemma bipartiteRamseyNumber₂_def {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    bipartiteRamseyNumber₂ H₀ H₁ =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {b : ℕ | (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁}) := by
  rfl

/-- The multicolor $m$-bipartite Ramsey number $BR_m(H)$ of a `κ`-indexed family of target graphs
`H`, defined in `ℕ∞` as the infimum of `(b : ℕ∞)` over all `b : ℕ` for which
`completeBipartiteGraph (Fin m) (Fin b)` is edge-Ramsey for `H` (taking value `⊤` when no such `b`
exists). -/
noncomputable def mBipartiteRamseyNumber {κ : Type*} {W : κ → Type*} (m : ℕ)
    (H : ∀ i, SimpleGraph (W i)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {b : ℕ | (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H})

/-- Definitional unfolding of `mBipartiteRamseyNumber`. -/
lemma mBipartiteRamseyNumber_def {κ : Type*} {W : κ → Type*} (m : ℕ)
    (H : ∀ i, SimpleGraph (W i)) :
    mBipartiteRamseyNumber m H =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {b : ℕ | (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H}) := by
  rfl

/-- The two-color $m$-bipartite Ramsey number $BR_m(H_0, H_1)$ of target graphs `H₀` and `H₁`,
defined in `ℕ∞` as the infimum of `(b : ℕ∞)` over all `b : ℕ` for which
`completeBipartiteGraph (Fin m) (Fin b)` satisfies `IsEdgeRamsey₂ H₀ H₁` (taking value `⊤` when no
such `b` exists). -/
noncomputable def mBipartiteRamseyNumber₂ {W₀ W₁ : Type*} (m : ℕ) (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {b : ℕ | (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁})

/-- Definitional unfolding of `mBipartiteRamseyNumber₂`. -/
lemma mBipartiteRamseyNumber₂_def {W₀ W₁ : Type*} (m : ℕ) (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) :
    mBipartiteRamseyNumber₂ m H₀ H₁ =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {b : ℕ | (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁}) := by
  rfl

end RamseyDefs

/-! ### 2. Threshold Characterizations, Functoriality, and Diagonal Bridges -/

section RamseyAPI

/-- Monotonicity of `completeBipartiteGraph` under graph containment in both part sizes `m ≤ m'`
and `b ≤ b'`. -/
theorem completeBipartiteGraph_isContained_mono {m m' b b' : ℕ} (hm : m ≤ m') (hb : b ≤ b') :
    completeBipartiteGraph (Fin m) (Fin b) ⊑ completeBipartiteGraph (Fin m') (Fin b') := by
  refine ⟨⟨⟨Sum.map (Fin.castLE hm) (Fin.castLE hb), fun {x y} hxy ↦ ?_⟩,
    Function.Injective.sumMap (Fin.castLEEmb hm).injective (Fin.castLEEmb hb).injective⟩⟩
  cases x <;> cases y <;> simp_all [completeBipartiteGraph_adj]

/-- Upper threshold characterization of `mBipartiteRamseyNumber`: `mBipartiteRamseyNumber m H ≤ b`
if and only if `completeBipartiteGraph (Fin m) (Fin b)` is edge-Ramsey for `H`. -/
@[simp, grind =]
theorem mBipartiteRamseyNumber_le_coe_iff {κ : Type*} {W : κ → Type*} {m b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    mBipartiteRamseyNumber m H ≤ (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H := by
  refine ⟨fun hle ↦ ?_, fun hb ↦ sInf_le ⟨b, hb, rfl⟩⟩
  have hlt : mBipartiteRamseyNumber m H < ((b + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self b))
  rw [mBipartiteRamseyNumber_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨b', hb', rfl⟩, hlt'⟩ := hlt
  exact (completeBipartiteGraph_isContained_mono le_rfl
    (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt'))).isEdgeRamsey hb'

/-- Upper threshold characterization of `mBipartiteRamseyNumber₂`:
`mBipartiteRamseyNumber₂ m H₀ H₁ ≤ b` if and only if `completeBipartiteGraph (Fin m) (Fin b)`
satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =]
theorem mBipartiteRamseyNumber₂_le_coe_iff {W₀ W₁ : Type*} {m b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    mBipartiteRamseyNumber₂ m H₀ H₁ ≤ (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun hle ↦ ?_, fun hb ↦ sInf_le ⟨b, hb, rfl⟩⟩
  have hlt : mBipartiteRamseyNumber₂ m H₀ H₁ < ((b + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self b))
  rw [mBipartiteRamseyNumber₂_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨b', hb', rfl⟩, hlt'⟩ := hlt
  exact (completeBipartiteGraph_isContained_mono le_rfl
    (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt'))).isEdgeRamsey₂ hb'

/-- Strict lower-bound characterization of `mBipartiteRamseyNumber` against `(b : ℕ∞)`. -/
@[simp, grind =]
theorem coe_lt_mBipartiteRamseyNumber_iff {κ : Type*} {W : κ → Type*} {m b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    (b : ℕ∞) < mBipartiteRamseyNumber m H ↔
      ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H := by
  rw [← not_le, mBipartiteRamseyNumber_le_coe_iff]

/-- Strict lower-bound characterization of `mBipartiteRamseyNumber₂` against `(b : ℕ∞)`. -/
@[simp, grind =]
theorem coe_lt_mBipartiteRamseyNumber₂_iff {W₀ W₁ : Type*} {m b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (b : ℕ∞) < mBipartiteRamseyNumber₂ m H₀ H₁ ↔
      ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [← not_le, mBipartiteRamseyNumber₂_le_coe_iff]

/-- Divergence characterization of `mBipartiteRamseyNumber`: `mBipartiteRamseyNumber m H = ⊤` if
and only if no `completeBipartiteGraph (Fin m) (Fin b)` is edge-Ramsey for `H`. -/
@[simp, grind =]
theorem mBipartiteRamseyNumber_eq_top_iff {κ : Type*} {W : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    mBipartiteRamseyNumber m H = ⊤ ↔
      ∀ b : ℕ, ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H := by
  refine ⟨fun htop b ↦ coe_lt_mBipartiteRamseyNumber_iff.mp (htop ▸ ENat.natCast_lt_top b),
    fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hne
  exact h b (mBipartiteRamseyNumber_le_coe_iff.mp hb.symm.le)

/-- Divergence characterization of `mBipartiteRamseyNumber₂`: `mBipartiteRamseyNumber₂ m H₀ H₁ = ⊤`
if and only if no `completeBipartiteGraph (Fin m) (Fin b)` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =]
theorem mBipartiteRamseyNumber₂_eq_top_iff {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    mBipartiteRamseyNumber₂ m H₀ H₁ = ⊤ ↔
      ∀ b : ℕ, ¬ (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun htop b ↦ coe_lt_mBipartiteRamseyNumber₂_iff.mp (htop ▸ ENat.natCast_lt_top b),
    fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hne
  exact h b (mBipartiteRamseyNumber₂_le_coe_iff.mp hb.symm.le)

/-- Finiteness characterization of `mBipartiteRamseyNumber`. -/
theorem mBipartiteRamseyNumber_ne_top_iff {κ : Type*} {W : κ → Type*} {m : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    mBipartiteRamseyNumber m H ≠ ⊤ ↔
      ∃ b : ℕ, (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H := by
  rw [ne_eq, mBipartiteRamseyNumber_eq_top_iff, not_forall_not]

/-- Finiteness characterization of `mBipartiteRamseyNumber₂`. -/
theorem mBipartiteRamseyNumber₂_ne_top_iff {W₀ W₁ : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    mBipartiteRamseyNumber₂ m H₀ H₁ ≠ ⊤ ↔
      ∃ b : ℕ, (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [ne_eq, mBipartiteRamseyNumber₂_eq_top_iff, not_forall_not]

/-- Exact finite-value characterization of `mBipartiteRamseyNumber`:
`mBipartiteRamseyNumber m H = (b : ℕ∞)` if and only if `completeBipartiteGraph (Fin m) (Fin b)` is
edge-Ramsey for `H` and no smaller `b' < b` has this property. -/
theorem mBipartiteRamseyNumber_eq_coe_iff {κ : Type*} {W : κ → Type*} {m b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    mBipartiteRamseyNumber m H = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H ∧
        ∀ b' < b, ¬ (completeBipartiteGraph (Fin m) (Fin b')).IsEdgeRamsey H := by
  refine ⟨fun h ↦ ⟨mBipartiteRamseyNumber_le_coe_iff.mp h.le, fun b' hb' ↦
    coe_lt_mBipartiteRamseyNumber_iff.mp (h ▸ Nat.cast_lt.mpr hb')⟩, fun ⟨hb, hlt⟩ ↦ ?_⟩
  refine le_antisymm (mBipartiteRamseyNumber_le_coe_iff.mpr hb) ?_
  by_contra! hlt'
  have hne : mBipartiteRamseyNumber m H ≠ ⊤ := (lt_trans hlt' (ENat.natCast_lt_top b)).ne_top
  obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hb'] at hlt'
  exact hlt b' (Nat.cast_lt.mp hlt') (mBipartiteRamseyNumber_le_coe_iff.mp hb'.symm.le)

/-- Exact finite-value characterization of `mBipartiteRamseyNumber₂`:
`mBipartiteRamseyNumber₂ m H₀ H₁ = (b : ℕ∞)` if and only if
`completeBipartiteGraph (Fin m) (Fin b)` satisfies `IsEdgeRamsey₂ H₀ H₁` and no smaller `b' < b`
has this property. -/
theorem mBipartiteRamseyNumber₂_eq_coe_iff {W₀ W₁ : Type*} {m b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    mBipartiteRamseyNumber₂ m H₀ H₁ = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ∧
        ∀ b' < b, ¬ (completeBipartiteGraph (Fin m) (Fin b')).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun h ↦ ⟨mBipartiteRamseyNumber₂_le_coe_iff.mp h.le, fun b' hb' ↦
    coe_lt_mBipartiteRamseyNumber₂_iff.mp (h ▸ Nat.cast_lt.mpr hb')⟩, fun ⟨hb, hlt⟩ ↦ ?_⟩
  refine le_antisymm (mBipartiteRamseyNumber₂_le_coe_iff.mpr hb) ?_
  by_contra! hlt'
  have hne : mBipartiteRamseyNumber₂ m H₀ H₁ ≠ ⊤ := (lt_trans hlt' (ENat.natCast_lt_top b)).ne_top
  obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hb'] at hlt'
  exact hlt b' (Nat.cast_lt.mp hlt') (mBipartiteRamseyNumber₂_le_coe_iff.mp hb'.symm.le)

/-- Positive finite-value characterization of `mBipartiteRamseyNumber` for `1 ≤ b` via attainment
at `b` and a negative witness at `b - 1`. -/
theorem mBipartiteRamseyNumber_eq_coe_iff_of_one_le {κ : Type*} {W : κ → Type*} {m b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hb : 1 ≤ b) :
    mBipartiteRamseyNumber m H = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey H ∧
        ¬ (completeBipartiteGraph (Fin m) (Fin (b - 1))).IsEdgeRamsey H := by
  rw [mBipartiteRamseyNumber_eq_coe_iff]
  refine and_congr_right' ⟨fun h ↦ h (b - 1) (by omega), fun h b' hb' hR ↦ ?_⟩
  exact h ((completeBipartiteGraph_isContained_mono le_rfl (by omega)).isEdgeRamsey hR)

/-- Positive finite-value characterization of `mBipartiteRamseyNumber₂` for `1 ≤ b` via attainment
at `b` and a negative witness at `b - 1`. -/
theorem mBipartiteRamseyNumber₂_eq_coe_iff_of_one_le {W₀ W₁ : Type*} {m b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hb : 1 ≤ b) :
    mBipartiteRamseyNumber₂ m H₀ H₁ = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ∧
        ¬ (completeBipartiteGraph (Fin m) (Fin (b - 1))).IsEdgeRamsey₂ H₀ H₁ := by
  rw [mBipartiteRamseyNumber₂_eq_coe_iff]
  refine and_congr_right' ⟨fun h ↦ h (b - 1) (by omega), fun h b' hb' hR ↦ ?_⟩
  exact h ((completeBipartiteGraph_isContained_mono le_rfl (by omega)).isEdgeRamsey₂ hR)

/-- Upper threshold characterization of `bipartiteRamseyNumber`: `bipartiteRamseyNumber H ≤ b` if
and only if `completeBipartiteGraph (Fin b) (Fin b)` is edge-Ramsey for `H`. -/
@[simp, grind =]
theorem bipartiteRamseyNumber_le_coe_iff {κ : Type*} {W : κ → Type*} {b : ℕ}
    {H : ∀ i, SimpleGraph (W i)} :
    bipartiteRamseyNumber H ≤ (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey H := by
  refine ⟨fun hle ↦ ?_, fun hb ↦ sInf_le ⟨b, hb, rfl⟩⟩
  have hlt : bipartiteRamseyNumber H < ((b + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self b))
  rw [bipartiteRamseyNumber_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨b', hb', rfl⟩, hlt'⟩ := hlt
  have hb'le : b' ≤ b := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
  exact (completeBipartiteGraph_isContained_mono hb'le hb'le).isEdgeRamsey hb'

/-- Upper threshold characterization of `bipartiteRamseyNumber₂`:
`bipartiteRamseyNumber₂ H₀ H₁ ≤ b` if and only if `completeBipartiteGraph (Fin b) (Fin b)`
satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =]
theorem bipartiteRamseyNumber₂_le_coe_iff {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    bipartiteRamseyNumber₂ H₀ H₁ ≤ (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun hle ↦ ?_, fun hb ↦ sInf_le ⟨b, hb, rfl⟩⟩
  have hlt : bipartiteRamseyNumber₂ H₀ H₁ < ((b + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self b))
  rw [bipartiteRamseyNumber₂_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨b', hb', rfl⟩, hlt'⟩ := hlt
  have hb'le : b' ≤ b := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
  exact (completeBipartiteGraph_isContained_mono hb'le hb'le).isEdgeRamsey₂ hb'

/-- Exact finite-value characterization of `bipartiteRamseyNumber₂`. -/
theorem bipartiteRamseyNumber₂_eq_coe_iff {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    bipartiteRamseyNumber₂ H₀ H₁ = (b : ℕ∞) ↔
      (completeBipartiteGraph (Fin b) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ∧
        ∀ b' < b, ¬ (completeBipartiteGraph (Fin b') (Fin b')).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun h ↦ ⟨bipartiteRamseyNumber₂_le_coe_iff.mp h.le, fun b' hb' hR ↦ ?_⟩,
    fun ⟨hb, hlt⟩ ↦ ?_⟩
  · have hle := bipartiteRamseyNumber₂_le_coe_iff.mpr hR
    rw [h, Nat.cast_le] at hle
    omega
  · refine le_antisymm (bipartiteRamseyNumber₂_le_coe_iff.mpr hb) ?_
    by_contra! hlt'
    have hne : bipartiteRamseyNumber₂ H₀ H₁ ≠ ⊤ := (lt_trans hlt' (ENat.natCast_lt_top b)).ne_top
    obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hb'] at hlt'
    exact hlt b' (Nat.cast_lt.mp hlt') (bipartiteRamseyNumber₂_le_coe_iff.mp hb'.symm.le)

/-- Consistency between `mBipartiteRamseyNumber` over `Fin 2` via `Fin.cases` and
`mBipartiteRamseyNumber₂` for target vertex types in a common universe. -/
theorem mBipartiteRamseyNumber_fin_two {W₀ W₁ : Type u} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    mBipartiteRamseyNumber m
      (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
      (Fin.cases H₀ (fun _ ↦ H₁)) = mBipartiteRamseyNumber₂ m H₀ H₁ := by
  simp_rw [mBipartiteRamseyNumber_def, mBipartiteRamseyNumber₂_def,
    SimpleGraph.isEdgeRamsey_fin_two_iff]

/-- Symmetry of `mBipartiteRamseyNumber₂` under swapping the two target graphs. -/
theorem mBipartiteRamseyNumber₂_comm {W₀ W₁ : Type*} (m : ℕ)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    mBipartiteRamseyNumber₂ m H₀ H₁ = mBipartiteRamseyNumber₂ m H₁ H₀ := by
  have hiff : ∀ b : ℕ,
      (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₀ H₁ ↔
        (completeBipartiteGraph (Fin m) (Fin b)).IsEdgeRamsey₂ H₁ H₀ :=
    fun _ ↦ ⟨SimpleGraph.IsEdgeRamsey₂.symm, SimpleGraph.IsEdgeRamsey₂.symm⟩
  simp_rw [mBipartiteRamseyNumber₂_def, hiff]

/-- Antitonicity of `mBipartiteRamseyNumber` in the left part size `m`: for `m ≤ m'`,
`mBipartiteRamseyNumber m' H ≤ mBipartiteRamseyNumber m H`. -/
theorem mBipartiteRamseyNumber_anti_left {κ : Type*} {W : κ → Type*} {m m' : ℕ}
    {H : ∀ i, SimpleGraph (W i)} (hm : m ≤ m') :
    mBipartiteRamseyNumber m' H ≤ mBipartiteRamseyNumber m H :=
  sInf_le_sInf (Set.image_mono fun _ hb ↦
    (completeBipartiteGraph_isContained_mono hm le_rfl).isEdgeRamsey hb)

/-- Antitonicity of `mBipartiteRamseyNumber₂` in the left part size `m`: for `m ≤ m'`,
`mBipartiteRamseyNumber₂ m' H₀ H₁ ≤ mBipartiteRamseyNumber₂ m H₀ H₁`. -/
theorem mBipartiteRamseyNumber₂_anti_left {W₀ W₁ : Type*} {m m' : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hm : m ≤ m') :
    mBipartiteRamseyNumber₂ m' H₀ H₁ ≤ mBipartiteRamseyNumber₂ m H₀ H₁ :=
  sInf_le_sInf (Set.image_mono fun _ hb ↦
    (completeBipartiteGraph_isContained_mono hm le_rfl).isEdgeRamsey₂ hb)

/-- Monotonicity of `mBipartiteRamseyNumber₂` in both target graphs under graph containment
`H₀ ⊑ H₀'` and `H₁ ⊑ H₁'`. -/
theorem mBipartiteRamseyNumber₂_mono_target {W₀ W₀' W₁ W₁' : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (h₀ : H₀ ⊑ H₀') (h₁ : H₁ ⊑ H₁') :
    mBipartiteRamseyNumber₂ m H₀ H₁ ≤ mBipartiteRamseyNumber₂ m H₀' H₁' :=
  sInf_le_sInf (Set.image_mono fun _ hb ↦ hb.mono_target h₀ h₁)

/-- Invariance of `mBipartiteRamseyNumber₂` under graph isomorphisms of both target graphs. -/
theorem mBipartiteRamseyNumber₂_eq_of_iso {W₀ W₀' W₁ W₁' : Type*} {m : ℕ}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    mBipartiteRamseyNumber₂ m H₀ H₁ = mBipartiteRamseyNumber₂ m H₀' H₁' :=
  le_antisymm
    (mBipartiteRamseyNumber₂_mono_target e₀.isContained e₁.isContained)
    (mBipartiteRamseyNumber₂_mono_target e₀.isContained' e₁.isContained')

/-- Diagonal threshold bridge: `bipartiteRamseyNumber₂ H₀ H₁ ≤ b` if and only if
`mBipartiteRamseyNumber₂ b H₀ H₁ ≤ b`. -/
theorem mBipartiteRamseyNumber₂_self_le_iff {W₀ W₁ : Type*} {b : ℕ}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    bipartiteRamseyNumber₂ H₀ H₁ ≤ (b : ℕ∞) ↔ mBipartiteRamseyNumber₂ b H₀ H₁ ≤ (b : ℕ∞) := by
  rw [bipartiteRamseyNumber₂_le_coe_iff, mBipartiteRamseyNumber₂_le_coe_iff]

/-- Expressing the balanced two-color bipartite Ramsey number $BR(H_0, H_1)$ in terms of the family
of $m$-bipartite Ramsey numbers $BR_m(H_0, H_1)$ via $\inf_b \max(b, BR_b(H_0, H_1))$. -/
theorem bipartiteRamseyNumber₂_eq_sInf_mBipartiteRamseyNumber₂ {W₀ W₁ : Type*}
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    bipartiteRamseyNumber₂ H₀ H₁ =
      ⨅ b : ℕ, max (b : ℕ∞) (mBipartiteRamseyNumber₂ b H₀ H₁) := by
  refine ENat.eq_of_forall_natCast_le_iff fun c ↦ ?_
  rw [le_iInf_iff]
  refine ⟨fun hc b ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbc : b < c
    · by_contra! hlt
      have hmax : max (b : ℕ∞) (mBipartiteRamseyNumber₂ b H₀ H₁) < (c : ℕ∞) := hlt
      have hne : mBipartiteRamseyNumber₂ b H₀ H₁ ≠ ⊤ :=
        ((le_max_right _ _).trans_lt hmax).ne_top
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      have hk_lt : k < c := by
        have : (k : ℕ∞) < (c : ℕ∞) := by rw [hk]; exact (le_max_right _ _).trans_lt hmax
        exact Nat.cast_lt.mp this
      let M := max b k
      have hM_lt : M < c := max_lt hbc hk_lt
      have hM_ramsey : mBipartiteRamseyNumber₂ M H₀ H₁ ≤ (M : ℕ∞) := by
        calc
          mBipartiteRamseyNumber₂ M H₀ H₁ ≤ mBipartiteRamseyNumber₂ b H₀ H₁ :=
            mBipartiteRamseyNumber₂_anti_left (le_max_left b k)
          _ = (k : ℕ∞) := hk.symm
          _ ≤ (M : ℕ∞) := Nat.cast_le.mpr (le_max_right b k)
      have hBR_le : bipartiteRamseyNumber₂ H₀ H₁ ≤ (M : ℕ∞) :=
        mBipartiteRamseyNumber₂_self_le_iff.mpr hM_ramsey
      have hle_M : (c : ℕ∞) ≤ (M : ℕ∞) := hc.trans hBR_le
      exact (Nat.cast_le.mp hle_M).not_gt hM_lt
    · exact (Nat.cast_le.mpr (by omega : c ≤ b)).trans (le_max_left _ _)
  · by_contra! hlt
    have hne : bipartiteRamseyNumber₂ H₀ H₁ ≠ ⊤ :=
      (hlt.trans (ENat.natCast_lt_top c)).ne_top
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hne
    have hbc : b < c := Nat.cast_lt.mp (hb ▸ hlt)
    have hm_le : mBipartiteRamseyNumber₂ b H₀ H₁ ≤ (b : ℕ∞) :=
      mBipartiteRamseyNumber₂_self_le_iff.mp hb.symm.le
    have hmax_le : max (b : ℕ∞) (mBipartiteRamseyNumber₂ b H₀ H₁) ≤ (b : ℕ∞) :=
      max_le le_rfl hm_le
    exact hbc.not_ge (Nat.cast_le.mp ((h b).trans hmax_le))

end RamseyAPI

/-! ### 3. Two-Colorability, Relative Complement, Subgraphs, Neighborhoods, and Maximum Degrees -/

section BipartiteInfrastructure

/-- A simple graph `G` is $2$-colorable to `(H, F)` (denoted $G \to (H, F)$ in the paper) if `G`
admits a subgraph `G' ≤ G` such that `H` is not contained in `G'` and `F` is not contained in the
relative complement `G \ G'`. -/
def IsTwoColorableTo {V W₀ W₁ : Type*} (G : SimpleGraph V) (H : SimpleGraph W₀)
    (F : SimpleGraph W₁) : Prop :=
  ∃ G' ≤ G, ¬ (H ⊑ G') ∧ ¬ (F ⊑ G \ G')

/-- Definitional unfolding of `IsTwoColorableTo`. -/
lemma isTwoColorableTo_def {V W₀ W₁ : Type*} (G : SimpleGraph V) (H : SimpleGraph W₀)
    (F : SimpleGraph W₁) :
    IsTwoColorableTo G H F = (∃ G' ≤ G, ¬ (H ⊑ G') ∧ ¬ (F ⊑ G \ G')) := by
  rfl

/-- Characterization of `SimpleGraph.IsEdgeRamsey₂` in terms of subgraphs `G' ≤ G` and their
relative complements `G \ G'`. -/
theorem isEdgeRamsey₂_iff_forall_le {V W₀ W₁ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W₀} {F : SimpleGraph W₁} :
    G.IsEdgeRamsey₂ H F ↔ ∀ G' ≤ G, H ⊑ G' ∨ F ⊑ G \ G' := by
  classical
  rw [SimpleGraph.isEdgeRamsey₂_iff]
  refine ⟨fun hR G' hG' ↦ ?_, fun h C ↦ ?_⟩
  · let C : G.EdgeLabeling (Fin 2) :=
      SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ if G'.Adj x y then 0 else 1) (by
        intro x y _
        simp only [SimpleGraph.adj_comm])
    have h0 : C.labelGraph 0 = G' := by
      ext x y
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨hxy, hC⟩ ↦ ?_, fun hadj ↦ ⟨hG' hadj, ?_⟩⟩
      · have hmk := SimpleGraph.EdgeLabeling.get_mk
          (G := G) (K := Fin 2) (fun x y _ ↦ if G'.Adj x y then (0 : Fin 2) else 1)
          (by intro x y _; simp only [SimpleGraph.adj_comm]) x y hxy
        rw [SimpleGraph.EdgeLabeling.get_eq] at hmk
        have hEq : (if G'.Adj x y then (0 : Fin 2) else 1) = 0 := hmk.symm.trans hC
        split_ifs at hEq with hadj
        · exact hadj
        · exact absurd hEq (by decide)
      · have hmk := SimpleGraph.EdgeLabeling.get_mk
          (G := G) (K := Fin 2) (fun x y _ ↦ if G'.Adj x y then (0 : Fin 2) else 1)
          (by intro x y _; simp only [SimpleGraph.adj_comm]) x y (hG' hadj)
        rw [SimpleGraph.EdgeLabeling.get_eq] at hmk
        exact hmk.trans (by simp [hadj])
    have h1 : C.labelGraph 1 = G \ G' := by
      ext x y
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.sdiff_adj]
      refine ⟨fun ⟨hxy, hC⟩ ↦ ⟨hxy, ?_⟩, fun ⟨hxy, hnadj⟩ ↦ ⟨hxy, ?_⟩⟩
      · have hmk := SimpleGraph.EdgeLabeling.get_mk
          (G := G) (K := Fin 2) (fun x y _ ↦ if G'.Adj x y then (0 : Fin 2) else 1)
          (by intro x y _; simp only [SimpleGraph.adj_comm]) x y hxy
        rw [SimpleGraph.EdgeLabeling.get_eq] at hmk
        have hEq : (if G'.Adj x y then (0 : Fin 2) else 1) = 1 := hmk.symm.trans hC
        split_ifs at hEq with hadj
        · exact absurd hEq (by decide)
        · exact hadj
      · have hmk := SimpleGraph.EdgeLabeling.get_mk
          (G := G) (K := Fin 2) (fun x y _ ↦ if G'.Adj x y then (0 : Fin 2) else 1)
          (by intro x y _; simp only [SimpleGraph.adj_comm]) x y hxy
        rw [SimpleGraph.EdgeLabeling.get_eq] at hmk
        exact hmk.trans (by simp [hnadj])
    simpa [h0, h1] using hR C
  · have hsub : C.labelGraph 0 ≤ G := C.labelGraph_le
    have hcompl : C.labelGraph 1 = G \ C.labelGraph 0 := by
      ext x y
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.sdiff_adj,
        SimpleGraph.EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨hxy, h1⟩ ↦ ⟨hxy, fun ⟨_, h0⟩ ↦ ?_⟩, fun ⟨hxy, hn0⟩ ↦ ⟨hxy, ?_⟩⟩
      · exact absurd (h0.symm.trans h1) (by decide)
      · have hne0 : C ⟨s(x, y), hxy⟩ ≠ 0 := fun h0 ↦ hn0 ⟨hxy, h0⟩
        have hval := (C ⟨s(x, y), hxy⟩).isLt
        omega
    simpa [← hcompl] using h (C.labelGraph 0) hsub

/-- Equivalence between `IsTwoColorableTo G H F` and the negation `¬ G.IsEdgeRamsey₂ H F`. -/
@[simp, grind =]
theorem isTwoColorableTo_iff_not_isEdgeRamsey₂ {V W₀ W₁ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W₀} {F : SimpleGraph W₁} :
    IsTwoColorableTo G H F ↔ ¬ G.IsEdgeRamsey₂ H F := by
  rw [isTwoColorableTo_def, isEdgeRamsey₂_iff_forall_le]
  push Not
  rfl

section
open PaperLib

/-- Agreement between `bipartiteRamseyNumber₂` for balanced complete bipartite targets $K_{n,n}$
and `SimpleGraph.bipartiteRamsey n`. -/
theorem bipartiteRamseyNumber₂_completeBipartiteGraph_eq (n : ℕ) :
    bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin n) (Fin n))
        (completeBipartiteGraph (Fin n) (Fin n)) =
      (SimpleGraph.bipartiteRamsey n : ℕ∞) := by
  rw [bipartiteRamseyNumber₂_eq_coe_iff]
  refine ⟨?_, fun b' hb' ↦ ?_⟩
  · rw [isEdgeRamsey₂_iff_forall_le, ← SimpleGraph.isBipartiteRamsey_iff_isContained]
    exact SimpleGraph.isBipartiteRamsey_bipartiteRamsey n
  · rw [isEdgeRamsey₂_iff_forall_le, ← SimpleGraph.isBipartiteRamsey_iff_isContained]
    exact SimpleGraph.lt_bipartiteRamsey_iff.mp hb'

end

/-- The relative bipartite complement $\overline{G} = K_{X, Y} \setminus G$ of a graph `G` on
`X ⊕ Y`. -/
def bipartiteCompl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) : SimpleGraph (X ⊕ Y) :=
  completeBipartiteGraph X Y \ G

/-- Definitional unfolding of `bipartiteCompl`. -/
lemma bipartiteCompl_def {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) :
    bipartiteCompl G = completeBipartiteGraph X Y \ G := by
  rfl

/-- `bipartiteCompl G` is always a subgraph of `completeBipartiteGraph X Y`. -/
theorem bipartiteCompl_le {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) :
    bipartiteCompl G ≤ completeBipartiteGraph X Y :=
  sdiff_le

/-- Adjacency in `bipartiteCompl G` from the left part `X` to the right part `Y`. -/
@[simp, grind =]
theorem bipartiteCompl_adj_inl_inr {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (x : X) (y : Y) :
    (bipartiteCompl G).Adj (Sum.inl x) (Sum.inr y) ↔ ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  simp [bipartiteCompl_def, SimpleGraph.sdiff_adj, completeBipartiteGraph_adj]

/-- Adjacency in `bipartiteCompl G` from the right part `Y` to the left part `X`. -/
@[simp, grind =]
theorem bipartiteCompl_adj_inr_inl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (y : Y) (x : X) :
    (bipartiteCompl G).Adj (Sum.inr y) (Sum.inl x) ↔ ¬ G.Adj (Sum.inr y) (Sum.inl x) := by
  simp [bipartiteCompl_def, SimpleGraph.sdiff_adj, completeBipartiteGraph_adj]

/-- No two vertices in the left part `X` are adjacent in `bipartiteCompl G`. -/
@[simp]
theorem bipartiteCompl_adj_inl_inl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (x₁ x₂ : X) :
    ¬ (bipartiteCompl G).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  simp [bipartiteCompl_def, SimpleGraph.sdiff_adj, completeBipartiteGraph_adj]

/-- No two vertices in the right part `Y` are adjacent in `bipartiteCompl G`. -/
@[simp]
theorem bipartiteCompl_adj_inr_inr {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (y₁ y₂ : Y) :
    ¬ (bipartiteCompl G).Adj (Sum.inr y₁) (Sum.inr y₂) := by
  simp [bipartiteCompl_def, SimpleGraph.sdiff_adj, completeBipartiteGraph_adj]

/-- The bipartite subgraph $G[X', Y']$ of `G` retaining only edges between `Sum.inl '' X'` and
`Sum.inr '' Y'`. -/
def bipartiteSubgraph {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (X' : Set X) (Y' : Set Y) :
    SimpleGraph (X ⊕ Y) :=
  G.between (Sum.inl '' X') (Sum.inr '' Y')

/-- Definitional unfolding of `bipartiteSubgraph`. -/
lemma bipartiteSubgraph_def {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (X' : Set X) (Y' : Set Y) :
    bipartiteSubgraph G X' Y' = G.between (Sum.inl '' X') (Sum.inr '' Y') := by
  rfl

/-- Adjacency in `bipartiteSubgraph G X' Y'` between `Sum.inl x` and `Sum.inr y`. -/
@[simp, grind =]
theorem bipartiteSubgraph_adj_inl_inr {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (X' : Set X) (Y' : Set Y) (x : X) (y : Y) :
    (bipartiteSubgraph G X' Y').Adj (Sum.inl x) (Sum.inr y) ↔
      G.Adj (Sum.inl x) (Sum.inr y) ∧ x ∈ X' ∧ y ∈ Y' := by
  simp [bipartiteSubgraph_def, SimpleGraph.between_adj]

/-- Every `bipartiteSubgraph G X' Y'` is a subgraph of `G`. -/
theorem bipartiteSubgraph_le {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (X' : Set X) (Y' : Set Y) :
    bipartiteSubgraph G X' Y' ≤ G :=
  SimpleGraph.between_le

/-- The neighborhood $N_G(x) \subseteq Y$ of a left-part vertex `x : X` in `G`. -/
noncomputable def leftNeighborFinset {X Y : Type*} [Fintype Y] (G : SimpleGraph (X ⊕ Y))
    (x : X) : Finset Y := by
  classical
  exact Finset.univ.filter fun y : Y ↦ G.Adj (Sum.inl x) (Sum.inr y)

/-- Definitional characterization of `leftNeighborFinset`. -/
lemma leftNeighborFinset_def {X Y : Type*} [Fintype Y] (G : SimpleGraph (X ⊕ Y)) (x : X)
    [DecidablePred fun y : Y ↦ G.Adj (Sum.inl x) (Sum.inr y)] :
    leftNeighborFinset G x = Finset.univ.filter fun y : Y ↦ G.Adj (Sum.inl x) (Sum.inr y) := by
  unfold leftNeighborFinset
  congr 1

/-- Membership in `leftNeighborFinset G x`. -/
@[simp, grind =]
theorem mem_leftNeighborFinset {X Y : Type*} [Fintype Y] {G : SimpleGraph (X ⊕ Y)} {x : X} {y : Y} :
    y ∈ leftNeighborFinset G x ↔ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  simp [leftNeighborFinset]

/-- For a bipartite subgraph `G ≤ completeBipartiteGraph X Y`, the cardinality of
`leftNeighborFinset G x` equals `G.degree (Sum.inl x)`. -/
theorem card_leftNeighborFinset_eq_degree {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph X Y) (x : X) :
    (leftNeighborFinset G x).card = G.degree (Sum.inl x) := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inl x) =
      (leftNeighborFinset G x).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    cases v with
    | inl x' =>
      simp only [SimpleGraph.mem_neighborFinset, mem_map, mem_leftNeighborFinset,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
      intro hadj
      have hcomp := hG hadj
      simp [completeBipartiteGraph_adj] at hcomp
    | inr y =>
      simp [SimpleGraph.mem_neighborFinset, mem_leftNeighborFinset]
  rw [hnb, Finset.card_map]

/-- The neighborhood $N_G(y) \subseteq X$ of a right-part vertex `y : Y` in `G`. -/
noncomputable def rightNeighborFinset {X Y : Type*} [Fintype X] (G : SimpleGraph (X ⊕ Y))
    (y : Y) : Finset X := by
  classical
  exact Finset.univ.filter fun x : X ↦ G.Adj (Sum.inl x) (Sum.inr y)

/-- Definitional characterization of `rightNeighborFinset`. -/
lemma rightNeighborFinset_def {X Y : Type*} [Fintype X] (G : SimpleGraph (X ⊕ Y)) (y : Y)
    [DecidablePred fun x : X ↦ G.Adj (Sum.inl x) (Sum.inr y)] :
    rightNeighborFinset G y = Finset.univ.filter fun x : X ↦ G.Adj (Sum.inl x) (Sum.inr y) := by
  unfold rightNeighborFinset
  congr 1

/-- Membership in `rightNeighborFinset G y`. -/
@[simp, grind =]
theorem mem_rightNeighborFinset {X Y : Type*} [Fintype X] {G : SimpleGraph (X ⊕ Y)}
    {y : Y} {x : X} :
    x ∈ rightNeighborFinset G y ↔ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  simp [rightNeighborFinset]

/-- Symmetry between `rightNeighborFinset` and `leftNeighborFinset`:
`x ∈ rightNeighborFinset G y ↔ y ∈ leftNeighborFinset G x`. -/
theorem mem_rightNeighborFinset_iff_mem_leftNeighborFinset {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} {x : X} {y : Y} :
    x ∈ rightNeighborFinset G y ↔ y ∈ leftNeighborFinset G x := by
  rw [mem_rightNeighborFinset, mem_leftNeighborFinset]

/-- For a bipartite subgraph `G ≤ completeBipartiteGraph X Y`, the cardinality of
`rightNeighborFinset G y` equals `G.degree (Sum.inr y)`. -/
theorem card_rightNeighborFinset_eq_degree {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph X Y) (y : Y) :
    (rightNeighborFinset G y).card = G.degree (Sum.inr y) := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inr y) =
      (rightNeighborFinset G y).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    cases v with
    | inl x =>
      simp [SimpleGraph.mem_neighborFinset, mem_rightNeighborFinset, SimpleGraph.adj_comm]
    | inr y' =>
      simp only [SimpleGraph.mem_neighborFinset, mem_map, mem_rightNeighborFinset,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
      intro hadj
      have hcomp := hG hadj
      simp [completeBipartiteGraph_adj] at hcomp
  rw [hnb, Finset.card_map]

/-- Restricted bipartite handshaking identity between subsets `X' : Finset X` and `Y' : Finset Y`.
-/
theorem sum_card_leftNeighborFinset_inter_eq_sum_card_rightNeighborFinset_inter
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph (X ⊕ Y)) (X' : Finset X) (Y' : Finset Y) :
    ∑ x ∈ X', #(leftNeighborFinset G x ∩ Y') = ∑ y ∈ Y', #(rightNeighborFinset G y ∩ X') := by
  classical
  have hlhs : ∀ x ∈ X', #(leftNeighborFinset G x ∩ Y') =
      #(Y'.filter fun y ↦ G.Adj (Sum.inl x) (Sum.inr y)) := by
    intro x _
    congr 1
    ext y
    simp [and_comm]
  have hrhs : ∀ y ∈ Y', #(rightNeighborFinset G y ∩ X') =
      #(X'.filter fun x ↦ G.Adj (Sum.inl x) (Sum.inr y)) := by
    intro y _
    congr 1
    ext x
    simp [and_comm]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Global bipartite handshaking identity: summing `#(leftNeighborFinset G x)` over `x : X` equals
summing `#(rightNeighborFinset G y)` over `y : Y`. -/
theorem sum_card_leftNeighborFinset_eq_sum_card_rightNeighborFinset {X Y : Type*}
    [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y)) :
    ∑ x : X, #(leftNeighborFinset G x) = ∑ y : Y, #(rightNeighborFinset G y) := by
  classical
  simpa using sum_card_leftNeighborFinset_inter_eq_sum_card_rightNeighborFinset_inter G
    Finset.univ Finset.univ

/-- The maximum degree $\Delta(G_X)$ of vertices in the left part `X` of `G`. -/
noncomputable def maxDegreeLeft {X Y : Type*} [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) : ℕ :=
  Finset.univ.sup fun x : X ↦ (leftNeighborFinset G x).card

/-- Definitional unfolding of `maxDegreeLeft`. -/
lemma maxDegreeLeft_def {X Y : Type*} [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y)) :
    maxDegreeLeft G = Finset.univ.sup fun x : X ↦ (leftNeighborFinset G x).card := by
  rfl

/-- Every left-part vertex `x : X` has neighborhood size at most `maxDegreeLeft G`. -/
theorem card_leftNeighborFinset_le_maxDegreeLeft {X Y : Type*} [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) (x : X) :
    (leftNeighborFinset G x).card ≤ maxDegreeLeft G :=
  Finset.le_sup (f := fun z : X ↦ (leftNeighborFinset G z).card) (Finset.mem_univ x)

/-- Upper-bound characterization of `maxDegreeLeft`: `maxDegreeLeft G ≤ d` if and only if every
`x : X` satisfies `(leftNeighborFinset G x).card ≤ d`. -/
theorem maxDegreeLeft_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} {d : ℕ} :
    maxDegreeLeft G ≤ d ↔ ∀ x : X, (leftNeighborFinset G x).card ≤ d := by
  simp [maxDegreeLeft_def]

/-- When `X` is nonempty, some vertex `x : X` attains `maxDegreeLeft G`. -/
theorem exists_card_leftNeighborFinset_eq_maxDegreeLeft {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] (G : SimpleGraph (X ⊕ Y)) :
    ∃ x : X, (leftNeighborFinset G x).card = maxDegreeLeft G := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun z : X ↦ (leftNeighborFinset G z).card)
  exact ⟨x, hx.symm⟩

/-- The maximum degree $\Delta(G_Y)$ of vertices in the right part `Y` of `G`. -/
noncomputable def maxDegreeRight {X Y : Type*} [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) : ℕ :=
  Finset.univ.sup fun y : Y ↦ (rightNeighborFinset G y).card

/-- Definitional unfolding of `maxDegreeRight`. -/
lemma maxDegreeRight_def {X Y : Type*} [Fintype X] [Fintype Y] (G : SimpleGraph (X ⊕ Y)) :
    maxDegreeRight G = Finset.univ.sup fun y : Y ↦ (rightNeighborFinset G y).card := by
  rfl

/-- Every right-part vertex `y : Y` has neighborhood size at most `maxDegreeRight G`. -/
theorem card_rightNeighborFinset_le_maxDegreeRight {X Y : Type*} [Fintype X] [Fintype Y]
    (G : SimpleGraph (X ⊕ Y)) (y : Y) :
    (rightNeighborFinset G y).card ≤ maxDegreeRight G :=
  Finset.le_sup (f := fun z : Y ↦ (rightNeighborFinset G z).card) (Finset.mem_univ y)

/-- Upper-bound characterization of `maxDegreeRight`: `maxDegreeRight G ≤ d` if and only if every
`y : Y` satisfies `(rightNeighborFinset G y).card ≤ d`. -/
theorem maxDegreeRight_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} {d : ℕ} :
    maxDegreeRight G ≤ d ↔ ∀ y : Y, (rightNeighborFinset G y).card ≤ d := by
  simp [maxDegreeRight_def]

/-- When `Y` is nonempty, some vertex `y : Y` attains `maxDegreeRight G`. -/
theorem exists_card_rightNeighborFinset_eq_maxDegreeRight {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] (G : SimpleGraph (X ⊕ Y)) :
    ∃ y : Y, (rightNeighborFinset G y).card = maxDegreeRight G := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun z : Y ↦ (rightNeighborFinset G z).card)
  exact ⟨y, hy.symm⟩

end BipartiteInfrastructure

/-! ### 4. Construction, Containment, Complement Neighborhood, and Counting Toolkit -/

section ContainmentAndCounting

/-- Construct a bipartite graph on `X ⊕ Y` from prescribed left-neighborhood sets `N : X → Finset Y`
so that `Sum.inl x` is adjacent to `Sum.inr y` iff `y ∈ N x`. -/
def graphOfLeftSets {X Y : Type*} (N : X → Finset Y) : SimpleGraph (X ⊕ Y) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr y => y ∈ N x
    | Sum.inr y, Sum.inl x => y ∈ N x
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Adjacency in `graphOfLeftSets N` from `Sum.inl x` to `Sum.inr y`. -/
@[simp, grind =]
theorem graphOfLeftSets_adj_inl_inr {X Y : Type*} (N : X → Finset Y) (x : X) (y : Y) :
    (graphOfLeftSets N).Adj (Sum.inl x) (Sum.inr y) ↔ y ∈ N x :=
  Iff.rfl

/-- Adjacency in `graphOfLeftSets N` from `Sum.inr y` to `Sum.inl x`. -/
@[simp, grind =]
theorem graphOfLeftSets_adj_inr_inl {X Y : Type*} (N : X → Finset Y) (y : Y) (x : X) :
    (graphOfLeftSets N).Adj (Sum.inr y) (Sum.inl x) ↔ y ∈ N x :=
  Iff.rfl

/-- No two left-part vertices are adjacent in `graphOfLeftSets N`. -/
@[simp]
theorem graphOfLeftSets_adj_inl_inl {X Y : Type*} (N : X → Finset Y) (x₁ x₂ : X) :
    ¬ (graphOfLeftSets N).Adj (Sum.inl x₁) (Sum.inl x₂) :=
  id

/-- No two right-part vertices are adjacent in `graphOfLeftSets N`. -/
@[simp]
theorem graphOfLeftSets_adj_inr_inr {X Y : Type*} (N : X → Finset Y) (y₁ y₂ : Y) :
    ¬ (graphOfLeftSets N).Adj (Sum.inr y₁) (Sum.inr y₂) :=
  id

/-- Every `graphOfLeftSets N` is a subgraph of `completeBipartiteGraph X Y`. -/
theorem graphOfLeftSets_le_completeBipartiteGraph {X Y : Type*} (N : X → Finset Y) :
    graphOfLeftSets N ≤ completeBipartiteGraph X Y := by
  rintro (x | y) (x' | y') h <;>
    simp [graphOfLeftSets, completeBipartiteGraph_adj] at h ⊢

/-- Left-neighborhood recovery for `graphOfLeftSets`:
`leftNeighborFinset (graphOfLeftSets N) x = N x`. -/
@[simp]
theorem leftNeighborFinset_graphOfLeftSets {X Y : Type*} [Fintype Y] (N : X → Finset Y) (x : X) :
    leftNeighborFinset (graphOfLeftSets N) x = N x := by
  ext y
  simp

/-- Construct a bipartite graph on `X ⊕ Y` from prescribed right-neighborhood sets
`B : Y → Finset X` so that `Sum.inl x` is adjacent to `Sum.inr y` iff `x ∈ B y`. -/
def graphOfRightSets {X Y : Type*} (B : Y → Finset X) : SimpleGraph (X ⊕ Y) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr y => x ∈ B y
    | Sum.inr y, Sum.inl x => x ∈ B y
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Adjacency in `graphOfRightSets B` from `Sum.inl x` to `Sum.inr y`. -/
@[simp, grind =]
theorem graphOfRightSets_adj_inl_inr {X Y : Type*} (B : Y → Finset X) (x : X) (y : Y) :
    (graphOfRightSets B).Adj (Sum.inl x) (Sum.inr y) ↔ x ∈ B y :=
  Iff.rfl

/-- Adjacency in `graphOfRightSets B` from `Sum.inr y` to `Sum.inl x`. -/
@[simp, grind =]
theorem graphOfRightSets_adj_inr_inl {X Y : Type*} (B : Y → Finset X) (y : Y) (x : X) :
    (graphOfRightSets B).Adj (Sum.inr y) (Sum.inl x) ↔ x ∈ B y :=
  Iff.rfl

/-- No two left-part vertices are adjacent in `graphOfRightSets B`. -/
@[simp]
theorem graphOfRightSets_adj_inl_inl {X Y : Type*} (B : Y → Finset X) (x₁ x₂ : X) :
    ¬ (graphOfRightSets B).Adj (Sum.inl x₁) (Sum.inl x₂) :=
  id

/-- No two right-part vertices are adjacent in `graphOfRightSets B`. -/
@[simp]
theorem graphOfRightSets_adj_inr_inr {X Y : Type*} (B : Y → Finset X) (y₁ y₂ : Y) :
    ¬ (graphOfRightSets B).Adj (Sum.inr y₁) (Sum.inr y₂) :=
  id

/-- Every `graphOfRightSets B` is a subgraph of `completeBipartiteGraph X Y`. -/
theorem graphOfRightSets_le_completeBipartiteGraph {X Y : Type*} (B : Y → Finset X) :
    graphOfRightSets B ≤ completeBipartiteGraph X Y := by
  rintro (x | y) (x' | y') h <;>
    simp [graphOfRightSets, completeBipartiteGraph_adj] at h ⊢

/-- Right-neighborhood recovery for `graphOfRightSets`:
`rightNeighborFinset (graphOfRightSets B) y = B y`. -/
@[simp]
theorem rightNeighborFinset_graphOfRightSets {X Y : Type*} [Fintype X] (B : Y → Finset X) (y : Y) :
    rightNeighborFinset (graphOfRightSets B) y = B y := by
  ext x
  simp

private lemma card_preimage_eq_of_forall_mem {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {S : Finset β} (hS : ∀ z ∈ S, ∃ a : α, z = f a) :
    (S.preimage f hf.injOn).card = S.card := by
  have hmap : (S.preimage f hf.injOn).map ⟨f, hf⟩ = S := by
    ext z
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ha, hza⟩ ↦ hza ▸ ha, fun hz ↦ by obtain ⟨a, rfl⟩ := hS z hz; exact ⟨a, hz, rfl⟩⟩
  rw [← Finset.card_map ⟨f, hf⟩, hmap]

private lemma exists_finsets_of_isCompleteBetween_inl {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    (hG : G ≤ completeBipartiteGraph X Y) {L R : Finset (X ⊕ Y)} {s t : ℕ}
    (hL : L.card = s) (hR : R.card = t) (hcomp : G.IsCompleteBetween L R)
    {x₀ : X} (hx₀ : Sum.inl x₀ ∈ L) {z₀ : X ⊕ Y} (hz₀ : z₀ ∈ R) :
    ∃ (A : Finset X) (B : Finset Y), A.card = s ∧ B.card = t ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b) := by
  have hRinr : ∀ z ∈ R, ∃ y : Y, z = Sum.inr y := fun z hz ↦ by
    have hadj := hG (hcomp hx₀ hz)
    cases z with
    | inl _ => simp [completeBipartiteGraph_adj] at hadj
    | inr y => exact ⟨y, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hRinr z₀ hz₀
  have hLinl : ∀ w ∈ L, ∃ x : X, w = Sum.inl x := fun w hw ↦ by
    have hadj := hG (hcomp hw hz₀)
    rw [hy₀] at hadj
    cases w with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => simp [completeBipartiteGraph_adj] at hadj
  exact ⟨L.preimage Sum.inl Sum.inl_injective.injOn, R.preimage Sum.inr Sum.inr_injective.injOn,
    (card_preimage_eq_of_forall_mem Sum.inl_injective hLinl).trans hL,
    (card_preimage_eq_of_forall_mem Sum.inr_injective hRinr).trans hR,
    fun _ ha _ hb ↦ hcomp (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)⟩

/-- Characterization of balanced $K_{k,k}$-containment in a bipartite subgraph
`G ≤ completeBipartiteGraph X Y` via `k`-element subsets `A : Finset X` and `B : Finset Y`. -/
theorem completeBipartiteGraph_same_isContained_iff {X Y : Type*}
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y) {k : ℕ} :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ G ↔
      ∃ (A : Finset X) (B : Finset Y), A.card = k ∧ B.card = k ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b) := by
  classical
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
  simp only [Fintype.card_fin]
  refine ⟨fun ⟨L, R, hL, hR, hcomp⟩ ↦ ?_, fun ⟨A, B, hA, hB, hAB⟩ ↦ ?_⟩
  · cases k with
    | zero => exact ⟨∅, ∅, rfl, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | succ k' =>
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      cases hu₀' : u₀ with
      | inl x₀ =>
        exact exists_finsets_of_isCompleteBetween_inl hG hL hR hcomp (hu₀' ▸ hu₀) hv₀
      | inr y₀ =>
        have hadj := hG (hcomp hu₀ hv₀)
        rw [hu₀'] at hadj
        cases hv₀' : v₀ with
        | inl x₀ =>
          exact exists_finsets_of_isCompleteBetween_inl hG hR hL
            (fun _ hv _ hu ↦ (hcomp hu hv).symm) (hv₀' ▸ hv₀) hu₀
        | inr _ =>
          rw [hv₀'] at hadj
          simp [completeBipartiteGraph_adj] at hadj
  · refine ⟨A.map ⟨Sum.inl, Sum.inl_injective⟩, B.map ⟨Sum.inr, Sum.inr_injective⟩,
      by simp [hA], by simp [hB], fun u hu v hv ↦ ?_⟩
    rw [mem_coe, mem_map] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    exact hAB a ha b hb

/-- Characterization of balanced $K_{k,k}$-containment in `bipartiteCompl G` via `k`-element
anti-complete subsets `A : Finset X` and `B : Finset Y`. -/
theorem completeBipartiteGraph_same_isContained_bipartiteCompl_iff {X Y : Type*}
    {G : SimpleGraph (X ⊕ Y)} {k : ℕ} :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G ↔
      ∃ (A : Finset X) (B : Finset Y), A.card = k ∧ B.card = k ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj (Sum.inl a) (Sum.inr b) := by
  rw [completeBipartiteGraph_same_isContained_iff (bipartiteCompl_le G)]
  simp only [bipartiteCompl_adj_inl_inr]

/-- Complement neighborhood-union criterion relative to `W : Finset Y`: if `A : Finset X` has
cardinality `k` and at least `k` vertices of `W` avoid `A.biUnion (leftNeighborFinset G)`, then
`completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G`. -/
theorem completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_sdiff_ge {X Y : Type*}
    [Fintype Y] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} {k : ℕ}
    {A : Finset X} {W : Finset Y} (hA : A.card = k)
    (hW : k ≤ (W \ A.biUnion (leftNeighborFinset G)).card) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G := by
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hW
  rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff]
  refine ⟨A, B, hA, hBcard, fun a ha b hb hadj ↦ ?_⟩
  have hb' := Finset.mem_sdiff.mp (hBsub hb)
  exact hb'.2 (Finset.mem_biUnion.mpr ⟨a, ha, mem_leftNeighborFinset.mpr hadj⟩)

/-- Complement neighborhood-intersection criterion relative to `W : Finset Y`: if `A.card = k` and
`(W ∩ A.biUnion (leftNeighborFinset G)).card + k ≤ W.card`, then
`completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G`. -/
theorem completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le {X Y : Type*}
    [Fintype Y] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} {k : ℕ}
    {A : Finset X} {W : Finset Y} (hA : A.card = k)
    (hW : (W ∩ A.biUnion (leftNeighborFinset G)).card + k ≤ W.card) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G := by
  apply completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_sdiff_ge hA (W := W)
  have hadd := Finset.card_sdiff_add_card_inter W (A.biUnion (leftNeighborFinset G))
  omega

/-- Global complement neighborhood-union criterion: if `A : Finset X` has `A.card = k` and
`(A.biUnion (leftNeighborFinset G)).card + k ≤ Fintype.card Y`, then
`completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G`. -/
theorem completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
    {X Y : Type*} [Fintype Y] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} {k : ℕ}
    {A : Finset X} (hA : A.card = k)
    (hY : (A.biUnion (leftNeighborFinset G)).card + k ≤ Fintype.card Y) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G := by
  refine completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    (W := Finset.univ) hA ?_
  simpa using hY

/-- Exact characterization of $K_{k,k}$-containment in `bipartiteCompl G` via the union of left
neighborhoods over a `k`-element subset `A : Finset X`. -/
theorem completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_card_biUnion_add_le
    {X Y : Type*} [Fintype Y] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} {k : ℕ} :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G ↔
      ∃ A : Finset X, A.card = k ∧
        (A.biUnion (leftNeighborFinset G)).card + k ≤ Fintype.card Y := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hY⟩ ↦
    completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le hA hY⟩
  rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff] at h
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  refine ⟨A, hA, ?_⟩
  have hdisj : Disjoint (A.biUnion (leftNeighborFinset G)) B := by
    rw [Finset.disjoint_left]
    intro y hy hyB
    obtain ⟨a, ha, hay⟩ := Finset.mem_biUnion.mp hy
    exact hAB a ha y hyB (mem_leftNeighborFinset.mp hay)
  have hle := Finset.card_le_univ (A.biUnion (leftNeighborFinset G) ∪ B)
  rw [Finset.card_union_of_disjoint hdisj, hB] at hle
  exact hle

/-- Exact characterization of $K_{k,k}$-containment in `bipartiteCompl G` via right neighborhoods
disjoint from a `k`-element subset `A : Finset X`. -/
theorem completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] {G : SimpleGraph (X ⊕ Y)} {k : ℕ} :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G ↔
      ∃ A : Finset X, A.card = k ∧
        k ≤ (Finset.univ.filter fun y : Y ↦ Disjoint (rightNeighborFinset G y) A).card := by
  classical
  rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_card_biUnion_add_le]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  have hfilt : (Finset.univ.filter fun y : Y ↦ Disjoint (rightNeighborFinset G y) A) =
      Finset.univ \ A.biUnion (leftNeighborFinset G) := by
    ext y
    simp [Finset.disjoint_right]
  rw [hfilt]
  have hsub : A.biUnion (leftNeighborFinset G) ⊆ Finset.univ := Finset.subset_univ _
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_univ] at hadd
  omega

/-- $K_{2,2}$-freeness characterization via pairwise left-neighborhood intersections: for a
bipartite subgraph `G ≤ completeBipartiteGraph X Y`, `¬ (K_{2,2} ⊑ G)` holds iff every pair of
distinct left vertices shares at most one neighbor. -/
theorem not_k22_isContained_iff_forall_card_inter_le_one {X Y : Type*} [Fintype Y]
    [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) ↔
      ∀ x₁ x₂ : X, x₁ ≠ x₂ → (leftNeighborFinset G x₁ ∩ leftNeighborFinset G x₂).card ≤ 1 := by
  classical
  rw [completeBipartiteGraph_same_isContained_iff hG]
  refine ⟨fun hnot x₁ x₂ hne ↦ ?_, fun hinter ⟨A, B, hA, hB, hAB⟩ ↦ ?_⟩
  · by_contra! hgt
    have hge2 : 2 ≤ (leftNeighborFinset G x₁ ∩ leftNeighborFinset G x₂).card := hgt
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge2
    refine hnot ⟨{x₁, x₂}, B, Finset.card_pair hne, hBcard, fun a ha b hb ↦ ?_⟩
    have hb' := Finset.mem_inter.mp (hBsub hb)
    rcases Finset.mem_insert.mp ha with rfl | ha₂
    · exact mem_leftNeighborFinset.mp hb'.1
    · rw [Finset.mem_singleton.mp ha₂]
      exact mem_leftNeighborFinset.mp hb'.2
  · obtain ⟨x₁, x₂, hne, rfl⟩ := Finset.card_eq_two.mp hA
    have hsub : B ⊆ leftNeighborFinset G x₁ ∩ leftNeighborFinset G x₂ := fun b hb ↦
      Finset.mem_inter.mpr ⟨mem_leftNeighborFinset.mpr (hAB x₁ (by simp) b hb),
        mem_leftNeighborFinset.mpr (hAB x₂ (by simp) b hb)⟩
    have hcard := (Finset.card_le_card hsub).trans (hinter x₁ x₂ hne)
    omega

/-- Dual $K_{2,2}$-freeness characterization via pairwise right-neighborhood intersections. -/
theorem not_k22_isContained_iff_forall_card_inter_right_le_one {X Y : Type*}
    [Fintype X] [DecidableEq X] {G : SimpleGraph (X ⊕ Y)}
    (hG : G ≤ completeBipartiteGraph X Y) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) ↔
      ∀ y₁ y₂ : Y, y₁ ≠ y₂ → (rightNeighborFinset G y₁ ∩ rightNeighborFinset G y₂).card ≤ 1 := by
  classical
  rw [completeBipartiteGraph_same_isContained_iff hG]
  refine ⟨fun hnot y₁ y₂ hne ↦ ?_, fun hinter ⟨A, B, hA, hB, hAB⟩ ↦ ?_⟩
  · by_contra! hgt
    have hge2 : 2 ≤ (rightNeighborFinset G y₁ ∩ rightNeighborFinset G y₂).card := hgt
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge2
    refine hnot ⟨A, {y₁, y₂}, hAcard, Finset.card_pair hne, fun a ha b hb ↦ ?_⟩
    have ha' := Finset.mem_inter.mp (hAsub ha)
    rcases Finset.mem_insert.mp hb with rfl | hb₂
    · exact mem_rightNeighborFinset.mp ha'.1
    · rw [Finset.mem_singleton.mp hb₂]
      exact mem_rightNeighborFinset.mp ha'.2
  · obtain ⟨y₁, y₂, hne, rfl⟩ := Finset.card_eq_two.mp hB
    have hsub : A ⊆ rightNeighborFinset G y₁ ∩ rightNeighborFinset G y₂ := fun a ha ↦
      Finset.mem_inter.mpr ⟨mem_rightNeighborFinset.mpr (hAB a ha y₁ (by simp)),
        mem_rightNeighborFinset.mpr (hAB a ha y₂ (by simp))⟩
    have hcard := (Finset.card_le_card hsub).trans (hinter y₁ y₂ hne)
    omega

/-- Star double-counting bound on right-part degrees in a $K_{s,s}$-free bipartite subgraph
`G ≤ completeBipartiteGraph X Y`. -/
theorem sum_choose_card_rightNeighborFinset_le {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} {s : ℕ} (hG : G ≤ completeBipartiteGraph X Y)
    (hfree : ¬ (completeBipartiteGraph (Fin s) (Fin s) ⊑ G)) :
    ∑ y : Y, (rightNeighborFinset G y).card.choose s ≤ (s - 1) * (Fintype.card X).choose s := by
  classical
  have hdeg : ∀ y : Y, (rightNeighborFinset G y).card = G.degree (Sum.inr y) :=
    card_rightNeighborFinset_eq_degree hG
  simp_rw [hdeg]
  exact SimpleGraph.sum_choose_degree_inr_le_of_free_completeBipartiteGraph hG hfree

/-- Complement star double-counting bound: if `bipartiteCompl G` is $K_{t,t}$-free, then
`∑ y : Y, (Fintype.card X - (rightNeighborFinset G y).card).choose t ≤ (t - 1) * (|X|).choose t`.
-/
theorem sum_choose_sub_card_rightNeighborFinset_le {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} {t : ℕ}
    (hfree : ¬ (completeBipartiteGraph (Fin t) (Fin t) ⊑ bipartiteCompl G)) :
    ∑ y : Y, (Fintype.card X - (rightNeighborFinset G y).card).choose t ≤
      (t - 1) * (Fintype.card X).choose t := by
  classical
  have hcompl_card : ∀ y : Y,
      (rightNeighborFinset (bipartiteCompl G) y).card =
        Fintype.card X - (rightNeighborFinset G y).card := by
    intro y
    have hsdiff : rightNeighborFinset (bipartiteCompl G) y =
        Finset.univ \ rightNeighborFinset G y := by
      ext x
      simp
    rw [hsdiff]
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (rightNeighborFinset G y))
    rw [Finset.card_univ] at hadd
    omega
  simp_rw [← hcompl_card]
  exact sum_choose_card_rightNeighborFinset_le (bipartiteCompl_le G) hfree

end ContainmentAndCounting

/-! ### 5. High Left-Part Maximum Degree Forces $K_{2,2}$ or Complement $K_{6,6}$ -/

section HighMaxDegree

/-- General high-degree forcing lemma: if `k + 1 ≤ Fintype.card X`,
`G ≤ completeBipartiteGraph X Y`, and `2 * k ≤ maxDegreeLeft G`, then either $K_{2,2} \subseteq G$
or $K_{k,k} \subseteq \overline{G}$. -/
theorem k22_or_completeBipartite_bipartiteCompl_of_maxDegreeLeft_ge {X Y : Type*}
    [Fintype X] [Fintype Y] {k : ℕ} (hm : k + 1 ≤ Fintype.card X) {G : SimpleGraph (X ⊕ Y)}
    (hG : G ≤ completeBipartiteGraph X Y) (hΔ : 2 * k ≤ maxDegreeLeft G) :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G ∨
      completeBipartiteGraph (Fin k) (Fin k) ⊑ bipartiteCompl G := by
  classical
  by_cases hk22 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G
  · exact Or.inl hk22
  · right
    have hinter := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
    have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
    have hx_ge : 2 * k ≤ (leftNeighborFinset G x).card := hx.symm ▸ hΔ
    obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hx_ge
    have herase : k ≤ (Finset.univ.erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq herase
    refine completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := Y') hAcard ?_
    have hbi : Y' ∩ A.biUnion (leftNeighborFinset G) =
        A.biUnion (fun x' ↦ Y' ∩ leftNeighborFinset G x') := Finset.inter_biUnion Y' A _
    have hcard_le : (Y' ∩ A.biUnion (leftNeighborFinset G)).card ≤ k := by
      rw [hbi]
      calc
        (A.biUnion (fun x' ↦ Y' ∩ leftNeighborFinset G x')).card
          ≤ ∑ x' ∈ A, (Y' ∩ leftNeighborFinset G x').card := Finset.card_biUnion_le
        _ ≤ ∑ _x' ∈ A, 1 := by
          refine Finset.sum_le_sum fun x' hx' ↦ ?_
          have hne : x ≠ x' := (Finset.mem_erase.mp (hAsub hx')).1.symm
          have hsub_inter : Y' ∩ leftNeighborFinset G x' ⊆
              leftNeighborFinset G x ∩ leftNeighborFinset G x' :=
            Finset.inter_subset_inter_right hY'sub
          exact (Finset.card_le_card hsub_inter).trans (hinter x x' hne)
        _ = k := by simp [hAcard]
    omega

/-- High left-part maximum degree forcing for $K_{2,2}$ versus $K_{6,6}$: if `7 ≤ Fintype.card X`,
`G ≤ completeBipartiteGraph X Y`, and `12 ≤ maxDegreeLeft G`, then either $K_{2,2} \subseteq G$ or
$K_{6,6} \subseteq \overline{G}$. -/
theorem k22_or_k66_bipartiteCompl_of_maxDegreeLeft_ge_twelve {X Y : Type*}
    [Fintype X] [Fintype Y] (hm : 7 ≤ Fintype.card X) {G : SimpleGraph (X ⊕ Y)}
    (hG : G ≤ completeBipartiteGraph X Y) (hΔ : 12 ≤ maxDegreeLeft G) :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G ∨
      completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G :=
  k22_or_completeBipartite_bipartiteCompl_of_maxDegreeLeft_ge (k := 6) hm hG hΔ

end HighMaxDegree

/-! ### 6. Small-$m$ Star-Coloring Impossibility for $m$-Bipartite Ramsey Numbers -/

section SmallMImpossibility

/-- General star-coloring impossibility: whenever `2 ≤ s`, `1 ≤ t`, and `m ≤ t`, the two-color
$m$-bipartite Ramsey number $BR_m(K_{s,s}, K_{t,t})$ diverges (`= ⊤`), witnessed by $G = \bot$ for
$m = 0$ and the star $G = K_{1,b}$ (with complement $K_{m-1,b}$) for $1 \le m \le t$. -/
theorem mBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le {m s t : ℕ}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hm : m ≤ t) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin s) (Fin s))
      (completeBipartiteGraph (Fin t) (Fin t)) = ⊤ := by
  rw [mBipartiteRamseyNumber₂_eq_top_iff]
  intro b
  rw [← isTwoColorableTo_iff_not_isEdgeRamsey₂, isTwoColorableTo_def]
  cases m with
  | zero =>
    refine ⟨⊥, bot_le, ?_, ?_⟩
    · rw [completeBipartiteGraph_same_isContained_iff bot_le]
      rintro ⟨A, _, hA, _, _⟩
      have hcard := Finset.card_le_univ A
      simp [hA] at hcard
      omega
    · rw [← bipartiteCompl_def, completeBipartiteGraph_same_isContained_bipartiteCompl_iff]
      rintro ⟨A, _, hA, _, _⟩
      have hcard := Finset.card_le_univ A
      simp [hA] at hcard
      omega
  | succ m' =>
    let G : SimpleGraph (Fin (m' + 1) ⊕ Fin b) :=
      graphOfLeftSets fun x ↦ if x.1 = 0 then Finset.univ else ∅
    have hG : G ≤ completeBipartiteGraph (Fin (m' + 1)) (Fin b) :=
      graphOfLeftSets_le_completeBipartiteGraph _
    refine ⟨G, hG, ?_, ?_⟩
    · rw [completeBipartiteGraph_same_isContained_iff hG]
      rintro ⟨A, B, hA, hB, hAB⟩
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hsub : A ⊆ {0} := by
        intro x hx
        have hadj : y₀ ∈ (if x.1 = 0 then Finset.univ else ∅) := hAB x hx y₀ hy₀
        split_ifs at hadj with hx0
        · exact Finset.mem_singleton.mpr (Fin.ext hx0)
        · exact (Finset.notMem_empty y₀ hadj).elim
      have hle := Finset.card_le_card hsub
      simp [hA] at hle
      omega
    · rw [← bipartiteCompl_def, completeBipartiteGraph_same_isContained_bipartiteCompl_iff]
      rintro ⟨A, B, hA, hB, hAB⟩
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have h0not : (0 : Fin (m' + 1)) ∉ A := by
        intro h0A
        exact hAB 0 h0A y₀ hy₀ (by simp [G])
      have hsub : A ⊆ Finset.univ.erase 0 := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hEq ↦ h0not (hEq ▸ hx), Finset.mem_univ x⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        hA] at hle
      omega

/-- Non-existence of $BR_m(K_{2,2}, K_{6,6})$ for $m \le 6$:
`mBipartiteRamseyNumber₂ m K_{2,2} K_{6,6} = ⊤` for all `m ≤ 6`. -/
theorem mBipartiteRamseyNumber₂_k22_k66_eq_top_of_le_six {m : ℕ} (hm : m ≤ 6) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) = ⊤ :=
  mBipartiteRamseyNumber₂_completeBipartiteGraph_eq_top_of_le (by decide) (by decide) hm

end SmallMImpossibility

end Papers.arxiv_2202_13167
