module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Goorevitch, Ron Holzman, "Rainbow
   triangles in families of triangles", arXiv:2209.15493, https://arxiv.org/abs/2209.15493.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15493.DistinctUpper
public import Papers.arxiv_2209_15493.ExtremalFamily
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.Extremal.RuzsaSzemeredi

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Multiset Triangle Families (Section 3 and Theorem 3.1)

Formalization of Section 3 of Goorevitch and Holzman, *Rainbow triangles in families of
triangles* (`arXiv:2209.15493`), treating families of not necessarily distinct triangles on `n`
vertices under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15493.count_le_two_of_isMultisetRainbowTriangleFree`: each triangle
  appears at most twice in a rainbow-triangle-free triangle multiset.
* `Papers.arxiv_2209_15493.distinctTriangles`,
  `Papers.arxiv_2209_15493.repeatedTriangles`: decomposition `𝒯 = 𝒯₁ + 𝒯₂`, with
  `8 * #𝒯₁ ≤ n^2` and `unionGraph 𝒯₂` locally linear with `cliqueFinset 3 = 𝒯₂`.
* `Papers.arxiv_2209_15493.locallyLinear_card_cliqueFinset_lt`,
  `Papers.arxiv_2209_15493.ruzsaSzemerediNumberNat_isLittleO`: the Ruzsa–Szemerédi `(6, 3)`
  `o(n^2)` bound derived directly from Mathlib's triangle removal lemma.
* `Papers.arxiv_2209_15493.multiset_upper_bound_eps`,
  `Papers.arxiv_2209_15493.multiset_upper_bound_add_littleO`,
  `Papers.arxiv_2209_15493.multiset_upper_bound_mul_littleO`,
  `Papers.arxiv_2209_15493.maxRainbowFreeMultisetCard`,
  `Papers.arxiv_2209_15493.maxRainbowFreeMultisetCard_isLittleO`: Theorem 3.1 in `ε`-`N`,
  additive `o(n^2)`, and multiplicative `1 + o(1)` forms, and exact asymptotic behavior of the
  extremal function.
* `Papers.arxiv_2209_15493.smallNineExample`: the 12-triangle multiset on 9 vertices from
  Figure 5 beating `n^2 / 8`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.15493`, Section 3):
* `main.tex:274`: `count_le_two_of_isMultisetRainbowTriangleFree`, `distinctTriangles`,
  `repeatedTriangles`, `distinctTriangles_val_add_repeatedTriangles_val`.
* `main.tex:276-284`: `locallyLinear_unionGraph_repeatedTriangles`,
  `cliqueFinset_unionGraph_repeatedTriangles`, `locallyLinear_card_cliqueFinset_lt`,
  `ruzsaSzemerediNumberNat_isLittleO`.
* `main.tex:285-289` (Theorem 3.1): `multiset_upper_bound_eps`,
  `multiset_upper_bound_add_littleO`, `multiset_upper_bound_mul_littleO`,
  `maxRainbowFreeMultisetCard`, `maxRainbowFreeMultisetCard_isLittleO`.
* `main.tex:291-298` & Figure 5 (`small_case.png`): `baseSix`,
  `smallNineExample`, `isMultisetRainbowTriangleFree_smallNineExample`,
  `smallNineExample_beats_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_15493

open Finset

/-! ### Multiplicity bound and decomposition `𝒯 = 𝒯₁ + 𝒯₂` -/

/-- Every triangle occurs at most twice in a rainbow-triangle-free triangle multiset. -/
theorem count_le_two_of_isMultisetRainbowTriangleFree {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) (t : Finset V) :
    𝒯.count t ≤ 2 := by
  by_contra! hgt
  have ht_mem : t ∈ 𝒯 := Multiset.count_pos.mp (by omega)
  have ht_card : t.card = 3 := (isTriangleMultiset_iff 𝒯).mp h𝒯 t ht_mem
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
  have hle : ({({a, b, c} : Finset V), {a, b, c}, {a, b, c}} : Multiset (Finset V)) ≤ 𝒯 := by
    rw [Multiset.le_iff_count]
    intro s
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs with h <;> subst_vars <;> omega
  have hrt : HasMultisetRainbowTriangle 𝒯 := by
    rw [hasMultisetRainbowTriangle_def]
    exact ⟨a, b, c, hab, hac, hbc, {a, b, c}, {a, b, c}, {a, b, c}, hle,
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  exact (isMultisetRainbowTriangleFree_iff 𝒯).mp hfree hrt

/-- The set `𝒯₁` of distinct triangles appearing at least once in `𝒯`. -/
def distinctTriangles {V : Type*} [DecidableEq V] (𝒯 : Multiset (Finset V)) : Finset (Finset V) :=
  𝒯.toFinset

theorem distinctTriangles_def {V : Type*} [DecidableEq V] (𝒯 : Multiset (Finset V)) :
    distinctTriangles 𝒯 = 𝒯.toFinset := by
  unfold distinctTriangles; rfl

@[simp]
theorem mem_distinctTriangles_iff {V : Type*} [DecidableEq V] {𝒯 : Multiset (Finset V)}
    {t : Finset V} : t ∈ distinctTriangles 𝒯 ↔ t ∈ 𝒯 := by
  unfold distinctTriangles
  exact Multiset.mem_toFinset

/-- The set `𝒯₂` of triangles appearing twice in `𝒯`. -/
def repeatedTriangles {V : Type*} [DecidableEq V] (𝒯 : Multiset (Finset V)) : Finset (Finset V) :=
  𝒯.toFinset.filter (fun t ↦ 𝒯.count t = 2)

theorem repeatedTriangles_def {V : Type*} [DecidableEq V] (𝒯 : Multiset (Finset V)) :
    repeatedTriangles 𝒯 = 𝒯.toFinset.filter (fun t ↦ 𝒯.count t = 2) := by
  unfold repeatedTriangles; rfl

@[simp]
theorem mem_repeatedTriangles_iff {V : Type*} [DecidableEq V] {𝒯 : Multiset (Finset V)}
    {t : Finset V} : t ∈ repeatedTriangles 𝒯 ↔ 𝒯.count t = 2 := by
  unfold repeatedTriangles
  simp only [Finset.mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact Multiset.count_pos.mp (by omega)

/-- Every repeated triangle belongs to `distinctTriangles 𝒯`. -/
theorem repeatedTriangles_subset_distinctTriangles {V : Type*} [DecidableEq V]
    (𝒯 : Multiset (Finset V)) : repeatedTriangles 𝒯 ⊆ distinctTriangles 𝒯 := by
  intro t ht
  rw [mem_repeatedTriangles_iff] at ht
  rw [mem_distinctTriangles_iff]
  exact Multiset.count_pos.mp (by omega)

private lemma hasMultisetRainbowTriangle_mono {V : Type*} {𝒯₁ 𝒯₂ : Multiset (Finset V)}
    (hle : 𝒯₁ ≤ 𝒯₂) (h : HasMultisetRainbowTriangle 𝒯₁) : HasMultisetRainbowTriangle 𝒯₂ := by
  rw [hasMultisetRainbowTriangle_def] at h ⊢
  rcases h with ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hsub, ha1, hb1, ha2, hc2, hb3, hc3⟩
  exact ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hsub.trans hle, ha1, hb1, ha2, hc2, hb3, hc3⟩

private lemma count_finset_val {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    S.val.count x = if x ∈ S then 1 else 0 := by
  by_cases hx : x ∈ S
  · simp [hx, Multiset.count_eq_one_of_mem S.nodup (Finset.mem_def.mpr hx)]
  · simp [hx]

/-- Decomposition `𝒯 = 𝒯₁ + 𝒯₂` as multisets whenever `𝒯` is a rainbow-triangle-free multiset
of triangles. -/
theorem distinctTriangles_val_add_repeatedTriangles_val {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    (distinctTriangles 𝒯).val + (repeatedTriangles 𝒯).val = 𝒯 := by
  rw [Multiset.ext]
  intro t
  rw [Multiset.count_add, count_finset_val, count_finset_val]
  simp only [mem_distinctTriangles_iff, mem_repeatedTriangles_iff]
  have hle : 𝒯.count t ≤ 2 := count_le_two_of_isMultisetRainbowTriangleFree h𝒯 hfree t
  by_cases hm : t ∈ 𝒯
  · have hpos : 0 < 𝒯.count t := Multiset.count_pos.mpr hm
    simp only [hm, ↓reduceIte]
    split_ifs with h2 <;> omega
  · simp [hm]

/-- Cardinality decomposition `|𝒯| = |𝒯₁| + |𝒯₂|` for a rainbow-triangle-free triangle
multiset `𝒯`. -/
theorem card_eq_distinctTriangles_add_repeatedTriangles {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    𝒯.card = (distinctTriangles 𝒯).card + (repeatedTriangles 𝒯).card := by
  have h := congrArg Multiset.card (distinctTriangles_val_add_repeatedTriangles_val h𝒯 hfree)
  rw [Multiset.card_add, ← Finset.card_def, ← Finset.card_def] at h
  exact h.symm

/-- The underlying distinct-triangle set `distinctTriangles 𝒯` is a triangle family. -/
theorem isTriangleFamily_distinctTriangles {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯) :
    IsTriangleFamily (distinctTriangles 𝒯) := by
  rw [isTriangleFamily_iff]
  intro t ht
  exact (isTriangleMultiset_iff 𝒯).mp h𝒯 t (mem_distinctTriangles_iff.mp ht)

/-- If `𝒯` is rainbow-triangle-free as a multiset, its support `distinctTriangles 𝒯` is
rainbow-triangle-free as a set family. -/
theorem isRainbowTriangleFree_distinctTriangles {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    IsRainbowTriangleFree (distinctTriangles 𝒯) := by
  rw [isRainbowTriangleFree_iff, ← hasMultisetRainbowTriangle_val_iff]
  intro h
  have hle : (distinctTriangles 𝒯).val ≤ 𝒯 := by
    refine (Multiset.le_iff_subset (distinctTriangles 𝒯).nodup).mpr ?_
    intro t ht
    exact mem_distinctTriangles_iff.mp (Finset.mem_def.mp ht)
  exact (isMultisetRainbowTriangleFree_iff 𝒯).mp hfree (hasMultisetRainbowTriangle_mono hle h)

/-- Distinct-part bound `8 * |𝒯₁| ≤ |V|^2` for a rainbow-triangle-free triangle multiset. -/
theorem eight_mul_card_distinctTriangles_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    8 * (distinctTriangles 𝒯).card ≤ (Fintype.card V) ^ 2 :=
  eight_mul_card_le_sq (isTriangleFamily_distinctTriangles h𝒯)
    (isRainbowTriangleFree_distinctTriangles hfree)

/-- The repeated-triangle set `repeatedTriangles 𝒯` is a triangle family. -/
theorem isTriangleFamily_repeatedTriangles {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯) :
    IsTriangleFamily (repeatedTriangles 𝒯) := by
  rw [isTriangleFamily_iff]
  intro t ht
  exact (isTriangleFamily_iff _).mp (isTriangleFamily_distinctTriangles h𝒯) t
    (repeatedTriangles_subset_distinctTriangles 𝒯 ht)

private lemma multiset_triple_le_of_repeated {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} {t₁ t₂ t₃ : Finset V}
    (ht₁ : t₁ ∈ repeatedTriangles 𝒯) (ht₂ : t₂ ∈ repeatedTriangles 𝒯)
    (ht₃ : t₃ ∈ repeatedTriangles 𝒯) (hne : ¬ (t₁ = t₂ ∧ t₂ = t₃)) :
    ({t₁, t₂, t₃} : Multiset (Finset V)) ≤ 𝒯 := by
  rw [Multiset.le_iff_count]
  intro s
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  rw [mem_repeatedTriangles_iff] at ht₁ ht₂ ht₃
  split_ifs <;> subst_vars <;> try omega
  exact absurd ⟨rfl, rfl⟩ hne

/-- Distinct triangles occurring twice in a rainbow-triangle-free multiset `𝒯` share at most
one vertex (hence are edge-disjoint). -/
theorem card_inter_le_one_of_mem_repeatedTriangles {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) {t₁ t₂ : Finset V}
    (ht₁ : t₁ ∈ repeatedTriangles 𝒯) (ht₂ : t₂ ∈ repeatedTriangles 𝒯) (hne : t₁ ≠ t₂) :
    (t₁ ∩ t₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rw [Finset.mem_inter] at ha hb
  have ht₁_card : t₁.card = 3 := (isTriangleFamily_iff _).mp
    (isTriangleFamily_repeatedTriangles h𝒯) t₁ ht₁
  have hsub_ne : (t₁ \ {a, b}).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : ({a, b} : Finset V) ⊆ t₁ :=
      Finset.insert_subset ha.1 (Finset.singleton_subset_iff.mpr hb.1)
    have hcard_sdiff := Finset.card_sdiff_of_subset hsub
    have hcard_pair : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
    omega
  obtain ⟨c, hc⟩ := hsub_ne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hle : ({t₂, t₁, t₁} : Multiset (Finset V)) ≤ 𝒯 :=
    multiset_triple_le_of_repeated ht₂ ht₁ ht₁ (fun h ↦ hne h.1.symm)
  have hrt : HasMultisetRainbowTriangle 𝒯 := by
    rw [hasMultisetRainbowTriangle_def]
    exact ⟨a, b, c, hab, Ne.symm hc.2.1, Ne.symm hc.2.2, t₂, t₁, t₁, hle,
      ha.2, hb.2, ha.1, hc.1, hb.1, hc.1⟩
  exact (isMultisetRainbowTriangleFree_iff 𝒯).mp hfree hrt

/-- A `3`-element set is a triangle of `unionGraph (repeatedTriangles 𝒯)` if and only if it belongs
to `repeatedTriangles 𝒯`. -/
theorem isNClique_unionGraph_repeatedTriangles_iff {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) (s : Finset V) :
    (unionGraph (repeatedTriangles 𝒯)).IsNClique 3 s ↔ s ∈ repeatedTriangles 𝒯 := by
  constructor
  · intro hs
    rw [SimpleGraph.is3Clique_iff] at hs
    rcases hs with ⟨a, b, c, hadj_ab, hadj_ac, hadj_bc, rfl⟩
    rw [unionGraph_adj] at hadj_ab hadj_ac hadj_bc
    rcases hadj_ab with ⟨hab, t₁, ht₁, ha1, hb1⟩
    rcases hadj_ac with ⟨hac, t₂, ht₂, ha2, hc2⟩
    rcases hadj_bc with ⟨hbc, t₃, ht₃, hb3, hc3⟩
    by_cases heq : t₁ = t₂ ∧ t₂ = t₃
    · rcases heq with ⟨rfl, rfl⟩
      have hsub : ({a, b, c} : Finset V) ⊆ t₁ :=
        Finset.insert_subset ha1 (Finset.insert_subset hb1 (Finset.singleton_subset_iff.mpr hc2))
      have hcard3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hac]
      have ht₁_card : t₁.card = 3 := (isTriangleFamily_iff _).mp
        (isTriangleFamily_repeatedTriangles h𝒯) t₁ ht₁
      have hs_eq : ({a, b, c} : Finset V) = t₁ :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hs_eq ▸ ht₁
    · exfalso
      have hle : ({t₁, t₂, t₃} : Multiset (Finset V)) ≤ 𝒯 :=
        multiset_triple_le_of_repeated ht₁ ht₂ ht₃ heq
      have hrt : HasMultisetRainbowTriangle 𝒯 := by
        rw [hasMultisetRainbowTriangle_def]
        exact ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hle, ha1, hb1, ha2, hc2, hb3, hc3⟩
      exact (isMultisetRainbowTriangleFree_iff 𝒯).mp hfree hrt
  · intro hs
    exact unionGraph_isNClique_of_mem (isTriangleFamily_repeatedTriangles h𝒯) hs

/-- The union graph of the repeated triangles is locally linear. -/
theorem locallyLinear_unionGraph_repeatedTriangles {V : Type*} [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    (unionGraph (repeatedTriangles 𝒯)).LocallyLinear := by
  refine ⟨?_, ?_⟩
  · intro s hs t ht hne
    change (unionGraph (repeatedTriangles 𝒯)).IsNClique 3 s at hs
    change (unionGraph (repeatedTriangles 𝒯)).IsNClique 3 t at ht
    rw [isNClique_unionGraph_repeatedTriangles_iff h𝒯 hfree] at hs ht
    have hcard := card_inter_le_one_of_mem_repeatedTriangles h𝒯 hfree hs ht hne
    rw [Finset.card_le_one] at hcard
    intro x hx y hy
    exact hcard x (Finset.mem_inter.mpr hx) y (Finset.mem_inter.mpr hy)
  · intro x y hxy
    rw [unionGraph_adj] at hxy
    rcases hxy with ⟨_, t, ht, hx, hy⟩
    exact ⟨t, unionGraph_isNClique_of_mem (isTriangleFamily_repeatedTriangles h𝒯) ht, hx, hy⟩

/-- The 3-clique finset of `unionGraph (repeatedTriangles 𝒯)` coincides with
`repeatedTriangles 𝒯`. -/
theorem cliqueFinset_unionGraph_repeatedTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯)
    [DecidableRel (unionGraph (repeatedTriangles 𝒯)).Adj] :
    (unionGraph (repeatedTriangles 𝒯)).cliqueFinset 3 = repeatedTriangles 𝒯 := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff]
  exact isNClique_unionGraph_repeatedTriangles_iff h𝒯 hfree s

/-- The edge count of `unionGraph (repeatedTriangles 𝒯)` is `3 * #(repeatedTriangles 𝒯)`. -/
theorem card_edgeFinset_unionGraph_repeatedTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯)
    [DecidableRel (unionGraph (repeatedTriangles 𝒯)).Adj] :
    #(unionGraph (repeatedTriangles 𝒯)).edgeFinset = 3 * (repeatedTriangles 𝒯).card := by
  rw [(locallyLinear_unionGraph_repeatedTriangles h𝒯 hfree).card_edgeFinset,
    cliqueFinset_unionGraph_repeatedTriangles h𝒯 hfree]

/-- The number of repeated triangles is bounded above by the Ruzsa–Szemerédi number on `V`. -/
theorem card_repeatedTriangles_le_ruzsaSzemerediNumber {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    (repeatedTriangles 𝒯).card ≤ ruzsaSzemerediNumber V := by
  classical
  rw [← cliqueFinset_unionGraph_repeatedTriangles h𝒯 hfree]
  exact (locallyLinear_unionGraph_repeatedTriangles h𝒯 hfree).le_ruzsaSzemerediNumber

/-- The number of repeated triangles is bounded above by `ruzsaSzemerediNumberNat |V|`. -/
theorem card_repeatedTriangles_le_ruzsaSzemerediNumberNat {V : Type*} [Fintype V] [DecidableEq V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    (repeatedTriangles 𝒯).card ≤ ruzsaSzemerediNumberNat (Fintype.card V) := by
  rw [ruzsaSzemerediNumberNat_card]
  exact card_repeatedTriangles_le_ruzsaSzemerediNumber h𝒯 hfree

/-! ### The Ruzsa–Szemerédi `(6, 3)` bound from Mathlib's triangle removal lemma -/

/-- A locally linear graph on `n` vertices has `o(n^2)` triangles, proved directly from
`SimpleGraph.EdgeDisjointTriangles.farFromTriangleFree` and
`SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset`. -/
theorem locallyLinear_card_cliqueFinset_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.LocallyLinear →
      (#(G.cliqueFinset 3) : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 := by
  have htr : 0 < SimpleGraph.triangleRemovalBound ε := SimpleGraph.triangleRemovalBound_pos hε
  refine ⟨⌈1 / SimpleGraph.triangleRemovalBound ε⌉₊ + 1, ?_⟩
  intro V _ _ G _ hN hG
  by_contra! hle
  have hle' : ε * ((Fintype.card V ^ 2 : ℕ) : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := by
    simpa [Nat.cast_pow] using hle
  have hfar : G.FarFromTriangleFree ε := hG.edgeDisjointTriangles.farFromTriangleFree hle'
  have hrem : SimpleGraph.triangleRemovalBound ε * (Fintype.card V : ℝ) ^ 3 ≤
      (#(G.cliqueFinset 3) : ℝ) := hfar.le_card_cliqueFinset
  have hedge : #(G.cliqueFinset 3) ≤ (Fintype.card V) ^ 2 := by
    have h1 : 3 * #(G.cliqueFinset 3) ≤ #G.edgeFinset :=
      hG.edgeDisjointTriangles.card_edgeFinset_le
    have h2 : #G.edgeFinset ≤ (Fintype.card V).choose 2 :=
      G.card_edgeFinset_le_card_choose_two
    have h3 : (Fintype.card V).choose 2 ≤ (Fintype.card V) ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) |>.trans_eq
        (sq (Fintype.card V)).symm
    omega
  have hedgeR : (#(G.cliqueFinset 3) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hedge
  have hV_gt : (1 / SimpleGraph.triangleRemovalBound ε : ℝ) < (Fintype.card V : ℝ) := by
    have hceil : 1 / SimpleGraph.triangleRemovalBound ε ≤
        (⌈1 / SimpleGraph.triangleRemovalBound ε⌉₊ : ℝ) := Nat.le_ceil _
    have hleN : (⌈1 / SimpleGraph.triangleRemovalBound ε⌉₊ + 1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hN
    linarith
  have hmul : 1 < SimpleGraph.triangleRemovalBound ε * (Fintype.card V : ℝ) := by
    rw [div_lt_iff₀ htr] at hV_gt
    linarith
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < 1 / SimpleGraph.triangleRemovalBound ε := by positivity
    linarith
  have hcube : (Fintype.card V : ℝ) ^ 2 <
      SimpleGraph.triangleRemovalBound ε * (Fintype.card V : ℝ) ^ 3 := by
    have := mul_lt_mul_of_pos_right hmul (sq_pos_of_pos hV_pos)
    linarith
  linarith

/-- The Ruzsa–Szemerédi number satisfies `ruzsaSzemerediNumberNat n = o(n^2)`. -/
theorem ruzsaSzemerediNumberNat_isLittleO :
    (fun n : ℕ ↦ (ruzsaSzemerediNumberNat n : ℝ)) =o[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := locallyLinear_card_cliqueFinset_lt c hc
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨G, _, hGcard, hGlin⟩ := ruzsaSzemerediNumber_spec (α := Fin n)
  have hlt := hN (Fin n) G (by rwa [Fintype.card_fin]) hGlin
  rw [Fintype.card_fin, hGcard, ← ruzsaSzemerediNumberNat] at hlt
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hlt.le

/-- Ruzsa–Szemerédi theorem (edge version): a locally linear graph on `n` vertices has
`o(n^2)` edges. -/
theorem locallyLinear_card_edgeFinset_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.LocallyLinear →
      (#G.edgeFinset : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := locallyLinear_card_cliqueFinset_lt (ε / 3) (by positivity)
  refine ⟨N, fun V _ _ G _ hcard hG ↦ ?_⟩
  have hlt := hN V G hcard hG
  have hedge : (#G.edgeFinset : ℝ) = 3 * (#(G.cliqueFinset 3) : ℝ) := by
    exact_mod_cast hG.card_edgeFinset
  linarith

/-! ### Asymptotic multiset upper bound and extremal multiset function -/

/-- Exact combined bound: `|𝒯| ≤ n^2 / 8 + ruzsaSzemerediNumberNat n`. -/
theorem card_le_sq_div_eight_add_ruzsaSzemeredi {V : Type*} [Fintype V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    (𝒯.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 +
      (ruzsaSzemerediNumberNat (Fintype.card V) : ℝ) := by
  classical
  have hsum := card_eq_distinctTriangles_add_repeatedTriangles h𝒯 hfree
  have h1 : ((distinctTriangles 𝒯).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 := by
    have h8 := eight_mul_card_distinctTriangles_le_sq h𝒯 hfree
    have h8R : (8 : ℝ) * ((distinctTriangles 𝒯).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast h8
    linarith
  have h2 : ((repeatedTriangles 𝒯).card : ℝ) ≤
      (ruzsaSzemerediNumberNat (Fintype.card V) : ℝ) := by
    exact_mod_cast card_repeatedTriangles_le_ruzsaSzemerediNumberNat h𝒯 hfree
  have hsumR : (𝒯.card : ℝ) =
      ((distinctTriangles 𝒯).card : ℝ) + ((repeatedTriangles 𝒯).card : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Every rainbow-triangle-free triangle multiset on `n` vertices satisfies `4 * |𝒯| ≤ n^2`. -/
theorem four_mul_card_le_sq_of_isMultisetRainbowTriangleFree {V : Type*} [Fintype V]
    {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    4 * 𝒯.card ≤ (Fintype.card V) ^ 2 := by
  classical
  have hsum := card_eq_distinctTriangles_add_repeatedTriangles h𝒯 hfree
  have hsub : (repeatedTriangles 𝒯).card ≤ (distinctTriangles 𝒯).card :=
    Finset.card_le_card (repeatedTriangles_subset_distinctTriangles 𝒯)
  have h8 := eight_mul_card_distinctTriangles_le_sq h𝒯 hfree
  omega

/-- Asymptotic multiset upper bound (`ε`-`N` form): for every `ε > 0`, there exists `N` such
that every rainbow-triangle-free multiset of triangles on `n ≥ N` vertices has size at most
`(1 + ε) * n^2 / 8`. -/
theorem multiset_upper_bound_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (𝒯 : Multiset (Finset V)),
      N ≤ Fintype.card V → IsTriangleMultiset 𝒯 → IsMultisetRainbowTriangleFree 𝒯 →
      (𝒯.card : ℝ) ≤ (1 + ε) * (Fintype.card V : ℝ) ^ 2 / 8 := by
  obtain ⟨N, hN⟩ := locallyLinear_card_cliqueFinset_lt (ε / 8) (by positivity)
  refine ⟨N, ?_⟩
  intro V _ 𝒯 hcard h𝒯 hfree
  classical
  have hsum := card_eq_distinctTriangles_add_repeatedTriangles h𝒯 hfree
  have h1 : ((distinctTriangles 𝒯).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 := by
    have h8 : (8 : ℝ) * ((distinctTriangles 𝒯).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast eight_mul_card_distinctTriangles_le_sq h𝒯 hfree
    linarith
  have h2 : ((repeatedTriangles 𝒯).card : ℝ) < (ε / 8) * (Fintype.card V : ℝ) ^ 2 := by
    have hlt := hN V (unionGraph (repeatedTriangles 𝒯)) hcard
      (locallyLinear_unionGraph_repeatedTriangles h𝒯 hfree)
    rwa [cliqueFinset_unionGraph_repeatedTriangles h𝒯 hfree] at hlt
  have hsumR : (𝒯.card : ℝ) =
      ((distinctTriangles 𝒯).card : ℝ) + ((repeatedTriangles 𝒯).card : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Asymptotic multiset upper bound (additive `o(n^2)` form): there exists `f(n) = o(n^2)` such
that every rainbow-triangle-free multiset of triangles on `n` vertices has size at most
`n^2 / 8 + f(n)`. -/
theorem multiset_upper_bound_add_littleO :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ 2) ∧
      ∀ {V : Type*} [Fintype V] (𝒯 : Multiset (Finset V)),
        IsTriangleMultiset 𝒯 → IsMultisetRainbowTriangleFree 𝒯 →
        (𝒯.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 + f (Fintype.card V) :=
  ⟨fun n ↦ (ruzsaSzemerediNumberNat n : ℝ), ruzsaSzemerediNumberNat_isLittleO,
    fun _ h𝒯 hfree ↦ card_le_sq_div_eight_add_ruzsaSzemeredi h𝒯 hfree⟩

/-- Asymptotic multiset upper bound (multiplicative `1 + o(1)` form): there exists `f(n) = o(1)`
such that every rainbow-triangle-free multiset of triangles on `n` vertices has size at most
`(n^2 / 8) * (1 + f(n))`. -/
theorem multiset_upper_bound_mul_littleO :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] (𝒯 : Multiset (Finset V)),
        IsTriangleMultiset 𝒯 → IsMultisetRainbowTriangleFree 𝒯 →
        (𝒯.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 * (1 + f (Fintype.card V)) := by
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 8 * (ruzsaSzemerediNumberNat n : ℝ) / (n : ℝ) ^ 2
  refine ⟨f, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlo := (Asymptotics.isLittleO_iff.mp ruzsaSzemerediNumberNat_isLittleO)
      (by positivity : 0 < c / 8)
    rw [Filter.eventually_atTop] at hlo ⊢
    obtain ⟨N, hN⟩ := hlo
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : n ≠ 0 := by omega
    have hN' := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hN'
    have hnR_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hf_nonneg : 0 ≤ f n := by
      dsimp only [f]
      rw [ite_eq_right (fun h ↦ absurd h hn0)]
      positivity
    rw [Real.norm_of_nonneg hf_nonneg, norm_one, mul_one]
    dsimp only [f]
    rw [ite_eq_right (fun h ↦ absurd h hn0), div_le_iff₀ hnR_pos]
    linarith
  · intro V _ 𝒯 h𝒯 hfree
    by_cases hn0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have h𝒯0 : 𝒯 = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro t ht
        have h3 := (isTriangleMultiset_iff 𝒯).mp h𝒯 t ht
        have hsub := Finset.eq_empty_of_isEmpty t
        rw [hsub, Finset.card_empty] at h3
        omega
      simp [h𝒯0]
    · have hbase := card_le_sq_div_eight_add_ruzsaSzemeredi h𝒯 hfree
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
        have : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
        have : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast this
        positivity
      have hf_eq : (Fintype.card V : ℝ) ^ 2 / 8 * (1 + f (Fintype.card V)) =
          (Fintype.card V : ℝ) ^ 2 / 8 + (ruzsaSzemerediNumberNat (Fintype.card V) : ℝ) := by
        dsimp only [f]
        rw [ite_eq_right (fun h ↦ absurd h hn0)]
        field_simp [hn_pos.ne']
      linarith

/-- Maximum cardinality of a rainbow-triangle-free multiset of triangles on `n` vertices. -/
noncomputable def maxRainbowFreeMultisetCard (n : ℕ) : ℕ :=
  @Nat.findGreatest
    (fun m ↦ ∃ 𝒯 : Multiset (Finset (Fin n)),
      IsTriangleMultiset 𝒯 ∧ IsMultisetRainbowTriangleFree 𝒯 ∧ 𝒯.card = m)
    (Classical.decPred _) (n ^ 2 / 4)

theorem maxRainbowFreeMultisetCard_def (n : ℕ) :
    maxRainbowFreeMultisetCard n =
      @Nat.findGreatest
        (fun m ↦ ∃ 𝒯 : Multiset (Finset (Fin n)),
          IsTriangleMultiset 𝒯 ∧ IsMultisetRainbowTriangleFree 𝒯 ∧ 𝒯.card = m)
        (Classical.decPred _) (n ^ 2 / 4) := by
  unfold maxRainbowFreeMultisetCard; rfl

private lemma isTriangleMultiset_map {V W : Type*} (f : V ↪ W) {𝒯 : Multiset (Finset V)}
    (h𝒯 : IsTriangleMultiset 𝒯) : IsTriangleMultiset (𝒯.map (Finset.map f)) := by
  rw [isTriangleMultiset_iff] at h𝒯 ⊢
  intro s hs
  rcases Multiset.mem_map.mp hs with ⟨t, ht, rfl⟩
  rw [Finset.card_map]
  exact h𝒯 t ht

private lemma isMultisetRainbowTriangleFree_map_of_embedding {V W : Type*} (f : V ↪ W)
    {𝒯 : Multiset (Finset V)} (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    IsMultisetRainbowTriangleFree (𝒯.map (Finset.map f)) := by
  rw [isMultisetRainbowTriangleFree_iff, hasMultisetRainbowTriangle_def] at hfree ⊢
  rintro ⟨a', b', c', hab', hac', hbc', s₁, s₂, s₃, hle, ha1, hb1, ha2, hc2, hb3, hc3⟩
  have hmem₁ : s₁ ∈ 𝒯.map (Finset.map f) :=
    Multiset.mem_of_le hle (by simp [Multiset.insert_eq_cons])
  have hmem₂ : s₂ ∈ 𝒯.map (Finset.map f) :=
    Multiset.mem_of_le hle (by simp [Multiset.insert_eq_cons])
  have hmem₃ : s₃ ∈ 𝒯.map (Finset.map f) :=
    Multiset.mem_of_le hle (by simp [Multiset.insert_eq_cons])
  rcases Multiset.mem_map.mp hmem₁ with ⟨t₁, _, rfl⟩
  rcases Multiset.mem_map.mp hmem₂ with ⟨t₂, _, rfl⟩
  rcases Multiset.mem_map.mp hmem₃ with ⟨t₃, _, rfl⟩
  have hle' : ({t₁, t₂, t₃} : Multiset (Finset V)) ≤ 𝒯 := by
    have hinj : Function.Injective (Finset.map f) := Finset.map_injective f
    rw [← Multiset.map_le_map_iff hinj]
    simpa [Multiset.insert_eq_cons] using hle
  rcases Finset.mem_map.mp ha1 with ⟨a, ha1', rfl⟩
  rcases Finset.mem_map.mp hb1 with ⟨b, hb1', rfl⟩
  rcases Finset.mem_map.mp hc2 with ⟨c, hc2', rfl⟩
  rcases Finset.mem_map.mp ha2 with ⟨a₂, ha2', ha2eq⟩
  rcases Finset.mem_map.mp hb3 with ⟨b₃, hb3', hb3eq⟩
  rcases Finset.mem_map.mp hc3 with ⟨c₃, hc3', hc3eq⟩
  obtain rfl : a = a₂ := f.injective ha2eq.symm
  obtain rfl : b = b₃ := f.injective hb3eq.symm
  obtain rfl : c = c₃ := f.injective hc3eq.symm
  exact hfree ⟨a, b, c, fun h ↦ hab' (congrArg f h), fun h ↦ hac' (congrArg f h),
    fun h ↦ hbc' (congrArg f h), t₁, t₂, t₃, hle', ha1', hb1', ha2', hc2', hb3', hc3'⟩

/-- There exists a rainbow-triangle-free triangle multiset on `Fin n` achieving cardinality
`maxRainbowFreeMultisetCard n`. -/
theorem maxRainbowFreeMultisetCard_spec (n : ℕ) :
    ∃ 𝒯 : Multiset (Finset (Fin n)),
      IsTriangleMultiset 𝒯 ∧ IsMultisetRainbowTriangleFree 𝒯 ∧
      𝒯.card = maxRainbowFreeMultisetCard n := by
  classical
  have hzero : ∃ 𝒯 : Multiset (Finset (Fin n)),
      IsTriangleMultiset 𝒯 ∧ IsMultisetRainbowTriangleFree 𝒯 ∧ 𝒯.card = 0 := by
    refine ⟨0, ?_, ?_, Multiset.card_zero⟩
    · rw [isTriangleMultiset_iff]
      intro t ht; simp at ht
    · rw [isMultisetRainbowTriangleFree_iff, hasMultisetRainbowTriangle_def]
      rintro ⟨_, _, _, _, _, _, t₁, t₂, t₃, hle, _⟩
      have hcard := Multiset.card_le_card hle
      simp at hcard
  exact @Nat.findGreatest_spec _
    (fun m ↦ ∃ 𝒯 : Multiset (Finset (Fin n)),
      IsTriangleMultiset 𝒯 ∧ IsMultisetRainbowTriangleFree 𝒯 ∧ 𝒯.card = m) _ _
    (Nat.zero_le _) hzero

/-- Every rainbow-triangle-free triangle multiset on `n` vertices has cardinality at most
`maxRainbowFreeMultisetCard n`. -/
theorem card_le_maxRainbowFreeMultisetCard {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) {𝒯 : Multiset (Finset V)} (h𝒯 : IsTriangleMultiset 𝒯)
    (hfree : IsMultisetRainbowTriangleFree 𝒯) :
    𝒯.card ≤ maxRainbowFreeMultisetCard n := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let 𝒯' : Multiset (Finset (Fin n)) := 𝒯.map (Finset.map e.toEmbedding)
  have h𝒯' : IsTriangleMultiset 𝒯' := isTriangleMultiset_map e.toEmbedding h𝒯
  have hfree' : IsMultisetRainbowTriangleFree 𝒯' :=
    isMultisetRainbowTriangleFree_map_of_embedding e.toEmbedding hfree
  have h4 : 4 * 𝒯'.card ≤ n ^ 2 := by
    simpa [Fintype.card_fin] using four_mul_card_le_sq_of_isMultisetRainbowTriangleFree h𝒯' hfree'
  have hbound : 𝒯'.card ≤ n ^ 2 / 4 := by omega
  have hle := Nat.le_findGreatest
    (P := fun m ↦ ∃ 𝒯₀ : Multiset (Finset (Fin n)),
      IsTriangleMultiset 𝒯₀ ∧ IsMultisetRainbowTriangleFree 𝒯₀ ∧ 𝒯₀.card = m)
    hbound ⟨𝒯', h𝒯', hfree', rfl⟩
  simpa [𝒯', Multiset.card_map, maxRainbowFreeMultisetCard] using hle

/-- Embedding `extremalFamily (4 * (n / 4))` into `Fin n` shows
`(4 * (n / 4))^2 / 8 ≤ maxRainbowFreeMultisetCard n`. -/
theorem extremalFamily_card_le_maxRainbowFreeMultisetCard (n : ℕ) :
    (4 * (n / 4)) ^ 2 / 8 ≤ maxRainbowFreeMultisetCard n := by
  let m : ℕ := 4 * (n / 4)
  have hm4 : 4 ∣ m := ⟨n / 4, rfl⟩
  have hmn : m ≤ n := Nat.mul_div_le n 4
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let 𝒯 : Multiset (Finset (Fin n)) := (extremalFamily m).val.map (Finset.map f)
  have h𝒯 : IsTriangleMultiset 𝒯 := by
    refine isTriangleMultiset_map f ?_
    rw [isTriangleMultiset_iff]
    intro t ht
    exact (isTriangleFamily_iff _).mp (isTriangleFamily_extremalFamily m) t (Finset.mem_def.mp ht)
  have hfree : IsMultisetRainbowTriangleFree 𝒯 := by
    refine isMultisetRainbowTriangleFree_map_of_embedding f ?_
    rw [isMultisetRainbowTriangleFree_val_iff]
    exact isRainbowTriangleFree_extremalFamily m
  have hcard : 𝒯.card = m ^ 2 / 8 := by
    rw [Multiset.card_map, ← Finset.card_def, (card_extremalFamily hm4).2]
  rw [← hcard]
  exact card_le_maxRainbowFreeMultisetCard (Fintype.card_fin n) h𝒯 hfree

/-- Exact asymptotic formula: `maxRainbowFreeMultisetCard n - n^2 / 8 = o(n^2)`. -/
theorem maxRainbowFreeMultisetCard_isLittleO :
    (fun n : ℕ ↦ (maxRainbowFreeMultisetCard n : ℝ) - (n : ℝ) ^ 2 / 8) =o[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := multiset_upper_bound_eps (by positivity : 0 < 8 * ε)
  refine Filter.eventually_atTop.mpr ⟨max N₁ (⌈1 / ε⌉₊ + 1), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈1 / ε⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨𝒯, h𝒯, hfree, hcard⟩ := maxRainbowFreeMultisetCard_spec n
  have hup_raw := hN₁ 𝒯 (by simpa [Fintype.card_fin] using hn1) h𝒯 hfree
  rw [hcard, Fintype.card_fin] at hup_raw
  have hup : (maxRainbowFreeMultisetCard n : ℝ) - (n : ℝ) ^ 2 / 8 ≤ ε * (n : ℝ) ^ 2 := by
    linarith
  let m : ℕ := 4 * (n / 4)
  have hm4 : 4 ∣ m := ⟨n / 4, rfl⟩
  have hmn : m ≤ n := Nat.mul_div_le n 4
  have hnm : n - m ≤ 3 := by
    have := Nat.div_add_mod n 4
    have := Nat.mod_lt n (by decide : 0 < 4)
    omega
  have hdiff_nat : n ^ 2 - m ^ 2 ≤ 6 * n := by
    have hsq : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
    calc
      n ^ 2 - m ^ 2 = (n - m) * (n + m) := by
        zify [hmn, hsq]; ring
      _ ≤ 3 * (n + n) := Nat.mul_le_mul hnm (by omega)
      _ = 6 * n := by ring
  have hlow_nat : m ^ 2 / 8 ≤ maxRainbowFreeMultisetCard n :=
    extremalFamily_card_le_maxRainbowFreeMultisetCard n
  have hm8 : 8 ∣ m ^ 2 := by
    obtain ⟨k, hk⟩ := hm4
    refine ⟨2 * k ^ 2, ?_⟩
    rw [hk]
    ring
  have hlow_real : (m : ℝ) ^ 2 / 8 ≤ (maxRainbowFreeMultisetCard n : ℝ) := by
    have hlow_mul : m ^ 2 ≤ 8 * maxRainbowFreeMultisetCard n := by
      have := Nat.div_mul_cancel hm8
      omega
    have hR : (m : ℝ) ^ 2 ≤ (8 : ℝ) * (maxRainbowFreeMultisetCard n : ℝ) := by
      exact_mod_cast hlow_mul
    linarith
  have hdiff_real : (n : ℝ) ^ 2 - (m : ℝ) ^ 2 ≤ 6 * (n : ℝ) := by
    have hsub : n ^ 2 ≤ m ^ 2 + 6 * n := by omega
    have hsubR : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 + 6 * (n : ℝ) := by exact_mod_cast hsub
    linarith
  have hn_gt : (1 / ε : ℝ) < (n : ℝ) := by
    have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈1 / ε⌉₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hm_mul : 1 < ε * (n : ℝ) := by
    rw [div_lt_iff₀ hε] at hn_gt
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hn_le_sq : (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right hm_mul hn_pos
    linarith
  have hlow : (n : ℝ) ^ 2 / 8 - (maxRainbowFreeMultisetCard n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨hup, hlow⟩

/-! ### Figure 5 (`n = 9`, 12 triangles) beating `n^2 / 8` -/

/-- The `i`-th row triangle `{ (i, 0), (i, 1), (i, 2) }` in the `3 × 3` grid `Fin 3 × Fin 3`. -/
def rowTriangle (i : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image (fun j : Fin 3 ↦ (i, j))

theorem rowTriangle_def (i : Fin 3) :
    rowTriangle i = Finset.univ.image (fun j : Fin 3 ↦ (i, j)) := by
  unfold rowTriangle; rfl

@[simp]
theorem mem_rowTriangle_iff {i : Fin 3} {x : Fin 3 × Fin 3} :
    x ∈ rowTriangle i ↔ x.1 = i := by
  unfold rowTriangle
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro h; exact ⟨x.2, Prod.ext h.symm rfl⟩

/-- The `j`-th column triangle `{ (0, j), (1, j), (2, j) }` in the `3 × 3` grid `Fin 3 × Fin 3`. -/
def colTriangle (j : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image (fun i : Fin 3 ↦ (i, j))

theorem colTriangle_def (j : Fin 3) :
    colTriangle j = Finset.univ.image (fun i : Fin 3 ↦ (i, j)) := by
  unfold colTriangle; rfl

@[simp]
theorem mem_colTriangle_iff {j : Fin 3} {x : Fin 3 × Fin 3} :
    x ∈ colTriangle j ↔ x.2 = j := by
  unfold colTriangle
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨x.1, Prod.ext rfl h.symm⟩

/-- The 6 edge-disjoint triangles (3 rows and 3 columns) on `Fin 3 × Fin 3`. -/
def baseSix : Finset (Finset (Fin 3 × Fin 3)) :=
  (Finset.univ.image rowTriangle) ∪ (Finset.univ.image colTriangle)

theorem baseSix_def :
    baseSix = (Finset.univ.image rowTriangle) ∪ (Finset.univ.image colTriangle) := by
  unfold baseSix; rfl

@[simp]
theorem mem_baseSix_iff {t : Finset (Fin 3 × Fin 3)} :
    t ∈ baseSix ↔ (∃ i : Fin 3, rowTriangle i = t) ∨ (∃ j : Fin 3, colTriangle j = t) := by
  unfold baseSix
  simp

/-- The 12-triangle rainbow-triangle-free multiset on 9 vertices formed by two copies of each of
the 6 triangles in `baseSix`. -/
def smallNineExample : Multiset (Finset (Fin 3 × Fin 3)) :=
  baseSix.val + baseSix.val

theorem smallNineExample_def :
    smallNineExample = baseSix.val + baseSix.val := by
  unfold smallNineExample; rfl

private lemma card_fin3_prod_fin3 : Fintype.card (Fin 3 × Fin 3) = 9 := by
  decide

private lemma rowTriangle_injective : Function.Injective rowTriangle := by
  intro i₁ i₂ h
  have hmem : (i₁, (0 : Fin 3)) ∈ rowTriangle i₂ := by
    rw [← h, mem_rowTriangle_iff]
  exact mem_rowTriangle_iff.mp hmem

private lemma colTriangle_injective : Function.Injective colTriangle := by
  intro j₁ j₂ h
  have hmem : ((0 : Fin 3), j₁) ∈ colTriangle j₂ := by
    rw [← h, mem_colTriangle_iff]
  exact mem_colTriangle_iff.mp hmem

private lemma rowTriangle_ne_colTriangle (i j : Fin 3) : rowTriangle i ≠ colTriangle j := by
  intro h
  have h0 : ((i, (0 : Fin 3)) ∈ colTriangle j) := by rw [← h, mem_rowTriangle_iff]
  have h1 : ((i, (1 : Fin 3)) ∈ colTriangle j) := by rw [← h, mem_rowTriangle_iff]
  rw [mem_colTriangle_iff] at h0 h1
  have : (0 : Fin 3) = 1 := h0.trans h1.symm
  exact absurd this (by decide)

/-- The 3 row triangles and 3 column triangles form 6 distinct sets. -/
theorem card_baseSix : baseSix.card = 6 := by
  rw [baseSix_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ rowTriangle_injective,
      Finset.card_image_of_injective _ colTriangle_injective, Finset.card_fin]
  · rw [Finset.disjoint_left]
    rintro t ht1 ht2
    rw [Finset.mem_image] at ht1 ht2
    rcases ht1 with ⟨i, _, rfl⟩
    rcases ht2 with ⟨j, _, h⟩
    exact rowTriangle_ne_colTriangle i j h.symm

/-- The multiset `smallNineExample` has cardinality `12`. -/
theorem card_smallNineExample : smallNineExample.card = 12 := by
  rw [smallNineExample_def, Multiset.card_add, ← Finset.card_def, card_baseSix]

/-- Every member of `smallNineExample` is a 3-element vertex set. -/
theorem isTriangleMultiset_smallNineExample : IsTriangleMultiset smallNineExample := by
  rw [isTriangleMultiset_iff]
  intro t ht
  rw [smallNineExample_def, Multiset.mem_add] at ht
  have hmem : t ∈ baseSix := by
    rcases ht with h | h <;> exact Finset.mem_def.mpr h
  rcases mem_baseSix_iff.mp hmem with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [rowTriangle_def, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_fin]
  · rw [colTriangle_def, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_fin]

/-- The 12-triangle multiset `smallNineExample` on 9 vertices is rainbow-triangle-free. -/
theorem isMultisetRainbowTriangleFree_smallNineExample :
    IsMultisetRainbowTriangleFree smallNineExample := by
  rw [isMultisetRainbowTriangleFree_iff, hasMultisetRainbowTriangle_def]
  rintro ⟨a, b, c, hab, hac, hbc, t₁, t₂, t₃, hle, ha1, hb1, ha2, hc2, hb3, hc3⟩
  have hcnt : ∀ t : Finset (Fin 3 × Fin 3), smallNineExample.count t ≤ 2 := by
    intro t
    rw [smallNineExample_def, Multiset.count_add, count_finset_val]
    split_ifs <;> omega
  have hmem_base : ∀ {t : Finset (Fin 3 × Fin 3)},
      t ∈ ({t₁, t₂, t₃} : Multiset (Finset (Fin 3 × Fin 3))) → t ∈ baseSix := by
    intro t ht
    have hm : t ∈ smallNineExample := Multiset.mem_of_le hle ht
    rw [smallNineExample_def, Multiset.mem_add] at hm
    rcases hm with h | h <;> exact Finset.mem_def.mpr h
  have hnot_all_eq : ¬ (t₁ = t₂ ∧ t₂ = t₃) := by
    rintro ⟨rfl, rfl⟩
    have h3 : 3 ≤ smallNineExample.count t₁ := by
      have hc := Multiset.le_iff_count.mp hle t₁
      simpa [Multiset.insert_eq_cons] using hc
    have h2 := hcnt t₁
    omega
  have ht₁_mem := hmem_base (t := t₁) (by simp)
  have ht₂_mem := hmem_base (t := t₂) (by simp)
  have ht₃_mem := hmem_base (t := t₃) (by simp)
  have hrow_or_col : ∀ {t : Finset (Fin 3 × Fin 3)} {u v : Fin 3 × Fin 3},
      t ∈ baseSix → u ≠ v → u ∈ t → v ∈ t →
      (u.1 = v.1 ∧ t = rowTriangle u.1) ∨ (u.2 = v.2 ∧ t = colTriangle u.2) := by
    intro t u v ht _ hu hv
    rcases mem_baseSix_iff.mp ht with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [mem_rowTriangle_iff] at hu hv
      exact Or.inl ⟨hu.trans hv.symm, by rw [hu]⟩
    · rw [mem_colTriangle_iff] at hu hv
      exact Or.inr ⟨hu.trans hv.symm, by rw [hu]⟩
  rcases hrow_or_col ht₁_mem hab ha1 hb1 with ⟨h1ab, ht₁_eq⟩ | ⟨h2ab, ht₁_eq⟩
  · rcases hrow_or_col ht₂_mem hac ha2 hc2 with ⟨h1ac, ht₂_eq⟩ | ⟨h2ac, _⟩
    · have h1bc : b.1 = c.1 := h1ab.symm.trans h1ac
      have h2bc : b.2 ≠ c.2 := fun h ↦ hbc (Prod.ext h1bc h)
      rcases hrow_or_col ht₃_mem hbc hb3 hc3 with ⟨_, ht₃_eq⟩ | ⟨h2bc', _⟩
      · have h23 : t₂ = t₃ := by rw [ht₂_eq, ht₃_eq, h1ab]
        exact hnot_all_eq ⟨ht₁_eq.trans ht₂_eq.symm, h23⟩
      · exact h2bc h2bc'
    · have h1bc : b.1 ≠ c.1 := fun h ↦
        hac (Prod.ext (h1ab.trans h) h2ac)
      rcases hrow_or_col ht₃_mem hbc hb3 hc3 with ⟨h1bc', _⟩ | ⟨h2bc, _⟩
      · exact h1bc h1bc'
      · exact hab (Prod.ext h1ab (h2ac.trans h2bc.symm))
  · rcases hrow_or_col ht₂_mem hac ha2 hc2 with ⟨h1ac, _⟩ | ⟨h2ac, ht₂_eq⟩
    · have h2bc : b.2 ≠ c.2 := fun h ↦
        hac (Prod.ext h1ac (h2ab.trans h))
      rcases hrow_or_col ht₃_mem hbc hb3 hc3 with ⟨h1bc, _⟩ | ⟨h2bc', _⟩
      · exact hab (Prod.ext (h1ac.trans h1bc.symm) h2ab)
      · exact h2bc h2bc'
    · have h2bc : b.2 = c.2 := h2ab.symm.trans h2ac
      have h1bc : b.1 ≠ c.1 := fun h ↦ hbc (Prod.ext h h2bc)
      rcases hrow_or_col ht₃_mem hbc hb3 hc3 with ⟨h1bc', _⟩ | ⟨_, ht₃_eq⟩
      · exact h1bc h1bc'
      · have h23 : t₂ = t₃ := by rw [ht₂_eq, ht₃_eq, h2ab]
        exact hnot_all_eq ⟨ht₁_eq.trans ht₂_eq.symm, h23⟩

/-- The 12-triangle example on 9 vertices strictly exceeds `9^2 / 8 = 10.125`. -/
theorem smallNineExample_beats_bound : (9 : ℝ) ^ 2 / 8 < (smallNineExample.card : ℝ) := by
  rw [card_smallNineExample]
  norm_num

/-- Integer form: `8 * smallNineExample.card > 9^2`. -/
theorem eight_mul_card_smallNineExample_gt : 9 ^ 2 < 8 * smallNineExample.card := by
  rw [card_smallNineExample]
  decide

/-- Summary specification of `smallNineExample` (`9` vertices, `12` triangles,
rainbow-triangle-free, and strictly exceeding `n^2 / 8`). -/
theorem smallNineExample_spec :
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
    smallNineExample.card = 12 ∧
    IsTriangleMultiset smallNineExample ∧
    IsMultisetRainbowTriangleFree smallNineExample ∧
    (Fintype.card (Fin 3 × Fin 3) : ℝ) ^ 2 / 8 < (smallNineExample.card : ℝ) := by
  refine ⟨card_fin3_prod_fin3, card_smallNineExample, isTriangleMultiset_smallNineExample,
    isMultisetRainbowTriangleFree_smallNineExample, ?_⟩
  rw [card_fin3_prod_fin3]
  exact smallNineExample_beats_bound

end Papers.arxiv_2209_15493
