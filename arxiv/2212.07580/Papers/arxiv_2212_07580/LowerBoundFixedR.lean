module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lower Bound for Rainbow Matchings of Fixed Uniformity

This module formalizes Section 3 (`thm-construction-fixed-r`) of Cosmin Pohoata, Lisa Sauermann,
and Dmitrii Zakharov, *Sharp bounds for rainbow matchings in hypergraphs* (`arXiv:2212.07580`),
constructing for every `r ≥ 3` and `t ≥ 2 * r` a family of `(t / r - 1) ^ r` matchings of size
`t` in the complete `r`-partite `r`-uniform hypergraph on `Fin r × Fin t` with no rainbow matching
of size `t`.

## Main declarations

- `Papers.arxiv_2212_07580.cyclicShift`: the cyclic forward-shift operator `σ` on `r`-tuples,
  with its iteration formula `Papers.arxiv_2212_07580.cyclicShift_iterate_apply`.
- `Papers.arxiv_2212_07580.exists_partite_matchings_fixed_r`: explicit construction of
  `(t / r - 1) ^ r` perfect matchings of size `t` in an `r`-partite `r`-uniform hypergraph on
  `Fin r × Fin t` without a rainbow matching of size `t`.

## Source correspondence

- `main.tex` (`\label{thm-construction-fixed-r}`, Section 3,
  lines 228–280): `Papers.arxiv_2212_07580.cyclicShift` (cyclic forward-shift `σ`) and
  `Papers.arxiv_2212_07580.exists_partite_matchings_fixed_r`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset

section CompletePartite

private def edgeOfTuple {r : ℕ} {α : Type*} (g : Fin r → α) : Finset (Fin r × α) :=
  Finset.univ.map ⟨fun k : Fin r ↦ (k, g k), fun _ _ h ↦ (Prod.mk.inj h).1⟩

private lemma mem_edgeOfTuple {r : ℕ} {α : Type*} {g : Fin r → α} {v : Fin r × α} :
    v ∈ edgeOfTuple g ↔ g v.1 = v.2 := by
  simp only [edgeOfTuple, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    rcases v with ⟨k', a⟩
    rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
    rfl
  · intro h
    exact ⟨v.1, Prod.ext rfl h⟩

private lemma card_edgeOfTuple {r : ℕ} {α : Type*} (g : Fin r → α) :
    (edgeOfTuple g).card = r := by
  simp [edgeOfTuple]

private lemma edgeOfTuple_injective {r : ℕ} {α : Type*} :
    Function.Injective (edgeOfTuple (r := r) (α := α)) := by
  intro g₁ g₂ h
  funext k
  have hk : (k, g₁ k) ∈ edgeOfTuple g₂ := by
    rw [← h]
    exact mem_edgeOfTuple.mpr rfl
  exact (mem_edgeOfTuple.mp hk).symm

private lemma disjoint_edgeOfTuple_iff {r : ℕ} {α : Type*} {g₁ g₂ : Fin r → α} :
    Disjoint (edgeOfTuple g₁) (edgeOfTuple g₂) ↔ ∀ k : Fin r, g₁ k ≠ g₂ k := by
  rw [Finset.disjoint_left]
  constructor
  · intro h k heq
    exact h (mem_edgeOfTuple (v := (k, g₁ k)).mpr rfl)
      (mem_edgeOfTuple (v := (k, g₁ k)).mpr heq.symm)
  · intro h v hv₁ hv₂
    exact h v.1 ((mem_edgeOfTuple.mp hv₁).trans (mem_edgeOfTuple.mp hv₂).symm)

private def completePartiteGraph (r : ℕ) (α : Type*) [Fintype α] :
    UniformHypergraph r (Fin r × α) where
  edges := Finset.univ.map ⟨edgeOfTuple, edgeOfTuple_injective⟩
  edge_card := by
    intro e he
    simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and] at he
    rcases he with ⟨g, rfl⟩
    exact card_edgeOfTuple g

private lemma mem_edges_completePartiteGraph {r : ℕ} {α : Type*} [Fintype α]
    {e : Finset (Fin r × α)} :
    e ∈ (completePartiteGraph r α).edges ↔ ∃ g : Fin r → α, edgeOfTuple g = e := by
  simp [completePartiteGraph]

private lemma isPartite_completePartiteGraph (r : ℕ) (α : Type*) [Fintype α] :
    (completePartiteGraph r α).toHypergraph.IsPartite r := by
  rw [Hypergraph.isPartite_iff_exists_coloring]
  refine ⟨fun v ↦ v.1.1, fun e he i ↦ ?_⟩
  rw [UniformHypergraph.toHypergraph_edgeSet] at he
  rcases he with ⟨f, hf, rfl⟩
  rcases mem_edges_completePartiteGraph.mp hf with ⟨g, rfl⟩
  refine ⟨⟨(i, g i), (UniformHypergraph.toHypergraph_vertexSet _).symm ▸ Set.mem_univ _⟩,
    ⟨Finset.mem_coe.mpr (mem_edgeOfTuple.mpr rfl), rfl⟩, ?_⟩
  rintro ⟨⟨k, a⟩, _⟩ ⟨hv, rfl⟩
  have ha : g k = a := mem_edgeOfTuple.mp (Finset.mem_coe.mp hv)
  subst ha
  rfl

end CompletePartite

section CyclicShift

/-- The cyclic forward-shift operator `σ` on `r`-tuples, sending `g` to `k ↦ g (k + 1)`. -/
def cyclicShift {r : ℕ} [NeZero r] {α : Type*} (g : Fin r → α) : Fin r → α :=
  fun k ↦ g (k + 1)

/-- Definitional unfolding of `cyclicShift`. -/
lemma cyclicShift_def {r : ℕ} [NeZero r] {α : Type*} (g : Fin r → α) :
    cyclicShift g = fun k ↦ g (k + 1) := by
  rfl

@[simp, grind =]
lemma cyclicShift_apply {r : ℕ} [NeZero r] {α : Type*} (g : Fin r → α) (k : Fin r) :
    cyclicShift g k = g (k + 1) := by
  rfl

/-- Applying the cyclic shift `j` times shifts indices by `Fin.ofNat r j` modulo `r`. -/
lemma cyclicShift_iterate_apply {r : ℕ} [NeZero r] {α : Type*} (g : Fin r → α) (j : ℕ)
    (k : Fin r) : (cyclicShift^[j] g) k = g (k + Fin.ofNat r j) := by
  induction j generalizing k with
  | zero =>
    simp [Fin.ofNat]
  | succ j ih =>
    rw [Function.iterate_succ_apply', cyclicShift_apply, ih]
    have hsucc : Fin.ofNat r (j + 1) = 1 + Fin.ofNat r j := by
      apply Fin.ext
      change (j + 1) % r = (1 % r + j % r) % r
      rw [Nat.add_comm j 1, Nat.add_mod]
    rw [hsucc, add_assoc]

end CyclicShift

section LowerBoundConstruction

private abbrev Sym (r t : ℕ) : Type := Fin (t - r) ⊕ Fin r

private def symEquiv {r t : ℕ} (hrt : r ≤ t) : Sym r t ≃ Fin t :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hrt))

private lemma card_sym {r t : ℕ} (hrt : r ≤ t) : Fintype.card (Sym r t) = t := by
  rw [Fintype.card_congr (symEquiv hrt), Fintype.card_fin]

private lemma mul_div_sub_one_le {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) :
    r * (t / r - 1) ≤ t - r := by
  have hdiv : 2 ≤ t / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul : r * (t / r) ≤ t := Nat.mul_div_le t r
  have hsub : r * (t / r - 1) + r = r * (t / r) := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  omega

private def embed {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) (k : Fin r)
    (s : Fin (t / r - 1)) : Fin (t - r) :=
  ⟨k.1 * (t / r - 1) + s.1, by
    have hle := mul_div_sub_one_le hr ht
    have hk : k.1 + 1 ≤ r := k.2
    have hkm : (k.1 + 1) * (t / r - 1) ≤ r * (t / r - 1) := Nat.mul_le_mul_right _ hk
    have hstep : k.1 * (t / r - 1) + (t / r - 1) = (k.1 + 1) * (t / r - 1) :=
      (Nat.add_one_mul k.1 (t / r - 1)).symm
    omega⟩

private lemma embed_injective {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t)
    {k₁ k₂ : Fin r} {s₁ s₂ : Fin (t / r - 1)}
    (h : embed hr ht k₁ s₁ = embed hr ht k₂ s₂) : k₁ = k₂ ∧ s₁ = s₂ := by
  have hval : k₁.1 * (t / r - 1) + s₁.1 = k₂.1 * (t / r - 1) + s₂.1 :=
    congrArg Fin.val h
  have hm : 0 < t / r - 1 := by
    have hdiv : 2 ≤ t / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hk1 : (k₁.1 * (t / r - 1) + s₁.1) / (t / r - 1) = k₁.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s₁.2, Nat.add_zero]
  have hk2 : (k₂.1 * (t / r - 1) + s₂.1) / (t / r - 1) = k₂.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s₂.2, Nat.add_zero]
  have hk : k₁.1 = k₂.1 := by rw [← hk1, hval, hk2]
  have hs : s₁.1 = s₂.1 := by
    rw [hk] at hval
    exact Nat.add_left_cancel hval
  exact ⟨Fin.ext hk, Fin.ext hs⟩

private def tupleI (r t : ℕ) : Fin r → Sym r t :=
  fun k ↦ Sum.inr k

private def tupleII {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t)
    (x : Fin r → Fin (t / r - 1)) (j : Fin r) : Fin r → Sym r t :=
  Function.update (fun _ ↦ Sum.inr j) j (Sum.inl (embed hr ht j (x j)))

private lemma tupleII_apply_self {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t)
    (x : Fin r → Fin (t / r - 1)) (j : Fin r) :
    tupleII hr ht x j j = Sum.inl (embed hr ht j (x j)) := by
  simp [tupleII]

private lemma tupleII_apply_ne {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t)
    (x : Fin r → Fin (t / r - 1)) {j k : Fin r} (hk : k ≠ j) :
    tupleII hr ht x j k = Sum.inr j := by
  simp [tupleII, hk]

private def tupleIII {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (j : Fin r) : Fin r → Sym r t :=
  cyclicShift^[j.1] (fun k ↦ Sum.inl (embed hr ht k (x k)))

private lemma tupleIII_apply {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (j k : Fin r) :
    tupleIII hr ht x j k = Sum.inl (embed hr ht (k + j) (x (k + j))) := by
  rw [tupleIII, cyclicShift_iterate_apply]
  have hj : Fin.ofNat r j.1 = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  rw [hj]

private def tupleIV {r t : ℕ} (i : Fin (t - r)) : Fin r → Sym r t :=
  fun _ ↦ Sum.inl i

private def tupleMatching {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) : Finset (Fin r → Sym r t) :=
  {tupleI r t} ∪
    Finset.univ.image (tupleII hr ht x) ∪
    (Finset.univ.erase (0 : Fin r)).image (tupleIII hr ht x) ∪
    (Finset.univ.filter (fun i : Fin (t - r) ↦ ∀ h : Fin r, i ≠ embed hr ht h (x h))).image
      (tupleIV (r := r) (t := t))

private lemma mem_tupleMatching_iff {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (g : Fin r → Sym r t) :
    g ∈ tupleMatching hr ht x ↔
      g = tupleI r t ∨
      (∃ j : Fin r, g = tupleII hr ht x j) ∨
      (∃ j : Fin r, j ≠ 0 ∧ g = tupleIII hr ht x j) ∨
      (∃ i : Fin (t - r), (∀ h : Fin r, i ≠ embed hr ht h (x h)) ∧ g = tupleIV i) := by
  simp only [tupleMatching, mem_union, mem_singleton, mem_image, mem_univ, true_and, mem_erase,
    mem_filter]
  grind

private noncomputable def ruleOf {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (k : Fin r) (s : Sym r t) : Fin r → Sym r t := by
  classical
  exact match s with
  | Sum.inr h => if h = k then tupleI r t else tupleII hr ht x h
  | Sum.inl i =>
    if hex : ∃ h : Fin r, i = embed hr ht h (x h) then
      let h := Classical.choose hex
      if h = k then tupleII hr ht x k else tupleIII hr ht x (h - k)
    else
      tupleIV i

private lemma ruleOf_mem_tupleMatching {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (k : Fin r) (s : Sym r t) :
    ruleOf hr ht x k s ∈ tupleMatching hr ht x := by
  classical
  rw [mem_tupleMatching_iff]
  cases s with
  | inr h =>
    simp only [ruleOf]
    split_ifs with hhk
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
  | inl i =>
    simp only [ruleOf]
    split_ifs with hex hhk
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Classical.choose hex - k, sub_ne_zero.mpr hhk, rfl⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨i, ?_, rfl⟩))
      intro h hi
      exact hex ⟨h, hi⟩

private lemma ruleOf_eval {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (k : Fin r) (s : Sym r t) :
    ruleOf hr ht x k s k = s := by
  classical
  cases s with
  | inr h =>
    simp only [ruleOf]
    split_ifs with hhk
    · subst hhk; rfl
    · exact tupleII_apply_ne hr ht x (Ne.symm hhk)
  | inl i =>
    simp only [ruleOf]
    split_ifs with hex hhk
    · have hi := Classical.choose_spec hex
      rw [hhk] at hi
      rw [tupleII_apply_self, ← hi]
    · have hi := Classical.choose_spec hex
      rw [tupleIII_apply, add_sub_cancel, ← hi]
    · rfl

private lemma ruleOf_apply_eq {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) (k : Fin r) {g : Fin r → Sym r t}
    (hg : g ∈ tupleMatching hr ht x) :
    ruleOf hr ht x k (g k) = g := by
  classical
  rcases (mem_tupleMatching_iff hr ht x g).mp hg with
    rfl | ⟨j, rfl⟩ | ⟨j, hj0, rfl⟩ | ⟨i, hi, rfl⟩
  · simp [ruleOf, tupleI]
  · by_cases hkj : k = j
    · subst hkj
      have hex : ∃ h : Fin r, embed hr ht k (x k) = embed hr ht h (x h) := ⟨k, rfl⟩
      have hch : Classical.choose hex = k :=
        (embed_injective hr ht (Classical.choose_spec hex)).1.symm
      simp [ruleOf, tupleII_apply_self, hex, hch]
    · simp [ruleOf, tupleII_apply_ne hr ht x hkj, Ne.symm hkj]
  · have hex : ∃ h : Fin r, embed hr ht (k + j) (x (k + j)) = embed hr ht h (x h) :=
      ⟨k + j, rfl⟩
    have hch : Classical.choose hex = k + j :=
      (embed_injective hr ht (Classical.choose_spec hex)).1.symm
    have hne : k + j ≠ k := by
      intro h
      exact hj0 (add_left_cancel (h.trans (add_zero k).symm))
    simp [ruleOf, tupleIII_apply, hex, hch, hne]
  · have hnex : ¬ ∃ h : Fin r, i = embed hr ht h (x h) := by
      rintro ⟨h, hh⟩
      exact hi h hh
    simp [ruleOf, tupleIV, hnex]

private lemma tupleMatching_eq_of_apply_eq {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) {g₁ g₂ : Fin r → Sym r t}
    (hg₁ : g₁ ∈ tupleMatching hr ht x) (hg₂ : g₂ ∈ tupleMatching hr ht x)
    {k : Fin r} (hk : g₁ k = g₂ k) : g₁ = g₂ := by
  rw [← ruleOf_apply_eq hr ht x k hg₁, ← ruleOf_apply_eq hr ht x k hg₂, hk]

private lemma tupleMatching_card {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (x : Fin r → Fin (t / r - 1)) : (tupleMatching hr ht x).card = t := by
  have hbij : Function.Bijective (fun g : ↥(tupleMatching hr ht x) ↦ g.1 0) := by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      exact Subtype.ext (tupleMatching_eq_of_apply_eq hr ht x g₁.2 g₂.2 h)
    · intro s
      exact ⟨⟨ruleOf hr ht x 0 s, ruleOf_mem_tupleMatching hr ht x 0 s⟩,
        ruleOf_eval hr ht x 0 s⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe, card_sym (by omega)] at hcard
  exact hcard

private lemma eq_tupleII_of_inr_ne {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    {y : Fin r → Fin (t / r - 1)} {f : Fin r → Sym r t}
    (hf : f ∈ tupleMatching hr ht y) {k j : Fin r} (hkj : k ≠ j) (hfk : f k = Sum.inr j) :
    f = tupleII hr ht y j := by
  rcases (mem_tupleMatching_iff hr ht y f).mp hf with
    rfl | ⟨j', rfl⟩ | ⟨h, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact absurd (Sum.inr.inj hfk) hkj
  · by_cases hkj' : k = j'
    · subst hkj'
      rw [tupleII_apply_self] at hfk
      cases hfk
    · rw [tupleII_apply_ne hr ht y hkj'] at hfk
      rcases Sum.inr.inj hfk with rfl
      rfl
  · rw [tupleIII_apply] at hfk
    cases hfk
  · cases hfk

private lemma eq_tupleII_or_tupleIV_of_inl_embed {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t)
    [NeZero r] {y : Fin r → Fin (t / r - 1)} {f : Fin r → Sym r t}
    (hf : f ∈ tupleMatching hr ht y) {j : Fin r} {s : Fin (t / r - 1)}
    (hfj : f j = Sum.inl (embed hr ht j s)) :
    (s = y j ∧ f = tupleII hr ht y j) ∨ f = tupleIV (embed hr ht j s) := by
  rcases (mem_tupleMatching_iff hr ht y f).mp hf with
    rfl | ⟨j', rfl⟩ | ⟨h, hh0, rfl⟩ | ⟨i, _, rfl⟩
  · cases hfj
  · by_cases hjj' : j = j'
    · subst hjj'
      rw [tupleII_apply_self] at hfj
      have hs : y j = s := (embed_injective hr ht (Sum.inl.inj hfj)).2
      exact Or.inl ⟨hs.symm, rfl⟩
    · rw [tupleII_apply_ne hr ht y hjj'] at hfj
      cases hfj
  · rw [tupleIII_apply] at hfj
    have hjj : j + h = j := (embed_injective hr ht (Sum.inl.inj hfj)).1
    exact absurd (add_left_cancel (hjj.trans (add_zero j).symm)) hh0
  · rcases Sum.inl.inj hfj with rfl
    exact Or.inr rfl

private lemma eq_tupleIII_or_tupleIV_of_inl_embed_ne {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t)
    [NeZero r] {y : Fin r → Fin (t / r - 1)} {f : Fin r → Sym r t}
    (hf : f ∈ tupleMatching hr ht y) {k j : Fin r} (hkj : k ≠ j) {s : Fin (t / r - 1)}
    (hfk : f k = Sum.inl (embed hr ht j s)) :
    (∃ h : Fin r, h ≠ 0 ∧ f = tupleIII hr ht y h) ∨ f = tupleIV (embed hr ht j s) := by
  rcases (mem_tupleMatching_iff hr ht y f).mp hf with
    rfl | ⟨j', rfl⟩ | ⟨h, hh0, rfl⟩ | ⟨i, _, rfl⟩
  · cases hfk
  · by_cases hkj' : k = j'
    · subst hkj'
      rw [tupleII_apply_self] at hfk
      exact absurd (embed_injective hr ht (Sum.inl.inj hfk)).1 hkj
    · rw [tupleII_apply_ne hr ht y hkj'] at hfk
      cases hfk
  · exact Or.inl ⟨h, hh0, rfl⟩
  · rcases Sum.inl.inj hfk with rfl
    exact Or.inr rfl

private lemma one_ne_zero_fin {r : ℕ} (hr : 3 ≤ r) [NeZero r] : (1 : Fin r) ≠ 0 := by
  intro h
  have hv : (1 : Fin r).1 = (0 : Fin r).1 := congrArg Fin.val h
  change 1 % r = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma no_rainbow_tupleMatching {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) [NeZero r]
    (idx : Fin t → (Fin r → Fin (t / r - 1))) (g : Fin t → (Fin r → Sym r t))
    (hidx : Function.Injective idx)
    (hg : ∀ a : Fin t, g a ∈ tupleMatching hr ht (idx a))
    (hdisj : Pairwise (fun a b ↦ ∀ k : Fin r, g a k ≠ g b k)) : False := by
  have h1 : (1 : Fin r) ≠ 0 := one_ne_zero_fin hr
  have hne_of_eq : ∀ {a b : Fin t} {k : Fin r}, g a k = g b k → a = b := by
    intro a b k heq
    by_contra hab
    exact hdisj hab k heq
  have hcover : ∀ (k : Fin r) (s : Sym r t), ∃ a : Fin t, g a k = s := by
    intro k
    have hinj : Function.Injective (fun a : Fin t ↦ g a k) := fun _ _ h ↦ hne_of_eq h
    have hbij : Function.Bijective (fun a : Fin t ↦ g a k) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by rw [Fintype.card_fin, card_sym (by omega)]⟩
    exact hbij.2
  -- Step 1: For each `j`, covering `(j + 1, inr j)` forces a rule-(ii) edge `a j` with `x j`.
  have hstep1 : ∀ j : Fin r, ∃ a : Fin t, g a = tupleII hr ht (idx a) j := by
    intro j
    obtain ⟨a, ha⟩ := hcover (j + 1) (Sum.inr j)
    have hne : j + 1 ≠ j := fun h ↦ h1 (add_left_cancel (h.trans (add_zero j).symm))
    exact ⟨a, eq_tupleII_of_inr_ne hr ht (hg a) hne ha⟩
  choose a ha using hstep1
  let x : Fin r → Fin (t / r - 1) := fun j ↦ idx (a j) j
  have ha_eq : ∀ j : Fin r, g (a j) = tupleII hr ht x j := by
    intro j
    rw [ha j]
    rfl
  -- Step 2: Any rule-(ii) edge in the rainbow matching must be `a j` and have `y j = x j`.
  have hstep2 : ∀ {b : Fin t} {j : Fin r} {y : Fin r → Fin (t / r - 1)},
      g b = tupleII hr ht y j → b = a j ∧ y j = x j := by
    intro b j y hb
    have hne : j + 1 ≠ j := fun h ↦ h1 (add_left_cancel (h.trans (add_zero j).symm))
    have hsame : g b (j + 1) = g (a j) (j + 1) := by
      rw [hb, ha_eq j, tupleII_apply_ne hr ht y hne, tupleII_apply_ne hr ht x hne]
    have hba : b = a j := hne_of_eq hsame
    have hyx : y j = x j := by
      have hjj : g b j = g (a j) j := congrArg (fun c ↦ g c j) hba
      rw [hb, ha_eq j, tupleII_apply_self, tupleII_apply_self] at hjj
      exact (embed_injective hr ht (Sum.inl.inj hjj)).2
    exact ⟨hba, hyx⟩
  -- Step 3: Every `s ≠ x j` must appear as a constant rule-(iv) edge `tupleIV (embed j s)`.
  have hstep3 : ∀ (j : Fin r) (s : Fin (t / r - 1)), s ≠ x j →
      ∃ c : Fin t, g c = tupleIV (embed hr ht j s) := by
    intro j s hsne
    obtain ⟨c, hc⟩ := hcover j (Sum.inl (embed hr ht j s))
    rcases eq_tupleII_or_tupleIV_of_inl_embed hr ht (hg c) hc with ⟨hs, hct⟩ | hct
    · have hyx := (hstep2 hct).2
      exact absurd (hs.trans hyx) hsne
    · exact ⟨c, hct⟩
  -- Step 4: Every rule-(iii) edge in the rainbow matching must come from color `x`.
  have hstep4 : ∀ {b : Fin t} {h : Fin r},
      g b = tupleIII hr ht (idx b) h → idx b = x := by
    intro b h hb
    by_contra hne
    have hex : ∃ j : Fin r, idx b j ≠ x j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    obtain ⟨c, hc⟩ := hstep3 j (idx b j) hj
    have hhit : g b (j - h) = g c (j - h) := by
      rw [hb, hc, tupleIII_apply, sub_add_cancel]
      rfl
    have hbc : b = c := hne_of_eq hhit
    have hhit2 : g b (j - h + 1) = g c (j - h + 1) := congrArg (fun d ↦ g d (j - h + 1)) hbc
    rw [hb, hc, tupleIII_apply] at hhit2
    have hcoord : j - h + 1 + h = j := (embed_injective hr ht (Sum.inl.inj hhit2)).1
    have hsimpl : j - h + 1 + h = j + 1 := by
      rw [add_right_comm, sub_add_cancel]
    rw [hsimpl] at hcoord
    exact h1 (add_left_cancel (hcoord.trans (add_zero j).symm))
  -- Step 5: Covering `(0, inl (embed j (x j)))` for two distinct nonzero `j` forces two edges
  -- from rule (iii), hence two distinct indices with color `x`, contradicting injectivity of `idx`.
  have hstep5 : ∀ j : Fin r, j ≠ 0 → ∃ b : Fin t, g b 0 = Sum.inl (embed hr ht j (x j)) ∧
      idx b = x := by
    intro j hj0
    obtain ⟨b, hb⟩ := hcover 0 (Sum.inl (embed hr ht j (x j)))
    rcases eq_tupleIII_or_tupleIV_of_inl_embed_ne hr ht (hg b) hj0.symm hb with
      ⟨_, _, hbt⟩ | hbt
    · exact ⟨b, hb, hstep4 hbt⟩
    · have hhit : g b j = g (a j) j := by
        rw [hbt, ha_eq j, tupleII_apply_self]
        rfl
      have hba : b = a j := hne_of_eq hhit
      have h0 : g b 0 = g (a j) 0 := congrArg (fun d ↦ g d 0) hba
      rw [hbt, ha_eq j, tupleII_apply_ne hr ht x hj0.symm] at h0
      cases h0
  let j₁ : Fin r := ⟨1, by omega⟩
  let j₂ : Fin r := ⟨2, by omega⟩
  have hj₁0 : j₁ ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    change 1 = 0 at this
    omega
  have hj₂0 : j₂ ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    change 2 = 0 at this
    omega
  obtain ⟨b₁, hb₁, hidx₁⟩ := hstep5 j₁ hj₁0
  obtain ⟨b₂, hb₂, hidx₂⟩ := hstep5 j₂ hj₂0
  have hb12 : b₁ = b₂ := hidx (hidx₁.trans hidx₂.symm)
  rw [hb12] at hb₁
  have hjj : j₁ = j₂ := (embed_injective hr ht (Sum.inl.inj (hb₁.symm.trans hb₂))).1
  have hval : (1 : ℕ) = 2 := congrArg Fin.val hjj
  omega

end LowerBoundConstruction

/-- For every uniformity `r ≥ 3` and matching size `t ≥ 2 * r`, there exist an `r`-partite
`r`-uniform hypergraph on `Fin r × Fin t` (with `r * t` vertices) and `(t / r - 1) ^ r` perfect
matchings of size `t` admitting no rainbow matching of size `t`. -/
theorem exists_partite_matchings_fixed_r {r t : ℕ} (hr : 3 ≤ r) (ht : 2 * r ≤ t) :
    ∃ (H : UniformHypergraph r (Fin r × Fin t))
      (M : Fin ((t / r - 1) ^ r) → Finset (Finset (Fin r × Fin t))),
      H.toHypergraph.IsPartite r ∧
      (∀ i, M i ⊆ H.edges ∧
        (M i : Set (Finset (Fin r × Fin t))).Pairwise Disjoint ∧
        (M i).card = t) ∧
      ¬ ∃ (idx : Fin t → Fin ((t / r - 1) ^ r))
          (e : Fin t → Finset (Fin r × Fin t)),
          Function.Injective idx ∧ (∀ k, e k ∈ M (idx k)) ∧
          Pairwise (fun a b ↦ Disjoint (e a) (e b)) := by
  classical
  have : NeZero r := ⟨by omega⟩
  let eSym : Sym r t ≃ Fin t := symEquiv (by omega)
  let eIdx : Fin ((t / r - 1) ^ r) ≃ (Fin r → Fin (t / r - 1)) :=
    (Fintype.equivFinOfCardEq (α := Fin r → Fin (t / r - 1)) (by simp)).symm
  let toEdge : (Fin r → Sym r t) → Finset (Fin r × Fin t) :=
    fun g ↦ edgeOfTuple (fun k ↦ eSym (g k))
  have htoEdge_inj : Function.Injective toEdge := by
    intro g₁ g₂ h
    have hcomp := edgeOfTuple_injective h
    funext k
    exact eSym.injective (congrFun hcomp k)
  let M : Fin ((t / r - 1) ^ r) → Finset (Finset (Fin r × Fin t)) :=
    fun i ↦ (tupleMatching hr ht (eIdx i)).image toEdge
  refine ⟨completePartiteGraph r (Fin t), M, isPartite_completePartiteGraph r (Fin t), ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨g, _, rfl⟩
      exact mem_edges_completePartiteGraph.mpr ⟨fun k ↦ eSym (g k), rfl⟩
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨g₂, hg₂, rfl⟩
      rw [disjoint_edgeOfTuple_iff]
      intro k hk
      exact hne (congrArg toEdge
        (tupleMatching_eq_of_apply_eq hr ht (eIdx i) hg₁ hg₂ (eSym.injective hk)))
    · rw [Finset.card_image_of_injective _ htoEdge_inj]
      exact tupleMatching_card hr ht (eIdx i)
  · rintro ⟨idx, e, hidx, he, hdisj⟩
    have hex : ∀ a : Fin t, ∃ g ∈ tupleMatching hr ht (eIdx (idx a)), toEdge g = e a := by
      intro a
      exact Finset.mem_image.mp (he a)
    choose g hg hge using hex
    refine no_rainbow_tupleMatching hr ht (fun a ↦ eIdx (idx a)) g
      (eIdx.injective.comp hidx) hg ?_
    intro a b hab k hk
    have hdj : Disjoint (toEdge (g a)) (toEdge (g b)) := by
      rw [hge a, hge b]
      exact hdisj hab
    exact (disjoint_edgeOfTuple_iff.mp hdj) k (congrArg eSym hk)

end Papers.arxiv_2212_07580
