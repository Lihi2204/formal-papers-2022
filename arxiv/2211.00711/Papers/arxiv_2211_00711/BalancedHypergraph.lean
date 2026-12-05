module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.Defs

import Mathlib.Tactic.Linarith

/-!
# Balanced Hypergraphs and Berge's Bicoloring Theorem (Section 3.1)

This module formalizes the hypergraph preliminaries of Section 3.1 (`main.tex:242-254`) of Sylvain
Guillemot, *"Alternative polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`),
together with weak duality, complementary slackness, and Berge's Bicoloring Theorem (used in
`Papers.«arxiv-2211.00711».BergeLasVergnas` to prove Theorem 3 unconditionally under standard
Lean axioms).

## Main definitions

* `Papers.«arxiv-2211.00711».IsStrongPath`, `Papers.«arxiv-2211.00711».IsStrongCycle`,
  `Papers.«arxiv-2211.00711».HasStrongCycle`, and `Papers.«arxiv-2211.00711».IsBalanced`:
  strong paths, strong cycles, and balanced hypergraphs represented via their bipartite incidence
  graphs `H = (V ∪ E, F)` (`main.tex:244-253`).
* `Papers.«arxiv-2211.00711».Covers`, `Papers.«arxiv-2211.00711».Splits`,
  `Papers.«arxiv-2211.00711».IsHyperMatching`, `Papers.«arxiv-2211.00711».IsHyperIndep`,
  `Papers.«arxiv-2211.00711».IsHyperTransversal`, `Papers.«arxiv-2211.00711».matchingNum`, and
  `Papers.«arxiv-2211.00711».transversalNum` (`main.tex:251`).

## Main results

* `Papers.«arxiv-2211.00711».matchingNum_le_transversalNum` and
  `Papers.«arxiv-2211.00711».complementary_slackness`: weak duality `ν(H) ≤ τ(H)` and
  complementary slackness when `|M| = |T|`.
* `Papers.«arxiv-2211.00711».exists_bicoloring_on` and
  `Papers.«arxiv-2211.00711».exists_bicoloring_of_isBalanced`: Berge's Bicoloring Theorem for
  finite balanced hypergraphs.
-/

public section

namespace Papers.arxiv_2211_00711

section HypergraphDefs

variable {W : Type*}

/-- A list `l` is a **strong path** in `H` (`main.tex:247,249`) if its vertices are pairwise
distinct and the induced subgraph `H[V(l)]` contains exactly the consecutive edges
`{l[i], l[i+1]}`. -/
def IsStrongPath (H : SimpleGraph W) (l : List W) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, H.Adj l[i] l[j] ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

theorem isStrongPath_iff {H : SimpleGraph W} {l : List W} :
    IsStrongPath H l ↔
      l.Nodup ∧ ∀ i j : Fin l.length, H.Adj l[i] l[j] ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
  Iff.rfl

/-- An injective map `C : Fin L → W` (`L ≥ 3`) is a **strong cycle** of length `L` in `H`
(`main.tex:248-249`) if the induced subgraph `H[range C]` contains exactly the cyclic edges
`{C i, C ((i + 1) % L)}`. -/
def IsStrongCycle (H : SimpleGraph W) {L : ℕ} (C : Fin L → W) : Prop :=
  3 ≤ L ∧ Function.Injective C ∧
    ∀ i j : Fin L, H.Adj (C i) (C j) ↔ (i.1 + 1) % L = j.1 ∨ (j.1 + 1) % L = i.1

theorem isStrongCycle_iff {H : SimpleGraph W} {L : ℕ} {C : Fin L → W} :
    IsStrongCycle H C ↔
      3 ≤ L ∧ Function.Injective C ∧
        ∀ i j : Fin L, H.Adj (C i) (C j) ↔ (i.1 + 1) % L = j.1 ∨ (j.1 + 1) % L = i.1 :=
  Iff.rfl

/-- `H` contains a strong cycle of length `L`. -/
def HasStrongCycle (H : SimpleGraph W) (L : ℕ) : Prop :=
  ∃ C : Fin L → W, IsStrongCycle H C

theorem hasStrongCycle_iff {H : SimpleGraph W} {L : ℕ} :
    HasStrongCycle H L ↔ ∃ C : Fin L → W, IsStrongCycle H C :=
  Iff.rfl

/-- A hypergraph (represented by its incidence graph `H`) is **balanced** (`main.tex:253`) iff
it has no strong cycle of length `4k + 2` for any integer `k ≥ 1`. -/
def IsBalanced (H : SimpleGraph W) : Prop :=
  ∀ k ≥ 1, ¬ HasStrongCycle H (4 * k + 2)

theorem isBalanced_iff {H : SimpleGraph W} :
    IsBalanced H ↔ ∀ k ≥ 1, ¬ HasStrongCycle H (4 * k + 2) :=
  Iff.rfl

/-- `S` **covers** `T` in `H` (`main.tex:251`): every `u ∈ T` has at least one neighbor in `S`. -/
def Covers (H : SimpleGraph W) (S T : Set W) : Prop :=
  ∀ u ∈ T, (H.neighborSet u ∩ S).Nonempty

theorem covers_iff {H : SimpleGraph W} {S T : Set W} :
    Covers H S T ↔ ∀ u ∈ T, (H.neighborSet u ∩ S).Nonempty :=
  Iff.rfl

/-- `S` **splits** `T` in `H` (`main.tex:251`): every `u ∈ T` has at most one neighbor in `S`. -/
def Splits (H : SimpleGraph W) (S T : Set W) : Prop :=
  ∀ u ∈ T, (H.neighborSet u ∩ S).Subsingleton

theorem splits_iff {H : SimpleGraph W} {S T : Set W} :
    Splits H S T ↔ ∀ u ∈ T, (H.neighborSet u ∩ S).Subsingleton :=
  Iff.rfl

/-- Equivalence of `Covers` with `1 ≤ |N_H(u) ∩ S|` on finite graphs (`main.tex:251`). -/
theorem covers_iff_one_le_ncard [Finite W] {H : SimpleGraph W} {S T : Set W} :
    Covers H S T ↔ ∀ u ∈ T, 1 ≤ (H.neighborSet u ∩ S).ncard := by
  constructor
  · intro h u hu
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr (h u hu))
  · intro h u hu
    exact (Set.ncard_pos (Set.toFinite _)).mp (Nat.lt_of_succ_le (h u hu))

/-- Equivalence of `Splits` with `|N_H(u) ∩ S| ≤ 1` on finite graphs (`main.tex:251`). -/
theorem splits_iff_ncard_le_one [Finite W] {H : SimpleGraph W} {S T : Set W} :
    Splits H S T ↔ ∀ u ∈ T, (H.neighborSet u ∩ S).ncard ≤ 1 := by
  constructor
  · intro h u hu
    have _ : Finite ↑(H.neighborSet u ∩ S) := (Set.toFinite _).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mpr (h u hu)
  · intro h u hu
    have _ : Finite ↑(H.neighborSet u ∩ S) := (Set.toFinite _).to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mp (h u hu)

/-- A **matching** of the hypergraph `(H, V, E)` is a subset `M ⊆ E` that splits `V`
(`main.tex:251`). -/
def IsHyperMatching (H : SimpleGraph W) (V E M : Set W) : Prop :=
  M ⊆ E ∧ Splits H M V

theorem isHyperMatching_iff {H : SimpleGraph W} {V E M : Set W} :
    IsHyperMatching H V E M ↔ M ⊆ E ∧ Splits H M V :=
  Iff.rfl

/-- An **independent set** of the hypergraph `(H, V, E)` is a subset `S ⊆ V` that splits `E`
(`main.tex:251`). -/
def IsHyperIndep (H : SimpleGraph W) (V E S : Set W) : Prop :=
  S ⊆ V ∧ Splits H S E

theorem isHyperIndep_iff {H : SimpleGraph W} {V E S : Set W} :
    IsHyperIndep H V E S ↔ S ⊆ V ∧ Splits H S E :=
  Iff.rfl

/-- A **transversal** of the hypergraph `(H, V, E)` is a subset `T ⊆ V` that covers `E`
(`main.tex:251`). -/
def IsHyperTransversal (H : SimpleGraph W) (V E T : Set W) : Prop :=
  T ⊆ V ∧ Covers H T E

theorem isHyperTransversal_iff {H : SimpleGraph W} {V E T : Set W} :
    IsHyperTransversal H V E T ↔ T ⊆ V ∧ Covers H T E :=
  Iff.rfl

/-- Matching number `ν(H)`: maximum cardinality of a matching of `(H, V, E)` (`main.tex:251`). -/
noncomputable def matchingNum (H : SimpleGraph W) (V E : Set W) : ℕ :=
  sSup {k : ℕ | ∃ M, IsHyperMatching H V E M ∧ M.ncard = k}

/-- Transversal number `τ(H)`: minimum cardinality of a transversal of `(H, V, E)`
(`main.tex:251`). -/
noncomputable def transversalNum (H : SimpleGraph W) (V E : Set W) : ℕ :=
  sInf {k : ℕ | ∃ T, IsHyperTransversal H V E T ∧ T.ncard = k}

/-- The empty set is always a hypergraph matching. -/
theorem isHyperMatching_empty (H : SimpleGraph W) (V E : Set W) :
    IsHyperMatching H V E ∅ :=
  ⟨Set.empty_subset _, fun _ _ ↦ by simp⟩

/-- If every hyperedge is incident to at least one hypervertex (`Covers H V E`), then `V` is a
transversal. -/
theorem isHyperTransversal_self {H : SimpleGraph W} {V E : Set W} (hcov : Covers H V E) :
    IsHyperTransversal H V E V :=
  ⟨Set.Subset.rfl, hcov⟩

/-- Weak duality for hypergraphs: every matching has cardinality at most every transversal. -/
theorem matching_card_le_transversal_card [Finite W] {H : SimpleGraph W} {V E M T : Set W}
    (hM : IsHyperMatching H V E M) (hT : IsHyperTransversal H V E T) :
    M.ncard ≤ T.ncard := by
  classical
  have hpick : ∀ e : M, ∃ v : T, H.Adj e.1 v.1 := by
    intro e
    obtain ⟨v, hvN, hvT⟩ := hT.2 e.1 (hM.1 e.2)
    exact ⟨⟨v, hvT⟩, hvN⟩
  let f : M → T := fun e ↦ (hpick e).choose
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    have h1 : H.Adj e₁.1 (f e₁).1 := (hpick e₁).choose_spec
    have h2 : H.Adj e₂.1 (f e₁).1 := heq ▸ (hpick e₂).choose_spec
    have hvV : (f e₁).1 ∈ V := hT.1 (f e₁).2
    have hsub := hM.2 (f e₁).1 hvV
    exact Subtype.ext (hsub ⟨h1.symm, e₁.2⟩ ⟨h2.symm, e₂.2⟩)
  have hcard := Nat.card_le_card_of_injective f hf_inj
  simpa [Set.ncard_def] using hcard

/-- Every finite hypergraph attains its matching number `ν(H)`. -/
theorem exists_max_matching [Finite W] (H : SimpleGraph W) (V E : Set W) :
    ∃ M, IsHyperMatching H V E M ∧ M.ncard = matchingNum H V E := by
  let S : Set ℕ := {k : ℕ | ∃ M, IsHyperMatching H V E M ∧ M.ncard = k}
  have hne : S.Nonempty := ⟨0, ∅, isHyperMatching_empty H V E, Set.ncard_empty W⟩
  have hbdd : BddAbove S := by
    refine ⟨Nat.card W, ?_⟩
    rintro k ⟨M, _, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite _)).trans
      (by simp [Set.ncard_univ])
  exact Nat.sSup_mem hne hbdd

/-- Every hypergraph with nonempty hyperedges (`Covers H V E`) attains its transversal
number `τ(H)`. -/
theorem exists_min_transversal {H : SimpleGraph W} {V E : Set W}
    (hcov : Covers H V E) :
    ∃ T, IsHyperTransversal H V E T ∧ T.ncard = transversalNum H V E := by
  let S : Set ℕ := {k : ℕ | ∃ T, IsHyperTransversal H V E T ∧ T.ncard = k}
  have hne : S.Nonempty := ⟨V.ncard, V, isHyperTransversal_self hcov, rfl⟩
  exact Nat.sInf_mem hne

/-- Any matching has cardinality at most `matchingNum H V E`. -/
theorem card_le_matchingNum [Finite W] {H : SimpleGraph W} {V E M : Set W}
    (hM : IsHyperMatching H V E M) :
    M.ncard ≤ matchingNum H V E := by
  have hbdd : BddAbove {k : ℕ | ∃ M', IsHyperMatching H V E M' ∧ M'.ncard = k} := by
    refine ⟨Nat.card W, ?_⟩
    rintro k ⟨M', _, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ M') (Set.toFinite _)).trans
      (by simp [Set.ncard_univ])
  exact le_csSup hbdd ⟨M, hM, rfl⟩

/-- `transversalNum H V E` is at most the cardinality of any transversal. -/
theorem transversalNum_le_card {H : SimpleGraph W} {V E T : Set W}
    (hT : IsHyperTransversal H V E T) :
    transversalNum H V E ≤ T.ncard :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- Weak duality `ν(H) ≤ τ(H)` for every finite hypergraph with nonempty hyperedges. -/
theorem matchingNum_le_transversalNum [Finite W] {H : SimpleGraph W} {V E : Set W}
    (hcov : Covers H V E) :
    matchingNum H V E ≤ transversalNum H V E := by
  obtain ⟨M, hM, hMc⟩ := exists_max_matching H V E
  obtain ⟨T, hT, hTc⟩ := exists_min_transversal hcov
  rw [← hMc, ← hTc]
  exact matching_card_le_transversal_card hM hT

/-- **Complementary slackness** (`main.tex:322`): if a matching `M` and transversal `T` of a
finite hypergraph have equal cardinality `|M| = |T|`, then every `e ∈ M` meets `T` in a unique
hypervertex and every `v ∈ T` is incident to a unique hyperedge in `M`. -/
theorem complementary_slackness [Finite W] {H : SimpleGraph W} {V E M T : Set W}
    (hM : IsHyperMatching H V E M) (hT : IsHyperTransversal H V E T)
    (heq : M.ncard = T.ncard) :
    (∀ e ∈ M, ∃! v, v ∈ T ∧ H.Adj e v) ∧ (∀ v ∈ T, ∃! e, e ∈ M ∧ H.Adj v e) := by
  classical
  have hpick : ∀ e : M, ∃ v : T, H.Adj e.1 v.1 := by
    intro e
    obtain ⟨v, hvN, hvT⟩ := hT.2 e.1 (hM.1 e.2)
    exact ⟨⟨v, hvT⟩, hvN⟩
  let f : M → T := fun e ↦ (hpick e).choose
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ hfeq
    have h1 : H.Adj e₁.1 (f e₁).1 := (hpick e₁).choose_spec
    have h2 : H.Adj e₂.1 (f e₁).1 := hfeq ▸ (hpick e₂).choose_spec
    exact Subtype.ext (hM.2 (f e₁).1 (hT.1 (f e₁).2) ⟨h1.symm, e₁.2⟩ ⟨h2.symm, e₂.2⟩)
  have hcard_eq : Nat.card M = Nat.card T := by
    simpa [Set.ncard_def] using heq
  have _ : Fintype M := Fintype.ofFinite M
  have _ : Fintype T := Fintype.ofFinite T
  have hf_bij : Function.Bijective f := by
    have hfc : Fintype.card M = Fintype.card T := by
      simpa [Nat.card_eq_fintype_card] using hcard_eq
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hfc⟩
  have hsurj : ∀ v ∈ T, ∃! e, e ∈ M ∧ H.Adj v e := by
    intro v hvT
    obtain ⟨e, he⟩ := hf_bij.2 ⟨v, hvT⟩
    have hv_eq : (f e).1 = v := congrArg Subtype.val he
    have hadj_ev : H.Adj e.1 v := hv_eq ▸ (hpick e).choose_spec
    refine ⟨e.1, ⟨e.2, hadj_ev.symm⟩, ?_⟩
    rintro e' ⟨he'M, hadj'⟩
    exact hM.2 v (hT.1 hvT) ⟨hadj', he'M⟩ ⟨hadj_ev.symm, e.2⟩
  refine ⟨fun e heM ↦ ?_, hsurj⟩
  refine ⟨(f ⟨e, heM⟩).1, ⟨(f ⟨e, heM⟩).2, (hpick ⟨e, heM⟩).choose_spec⟩, ?_⟩
  rintro v ⟨hvT, hadj⟩
  obtain ⟨e', ⟨he'M, hadj'⟩, huniq⟩ := hsurj v hvT
  have he_eq : e = e' := huniq e ⟨heM, hadj.symm⟩
  obtain ⟨e₂, he₂⟩ := hf_bij.2 ⟨v, hvT⟩
  have hv₂_eq : (f e₂).1 = v := congrArg Subtype.val he₂
  have hadj₂ : H.Adj e₂.1 v := hv₂_eq ▸ (hpick e₂).choose_spec
  have he₂_eq : e₂.1 = e' := huniq e₂.1 ⟨e₂.2, hadj₂.symm⟩
  have hsub_eq : e₂ = ⟨e, heM⟩ := Subtype.ext (he₂_eq.trans he_eq.symm)
  exact congrArg Subtype.val (he₂.symm.trans (congrArg f hsub_eq))

/-- Balancedness is hereditary under taking induced subgraphs. -/
theorem isBalanced_induce {H : SimpleGraph W} (hBal : IsBalanced H) (W' : Set W) :
    IsBalanced (H.induce W') := by
  intro k hk ⟨C, hL, hinj, hadj⟩
  refine hBal k hk ⟨Subtype.val ∘ C, hL, Subtype.val_injective.comp hinj, fun i j ↦ ?_⟩
  exact hadj i j

/-- Helper: characterization of `(a + 1) % L = b` for `a, b < L`. -/
theorem mod_succ_eq_iff {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (a + 1) % L = b ↔ a + 1 = b ∨ (a + 1 = L ∧ b = 0) := by
  by_cases h : a + 1 < L
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hEq : a + 1 = L := by omega
    rw [hEq, Nat.mod_self]; omega

private theorem list_head?_eq_getElem_zero {l : List W} (h : 0 < l.length) :
    l.head? = some l[0] := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

end HypergraphDefs

section BergeBicoloring

variable {W : Type*}

/-- Helper: in any simple graph `G`, an odd-length closed walk (`l.length % 2 = 1`, `3 ≤ l.length`,
`l.IsChain G.Adj`, `G.Adj l.getLast l.head`) yields a simple odd cycle `C : Fin (2m + 1) → W`
(`m ≥ 1`). -/
private theorem exists_odd_cycle_of_odd_closed_walk {G : SimpleGraph W} :
    ∀ n : ℕ, ∀ l : List W, l.length = n → n % 2 = 1 → 3 ≤ n →
      l.IsChain G.Adj → (∀ a b, l.head? = some a → l.getLast? = some b → G.Adj b a) →
      ∃ m ≥ 1, ∃ C : Fin (2 * m + 1) → W,
        Function.Injective C ∧ ∀ i : Fin (2 * m + 1),
          G.Adj (C i) (C ⟨(i.1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hodd h3 hch hclose
    by_cases hnd : l.Nodup
    · refine ⟨n / 2, by omega, fun i ↦ l[i.1]'(by omega), ?_, ?_⟩
      · intro i j heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro i
        by_cases hlast : i.1 + 1 < l.length
        · have hmod : (i.1 + 1) % (2 * (n / 2) + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simpa only [hmod] using List.isChain_iff_getElem.mp hch i.1 hlast
        · have hi_eq : i.1 = l.length - 1 := by omega
          have hmod : (i.1 + 1) % (2 * (n / 2) + 1) = 0 := by
            have : i.1 + 1 = 2 * (n / 2) + 1 := by omega
            rw [this, Nat.mod_self]
          simp only [hmod]
          have hhd : l.head? = some (l[0]'(by omega)) := by
            cases l with | nil => simp at hlen; omega | cons a tl => rfl
          have hgl : l.getLast? = some (l[i.1]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen; omega)]
            congr 1; simp [List.getLast_eq_getElem, hi_eq]
          exact hclose _ _ hhd hgl
    · have hex : ∃ i j : Fin l.length, i.1 < j.1 ∧ l[i] = l[j] := by
        by_contra hnone
        push Not at hnone
        refine hnd (List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_)
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hnone i j hlt hij
        · exact hnone j i hgt hij.symm
      obtain ⟨i, j, hij, heq⟩ := hex
      have heq' : l[i.1] = l[j.1] := heq
      let l₁ := (l.drop i.1).take (j.1 - i.1)
      let l₂ := l.take i.1 ++ l.drop j.1
      have hl₁_len : l₁.length = j.1 - i.1 := by simp [l₁]
      have hl₂_len : l₂.length = n - (j.1 - i.1) := by simp [l₂]; omega
      have hget₁ : ∀ t (ht : t < l₁.length), l₁[t] = l[i.1 + t]'(by omega) := by
        intro t ht; simp [l₁]
      have hget₂ : ∀ t (ht : t < l₂.length),
          l₂[t] = if h : t < i.1 then l[t]'(by omega) else l[j.1 + (t - i.1)]'(by omega) := by
        intro t ht
        simp only [l₂]
        by_cases hti : t < i.1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          simp only [hti, ↓reduceDIte]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          simp only [hti, ↓reduceDIte]
          have hlen_t : (l.take i.1).length = i.1 := by simp
          simp only [hlen_t]
      have hch₁ : l₁.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        rw [hget₁ t (by omega), hget₁ (t + 1) ht]
        have hstep := List.isChain_iff_getElem.mp hch (i.1 + t) (by omega)
        simpa only [Nat.add_assoc] using hstep
      have hclose₁ : ∀ a b, l₁.head? = some a → l₁.getLast? = some b → G.Adj b a := by
        intro a b ha hb
        have hne₁ : l₁ ≠ [] := by intro h; rw [h] at hl₁_len; simp at hl₁_len; omega
        have ha_eq : a = l[i.1] := by
          have h0 : l₁.head? = some (l₁[0]'(by omega)) := list_head?_eq_getElem_zero (by omega)
          rw [hget₁ 0 (by omega)] at h0
          simpa using Option.some.inj (ha.symm.trans h0)
        have hb_eq : b = l[j.1 - 1]'(by omega) := by
          have h1 : l₁.getLast? = some (l₁[l₁.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast hne₁, List.getLast_eq_getElem]
          rw [hget₁ (l₁.length - 1) (by omega)] at h1
          have hidx : i.1 + (l₁.length - 1) = j.1 - 1 := by omega
          simpa [hidx] using Option.some.inj (hb.symm.trans h1)
        rw [ha_eq, hb_eq, heq']
        have hstep := List.isChain_iff_getElem.mp hch (j.1 - 1) (by omega)
        have hidx : j.1 - 1 + 1 = j.1 := by omega
        simpa [hidx] using hstep
      have hch₂ : l₂.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        rw [hget₂ t (by omega), hget₂ (t + 1) ht]
        by_cases h1 : t + 1 < i.1
        · have ht_lt : t < i.1 := by omega
          simp only [ht_lt, h1, ↓reduceDIte]
          exact List.isChain_iff_getElem.mp hch t (by omega)
        · by_cases h2 : t < i.1
          · simp only [h2, h1, ↓reduceDIte]
            have ht_eq : t + 1 = i.1 := by omega
            have hsub : t + 1 - i.1 = 0 := by omega
            simp only [hsub, Nat.add_zero]
            rw [← heq']
            have hstep := List.isChain_iff_getElem.mp hch t (by omega)
            simpa [ht_eq] using hstep
          · simp only [h2, h1, ↓reduceDIte]
            have hstep := List.isChain_iff_getElem.mp hch (j.1 + (t - i.1)) (by omega)
            have hidx : j.1 + (t - i.1) + 1 = j.1 + (t + 1 - i.1) := by omega
            simpa [hidx] using hstep
      have hclose₂ : ∀ a b, l₂.head? = some a → l₂.getLast? = some b → G.Adj b a := by
        intro a b ha hb
        have hne₂ : l₂ ≠ [] := by intro h; rw [h] at hl₂_len; simp at hl₂_len; omega
        have ha_eq : a = l[0]'(by omega) ∨ (i.1 = 0 ∧ a = l[j.1]) := by
          have h0 : l₂.head? = some (l₂[0]'(by omega)) := list_head?_eq_getElem_zero (by omega)
          rw [hget₂ 0 (by omega)] at h0
          have hval := Option.some.inj (ha.symm.trans h0)
          by_cases hi0 : 0 < i.1
          · left; simp only [hi0, ↓reduceDIte] at hval; exact hval
          · right; refine ⟨by omega, ?_⟩
            simp only [hi0, ↓reduceDIte] at hval
            simpa using hval
        have hb_eq : b = l[l.length - 1]'(by omega) := by
          have h1 : l₂.getLast? = some (l₂[l₂.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast hne₂, List.getLast_eq_getElem]
          rw [hget₂ (l₂.length - 1) (by omega)] at h1
          have hnot : ¬ (l₂.length - 1 < i.1) := by omega
          simp only [hnot, ↓reduceDIte] at h1
          have hidx : j.1 + (l₂.length - 1 - i.1) = l.length - 1 := by omega
          simpa [hidx] using Option.some.inj (hb.symm.trans h1)
        have hgl : l.getLast? = some (l[l.length - 1]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen; omega),
            List.getLast_eq_getElem]
        have hhd : l.head? = some (l[0]'(by omega)) := list_head?_eq_getElem_zero (by omega)
        rw [hb_eq]
        rcases ha_eq with rfl | ⟨hi0, rfl⟩
        · exact hclose _ _ hhd hgl
        · have h0j : l[j.1] = l[0]'(by omega) := heq'.symm.trans (by congr 1)
          rw [h0j]; exact hclose _ _ hhd hgl
      by_cases hpar1 : (j.1 - i.1) % 2 = 1
      · have hge3 : 3 ≤ j.1 - i.1 := by
          by_contra hlt
          have hd1 : j.1 - i.1 = 1 := by omega
          have hadj_self : G.Adj l[i.1] l[i.1] := by
            have hstep := List.isChain_iff_getElem.mp hch i.1 (by omega)
            have hj1 : i.1 + 1 = j.1 := by omega
            have hstep' : G.Adj l[i.1] l[j.1] := by simpa [hj1] using hstep
            rwa [← heq'] at hstep'
          exact G.loopless.irrefl _ hadj_self
        exact ih (j.1 - i.1) (by omega) l₁ hl₁_len hpar1 hge3 hch₁ hclose₁
      · have hpar2 : (n - (j.1 - i.1)) % 2 = 1 := by omega
        have hge3 : 3 ≤ n - (j.1 - i.1) := by
          by_contra hlt
          have hd1 : n - (j.1 - i.1) = 1 := by omega
          have hi0 : i.1 = 0 := by omega
          have hj_last : j.1 = l.length - 1 := by omega
          have hhd : l.head? = some (l[0]'(by omega)) := by
            cases l with | nil => simp at hlen; omega | cons x xs => rfl
          have hgl : l.getLast? = some (l[l.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen; omega),
              List.getLast_eq_getElem]
          have hself := hclose _ _ hhd hgl
          have heq' : l[0]'(by omega) = l[l.length - 1]'(by omega) := by
            simpa [hi0, hj_last] using heq
          exact G.loopless.irrefl _ (heq' ▸ hself)
        exact ih (n - (j.1 - i.1)) (by omega) l₂ hl₂_len hpar2 hge3 hch₂ hclose₂

/-- Size-2 hyperedge adjacency graph `H₂` on `S ⊆ V`: `u ~ v` iff `u, v ∈ S`, `u ≠ v`, and some
`e ∈ E` has `N_H(e) ∩ S = {u, v}`. -/
private def edge2Graph (H : SimpleGraph W) (E S : Set W) : SimpleGraph W where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ∃ e ∈ E, H.neighborSet e ∩ S = {u, v}
  symm := ⟨fun u v ⟨hu, hv, hne, e, heE, heq⟩ ↦
    ⟨hv, hu, hne.symm, e, heE, by rw [heq, Set.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ ↦ hne rfl⟩

/-- Every odd simple cycle in `edge2Graph H E S` lifts to a strong `(4m+2)`-cycle in `H`. -/
private theorem no_odd_cycle_edge2Graph {H : SimpleGraph W} {V E S : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hSV : S ⊆ V) {m : ℕ} (hm : 1 ≤ m)
    (C : Fin (2 * m + 1) → W) (hinj : Function.Injective C)
    (hadj : ∀ i : Fin (2 * m + 1),
      (edge2Graph H E S).Adj (C i) (C ⟨(i.1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)) :
    False := by
  classical
  let nxt : Fin (2 * m + 1) → Fin (2 * m + 1) :=
    fun i ↦ ⟨(i.1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  let ef : Fin (2 * m + 1) → W := fun i ↦ (hadj i).2.2.2.choose
  have hefE : ∀ i, ef i ∈ E := fun i ↦ (hadj i).2.2.2.choose_spec.1
  have hefN : ∀ i, H.neighborSet (ef i) ∩ S = {C i, C (nxt i)} :=
    fun i ↦ (hadj i).2.2.2.choose_spec.2
  have hCS : ∀ i, C i ∈ S := fun i ↦ (hadj i).1
  have hef_inj : Function.Injective ef := by
    intro i j heq
    have hpair : ({C i, C (nxt i)} : Set W) = {C j, C (nxt j)} := by
      rw [← hefN i, ← hefN j, heq]
    have hi_mem : C i ∈ ({C j, C (nxt j)} : Set W) := hpair ▸ Set.mem_insert _ _
    have hni_mem : C (nxt i) ∈ ({C j, C (nxt j)} : Set W) :=
      hpair ▸ Set.mem_insert_of_mem _ rfl
    rcases hi_mem with h1 | h1
    · exact hinj h1
    · rcases hni_mem with h2 | h2
      · have h1v : (j.1 + 1) % (2 * m + 1) = i.1 := (congrArg Fin.val (hinj h1)).symm
        have h2v : (i.1 + 1) % (2 * m + 1) = j.1 := congrArg Fin.val (hinj h2)
        rw [mod_succ_eq_iff j.2 i.2] at h1v
        rw [mod_succ_eq_iff i.2 j.2] at h2v
        omega
      · exact False.elim ((hadj i).2.2.1 (congrArg C ((hinj h1).trans (hinj h2).symm)))
  let C' : Fin (4 * m + 2) → W := fun t ↦
    if t.1 % 2 = 0 then C ⟨t.1 / 2, by omega⟩ else ef ⟨t.1 / 2, by omega⟩
  refine hBal m hm ⟨C', by omega, ?_, ?_⟩
  · intro t₁ t₂ heq
    dsimp only [C'] at heq
    split_ifs at heq with h1 h2 h2
    · have hdiv : t₁.1 / 2 = t₂.1 / 2 := congrArg Fin.val (hinj heq)
      exact Fin.ext (by omega)
    · exact False.elim (Set.disjoint_left.mp hH.disjoint (hSV (hCS _)) (heq ▸ hefE _))
    · exact False.elim (Set.disjoint_left.mp hH.disjoint (hSV (hCS _)) (heq.symm ▸ hefE _))
    · have hdiv : t₁.1 / 2 = t₂.1 / 2 := congrArg Fin.val (hef_inj heq)
      exact Fin.ext (by omega)
  · intro t₁ t₂
    dsimp only [C']
    rw [mod_succ_eq_iff t₁.2 t₂.2, mod_succ_eq_iff t₂.2 t₁.2]
    split_ifs with h1 h2 h2
    · constructor
      · intro ha
        exact False.elim (Set.disjoint_left.mp hH.disjoint (hSV (hCS _))
          (hH.mem_of_mem_adj (hSV (hCS _)) ha))
      · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) <;> omega
    · have hmem : H.Adj (C ⟨t₁.1 / 2, by omega⟩) (ef ⟨t₂.1 / 2, by omega⟩) ↔
          C ⟨t₁.1 / 2, by omega⟩ ∈ H.neighborSet (ef ⟨t₂.1 / 2, by omega⟩) ∩ S :=
        ⟨fun ha ↦ ⟨ha.symm, hCS _⟩, fun ⟨ha, _⟩ ↦ ha.symm⟩
      rw [hmem, hefN]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff, Fin.ext_iff, nxt]
      have hmod := mod_succ_eq_iff (L := 2 * m + 1) (a := t₂.1 / 2) (b := t₁.1 / 2)
        (by omega) (by omega)
      rw [eq_comm (a := t₁.1 / 2) (b := (t₂.1 / 2 + 1) % (2 * m + 1)), hmod]
      omega
    · have hmem : H.Adj (ef ⟨t₁.1 / 2, by omega⟩) (C ⟨t₂.1 / 2, by omega⟩) ↔
          C ⟨t₂.1 / 2, by omega⟩ ∈ H.neighborSet (ef ⟨t₁.1 / 2, by omega⟩) ∩ S :=
        ⟨fun ha ↦ ⟨ha, hCS _⟩, fun ⟨ha, _⟩ ↦ ha⟩
      rw [hmem, hefN]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff, Fin.ext_iff, nxt]
      have hmod := mod_succ_eq_iff (L := 2 * m + 1) (a := t₁.1 / 2) (b := t₂.1 / 2)
        (by omega) (by omega)
      rw [eq_comm (a := t₂.1 / 2) (b := (t₁.1 / 2 + 1) % (2 * m + 1)), hmod]
      omega
    · constructor
      · intro ha
        exact False.elim (Set.disjoint_left.mp hH.disjoint
          (hH.symm.mem_of_mem_adj (hefE _) ha) (hefE _))
      · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) <;> omega

/-- Component-Side Lemma: in a balanced hypergraph, if `Side₁` and `Side₂` partition a connected
component of `edge2Graph H E S` with all `H₂`-edges from `Side₁ ∪ Side₂` crossing between `Side₁`
and `Side₂`, then any hyperedge `e ∈ E` disjoint from `Side₂` meets `Side₁` in at most one
vertex. -/
private theorem component_side_subsingleton {H : SimpleGraph W} {V E S Side₁ Side₂ : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hSV : S ⊆ V)
    (hS₁ : Side₁ ⊆ S) (hS₂ : Side₂ ⊆ S) (hdisj : Disjoint Side₁ Side₂)
    (hconn : ∀ u ∈ Side₁, ∀ v ∈ Side₁,
      ∃ l : List W, l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain (edge2Graph H E S).Adj)
    (hbip : ∀ u v, u ∈ Side₁ ∪ Side₂ → (edge2Graph H E S).Adj u v →
      (u ∈ Side₁ ∧ v ∈ Side₂) ∨ (u ∈ Side₂ ∧ v ∈ Side₁))
    {e : W} (heE : e ∈ E) (hno2 : Disjoint (H.neighborSet e) Side₂) :
    (H.neighborSet e ∩ Side₁).Subsingleton := by
  classical
  intro u ⟨huN, hu1⟩ v ⟨hvN, hv1⟩
  by_contra hne
  let Good (d : ℕ) : Prop :=
    ∃ l : List W, l.length = d + 1 ∧ l.IsChain (edge2Graph H E S).Adj ∧
      ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧
        a ∈ H.neighborSet e ∩ Side₁ ∧ b ∈ H.neighborSet e ∩ Side₁ ∧ a ≠ b
  have hex_good : ∃ d, Good d := by
    obtain ⟨l, hhd, hgl, hch⟩ := hconn u hu1 v hv1
    have hne_l : l ≠ [] := by intro h; rw [h] at hhd; cases hhd
    have hlen_l : l.length = l.length - 1 + 1 := by
      cases l with
      | nil => exact False.elim (hne_l rfl)
      | cons _ _ => simp
    exact ⟨l.length - 1, l, hlen_l, hch, u, v, hhd, hgl, ⟨huN, hu1⟩, ⟨hvN, hv1⟩, hne⟩
  let d := Nat.find hex_good
  obtain ⟨l, hlen, hch, a, b, hhd, hgl, ha, hb, hab⟩ := Nat.find_spec hex_good
  have hmin : ∀ d' < d, ¬ Good d' := fun d' hd' ↦ Nat.find_min hex_good hd'
  have hhd_eq : l[0]'(by omega) = a := by
    cases l with | nil => simp at hlen | cons x xs => exact Option.some.inj hhd
  have hgl_eq : l[d]'(by omega) = b := by
    have hne_l : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [List.getLast?_eq_some_getLast hne_l, List.getLast_eq_getElem] at hgl
    have hidx : l.length - 1 = d := by omega
    simpa [hidx] using Option.some.inj hgl
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    exact hab (hhd_eq.symm.trans (by simpa [hd0] using hgl_eq))
  have hside : ∀ t (ht : t < l.length),
      (t % 2 = 0 → l[t] ∈ Side₁) ∧ (t % 2 = 1 → l[t] ∈ Side₂) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ ↦ hhd_eq ▸ ha.2, fun h ↦ by omega⟩
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := List.isChain_iff_getElem.mp hch t ht
      have hprev_mem : l[t]'(by omega) ∈ Side₁ ∪ Side₂ := by
        by_cases ht_ev : t % 2 = 0
        · exact Or.inl (hprev.1 ht_ev)
        · exact Or.inr (hprev.2 (by omega))
      rcases hbip _ _ hprev_mem hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · intro hev
          exact False.elim (Set.disjoint_left.mp hdisj h1 (hprev.2 (by omega)))
        · intro _; exact h2
      · constructor
        · intro _; exact h2
        · intro hodd
          exact False.elim (Set.disjoint_left.mp hdisj (hprev.1 (by omega)) h1)
  have hd_even : d % 2 = 0 := by
    by_contra hodd
    have h1 : d % 2 = 1 := by omega
    exact Set.disjoint_left.mp hdisj hb.2 (hgl_eq ▸ (hside d (by omega)).2 h1)
  set m := d / 2
  have hm1 : 1 ≤ m := by omega
  have hd_eq : d = 2 * m := by omega
  have hnd : l.Nodup := by
    have hshort : ∀ i j : Fin l.length, i.1 < j.1 → l[i] = l[j] → False := by
      intro i j hlt heq_ij
      have heq_ij' : l[i.1] = l[j.1] := heq_ij
      let l' := l.take i.1 ++ l.drop j.1
      have hl'_len : l'.length = d + 1 - (j.1 - i.1) := by simp [l']; omega
      have hget' : ∀ t (ht : t < l'.length),
          l'[t] = if h : t < i.1 then l[t]'(by omega) else l[j.1 + (t - i.1)]'(by omega) := by
        intro t ht; simp only [l']
        by_cases hti : t < i.1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          simp only [hti, ↓reduceDIte]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          simp only [hti, ↓reduceDIte]
          have hlen_t : (l.take i.1).length = i.1 := by simp
          simp only [hlen_t]
      have hch' : l'.IsChain (edge2Graph H E S).Adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        rw [hget' t (by omega), hget' (t + 1) ht]
        by_cases h1 : t + 1 < i.1
        · have ht_lt : t < i.1 := by omega
          simp only [ht_lt, h1, ↓reduceDIte]
          exact List.isChain_iff_getElem.mp hch t (by omega)
        · by_cases h2 : t < i.1
          · simp only [h2, h1, ↓reduceDIte]
            have ht_eq : t + 1 = i.1 := by omega
            have hsub : t + 1 - i.1 = 0 := by omega
            simp only [hsub, Nat.add_zero]
            rw [← heq_ij']
            simpa [ht_eq] using List.isChain_iff_getElem.mp hch t (by omega)
          · simp only [h2, h1, ↓reduceDIte]
            have hidx : j.1 + (t - i.1) + 1 = j.1 + (t + 1 - i.1) := by omega
            simpa [hidx] using List.isChain_iff_getElem.mp hch (j.1 + (t - i.1)) (by omega)
      have hne' : l' ≠ [] := by intro h; rw [h] at hl'_len; simp at hl'_len; omega
      have hhd' : l'.head? = some a := by
        have h0 : l'.head? = some (l'[0]'(by omega)) := list_head?_eq_getElem_zero (by omega)
        rw [h0, hget' 0 (by omega)]
        by_cases hi0 : 0 < i.1
        · simp only [hi0, ↓reduceDIte, hhd_eq]
        · simp only [hi0, ↓reduceDIte]
          have h0' : j.1 + (0 - i.1) = j.1 := by omega
          have hi0' : i.1 = 0 := by omega
          have heq0 : l[j.1 + (0 - i.1)]'(by omega) = a := by
            simpa [h0', hi0', hhd_eq] using heq_ij'.symm
          rw [heq0]
      have hgl' : l'.getLast? = some b := by
        rw [List.getLast?_eq_some_getLast hne', List.getLast_eq_getElem,
          hget' (l'.length - 1) (by omega)]
        have hnot : ¬ (l'.length - 1 < i.1) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : j.1 + (l'.length - 1 - i.1) = d := by omega
        simpa [hidx] using hgl_eq
      exact hmin (d - (j.1 - i.1)) (by omega) ⟨l', by omega, hch', a, b, hhd', hgl', ha, hb, hab⟩
    rw [List.nodup_iff_injective_getElem]
    intro i j heq_ij
    by_contra hne_ij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
    · exact hshort i j hlt heq_ij
    · exact hshort j i hgt heq_ij.symm
  have hint : ∀ t (ht0 : 0 < t) (htd : t < d), l[t]'(by omega) ∉ H.neighborSet e := by
    intro t ht0 htd hmem
    by_cases ht_ev : t % 2 = 0
    · have ht1 : l[t]'(by omega) ∈ Side₁ := (hside t (by omega)).1 ht_ev
      have hne_a : a ≠ l[t]'(by omega) := by
        intro heqa
        have := (List.Nodup.getElem_inj_iff hnd).mp (hhd_eq.trans heqa : l[0] = l[t])
        omega
      let l' := l.take (t + 1)
      have hl'_len : l'.length = t + 1 := by simp [l']; omega
      have hch' : l'.IsChain (edge2Graph H E S).Adj := by
        rw [List.isChain_iff_getElem]
        intro r hr
        simp only [l', List.getElem_take]
        exact List.isChain_iff_getElem.mp hch r (by omega)
      have hne' : l' ≠ [] := by intro h; rw [h] at hl'_len; simp at hl'_len
      have hhd' : l'.head? = some a := by
        rw [list_head?_eq_getElem_zero (by omega)]
        simp only [l', List.getElem_take, hhd_eq]
      have hgl' : l'.getLast? = some (l[t]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hne', List.getLast_eq_getElem]
        simp only [l', List.getElem_take]
        have hidx : (l.take (t + 1)).length - 1 = t := by simp; omega
        congr 1; simp only [hidx]
      exact hmin t htd ⟨l', hl'_len, hch', a, l[t]'(by omega), hhd', hgl', ha, ⟨hmem, ht1⟩, hne_a⟩
    · exact Set.disjoint_left.mp hno2 hmem ((hside t (by omega)).2 (by omega))
  let ef : Fin (2 * m) → W := fun r ↦
    (List.isChain_iff_getElem.mp hch r.1 (by omega)).2.2.2.choose
  have hefE : ∀ r, ef r ∈ E := fun r ↦
    (List.isChain_iff_getElem.mp hch r.1 (by omega)).2.2.2.choose_spec.1
  have hefN : ∀ r, H.neighborSet (ef r) ∩ S = {l[r.1]'(by omega), l[r.1 + 1]'(by omega)} :=
    fun r ↦ (List.isChain_iff_getElem.mp hch r.1 (by omega)).2.2.2.choose_spec.2
  have hlS : ∀ r (hr : r ≤ 2 * m), l[r]'(by omega) ∈ S := fun r hr ↦ by
    by_cases hev : r % 2 = 0
    · exact hS₁ ((hside r (by omega)).1 hev)
    · exact hS₂ ((hside r (by omega)).2 (by omega))
  have hef_ne_e : ∀ r, ef r ≠ e := by
    intro r heq
    have hmem_pair : ∀ x ∈ ({l[r.1]'(by omega), l[r.1 + 1]'(by omega)} : Set W),
        x ∈ H.neighborSet e := fun x hx ↦ ((heq ▸ hefN r).symm ▸ hx).1
    by_cases hr : r.1 % 2 = 0
    · exact Set.disjoint_left.mp hno2
        (hmem_pair _ (Set.mem_insert_of_mem _ rfl)) ((hside (r.1 + 1) (by omega)).2 (by omega))
    · exact Set.disjoint_left.mp hno2
        (hmem_pair _ (Set.mem_insert _ _)) ((hside r.1 (by omega)).2 (by omega))
  have hef_inj : Function.Injective ef := by
    intro r₁ r₂ heq
    have hpair : ({l[r₁.1]'(by omega), l[r₁.1 + 1]'(by omega)} : Set W) =
        {l[r₂.1]'(by omega), l[r₂.1 + 1]'(by omega)} := by rw [← hefN r₁, ← hefN r₂, heq]
    have h1 : l[r₁.1]'(by omega) ∈ ({l[r₂.1]'(by omega), l[r₂.1 + 1]'(by omega)} : Set W) :=
      hpair ▸ Set.mem_insert _ _
    have h2 : l[r₁.1 + 1]'(by omega) ∈ ({l[r₂.1]'(by omega), l[r₂.1 + 1]'(by omega)} : Set W) :=
      hpair ▸ Set.mem_insert_of_mem _ rfl
    rcases h1 with h1a | h1b
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1a)
    · have := (List.Nodup.getElem_inj_iff hnd).mp h1b
      rcases h2 with h2a | h2b
      · have := (List.Nodup.getElem_inj_iff hnd).mp h2a; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp h2b; omega
  let C : Fin (4 * m + 2) → W := fun t ↦
    if t.1 % 2 = 0 then l[t.1 / 2]'(by omega)
    else if h2 : t.1 / 2 < 2 * m then ef ⟨t.1 / 2, h2⟩
    else e
  refine hBal m hm1 ⟨C, by omega, ?_, ?_⟩
  · intro t₁ t₂ heq
    dsimp only [C] at heq
    by_cases h1 : t₁.1 % 2 = 0 <;> by_cases h2 : t₂.1 % 2 = 0
    · simp only [h1, h2, ↓reduceIte] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceIte] at heq
      by_cases h2' : t₂.1 / 2 < 2 * m
      · simp only [h2', ↓reduceDIte] at heq
        exact False.elim (Set.disjoint_left.mp hH.disjoint (hSV (hlS _ (by omega))) (heq ▸ hefE _))
      · simp only [h2', ↓reduceDIte] at heq
        exact False.elim (Set.disjoint_left.mp hH.disjoint (hSV (hlS _ (by omega))) (heq ▸ heE))
    · simp only [h1, h2, ↓reduceIte] at heq
      by_cases h1' : t₁.1 / 2 < 2 * m
      · simp only [h1', ↓reduceDIte] at heq
        exact False.elim (Set.disjoint_left.mp hH.disjoint
          (hSV (hlS _ (by omega))) (heq.symm ▸ hefE _))
      · simp only [h1', ↓reduceDIte] at heq
        exact False.elim (Set.disjoint_left.mp hH.disjoint
          (hSV (hlS _ (by omega))) (heq.symm ▸ heE))
    · simp only [h1, h2, ↓reduceIte] at heq
      by_cases h1' : t₁.1 / 2 < 2 * m <;> by_cases h2' : t₂.1 / 2 < 2 * m
      · simp only [h1', h2', ↓reduceDIte] at heq
        have hdiv : t₁.1 / 2 = t₂.1 / 2 := congrArg Fin.val (hef_inj heq)
        exact Fin.ext (by omega)
      · simp only [h1', h2', ↓reduceDIte] at heq; exact False.elim (hef_ne_e _ heq)
      · simp only [h1', h2', ↓reduceDIte] at heq; exact False.elim (hef_ne_e _ heq.symm)
      · exact Fin.ext (by omega)
  · intro t₁ t₂
    dsimp only [C]
    rw [mod_succ_eq_iff t₁.2 t₂.2, mod_succ_eq_iff t₂.2 t₁.2]
    by_cases h1 : t₁.1 % 2 = 0 <;> by_cases h2 : t₂.1 % 2 = 0
    · simp only [h1, h2, ↓reduceIte]
      constructor
      · intro ha
        exact False.elim (Set.disjoint_left.mp hH.disjoint (hSV (hlS _ (by omega)))
          (hH.mem_of_mem_adj (hSV (hlS _ (by omega))) ha))
      · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) <;> omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases h2' : t₂.1 / 2 < 2 * m
      · simp only [h2', ↓reduceDIte]
        have hmem : H.Adj (l[t₁.1 / 2]'(by omega)) (ef ⟨t₂.1 / 2, h2'⟩) ↔
            l[t₁.1 / 2]'(by omega) ∈ H.neighborSet (ef ⟨t₂.1 / 2, h2'⟩) ∩ S :=
          ⟨fun ha ↦ ⟨ha.symm, hlS _ (by omega)⟩, fun ⟨ha, _⟩ ↦ ha.symm⟩
        rw [hmem, hefN]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.Nodup.getElem_inj_iff hnd]
        omega
      · simp only [h2', ↓reduceDIte]
        have ht₂ : t₂.1 = 4 * m + 1 := by omega
        constructor
        · intro ha
          have hmem : l[t₁.1 / 2]'(by omega) ∈ H.neighborSet e := ha.symm
          by_cases h0 : t₁.1 / 2 = 0
          · right; right; omega
          · by_cases hd' : t₁.1 / 2 = 2 * m
            · left; left; omega
            · exact False.elim (hint (t₁.1 / 2) (by omega) (by omega) hmem)
        · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩))
          · have ht1 : t₁.1 / 2 = 2 * m := by omega
            have heqb : l[t₁.1 / 2]'(by omega) = b := by simpa [ht1, hd_eq] using hgl_eq
            rw [heqb]; exact hb.1.symm
          · omega
          · omega
          · have ht1 : t₁.1 / 2 = 0 := by omega
            have heqa : l[t₁.1 / 2]'(by omega) = a := by simpa [ht1] using hhd_eq
            rw [heqa]; exact ha.1.symm
    · simp only [h1, h2, ↓reduceIte]
      by_cases h1' : t₁.1 / 2 < 2 * m
      · simp only [h1', ↓reduceDIte]
        have hmem : H.Adj (ef ⟨t₁.1 / 2, h1'⟩) (l[t₂.1 / 2]'(by omega)) ↔
            l[t₂.1 / 2]'(by omega) ∈ H.neighborSet (ef ⟨t₁.1 / 2, h1'⟩) ∩ S :=
          ⟨fun ha ↦ ⟨ha, hlS _ (by omega)⟩, fun ⟨ha, _⟩ ↦ ha⟩
        rw [hmem, hefN]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.Nodup.getElem_inj_iff hnd]
        omega
      · simp only [h1', ↓reduceDIte]
        have ht₁ : t₁.1 = 4 * m + 1 := by omega
        constructor
        · intro ha
          have hmem : l[t₂.1 / 2]'(by omega) ∈ H.neighborSet e := ha
          by_cases h0 : t₂.1 / 2 = 0
          · left; right; omega
          · by_cases hd' : t₂.1 / 2 = 2 * m
            · right; left; omega
            · exact False.elim (hint (t₂.1 / 2) (by omega) (by omega) hmem)
        · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩))
          · omega
          · have ht2 : t₂.1 / 2 = 0 := by omega
            have heqa : l[t₂.1 / 2]'(by omega) = a := by simpa [ht2] using hhd_eq
            rw [heqa]; exact ha.1
          · have ht2 : t₂.1 / 2 = 2 * m := by omega
            have heqb : l[t₂.1 / 2]'(by omega) = b := by simpa [ht2, hd_eq] using hgl_eq
            rw [heqb]; exact hb.1
          · omega
    · simp only [h1, h2, ↓reduceIte]
      have hEdge : ∀ x ∈ E, ∀ y ∈ E, ¬ H.Adj x y := fun x hx y hy ha ↦
        Set.disjoint_left.mp hH.disjoint (hH.symm.mem_of_mem_adj hx ha) hy
      constructor
      · intro ha
        by_cases h1' : t₁.1 / 2 < 2 * m <;> by_cases h2' : t₂.1 / 2 < 2 * m
        · simp only [h1', h2', ↓reduceDIte] at ha; exact False.elim (hEdge _ (hefE _) _ (hefE _) ha)
        · simp only [h1', h2', ↓reduceDIte] at ha; exact False.elim (hEdge _ (hefE _) _ heE ha)
        · simp only [h1', h2', ↓reduceDIte] at ha; exact False.elim (hEdge _ heE _ (hefE _) ha)
        · simp only [h1', h2', ↓reduceDIte] at ha; exact False.elim (H.loopless.irrefl _ ha)
      · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) <;> omega

/-- Subset form of **Berge's Bicoloring Theorem**: every subset `S ⊆ V` of a finite balanced
hypergraph admits a 2-coloring of `S` such that every hyperedge with `|N_H(e) ∩ S| ≥ 2` contains
both colors in `S`. -/
theorem exists_bicoloring_on [Finite W] {H : SimpleGraph W} {V E : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) :
    ∀ n : ℕ, ∀ S ⊆ V, S.ncard = n →
      ∃ c : W → Bool, ∀ e ∈ E, 2 ≤ (H.neighborSet e ∩ S).ncard →
        (∃ u ∈ S, H.Adj e u ∧ c u = true) ∧ (∃ v ∈ S, H.Adj e v ∧ c v = false) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSV hcard
    by_cases hSempty : S = ∅
    · subst hSempty
      exact ⟨fun _ ↦ true, fun _ _ h2 ↦ by simp at h2⟩
    set H₂ := edge2Graph H E S
    by_cases hedge : ∃ x₀ y₀, H₂.Adj x₀ y₀
    · obtain ⟨x₀, y₀, hxy₀⟩ := hedge
      let HasWalk (par : ℕ) (x : W) : Prop :=
        ∃ l : List W, l.head? = some x₀ ∧ l.getLast? = some x ∧
          l.IsChain H₂.Adj ∧ l.length % 2 = par
      let A : Set W := {x | HasWalk 1 x}
      let B : Set W := {x | HasWalk 0 x}
      let K : Set W := A ∪ B
      have hA_sub : A ⊆ S := by
        rintro x ⟨l, hhd, hgl, hch, _⟩
        cases l with
        | nil => simp at hhd
        | cons a tl =>
          cases tl with
          | nil =>
            have hx : x = x₀ := Option.some.inj (hgl.symm.trans hhd)
            exact hx ▸ hxy₀.1
          | cons b tl' =>
            have hne : a :: b :: tl' ≠ [] := List.cons_ne_nil _ _
            have hstep := List.isChain_iff_getElem.mp hch ((a :: b :: tl').length - 2) (by simp)
            have hlast : (a :: b :: tl')[(a :: b :: tl').length - 1] = x := by
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hgl
              exact Option.some.inj hgl
            have hstep_mem : (a :: b :: tl')[(a :: b :: tl').length - 1] ∈ S := by
              convert hstep.2.1 using 2
              simp
            exact hlast ▸ hstep_mem
      have hB_sub : B ⊆ S := by
        rintro x ⟨l, hhd, hgl, hch, hpar⟩
        cases l with
        | nil => simp at hhd
        | cons a tl =>
          cases tl with
          | nil => simp at hpar
          | cons b tl' =>
            have hne : a :: b :: tl' ≠ [] := List.cons_ne_nil _ _
            have hstep := List.isChain_iff_getElem.mp hch ((a :: b :: tl').length - 2) (by simp)
            have hlast : (a :: b :: tl')[(a :: b :: tl').length - 1] = x := by
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hgl
              exact Option.some.inj hgl
            have hstep_mem : (a :: b :: tl')[(a :: b :: tl').length - 1] ∈ S := by
              convert hstep.2.1 using 2
              simp
            exact hlast ▸ hstep_mem
      have hK_sub : K ⊆ S := Set.union_subset hA_sub hB_sub
      have hx₀A : x₀ ∈ A := ⟨[x₀], rfl, rfl, List.isChain_singleton _, rfl⟩
      have hstep_walk : ∀ {p x y}, HasWalk p x → H₂.Adj x y → HasWalk (1 - p) y := by
        rintro p x y ⟨l, hhd, hgl, hch, hpar⟩ hxy
        have hne_l : l ≠ [] := by intro h; rw [h] at hhd; cases hhd
        refine ⟨l ++ [y], ?_, by simp, ?_, by simp; omega⟩
        · cases l with | nil => exact False.elim (hne_l rfl) | cons a tl => simpa using hhd
        · rw [List.isChain_iff_getElem]
          intro t ht
          have ht' : t < l.length := by simp at ht; omega
          by_cases hlt : t + 1 < l.length
          · rw [List.getElem_append_left ht', List.getElem_append_left hlt]
            exact List.isChain_iff_getElem.mp hch t hlt
          · have ht_last : t = l.length - 1 := by omega
            rw [List.getElem_append_left ht', List.getElem_append_right (by omega)]
            have h0 : t + 1 - l.length = 0 := by omega
            simp only [h0, List.getElem_cons_zero]
            have hlast : l[t] = x := by
              rw [List.getLast?_eq_some_getLast hne_l, List.getLast_eq_getElem] at hgl
              simpa [ht_last] using Option.some.inj hgl
            rwa [hlast]
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro x ⟨l₁, hhd₁, hgl₁, hch₁, hpar₁⟩ ⟨l₂, hhd₂, hgl₂, hch₂, hpar₂⟩
        have hne₁ : l₁ ≠ [] := by intro h; rw [h] at hhd₁; cases hhd₁
        have hne₂ : l₂ ≠ [] := by intro h; rw [h] at hhd₂; cases hhd₂
        have hlen₂ : 2 ≤ l₂.length := by
          cases l₂ with
          | nil => exact False.elim (hne₂ rfl)
          | cons a tl => cases tl with | nil => simp at hpar₂ | cons _ _ => simp
        let w := l₁.dropLast ++ l₂.reverse.dropLast
        have hw_len : w.length = (l₁.length - 1) + (l₂.length - 1) := by simp [w]
        have hw_odd : w.length % 2 = 1 := by omega
        have hget_w : ∀ t (ht : t < w.length),
            w[t] = if h : t < l₁.length - 1 then l₁[t]'(by omega)
              else l₂[l₂.length - 1 - (t - (l₁.length - 1))]'(by omega) := by
          intro t ht; simp only [w]
          by_cases h1 : t < l₁.length - 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
            simp only [h1, ↓reduceDIte]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast,
              List.getElem_reverse]
            simp only [h1, ↓reduceDIte]
            have hdl : l₁.dropLast.length = l₁.length - 1 := by simp
            simp only [hdl]
        have hlen₁_pos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
        have hl₁_0 : l₁[0]'hlen₁_pos = x₀ := by
          cases l₁ with
          | nil => exact False.elim (hne₁ rfl)
          | cons a tl => exact Option.some.inj hhd₁
        have hl₁_last : l₁[l₁.length - 1]'(by omega) = x := by
          rw [List.getLast?_eq_some_getLast hne₁, List.getLast_eq_getElem] at hgl₁
          exact Option.some.inj hgl₁
        have hl₂_0 : l₂[0]'(by omega) = x₀ := by
          cases l₂ with
          | nil => exact False.elim (hne₂ rfl)
          | cons a tl => exact Option.some.inj hhd₂
        have hl₂_last : l₂[l₂.length - 1]'(by omega) = x := by
          rw [List.getLast?_eq_some_getLast hne₂, List.getLast_eq_getElem] at hgl₂
          exact Option.some.inj hgl₂
        have hw_ch : w.IsChain H₂.Adj := by
          rw [List.isChain_iff_getElem]
          intro t ht
          rw [hget_w t (by omega), hget_w (t + 1) ht]
          by_cases h1 : t + 1 < l₁.length - 1
          · have ht_lt : t < l₁.length - 1 := by omega
            simp only [ht_lt, h1, ↓reduceDIte]
            exact List.isChain_iff_getElem.mp hch₁ t (by omega)
          · by_cases h2 : t < l₁.length - 1
            · simp only [h2, h1, ↓reduceDIte]
              have ht_eq : t + 1 = l₁.length - 1 := by omega
              have hsub : l₂.length - 1 - (t + 1 - (l₁.length - 1)) = l₂.length - 1 := by omega
              have hstep := List.isChain_iff_getElem.mp hch₁ t (by omega)
              simp only [hsub, hl₂_last]
              simpa [ht_eq, hl₁_last] using hstep
            · simp only [h2, h1, ↓reduceDIte]
              have hstep := List.isChain_iff_getElem.mp hch₂
                (l₂.length - 1 - (t + 1 - (l₁.length - 1))) (by omega)
              have hidx : l₂.length - 1 - (t + 1 - (l₁.length - 1)) + 1 =
                  l₂.length - 1 - (t - (l₁.length - 1)) := by omega
              simpa [hidx] using hstep.symm
        have hw_close : ∀ a b, w.head? = some a → w.getLast? = some b → H₂.Adj b a := by
          intro a b ha hb
          have hne_w : w ≠ [] := by intro h; rw [h] at hw_len; simp at hw_len; omega
          have ha_eq : a = x₀ := by
            have h0 : w.head? = some (w[0]'(by omega)) := list_head?_eq_getElem_zero (by omega)
            rw [hget_w 0 (by omega)] at h0
            have hval := Option.some.inj (ha.symm.trans h0)
            by_cases h1 : 0 < l₁.length - 1
            · simp only [h1, ↓reduceDIte, hl₁_0] at hval; exact hval
            · simp only [h1, ↓reduceDIte] at hval
              have h1eq : l₁.length = 1 := by
                cases l₁ with | nil => exact False.elim (hne₁ rfl) | cons _ _ => simp at h1 ⊢; omega
              have h0eq : l₁.length - 1 = 0 := by omega
              have hl₁_last0 : l₁[0]'(by omega) = x := by simpa [h0eq] using hl₁_last
              have hx_eq : x = x₀ := hl₁_last0.symm.trans hl₁_0
              have h0b : l₂.length - 1 - (0 - (l₁.length - 1)) = l₂.length - 1 := by omega
              simpa [h0b, hl₂_last, hx_eq] using hval
          have hb_eq : b = l₂[1]'(by omega) := by
            have h1 : w.getLast? = some (w[w.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_some_getLast hne_w, List.getLast_eq_getElem]
            rw [hget_w (w.length - 1) (by omega)] at h1
            have hnot : ¬ (w.length - 1 < l₁.length - 1) := by omega
            simp only [hnot, ↓reduceDIte] at h1
            have hidx : l₂.length - 1 - (w.length - 1 - (l₁.length - 1)) = 1 := by omega
            simpa [hidx] using Option.some.inj (hb.symm.trans h1)
          rw [ha_eq, hb_eq]
          have hstep := List.isChain_iff_getElem.mp hch₂ 0 (by omega)
          simpa [hl₂_0] using hstep.symm
        have hw_ge3 : 3 ≤ w.length := by
          by_contra hlt
          have hw1 : w.length = 1 := by omega
          have hne_w : w ≠ [] := by intro h; rw [h] at hw1; simp at hw1
          have hself := hw_close (w[0]'(by omega)) (w[0]'(by omega))
            (list_head?_eq_getElem_zero (by omega))
            (by
              rw [List.getLast?_eq_some_getLast hne_w, List.getLast_eq_getElem]
              congr 1; simp [hw1])
          exact H₂.loopless.irrefl _ hself
        obtain ⟨m, hm, C, hinj, hadjC⟩ :=
          exists_odd_cycle_of_odd_closed_walk w.length w rfl hw_odd hw_ge3 hw_ch hw_close
        exact no_odd_cycle_edge2Graph hH hBal hSV hm C hinj hadjC
      have hK_closed : ∀ {u v}, u ∈ K → H₂.Adj u v → v ∈ K := by
        rintro u v (huA | huB) huv
        · exact Or.inr (show HasWalk 0 v from hstep_walk huA huv)
        · exact Or.inl (show HasWalk 1 v from hstep_walk huB huv)
      have hK_bip : ∀ u v, H₂.Adj u v → u ∈ K → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
        rintro u v huv (huA | huB)
        · exact Or.inl ⟨huA, show HasWalk 0 v from hstep_walk huA huv⟩
        · exact Or.inr ⟨huB, show HasWalk 1 v from hstep_walk huB huv⟩
      have hK_conn : ∀ u ∈ K, ∀ v ∈ K,
          ∃ l : List W, l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain H₂.Adj := by
        rintro u (⟨l₁, hhd₁, hgl₁, hch₁, _⟩ | ⟨l₁, hhd₁, hgl₁, hch₁, _⟩)
          v (⟨l₂, hhd₂, hgl₂, hch₂, _⟩ | ⟨l₂, hhd₂, hgl₂, hch₂, _⟩) <;>
        · have hne₁ : l₁ ≠ [] := by intro h; rw [h] at hhd₁; cases hhd₁
          have hne₂ : l₂ ≠ [] := by intro h; rw [h] at hhd₂; cases hhd₂
          refine ⟨l₁.reverse.dropLast ++ l₂, ?_, ?_, ?_⟩
          · cases hr : l₁.reverse with
            | nil => exact False.elim (hne₁ (List.reverse_eq_nil_iff.mp hr))
            | cons a tl =>
              have ha : a = u := by
                have := List.head?_reverse (l := l₁)
                rw [hr, hgl₁] at this; exact Option.some.inj this
              cases tl with
              | nil =>
                have hl1_eq : l₁ = [a] := by simpa using congrArg List.reverse hr
                have hx₀_eq : a = x₀ := Option.some.inj (by simpa [hl1_eq] using hhd₁)
                have hu_eq : u = x₀ := ha.symm.trans hx₀_eq
                simpa [hu_eq] using hhd₂
              | cons b tl' => simp [ha]
          · rw [List.getLast?_append_of_ne_nil _ hne₂]; exact hgl₂
          · rw [List.isChain_iff_getElem]
            intro t ht
            have hdl_len : l₁.reverse.dropLast.length = l₁.length - 1 := by simp
            by_cases h1 : t + 1 < l₁.length - 1
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
                List.getElem_dropLast, List.getElem_dropLast,
                List.getElem_reverse, List.getElem_reverse]
              have hstep := List.isChain_iff_getElem.mp hch₁ (l₁.length - 1 - (t + 1)) (by omega)
              have hidx : l₁.length - 1 - (t + 1) + 1 = l₁.length - 1 - t := by omega
              simpa [hidx] using hstep.symm
            · by_cases h2 : t < l₁.length - 1
              · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                  List.getElem_dropLast, List.getElem_reverse]
                have h0 : t + 1 - l₁.reverse.dropLast.length = 0 := by omega
                simp only [h0]
                have hlen₂_pos : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
                have hlen₁_pos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
                have hl2_0 : l₂[0]'hlen₂_pos = x₀ := by
                  cases l₂ with
                  | nil => exact False.elim (hne₂ rfl)
                  | cons a tl => exact Option.some.inj hhd₂
                have hl1_0 : l₁[0]'hlen₁_pos = x₀ := by
                  cases l₁ with
                  | nil => exact False.elim (hne₁ rfl)
                  | cons a tl => exact Option.some.inj hhd₁
                have hidx : l₁.length - 1 - t = 1 := by omega
                have hstep := List.isChain_iff_getElem.mp hch₁ 0 (by omega)
                simpa [hl2_0, hl1_0, hidx] using hstep.symm
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hstep := List.isChain_iff_getElem.mp hch₂
                  (t - l₁.reverse.dropLast.length) (by simp at ht; omega)
                have hidx : t - (l₁.length - 1) + 1 = t + 1 - (l₁.length - 1) := by omega
                simp only [hdl_len] at hstep ⊢
                simpa [hidx] using hstep
      have hside_A : ∀ e ∈ E, Disjoint (H.neighborSet e) B →
          (H.neighborSet e ∩ A).Subsingleton := fun e heE hnoB ↦
        component_side_subsingleton hH hBal hSV hA_sub hB_sub hAB_disj
          (fun u hu v hv ↦ hK_conn u (Or.inl hu) v (Or.inl hv))
          (fun u v hu huv ↦ hK_bip u v huv hu) heE hnoB
      have hside_B : ∀ e ∈ E, Disjoint (H.neighborSet e) A →
          (H.neighborSet e ∩ B).Subsingleton := fun e heE hnoA ↦
        component_side_subsingleton hH hBal hSV hB_sub hA_sub hAB_disj.symm
          (fun u hu v hv ↦ hK_conn u (Or.inr hu) v (Or.inr hv))
          (fun u v hu huv ↦ (hK_bip u v huv (hu.elim Or.inr Or.inl)).symm) heE hnoA
      let S' := S \ K
      have hS'card : S'.ncard < n := by
        rw [← hcard]
        refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩ (Set.toFinite S)
        exact (hsub (hA_sub hx₀A)).2 (Or.inl hx₀A)
      obtain ⟨c', hc'⟩ := ih S'.ncard hS'card S' (Set.sdiff_subset.trans hSV) rfl
      let c : W → Bool := fun v ↦ if v ∈ A then true else if v ∈ B then false else c' v
      have hS'_color : ∀ e ∈ E, 2 ≤ (H.neighborSet e ∩ S').ncard →
          (∃ u ∈ S, H.Adj e u ∧ c u = true) ∧ (∃ v ∈ S, H.Adj e v ∧ c v = false) := by
        intro e heE hS'2
        obtain ⟨⟨x, hxS', hxAdj, hxT⟩, ⟨y, hyS', hyAdj, hyF⟩⟩ := hc' e heE hS'2
        have hxNotA : x ∉ A := fun h ↦ hxS'.2 (Or.inl h)
        have hxNotB : x ∉ B := fun h ↦ hxS'.2 (Or.inr h)
        have hyNotA : y ∉ A := fun h ↦ hyS'.2 (Or.inl h)
        have hyNotB : y ∉ B := fun h ↦ hyS'.2 (Or.inr h)
        exact ⟨⟨x, hxS'.1, hxAdj, by simp [c, hxNotA, hxNotB, hxT]⟩,
          ⟨y, hyS'.1, hyAdj, by simp [c, hyNotA, hyNotB, hyF]⟩⟩
      have hone_K : ∀ e ∈ E, 2 ≤ (H.neighborSet e ∩ S).ncard →
          ∀ u, H.neighborSet e ∩ K = {u} → 2 ≤ (H.neighborSet e ∩ S').ncard := by
        intro e heE h2 u hKeq
        have huN : u ∈ H.neighborSet e := (hKeq.symm ▸ Set.mem_singleton u).1
        have huK : u ∈ K := (hKeq.symm ▸ Set.mem_singleton u).2
        have hge3 : 3 ≤ (H.neighborSet e ∩ S).ncard := by
          by_contra hlt
          have heq2 : (H.neighborSet e ∩ S).ncard = 2 := by omega
          obtain ⟨x₁, x₂, hxne, hpair⟩ := Set.ncard_eq_two.mp heq2
          have hu_in : u ∈ ({x₁, x₂} : Set W) := hpair ▸ ⟨huN, hK_sub huK⟩
          have hother : ∃ w ∈ S, w ≠ u ∧ H.neighborSet e ∩ S = {u, w} := by
            rcases hu_in with rfl | rfl
            · exact ⟨x₂, (hpair.symm ▸ Set.mem_insert_of_mem _ rfl).2, hxne.symm, hpair⟩
            · exact ⟨x₁, (hpair.symm ▸ Set.mem_insert _ _).2, hxne, by rw [hpair, Set.pair_comm]⟩
          obtain ⟨w, hwS, hwu, hpair'⟩ := hother
          have hwN : w ∈ H.neighborSet e := (hpair'.symm ▸ Set.mem_insert_of_mem _ rfl).1
          have hwK : w ∈ K := hK_closed huK ⟨hK_sub huK, hwS, hwu.symm, e, heE, hpair'⟩
          have hw_eq : w = u := by
            have : w ∈ H.neighborSet e ∩ K := ⟨hwN, hwK⟩
            rwa [hKeq, Set.mem_singleton_iff] at this
          exact hwu hw_eq
        have hdiff : H.neighborSet e ∩ S' = (H.neighborSet e ∩ S) \ {u} := by
          ext w; simp only [S', Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hwN, hwS, hwK⟩; exact ⟨⟨hwN, hwS⟩, fun h ↦ hwK (h ▸ huK)⟩
          · rintro ⟨⟨hwN, hwS⟩, hwu⟩
            refine ⟨hwN, hwS, fun hwK ↦ hwu ?_⟩
            have : w ∈ H.neighborSet e ∩ K := ⟨hwN, hwK⟩
            rwa [hKeq, Set.mem_singleton_iff] at this
        have huMem : u ∈ H.neighborSet e ∩ S := ⟨huN, hK_sub huK⟩
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem huMem]
        omega
      refine ⟨c, fun e heE h2 ↦ ?_⟩
      by_cases hmeA : (H.neighborSet e ∩ A).Nonempty
      · by_cases hmeB : (H.neighborSet e ∩ B).Nonempty
        · obtain ⟨u, huN, huA⟩ := hmeA
          obtain ⟨v, hvN, hvB⟩ := hmeB
          have hvNotA : v ∉ A := fun h ↦ Set.disjoint_left.mp hAB_disj h hvB
          exact ⟨⟨u, hA_sub huA, huN, by simp [c, huA]⟩,
            ⟨v, hB_sub hvB, hvN, by simp [c, hvNotA, hvB]⟩⟩
        · have hnoB : Disjoint (H.neighborSet e) B :=
            Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeB)
          obtain ⟨u, huN, huA⟩ := hmeA
          have hKeq : H.neighborSet e ∩ K = {u} := by
            ext w; constructor
            · rintro ⟨hwN, hwA | hwB⟩
              · exact hside_A e heE hnoB ⟨hwN, hwA⟩ ⟨huN, huA⟩
              · exact False.elim (Set.disjoint_left.mp hnoB hwN hwB)
            · rintro rfl; exact ⟨huN, Or.inl huA⟩
          exact hS'_color e heE (hone_K e heE h2 u hKeq)
      · have hnoA : Disjoint (H.neighborSet e) A :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeA)
        by_cases hmeB : (H.neighborSet e ∩ B).Nonempty
        · obtain ⟨u, huN, huB⟩ := hmeB
          have hKeq : H.neighborSet e ∩ K = {u} := by
            ext w; constructor
            · rintro ⟨hwN, hwA | hwB⟩
              · exact False.elim (Set.disjoint_left.mp hnoA hwN hwA)
              · exact hside_B e heE hnoA ⟨hwN, hwB⟩ ⟨huN, huB⟩
            · rintro rfl; exact ⟨huN, Or.inr huB⟩
          exact hS'_color e heE (hone_K e heE h2 u hKeq)
        · have hnoB : Disjoint (H.neighborSet e) B :=
            Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeB)
          have hS'eq : H.neighborSet e ∩ S' = H.neighborSet e ∩ S := by
            ext w; simp only [S', Set.mem_inter_iff, Set.mem_sdiff]
            constructor
            · rintro ⟨hwN, hwS, _⟩; exact ⟨hwN, hwS⟩
            · rintro ⟨hwN, hwS⟩
              refine ⟨hwN, hwS, ?_⟩
              rintro (hwA | hwB)
              · exact Set.disjoint_left.mp hnoA hwN hwA
              · exact Set.disjoint_left.mp hnoB hwN hwB
          exact hS'_color e heE (hS'eq.symm ▸ h2)
    · obtain ⟨x, hxS⟩ := Set.nonempty_iff_ne_empty.mpr hSempty
      let S' := S \ {x}
      have hS'card : S'.ncard < n := by
        rw [← hcard]
        exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hxS) (Set.toFinite S)
      obtain ⟨c, hc⟩ := ih S'.ncard hS'card S' (Set.sdiff_subset.trans hSV) rfl
      refine ⟨c, fun e heE h2 ↦ ?_⟩
      have hge3 : 3 ≤ (H.neighborSet e ∩ S).ncard := by
        by_contra hlt
        have heq2 : (H.neighborSet e ∩ S).ncard = 2 := by omega
        obtain ⟨u, v, huv, hpair⟩ := Set.ncard_eq_two.mp heq2
        have huS : u ∈ S := (hpair.symm ▸ Set.mem_insert _ _).2
        have hvS : v ∈ S := (hpair.symm ▸ Set.mem_insert_of_mem _ rfl).2
        exact hedge ⟨u, v, huS, hvS, huv, e, heE, hpair⟩
      have hS'2 : 2 ≤ (H.neighborSet e ∩ S').ncard := by
        have hsub : (H.neighborSet e ∩ S) \ {x} ⊆ H.neighborSet e ∩ S' := by
          intro w ⟨⟨hw1, hw2⟩, hwx⟩; exact ⟨hw1, hw2, hwx⟩
        have h1 : (H.neighborSet e ∩ S).ncard - 1 ≤ ((H.neighborSet e ∩ S) \ {x}).ncard := by
          by_cases hx : x ∈ H.neighborSet e ∩ S
          · rw [Set.ncard_sdiff_singleton_of_mem hx]
          · rw [Set.sdiff_singleton_eq_self hx]; omega
        have h2' := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      obtain ⟨⟨u, huS', huAdj, huT⟩, ⟨v, hvS', hvAdj, hvF⟩⟩ := hc e heE hS'2
      exact ⟨⟨u, huS'.1, huAdj, huT⟩, ⟨v, hvS'.1, hvAdj, hvF⟩⟩

/-- **Berge's Bicoloring Theorem** (1970): every finite balanced hypergraph admits a 2-coloring of
its hypervertices such that every hyperedge of size `≥ 2` receives both colors. -/
theorem exists_bicoloring_of_isBalanced [Finite W] {H : SimpleGraph W} {V E : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) :
    ∃ c : W → Bool, ∀ e ∈ E, 2 ≤ (H.neighborSet e).ncard →
      (∃ u ∈ V, H.Adj e u ∧ c u = true) ∧ (∃ v ∈ V, H.Adj e v ∧ c v = false) := by
  obtain ⟨c, hc⟩ := exists_bicoloring_on hH hBal V.ncard V Set.Subset.rfl rfl
  refine ⟨c, fun e heE h2 ↦ ?_⟩
  have heq : H.neighborSet e ∩ V = H.neighborSet e :=
    Set.inter_eq_left.mpr fun u hu ↦ hH.symm.mem_of_mem_adj heE hu
  exact hc e heE (heq.symm ▸ h2)

end BergeBicoloring

end Papers.arxiv_2211_00711
