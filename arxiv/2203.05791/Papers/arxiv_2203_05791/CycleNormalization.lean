module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05791.ProofSystem

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Cycle Normalization for `Cℬ^ω`

This file proves the cycle-normalization property for the cyclic proof system `Cℬ^ω` under
standard Lean axioms: every `Cℬ^ω` pre-proof (and every `Cℬ^ω` proof) can be transformed into a
cycle-normal one having the exact same tree-unfolding, root sequent, and cut-freeness.

## Main declarations

- `Papers.«arxiv-2203.05791».subtree`: the rooted subtree `𝒟^{(σ)}` of a derivation tree `𝒟` at
  node `σ`.
- `Papers.«arxiv-2203.05791».treeUnfolding_subtree_eq_of_unfoldNode_eq`: nodes mapping to the
  same inner node under `unfoldNode` have identical subtrees in the tree-unfolding.
- `Papers.«arxiv-2203.05791».cycle_normalization`: every `Cℬ^ω` pre-proof admits a cycle-normal
  `Cℬ^ω` pre-proof with the same tree-unfolding.
- `Papers.«arxiv-2203.05791».cycle_normalization_proof`: every `Cℬ^ω` proof admits a cycle-normal
  `Cℬ^ω` proof with the same tree-unfolding, root sequent, and preserved cut-freeness.

## Source correspondence

- `proof-system.tex` (`prop:cyclenormalization`),
  `appendix.tex` (Appendix A), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

/-- The rooted subtree `𝒟^{(σ)}` of a derivation tree `𝒟` at node `σ`, defined by
`𝒟^{(σ)}(τ) = 𝒟(στ)`. -/
def subtree {S : InductiveSignature} {Φ : IndDefSet S}
    (D : DerivationTree S Φ) (σ : Node) :
    Node → Option (Sequent (BaseFormula S ℕ) × NodeRule S Φ) :=
  fun τ ↦ D.tree (σ ++ τ)

theorem subtree_def {S : InductiveSignature} {Φ : IndDefSet S}
    (D : DerivationTree S Φ) (σ : Node) :
    subtree D σ = fun τ ↦ D.tree (σ ++ τ) := by
  rfl

@[simp]
theorem subtree_apply {S : InductiveSignature} {Φ : IndDefSet S}
    (D : DerivationTree S Φ) (σ τ : Node) :
    subtree D σ τ = D.tree (σ ++ τ) := by
  rfl

/-- Two nodes mapping to the same inner node under `unfoldNode` generate identical subtrees in
the tree-unfolding. -/
theorem treeUnfolding_subtree_eq_of_unfoldNode_eq {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) {σ₁ σ₂ cur : Node}
    (h₁ : P.unfoldNode σ₁ = some cur) (h₂ : P.unfoldNode σ₂ = some cur) :
    subtree P.treeUnfolding σ₁ = subtree P.treeUnfolding σ₂ := by
  funext τ
  simp only [subtree_apply, CBaseOmPreProof.treeUnfolding_tree, P.unfoldNode_append, h₁, h₂]

private theorem prefix_eq_take {α : Type*} {τ l : List α} (h : τ <+: l) :
    τ = l.take τ.length := by
  rcases h with ⟨r, rfl⟩
  exact (List.take_left).symm

private theorem length_lt_of_prefix_ne {α : Type*} {τ l : List α}
    (h : τ <+: l) (hne : τ ≠ l) : τ.length < l.length := by
  refine lt_of_le_of_ne h.length_le fun hlen ↦ hne ?_
  rw [prefix_eq_take h, hlen, List.take_length]

private theorem prefix_of_prefix_append_singleton_ne {α : Type*} {ρ σ : List α} {a : α}
    (hpre : ρ <+: σ ++ [a]) (hne : ρ ≠ σ ++ [a]) : ρ <+: σ := by
  rcases hpre with ⟨r, hr⟩
  cases r using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hr
    exact (hne hr).elim
  | append_singleton r' b =>
    rw [← List.append_assoc] at hr
    have hinit := List.append_inj_left' hr rfl
    exact ⟨r', hinit⟩

private theorem take_prefix_take {α : Type*} {l : List α} {m k : ℕ} (hmk : m ≤ k) :
    l.take m <+: l.take k := by
  have h : l.take m = (l.take k).take m := by
    rw [List.take_take, Nat.min_eq_left hmk]
  rw [h]
  exact List.take_prefix m (l.take k)

private theorem finite_lists_length_le {α : Type*} {S : Set α} (hS : S.Finite) :
    ∀ N : ℕ, {l : List α | l.length ≤ N ∧ ∀ a ∈ l, a ∈ S}.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List α)).subset fun l hl ↦ ?_
    have hlen : l.length = 0 := Nat.eq_zero_of_le_zero hl.1
    exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hlen)
  | N + 1 => by
    have hih := finite_lists_length_le hS N
    have hprod : (S ×ˢ {l : List α | l.length ≤ N ∧ ∀ a ∈ l, a ∈ S}).Finite := hS.prod hih
    have himg : ((fun p : α × List α ↦ p.1 :: p.2) ''
        (S ×ˢ {l : List α | l.length ≤ N ∧ ∀ a ∈ l, a ∈ S})).Finite := hprod.image _
    refine (himg.insert []).subset fun l hl ↦ ?_
    cases l with
    | nil => exact Set.mem_insert [] _
    | cons a t =>
      refine Set.mem_insert_of_mem [] ⟨(a, t), ⟨?_, ?_, ?_⟩, rfl⟩
      · exact hl.2 a List.mem_cons_self
      · have hlen := hl.1
        dsimp only
        simp only [List.length_cons] at hlen
        omega
      · intro x hx
        exact hl.2 x (List.mem_cons_of_mem a hx)

/-- `IsFirstRepeat P σ` holds when `σ` is the first node on its branch of `P.treeUnfolding`
whose rooted subtree repeats that of a strict ancestor. -/
private def IsFirstRepeat {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) (σ : Node) : Prop :=
  σ ∈ P.treeUnfolding.dom ∧
  (∃ σ' : Node, σ' <+: σ ∧ σ' ≠ σ ∧ subtree P.treeUnfolding σ = subtree P.treeUnfolding σ') ∧
  ∀ σ₁ σ₂ : Node, σ₁ <+: σ → σ₁ ≠ σ → σ₂ <+: σ → σ₂ ≠ σ → σ₁ ≠ σ₂ →
    subtree P.treeUnfolding σ₁ ≠ subtree P.treeUnfolding σ₂

private theorem not_isFirstRepeat_nil {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : ¬IsFirstRepeat P [] := by
  rintro ⟨_, ⟨σ', hpre, hne, _⟩, _⟩
  exact hne (List.prefix_nil.mp hpre)

private theorem not_isFirstRepeat_strict_prefix {S : InductiveSignature} {Φ : IndDefSet S}
    {P : CBaseOmPreProof S Φ} {ρ σ : Node}
    (hρ : IsFirstRepeat P ρ) (hσ : IsFirstRepeat P σ) (hpre : ρ <+: σ) (hne : ρ ≠ σ) :
    False := by
  rcases hρ.2.1 with ⟨ρ', hρ'_pre, hρ'_ne, hρ'_sub⟩
  have hρ'_pre_σ : ρ' <+: σ := hρ'_pre.trans hpre
  have hρ'_ne_σ : ρ' ≠ σ := by
    intro heq
    have h1 := length_lt_of_prefix_ne hρ'_pre hρ'_ne
    have h2 := hpre.length_le
    rw [heq] at h1
    omega
  exact hσ.2.2 ρ' ρ hρ'_pre_σ hρ'_ne_σ hpre hne hρ'_ne hρ'_sub.symm

/-- Domain of the cycle-normalized derivation tree: nodes of `P.treeUnfolding` having no strict
ancestor in `IsFirstRepeat P`. -/
private def normDom {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : Set Node :=
  {σ ∈ P.treeUnfolding.dom | ∀ ρ : Node, ρ <+: σ → ρ ≠ σ → ¬IsFirstRepeat P ρ}

private theorem nil_mem_normDom {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : [] ∈ normDom P := by
  refine ⟨(P.treeUnfolding.mem_dom).mpr P.treeUnfolding.root_mem, fun ρ hpre hne ↦ ?_⟩
  exact (hne (List.prefix_nil.mp hpre)).elim

private theorem isFirstRepeat_mem_normDom {S : InductiveSignature} {Φ : IndDefSet S}
    {P : CBaseOmPreProof S Φ} {σ : Node} (h : IsFirstRepeat P σ) : σ ∈ normDom P :=
  ⟨h.1, fun _ hpre hne hρ ↦ not_isFirstRepeat_strict_prefix hρ h hpre hne⟩

private theorem normDom_prefix_closed {S : InductiveSignature} {Φ : IndDefSet S}
    {P : CBaseOmPreProof S Φ} {σ₁ σ₂ : Node} (h : σ₁ ++ σ₂ ∈ normDom P) :
    σ₁ ∈ normDom P := by
  refine ⟨(P.treeUnfolding.mem_dom).mpr
      (P.treeUnfolding.prefix_closed σ₁ σ₂ ((P.treeUnfolding.mem_dom).mp h.1)),
    fun ρ hpre hne ↦ ?_⟩
  have hpre' : ρ <+: σ₁ ++ σ₂ := hpre.trans (List.prefix_append σ₁ σ₂)
  have hne' : ρ ≠ σ₁ ++ σ₂ := by
    intro heq
    have h1 := length_lt_of_prefix_ne hpre hne
    have h2 : σ₁.length ≤ (σ₁ ++ σ₂).length := by simp
    rw [heq] at h1
    omega
  exact h.2 ρ hpre' hne'

private theorem normDom_child_closed {S : InductiveSignature} {Φ : IndDefSet S}
    {P : CBaseOmPreProof S Φ} {σ : Node} {n m : ℕ} (hmn : m ≤ n)
    (h : σ ++ [n] ∈ normDom P) : σ ++ [m] ∈ normDom P := by
  refine ⟨(P.treeUnfolding.mem_dom).mpr
      (P.treeUnfolding.child_closed σ n m hmn ((P.treeUnfolding.mem_dom).mp h.1)),
    fun ρ hpre hne ↦ ?_⟩
  have hρ_pre_σ : ρ <+: σ := prefix_of_prefix_append_singleton_ne hpre hne
  have hρ_pre_n : ρ <+: σ ++ [n] := hρ_pre_σ.trans (List.prefix_append σ [n])
  have hρ_ne_n : ρ ≠ σ ++ [n] := by
    intro heq
    have h1 := hρ_pre_σ.length_le
    rw [heq, List.length_append, List.length_singleton] at h1
    omega
  exact h.2 ρ hρ_pre_n hρ_ne_n

private theorem normDom_append_singleton {S : InductiveSignature} {Φ : IndDefSet S}
    {P : CBaseOmPreProof S Φ} {σ : Node} {n : ℕ}
    (hσ : σ ∈ normDom P) (hnot : ¬IsFirstRepeat P σ)
    (hdom : σ ++ [n] ∈ P.treeUnfolding.dom) : σ ++ [n] ∈ normDom P := by
  refine ⟨hdom, fun ρ hpre hne ↦ ?_⟩
  have hρ_pre_σ : ρ <+: σ := prefix_of_prefix_append_singleton_ne hpre hne
  by_cases hEq : ρ = σ
  · rw [hEq]
    exact hnot
  · exact hσ.2 ρ hρ_pre_σ hEq

/-- The cycle-normalized derivation tree `𝒟'` obtained from `P.treeUnfolding` by turning every
`IsFirstRepeat` node into a bud and pruning all strict descendants of buds. -/
private noncomputable def normTree {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : DerivationTree S Φ where
  tree σ := by
    classical
    exact if h : σ ∈ normDom P then
      if IsFirstRepeat P σ then
        some (P.treeUnfolding.seqOf h.1, .bud)
      else
        P.treeUnfolding.tree σ
    else
      none
  root_mem := by
    classical
    have hnil : [] ∈ normDom P := nil_mem_normDom P
    have hnot : ¬IsFirstRepeat P [] := not_isFirstRepeat_nil P
    simp only [hnil, ↓reduceDIte, hnot, ↓reduceIte]
    exact P.treeUnfolding.root_mem
  prefix_closed σ₁ σ₂ h := by
    classical
    by_cases h12 : σ₁ ++ σ₂ ∈ normDom P
    · have h1 : σ₁ ∈ normDom P := normDom_prefix_closed h12
      simp only [h1, ↓reduceDIte]
      split_ifs
      · simp
      · exact (P.treeUnfolding.mem_dom).mp h1.1
    · simp [h12] at h
  child_closed σ n m hmn h := by
    classical
    by_cases hn : σ ++ [n] ∈ normDom P
    · have hm : σ ++ [m] ∈ normDom P := normDom_child_closed hmn hn
      simp only [hm, ↓reduceDIte]
      split_ifs
      · simp
      · exact (P.treeUnfolding.mem_dom).mp hm.1
    · simp [hn] at h
  bud_no_child σ seq h := by
    classical
    by_cases hσ : σ ∈ normDom P
    · simp only [hσ, ↓reduceDIte] at h
      by_cases hrep : IsFirstRepeat P σ
      · have hnot0 : σ ++ [0] ∉ normDom P := by
          intro h0
          have hpre : σ <+: σ ++ [0] := List.prefix_append σ [0]
          have hne : σ ≠ σ ++ [0] := by simp
          exact h0.2 σ hpre hne hrep
        simp [hnot0]
      · simp only [hrep, ↓reduceIte] at h
        have hbud : σ ∈ P.treeUnfolding.buds := (P.treeUnfolding.mem_buds).mpr ⟨seq, h⟩
        have hempty : P.treeUnfolding.buds = ∅ :=
          (P.treeUnfolding.isBaseOmPreProof_def).mp P.treeUnfolding_isBaseOmPreProof
        rw [hempty] at hbud
        exact hbud.elim
    · simp [hσ] at h
  rule_valid σ seq r h := by
    classical
    by_cases hσ : σ ∈ normDom P
    · simp only [hσ, ↓reduceDIte] at h
      by_cases hrep : IsFirstRepeat P σ
      · simp [hrep] at h
      · simp only [hrep, ↓reduceIte] at h
        rcases P.treeUnfolding.rule_valid σ seq r h with ⟨prems, hprems, hnone, hinst⟩
        refine ⟨prems, ?_, ?_, hinst⟩
        · intro i
          rcases hprems i with ⟨lbl, htree_i⟩
          have hdom_i : σ ++ [i.1] ∈ P.treeUnfolding.dom := by
            rw [DerivationTree.mem_dom, htree_i]
            simp
          have hnorm_i : σ ++ [i.1] ∈ normDom P := normDom_append_singleton hσ hrep hdom_i
          by_cases hrep_i : IsFirstRepeat P (σ ++ [i.1])
          · refine ⟨.bud, ?_⟩
            simp only [hnorm_i, ↓reduceDIte, hrep_i, ↓reduceIte]
            congr 2
            exact P.treeUnfolding.seqOf_eq_of_tree_eq htree_i
          · refine ⟨lbl, ?_⟩
            simp only [hnorm_i, ↓reduceDIte, hrep_i, ↓reduceIte]
            exact htree_i
        · have hnot_dom : σ ++ [prems.length] ∉ normDom P := by
            intro hmem
            have h1 := hmem.1
            rw [DerivationTree.mem_dom, hnone] at h1
            simp at h1
          simp [hnot_dom]
    · simp [hσ] at h

private theorem normTree_dom_eq {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : (normTree P).dom = normDom P := by
  classical
  ext σ
  rw [DerivationTree.mem_dom]
  simp only [normTree]
  split_ifs with hσ hrep
  · simp [hσ]
  · exact ⟨fun _ ↦ hσ, fun _ ↦ (P.treeUnfolding.mem_dom).mp hσ.1⟩
  · simp [hσ]

private theorem mem_normTree_buds_iff {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) {σ : Node} :
    σ ∈ (normTree P).buds ↔ IsFirstRepeat P σ := by
  classical
  rw [DerivationTree.mem_buds]
  constructor
  · rintro ⟨seq, h⟩
    simp only [normTree] at h
    split_ifs at h with hσ hrep
    · exact hrep
    · have hbud : σ ∈ P.treeUnfolding.buds := (P.treeUnfolding.mem_buds).mpr ⟨seq, h⟩
      have hempty : P.treeUnfolding.buds = ∅ :=
        (P.treeUnfolding.isBaseOmPreProof_def).mp P.treeUnfolding_isBaseOmPreProof
      rw [hempty] at hbud
      exact hbud.elim
  · intro hrep
    have hσ : σ ∈ normDom P := isFirstRepeat_mem_normDom hrep
    refine ⟨P.treeUnfolding.seqOf hσ.1, ?_⟩
    simp only [normTree, hσ, ↓reduceDIte, hrep, ↓reduceIte]

private theorem mem_normTree_innerNodes_iff {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) {σ : Node} :
    σ ∈ (normTree P).innerNodes ↔ σ ∈ normDom P ∧ ¬IsFirstRepeat P σ := by
  rw [(normTree P).innerNodes_eq_dom_diff_buds, Set.mem_sdiff, normTree_dom_eq,
    mem_normTree_buds_iff]

private theorem normTree_tree_eq_of_inner {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) {σ : Node} (h : σ ∈ (normTree P).innerNodes) :
    (normTree P).tree σ = P.treeUnfolding.tree σ := by
  classical
  rw [mem_normTree_innerNodes_iff] at h
  simp only [normTree, h.1, ↓reduceDIte, h.2, ↓reduceIte]

private theorem normTree_seqOf_eq {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) {σ : Node} (h : σ ∈ (normTree P).dom) :
    (normTree P).seqOf h =
      P.treeUnfolding.seqOf ((normTree_dom_eq P ▸ h).1) := by
  classical
  have hσ : σ ∈ normDom P := normTree_dom_eq P ▸ h
  by_cases hrep : IsFirstRepeat P σ
  · have ht : (normTree P).tree σ = some (P.treeUnfolding.seqOf hσ.1, .bud) := by
      simp only [normTree, hσ, ↓reduceDIte, hrep, ↓reduceIte]
    exact (normTree P).seqOf_eq_of_tree_eq ht
  · have ht : (normTree P).tree σ = P.treeUnfolding.tree σ := by
      simp only [normTree, hσ, ↓reduceDIte, hrep, ↓reduceIte]
    rw [P.treeUnfolding.tree_eq_some_seqOf_ruleOf hσ.1] at ht
    exact (normTree P).seqOf_eq_of_tree_eq ht

private theorem normDom_length_le {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) :
    let hfin : P.D.innerNodes.Finite := P.dom_finite.subset P.D.innerNodes_subset_dom
    ∀ σ ∈ normDom P, σ.length ≤ hfin.toFinset.card := by
  classical
  intro hfin σ hσ
  by_contra hlt
  push Not at hlt
  let F : Finset Node := hfin.toFinset
  have htake_dom : ∀ i : Fin σ.length, σ.take i.1 ∈ P.treeUnfolding.dom := by
    intro i
    rcases List.take_prefix i.1 σ with ⟨r, hr⟩
    rw [← hr] at hσ
    exact (P.treeUnfolding.mem_dom).mpr
      (P.treeUnfolding.prefix_closed (σ.take i.1) r ((P.treeUnfolding.mem_dom).mp hσ.1))
  let f : Fin σ.length → F := fun i ↦
    let hsome : (P.unfoldNode (σ.take i.1)).isSome :=
      (P.unfoldNode_isSome_iff_mem_treeUnfolding_dom (σ.take i.1)).mpr (htake_dom i)
    ⟨(P.unfoldNode (σ.take i.1)).get hsome,
      hfin.mem_toFinset.mpr (P.unfoldNode_inner (Option.some_get hsome).symm)⟩
  have hcard : Fintype.card F < Fintype.card (Fin σ.length) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    exact hlt
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, hfeq⟩
  have hsub_ij : subtree P.treeUnfolding (σ.take i.1) = subtree P.treeUnfolding (σ.take j.1) := by
    have hi_some : (P.unfoldNode (σ.take i.1)).isSome :=
      (P.unfoldNode_isSome_iff_mem_treeUnfolding_dom (σ.take i.1)).mpr (htake_dom i)
    have hj_some : (P.unfoldNode (σ.take j.1)).isSome :=
      (P.unfoldNode_isSome_iff_mem_treeUnfolding_dom (σ.take j.1)).mpr (htake_dom j)
    have hval : (P.unfoldNode (σ.take i.1)).get hi_some =
        (P.unfoldNode (σ.take j.1)).get hj_some := congrArg Subtype.val hfeq
    exact treeUnfolding_subtree_eq_of_unfoldNode_eq P
      (Option.some_get hi_some).symm (hval.symm ▸ (Option.some_get hj_some).symm)
  have hEx : ∃ k, k < σ.length ∧ ∃ m < k,
      subtree P.treeUnfolding (σ.take m) = subtree P.treeUnfolding (σ.take k) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · exact ⟨j.1, j.2, i.1, hlt', hsub_ij⟩
    · exact ⟨i.1, i.2, j.1, hgt', hsub_ij.symm⟩
  let k : ℕ := Nat.find hEx
  have hk_spec := Nat.find_spec hEx
  have hk_lt : k < σ.length := hk_spec.1
  rcases hk_spec.2 with ⟨m, hmk, hm_eq⟩
  have hrep_k : IsFirstRepeat P (σ.take k) := by
    refine ⟨htake_dom ⟨k, hk_lt⟩, ?_, ?_⟩
    · refine ⟨σ.take m, take_prefix_take (Nat.le_of_lt hmk), ?_, hm_eq.symm⟩
      intro heq
      have hlen := congrArg List.length heq
      rw [List.length_take, List.length_take, Nat.min_eq_left (by omega),
        Nat.min_eq_left (by omega)] at hlen
      omega
    · intro σ₁ σ₂ h1pre h1ne h2pre h2ne h12 hsub12
      have hlen_k : (σ.take k).length = k := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
      have h1len : σ₁.length < k := hlen_k ▸ length_lt_of_prefix_ne h1pre h1ne
      have h2len : σ₂.length < k := hlen_k ▸ length_lt_of_prefix_ne h2pre h2ne
      have h1eq : σ₁ = σ.take σ₁.length := calc
        σ₁ = (σ.take k).take σ₁.length := prefix_eq_take h1pre
        _ = σ.take σ₁.length := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt h1len)]
      have h2eq : σ₂ = σ.take σ₂.length := calc
        σ₂ = (σ.take k).take σ₂.length := prefix_eq_take h2pre
        _ = σ.take σ₂.length := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt h2len)]
      have hne_len : σ₁.length ≠ σ₂.length := by
        intro hlen
        exact h12 (by rw [h1eq, h2eq, hlen])
      rw [h1eq, h2eq] at hsub12
      rcases lt_or_gt_of_ne hne_len with hlt' | hgt'
      · exact Nat.find_min hEx h2len ⟨by omega, σ₁.length, hlt', hsub12⟩
      · exact Nat.find_min hEx h1len ⟨by omega, σ₂.length, hgt', hsub12.symm⟩
  have hpre_k : σ.take k <+: σ := List.take_prefix k σ
  have hne_k : σ.take k ≠ σ := by
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk_lt)] at hlen
    omega
  exact hσ.2 (σ.take k) hpre_k hne_k hrep_k

private theorem normDom_finite {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : (normDom P).Finite := by
  classical
  have hfin_inner : P.D.innerNodes.Finite := P.dom_finite.subset P.D.innerNodes_subset_dom
  have hlist_fin : ∀ l : List ℕ, {a | a ∈ l}.Finite := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      have : {x | x ∈ a :: t} = insert a {x | x ∈ t} := by
        ext x
        simp
      rw [this]
      exact ih.insert a
  have helems : (⋃ τ ∈ P.D.dom, {a | a ∈ τ}).Finite :=
    P.dom_finite.biUnion fun τ _ ↦ hlist_fin τ
  refine (finite_lists_length_le helems hfin_inner.toFinset.card).subset ?_
  intro σ hσ
  refine ⟨normDom_length_le P σ hσ, fun n hn ↦ ?_⟩
  rcases List.append_of_mem hn with ⟨pre, suf, rfl⟩
  have hpre_n_dom : pre ++ [n] ∈ P.treeUnfolding.dom := by
    have hrew : pre ++ n :: suf = (pre ++ [n]) ++ suf := by simp
    rw [hrew] at hσ
    exact (P.treeUnfolding.mem_dom).mpr
      (P.treeUnfolding.prefix_closed (pre ++ [n]) suf ((P.treeUnfolding.mem_dom).mp hσ.1))
  have hsome : (P.unfoldNode (pre ++ [n])).isSome :=
    (P.unfoldNode_isSome_iff_mem_treeUnfolding_dom (pre ++ [n])).mpr hpre_n_dom
  rw [P.unfoldNode_append] at hsome
  cases hu : P.unfoldNode pre with
  | none => simp [hu] at hsome
  | some cur =>
    simp only [hu, Option.bind_some, CBaseOmPreProof.unfoldNodeFrom_cons,
      CBaseOmPreProof.unfoldNodeFrom_nil] at hsome
    cases hs : P.unfoldStep cur n with
    | none => simp [hs] at hsome
    | some nxt =>
      have hdom_cur : cur ++ [n] ∈ P.D.dom :=
        (P.unfoldStep_isSome_iff cur n).mp (by simp [hs])
      exact Set.mem_biUnion hdom_cur (by simp)

/-- The cycle-normalized `Cℬ^ω` pre-proof constructed from `P`. -/
private noncomputable def normPreProof {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : CBaseOmPreProof S Φ where
  D := normTree P
  dom_finite := by
    rw [normTree_dom_eq]
    exact normDom_finite P
  companion σ h :=
    Classical.choose ((mem_normTree_buds_iff P).mp h).2.1
  companion_inner σ h := by
    have hrep : IsFirstRepeat P σ := (mem_normTree_buds_iff P).mp h
    have hspec := Classical.choose_spec hrep.2.1
    rcases hspec with ⟨hpre, hne, _⟩
    have hσ_norm : σ ∈ normDom P := isFirstRepeat_mem_normDom hrep
    have hcomp_norm : Classical.choose hrep.2.1 ∈ normDom P := by
      rcases hpre with ⟨r, hr⟩
      rw [← hr] at hσ_norm
      exact normDom_prefix_closed hσ_norm
    rw [mem_normTree_innerNodes_iff]
    exact ⟨hcomp_norm, hσ_norm.2 _ hpre hne⟩
  companion_seq σ h := by
    have hrep : IsFirstRepeat P σ := (mem_normTree_buds_iff P).mp h
    have hspec := Classical.choose_spec hrep.2.1
    rw [normTree_seqOf_eq, normTree_seqOf_eq]
    have htree_eq : P.treeUnfolding.tree (Classical.choose hrep.2.1) = P.treeUnfolding.tree σ := by
      have h0 := congrFun hspec.2.2 []
      simp only [subtree_apply, List.append_nil] at h0
      exact h0.symm
    have hdom_σ : σ ∈ P.treeUnfolding.dom := hrep.1
    have ht := P.treeUnfolding.tree_eq_some_seqOf_ruleOf hdom_σ
    rw [← htree_eq] at ht
    exact P.treeUnfolding.seqOf_eq_of_tree_eq ht

private theorem normPreProof_isCycleNormal {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) : (normPreProof P).IsCycleNormal := by
  rw [CBaseOmPreProof.isCycleNormal_def]
  intro σ h
  have hrep : IsFirstRepeat P σ := (mem_normTree_buds_iff P).mp h
  exact (Classical.choose_spec hrep.2.1).1

private theorem normPreProof_companion_subtree {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) {σ : Node} (h : σ ∈ (normPreProof P).D.buds) :
    subtree P.treeUnfolding σ = subtree P.treeUnfolding ((normPreProof P).companion σ h) := by
  have hrep : IsFirstRepeat P σ := (mem_normTree_buds_iff P).mp h
  exact (Classical.choose_spec hrep.2.1).2.2

private theorem unfoldNode_eq_none_of_not_dom_of_no_bud_prefix
    {S : InductiveSignature} {Φ : IndDefSet S} (Q : CBaseOmPreProof S Φ)
    {σ : Node} (hnotdom : σ ∉ Q.D.dom) (hnobud : ∀ ρ, ρ <+: σ → ρ ∉ Q.D.buds) :
    Q.unfoldNode σ = none := by
  induction σ using List.reverseRecOn with
  | nil => exact (hnotdom ((Q.D.mem_dom).mpr Q.D.root_mem)).elim
  | append_singleton τ n ih =>
    by_cases hτ : τ ∈ Q.D.dom
    · have hτ_not_bud : τ ∉ Q.D.buds := hnobud τ (List.prefix_append τ [n])
      have hτ_inner : τ ∈ Q.D.innerNodes := by
        rw [Q.D.innerNodes_eq_dom_diff_buds]
        exact ⟨hτ, hτ_not_bud⟩
      rw [Q.unfoldNode_append, Q.unfoldNode_eq_self_of_inner hτ_inner, Option.bind_some,
        CBaseOmPreProof.unfoldNodeFrom_cons]
      have hs_none : Q.unfoldStep τ n = none := by
        rw [← Option.not_isSome_iff_eq_none, Q.unfoldStep_isSome_iff]
        exact hnotdom
      simp [hs_none]
    · have hτ_none : Q.unfoldNode τ = none :=
        ih hτ fun ρ hpre ↦ hnobud ρ (hpre.trans (List.prefix_append τ [n]))
      rw [Q.unfoldNode_append, hτ_none]
      rfl

private theorem normPreProof_treeUnfolding_eq {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) :
    (normPreProof P).treeUnfolding = P.treeUnfolding := by
  refine DerivationTree.ext (funext fun σ ↦ ?_)
  suffices h : ∀ n (σ : Node), σ.length = n →
      (normPreProof P).treeUnfolding.tree σ = P.treeUnfolding.tree σ from h σ.length σ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hlen
    by_cases hex : ∃ ρ : Node, ρ <+: σ ∧ IsFirstRepeat P ρ
    · rcases hex with ⟨ρ, hpre, hrep⟩
      have hbud : ρ ∈ (normPreProof P).D.buds := (mem_normTree_buds_iff P).mpr hrep
      rcases hpre with ⟨suf, rfl⟩
      have hcomp_lt : ((normPreProof P).companion ρ hbud).length < ρ.length :=
        (normPreProof P).companion_length_lt_of_isCycleNormal (normPreProof_isCycleNormal P) hbud
      have hlen_lt : ((normPreProof P).companion ρ hbud ++ suf).length < n := by
        rw [← hlen, List.length_append, List.length_append]
        omega
      rw [(normPreProof P).treeUnfolding_eq_bud hbud suf, ih _ hlen_lt _ rfl]
      have hsub := congrFun (normPreProof_companion_subtree P hbud) suf
      simp only [subtree_apply] at hsub
      exact hsub.symm
    · push Not at hex
      by_cases hdom : σ ∈ P.treeUnfolding.dom
      · have hnorm : σ ∈ normDom P := ⟨hdom, fun ρ hpre _ ↦ hex ρ hpre⟩
        have hnotrep : ¬IsFirstRepeat P σ := hex σ (List.prefix_refl σ)
        have hinner : σ ∈ (normPreProof P).D.innerNodes :=
          (mem_normTree_innerNodes_iff P).mpr ⟨hnorm, hnotrep⟩
        rw [(normPreProof P).treeUnfolding_eq_inner hinner]
        exact normTree_tree_eq_of_inner P hinner
      · have hnotnorm : σ ∉ (normPreProof P).D.dom := by
          change σ ∉ (normTree P).dom
          rw [normTree_dom_eq]
          exact fun h ↦ hdom h.1
        have hnobud : ∀ ρ, ρ <+: σ → ρ ∉ (normPreProof P).D.buds := by
          intro ρ hpre hbud
          exact hex ρ hpre ((mem_normTree_buds_iff P).mp hbud)
        have hnone_left : (normPreProof P).unfoldNode σ = none :=
          unfoldNode_eq_none_of_not_dom_of_no_bud_prefix (normPreProof P) hnotnorm hnobud
        have hnone_right : P.treeUnfolding.tree σ = none := by
          rw [← Option.not_isSome_iff_eq_none]
          exact fun h ↦ hdom ((P.treeUnfolding.mem_dom).mpr h)
        rw [CBaseOmPreProof.treeUnfolding_tree, hnone_left, Option.bind_none, hnone_right]

/-- Cycle normalization for `Cℬ^ω` pre-proofs: every `Cℬ^ω` pre-proof admits a cycle-normal
`Cℬ^ω` pre-proof with the same tree-unfolding. -/
theorem cycle_normalization {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmPreProof S Φ) :
    ∃ P' : CBaseOmPreProof S Φ, P'.IsCycleNormal ∧ P'.treeUnfolding = P.treeUnfolding :=
  ⟨normPreProof P, normPreProof_isCycleNormal P, normPreProof_treeUnfolding_eq P⟩

/-- Cycle normalization for `Cℬ^ω` proofs: every `Cℬ^ω` proof admits a cycle-normal `Cℬ^ω` proof
with the same tree-unfolding, root sequent, and preserved cut-freeness. -/
theorem cycle_normalization_proof {S : InductiveSignature} {Φ : IndDefSet S}
    (P : CBaseOmProof S Φ) :
    ∃ P' : CBaseOmProof S Φ,
      P'.IsCycleNormal ∧
      P'.treeUnfolding = P.treeUnfolding ∧
      P'.D.rootSeq = P.D.rootSeq ∧
      (P.D.IsCutFree → P'.D.IsCutFree) := by
  rcases cycle_normalization P.toCBaseOmPreProof with ⟨P', hcn, hunf⟩
  refine ⟨⟨P', hunf.symm ▸ P.gtc⟩, hcn, hunf, ?_, ?_⟩
  · rw [← P'.treeUnfolding_rootSeq, hunf, P.toCBaseOmPreProof.treeUnfolding_rootSeq]
  · intro hcf
    rw [← P'.treeUnfolding_isCutFree_iff, hunf, P.toCBaseOmPreProof.treeUnfolding_isCutFree_iff]
    exact hcf

end Papers.arxiv_2203_05791
