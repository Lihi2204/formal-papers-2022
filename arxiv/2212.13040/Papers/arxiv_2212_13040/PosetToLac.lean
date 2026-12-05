module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13040.PlaneTree
public import Papers.arxiv_2212_13040.UnitIntervalPoset

import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup

/-!
# Poset-to-Tree Construction (`constr:posettolac`)

Formalizes the map $\Lambda_{\mathrm{poset}} : \mathcal{P}_n \to \mathcal{T}_n$
(`constr:posettolac`) from Section 3 of Wenjie Fang, *Bijective proof of a conjecture on unit
interval posets* (`arXiv:2212.13040`), constructing a plane tree top-down from the parent pointer
map induced by `P.downCount` and characterizing its root children, non-root parents, and
decreasing-index sibling order under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `optIdx`, `childIndices`, `mem_childIndices_iff`, `childIndices_nodup`,
  `childIndices_pairwise_gt`: decreasing-index sibling lists under a parent pointer map.
- `treeFromParent`, `treeFromParent_eq`, `treeFromParent_congr`: top-down ordered tree
  construction from an acyclic parent pointer map `parent : Fin n → Option (Fin n)`.
- `downParent`, `downParent_def`, `downParent_eq_none_iff`, `downParent_eq_some_iff`,
  `downParent_lt`: parent pointer induced by a bounded down-count map `d : Fin n → ℕ`.
- `treeFromDownCount`, `treeFromDownCount_val`,
  `bfsEquiv_treeFromDownCount_parentPath_eq_nil_iff`,
  `bfsEquiv_treeFromDownCount_parentPath_eq_some_iff`,
  `bfsEquiv_treeFromDownCount_sibling_lt_iff`: plane tree built from a monotone down-count map
  and its BFS parent/sibling characterizations.
- `posettolac`, `posettolac_def`, `posettolac_parent_spec`: the map `posettolac n P` and its
  parent-pointer and sibling-order specification.

## Source correspondence

- `unit-interval-order.tex`:
  - Construction `\label{constr:posettolac}`: `treeFromParent`, `treeFromDownCount`,
    `posettolac`, `posettolac_parent_spec`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

/-- Auxiliary index-rank on `Option (Fin n)` sending `none` to `0` and `some j` to `j.1 + 1`. -/
def optIdx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some j => j.1 + 1

@[simp]
theorem optIdx_none {n : ℕ} : optIdx (none : Option (Fin n)) = 0 := by
  rw [optIdx]

@[simp]
theorem optIdx_some {n : ℕ} (j : Fin n) : optIdx (some j) = j.1 + 1 := by
  rw [optIdx]

/-- Decreasing-index list of children of `p` under a parent pointer map `parent`. -/
def childIndices {n : ℕ} (parent : Fin n → Option (Fin n)) (p : Option (Fin n)) : List (Fin n) :=
  (List.finRange n).reverse.filter fun j ↦ decide (parent j = p)

/-- Membership in `childIndices parent p` characterizes indices with `parent j = p`. -/
@[simp]
theorem mem_childIndices_iff {n : ℕ} (parent : Fin n → Option (Fin n))
    (p : Option (Fin n)) (j : Fin n) :
    j ∈ childIndices parent p ↔ parent j = p := by
  simp [childIndices]

/-- `childIndices parent p` contains no duplicate indices. -/
theorem childIndices_nodup {n : ℕ} (parent : Fin n → Option (Fin n))
    (p : Option (Fin n)) : (childIndices parent p).Nodup :=
  (List.nodup_reverse.mpr (List.nodup_finRange n)).filter _

/-- Elements of `childIndices parent p` appear in strictly decreasing order of `Fin n`. -/
theorem childIndices_pairwise_gt {n : ℕ} (parent : Fin n → Option (Fin n))
    (p : Option (Fin n)) : (childIndices parent p).Pairwise fun a b ↦ b < a := by
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_reverse, List.pairwise_iff_getElem]
  intro a b ha hb hab
  simpa using hab

private lemma idxOf_childIndices_lt_iff {n : ℕ} (parent : Fin n → Option (Fin n))
    (p : Option (Fin n)) {j₁ j₂ : Fin n}
    (h₁ : j₁ ∈ childIndices parent p) (h₂ : j₂ ∈ childIndices parent p) :
    (childIndices parent p).idxOf j₁ < (childIndices parent p).idxOf j₂ ↔ j₂ < j₁ := by
  have hpw := List.pairwise_iff_getElem.mp (childIndices_pairwise_gt parent p)
  have hi₁ := List.idxOf_lt_length_iff.mpr h₁
  have hi₂ := List.idxOf_lt_length_iff.mpr h₂
  refine ⟨fun hlt ↦ by simpa [List.getElem_idxOf] using hpw _ _ hi₁ hi₂ hlt, fun hgt ↦ ?_⟩
  by_contra hle
  rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hlt
  · have hget := congrArg (fun k ↦ (childIndices parent p)[k]?) heq
    rw [List.getElem?_eq_getElem hi₂, List.getElem?_eq_getElem hi₁, Option.some.injEq,
      List.getElem_idxOf, List.getElem_idxOf] at hget
    exact lt_irrefl _ (hget ▸ hgt)
  · have hg := hpw _ _ hi₂ hi₁ hlt
    rw [List.getElem_idxOf, List.getElem_idxOf] at hg
    exact lt_asymm hgt hg

/-- Build a rooted `OrderedTree Unit` top-down from a parent pointer map
`parent : Fin n → Option (Fin n)` satisfying `parent j = some i → i < j`, ordering siblings from
left to right in decreasing index order. -/
def treeFromParent {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (p : Option (Fin n) := none) :
    OrderedTree Unit :=
  .node () ((childIndices parent p).attach.map fun j ↦
    treeFromParent parent hlt (some j.1))
termination_by match p with | none => n | some i => n - (i.1 + 1)
decreasing_by
  have hp : parent j.1 = p := (mem_childIndices_iff parent p j.1).mp j.2
  have hj_lt : j.1.1 < n := j.1.2
  cases p with
  | none => dsimp only; omega
  | some i =>
    have hij : i.1 < j.1.1 := hlt j.1 i hp
    dsimp only; omega

/-- Recursive unfolding of `treeFromParent` without `.attach`. -/
theorem treeFromParent_eq {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (p : Option (Fin n)) :
    treeFromParent parent hlt p =
      .node () ((childIndices parent p).map fun j ↦ treeFromParent parent hlt (some j)) := by
  rw [treeFromParent]
  simp

/-- Congruence of `treeFromParent` under equality of parent pointer maps. -/
theorem treeFromParent_congr {n : ℕ} {p₁ p₂ : Fin n → Option (Fin n)} (h : p₁ = p₂)
    (hlt₁ : ∀ j i, p₁ j = some i → i < j) (hlt₂ : ∀ j i, p₂ j = some i → i < j)
    (q : Option (Fin n)) :
    treeFromParent p₁ hlt₁ q = treeFromParent p₂ hlt₂ q := by
  subst h
  rfl

private def followPath {n : ℕ} (parent : Fin n → Option (Fin n)) :
    Option (Fin n) → List ℕ → Option (Option (Fin n))
  | q, [] => some q
  | q, i :: r =>
    let cs := childIndices parent q
    if hi : i < cs.length then followPath parent (some cs[i]) r else none

private def pathOf {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) : Option (Fin n) → List ℕ
  | none => []
  | some j => pathOf parent hlt (parent j) ++ [(childIndices parent (parent j)).idxOf j]
termination_by p => optIdx p
decreasing_by
  cases hp : parent j with
  | none => simp [optIdx]
  | some i => have hij : i.1 < j.1 := hlt j i hp; simp only [optIdx]; omega

private lemma pathOf_none {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) : pathOf parent hlt none = [] := by
  unfold pathOf
  rfl

private lemma pathOf_some {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (j : Fin n) :
    pathOf parent hlt (some j) =
      pathOf parent hlt (parent j) ++ [(childIndices parent (parent j)).idxOf j] := by
  conv_lhs => unfold pathOf

private lemma followPath_append {n : ℕ} (parent : Fin n → Option (Fin n))
    (r₁ r₂ : List ℕ) (q q' : Option (Fin n)) (h : followPath parent q r₁ = some q') :
    followPath parent q (r₁ ++ r₂) = followPath parent q' r₂ := by
  induction r₁ generalizing q with
  | nil => simp only [followPath, Option.some.injEq] at h; subst h; rfl
  | cons i r₁ ih =>
    simp only [List.cons_append, followPath] at h ⊢
    split_ifs at h ⊢ with hi
    exact ih (some (childIndices parent q)[i]) h

private lemma followPath_pathOf {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (p : Option (Fin n)) :
    followPath parent none (pathOf parent hlt p) = some p := by
  have hstrong : ∀ k p, optIdx p ≤ k → followPath parent none (pathOf parent hlt p) = some p := by
    intro k
    induction k with
    | zero =>
      intro p hp
      cases p with
      | none => rw [pathOf_none, followPath]
      | some j => simp [optIdx] at hp
    | succ k ih =>
      intro p hp
      cases p with
      | none => rw [pathOf_none, followPath]
      | some j =>
        rw [pathOf_some]
        have hidx_lt : (childIndices parent (parent j)).idxOf j <
            (childIndices parent (parent j)).length :=
          List.idxOf_lt_length_iff.mpr ((mem_childIndices_iff parent (parent j) j).mpr rfl)
        have hpar_le : optIdx (parent j) ≤ k := by
          cases hpar : parent j with
          | none => simp [optIdx]
          | some i =>
            have hij : i.1 < j.1 := hlt j i hpar
            simp only [optIdx] at hp ⊢
            omega
        rw [followPath_append parent _ _ none (parent j) (ih (parent j) hpar_le)]
        simp only [followPath, hidx_lt, ↓reduceDIte, List.getElem_idxOf]
  exact hstrong (optIdx p) p le_rfl

private lemma validPath_treeFromParent_iff {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (q : Option (Fin n)) (r : List ℕ) :
    ValidPath (treeFromParent parent hlt q) r ↔ (followPath parent q r).isSome := by
  induction r generalizing q with
  | nil => simp [followPath]
  | cons i r ih =>
    rw [treeFromParent_eq, validPath_node_cons, followPath]
    simp only [List.length_map]
    split_ifs with hi
    · simp only [List.getElem_map, ih (some (childIndices parent q)[i])]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hi, h⟩⟩
    · exact ⟨fun ⟨h, _⟩ ↦ absurd h hi, fun h ↦ by simp at h⟩

private lemma pathOf_eq_of_followPath {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (r : List ℕ) :
    ∀ q p : Option (Fin n), followPath parent q r = some p →
      pathOf parent hlt p = pathOf parent hlt q ++ r := by
  induction r with
  | nil =>
    intro q p h
    simp only [followPath, Option.some.injEq] at h
    subst h
    simp
  | cons i r ih =>
    intro q p h
    simp only [followPath] at h
    split_ifs at h with hi
    let j := (childIndices parent q)[i]
    have hpj : parent j = q := (mem_childIndices_iff parent q j).mp (List.getElem_mem hi)
    have hidx : (childIndices parent q).idxOf j = i :=
      (childIndices_nodup parent q).idxOf_getElem i hi
    rw [ih (some j) p h, pathOf_some, hpj, hidx, List.append_assoc, List.singleton_append]

private lemma mem_bfsList_treeFromParent_iff {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (r : List ℕ) :
    r ∈ bfsList (treeFromParent parent hlt none) ↔
      ∃ j : Fin n, pathOf parent hlt (some j) = r := by
  rw [mem_bfsList_iff, validPath_treeFromParent_iff]
  constructor
  · rintro ⟨hne, hsome⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    have hr := pathOf_eq_of_followPath parent hlt r none p hp
    rw [pathOf_none, List.nil_append] at hr
    cases p with
    | none => rw [pathOf_none] at hr; exact absurd hr.symm hne
    | some j => exact ⟨j, hr⟩
  · rintro ⟨j, rfl⟩
    refine ⟨?_, by rw [followPath_pathOf]; rfl⟩
    rw [pathOf_some]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- Two duplicate-free lists pairwise ordered by an asymmetric relation and having the same
membership are equal. -/
theorem eq_of_pairwise_of_mem_iff {α : Type*} {R : α → α → Prop}
    (hasymm : ∀ a b, R a b → ¬ R b a) :
    ∀ {L₁ L₂ : List α}, L₁.Nodup → L₂.Nodup → L₁.Pairwise R → L₂.Pairwise R →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _, _, _ => rfl
  | [], b :: _, _, _, _, _, hmem => by
    have hb : b ∈ ([] : List α) := (hmem b).mpr List.mem_cons_self
    simp at hb
  | a :: _, [], _, _, _, _, hmem => by
    have ha : a ∈ ([] : List α) := (hmem a).mp List.mem_cons_self
    simp at ha
  | a :: as, b :: bs, hnd1, hnd2, hpw1, hpw2, hmem => by
    have hab : a = b := by
      by_contra hne
      have ha_bs := (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
      have hb_as := (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
      exact hasymm a b ((List.pairwise_cons.mp hpw1).1 b hb_as)
        ((List.pairwise_cons.mp hpw2).1 a ha_bs)
    subst hab
    congr 1
    refine eq_of_pairwise_of_mem_iff hasymm (List.nodup_cons.mp hnd1).2
      (List.nodup_cons.mp hnd2).2 (List.pairwise_cons.mp hpw1).2
      (List.pairwise_cons.mp hpw2).2 fun x ↦ ?_
    exact ⟨fun hx ↦ (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
        (fun h ↦ (List.nodup_cons.mp hnd1).1 (h ▸ hx)),
      fun hx ↦ (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
        (fun h ↦ (List.nodup_cons.mp hnd2).1 (h ▸ hx))⟩

/-- Strict lexicographic order `List.Lex (· < ·)` on `List ℕ` is asymmetric. -/
theorem lex_nat_asymm {p q : List ℕ} (hpq : List.Lex (· < ·) p q) :
    ¬ List.Lex (· < ·) q p := by
  induction hpq with
  | nil => intro hqp; cases hqp
  | rel h =>
    intro hqp
    cases hqp with
    | rel h' => exact lt_asymm h h'
    | cons _ => exact lt_irrefl _ h
  | cons _ ih =>
    intro hqp
    cases hqp with
    | rel h' => exact lt_irrefl _ h'
    | cons h' => exact ih h'

private lemma bfsOrder_asymm (p q : List ℕ)
    (hpq : p.length < q.length ∨ (p.length = q.length ∧ List.Lex (· < ·) q p)) :
    ¬ (q.length < p.length ∨ (q.length = p.length ∧ List.Lex (· < ·) p q)) := by
  rintro (hlt | ⟨_, hlex⟩)
  · rcases hpq with h | ⟨h, _⟩ <;> omega
  · rcases hpq with h | ⟨_, hlex'⟩
    · omega
    · exact lex_nat_asymm hlex hlex'

private lemma lex_append_of_eq_length_lex {q₁ q₂ : List ℕ} (hlen : q₁.length = q₂.length)
    (hlex : List.Lex (· < ·) q₁ q₂) (a b : ℕ) : List.Lex (· < ·) (q₁ ++ [a]) (q₂ ++ [b]) := by
  induction hlex with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simp_all))

/-- Appending singletons with `a < b` to a common prefix preserves `List.Lex (· < ·)`. -/
theorem lex_append_singleton_of_lt (q : List ℕ) {a b : ℕ} (hab : a < b) :
    List.Lex (· < ·) (q ++ [a]) (q ++ [b]) := by
  induction q with
  | nil => exact List.Lex.rel hab
  | cons _ _ ih => exact List.Lex.cons ih

private lemma pathOf_pairwise_bfsOrder {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (hmono : Monotone fun j ↦ optIdx (parent j)) :
    ((List.finRange n).map fun j ↦ pathOf parent hlt (some j)).Pairwise
      fun p q ↦ p.length < q.length ∨ (p.length = q.length ∧ List.Lex (· < ·) q p) := by
  have hrel : ∀ k : ℕ, ∀ j₁ j₂ : Fin n, j₂.1 ≤ k → j₁ < j₂ →
      (pathOf parent hlt (some j₁)).length < (pathOf parent hlt (some j₂)).length ∨
        ((pathOf parent hlt (some j₁)).length = (pathOf parent hlt (some j₂)).length ∧
          List.Lex (· < ·) (pathOf parent hlt (some j₂)) (pathOf parent hlt (some j₁))) := by
    intro k
    induction k with
    | zero =>
      intro j₁ j₂ hj₂ hj
      have hj' : j₁.1 < j₂.1 := hj
      omega
    | succ k ih =>
      intro j₁ j₂ hj₂ hj
      have hopt : optIdx (parent j₁) ≤ optIdx (parent j₂) := hmono hj.le
      rw [pathOf_some, pathOf_some]
      cases hp₁ : parent j₁ with
      | none =>
        cases hp₂ : parent j₂ with
        | none =>
          rw [pathOf_none, List.nil_append, List.nil_append]
          exact Or.inr ⟨rfl, List.Lex.rel ((idxOf_childIndices_lt_iff parent none
            ((mem_childIndices_iff parent none j₂).mpr hp₂)
            ((mem_childIndices_iff parent none j₁).mpr hp₁)).mpr hj)⟩
        | some i₂ =>
          rw [pathOf_none, pathOf_some, List.nil_append]
          simp only [List.length_cons, List.length_nil, List.length_append]
          exact Or.inl (by omega)
      | some i₁ =>
        cases hp₂ : parent j₂ with
        | none => rw [hp₁, hp₂] at hopt; simp [optIdx] at hopt
        | some i₂ =>
          rw [hp₁, hp₂] at hopt
          simp only [optIdx] at hopt
          have hi₂_lt : i₂.1 < j₂.1 := hlt j₂ i₂ hp₂
          rcases Nat.eq_or_lt_of_le (by omega : i₁.1 ≤ i₂.1) with heq | hlt_i
          · have hi_eq : i₁ = i₂ := Fin.ext heq
            subst hi_eq
            exact Or.inr ⟨by simp, lex_append_singleton_of_lt _
              ((idxOf_childIndices_lt_iff parent (some i₁)
                ((mem_childIndices_iff parent (some i₁) j₂).mpr hp₂)
                ((mem_childIndices_iff parent (some i₁) j₁).mpr hp₁)).mpr hj)⟩
          · rcases ih i₁ i₂ (by omega) (Fin.mk_lt_mk.mpr hlt_i) with hlen_lt | ⟨hlen_eq, hlex⟩
            · refine Or.inl ?_
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            · refine Or.inr ⟨?_, lex_append_of_eq_length_lex hlen_eq.symm hlex _ _⟩
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_finRange] at ha hb
  exact hrel n ((List.finRange n)[a]) ((List.finRange n)[b]) (by simp; omega) (by simpa using hab)

private lemma bfsList_treeFromParent_eq {n : ℕ} (parent : Fin n → Option (Fin n))
    (hlt : ∀ j i, parent j = some i → i < j) (hmono : Monotone fun j ↦ optIdx (parent j)) :
    bfsList (treeFromParent parent hlt none) =
      (List.finRange n).map fun j ↦ pathOf parent hlt (some j) := by
  refine eq_of_pairwise_of_mem_iff bfsOrder_asymm
    (bfsList_nodup (treeFromParent parent hlt none))
    ((List.nodup_finRange n).map fun j₁ j₂ h ↦ ?_)
    (bfsList_pairwise_order (treeFromParent parent hlt none))
    (pathOf_pairwise_bfsOrder parent hlt hmono) fun r ↦ ?_
  · have hf := congrArg (followPath parent none) h
    rw [followPath_pathOf, followPath_pathOf] at hf
    exact Option.some.inj (Option.some.inj hf)
  · rw [mem_bfsList_treeFromParent_iff, List.mem_map]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, List.mem_finRange j, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩

/-- Parent pointer induced by a bounded down-count map `d : Fin n → ℕ` (`d j ≤ j.1`), returning
`none` if `d j = 0` and `some ⟨d j - 1, _⟩` if `0 < d j`. -/
def downParent {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1) (j : Fin n) :
    Option (Fin n) :=
  if _ : 0 < d j then some ⟨d j - 1, by have := hd_le j; have := j.2; omega⟩ else none

/-- Definitional unfolding of `downParent`. -/
theorem downParent_def {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1) (j : Fin n) :
    downParent d hd_le j =
      if _ : 0 < d j then some ⟨d j - 1, by have := hd_le j; have := j.2; omega⟩
      else none := by
  rw [downParent]

/-- `downParent d hd_le j = none` iff `d j = 0`. -/
@[simp]
theorem downParent_eq_none_iff {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1) (j : Fin n) :
    downParent d hd_le j = none ↔ d j = 0 := by
  dsimp only [downParent]
  split_ifs with h
  · exact iff_of_false (by simp) (by omega)
  · exact iff_of_true rfl (by omega)

/-- `downParent d hd_le j = some i` iff `0 < d j` and `i.1 = d j - 1`. -/
@[simp]
theorem downParent_eq_some_iff {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1) (j i : Fin n) :
    downParent d hd_le j = some i ↔ 0 < d j ∧ i.1 = d j - 1 := by
  dsimp only [downParent]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨h, hi.symm⟩, fun ⟨_, hi⟩ ↦ hi.symm⟩
  · exact iff_of_false (by simp) (fun ⟨hp, _⟩ ↦ h hp)

/-- Every non-root parent pointer under `downParent` strictly precedes the child index. -/
theorem downParent_lt {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1)
    (j i : Fin n) (h : downParent d hd_le j = some i) : i < j := by
  have hdj := hd_le j
  obtain ⟨hpos, hi⟩ := (downParent_eq_some_iff d hd_le j i).mp h
  exact Fin.mk_lt_mk.mpr (by omega)

private lemma optIdx_downParent {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1) (j : Fin n) :
    optIdx (downParent d hd_le j) = d j := by
  dsimp only [downParent]
  split_ifs <;> simp only [optIdx_none, optIdx_some] <;> omega

/-- Build a plane tree `PlaneTree n` from a monotone down-count function `d : Fin n → ℕ`
satisfying `d j ≤ j.1`, ordering siblings from left to right in decreasing index order. -/
def treeFromDownCount {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1)
    (hd_mono : Monotone d) : PlaneTree n :=
  ⟨treeFromParent (downParent d hd_le) (downParent_lt d hd_le) none, by
    have hmono : Monotone fun j ↦ optIdx (downParent d hd_le j) := fun j₁ j₂ hj ↦ by
      simp only [optIdx_downParent]
      exact hd_mono hj
    have hbfs := bfsList_treeFromParent_eq (downParent d hd_le) (downParent_lt d hd_le) hmono
    have hlen :=
      bfsList_length (treeFromParent (downParent d hd_le) (downParent_lt d hd_le) none)
    rw [hbfs, List.length_map, List.length_finRange] at hlen
    have hpos :=
      OrderedTree.one_le_nodeCount
        (treeFromParent (downParent d hd_le) (downParent_lt d hd_le) none)
    omega⟩

/-- Underlying ordered tree of `treeFromDownCount d hd_le hd_mono`. -/
theorem treeFromDownCount_val {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1)
    (hd_mono : Monotone d) :
    (treeFromDownCount d hd_le hd_mono).val =
      treeFromParent (downParent d hd_le) (downParent_lt d hd_le) none := by
  rw [treeFromDownCount]

private lemma bfsEquiv_treeFromDownCount_val {n : ℕ} (d : Fin n → ℕ) (hd_le : ∀ j, d j ≤ j.1)
    (hd_mono : Monotone d) (j : Fin n) :
    (bfsEquiv (treeFromDownCount d hd_le hd_mono) j).1 =
      pathOf (downParent d hd_le) (downParent_lt d hd_le) (some j) := by
  have hmono : Monotone fun k ↦ optIdx (downParent d hd_le k) := fun k₁ k₂ hk ↦ by
    simp only [optIdx_downParent]
    exact hd_mono hk
  have hbfs := bfsList_treeFromParent_eq (downParent d hd_le) (downParent_lt d hd_le) hmono
  rw [bfsEquiv_apply_val]
  change (bfsList (treeFromParent (downParent d hd_le) (downParent_lt d hd_le) none))[j.1]'_ = _
  simp only [hbfs, List.getElem_map, List.getElem_finRange]
  congr 2

/-- Parent path characterization for `treeFromDownCount` at root parents (`d j = 0`). -/
theorem bfsEquiv_treeFromDownCount_parentPath_eq_nil_iff {n : ℕ} (d : Fin n → ℕ)
    (hd_le : ∀ j, d j ≤ j.1) (hd_mono : Monotone d) (j : Fin n) :
    (parentPath (bfsEquiv (treeFromDownCount d hd_le hd_mono) j)).1 = [] ↔ d j = 0 := by
  rw [parentPath_val, bfsEquiv_treeFromDownCount_val, pathOf_some, List.dropLast_concat]
  cases hpar : downParent d hd_le j with
  | none =>
    rw [pathOf_none]
    exact iff_of_true rfl ((downParent_eq_none_iff d hd_le j).mp hpar)
  | some p =>
    rw [pathOf_some]
    have hne : pathOf (downParent d hd_le) (downParent_lt d hd_le) (downParent d hd_le p) ++
        [(childIndices (downParent d hd_le) (downParent d hd_le p)).idxOf p] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    obtain ⟨hpos, _⟩ := (downParent_eq_some_iff d hd_le j p).mp hpar
    exact iff_of_false hne (by omega)

/-- Parent path characterization for `treeFromDownCount` at non-root parents. -/
theorem bfsEquiv_treeFromDownCount_parentPath_eq_some_iff {n : ℕ} (d : Fin n → ℕ)
    (hd_le : ∀ j, d j ≤ j.1) (hd_mono : Monotone d) (i j : Fin n) :
    (parentPath (bfsEquiv (treeFromDownCount d hd_le hd_mono) j)).1 =
        (bfsEquiv (treeFromDownCount d hd_le hd_mono) i).1 ↔
      0 < d j ∧ i.1 = d j - 1 := by
  rw [parentPath_val, bfsEquiv_treeFromDownCount_val, bfsEquiv_treeFromDownCount_val,
    pathOf_some, List.dropLast_concat]
  constructor
  · intro heq
    have hf := congrArg (followPath (downParent d hd_le) none) heq
    rw [followPath_pathOf, followPath_pathOf, Option.some.injEq] at hf
    exact (downParent_eq_some_iff d hd_le j i).mp hf
  · intro hspec
    rw [(downParent_eq_some_iff d hd_le j i).mpr hspec]

/-- Decreasing-index sibling order in `treeFromDownCount d hd_le hd_mono`. -/
theorem bfsEquiv_treeFromDownCount_sibling_lt_iff {n : ℕ} (d : Fin n → ℕ)
    (hd_le : ∀ j, d j ≤ j.1) (hd_mono : Monotone d) {j₁ j₂ : Fin n}
    (hpar : (parentPath (bfsEquiv (treeFromDownCount d hd_le hd_mono) j₁)).1 =
      (parentPath (bfsEquiv (treeFromDownCount d hd_le hd_mono) j₂)).1) :
    (bfsEquiv (treeFromDownCount d hd_le hd_mono) j₁).1.getLast
        (bfsEquiv (treeFromDownCount d hd_le hd_mono) j₁).2.1 <
      (bfsEquiv (treeFromDownCount d hd_le hd_mono) j₂).1.getLast
        (bfsEquiv (treeFromDownCount d hd_le hd_mono) j₂).2.1 ↔ j₂ < j₁ := by
  have h1 := bfsEquiv_treeFromDownCount_val d hd_le hd_mono j₁
  have h2 := bfsEquiv_treeFromDownCount_val d hd_le hd_mono j₂
  rw [parentPath_val, parentPath_val, h1, h2, pathOf_some, pathOf_some,
    List.dropLast_concat, List.dropLast_concat] at hpar
  have hf := congrArg (followPath (downParent d hd_le) none) hpar
  rw [followPath_pathOf, followPath_pathOf, Option.some.injEq] at hf
  have hgl : ∀ j : Fin n,
      (bfsEquiv (treeFromDownCount d hd_le hd_mono) j).1.getLast
        (bfsEquiv (treeFromDownCount d hd_le hd_mono) j).2.1 =
      (childIndices (downParent d hd_le) (downParent d hd_le j)).idxOf j := fun j ↦ by
    simp only [bfsEquiv_treeFromDownCount_val]
    rw [List.getLast_congr _ _ (pathOf_some _ _ _)]
    exact List.getLast_concat
  rw [hgl j₁, hgl j₂, hf]
  exact idxOf_childIndices_lt_iff (downParent d hd_le) (downParent d hd_le j₂)
    ((mem_childIndices_iff _ _ j₁).mpr hf) ((mem_childIndices_iff _ _ j₂).mpr rfl)

/-- The map $\Lambda_{\mathrm{poset}} : \mathcal{P}_n \to \mathcal{T}_n$ (`constr:posettolac`),
sending a canonical unit interval poset `P` to the plane tree built from `P.downCount`. -/
noncomputable def posettolac (n : ℕ) (P : UnitIntervalPoset n) : PlaneTree n :=
  treeFromDownCount P.downCount P.downCount_le_val P.monotone_downCount

/-- Definitional unfolding of `posettolac`. -/
theorem posettolac_def (n : ℕ) (P : UnitIntervalPoset n) :
    posettolac n P = treeFromDownCount P.downCount P.downCount_le_val P.monotone_downCount := by
  rw [posettolac]

/-- Specification of parent pointers and decreasing-index sibling order in `posettolac n P`. -/
theorem posettolac_parent_spec {n : ℕ} (P : UnitIntervalPoset n) :
    (∀ j : Fin n,
      (parentPath (bfsEquiv (posettolac n P) j)).1 = [] ↔
        ∀ i : Fin n, ¬ (P.rel i j ∧ i ≠ j)) ∧
    (∀ i j : Fin n,
      (parentPath (bfsEquiv (posettolac n P) j)).1 =
          (bfsEquiv (posettolac n P) i).1 ↔
        (P.rel i j ∧ i ≠ j) ∧ ∀ k : Fin n, P.rel k j ∧ k ≠ j → k ≤ i) ∧
    (∀ j₁ j₂ : Fin n,
      (parentPath (bfsEquiv (posettolac n P) j₁)).1 =
          (parentPath (bfsEquiv (posettolac n P) j₂)).1 →
        ((bfsEquiv (posettolac n P) j₁).1.getLast
            (bfsEquiv (posettolac n P) j₁).2.1 <
          (bfsEquiv (posettolac n P) j₂).1.getLast
            (bfsEquiv (posettolac n P) j₂).2.1 ↔ j₂ < j₁)) := by
  rw [posettolac_def]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun j₁ j₂ hpar ↦
    bfsEquiv_treeFromDownCount_sibling_lt_iff P.downCount P.downCount_le_val P.monotone_downCount
      hpar⟩
  · rw [bfsEquiv_treeFromDownCount_parentPath_eq_nil_iff]
    refine ⟨fun h0 i hi ↦ by rw [P.lt_iff_lt_downCount, h0] at hi; omega, fun hnone ↦ ?_⟩
    by_contra hnz
    have hpos : 0 < P.downCount j := Nat.pos_of_ne_zero hnz
    exact hnone ⟨0, Nat.zero_lt_of_lt j.2⟩ (P.lt_iff_lt_downCount.mpr hpos)
  · rw [bfsEquiv_treeFromDownCount_parentPath_eq_some_iff]
    simp only [P.lt_iff_lt_downCount]
    constructor
    · rintro ⟨hpos, hi⟩
      refine ⟨by omega, fun k hk ↦ ?_⟩
      change k.1 ≤ i.1
      omega
    · rintro ⟨hi, hmax⟩
      refine ⟨by omega, ?_⟩
      by_contra hne
      have hle := P.downCount_le_val j
      have hj := j.2
      let k : Fin n := ⟨P.downCount j - 1, by omega⟩
      have hk : k ≤ i := hmax k (by change P.downCount j - 1 < P.downCount j; omega)
      change P.downCount j - 1 ≤ i.1 at hk
      omega

end

end Papers.arxiv_2212_13040
