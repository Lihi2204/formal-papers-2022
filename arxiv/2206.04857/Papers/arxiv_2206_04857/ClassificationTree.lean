module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Alston, Hamidreza Validi, Illya V.
   Hicks, "Mixed integer linear optimization formulations for learning optimal binary
   classification trees", arXiv:2206.04857 (v2), https://arxiv.org/abs/2206.04857. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.DecisionTree.QueryDecisionTree
public import Papers.arxiv_2206_04857.Tree

/-!
# Binary Classification Trees and $1$-Indexed Node Decoding

This module defines the algebraic inductive carrier `BinaryClassificationTree F K` for pruned
binary classification trees over feature set `F` and class set `K`, its evaluation and routing
semantics, $1$-indexed subtree decoding (`subtreeAt?`) on $G_h$, and a semantics-preserving
embedding into `BinaryDecisionTree.QueryDecisionTree` from `PaperLib`.

## Main declarations

- `Papers.arxiv_2206_04857.BinaryClassificationTree`: inductive binary classification tree with
  internal feature splits and pruned prediction leaves.
- `Papers.arxiv_2206_04857.BinaryClassificationTree.depth`,
  `Papers.arxiv_2206_04857.BinaryClassificationTree.branchCount`,
  `Papers.arxiv_2206_04857.BinaryClassificationTree.eval`,
  `Papers.arxiv_2206_04857.BinaryClassificationTree.routedVertex`:
  tree depth, branching count, evaluation map, and $1$-indexed terminal classification vertex.
- `Papers.arxiv_2206_04857.BinaryClassificationTree.subtreeAt?`,
  `Papers.arxiv_2206_04857.BinaryClassificationTree.oneDepth`:
  $1$-indexed node decoding onto active subtrees vs. pruned vertices (`none`).
- `Papers.arxiv_2206_04857.BinaryClassificationTree.toQueryDecisionTree`,
  `Papers.arxiv_2206_04857.BinaryClassificationTree.eval_toQueryDecisionTree`:
  canonical semantics-preserving embedding into `BinaryDecisionTree.QueryDecisionTree`.

## Source correspondence

- `main.tex:227-260`, `main.tex:627-632`, `main.tex:1839-1882` (`arXiv:2206.04857v2`):
  binary classification trees of depth at most $h$ with single-feature splits, class-labeled
  prediction vertices, pruned descendants, and feature-guided root-to-leaf classification paths.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_04857

/-- Inductive binary classification tree over features `F` and discrete classes `K`. -/
inductive BinaryClassificationTree (F K : Type*) where
  /-- Prediction leaf assigning class `label : K`. -/
  | leaf (label : K) : BinaryClassificationTree F K
  /-- Internal branching vertex splitting on `feature : F` (`false` left, `true` right). -/
  | branch (feature : F) (left right : BinaryClassificationTree F K) :
      BinaryClassificationTree F K

namespace BinaryClassificationTree

section BasicOperations

variable {F K : Type*}

/-- Maximum depth of a `BinaryClassificationTree` (`0` for a single prediction leaf). -/
def depth : BinaryClassificationTree F K → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

@[simp]
lemma depth_leaf (k : K) : (leaf k : BinaryClassificationTree F K).depth = 0 := by rfl

@[simp]
lemma depth_branch (f : F) (l r : BinaryClassificationTree F K) :
    (branch f l r).depth = 1 + max l.depth r.depth := by rfl

/-- Total number of branching vertices in a `BinaryClassificationTree`. -/
def branchCount : BinaryClassificationTree F K → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + l.branchCount + r.branchCount

@[simp]
lemma branchCount_leaf (k : K) : (leaf k : BinaryClassificationTree F K).branchCount = 0 := by rfl

@[simp]
lemma branchCount_branch (f : F) (l r : BinaryClassificationTree F K) :
    (branch f l r).branchCount = 1 + l.branchCount + r.branchCount := by rfl

/-- Evaluate a `BinaryClassificationTree` on a binary feature vector `x : F → Bool`
(`false` branches left, `true` branches right). -/
def eval (x : F → Bool) : BinaryClassificationTree F K → K
  | .leaf k => k
  | .branch f l r => if x f = false then l.eval x else r.eval x

@[simp]
lemma eval_leaf (x : F → Bool) (k : K) : (leaf k : BinaryClassificationTree F K).eval x = k := by
  rfl

@[simp]
lemma eval_branch (x : F → Bool) (f : F) (l r : BinaryClassificationTree F K) :
    (branch f l r).eval x = if x f = false then l.eval x else r.eval x := by rfl

/-- Terminal $1$-indexed vertex reached by `x` starting from $1$-indexed node `v`. -/
def routedVertexFrom (v : ℕ) (x : F → Bool) : BinaryClassificationTree F K → ℕ
  | .leaf _ => v
  | .branch f l r =>
    if x f = false then l.routedVertexFrom (leftChild v) x
    else r.routedVertexFrom (rightChild v) x

@[simp]
lemma routedVertexFrom_leaf (v : ℕ) (x : F → Bool) (k : K) :
    (leaf k : BinaryClassificationTree F K).routedVertexFrom v x = v := by rfl

@[simp]
lemma routedVertexFrom_branch (v : ℕ) (x : F → Bool) (f : F) (l r : BinaryClassificationTree F K) :
    (branch f l r).routedVertexFrom v x =
      if x f = false then l.routedVertexFrom (leftChild v) x
      else r.routedVertexFrom (rightChild v) x := by rfl

/-- Terminal $1$-indexed classification vertex reached from the root `1` on feature vector `x`. -/
def routedVertex (T : BinaryClassificationTree F K) (x : F → Bool) : ℕ :=
  T.routedVertexFrom 1 x

lemma routedVertex_def (T : BinaryClassificationTree F K) (x : F → Bool) :
    T.routedVertex x = T.routedVertexFrom 1 x := by rfl

/-- Depth of $1$-indexed heap vertex `v` (`0` at `v ≤ 1`, `1 + oneDepth (v / 2)` for `1 < v`). -/
def oneDepth (v : ℕ) : ℕ :=
  if v ≤ 1 then 0 else 1 + oneDepth (v / 2)
termination_by v

@[simp]
lemma oneDepth_zero : oneDepth 0 = 0 := by
  rw [oneDepth]
  simp

@[simp]
lemma oneDepth_one : oneDepth 1 = 0 := by
  rw [oneDepth]
  simp

lemma oneDepth_of_one_lt {v : ℕ} (hv : 1 < v) : oneDepth v = 1 + oneDepth (v / 2) := by
  conv_lhs => rw [oneDepth]
  have hnot : ¬ v ≤ 1 := by omega
  simp [hnot]

lemma oneDepth_leftChild {v : ℕ} (hv : 1 ≤ v) : oneDepth (leftChild v) = oneDepth v + 1 := by
  rw [leftChild_apply, oneDepth_of_one_lt (by omega), show (2 * v) / 2 = v by omega]
  omega

lemma oneDepth_rightChild {v : ℕ} (hv : 1 ≤ v) : oneDepth (rightChild v) = oneDepth v + 1 := by
  rw [rightChild_apply, oneDepth_of_one_lt (by omega), show (2 * v + 1) / 2 = v by omega]
  omega

lemma two_pow_oneDepth_le {v : ℕ} (hv : 1 ≤ v) :
    2 ^ oneDepth v ≤ v ∧ v < 2 ^ (oneDepth v + 1) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases eq_or_lt_of_le hv with rfl | hv1
    · simp
    · rw [oneDepth_of_one_lt hv1]
      have hsub := ih (v / 2) (by omega) (by omega)
      have h1 : 2 ^ (1 + oneDepth (v / 2)) = 2 * 2 ^ oneDepth (v / 2) := by
        rw [pow_add, pow_one]
      have h2 : 2 ^ (1 + oneDepth (v / 2) + 1) = 2 * 2 ^ (oneDepth (v / 2) + 1) := by
        rw [pow_succ', add_comm 1 (oneDepth (v / 2))]
      omega

lemma oneDepth_le_iff_lt_two_pow {h v : ℕ} (hv : 1 ≤ v) :
    oneDepth v ≤ h ↔ v < 2 ^ (h + 1) := by
  have hb := two_pow_oneDepth_le hv
  constructor
  · intro hle
    exact lt_of_lt_of_le hb.2 (Nat.pow_le_pow_right (by omega) (by omega))
  · intro hlt
    by_contra hgt
    have hge : h + 1 ≤ oneDepth v := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega

lemma mem_vertexSet_iff_oneDepth {h v : ℕ} :
    v ∈ vertexSet h ↔ 1 ≤ v ∧ oneDepth v ≤ h := by
  rw [mem_vertexSet]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (oneDepth_le_iff_lt_two_pow h1).mpr h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, (oneDepth_le_iff_lt_two_pow h1).mp h2⟩⟩

lemma mem_leafSet_iff_oneDepth {h v : ℕ} :
    v ∈ leafSet h ↔ 1 ≤ v ∧ oneDepth v = h := by
  rw [mem_leafSet]
  constructor
  · intro ⟨h1, h2⟩
    have hv1 : 1 ≤ v := lt_of_lt_of_le (Nat.one_le_two_pow) h1 |>.le |> fun _ ↦
      le_trans Nat.one_le_two_pow h1
    have hb := two_pow_oneDepth_le hv1
    refine ⟨hv1, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : oneDepth v + 1 ≤ h := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
      omega
    · have hle : h + 1 ≤ oneDepth v := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
      omega
  · rintro ⟨hv1, rfl⟩
    exact two_pow_oneDepth_le hv1

/-- Decode $1$-indexed vertex `v` into the sub-classification-tree rooted at `v`, or `none` if
`v = 0` or `v` is pruned beneath a prediction leaf. -/
def subtreeAt? (T : BinaryClassificationTree F K) (v : ℕ) :
    Option (BinaryClassificationTree F K) :=
  if v = 0 then none
  else if v = 1 then some T
  else match T.subtreeAt? (v / 2) with
    | some (.branch _ l r) => if v % 2 = 0 then some l else some r
    | _ => none
termination_by v

@[simp]
lemma subtreeAt?_zero (T : BinaryClassificationTree F K) : T.subtreeAt? 0 = none := by
  rw [subtreeAt?]
  simp

@[simp]
lemma subtreeAt?_one (T : BinaryClassificationTree F K) : T.subtreeAt? 1 = some T := by
  rw [subtreeAt?]
  simp

lemma subtreeAt?_of_one_lt (T : BinaryClassificationTree F K) {v : ℕ} (hv : 1 < v) :
    T.subtreeAt? v = match T.subtreeAt? (v / 2) with
      | some (.branch _ l r) => if v % 2 = 0 then some l else some r
      | _ => none := by
  conv_lhs => rw [subtreeAt?]
  have hv0 : v ≠ 0 := by omega
  have hv1 : v ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hv0 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hv1 h).elim)]
  cases T.subtreeAt? (v / 2) with
  | none => rfl
  | some S => cases S <;> rfl

lemma subtreeAt?_leftChild (T : BinaryClassificationTree F K) {v : ℕ} (hv : 1 ≤ v) :
    T.subtreeAt? (leftChild v) = match T.subtreeAt? v with
      | some (.branch _ l _) => some l
      | _ => none := by
  rw [leftChild_apply, subtreeAt?_of_one_lt T (by omega), show (2 * v) / 2 = v by omega,
    show (2 * v) % 2 = 0 by omega]
  cases T.subtreeAt? v with
  | none => rfl
  | some S => cases S <;> simp

lemma subtreeAt?_rightChild (T : BinaryClassificationTree F K) {v : ℕ} (hv : 1 ≤ v) :
    T.subtreeAt? (rightChild v) = match T.subtreeAt? v with
      | some (.branch _ _ r) => some r
      | _ => none := by
  rw [rightChild_apply, subtreeAt?_of_one_lt T (by omega), show (2 * v + 1) / 2 = v by omega,
    show (2 * v + 1) % 2 = 1 by omega]
  cases T.subtreeAt? v with
  | none => rfl
  | some S => cases S <;> simp

lemma subtreeAt?_some_of_mem_path {T : BinaryClassificationTree F K} {u v : ℕ}
    (huv : u ∈ pathToRoot v) (hv : (T.subtreeAt? v).isSome) :
    ∃ S, T.subtreeAt? u = some S ∧ (u ≠ v → ∃ f l r, S = .branch f l r) := by
  induction v using Nat.strong_induction_on generalizing u with
  | _ v ih =>
    rcases le_or_gt v 1 with hv1 | hv1
    · have hvCases : v = 0 ∨ v = 1 := by omega
      rcases hvCases with rfl | rfl
      · simp at hv
      · rw [pathToRoot_one, Finset.mem_singleton] at huv
        subst huv
        exact ⟨T, subtreeAt?_one T, fun hne ↦ (hne rfl).elim⟩
    · rw [pathToRoot_of_one_lt hv1, Finset.mem_insert] at huv
      rcases huv with rfl | hsub
      · cases hS : T.subtreeAt? u with
        | none => simp [hS] at hv
        | some S => exact ⟨S, rfl, fun hne ↦ (hne rfl).elim⟩
      · have hprev : ∃ f l r, T.subtreeAt? (v / 2) = some (.branch f l r) := by
          rw [subtreeAt?_of_one_lt T hv1] at hv
          cases hp : T.subtreeAt? (v / 2) with
          | none => simp [hp] at hv
          | some P =>
            cases P with
            | leaf _ => simp [hp] at hv
            | branch f l r => exact ⟨f, l, r, rfl⟩
        rcases hprev with ⟨f, l, r, hp⟩
        have ihres := ih (v / 2) (by omega) hsub (by simp [hp])
        rcases ihres with ⟨S, hSu, hB⟩
        refine ⟨S, hSu, fun _ ↦ ?_⟩
        rcases eq_or_ne u (v / 2) with rfl | hne
        · rw [hSu] at hp
          exact ⟨f, l, r, Option.some.inj hp⟩
        · exact hB hne

lemma oneDepth_add_depth_le {T : BinaryClassificationTree F K} {v : ℕ}
    {S : BinaryClassificationTree F K} (hv : 1 ≤ v) (hS : T.subtreeAt? v = some S) :
    oneDepth v + S.depth ≤ T.depth := by
  induction v using Nat.strong_induction_on generalizing S with
  | _ v ih =>
    rcases eq_or_lt_of_le hv with rfl | hv1
    · rw [subtreeAt?_one] at hS
      rw [oneDepth_one, zero_add, Option.some.inj hS]
    · rw [subtreeAt?_of_one_lt T hv1] at hS
      cases hp : T.subtreeAt? (v / 2) with
      | none => simp [hp] at hS
      | some P =>
        cases P with
        | leaf _ => simp [hp] at hS
        | branch f l r =>
          have ihp := ih (v / 2) (by omega) (by omega) hp
          rw [oneDepth_of_one_lt hv1]
          simp only [hp] at hS
          split_ifs at hS
          · have hl : l = S := Option.some.inj hS
            subst hl
            simp only [depth_branch] at ihp
            omega
          · have hr : r = S := Option.some.inj hS
            subst hr
            simp only [depth_branch] at ihp
            omega

lemma subtreeAt?_not_branch_of_leafSet {T : BinaryClassificationTree F K} {h : ℕ}
    (hT : T.depth ≤ h) {v : ℕ} (hv : v ∈ leafSet h) {f : F} {l r : BinaryClassificationTree F K} :
    T.subtreeAt? v ≠ some (.branch f l r) := by
  intro hEq
  obtain ⟨hv1, hd⟩ := mem_leafSet_iff_oneDepth.mp hv
  have hle := oneDepth_add_depth_le hv1 hEq
  simp only [depth_branch] at hle
  omega

lemma exists_unique_leaf_on_path_of_none {T : BinaryClassificationTree F K} {v : ℕ} (hv : 1 ≤ v)
    (hnone : T.subtreeAt? v = none) :
    ∃! u, u ∈ pathToRoot v ∧ ∃ k, T.subtreeAt? u = some (.leaf k) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases eq_or_lt_of_le hv with rfl | hv1
    · simp at hnone
    · rw [subtreeAt?_of_one_lt T hv1] at hnone
      cases hp : T.subtreeAt? (v / 2) with
      | none =>
        obtain ⟨u, ⟨huP, hk⟩, huniq⟩ := ih (v / 2) (by omega) (by omega) hp
        refine ⟨u, ⟨?_, hk⟩, ?_⟩
        · rw [pathToRoot_of_one_lt hv1]
          exact Finset.mem_insert_of_mem huP
        · intro u' ⟨hu'P, hk'⟩
          rw [pathToRoot_of_one_lt hv1, Finset.mem_insert] at hu'P
          rcases hu'P with rfl | hu'sub
          · obtain ⟨k', hk'eq⟩ := hk'
            rw [subtreeAt?_of_one_lt T hv1] at hk'eq
            simp [hp] at hk'eq
          · exact huniq u' ⟨hu'sub, hk'⟩
      | some P =>
        cases P with
        | branch f l r =>
          by_cases hmod : v % 2 = 0 <;> simp [hp, hmod] at hnone
        | leaf k =>
          refine ⟨v / 2, ⟨?_, k, hp⟩, ?_⟩
          · rw [pathToRoot_of_one_lt hv1]
            exact Finset.mem_insert_of_mem (self_mem_pathToRoot (by omega))
          · intro u' ⟨hu'P, k', hk'⟩
            rw [pathToRoot_of_one_lt hv1, Finset.mem_insert] at hu'P
            rcases hu'P with rfl | hu'sub
            · rw [subtreeAt?_of_one_lt T hv1] at hk'
              simp [hp] at hk'
            · by_contra hne
              obtain ⟨_, hS, hB⟩ := subtreeAt?_some_of_mem_path hu'sub (by rw [hp]; rfl)
              have hne' : u' ≠ v / 2 := hne
              obtain ⟨f, l, r, hEq⟩ := hB hne'
              rw [hk'] at hS
              have hleaf := Option.some.inj hS
              rw [← hleaf] at hEq
              cases hEq

lemma routedVertexFrom_eq_and_eval {S : BinaryClassificationTree F K}
    (T : BinaryClassificationTree F K) {v : ℕ} (hv : 1 ≤ v)
    (hS : T.subtreeAt? v = some S) (x : F → Bool) :
    oneDepth (S.routedVertexFrom v x) ≤ oneDepth v + S.depth ∧
      (∃ u ∈ pathToRoot (S.routedVertexFrom v x), T.subtreeAt? u = some (.leaf (S.eval x))) ∧
      S.routedVertexFrom v x ≥ v ∧
      v ∈ pathToRoot (S.routedVertexFrom v x) ∧
      T.subtreeAt? (S.routedVertexFrom v x) = some (.leaf (S.eval x)) := by
  induction S generalizing v with
  | leaf k =>
    simp only [routedVertexFrom_leaf, depth_leaf, add_zero, eval_leaf, le_refl, true_and]
    exact ⟨⟨v, self_mem_pathToRoot hv, hS⟩, self_mem_pathToRoot hv, hS⟩
  | branch f l r ihl ihr =>
    simp only [routedVertexFrom_branch, eval_branch]
    split_ifs with hxf
    · have hL : T.subtreeAt? (leftChild v) = some l := by
        rw [subtreeAt?_leftChild T hv, hS]
      obtain ⟨hd, hpath, hge, hvP, hleaf⟩ := ihl (by rw [leftChild_apply]; omega) hL
      have hLv : v ∈ pathToRoot (leftChild v) := by
        rw [pathToRoot_leftChild hv]
        exact Finset.mem_insert_of_mem (self_mem_pathToRoot hv)
      refine ⟨?_, ?_, ?_, pathToRoot_trans hLv hvP, hleaf⟩
      · rw [oneDepth_leftChild hv] at hd
        rw [depth_branch]
        omega
      · exact hpath
      · have hle : v ≤ leftChild v := by rw [leftChild_apply]; omega
        omega
    · have hR : T.subtreeAt? (rightChild v) = some r := by
        rw [subtreeAt?_rightChild T hv, hS]
      obtain ⟨hd, hpath, hge, hvP, hleaf⟩ := ihr (by rw [rightChild_apply]; omega) hR
      have hRv : v ∈ pathToRoot (rightChild v) := by
        rw [pathToRoot_rightChild hv]
        exact Finset.mem_insert_of_mem (self_mem_pathToRoot hv)
      refine ⟨?_, ?_, ?_, pathToRoot_trans hRv hvP, hleaf⟩
      · rw [oneDepth_rightChild hv] at hd
        rw [depth_branch]
        omega
      · exact hpath
      · have hle : v ≤ rightChild v := by rw [rightChild_apply]; omega
        omega

lemma routedVertex_mem_vertexSet {T : BinaryClassificationTree F K} {h : ℕ}
    (hT : T.depth ≤ h) (x : F → Bool) :
    T.routedVertex x ∈ vertexSet h := by
  rw [routedVertex_def]
  suffices hgen : ∀ (S : BinaryClassificationTree F K) (v : ℕ), 1 ≤ v →
      oneDepth v + S.depth ≤ h → S.routedVertexFrom v x ∈ vertexSet h by
    exact hgen T 1 (by decide) (by simpa using hT)
  intro S v hv hd
  induction S generalizing v with
  | leaf k =>
    rw [routedVertexFrom_leaf, mem_vertexSet_iff_oneDepth]
    exact ⟨hv, by simpa using hd⟩
  | branch f l r ihl ihr =>
    rw [routedVertexFrom_branch]
    split_ifs
    · exact ihl (leftChild v) (by rw [leftChild_apply]; omega)
        (by rw [oneDepth_leftChild hv]; simp only [depth_branch] at hd; omega)
    · exact ihr (rightChild v) (by rw [rightChild_apply]; omega)
        (by rw [oneDepth_rightChild hv]; simp only [depth_branch] at hd; omega)

lemma subtreeAt?_routedVertex (T : BinaryClassificationTree F K) (x : F → Bool) :
    T.subtreeAt? (T.routedVertex x) = some (.leaf (T.eval x)) := by
  rw [routedVertex_def]
  exact (routedVertexFrom_eq_and_eval T (by decide) (subtreeAt?_one T) x).2.2.2.2

lemma routedVertex_branching {T : BinaryClassificationTree F K} (x : F → Bool) {c : ℕ}
    (hc : c ∈ nonRootPath (T.routedVertex x)) :
    1 ≤ parent c ∧
      ∃ f l r, T.subtreeAt? (parent c) = some (.branch f l r) ∧
        ((c = leftChild (parent c) ∧ x f = false) ∨
          (c = rightChild (parent c) ∧ x f = true)) := by
  rw [routedVertex_def] at hc
  suffices hgen : ∀ (S : BinaryClassificationTree F K) (v : ℕ), 1 ≤ v →
      T.subtreeAt? v = some S →
      c ∈ pathToRoot (S.routedVertexFrom v x) → c ∉ pathToRoot v →
      1 ≤ parent c ∧
        ∃ f l r, T.subtreeAt? (parent c) = some (.branch f l r) ∧
          ((c = leftChild (parent c) ∧ x f = false) ∨
            (c = rightChild (parent c) ∧ x f = true)) by
    rw [mem_nonRootPath] at hc
    refine hgen T 1 (by decide) (subtreeAt?_one T) hc.1 ?_
    simpa [pathToRoot_one] using hc.2
  intro S v hv hS hPath hNotP
  induction S generalizing v with
  | leaf k =>
    rw [routedVertexFrom_leaf] at hPath
    exact (hNotP hPath).elim
  | branch f l r ihl ihr =>
    rw [routedVertexFrom_branch] at hPath
    split_ifs at hPath with hxf
    · have hL : T.subtreeAt? (leftChild v) = some l := by
        rw [subtreeAt?_leftChild T hv, hS]
      by_cases hcL : c ∈ pathToRoot (leftChild v)
      · rw [pathToRoot_leftChild hv, Finset.mem_insert] at hcL
        rcases hcL with rfl | hcV
        · rw [parent_leftChild]
          exact ⟨hv, f, l, r, hS, Or.inl ⟨rfl, hxf⟩⟩
        · exact (hNotP hcV).elim
      · exact ihl (leftChild v) (by rw [leftChild_apply]; omega) hL hPath hcL
    · have hR : T.subtreeAt? (rightChild v) = some r := by
        rw [subtreeAt?_rightChild T hv, hS]
      by_cases hcR : c ∈ pathToRoot (rightChild v)
      · rw [pathToRoot_rightChild hv, Finset.mem_insert] at hcR
        rcases hcR with rfl | hcV
        · rw [parent_rightChild]
          have hxt : x f = true := Bool.eq_true_of_not_eq_false hxf
          exact ⟨hv, f, l, r, hS, Or.inr ⟨rfl, hxt⟩⟩
        · exact (hNotP hcV).elim
      · exact ihr (rightChild v) (by rw [rightChild_apply]; omega) hR hPath hcR

private def leafClassAtAux (T : BinaryClassificationTree F K) (fallback : K) (v : ℕ) : K :=
  if v = 0 then fallback
  else match T.subtreeAt? v with
    | some (.leaf k) => k
    | _ => if v ≤ 1 then fallback else leafClassAtAux T fallback (v / 2)
termination_by v

/-- Canonical embedding of a `BinaryClassificationTree` of depth `≤ D` into a complete depth-`D`
`BinaryDecisionTree.QueryDecisionTree`, preserving evaluation on all inputs `x : F → Bool`. -/
def toQueryDecisionTree (T : BinaryClassificationTree F K) (D : ℕ) (_hD : T.depth ≤ D) :
    BinaryDecisionTree.QueryDecisionTree (F → Bool) K where
  depth := D
  branchLeft t x :=
    match T.subtreeAt? (t + 1) with
    | some (.branch f _ _) => !(x f)
    | _ => true
  leafLabel ℓ := leafClassAtAux T (T.eval (fun _ ↦ false)) (ℓ + 1)

private lemma leafClassAtAux_eq_of_descendant (T : BinaryClassificationTree F K) (fallback : K)
    {u w : ℕ} (hu : 1 ≤ u) (huP : u ∈ pathToRoot w)
    (hk : ∃ k, T.subtreeAt? u = some (.leaf k)) :
    ∀ k, T.subtreeAt? u = some (.leaf k) → leafClassAtAux T fallback w = k := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro k hku
    rcases le_or_gt w 1 with hw1 | hw1
    · have hwCases : w = 0 ∨ w = 1 := by omega
      rcases hwCases with rfl | rfl
      · simp at huP
      · rw [pathToRoot_one, Finset.mem_singleton] at huP
        subst huP
        rw [leafClassAtAux]
        simp [hku]
    · rw [pathToRoot_of_one_lt hw1, Finset.mem_insert] at huP
      rcases huP with rfl | hsub
      · rw [leafClassAtAux]
        have hu0 : u ≠ 0 := by omega
        simp [hu0, hku]
      · have huw : u ∈ pathToRoot w := by
          rw [pathToRoot_of_one_lt hw1]
          exact Finset.mem_insert_of_mem hsub
        have hnone : T.subtreeAt? w = none := by
          by_contra hsome
          have hs : (T.subtreeAt? w).isSome := by
            cases hW : T.subtreeAt? w with
            | none => exact (hsome hW).elim
            | some _ => rfl
          obtain ⟨S, hSu, hB⟩ := subtreeAt?_some_of_mem_path huw hs
          have hne : u ≠ w := by
            have := (mem_pathToRoot_le hsub).2
            omega
          obtain ⟨f, l, r, hEq⟩ := hB hne
          rw [hSu] at hku
          have hleaf := Option.some.inj hku
          rw [hleaf] at hEq
          cases hEq
        conv_lhs => rw [leafClassAtAux]
        have hw0 : w ≠ 0 := by omega
        have hnle : ¬ w ≤ 1 := by omega
        simp only [hw0, ↓reduceIte, hnone, hnle]
        exact ih (w / 2) (by omega) hsub k hku

@[simp]
lemma toQueryDecisionTree_depth (T : BinaryClassificationTree F K) (D : ℕ) (hD : T.depth ≤ D) :
    (T.toQueryDecisionTree D hD).depth = D := by rfl

private lemma mem_pathToRoot_routeFrom_add_one {X Y : Type*}
    (Q : BinaryDecisionTree.QueryDecisionTree X Y) (x : X) :
    ∀ (k t : ℕ), t + 1 ∈ pathToRoot (Q.routeFrom k t x + 1)
  | 0, t => by
    rw [BinaryDecisionTree.QueryDecisionTree.routeFrom_zero]
    exact self_mem_pathToRoot (by omega)
  | k + 1, t => by
    rw [BinaryDecisionTree.QueryDecisionTree.routeFrom_succ]
    set t' := BinaryDecisionTree.routeStepBool (Q.branchLeft t x) t
    have hih := mem_pathToRoot_routeFrom_add_one Q x k t'
    have hstep : t + 1 ∈ pathToRoot (t' + 1) := by
      rcases BinaryDecisionTree.routeStepBool_cases (Q.branchLeft t x) t with ht' | ht'
      · have hEq : t' + 1 = leftChild (t + 1) := by
          dsimp only [t']
          rw [ht', BinaryDecisionTree.leftChild_apply, leftChild_apply]
          omega
        rw [hEq, pathToRoot_leftChild (by omega)]
        exact Finset.mem_insert_of_mem (self_mem_pathToRoot (by omega))
      · have hEq : t' + 1 = rightChild (t + 1) := by
          dsimp only [t']
          rw [ht', BinaryDecisionTree.rightChild_apply, rightChild_apply]
          omega
        rw [hEq, pathToRoot_rightChild (by omega)]
        exact Finset.mem_insert_of_mem (self_mem_pathToRoot (by omega))
    exact pathToRoot_trans hstep hih

private lemma routeFrom_toQueryDecisionTree (T : BinaryClassificationTree F K) (D : ℕ)
    (hD : T.depth ≤ D) (x : F → Bool) :
    ∀ (k : ℕ) (S : BinaryClassificationTree F K) (t : ℕ),
      T.subtreeAt? (t + 1) = some S →
      S.depth ≤ k →
      S.routedVertexFrom (t + 1) x ∈
        pathToRoot ((T.toQueryDecisionTree D hD).routeFrom k t x + 1)
  | 0, .leaf _, t, _, _ => by
    rw [routedVertexFrom_leaf, BinaryDecisionTree.QueryDecisionTree.routeFrom_zero]
    exact self_mem_pathToRoot (by omega)
  | 0, .branch _ l r, _, _, hk => by
    simp only [depth_branch] at hk
    omega
  | k + 1, .leaf _, t, _, _ => by
    rw [routedVertexFrom_leaf]
    exact mem_pathToRoot_routeFrom_add_one (T.toQueryDecisionTree D hD) x (k + 1) t
  | k + 1, .branch f l r, t, hS, hk => by
    rw [routedVertexFrom_branch, BinaryDecisionTree.QueryDecisionTree.routeFrom_succ]
    simp only [depth_branch] at hk
    have hbr : (T.toQueryDecisionTree D hD).branchLeft t x = !(x f) := by
      simp [toQueryDecisionTree, hS]
    rw [hbr]
    cases hxf : x f
    · simp only [Bool.not_false, BinaryDecisionTree.routeStepBool_true, ↓reduceIte]
      have hl : T.subtreeAt? (BinaryDecisionTree.leftChild t + 1) = some l := by
        have hEq : BinaryDecisionTree.leftChild t + 1 = leftChild (t + 1) := by
          rw [BinaryDecisionTree.leftChild_apply, leftChild_apply]
          omega
        rw [hEq, subtreeAt?_leftChild T (by omega), hS]
      have hEq : leftChild (t + 1) = BinaryDecisionTree.leftChild t + 1 := by
        rw [BinaryDecisionTree.leftChild_apply, leftChild_apply]
        omega
      rw [hEq]
      exact routeFrom_toQueryDecisionTree T D hD x k l (BinaryDecisionTree.leftChild t) hl
        (by omega)
    · simp only [Bool.not_true, BinaryDecisionTree.routeStepBool_false]
      rw [ite_eq_right_iff.mpr (fun h ↦ Bool.noConfusion h)]
      have hr : T.subtreeAt? (BinaryDecisionTree.rightChild t + 1) = some r := by
        have hEq : BinaryDecisionTree.rightChild t + 1 = rightChild (t + 1) := by
          rw [BinaryDecisionTree.rightChild_apply, rightChild_apply]
          omega
        rw [hEq, subtreeAt?_rightChild T (by omega), hS]
      have hEq : rightChild (t + 1) = BinaryDecisionTree.rightChild t + 1 := by
        rw [BinaryDecisionTree.rightChild_apply, rightChild_apply]
        omega
      rw [hEq]
      exact routeFrom_toQueryDecisionTree T D hD x k r (BinaryDecisionTree.rightChild t) hr
        (by omega)

/-- Evaluating the embedded `QueryDecisionTree` agrees with `T.eval` on every input `x`. -/
theorem eval_toQueryDecisionTree (T : BinaryClassificationTree F K) (D : ℕ) (hD : T.depth ≤ D)
    (x : F → Bool) :
    (T.toQueryDecisionTree D hD).eval x = T.eval x := by
  rw [BinaryDecisionTree.QueryDecisionTree.eval_apply,
    BinaryDecisionTree.QueryDecisionTree.routedLeaf_apply, toQueryDecisionTree_depth]
  have hmem : T.routedVertex x ∈
      pathToRoot ((T.toQueryDecisionTree D hD).routeFrom D 0 x + 1) := by
    rw [routedVertex_def]
    exact routeFrom_toQueryDecisionTree T D hD x D T 0 (subtreeAt?_one T) hD
  have h1 : 1 ≤ T.routedVertex x := (mem_pathToRoot_le hmem).1
  have hleaf : T.subtreeAt? (T.routedVertex x) = some (.leaf (T.eval x)) :=
    subtreeAt?_routedVertex T x
  exact leafClassAtAux_eq_of_descendant T (T.eval (fun _ ↦ false)) h1 hmem
    ⟨T.eval x, hleaf⟩ (T.eval x) hleaf

end BasicOperations

end BinaryClassificationTree

end Papers.arxiv_2206_04857
