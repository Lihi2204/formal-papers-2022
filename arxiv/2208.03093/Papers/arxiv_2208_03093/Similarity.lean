module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "A Gaze into the Internal Logic
   of Graph Neural Networks, with Logic", arXiv:2208.03093, https://arxiv.org/abs/2208.03093,
   DOI: https://doi.org/10.4204/EPTCS.364.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Papers.arxiv_2208_03093.GroundTerm

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ground-Term Similarity Measures and Metricity Analysis

Formalization of the ground Prolog term similarity measures, Prolog DCG pathlet semantics,
Jaccard distances on node-symbol and edge-label finite sets, and metricity / non-separation
results from Sections 4 and 5 of Paul Tarau's *"A Gaze into the Internal Logic of Graph Neural
Networks, with Logic"* (`arXiv:2208.03093`, EPTCS 364, 2022), under standard Lean axioms.

## Main declarations

- `EmitAtomRel`, `emitAtomList`, `SharedPathRel`, `rawSharedPaths`, `sharedPaths`,
  `sharedPathSimilarity`: relational and executable formalizations of `shared_path/3`,
  `shared_path/4`, `emit_atom/4`, and `shared_path_similarity/3`, with relational equivalence
  (`mem_rawSharedPaths_iff_sharedPathRel`), symmetry, nonnegativity, and Example 1 evaluation.
- `subtermsAtDepth`, `forestSharedPaths`, `forestPathSimilarity`: depth-split forest path
  similarity generalizing `sharedPathSimilarity` at depth `0`.
- `sharingCounts`, `termletSimilarityNat`, `termletSimilarity`: subterm-sharing similarity
  (`termlet_similarity` / `sharing_count`) with the exact bilinear intersection decomposition
  (`termletSimilarityNat_eq_sum_inter`), symmetry, and `maxTS` monotonicity.
- `jaccardNodeSimilarity`, `jaccardEdgeSimilarity`, `jaccardNodeDist`, `jaccardEdgeDist`,
  `mockSimilarity`: Jaccard indices, distances, constant `mock_similarity`, bundled `MetricSpace`
  structures on node and edge feature sets, and pullback `PseudoMetricSpace` structures on
  `GroundTerm`.
- Non-separation and unboundedness theorems showing that none of these ground-term measures
  induces a genuine `MetricSpace` separating distinct `GroundTerm String` values, while
  `sharedPathSimilarity` and `termletSimilarity` are unbounded above `1`.

## Source correspondence

- `nodeprop.tex`, Section 4 (`\section{Ground Term Similarity
  Measures}`) and Section 5 (`\section{Evaluating Accuracy}`).

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2208_03093

section SharedPathSimilarity

/-- Relational translation of the deterministic DCG `emit_atom/4` (`[S]` on match, `[]` else). -/
inductive EmitAtomRel {Sym : Type u} : Sym → Sym → List Sym → Prop
  | eq (a : Sym) : EmitAtomRel a a [a]
  | ne {a b : Sym} : a ≠ b → EmitAtomRel a b []

theorem emitAtomRel_symm {Sym : Type u} {a b : Sym} {p : List Sym} :
    EmitAtomRel a b p ↔ EmitAtomRel b a p := by
  constructor <;> rintro (a | hne)
  exacts [.eq _, .ne hne.symm, .eq _, .ne hne.symm]

/-- Executable emitted path segment for `emit_atom(a, b)`. -/
def emitAtomList {Sym : Type u} [DecidableEq Sym] (a b : Sym) : List Sym :=
  if a = b then [a] else []

lemma emitAtomList_def {Sym : Type u} [DecidableEq Sym] (a b : Sym) :
    emitAtomList a b = if a = b then [a] else [] := rfl
@[simp, grind =] theorem emitAtomList_self {Sym : Type u} [DecidableEq Sym] (a : Sym) :
    emitAtomList a a = [a] := by simp [emitAtomList_def]
@[simp, grind =] theorem emitAtomList_of_ne {Sym : Type u} [DecidableEq Sym] {a b : Sym}
    (h : a ≠ b) : emitAtomList a b = [] := by simp [emitAtomList_def, h]

theorem emitAtomList_comm {Sym : Type u} [DecidableEq Sym] (a b : Sym) :
    emitAtomList a b = emitAtomList b a := by
  rw [emitAtomList_def, emitAtomList_def]; split_ifs with h₁ h₂ h₂
  · rw [h₁]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

theorem emitAtomRel_iff_eq_emitAtomList {Sym : Type u} [DecidableEq Sym]
    {a b : Sym} {p : List Sym} : EmitAtomRel a b p ↔ p = emitAtomList a b := by
  constructor
  · intro h; cases h with | eq => simp | ne hne => simp [hne]
  · intro hp; subst hp; rw [emitAtomList_def]; split_ifs with h
    · subst h; exact .eq _
    · exact .ne h

/-- Relational translation of the Prolog DCG `shared_path/4` clauses on ground terms. -/
inductive SharedPathRel {Sym : Type u} :
    GroundTerm Sym → GroundTerm Sym → List Sym → Prop
  | atom_atom {s t : GroundTerm Sym} {p : List Sym} :
      s.isAtom = true → t.isAtom = true →
      EmitAtomRel s.rootSym t.rootSym p → SharedPathRel s t p
  | atom_app {s t : GroundTerm Sym} {p : List Sym} :
      s.isAtom = true → t.isAtom = false →
      EmitAtomRel s.rootSym t.rootSym p → SharedPathRel s t p
  | app_atom {s t : GroundTerm Sym} {p : List Sym} :
      s.isAtom = false → t.isAtom = true →
      EmitAtomRel t.rootSym s.rootSym p → SharedPathRel s t p
  | app_app {s t x y : GroundTerm Sym} {hd tl : List Sym} :
      s.isAtom = false → t.isAtom = false →
      EmitAtomRel s.rootSym t.rootSym hd →
      x ∈ s.args → y ∈ t.args →
      SharedPathRel x y tl → SharedPathRel s t (hd ++ tl)

theorem sharedPathRel_symm {Sym : Type u} {s t : GroundTerm Sym} {p : List Sym} :
    SharedPathRel s t p ↔ SharedPathRel t s p := by
  suffices h : ∀ a b q, SharedPathRel a b q → SharedPathRel b a q from ⟨h s t p, h t s p⟩
  intro a b q hab; induction hab with
  | atom_atom hs ht he => exact .atom_atom ht hs (emitAtomRel_symm.mp he)
  | atom_app hs ht he => exact .app_atom ht hs he
  | app_atom hs ht he => exact .atom_app ht hs he
  | app_app hs ht he hx hy _ ih =>
    exact .app_app ht hs (emitAtomRel_symm.mp he) hy hx ih

/-- Finite set of all distinct paths generated by the `shared_path/4` DCG on `s` and `t`,
including `[]` when mismatched branches yield empty emissions. -/
def rawSharedPaths {Sym : Type u} [DecidableEq Sym] :
    GroundTerm Sym → GroundTerm Sym → Finset (List Sym)
  | .app f xs, t =>
    if xs.isEmpty || t.isAtom then
      {emitAtomList f t.rootSym}
    else
      (rawSharedPathsRows t.args xs).image (emitAtomList f t.rootSym ++ ·)
where
  /-- Auxiliary row accumulation for `rawSharedPaths` across argument lists. -/
  rawSharedPathsRows (ys : List (GroundTerm Sym)) :
      List (GroundTerm Sym) → Finset (List Sym)
    | [] => ∅
    | x :: xs =>
      (ys.attach.foldl (fun acc ⟨y, _⟩ => acc ∪ rawSharedPaths x y) ∅) ∪
        rawSharedPathsRows ys xs

private theorem foldl_union_eq_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → Finset β) (init : Finset β) :
    l.foldl (fun acc a => acc ∪ f a) init = init ∪ l.toFinset.biUnion f := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert,
      ← Finset.union_assoc, Finset.union_comm init (f a), Finset.union_assoc]

private theorem attach_foldl_union_eq_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → Finset β) :
    l.attach.foldl (fun acc x => acc ∪ f x.1) ∅ = l.toFinset.biUnion f := by
  have hmap : l.attach.foldl (fun acc x => acc ∪ f x.1) ∅ =
      (l.attach.map fun x => x.1).foldl (fun acc x => acc ∪ f x) ∅ := by rw [List.foldl_map]
  have hval : l.attach.map (fun x => x.1) = l := by simp
  rw [hmap, hval, foldl_union_eq_biUnion, Finset.empty_union]

section DecidableSharedPath
variable {Sym : Type u} [DecidableEq Sym]

private theorem rawSharedPathsRows_eq (ys xs : List (GroundTerm Sym)) :
    rawSharedPaths.rawSharedPathsRows ys xs =
      xs.toFinset.biUnion fun x => ys.toFinset.biUnion fun y => rawSharedPaths x y := by
  induction xs with
  | nil => simp [rawSharedPaths.rawSharedPathsRows]
  | cons x xs ih =>
    rw [rawSharedPaths.rawSharedPathsRows, attach_foldl_union_eq_biUnion, ih,
      List.toFinset_cons, Finset.biUnion_insert]

lemma rawSharedPaths_def (s t : GroundTerm Sym) :
    rawSharedPaths s t =
      if s.isAtom || t.isAtom then
        {emitAtomList s.rootSym t.rootSym}
      else
        s.args.toFinset.biUnion fun x =>
          t.args.toFinset.biUnion fun y =>
            (rawSharedPaths x y).image (emitAtomList s.rootSym t.rootSym ++ ·) := by
  cases s with | app f xs =>
    rw [rawSharedPaths, GroundTerm.isAtom_app, GroundTerm.rootSym_app, GroundTerm.args_app]
    split_ifs with h
    · rfl
    · rw [rawSharedPathsRows_eq]; ext p
      simp only [Finset.mem_image, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨fun ⟨tl, ⟨x, hx, y, hy, htl⟩, hp⟩ => ⟨x, hx, y, hy, tl, htl, hp⟩,
        fun ⟨x, hx, y, hy, tl, htl, hp⟩ => ⟨tl, ⟨x, hx, y, hy, htl⟩, hp⟩⟩

/-- Exact equivalence between membership in `rawSharedPaths` and the DCG `SharedPathRel`. -/
theorem mem_rawSharedPaths_iff_sharedPathRel {s t : GroundTerm Sym} {p : List Sym} :
    p ∈ rawSharedPaths s t ↔ SharedPathRel s t p := by
  induction s using GroundTerm.induction generalizing t p with | app f xs ih =>
    rw [rawSharedPaths_def]
    cases hs : (GroundTerm.app f xs).isAtom <;> cases ht : t.isAtom
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image]
      refine ⟨fun ⟨x, hx, y, hy, tl, htl, hp⟩ => hp ▸ .app_app hs ht
        (emitAtomRel_iff_eq_emitAtomList.mpr rfl) hx hy ((ih x hx).mp htl), ?_⟩
      intro hrel; cases hrel with
      | atom_atom hs' => simp [hs] at hs'
      | atom_app hs' => simp [hs] at hs'
      | app_atom _ ht' => simp [ht] at ht'
      | app_app _ _ he hx hy htl => exact ⟨_, hx, _, hy, _, (ih _ hx).mpr htl,
          congrArg (· ++ _) (emitAtomRel_iff_eq_emitAtomList.mp he).symm⟩
    · simp only [Bool.or_true, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun hp => .app_atom hs ht
        (emitAtomRel_iff_eq_emitAtomList.mpr
          (emitAtomList_comm (GroundTerm.app f xs).rootSym t.rootSym ▸ hp)), ?_⟩
      intro hrel; cases hrel with
      | atom_atom hs' => simp [hs] at hs'
      | atom_app hs' => simp [hs] at hs'
      | app_atom _ _ he => rw [emitAtomList_comm]; exact emitAtomRel_iff_eq_emitAtomList.mp he
      | app_app _ ht' => simp [ht] at ht'
    · simp only [Bool.true_or, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun hp => .atom_app hs ht (emitAtomRel_iff_eq_emitAtomList.mpr hp), ?_⟩
      intro hrel; cases hrel with
      | atom_atom _ ht' => simp [ht] at ht'
      | atom_app _ _ he => exact emitAtomRel_iff_eq_emitAtomList.mp he
      | app_atom hs' => simp [hs] at hs'
      | app_app hs' => simp [hs] at hs'
    · simp only [Bool.or_self, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun hp => .atom_atom hs ht (emitAtomRel_iff_eq_emitAtomList.mpr hp), ?_⟩
      intro hrel; cases hrel with
      | atom_atom _ _ he => exact emitAtomRel_iff_eq_emitAtomList.mp he
      | atom_app _ ht' => simp [ht] at ht'
      | app_atom hs' => simp [hs] at hs'
      | app_app hs' => simp [hs] at hs'

theorem rawSharedPaths_comm (s t : GroundTerm Sym) :
    rawSharedPaths s t = rawSharedPaths t s := by
  ext p; rw [mem_rawSharedPaths_iff_sharedPathRel, mem_rawSharedPaths_iff_sharedPathRel,
    sharedPathRel_symm]

@[simp, grind =] theorem rawSharedPaths_atom_atom (a b : Sym) :
    rawSharedPaths (GroundTerm.atom a) (GroundTerm.atom b) = {emitAtomList a b} := by
  rw [rawSharedPaths_def]; simp

/-- Non-empty shared pathlets extracted by `shared_path/3` on `s` and `t`. -/
def sharedPaths (s t : GroundTerm Sym) : Finset (List Sym) :=
  (rawSharedPaths s t).filter fun p => !p.isEmpty

lemma sharedPaths_def (s t : GroundTerm Sym) :
    sharedPaths s t = (rawSharedPaths s t).filter fun p => !p.isEmpty := rfl
theorem mem_sharedPaths_iff {s t : GroundTerm Sym} {p : List Sym} :
    p ∈ sharedPaths s t ↔ p ≠ [] ∧ p ∈ rawSharedPaths s t := by
  simp [sharedPaths_def, and_comm]
theorem mem_sharedPaths_iff_sharedPathRel {s t : GroundTerm Sym} {p : List Sym} :
    p ∈ sharedPaths s t ↔ p ≠ [] ∧ SharedPathRel s t p := by
  rw [mem_sharedPaths_iff, mem_rawSharedPaths_iff_sharedPathRel]
theorem sharedPaths_comm (s t : GroundTerm Sym) : sharedPaths s t = sharedPaths t s := by
  rw [sharedPaths_def, sharedPaths_def, rawSharedPaths_comm]
theorem nil_notMem_sharedPaths (s t : GroundTerm Sym) : [] ∉ sharedPaths s t := by
  simp [sharedPaths_def]

/-- `shared_path_similarity/3`: sum of lengths of all distinct shared pathlets between `s` and
`t`. -/
def sharedPathSimilarity (s t : GroundTerm Sym) : ℝ :=
  ∑ p ∈ rawSharedPaths s t, (p.length : ℝ)

lemma sharedPathSimilarity_def (s t : GroundTerm Sym) :
    sharedPathSimilarity s t = ∑ p ∈ rawSharedPaths s t, (p.length : ℝ) := rfl

theorem sharedPathSimilarity_eq_sum_sharedPaths (s t : GroundTerm Sym) :
    sharedPathSimilarity s t = ∑ p ∈ sharedPaths s t, (p.length : ℝ) := by
  rw [sharedPathSimilarity_def, sharedPaths_def]; symm
  refine Finset.sum_filter_of_ne fun p _ hne => ?_
  cases p with
  | nil => simp at hne
  | cons _ _ => simp

theorem sharedPathSimilarity_comm (s t : GroundTerm Sym) :
    sharedPathSimilarity s t = sharedPathSimilarity t s := by
  rw [sharedPathSimilarity_def, sharedPathSimilarity_def, rawSharedPaths_comm]
theorem sharedPathSimilarity_nonneg (s t : GroundTerm Sym) : 0 ≤ sharedPathSimilarity s t := by
  rw [sharedPathSimilarity_def]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
@[simp] theorem sharedPathSimilarity_atom_atom (a b : Sym) :
    sharedPathSimilarity (GroundTerm.atom a) (GroundTerm.atom b) = if a = b then 1 else 0 := by
  rw [sharedPathSimilarity_def, rawSharedPaths_atom_atom, Finset.sum_singleton, emitAtomList_def]
  split_ifs <;> simp

end DecidableSharedPath

section Example1

/-- Left example term `g(f(a(1)), b(1), c)` illustrating `shared_path`. -/
def exampleTermLeft : GroundTerm String :=
  .app "g" [.app "f" [.app "a" [.atom "1"]], .app "b" [.atom "1"], .atom "c"]

/-- Right example term `h(f(a(2)), b(1), c)` illustrating `shared_path`. -/
def exampleTermRight : GroundTerm String :=
  .app "h" [.app "f" [.app "a" [.atom "2"]], .app "b" [.atom "1"], .atom "c"]

theorem exampleTerm_sharedPaths :
    sharedPaths exampleTermLeft exampleTermRight = {["f", "a"], ["b", "1"], ["c"]} := by decide
theorem exampleTerm_rawSharedPaths :
    rawSharedPaths exampleTermLeft exampleTermRight = {[], ["f", "a"], ["b", "1"], ["c"]} := by
  decide
theorem exampleTerm_sharedPathSimilarity :
    sharedPathSimilarity exampleTermLeft exampleTermRight = 5 := by
  rw [sharedPathSimilarity_eq_sum_sharedPaths, exampleTerm_sharedPaths]; norm_num

end Example1

end SharedPathSimilarity

section ForestPathSimilarity

/-- Forest of subterms located at exact tree depth `d` below the root of `t`. -/
def subtermsAtDepth {Sym : Type u} : ℕ → GroundTerm Sym → List (GroundTerm Sym)
  | 0, t => [t]
  | d + 1, t => t.args.flatMap (subtermsAtDepth d)

@[simp, grind =] theorem subtermsAtDepth_zero {Sym : Type u} (t : GroundTerm Sym) :
    subtermsAtDepth 0 t = [t] := rfl
@[simp, grind =] theorem subtermsAtDepth_succ {Sym : Type u} (d : ℕ) (t : GroundTerm Sym) :
    subtermsAtDepth (d + 1) t = t.args.flatMap (subtermsAtDepth d) := rfl
theorem subtermsAtDepth_atom_succ {Sym : Type u} (d : ℕ) (s : Sym) :
    subtermsAtDepth (d + 1) (GroundTerm.atom s) = [] := rfl

private theorem list_flatMap_assoc {α β γ : Type*} (l : List α) (f : α → List β)
    (g : β → List γ) : (l.flatMap f).flatMap g = l.flatMap fun x => (f x).flatMap g := by
  induction l with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem list_flatMap_congr {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem subtermsAtDepth_add {Sym : Type u} (d₁ d₂ : ℕ) (t : GroundTerm Sym) :
    subtermsAtDepth (d₁ + d₂) t = (subtermsAtDepth d₁ t).flatMap (subtermsAtDepth d₂) := by
  induction d₁ generalizing t with
  | zero => simp
  | succ d₁ ih =>
    rw [Nat.succ_add, subtermsAtDepth_succ, subtermsAtDepth_succ, list_flatMap_assoc]
    exact list_flatMap_congr t.args fun c _ => ih c

theorem isSubterm_of_mem_subtermsAtDepth {Sym : Type u} {d : ℕ} {t x : GroundTerm Sym}
    (hx : x ∈ subtermsAtDepth d t) : x.IsSubterm t := by
  induction d generalizing t with
  | zero => rw [subtermsAtDepth_zero, List.mem_singleton] at hx; subst hx; exact x.isSubterm_refl
  | succ d ih =>
    rw [subtermsAtDepth_succ, List.mem_flatMap] at hx; obtain ⟨c, hc, hcx⟩ := hx
    exact (ih hcx).trans (GroundTerm.isSubterm_of_mem_args hc)

section DecidableForest
variable {Sym : Type u} [DecidableEq Sym]

/-- Non-empty shared pathlets across the depth-`d` forests of `s` and `t`. -/
def forestSharedPaths (d : ℕ) (s t : GroundTerm Sym) : Finset (List Sym) :=
  (subtermsAtDepth d s).toFinset.biUnion fun x =>
    (subtermsAtDepth d t).toFinset.biUnion fun y => sharedPaths x y

lemma forestSharedPaths_def (d : ℕ) (s t : GroundTerm Sym) :
    forestSharedPaths d s t =
      (subtermsAtDepth d s).toFinset.biUnion fun x =>
        (subtermsAtDepth d t).toFinset.biUnion fun y => sharedPaths x y := rfl
@[simp] theorem forestSharedPaths_zero (s t : GroundTerm Sym) :
    forestSharedPaths 0 s t = sharedPaths s t := by simp [forestSharedPaths_def]
theorem mem_forestSharedPaths_iff {d : ℕ} {s t : GroundTerm Sym} {p : List Sym} :
    p ∈ forestSharedPaths d s t ↔
      ∃ x ∈ subtermsAtDepth d s, ∃ y ∈ subtermsAtDepth d t, p ∈ sharedPaths x y := by
  simp [forestSharedPaths_def]
theorem forestSharedPaths_comm (d : ℕ) (s t : GroundTerm Sym) :
    forestSharedPaths d s t = forestSharedPaths d t s := by
  ext p; rw [mem_forestSharedPaths_iff, mem_forestSharedPaths_iff]
  constructor <;> rintro ⟨x, hx, y, hy, hp⟩
  exacts [⟨y, hy, x, hx, (sharedPaths_comm x y) ▸ hp⟩,
    ⟨y, hy, x, hx, (sharedPaths_comm x y) ▸ hp⟩]

/-- `forest_path_similarity`: pathlet length sum after splitting the top `d` tree levels. -/
def forestPathSimilarity (d : ℕ) (s t : GroundTerm Sym) : ℝ :=
  ∑ p ∈ forestSharedPaths d s t, (p.length : ℝ)

lemma forestPathSimilarity_def (d : ℕ) (s t : GroundTerm Sym) :
    forestPathSimilarity d s t = ∑ p ∈ forestSharedPaths d s t, (p.length : ℝ) := rfl
@[simp] theorem forestPathSimilarity_zero (s t : GroundTerm Sym) :
    forestPathSimilarity 0 s t = sharedPathSimilarity s t := by
  rw [forestPathSimilarity_def, forestSharedPaths_zero, sharedPathSimilarity_eq_sum_sharedPaths]
theorem forestPathSimilarity_comm (d : ℕ) (s t : GroundTerm Sym) :
    forestPathSimilarity d s t = forestPathSimilarity d t s := by
  rw [forestPathSimilarity_def, forestPathSimilarity_def, forestSharedPaths_comm]
theorem forestPathSimilarity_nonneg (d : ℕ) (s t : GroundTerm Sym) :
    0 ≤ forestPathSimilarity d s t := by
  rw [forestPathSimilarity_def]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

end DecidableForest

theorem exampleTerm_forestSharedPaths_one :
    forestSharedPaths 1 exampleTermLeft exampleTermRight = {["f", "a"], ["b", "1"], ["c"]} := by
  decide
theorem exampleTerm_forestPathSimilarity_one :
    forestPathSimilarity 1 exampleTermLeft exampleTermRight = 5 := by
  rw [forestPathSimilarity_def, exampleTerm_forestSharedPaths_one]; norm_num

/-- Root-sharing variant of the pathlet example illustrating root stripping at depth `1`. -/
theorem forestPathSimilarity_strips_shared_root :
    let s' : GroundTerm String :=
      .app "g" [.app "f" [.app "a" [.atom "1"]], .app "b" [.atom "1"], .atom "c"]
    let t' : GroundTerm String :=
      .app "g" [.app "f" [.app "a" [.atom "2"]], .app "b" [.atom "1"], .atom "c"]
    sharedPathSimilarity s' t' = 9 ∧ forestPathSimilarity 1 s' t' = 5 := by
  dsimp only; constructor
  · have hsp : sharedPaths
        (.app "g" [.app "f" [.app "a" [.atom "1"]], .app "b" [.atom "1"], .atom "c"])
        (.app "g" [.app "f" [.app "a" [.atom "2"]], .app "b" [.atom "1"], .atom "c"]) =
        {["g"], ["g", "f", "a"], ["g", "b", "1"], ["g", "c"]} := by decide
    rw [sharedPathSimilarity_eq_sum_sharedPaths, hsp]; norm_num
  · have hfp : forestSharedPaths 1
        (.app "g" [.app "f" [.app "a" [.atom "1"]], .app "b" [.atom "1"], .atom "c"])
        (.app "g" [.app "f" [.app "a" [.atom "2"]], .app "b" [.atom "1"], .atom "c"]) =
        {["f", "a"], ["b", "1"], ["c"]} := by decide
    rw [forestPathSimilarity_def, hfp]; norm_num

end ForestPathSimilarity

section TermletSimilarity

section DecidableTermlet
variable {Sym : Type u} [DecidableEq Sym]

/-- List of `sharing_count(MaxTS, A, B, Res)` values over backtracking occurrences in `a`. -/
def sharingCounts (maxTS : ℕ) (a b : GroundTerm Sym) : List ℕ :=
  a.subtermsList.filterMap fun t =>
    let count := GroundTerm.occurrences t b
    if t.subtermWeight ≤ maxTS ∧ 0 < count then some (t.subtermWeight * count) else none

lemma sharingCounts_def (maxTS : ℕ) (a b : GroundTerm Sym) :
    sharingCounts maxTS a b =
      a.subtermsList.filterMap fun t =>
        let count := GroundTerm.occurrences t b
        if t.subtermWeight ≤ maxTS ∧ 0 < count then some (t.subtermWeight * count) else none :=
  rfl

/-- Natural-number `termlet_similarity` score summing weighted shared-subterm counts. -/
def termletSimilarityNat (maxTS : ℕ) (a b : GroundTerm Sym) : ℕ :=
  (a.subtermsList.map fun t =>
    if t.subtermWeight ≤ maxTS then t.subtermWeight * GroundTerm.occurrences t b else 0).sum

lemma termletSimilarityNat_def (maxTS : ℕ) (a b : GroundTerm Sym) :
    termletSimilarityNat maxTS a b =
      (a.subtermsList.map fun t =>
        if t.subtermWeight ≤ maxTS then t.subtermWeight * GroundTerm.occurrences t b else 0).sum :=
  rfl

private theorem sum_filterMap_eq_sum_map_opt {α : Type*} (l : List α) (f : α → Option ℕ) :
    (l.filterMap f).sum = (l.map fun x => (f x).getD 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.filterMap_cons, List.map_cons]; cases f x <;> simp [ih]

theorem sum_sharingCounts_eq_termletSimilarityNat (maxTS : ℕ) (a b : GroundTerm Sym) :
    (sharingCounts maxTS a b).sum = termletSimilarityNat maxTS a b := by
  rw [sharingCounts_def, sum_filterMap_eq_sum_map_opt, termletSimilarityNat_def]
  congr 1; refine List.map_congr_left fun t _ => ?_
  by_cases hw : t.subtermWeight ≤ maxTS
  · by_cases hc : 0 < GroundTerm.occurrences t b
    · simp [hw, hc]
    · simp [hw, Nat.eq_zero_of_not_pos hc]
  · simp [hw]

private theorem sum_map_list_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (l : List α) (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, l.count x * f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.toFinset_cons]
    by_cases ha : a ∈ as.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha,
        ← Finset.add_sum_erase _ _ ha]
      have hcount : (a :: as).count a = as.count a + 1 := by simp
      have hrest : ∑ x ∈ as.toFinset.erase a, (a :: as).count x * f x =
          ∑ x ∈ as.toFinset.erase a, as.count x * f x := Finset.sum_congr rfl fun x hx => by
        simp [List.count_cons_of_ne (Finset.mem_erase.mp hx).1.symm]
      rw [hcount, hrest]; ring
    · have hna : a ∉ as := fun h => ha (List.mem_toFinset.mpr h)
      rw [Finset.sum_insert ha]
      have hcount : (a :: as).count a = 1 := by simp [List.count_eq_zero_of_not_mem hna]
      have hrest : ∑ x ∈ as.toFinset, (a :: as).count x * f x =
          ∑ x ∈ as.toFinset, as.count x * f x := Finset.sum_congr rfl fun x hx => by
        simp [List.count_cons_of_ne (fun h : a = x => ha (h ▸ hx))]
      rw [hcount, one_mul, hrest]

/-- Exact symmetric bilinear decomposition of `termletSimilarityNat` over common subterms. -/
theorem termletSimilarityNat_eq_sum_inter (maxTS : ℕ) (a b : GroundTerm Sym) :
    termletSimilarityNat maxTS a b =
      ∑ t ∈ a.subtermsFinset ∩ b.subtermsFinset,
        if t.subtermWeight ≤ maxTS then
          GroundTerm.occurrences t a * GroundTerm.occurrences t b * t.subtermWeight
        else 0 := by
  rw [termletSimilarityNat_def, sum_map_list_eq_sum_toFinset]
  have htoFinset : a.subtermsList.toFinset = a.subtermsFinset := by
    ext t; rw [List.mem_toFinset, GroundTerm.mem_subtermsFinset_iff,
      GroundTerm.isSubterm_iff_mem_subtermsList]
  have hcount : ∀ t, a.subtermsList.count t = GroundTerm.occurrences t a := fun t => by
    rw [GroundTerm.occurrences_def, GroundTerm.subtermsMultiset_def, Multiset.coe_count]
  rw [htoFinset]
  have hzero : ∀ t ∈ a.subtermsFinset, t ∉ a.subtermsFinset ∩ b.subtermsFinset →
      a.subtermsList.count t *
        (if t.subtermWeight ≤ maxTS then t.subtermWeight * GroundTerm.occurrences t b else 0) =
        0 := by
    intro t hta hnot
    have hnb : ¬ t.IsSubterm b := fun hb =>
      hnot (Finset.mem_inter.mpr ⟨hta, GroundTerm.mem_subtermsFinset_iff.mpr hb⟩)
    rw [GroundTerm.occurrences_eq_zero_iff.mpr hnb]; split_ifs <;> simp
  rw [← Finset.sum_subset Finset.inter_subset_left hzero]
  refine Finset.sum_congr rfl fun t _ => ?_; rw [hcount t]; split_ifs <;> ring

theorem termletSimilarityNat_comm (maxTS : ℕ) (a b : GroundTerm Sym) :
    termletSimilarityNat maxTS a b = termletSimilarityNat maxTS b a := by
  rw [termletSimilarityNat_eq_sum_inter, termletSimilarityNat_eq_sum_inter, Finset.inter_comm]
  refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring

theorem termletSimilarityNat_mono_maxTS {m n : ℕ} (hmn : m ≤ n) (a b : GroundTerm Sym) :
    termletSimilarityNat m a b ≤ termletSimilarityNat n a b := by
  rw [termletSimilarityNat_eq_sum_inter, termletSimilarityNat_eq_sum_inter]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with hm hn hn
  · exact le_rfl
  · exact absurd (hm.trans hmn) hn
  · exact Nat.zero_le _
  · exact le_rfl

@[simp] theorem termletSimilarityNat_zero (a b : GroundTerm Sym) :
    termletSimilarityNat 0 a b = 0 := by
  rw [termletSimilarityNat_eq_sum_inter]
  refine Finset.sum_eq_zero fun t _ => ?_
  have := t.one_le_nodeCount; have := t.nodeCount_le_subtermWeight
  split_ifs with h0
  · omega
  · rfl

/-- Real-valued `termlet_similarity` score between `a` and `b` bounded by `maxTS`. -/
def termletSimilarity (maxTS : ℕ) (a b : GroundTerm Sym) : ℝ :=
  (termletSimilarityNat maxTS a b : ℝ)

lemma termletSimilarity_def (maxTS : ℕ) (a b : GroundTerm Sym) :
    termletSimilarity maxTS a b = (termletSimilarityNat maxTS a b : ℝ) := rfl
theorem termletSimilarity_comm (maxTS : ℕ) (a b : GroundTerm Sym) :
    termletSimilarity maxTS a b = termletSimilarity maxTS b a := by
  rw [termletSimilarity_def, termletSimilarity_def, termletSimilarityNat_comm]
theorem termletSimilarity_nonneg (maxTS : ℕ) (a b : GroundTerm Sym) :
    0 ≤ termletSimilarity maxTS a b := by
  rw [termletSimilarity_def]; exact Nat.cast_nonneg _
theorem termletSimilarity_mono_maxTS {m n : ℕ} (hmn : m ≤ n) (a b : GroundTerm Sym) :
    termletSimilarity m a b ≤ termletSimilarity n a b := by
  rw [termletSimilarity_def, termletSimilarity_def]
  exact_mod_cast termletSimilarityNat_mono_maxTS hmn a b
@[simp] theorem termletSimilarity_zero (a b : GroundTerm Sym) :
    termletSimilarity 0 a b = 0 := by simp [termletSimilarity_def]

end DecidableTermlet

theorem exampleEvaluation_termletSimilarityNat :
    termletSimilarityNat 10 exampleEvaluationTerm exampleProgramTerm = 8 := by decide

end TermletSimilarity

section JaccardAndMockSimilarity

/-- Constant unit similarity `mock_similarity(_A, _B, 1.0)` for unweighted voting. -/
def mockSimilarity {Sym : Type u} (_ _ : GroundTerm Sym) : ℝ := 1

lemma mockSimilarity_def {Sym : Type u} (s t : GroundTerm Sym) : mockSimilarity s t = 1 := rfl
theorem mockSimilarity_comm {Sym : Type u} (s t : GroundTerm Sym) :
    mockSimilarity s t = mockSimilarity t s := rfl
@[simp] theorem mockSimilarity_self {Sym : Type u} (t : GroundTerm Sym) :
    mockSimilarity t t = 1 := rfl
theorem mockSimilarity_nonneg {Sym : Type u} (s t : GroundTerm Sym) :
    0 ≤ mockSimilarity s t := zero_le_one
theorem mockSimilarity_le_one {Sym : Type u} (s t : GroundTerm Sym) :
    mockSimilarity s t ≤ 1 := le_rfl

section DecidableJaccard
variable {Sym : Type u} [DecidableEq Sym]

/-- `jaccard_node_similarity`: Jaccard similarity between sets of node symbols of `s` and `t`. -/
noncomputable def jaccardNodeSimilarity (s t : GroundTerm Sym) : ℝ :=
  Finset.jaccardSimilarity s.nodeSymbols t.nodeSymbols

lemma jaccardNodeSimilarity_def (s t : GroundTerm Sym) :
    jaccardNodeSimilarity s t = Finset.jaccardSimilarity s.nodeSymbols t.nodeSymbols := rfl

/-- `jaccard_edge_similarity`: Jaccard similarity between sets of parent-child edges of `s` and
`t`. -/
noncomputable def jaccardEdgeSimilarity (s t : GroundTerm Sym) : ℝ :=
  Finset.jaccardSimilarity s.labelledEdges t.labelledEdges

lemma jaccardEdgeSimilarity_def (s t : GroundTerm Sym) :
    jaccardEdgeSimilarity s t = Finset.jaccardSimilarity s.labelledEdges t.labelledEdges := rfl

/-- Complementary Jaccard distance `1 - jaccardNodeSimilarity s t` on node-symbol sets. -/
noncomputable def jaccardNodeDist (s t : GroundTerm Sym) : ℝ :=
  Finset.jaccardDist s.nodeSymbols t.nodeSymbols

lemma jaccardNodeDist_def (s t : GroundTerm Sym) :
    jaccardNodeDist s t = Finset.jaccardDist s.nodeSymbols t.nodeSymbols := rfl

/-- Complementary Jaccard distance `1 - jaccardEdgeSimilarity s t` on labelled edge sets. -/
noncomputable def jaccardEdgeDist (s t : GroundTerm Sym) : ℝ :=
  Finset.jaccardDist s.labelledEdges t.labelledEdges

lemma jaccardEdgeDist_def (s t : GroundTerm Sym) :
    jaccardEdgeDist s t = Finset.jaccardDist s.labelledEdges t.labelledEdges := rfl

theorem nodeSymbols_nonempty (t : GroundTerm Sym) : t.nodeSymbols.Nonempty :=
  ⟨t.rootSym, GroundTerm.mem_nodeSymbols_iff.mpr ⟨t, t.isSubterm_refl, rfl⟩⟩

theorem jaccardNodeSimilarity_eq_div_union (s t : GroundTerm Sym) :
    jaccardNodeSimilarity s t =
      ((s.nodeSymbols ∩ t.nodeSymbols).card : ℝ) / ((s.nodeSymbols ∪ t.nodeSymbols).card : ℝ) := by
  rw [jaccardNodeSimilarity_def]
  exact Finset.jaccardSimilarity_eq_div_union
    ((nodeSymbols_nonempty s).mono Finset.subset_union_left)

theorem jaccardNodeSimilarity_eq_div_card_add_sub (s t : GroundTerm Sym) :
    jaccardNodeSimilarity s t =
      ((s.nodeSymbols ∩ t.nodeSymbols).card : ℝ) /
        ((s.nodeSymbols.card : ℝ) + (t.nodeSymbols.card : ℝ) -
          ((s.nodeSymbols ∩ t.nodeSymbols).card : ℝ)) := by
  rw [jaccardNodeSimilarity_def]
  exact Finset.jaccardSimilarity_eq_div_card_add_sub
    ((nodeSymbols_nonempty s).mono Finset.subset_union_left)

theorem jaccardNodeDist_eq_one_sub (s t : GroundTerm Sym) :
    jaccardNodeDist s t = 1 - jaccardNodeSimilarity s t := Finset.jaccardDist_def _ _
theorem jaccardEdgeDist_eq_one_sub (s t : GroundTerm Sym) :
    jaccardEdgeDist s t = 1 - jaccardEdgeSimilarity s t := Finset.jaccardDist_def _ _
theorem jaccardNodeSimilarity_nonneg (s t : GroundTerm Sym) :
    0 ≤ jaccardNodeSimilarity s t := Finset.jaccardSimilarity_nonneg _ _
theorem jaccardNodeSimilarity_le_one (s t : GroundTerm Sym) :
    jaccardNodeSimilarity s t ≤ 1 := Finset.jaccardSimilarity_le_one _ _
theorem jaccardNodeSimilarity_comm (s t : GroundTerm Sym) :
    jaccardNodeSimilarity s t = jaccardNodeSimilarity t s := Finset.jaccardSimilarity_comm _ _
@[simp] theorem jaccardNodeSimilarity_self (t : GroundTerm Sym) :
    jaccardNodeSimilarity t t = 1 := Finset.jaccardSimilarity_self _
theorem jaccardNodeDist_nonneg (s t : GroundTerm Sym) :
    0 ≤ jaccardNodeDist s t := Finset.jaccardDist_nonneg _ _
theorem jaccardNodeDist_le_one (s t : GroundTerm Sym) :
    jaccardNodeDist s t ≤ 1 := Finset.jaccardDist_le_one _ _
theorem jaccardNodeDist_comm (s t : GroundTerm Sym) :
    jaccardNodeDist s t = jaccardNodeDist t s := Finset.jaccardDist_comm _ _
@[simp] theorem jaccardNodeDist_self (t : GroundTerm Sym) :
    jaccardNodeDist t t = 0 := Finset.jaccardDist_self _
theorem jaccardNodeDist_eq_zero_iff {s t : GroundTerm Sym} :
    jaccardNodeDist s t = 0 ↔ s.nodeSymbols = t.nodeSymbols := Finset.jaccardDist_eq_zero_iff
theorem jaccardNodeDist_triangle (r s t : GroundTerm Sym) :
    jaccardNodeDist r t ≤ jaccardNodeDist r s + jaccardNodeDist s t :=
  Finset.jaccardDist_triangle _ _ _

private theorem labelledEdges_nonempty_of_isAtom_false {t : GroundTerm Sym}
    (ht : t.isAtom = false) : t.labelledEdges.Nonempty := by
  have hne : t.args ≠ [] := fun hnil => by
    rw [GroundTerm.isAtom_def, List.isEmpty_iff.mpr hnil] at ht; cases ht
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil t.args hne
  exact ⟨(t.rootSym, c.rootSym),
    GroundTerm.mem_labelledEdges_iff.mpr ⟨t, c, t.isSubterm_refl, hc, rfl⟩⟩

theorem jaccardEdgeSimilarity_eq_div_union {s t : GroundTerm Sym}
    (h : s.isAtom = false ∨ t.isAtom = false) :
    jaccardEdgeSimilarity s t =
      ((s.labelledEdges ∩ t.labelledEdges).card : ℝ) /
        ((s.labelledEdges ∪ t.labelledEdges).card : ℝ) := by
  have hne : (s.labelledEdges ∪ t.labelledEdges).Nonempty := by
    rcases h with hs | ht
    exacts [(labelledEdges_nonempty_of_isAtom_false hs).mono Finset.subset_union_left,
      (labelledEdges_nonempty_of_isAtom_false ht).mono Finset.subset_union_right]
  exact Finset.jaccardSimilarity_eq_div_union hne

@[simp] theorem jaccardEdgeSimilarity_atom_atom (a b : Sym) :
    jaccardEdgeSimilarity (GroundTerm.atom a) (GroundTerm.atom b) = 1 := by
  rw [jaccardEdgeSimilarity_def, GroundTerm.labelledEdges_atom, GroundTerm.labelledEdges_atom]
  exact Finset.jaccardSimilarity_empty_empty
@[simp] theorem jaccardEdgeDist_atom_atom (a b : Sym) :
    jaccardEdgeDist (GroundTerm.atom a) (GroundTerm.atom b) = 0 := by
  rw [jaccardEdgeDist_eq_one_sub, jaccardEdgeSimilarity_atom_atom, sub_self]
theorem jaccardEdgeSimilarity_nonneg (s t : GroundTerm Sym) :
    0 ≤ jaccardEdgeSimilarity s t := Finset.jaccardSimilarity_nonneg _ _
theorem jaccardEdgeSimilarity_le_one (s t : GroundTerm Sym) :
    jaccardEdgeSimilarity s t ≤ 1 := Finset.jaccardSimilarity_le_one _ _
theorem jaccardEdgeSimilarity_comm (s t : GroundTerm Sym) :
    jaccardEdgeSimilarity s t = jaccardEdgeSimilarity t s := Finset.jaccardSimilarity_comm _ _
@[simp] theorem jaccardEdgeSimilarity_self (t : GroundTerm Sym) :
    jaccardEdgeSimilarity t t = 1 := Finset.jaccardSimilarity_self _
theorem jaccardEdgeDist_nonneg (s t : GroundTerm Sym) :
    0 ≤ jaccardEdgeDist s t := Finset.jaccardDist_nonneg _ _
theorem jaccardEdgeDist_le_one (s t : GroundTerm Sym) :
    jaccardEdgeDist s t ≤ 1 := Finset.jaccardDist_le_one _ _
theorem jaccardEdgeDist_comm (s t : GroundTerm Sym) :
    jaccardEdgeDist s t = jaccardEdgeDist t s := Finset.jaccardDist_comm _ _
@[simp] theorem jaccardEdgeDist_self (t : GroundTerm Sym) :
    jaccardEdgeDist t t = 0 := Finset.jaccardDist_self _
theorem jaccardEdgeDist_eq_zero_iff {s t : GroundTerm Sym} :
    jaccardEdgeDist s t = 0 ↔ s.labelledEdges = t.labelledEdges := Finset.jaccardDist_eq_zero_iff
theorem jaccardEdgeDist_triangle (r s t : GroundTerm Sym) :
    jaccardEdgeDist r t ≤ jaccardEdgeDist r s + jaccardEdgeDist s t :=
  Finset.jaccardDist_triangle _ _ _

theorem jaccardSpace_nodeSymbols_dist_eq (s t : GroundTerm Sym) :
    dist (Finset.toJaccardSpace Sym s.nodeSymbols) (Finset.toJaccardSpace Sym t.nodeSymbols) =
      jaccardNodeDist s t := by simp [jaccardNodeDist_def]
theorem jaccardSpace_labelledEdges_dist_eq (s t : GroundTerm Sym) :
    dist (Finset.toJaccardSpace (Sym × Sym) s.labelledEdges)
      (Finset.toJaccardSpace (Sym × Sym) t.labelledEdges) = jaccardEdgeDist s t := by
  simp [jaccardEdgeDist_def]
end DecidableJaccard

/-- `MetricSpace` structure on finite node-symbol sets via `Finset.jaccardMetricSpace`. -/
@[instance_reducible]
noncomputable def jaccardNodeSetMetricSpace (Sym : Type u) [DecidableEq Sym] :
    MetricSpace (Finset Sym) := Finset.jaccardMetricSpace Sym
theorem jaccardNodeSetMetricSpace_dist_eq {Sym : Type u} [DecidableEq Sym] (A B : Finset Sym) :
    @dist (Finset Sym) (jaccardNodeSetMetricSpace Sym).toDist A B = Finset.jaccardDist A B :=
  Finset.jaccardMetricSpace_dist_eq A B

/-- `MetricSpace` structure on finite edge-label sets via `Finset.jaccardMetricSpace`. -/
@[instance_reducible]
noncomputable def jaccardEdgeSetMetricSpace (Sym : Type u) [DecidableEq Sym] :
    MetricSpace (Finset (Sym × Sym)) := Finset.jaccardMetricSpace (Sym × Sym)
theorem jaccardEdgeSetMetricSpace_dist_eq {Sym : Type u} [DecidableEq Sym]
    (A B : Finset (Sym × Sym)) :
    @dist (Finset (Sym × Sym)) (jaccardEdgeSetMetricSpace Sym).toDist A B =
      Finset.jaccardDist A B := Finset.jaccardMetricSpace_dist_eq A B

/-- Pullback `PseudoMetricSpace` on `GroundTerm Sym` along `GroundTerm.nodeSymbols`. -/
@[instance_reducible]
noncomputable def jaccardNodePseudoMetricSpace (Sym : Type u) [DecidableEq Sym] :
    PseudoMetricSpace (GroundTerm Sym) :=
  Finset.jaccardPseudoMetricSpaceComap GroundTerm.nodeSymbols
theorem jaccardNodePseudoMetricSpace_dist_eq {Sym : Type u} [DecidableEq Sym]
    (s t : GroundTerm Sym) :
    @dist (GroundTerm Sym) (jaccardNodePseudoMetricSpace Sym).toDist s t = jaccardNodeDist s t :=
  Finset.jaccardPseudoMetricSpaceComap_dist_eq GroundTerm.nodeSymbols s t

/-- Pullback `PseudoMetricSpace` on `GroundTerm Sym` along `GroundTerm.labelledEdges`. -/
@[instance_reducible]
noncomputable def jaccardEdgePseudoMetricSpace (Sym : Type u) [DecidableEq Sym] :
    PseudoMetricSpace (GroundTerm Sym) :=
  Finset.jaccardPseudoMetricSpaceComap GroundTerm.labelledEdges
theorem jaccardEdgePseudoMetricSpace_dist_eq {Sym : Type u} [DecidableEq Sym]
    (s t : GroundTerm Sym) :
    @dist (GroundTerm Sym) (jaccardEdgePseudoMetricSpace Sym).toDist s t = jaccardEdgeDist s t :=
  Finset.jaccardPseudoMetricSpaceComap_dist_eq GroundTerm.labelledEdges s t

end JaccardAndMockSimilarity

section NonMetricityAndBoundsWitnesses

private theorem not_metricSpace_eq_dist {α : Type*} (d : α → α → ℝ) {s t : α} (hne : s ≠ t)
    (hd0 : d s t = 0) (M : MetricSpace α)
    (hdist : ∀ x y, @dist α M.toDist x y = d x y) : False := by
  apply hne; apply M.eq_of_dist_eq_zero; rw [hdist s t, hd0]

private theorem not_metricSpace_factor_sim {α : Type*} (sim : α → α → ℝ) {s t : α} (hne : s ≠ t)
    (hss : sim s t = sim s s) (htt : sim s t = sim t t) (φ : ℝ → ℝ → ℝ → ℝ) (M : MetricSpace α)
    (hdist : ∀ x y, @dist α M.toDist x y = φ (sim x y) (sim x x) (sim y y)) : False := by
  apply hne; apply M.eq_of_dist_eq_zero
  calc @dist α M.toDist s t = φ (sim s t) (sim s s) (sim t t) := hdist s t
    _ = φ (sim s s) (sim s s) (sim s s) := by rw [hss, ← htt, hss]
    _ = @dist α M.toDist s s := (hdist s s).symm
    _ = 0 := M.dist_self s

/-- `jaccardNodeDist` vanishes on distinct terms `g(a)` and `a(g)`. -/
theorem jaccardNodeDist_not_separating :
    let s : GroundTerm String := .app "g" [.atom "a"]
    let t : GroundTerm String := .app "a" [.atom "g"]
    s ≠ t ∧ s.nodeSymbols = t.nodeSymbols ∧ jaccardNodeDist s t = 0 := by
  refine ⟨by decide, by decide, ?_⟩; rw [jaccardNodeDist_eq_zero_iff]; decide
theorem jaccardNodeDist_no_metricSpace (M : MetricSpace (GroundTerm String))
    (hdist : ∀ x y, @dist (GroundTerm String) M.toDist x y = jaccardNodeDist x y) : False := by
  obtain ⟨hne, _, hd0⟩ := jaccardNodeDist_not_separating
  exact not_metricSpace_eq_dist jaccardNodeDist hne hd0 M hdist

/-- `jaccardEdgeDist` vanishes on distinct atoms `"a"` and `"b"`. -/
theorem jaccardEdgeDist_atoms_not_separating :
    let s : GroundTerm String := .atom "a"
    let t : GroundTerm String := .atom "b"
    s ≠ t ∧ jaccardEdgeDist s t = 0 := ⟨by decide, jaccardEdgeDist_atom_atom "a" "b"⟩

/-- `jaccardEdgeDist` vanishes on distinct compound terms `f(a, b)` and `f(b, a)`. -/
theorem jaccardEdgeDist_compound_not_separating :
    let s : GroundTerm String := .app "f" [.atom "a", .atom "b"]
    let t : GroundTerm String := .app "f" [.atom "b", .atom "a"]
    s ≠ t ∧ s.labelledEdges = t.labelledEdges ∧ jaccardEdgeDist s t = 0 := by
  refine ⟨by decide, by decide, ?_⟩; rw [jaccardEdgeDist_eq_zero_iff]; decide
theorem jaccardEdgeDist_no_metricSpace (M : MetricSpace (GroundTerm String))
    (hdist : ∀ x y, @dist (GroundTerm String) M.toDist x y = jaccardEdgeDist x y) : False := by
  obtain ⟨hne, _, hd0⟩ := jaccardEdgeDist_compound_not_separating
  exact not_metricSpace_eq_dist jaccardEdgeDist hne hd0 M hdist

/-- `sharedPathSimilarity` fails to separate distinct terms `f(a)` and `f(a, a)`. -/
theorem sharedPathSimilarity_not_separating :
    let s : GroundTerm String := .app "f" [.atom "a"]
    let t : GroundTerm String := .app "f" [.atom "a", .atom "a"]
    s ≠ t ∧ sharedPathSimilarity s t = 2 ∧
      sharedPathSimilarity s s = 2 ∧ sharedPathSimilarity t t = 2 := by
  have hst : rawSharedPaths (.app "f" [.atom "a"]) (.app "f" [.atom "a", .atom "a"]) =
      {["f", "a"]} := by decide
  have hss : rawSharedPaths (.app "f" [.atom "a"]) (.app "f" [.atom "a"]) = {["f", "a"]} := by
    decide
  have htt : rawSharedPaths (.app "f" [.atom "a", .atom "a"]) (.app "f" [.atom "a", .atom "a"]) =
      {["f", "a"]} := by decide
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [sharedPathSimilarity_def, hst]; norm_num
  · rw [sharedPathSimilarity_def, hss]; norm_num
  · rw [sharedPathSimilarity_def, htt]; norm_num

theorem sharedPathSimilarity_no_metricSpace (φ : ℝ → ℝ → ℝ → ℝ)
    (M : MetricSpace (GroundTerm String)) (hdist : ∀ x y, @dist (GroundTerm String) M.toDist x y =
      φ (sharedPathSimilarity x y) (sharedPathSimilarity x x) (sharedPathSimilarity y y)) :
    False := by
  obtain ⟨hne, hst, hss, htt⟩ := sharedPathSimilarity_not_separating
  exact not_metricSpace_factor_sim sharedPathSimilarity hne (hst.trans hss.symm)
    (hst.trans htt.symm) φ M hdist

/-- `forestPathSimilarity d` fails to separate `f(a)` and `f(a, a)` for every depth `d`. -/
theorem forestPathSimilarity_not_separating :
    let s : GroundTerm String := .app "f" [.atom "a"]
    let t : GroundTerm String := .app "f" [.atom "a", .atom "a"]
    s ≠ t ∧ ∀ d : ℕ, forestPathSimilarity d s t = forestPathSimilarity d s s ∧
      forestPathSimilarity d s t = forestPathSimilarity d t t := by
  refine ⟨by decide, fun d => ?_⟩
  have hzero : forestSharedPaths 0 (.app "f" [.atom "a"]) (.app "f" [.atom "a", .atom "a"]) =
      {["f", "a"]} := by decide
  have hzero_s : forestSharedPaths 0 (.app "f" [.atom "a"]) (.app "f" [.atom "a"]) =
      {["f", "a"]} := by decide
  have hzero_t : forestSharedPaths 0 (.app "f" [.atom "a", .atom "a"])
      (.app "f" [.atom "a", .atom "a"]) = {["f", "a"]} := by decide
  cases d with
  | zero => simp [forestPathSimilarity_def, hzero, hzero_s, hzero_t]
  | succ d' => simp [forestPathSimilarity_def, forestSharedPaths_def]

theorem forestPathSimilarity_no_metricSpace (d : ℕ) (φ : ℝ → ℝ → ℝ → ℝ)
    (M : MetricSpace (GroundTerm String))
    (hdist : ∀ x y, @dist (GroundTerm String) M.toDist x y =
      φ (forestPathSimilarity d x y) (forestPathSimilarity d x x)
        (forestPathSimilarity d y y)) : False := by
  obtain ⟨hne, hall⟩ := forestPathSimilarity_not_separating
  exact not_metricSpace_factor_sim (forestPathSimilarity d) hne (hall d).1 (hall d).2 φ M hdist

/-- `termletSimilarity 3` fails to separate `f(a, b)` and `f(b, a)`. -/
theorem termletSimilarity_three_not_separating :
    let s : GroundTerm String := .app "f" [.atom "a", .atom "b"]
    let t : GroundTerm String := .app "f" [.atom "b", .atom "a"]
    s ≠ t ∧ termletSimilarity 3 s t = 2 ∧
      termletSimilarity 3 s s = 2 ∧ termletSimilarity 3 t t = 2 := by
  have hst : termletSimilarityNat 3 (.app "f" [.atom "a", .atom "b"])
      (.app "f" [.atom "b", .atom "a"]) = 2 := by decide
  have hss : termletSimilarityNat 3 (.app "f" [.atom "a", .atom "b"])
      (.app "f" [.atom "a", .atom "b"]) = 2 := by decide
  have htt : termletSimilarityNat 3 (.app "f" [.atom "b", .atom "a"])
      (.app "f" [.atom "b", .atom "a"]) = 2 := by decide
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [termletSimilarity_def, hst, hss, htt]

/-- Unary chain of length `n` over functor `"f"` ending in atom `a`. -/
def unaryChain : ℕ → String → GroundTerm String
  | 0, a => .atom a
  | n + 1, a => .app "f" [unaryChain n a]

theorem unaryChain_nodeCount (n : ℕ) (a : String) : (unaryChain n a).nodeCount = n + 1 := by
  induction n with | zero => rfl | succ n ih => simp [unaryChain, ih]; omega

private theorem isSubterm_eq_or_subterm_of_app_singleton {Sym : Type u} (g : Sym)
    (u w : GroundTerm Sym) : w.IsSubterm (.app g [u]) ↔ w = .app g [u] ∨ w.IsSubterm u := by
  rw [GroundTerm.isSubterm_app_iff]; simp

private theorem occurrences_app_singleton_eq {Sym : Type u} [DecidableEq Sym]
    (g : Sym) (u w : GroundTerm Sym) (hw : w.nodeCount ≤ u.nodeCount) :
    GroundTerm.occurrences w (.app g [u]) = GroundTerm.occurrences w u := by
  rw [GroundTerm.occurrences_app]
  have hneq : w ≠ .app g [u] := fun heq => by
    have hnc := congrArg GroundTerm.nodeCount heq; rw [GroundTerm.nodeCount_app] at hnc; simp at hnc
    omega
  simp [hneq]

private theorem termletSimilarityNat_app_singleton_eq {maxTS : ℕ}
    (g₁ g₂ : String) (u : GroundTerm String) (hgt : maxTS < u.nodeCount + 1) :
    termletSimilarityNat maxTS (.app g₁ [u]) (.app g₂ [u]) =
      termletSimilarityNat maxTS u u := by
  rw [termletSimilarityNat_eq_sum_inter, termletSimilarityNat_eq_sum_inter]
  have hu_sub : ∀ g, u.subtermsFinset ⊆ (GroundTerm.app g [u]).subtermsFinset := fun g w hw => by
    rw [GroundTerm.mem_subtermsFinset_iff] at hw ⊢
    exact (isSubterm_eq_or_subterm_of_app_singleton g u w).mpr (.inr hw)
  have hinter : u.subtermsFinset ∩ u.subtermsFinset ⊆
      (GroundTerm.app g₁ [u]).subtermsFinset ∩ (GroundTerm.app g₂ [u]).subtermsFinset :=
    Finset.inter_subset_inter (hu_sub g₁) (hu_sub g₂)
  rw [← Finset.sum_subset hinter]
  · refine Finset.sum_congr rfl fun w hw => ?_; rw [Finset.inter_self] at hw
    have hnc := (GroundTerm.mem_subtermsFinset_iff.mp hw).nodeCount_le
    rw [occurrences_app_singleton_eq g₁ u w hnc, occurrences_app_singleton_eq g₂ u w hnc]
  · intro w hw hnot; rw [Finset.inter_self] at hnot
    split_ifs with hwt
    · have hw₁ := (Finset.mem_inter.mp hw).1
      rw [GroundTerm.mem_subtermsFinset_iff, isSubterm_eq_or_subterm_of_app_singleton] at hw₁
      rcases hw₁ with rfl | hwu
      · have := (GroundTerm.app g₁ [u]).nodeCount_le_subtermWeight
        have : (GroundTerm.app g₁ [u]).nodeCount = 1 + u.nodeCount := by simp
        omega
      · exact absurd (GroundTerm.mem_subtermsFinset_iff.mpr hwu) hnot
    · rfl

/-- For every `maxTS : ℕ`, `termletSimilarity maxTS` fails to separate `g(u)` and `h(u)` when `u`
is a sufficiently deep unary chain. -/
theorem termletSimilarity_not_separating (maxTS : ℕ) :
    let u : GroundTerm String := unaryChain maxTS "a"
    let s : GroundTerm String := .app "g" [u]
    let t : GroundTerm String := .app "h" [u]
    s ≠ t ∧ termletSimilarity maxTS s t = termletSimilarity maxTS s s ∧
      termletSimilarity maxTS s t = termletSimilarity maxTS t t := by
  dsimp only
  have hgt : maxTS < (unaryChain maxTS "a").nodeCount + 1 := by rw [unaryChain_nodeCount]; omega
  have hus := termletSimilarityNat_app_singleton_eq "g" "h" (unaryChain maxTS "a") hgt
  have hss := termletSimilarityNat_app_singleton_eq "g" "g" (unaryChain maxTS "a") hgt
  have htt := termletSimilarityNat_app_singleton_eq "h" "h" (unaryChain maxTS "a") hgt
  refine ⟨fun h => absurd (GroundTerm.app.inj h).1 (by decide), ?_, ?_⟩ <;>
    rw [termletSimilarity_def, termletSimilarity_def, hus]
  exacts [congrArg Nat.cast hss.symm, congrArg Nat.cast htt.symm]

theorem termletSimilarity_no_metricSpace (maxTS : ℕ) (φ : ℝ → ℝ → ℝ → ℝ)
    (M : MetricSpace (GroundTerm String)) (hdist : ∀ x y, @dist (GroundTerm String) M.toDist x y =
      φ (termletSimilarity maxTS x y) (termletSimilarity maxTS x x)
        (termletSimilarity maxTS y y)) : False := by
  obtain ⟨hne, hss, htt⟩ := termletSimilarity_not_separating maxTS
  exact not_metricSpace_factor_sim (termletSimilarity maxTS) hne hss htt φ M hdist

/-- `mockSimilarity` fails to separate distinct atoms `"a"` and `"b"`. -/
theorem mockSimilarity_not_separating :
    let s : GroundTerm String := .atom "a"
    let t : GroundTerm String := .atom "b"
    s ≠ t ∧ mockSimilarity s t = mockSimilarity s s ∧
      mockSimilarity s t = mockSimilarity t t := ⟨by decide, rfl, rfl⟩

theorem mockSimilarity_no_metricSpace (φ : ℝ → ℝ → ℝ → ℝ) (M : MetricSpace (GroundTerm String))
    (hdist : ∀ x y, @dist (GroundTerm String) M.toDist x y =
      φ (mockSimilarity x y) (mockSimilarity x x) (mockSimilarity y y)) : False := by
  obtain ⟨hne, hss, htt⟩ := mockSimilarity_not_separating
  exact not_metricSpace_factor_sim mockSimilarity hne hss htt φ M hdist

private theorem rawSharedPaths_unaryChain_self (n : ℕ) (a : String) :
    rawSharedPaths (unaryChain n a) (unaryChain n a) = {List.replicate n "f" ++ [a]} := by
  induction n with
  | zero => simp [unaryChain]
  | succ n ih =>
    rw [unaryChain, rawSharedPaths_def]
    simp [GroundTerm.isAtom_app, GroundTerm.rootSym_app, GroundTerm.args_app, ih,
      List.replicate_succ]

theorem sharedPathSimilarity_unaryChain_self (n : ℕ) (a : String) :
    sharedPathSimilarity (unaryChain n a) (unaryChain n a) = (n : ℝ) + 1 := by
  rw [sharedPathSimilarity_def, rawSharedPaths_unaryChain_self, Finset.sum_singleton,
    List.length_append, List.length_replicate, List.length_singleton]; norm_num

theorem sharedPathSimilarity_gt_one : ∃ s : GroundTerm String, 1 < sharedPathSimilarity s s := by
  refine ⟨unaryChain 1 "a", ?_⟩; rw [sharedPathSimilarity_unaryChain_self]; norm_num

theorem sharedPathSimilarity_unbounded (B : ℝ) :
    ∃ s : GroundTerm String, B < sharedPathSimilarity s s := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨unaryChain n "a", ?_⟩; rw [sharedPathSimilarity_unaryChain_self]; linarith

private theorem occurrences_atom_replicate (k : ℕ) (f a : String) (hne : a ≠ f) :
    GroundTerm.occurrences (GroundTerm.atom a) (.app f (List.replicate k (.atom a))) = k := by
  rw [GroundTerm.occurrences_app]
  have hne_app : GroundTerm.atom a ≠ .app f (List.replicate k (.atom a)) := fun heq =>
    hne (GroundTerm.app.inj heq).1
  simp only [hne_app, ↓reduceIte, zero_add]
  induction k with | zero => simp | succ k => simp [List.replicate_succ, Nat.add_comm]

theorem termletSimilarity_unbounded {maxTS : ℕ} (hmax : 1 ≤ maxTS) (B : ℝ) :
    ∃ s : GroundTerm String, B < termletSimilarity maxTS s s := by
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let s : GroundTerm String := .app "f" (List.replicate (k + 1) (.atom "a"))
  refine ⟨s, ?_⟩
  have hle : ((k + 1 : ℕ) : ℝ) ≤ termletSimilarity maxTS s s := by
    rw [termletSimilarity_def, termletSimilarityNat_eq_sum_inter, Finset.inter_self]
    have hmem : GroundTerm.atom "a" ∈ s.subtermsFinset := by
      rw [GroundTerm.mem_subtermsFinset_iff]
      exact GroundTerm.isSubterm_of_mem_args (by simp [s, List.mem_replicate])
    have hterm := Finset.single_le_sum (f := fun t => if t.subtermWeight ≤ maxTS then
      GroundTerm.occurrences t s * GroundTerm.occurrences t s * t.subtermWeight else 0)
      (fun _ _ => Nat.zero_le _) hmem
    simp only [GroundTerm.subtermWeight_atom, hmax, ↓reduceIte, s,
      occurrences_atom_replicate (k + 1) "f" "a" (by decide), mul_one] at hterm
    exact_mod_cast (Nat.le_mul_self (k + 1)).trans hterm
  push_cast at hle; linarith

theorem termletSimilarity_gt_one {maxTS : ℕ} (hmax : 1 ≤ maxTS) :
    ∃ s : GroundTerm String, 1 < termletSimilarity maxTS s s := termletSimilarity_unbounded hmax 1

end NonMetricityAndBoundsWitnesses

end Papers.arxiv_2208_03093
