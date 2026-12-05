module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Naifeng Zhang, Marijn J. H.
   Heule, "Towards the shortest DRAT proof of the Pigeonhole Principle", arXiv:2207.11284,
   https://arxiv.org/abs/2207.11284. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11284.Pigeonhole
import Mathlib.Data.List.Range

/-!
# Recursive At-Most-One (AMO) Encoding and Unit-Propagation Invariant

This module defines the recursive 3-literal At-Most-One (AMO) encoding used in Section 4
(`sec:proof`) of Grosof, Zhang, and Heule (`arXiv:2207.11284`), establishes its exact Boolean
semantics (`eq:positive_outline`, `main.tex:404-425`), and proves the level-`k` AMO
unit-propagation invariant `HasLevelAMOProp`.

## Main definitions

* `Papers.arxiv_2207_11284.numAuxGroups`, `groupFirstLit`: the recursive 3-literal AMO group
  structure for `k + 1` pigeons per hole (`main.tex:521-565`).
* `Papers.arxiv_2207_11284.auxDefPos`, `auxDefClauses`, `allAuxDefClauses`: Phase-2 auxiliary
  variable definition clauses (`main.tex:556-565`).
* `Papers.arxiv_2207_11284.nonFinalDerivedClauses`, `finalGroupClauses`,
  `derivedClausesPerHole`, `allDerivedClauses`, `groupClausesPerHole`: Phase-3 derived pairwise
  clauses (`main.tex:580-591`, `735-748`).
* `Papers.arxiv_2207_11284.amoIterClauses`, `iterLevels`, `amoDRATProof`: the full DRAT proof
  construction.
* `Papers.arxiv_2207_11284.LiteralsExactlyOne`, `LiteralsAtMostOne`: literal-list cardinality
  semantics.

## Main results

* `Papers.arxiv_2207_11284.eval_nonFinalGroupClauses_iff`: the 7 clauses of a non-final group
  encode that exactly one of `{l₁, l₂, l₃, y_{gh}}` holds (`main.tex:420-425`).
* `Papers.arxiv_2207_11284.eval_amoDecompStep_iff`: semantic equivalence of one recursive AMO
  decomposition step (`eq:positive_outline`, `main.tex:404-418`).
* `Papers.arxiv_2207_11284.hasLevelAMOProp_of_amoGroupClauses`: unit propagation on the level-`k`
  recursive AMO clauses forces `¬x(k, b, h)` for all `b ≠ a` whenever `+x(k, a, h)` is forced.
* `Papers.arxiv_2207_11284.length_finalGroupClauses`: exact final-group clause count for `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2207_11284

open Cslib.Logic.PL

/-! ### Recursive AMO Group Structure and Clauses (`main.tex:521-591`) -/

/-- Number of non-final groups (and hence auxiliary variables `y(k, g, h)`) per hole at level `k`:
`⌊k / 2⌋ - 1` (which is `0` for `k ≤ 3`). -/
@[expose] def numAuxGroups (k : ℕ) : ℕ := k / 2 - 1

/-- The first literal of group `g` for hole `h` at level `k`: `+x(k, 0, h)` for group `0`, and
`¬y(k, g - 1, h)` for `g ≥ 1`. -/
@[expose] def groupFirstLit (k g h : ℕ) : Literal PHPVar :=
  match g with
  | 0 => (.x k 0 h, true)
  | g' + 1 => (.y k g' h, false)

@[simp] theorem groupFirstLit_zero (k h : ℕ) : groupFirstLit k 0 h = (.x k 0 h, true) := rfl

@[simp] theorem groupFirstLit_succ (k g h : ℕ) :
    groupFirstLit k (g + 1) h = (.y k g h, false) := rfl

/-- Clause (8) of `arXiv:2207.11284` (`eq:positive`): `y'_{gh} ∨ l₁ ∨ l₂ ∨ l₃`. -/
@[expose] def auxDefPos (k g h : ℕ) : Clause PHPVar :=
  [(.y k g h, true), groupFirstLit k g h, (.x k (2 * g + 1) h, true), (.x k (2 * g + 2) h, true)]

/-- The 4 definition clauses introducing auxiliary variable `y(k, g, h)` (`main.tex:556-565`). -/
@[expose] def auxDefClauses (k g h : ℕ) : CNF PHPVar :=
  [ auxDefPos k g h,
    [(.y k g h, false), (groupFirstLit k g h).negate],
    [(.y k g h, false), (.x k (2 * g + 1) h, false)],
    [(.y k g h, false), (.x k (2 * g + 2) h, false)] ]

/-- All Phase-2 auxiliary variable definition clauses at level `k`, ordered by hole `h` and
increasing group index `g = 0, ..., numAuxGroups k - 1`. -/
@[expose] def allAuxDefClauses (k : ℕ) : CNF PHPVar :=
  (List.range k).flatMap fun h ↦
    (List.range (numAuxGroups k)).flatMap fun g ↦ auxDefClauses k g h

/-- The 3 derived pairwise clauses for non-final group `g` at level `k`, hole `h`
(`main.tex:581-591`, with `l₁` negated in all cases, including `¬x'_{0h}` for `g = 0`). -/
@[expose] def nonFinalDerivedClauses (k g h : ℕ) : CNF PHPVar :=
  [ [(.x k (2 * g + 1) h, false), (groupFirstLit k g h).negate],
    [(.x k (2 * g + 2) h, false), (groupFirstLit k g h).negate],
    [(.x k (2 * g + 2) h, false), (.x k (2 * g + 1) h, false)] ]

/-- The derived pairwise clauses for the final group at level `k`, hole `h`:
* for `k = 1`: 1 clause `[¬x(1, 1, h), ¬x(1, 0, h)]`;
* for `k ≥ 2` even: 3 pairwise clauses on `[l₁, x(k, 2*gf+1, h), x(k, 2*gf+2, h)]`;
* for `k ≥ 2` odd: 6 pairwise clauses on `[l₁, x(k, 2*gf+1, h), x(k, 2*gf+2, h), x(k, 2*gf+3, h)]`.
-/
@[expose] def finalGroupClauses (k h : ℕ) : CNF PHPVar :=
  if k = 0 then []
  else if k = 1 then
    [ [(.x 1 1 h, false), (.x 1 0 h, false)] ]
  else
    let gf := numAuxGroups k
    let p₀ := 2 * gf + 1
    let l₁ := groupFirstLit k gf h
    if k % 2 = 0 then
      [ [(.x k p₀ h, false), l₁.negate],
        [(.x k (p₀ + 1) h, false), l₁.negate],
        [(.x k (p₀ + 1) h, false), (.x k p₀ h, false)] ]
    else
      [ [(.x k p₀ h, false), l₁.negate],
        [(.x k (p₀ + 1) h, false), l₁.negate],
        [(.x k (p₀ + 2) h, false), l₁.negate],
        [(.x k (p₀ + 1) h, false), (.x k p₀ h, false)],
        [(.x k (p₀ + 2) h, false), (.x k p₀ h, false)],
        [(.x k (p₀ + 2) h, false), (.x k (p₀ + 1) h, false)] ]

/-- All Phase-3 derived clauses for a single hole `h` at level `k`. -/
@[expose] def derivedClausesPerHole (k h : ℕ) : CNF PHPVar :=
  ((List.range (numAuxGroups k)).flatMap fun g ↦ nonFinalDerivedClauses k g h) ++
    finalGroupClauses k h

/-- All Phase-3 derived clauses across all holes `h < k` at level `k`. -/
@[expose] def allDerivedClauses (k : ℕ) : CNF PHPVar :=
  (List.range k).flatMap (derivedClausesPerHole k)

/-- All group clauses (Phase 2 auxiliary definitions + Phase 3 derived clauses) for a single hole
`h` at level `k`. -/
@[expose] def groupClausesPerHole (k h : ℕ) : CNF PHPVar :=
  ((List.range (numAuxGroups k)).flatMap fun g ↦ auxDefClauses k g h) ++
    derivedClausesPerHole k h

/-- All clauses added in iteration `k` of Grosof–Zhang–Heule's DRAT proof:
Phase 1 (`allBaseDefClausesOpt k`), Phase 2 (`allAuxDefClauses k`),
Phase 3 (`allDerivedClauses k`), and Phase 4 (`allLevelPigeonClauses k`). -/
@[expose] def amoIterClauses (k : ℕ) : CNF PHPVar :=
  allBaseDefClausesOpt k ++ allAuxDefClauses k ++ allDerivedClauses k ++ allLevelPigeonClauses k

/-- The sequence of recursion levels `n - 1, n - 2, ..., 1` executed in the proof. -/
@[expose] def iterLevels (n : ℕ) : List ℕ :=
  ((List.range (n - 1)).reverse).map (· + 1)

/-- The complete Grosof–Zhang–Heule DRAT proof of unsatisfiability of `phpCNF n`
(`main.tex:447-465`, `758-762`): iterations `k = n - 1` down to `1`, followed by the empty clause
`[]`. -/
@[expose] def amoDRATProof (n : ℕ) : List (DRATStep PHPVar) :=
  dratAddClauses ((iterLevels n).flatMap amoIterClauses ++ [[]])

/-! ### Semantic Verification of the Recursive AMO Decomposition (`main.tex:404-425`) -/

/-- Exact-one predicate on a list of literals: exactly one position evaluates to `true`. -/
@[expose] def LiteralsExactlyOne {V : Type*} (σ : V → Bool) (ls : List (Literal V)) : Prop :=
  (ls.countP (Literal.eval σ)) = 1

/-- At-most-one predicate on a list of literals: at most one position evaluates to `true`. -/
@[expose] def LiteralsAtMostOne {V : Type*} (σ : V → Bool) (ls : List (Literal V)) : Prop :=
  (ls.countP (Literal.eval σ)) ≤ 1

/-- **Exactly-one characterization of a non-final group** (`main.tex:420-425`): the 7 clauses
`auxDefClauses k g h ++ nonFinalDerivedClauses k g h` hold under `σ` if and only if exactly one
of `[(y k g h, true), groupFirstLit k g h, (x k (2g+1) h, true), (x k (2g+2) h, true)]` holds
under `σ`. -/
theorem eval_nonFinalGroupClauses_iff (σ : PHPVar → Bool) (k g h : ℕ) :
    (auxDefClauses k g h ++ nonFinalDerivedClauses k g h).eval σ = true ↔
      LiteralsExactlyOne σ
        [(.y k g h, true), groupFirstLit k g h,
          (.x k (2 * g + 1) h, true), (.x k (2 * g + 2) h, true)] := by
  simp only [auxDefClauses, auxDefPos, nonFinalDerivedClauses, LiteralsExactlyOne,
    CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false,
    Literal.eval_negate, Literal.eval_mk, List.countP_cons, List.countP_nil,
    beq_true, beq_false]
  rcases Bool.eq_false_or_eq_true (σ (.y k g h)) with hy | hy <;>
    rcases Bool.eq_false_or_eq_true (Literal.eval σ (groupFirstLit k g h)) with hl1 | hl1 <;>
    rcases Bool.eq_false_or_eq_true (σ (.x k (2 * g + 1) h)) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (σ (.x k (2 * g + 2) h)) with hx2 | hx2 <;>
    simp [hy, hl1, hx1, hx2]

/-- **Recursive AMO decomposition equivalence** (`eq:positive_outline`, `main.tex:404-418`):
for any three literals `l₁, l₂, l₃`, remaining literals `rest`, and fresh variable `y` not
occurring in `l₁, l₂, l₃, rest`, there exists a Boolean value `b` for `y` satisfying the 7
decomposition clauses together with `AMO(¬y :: rest)` if and only if
`AMO(l₁ :: l₂ :: l₃ :: rest)` holds. -/
theorem eval_amoDecompStep_iff {V : Type*} [DecidableEq V] (σ : V → Bool)
    (y : V) (l₁ l₂ l₃ : Literal V) (rest : List (Literal V))
    (hy₁ : l₁.1 ≠ y) (hy₂ : l₂.1 ≠ y) (hy₃ : l₃.1 ≠ y)
    (hyrest : ∀ l ∈ rest, l.1 ≠ y) :
    (∃ b : Bool,
      let σ' := Function.update σ y b
      CNF.eval σ'
        [ [(y, true), l₁, l₂, l₃],
          [(y, false), l₁.negate], [(y, false), l₂.negate], [(y, false), l₃.negate],
          [l₂.negate, l₁.negate], [l₃.negate, l₁.negate], [l₃.negate, l₂.negate] ] = true ∧
        LiteralsAtMostOne σ' ((y, false) :: rest)) ↔
      LiteralsAtMostOne σ (l₁ :: l₂ :: l₃ :: rest) := by
  have hupd : ∀ (b : Bool) (l : Literal V), l.1 ≠ y →
      Literal.eval (Function.update σ y b) l = Literal.eval σ l := by
    intro b l hne
    simp [Literal.eval, Function.update_of_ne hne]
  have hcount : ∀ (b : Bool),
      rest.countP (Literal.eval (Function.update σ y b)) = rest.countP (Literal.eval σ) := by
    intro b
    refine List.countP_congr fun l hl ↦ ?_
    simp [hupd b l (hyrest l hl)]
  simp only [LiteralsAtMostOne, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate,
    List.countP_cons]
  constructor
  · rintro ⟨b, h7, hrest⟩
    rw [hupd b l₁ hy₁, hupd b l₂ hy₂, hupd b l₃ hy₃] at h7
    rw [hcount b] at hrest
    simp only [Literal.eval_mk, Function.update_self] at h7 hrest
    generalize Literal.eval σ l₁ = b₁ at h7 ⊢
    generalize Literal.eval σ l₂ = b₂ at h7 ⊢
    generalize Literal.eval σ l₃ = b₃ at h7 ⊢
    generalize rest.countP (Literal.eval σ) = c at hrest ⊢
    cases b <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at h7 hrest ⊢ <;> omega
  · intro hamo
    refine ⟨!(Literal.eval σ l₁ || Literal.eval σ l₂ || Literal.eval σ l₃), ?_, ?_⟩
    · rw [hupd _ l₁ hy₁, hupd _ l₂ hy₂, hupd _ l₃ hy₃]
      simp only [Literal.eval_mk, Function.update_self]
      generalize Literal.eval σ l₁ = b₁ at hamo ⊢
      generalize Literal.eval σ l₂ = b₂ at hamo ⊢
      generalize Literal.eval σ l₃ = b₃ at hamo ⊢
      generalize rest.countP (Literal.eval σ) = c at hamo
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hamo ⊢
    · rw [hcount]
      simp only [Literal.eval_mk, Function.update_self]
      generalize Literal.eval σ l₁ = b₁ at hamo ⊢
      generalize Literal.eval σ l₂ = b₂ at hamo ⊢
      generalize Literal.eval σ l₃ = b₃ at hamo ⊢
      generalize rest.countP (Literal.eval σ) = c at hamo ⊢
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hamo ⊢ <;> omega

/-! ### Level-`k` AMO Unit-Propagation Invariant (`hasLevelAMOProp_of_amoGroupClauses`) -/

/-- The group index (`0 ≤ g ≤ numAuxGroups k`) containing pigeon `a ≤ k` at level `k ≥ 2`. -/
private def pigeonGroup (k a : ℕ) : ℕ := min (numAuxGroups k) ((a - 1) / 2)

/-- Helper: if all pairwise clauses `[¬x_q, ¬x_p]` (`p < q`) hold for every pair in a group
containing both `a` and `b`, then `+x_a` forces `¬x_b`. -/
private theorem neg_of_pair_mem {φ : CNF PHPVar} {k h a b : ℕ}
    (hno : [] ∉ φ.unitPropagate) (hab : a ≠ b) (ha_tr : (.x k a h, true) ∈ φ.unitTrail)
    (hpairs : ∀ p q, p < q → (p = a ∧ q = b ∨ p = b ∧ q = a) →
      [(.x k q h, false), (.x k p h, false)] ∈ φ) :
    (.x k b h, false) ∈ φ.unitTrail := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mem_unitTrail_of_pair_right (hpairs a b hlt (Or.inl ⟨rfl, rfl⟩)) ha_tr hno
  · exact mem_unitTrail_of_pair_left (hpairs b a hgt (Or.inr ⟨rfl, rfl⟩)) ha_tr hno

/-- After adding `allAuxDefClauses k` and `allDerivedClauses k` (`k ≥ 1`), the formula satisfies
`HasLevelAMOProp F k`. -/
theorem hasLevelAMOProp_of_amoGroupClauses {F : CNF PHPVar} {k : ℕ} (hk : 1 ≤ k)
    (haux : ∀ c ∈ allAuxDefClauses k, c ∈ F)
    (hder : ∀ c ∈ allDerivedClauses k, c ∈ F) :
    HasLevelAMOProp F k := by
  intro φ hFφ hno h hh a ha b hb hab ha_tr
  have haux_mem : ∀ g < numAuxGroups k, ∀ c ∈ auxDefClauses k g h, c ∈ φ := fun g hg c hc ↦
    hFφ c (haux c (List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
      List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hc⟩⟩))
  have hnf_mem : ∀ g < numAuxGroups k, ∀ c ∈ nonFinalDerivedClauses k g h, c ∈ φ :=
    fun g hg c hc ↦ hFφ c (hder c (List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hc⟩)⟩))
  have hfin_mem : ∀ c ∈ finalGroupClauses k h, c ∈ φ := fun c hc ↦
    hFφ c (hder c (List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
      List.mem_append_right _ hc⟩))
  -- Special case `k = 1`
  by_cases hk1 : k = 1
  · subst hk1
    refine neg_of_pair_mem hno hab ha_tr fun p q hpq hcases ↦ ?_
    have hp0 : p = 0 := by omega
    have hq1 : q = 1 := by omega
    subst hp0 hq1
    exact hfin_mem _ (by simp [finalGroupClauses])
  have hk0 : k ≠ 0 := by omega
  have hgf_eq : numAuxGroups k = k / 2 - 1 := rfl
  -- Downward propagation: `+y(k, f, h)` forces `¬x(k, q, h)` for all `q ≤ 2*f + 2`.
  have hdown : ∀ f < numAuxGroups k, (.y k f h, true) ∈ φ.unitTrail →
      ∀ q ≤ 2 * f + 2, (.x k q h, false) ∈ φ.unitTrail := by
    intro f
    induction f with
    | zero =>
      intro h0 hy0 q hq
      have c0 : [(.y k 0 h, false), (.x k 0 h, false)] ∈ φ :=
        haux_mem 0 h0 _ (by simp [auxDefClauses, groupFirstLit, Std.Sat.Literal.negate])
      have c1 : [(.y k 0 h, false), (.x k 1 h, false)] ∈ φ :=
        haux_mem 0 h0 _ (by simp [auxDefClauses])
      have c2 : [(.y k 0 h, false), (.x k 2 h, false)] ∈ φ :=
        haux_mem 0 h0 _ (by simp [auxDefClauses])
      have h0' : (.x k 0 h, false) ∈ φ.unitTrail := mem_unitTrail_of_pair_left c0 hy0 hno
      have h1' : (.x k 1 h, false) ∈ φ.unitTrail := mem_unitTrail_of_pair_left c1 hy0 hno
      have h2' : (.x k 2 h, false) ∈ φ.unitTrail := mem_unitTrail_of_pair_left c2 hy0 hno
      have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    | succ f' ih =>
      intro hlt hy q hq
      have cy : [(.y k (f' + 1) h, false), (.y k f' h, true)] ∈ φ :=
        haux_mem (f' + 1) hlt _ (by simp [auxDefClauses, groupFirstLit, Std.Sat.Literal.negate])
      have c1 : [(.y k (f' + 1) h, false), (.x k (2 * (f' + 1) + 1) h, false)] ∈ φ :=
        haux_mem (f' + 1) hlt _ (by simp [auxDefClauses])
      have c2 : [(.y k (f' + 1) h, false), (.x k (2 * (f' + 1) + 2) h, false)] ∈ φ :=
        haux_mem (f' + 1) hlt _ (by simp [auxDefClauses])
      have hy' : (.y k f' h, true) ∈ φ.unitTrail := mem_unitTrail_of_pair_left cy hy hno
      have h1' : (.x k (2 * (f' + 1) + 1) h, false) ∈ φ.unitTrail :=
        mem_unitTrail_of_pair_left c1 hy hno
      have h2' : (.x k (2 * (f' + 1) + 2) h, false) ∈ φ.unitTrail :=
        mem_unitTrail_of_pair_left c2 hy hno
      by_cases hle : q ≤ 2 * f' + 2
      · exact ih (by omega) hy' q hle
      · have : q = 2 * (f' + 1) + 1 ∨ q = 2 * (f' + 1) + 2 := by omega
        rcases this with rfl | rfl <;> assumption
  -- Every `q ≤ k` in group `g > 0` has the derived clause `[¬x(k, q, h), +y(k, g-1, h)] ∈ φ`.
  have hmem_xy : ∀ g, 1 ≤ g → g ≤ numAuxGroups k → ∀ q ≤ k, pigeonGroup k q = g →
      [(.x k q h, false), (.y k (g - 1) h, true)] ∈ φ := by
    intro g hg1 hgle q hqk hpg
    obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    have hsub : g' + 1 - 1 = g' := Nat.add_sub_cancel g' 1
    rw [hsub]
    have hfl : (groupFirstLit k (g' + 1) h).negate = (.y k g' h, true) := rfl
    by_cases hlt : g' + 1 < numAuxGroups k
    · have hq2 : q = 2 * (g' + 1) + 1 ∨ q = 2 * (g' + 1) + 2 := by
        unfold pigeonGroup at hpg; omega
      rcases hq2 with rfl | rfl
      · rw [← hfl]; exact hnf_mem (g' + 1) hlt _ (by simp [nonFinalDerivedClauses])
      · rw [← hfl]; exact hnf_mem (g' + 1) hlt _ (by simp [nonFinalDerivedClauses])
    · have hgeq : numAuxGroups k = g' + 1 := by omega
      have hqlow : 2 * (g' + 1) + 1 ≤ q := by unfold pigeonGroup at hpg; omega
      by_cases heven : k % 2 = 0
      · have hq2 : q = 2 * (g' + 1) + 1 ∨ q = 2 * (g' + 1) + 2 := by omega
        rcases hq2 with rfl | rfl
        · rw [← hfl]
          exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgeq])
        · rw [← hfl]
          exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgeq])
      · have hq3 : q = 2 * (g' + 1) + 1 ∨ q = 2 * (g' + 1) + 2 ∨ q = 2 * (g' + 1) + 3 := by omega
        rcases hq3 with rfl | rfl | rfl
        · rw [← hfl]
          exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgeq])
        · rw [← hfl]
          exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgeq])
        · rw [← hfl]
          exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgeq])
  -- Upward propagation of `¬y(k, f, h)` from `f₀` up to `numAuxGroups k - 1`:
  have hup_y : ∀ f₀ < numAuxGroups k, (.y k f₀ h, false) ∈ φ.unitTrail →
      ∀ f, f₀ ≤ f → f < numAuxGroups k → (.y k f h, false) ∈ φ.unitTrail := by
    intro f₀ hf₀ hy0 f hle hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simpa using hy0
    | succ d ih =>
      have hy_prev : (.y k (f₀ + d) h, false) ∈ φ.unitTrail := ih (by omega) (by omega)
      have hc : [(.y k (f₀ + d + 1) h, false), (.y k (f₀ + d) h, true)] ∈ φ :=
        haux_mem (f₀ + d + 1) hlt _ (by simp [auxDefClauses, groupFirstLit, Std.Sat.Literal.negate])
      exact mem_unitTrail_of_pair_right hc (by simpa [Std.Sat.Literal.negate] using hy_prev) hno
  -- Compare `pigeonGroup k b` and `pigeonGroup k a`:
  have hga_le : pigeonGroup k a ≤ numAuxGroups k := Nat.min_le_left _ _
  have hgb_le : pigeonGroup k b ≤ numAuxGroups k := Nat.min_le_left _ _
  rcases lt_trichotomy (pigeonGroup k b) (pigeonGroup k a) with hlt | heq | hgt
  · -- Case 1: `pigeonGroup k b < pigeonGroup k a` (propagate down via `+y`).
    have hc := hmem_xy (pigeonGroup k a) (by omega) hga_le a ha rfl
    have hy_pos : (.y k (pigeonGroup k a - 1) h, true) ∈ φ.unitTrail :=
      mem_unitTrail_of_pair_left hc ha_tr hno
    have hb_le : b ≤ 2 * (pigeonGroup k a - 1) + 2 := by
      have hblt : (b - 1) / 2 < pigeonGroup k a := by
        have h1 : pigeonGroup k b < numAuxGroups k := by omega
        unfold pigeonGroup at h1 hlt ⊢; omega
      omega
    exact hdown (pigeonGroup k a - 1) (by omega) hy_pos b hb_le
  · -- Case 2: `pigeonGroup k b = pigeonGroup k a` (direct pairwise clause in the same group).
    refine neg_of_pair_mem hno hab ha_tr fun p q hpq hcases ↦ ?_
    have hp_le : p ≤ k := by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hq_le : q ≤ k := by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hgp : pigeonGroup k p = pigeonGroup k a := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact heq
    have hgq : pigeonGroup k q = pigeonGroup k a := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq
      · rfl
    by_cases hgalt : pigeonGroup k a < numAuxGroups k
    · rcases Nat.eq_zero_or_pos (pigeonGroup k a) with hga0 | hgapos
      · have hpg0 : pigeonGroup k p = 0 := hgp.trans hga0
        have hqg0 : pigeonGroup k q = 0 := hgq.trans hga0
        have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by unfold pigeonGroup at hpg0; omega
        have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by unfold pigeonGroup at hqg0; omega
        have hfl0 : (groupFirstLit k 0 h).negate = (.x k 0 h, false) := rfl
        have h0lt : 0 < numAuxGroups k := by omega
        rcases hp3 with rfl | rfl | rfl <;> rcases hq3 with rfl | rfl | rfl <;>
          try omega
        · rw [← hfl0]; exact hnf_mem 0 h0lt _ (by simp [nonFinalDerivedClauses])
        · rw [← hfl0]; exact hnf_mem 0 h0lt _ (by simp [nonFinalDerivedClauses])
        · exact hnf_mem 0 h0lt _ (by simp [nonFinalDerivedClauses])
      · have hp_div : (p - 1) / 2 = pigeonGroup k a := by
          unfold pigeonGroup at hgp hgalt ⊢; omega
        have hq_div : (q - 1) / 2 = pigeonGroup k a := by
          unfold pigeonGroup at hgq hgalt ⊢; omega
        have hp_eq : p = 2 * pigeonGroup k a + 1 := by omega
        have hq_eq : q = 2 * pigeonGroup k a + 2 := by omega
        rw [hp_eq, hq_eq]
        exact hnf_mem (pigeonGroup k a) hgalt _ (by simp [nonFinalDerivedClauses])
    · have hgaeq : pigeonGroup k a = numAuxGroups k := by omega
      have hgp' : pigeonGroup k p = numAuxGroups k := hgp.trans hgaeq
      have hgq' : pigeonGroup k q = numAuxGroups k := hgq.trans hgaeq
      by_cases heven : k % 2 = 0
      · rcases Nat.eq_zero_or_pos (numAuxGroups k) with hgf0 | hgfpos
        · have hfl0 : (groupFirstLit k 0 h).negate = (.x k 0 h, false) := rfl
          have hk2 : k = 2 := by omega
          have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
          have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
          rcases hp3 with rfl | rfl | rfl <;> rcases hq3 with rfl | rfl | rfl <;>
            try omega
          · rw [← hfl0]
            exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · rw [← hfl0]
            exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
        · have hp_eq : p = 2 * numAuxGroups k + 1 := by unfold pigeonGroup at hgp' hgq'; omega
          have hq_eq : q = 2 * numAuxGroups k + 2 := by unfold pigeonGroup at hgp' hgq'; omega
          rw [hp_eq, hq_eq]
          exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven])
      · rcases Nat.eq_zero_or_pos (numAuxGroups k) with hgf0 | hgfpos
        · have hfl0 : (groupFirstLit k 0 h).negate = (.x k 0 h, false) := rfl
          have hk3 : k = 3 := by omega
          have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
          have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
          rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl <;>
            try omega
          · rw [← hfl0]
            exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · rw [← hfl0]
            exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · rw [← hfl0]
            exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven, hgf0])
        · have hp3 : p = 2 * numAuxGroups k + 1 ∨ p = 2 * numAuxGroups k + 2 ∨
              p = 2 * numAuxGroups k + 3 := by unfold pigeonGroup at hgp'; omega
          have hq3 : q = 2 * numAuxGroups k + 1 ∨ q = 2 * numAuxGroups k + 2 ∨
              q = 2 * numAuxGroups k + 3 := by unfold pigeonGroup at hgq'; omega
          rcases hp3 with rfl | rfl | rfl <;> rcases hq3 with rfl | rfl | rfl <;>
            try omega
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven])
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven])
          · exact hfin_mem _ (by simp [finalGroupClauses, hk0, hk1, heven])
  · -- Case 3: `pigeonGroup k a < pigeonGroup k b` (propagate up via `¬y`).
    have hgalt : pigeonGroup k a < numAuxGroups k := by omega
    have hy_neg_ga : (.y k (pigeonGroup k a) h, false) ∈ φ.unitTrail := by
      have ha_cases : (pigeonGroup k a = 0 ∧ a = 0) ∨ a = 2 * pigeonGroup k a + 1 ∨
          a = 2 * pigeonGroup k a + 2 := by
        unfold pigeonGroup at *; omega
      rcases ha_cases with ⟨h0, rfl⟩ | h1 | h2
      · rw [h0]
        have hc : [(.y k 0 h, false), (.x k 0 h, false)] ∈ φ :=
          haux_mem 0 (by omega) _ (by simp [auxDefClauses, groupFirstLit, Std.Sat.Literal.negate])
        exact mem_unitTrail_of_pair_right hc ha_tr hno
      · have hc : [(.y k (pigeonGroup k a) h, false),
            (.x k (2 * pigeonGroup k a + 1) h, false)] ∈ φ :=
          haux_mem (pigeonGroup k a) hgalt _ (by simp [auxDefClauses])
        rw [← h1] at hc
        exact mem_unitTrail_of_pair_right hc ha_tr hno
      · have hc : [(.y k (pigeonGroup k a) h, false),
            (.x k (2 * pigeonGroup k a + 2) h, false)] ∈ φ :=
          haux_mem (pigeonGroup k a) hgalt _ (by simp [auxDefClauses])
        rw [← h2] at hc
        exact mem_unitTrail_of_pair_right hc ha_tr hno
    have hy_neg_gb : (.y k (pigeonGroup k b - 1) h, false) ∈ φ.unitTrail :=
      hup_y (pigeonGroup k a) hgalt hy_neg_ga (pigeonGroup k b - 1) (by omega) (by omega)
    have hc := hmem_xy (pigeonGroup k b) (by omega) hgb_le b hb rfl
    exact mem_unitTrail_of_pair_right hc (by simpa [Std.Sat.Literal.negate] using hy_neg_gb) hno

/-- Exact clause count of the final group at level `k ≥ 2` (`main.tex:737-745`): the final group
has `3` clauses when `k` is even and `6` clauses when `k` is odd (matching `f(k) = ⌊7k/2⌋ - 4` in
`main.tex:745`, whereas the prose of `main.tex:738-740` swapped the even/odd labels). -/
theorem length_finalGroupClauses {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (finalGroupClauses k h).length = if k % 2 = 0 then 3 else 6 := by
  unfold finalGroupClauses
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  split_ifs <;> rfl

/-! ### Structural, Membership, and Length API for the AMO Encoding -/

private theorem sum_map_const_amo {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem auxDefPos_nodup (k g h : ℕ) : (auxDefPos k g h).Nodup := by
  cases g with
  | zero =>
    simp only [auxDefPos, groupFirstLit, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, and_true, Prod.mk.injEq, PHPVar.x.injEq,
      reduceCtorEq, not_false_eq_true, true_and]
    omega
  | succ g' =>
    simp only [auxDefPos, groupFirstLit, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, and_true, Prod.mk.injEq, PHPVar.x.injEq, PHPVar.y.injEq,
      reduceCtorEq, not_false_eq_true, true_and, Bool.true_eq_false, and_false]
    omega

theorem auxDefPos_eq_list (k g h : ℕ) :
    auxDefPos k g h =
      [(.y k g h, true), groupFirstLit k g h, (.x k (2 * g + 1) h, true),
        (.x k (2 * g + 2) h, true)] := rfl

theorem mem_allAuxDefClauses_auxDefPos {k g h : ℕ} (hg : g < numAuxGroups k) (hh : h < k) :
    auxDefPos k g h ∈ allAuxDefClauses k :=
  List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
    List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, by simp [auxDefClauses]⟩⟩

private theorem mem_auxDefPos_of_x_pos {k g h r h' : ℕ} {c : Clause PHPVar}
    (hc : c ∈ auxDefClauses k g h) (hpos : (.x k r h', true) ∈ c) :
    c = auxDefPos k g h ∧ h' = h ∧
      ((g = 0 ∧ r = 0) ∨ r = 2 * g + 1 ∨ r = 2 * g + 2) := by
  simp only [auxDefClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    simp only [auxDefPos, List.mem_cons, List.not_mem_nil, or_false] at hpos
    rcases hpos with h1 | h2 | h3 | h4
    · simp at h1
    · cases g with
      | zero =>
        simp only [groupFirstLit, Prod.mk.injEq, PHPVar.x.injEq] at h2
        exact ⟨h2.1.2.2, Or.inl ⟨rfl, h2.1.2.1⟩⟩
      | succ g' => simp [groupFirstLit] at h2
    · simp only [Prod.mk.injEq, PHPVar.x.injEq] at h3
      exact ⟨h3.1.2.2, Or.inr (Or.inl h3.1.2.1)⟩
    · simp only [Prod.mk.injEq, PHPVar.x.injEq] at h4
      exact ⟨h4.1.2.2, Or.inr (Or.inr h4.1.2.1)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
    rcases hpos with h1 | h2
    · simp at h1
    · cases g <;> simp [groupFirstLit, Std.Sat.Literal.negate] at h2
  · simp at hpos
  · simp at hpos

/-- Any clause in `allAuxDefClauses k` containing `(.x k r h, true)` is `auxDefPos k g h` for
some `g < numAuxGroups k`. -/
theorem mem_allAuxDefClauses_pos_occ {k r h : ℕ} {c : Clause PHPVar}
    (hc : c ∈ allAuxDefClauses k) (hpos : (.x k r h, true) ∈ c) :
    ∃ g < numAuxGroups k, c = auxDefPos k g h := by
  obtain ⟨h', -, g', hg', hcg⟩ := by simpa [allAuxDefClauses] using hc
  have ⟨hce, hhe, _⟩ := mem_auxDefPos_of_x_pos hcg hpos
  subst hhe hce
  exact ⟨g', hg', rfl⟩

/-- No binary clause starting with `(.x k r h, false)` belongs to `allAuxDefClauses k`. -/
theorem pair_neg_notMem_allAuxDefClauses {k r h : ℕ} (v : Literal PHPVar) :
    [(.x k r h, false), v] ∉ allAuxDefClauses k := by
  intro hmem
  obtain ⟨h', -, g', -, hcg⟩ := by simpa [allAuxDefClauses] using hmem
  simp only [auxDefClauses, auxDefPos, List.mem_cons, List.not_mem_nil, or_false] at hcg
  rcases hcg with h' | h' | h' | h' <;> simp at h'

/-- No level-`k` pigeon clause belongs to `allAuxDefClauses k`. -/
theorem levelPigeonClause_notMem_allAuxDefClauses {k p : ℕ} :
    levelPigeonClause k p ∉ allAuxDefClauses k := by
  intro hmem
  obtain ⟨h', -, g', -, hcg⟩ := by simpa [allAuxDefClauses] using hmem
  have hall : ∀ l ∈ levelPigeonClause k p, l.2 = true ∧ ∃ h'', l.1 = .x k p h'' := fun l hl ↦ by
    obtain ⟨h'', -, rfl⟩ := mem_levelPigeonClause_iff.mp hl
    exact ⟨rfl, h'', rfl⟩
  simp only [auxDefClauses, auxDefPos, List.mem_cons, List.not_mem_nil, or_false] at hcg
  rcases hcg with h1 | h2 | h3 | h4
  · obtain ⟨_, _, hx⟩ := hall (.y k g' h', true) (h1 ▸ by simp)
    simp at hx
  · have := (hall (.y k g' h', false) (h2 ▸ by simp)).1; simp at this
  · have := (hall (.y k g' h', false) (h3 ▸ by simp)).1; simp at this
  · have := (hall (.y k g' h', false) (h4 ▸ by simp)).1; simp at this

private theorem validDRATSteps_auxDefClauses {F : CNF PHPVar} {k g h : ℕ}
    (hfresh : ∀ c ∈ F, ∀ b, (.y k g h, b) ∉ c) :
    ValidDRATSteps F (dratAddClauses (auxDefClauses k g h)) := by
  have hnotF : ∀ c : Clause PHPVar, (∃ b, (.y k g h, b) ∈ c) → c ∉ F :=
    fun c ⟨b, hb⟩ hcF ↦ hfresh c hcF b hb
  set l₁ := groupFirstLit k g h
  set l₂ : Literal PHPVar := (.x k (2 * g + 1) h, true)
  set l₃ : Literal PHPVar := (.x k (2 * g + 2) h, true)
  have hl1_ne_y : ∀ b, l₁ ≠ (.y k g h, b) := by
    intro b
    cases g with
    | zero => simp [l₁]
    | succ g' =>
      simp only [l₁, groupFirstLit, ne_eq, Prod.mk.injEq, PHPVar.y.injEq]
      intro h'; omega
  have hl1_neg_ne_y : ∀ b, Std.Sat.Literal.negate l₁ ≠ (.y k g h, b) := by
    intro b heq
    have := congrArg Std.Sat.Literal.negate heq
    rw [negate_negate] at this
    exact hl1_ne_y (!b) this
  have hl1_ne_l2 : Std.Sat.Literal.negate l₁ ≠ Std.Sat.Literal.negate l₂ := by
    cases g <;> simp [l₁, l₂, Std.Sat.Literal.negate]
  have hl1_ne_l3 : Std.Sat.Literal.negate l₁ ≠ Std.Sat.Literal.negate l₃ := by
    cases g <;> simp [l₁, l₃, Std.Sat.Literal.negate]
  have hl2_ne_l3 : Std.Sat.Literal.negate l₂ ≠ Std.Sat.Literal.negate l₃ := by
    simp [l₂, l₃, Std.Sat.Literal.negate]
  refine ⟨⟨hnotF _ ⟨true, by simp [auxDefPos]⟩,
    Or.inr ⟨(.y k g h, true), isRAT_of_no_neg_occ (by simp [auxDefPos])
      (fun D hD ↦ hfresh D hD false)⟩⟩, ?_⟩
  refine ⟨⟨?_, Or.inr ⟨(.y k g h, false), ⟨by simp, ?_⟩⟩⟩, ?_⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnotF _ ⟨false, by simp⟩, by simp [auxDefPos]⟩
  · intro D hD hneg
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with hDF | rfl
    · exact absurd hneg (hfresh D hDF true)
    · refine unitImplies_of_tautology (l := l₁) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [auxDefPos, l₁],
          by simpa [Std.Sat.Literal.negate] using hl1_ne_y true⟩)
      · exact mem_resolvent.mpr (Or.inl ⟨by simp [l₁], hl1_neg_ne_y false⟩)
  refine ⟨⟨?_, Or.inr ⟨(.y k g h, false), ⟨by simp, ?_⟩⟩⟩, ?_⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨hnotF _ ⟨false, by simp⟩, by simp [auxDefPos]⟩, ?_⟩
    intro heq
    simp only [List.cons.injEq, true_and] at heq
    exact hl1_ne_l2 heq.1.symm
  · intro D hD hneg
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with (hDF | rfl) | rfl
    · exact absurd hneg (hfresh D hDF true)
    · refine unitImplies_of_tautology (l := l₂) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [auxDefPos, l₂],
          by simp [l₂, Std.Sat.Literal.negate]⟩)
      · exact mem_resolvent.mpr (Or.inl ⟨by simp [l₂, Std.Sat.Literal.negate],
          by simp [l₂, Std.Sat.Literal.negate]⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
      rcases hneg with h1 | h2
      · simp [Std.Sat.Literal.negate] at h1
      · exact absurd h2.symm (hl1_neg_ne_y true)
  refine ⟨⟨?_, Or.inr ⟨(.y k g h, false), ⟨by simp, ?_⟩⟩⟩, trivial⟩
  · simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨⟨hnotF _ ⟨false, by simp⟩, by simp [auxDefPos]⟩, ?_⟩, ?_⟩
    · intro heq; simp only [List.cons.injEq, true_and] at heq; exact hl1_ne_l3 heq.1.symm
    · intro heq; simp only [List.cons.injEq, true_and] at heq; exact hl2_ne_l3 heq.1.symm
  · intro D hD hneg
    simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton] at hD
    rcases hD with ((hDF | rfl) | rfl) | rfl
    · exact absurd hneg (hfresh D hDF true)
    · refine unitImplies_of_tautology (l := l₃) ?_ ?_
      · exact mem_resolvent.mpr (Or.inr ⟨by simp [auxDefPos, l₃],
          by simp [l₃, Std.Sat.Literal.negate]⟩)
      · exact mem_resolvent.mpr (Or.inl ⟨by simp [l₃, Std.Sat.Literal.negate],
          by simp [l₃, Std.Sat.Literal.negate]⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
      rcases hneg with h1 | h2
      · simp [Std.Sat.Literal.negate] at h1
      · exact absurd h2.symm (hl1_neg_ne_y true)
    · simp [Std.Sat.Literal.negate] at hneg

private theorem auxDef_y_le {k g h g' h' : ℕ} {c : Clause PHPVar}
    (hc : c ∈ auxDefClauses k g h) {b : Bool} (hm : (.y k g' h', b) ∈ c) :
    h' = h ∧ g' ≤ g := by
  simp only [auxDefClauses, auxDefPos, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with h1 | h2 | h3 | h4
    · simp only [Prod.mk.injEq, PHPVar.y.injEq] at h1
      exact ⟨h1.1.2.2, le_of_eq h1.1.2.1⟩
    · cases g with
      | zero => simp [groupFirstLit] at h2
      | succ g₀ =>
        simp only [groupFirstLit, Prod.mk.injEq, PHPVar.y.injEq] at h2
        exact ⟨h2.1.2.2, by omega⟩
    · simp at h3
    · simp at h4
  · rcases hm with h1 | h2
    · simp only [Prod.mk.injEq, PHPVar.y.injEq] at h1
      exact ⟨h1.1.2.2, le_of_eq h1.1.2.1⟩
    · cases g with
      | zero => simp [groupFirstLit, Std.Sat.Literal.negate] at h2
      | succ g₀ =>
        simp only [groupFirstLit, Std.Sat.Literal.negate, Prod.mk.injEq, PHPVar.y.injEq] at h2
        exact ⟨h2.1.2.2, by omega⟩
  · rcases hm with h1 | h2
    · simp only [Prod.mk.injEq, PHPVar.y.injEq] at h1
      exact ⟨h1.1.2.2, le_of_eq h1.1.2.1⟩
    · simp at h2
  · rcases hm with h1 | h2
    · simp only [Prod.mk.injEq, PHPVar.y.injEq] at h1
      exact ⟨h1.1.2.2, le_of_eq h1.1.2.1⟩
    · simp at h2

/-- Adding all Phase-2 auxiliary variable definitions `allAuxDefClauses k` to a formula `F` with no
level-`k` `y`-variables is a valid DRAT step sequence (`main.tex:521-568`). -/
theorem validDRATSteps_allAuxDefClauses {F : CNF PHPVar} {k : ℕ}
    (hnoY : ∀ c ∈ F, ∀ g h b, (.y k g h, b) ∉ c) :
    ValidDRATSteps F (dratAddClauses (allAuxDefClauses k)) := by
  have hhole : ∀ (h : ℕ) (G : CNF PHPVar),
      (∀ c ∈ G, ∀ g b, (.y k g h, b) ∉ c) →
      ValidDRATSteps G (dratAddClauses
        ((List.range (numAuxGroups k)).flatMap fun g ↦ auxDefClauses k g h)) := by
    intro h
    have hstep : ∀ (m : ℕ) (G : CNF PHPVar),
        (∀ c ∈ G, ∀ g < m, ∀ b, (.y k g h, b) ∉ c) →
        ValidDRATSteps G (dratAddClauses
          ((List.range m).flatMap fun g ↦ auxDefClauses k g h)) := by
      intro m
      induction m with
      | zero => intro _ _; trivial
      | succ m ih =>
        intro G hG
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dratAddClauses_append]
        refine validDRATSteps_append
          (ih G fun c hc g hg b ↦ hG c hc g (by omega) b) ?_
        rw [foldl_apply_dratAddClauses]
        refine validDRATSteps_auxDefClauses fun c hc b hm ↦ ?_
        rcases List.mem_append.mp hc with hcG | hcr
        · exact hG c hcG m (Nat.lt_succ_self m) b hm
        · obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hcr
          have hlt : g < m := List.mem_range.mp hg
          have hle : m ≤ g := (auxDef_y_le hcg hm).2
          omega
    intro G hG
    exact hstep (numAuxGroups k) G (fun c hc g _ b ↦ hG c hc g b)
  have hall : ∀ (hs : List ℕ) (G : CNF PHPVar), hs.Nodup →
      (∀ h ∈ hs, ∀ c ∈ G, ∀ g b, (.y k g h, b) ∉ c) →
      ValidDRATSteps G (dratAddClauses (hs.flatMap fun h ↦
        (List.range (numAuxGroups k)).flatMap fun g ↦ auxDefClauses k g h)) := by
    intro hs
    induction hs with
    | nil => intro _ _ _; trivial
    | cons h hs ih =>
      intro G hnd hG
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, dratAddClauses_append]
      refine validDRATSteps_append (hhole h G (hG h List.mem_cons_self)) ?_
      rw [foldl_apply_dratAddClauses]
      refine ih _ hnd.2 fun h' hh' c hc g' b hm ↦ ?_
      rcases List.mem_append.mp hc with hcG | hch
      · exact hG h' (List.mem_cons_of_mem _ hh') c hcG g' b hm
      · obtain ⟨g, -, hcg⟩ := List.mem_flatMap.mp hch
        have heq : h' = h := (auxDef_y_le hcg hm).1
        exact hnd.1 (heq ▸ hh')
  exact hall (List.range k) F List.nodup_range (fun h _ c hc g b ↦ hnoY c hc g h b)

/-- No Phase-3 derived clause contains a positive level-`k` `x`-literal. -/
theorem allDerivedClauses_no_pos_x {k r h' : ℕ} {c : Clause PHPVar}
    (hc : c ∈ allDerivedClauses k) : (.x k r h', true) ∉ c := by
  obtain ⟨h, -, hch⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hch with hnf | hfin
  · obtain ⟨g, -, hcg⟩ := List.mem_flatMap.mp hnf
    simp only [nonFinalDerivedClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl <;>
      cases g <;> simp [groupFirstLit, Std.Sat.Literal.negate]
  · unfold finalGroupClauses at hfin
    split_ifs at hfin
    · exact absurd hfin List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp hfin; simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl <;>
        cases numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate]

/-- Structural characterization of every clause in `allDerivedClauses k` (`k ≥ 1`). -/
theorem mem_allDerivedClauses_spec {k : ℕ} (hk : 1 ≤ k) {c : Clause PHPVar}
    (hc : c ∈ allDerivedClauses k) :
    ∃ (h r : ℕ) (u : Literal PHPVar), h < k ∧ c = [(.x k r h, false), u.negate] ∧ r ≤ k ∧
      ((∃ q < r, u = (.x k q h, true)) ∨
       (∃ f₀, 2 * f₀ + 2 < r ∧ f₀ < numAuxGroups k ∧ u = (.y k f₀ h, false))) ∧
      (∀ g < numAuxGroups k, (.x k r h, true) ∈ auxDefPos k g h → u ∈ auxDefPos k g h) := by
  obtain ⟨h, hh_mem, hch⟩ := List.mem_flatMap.mp hc
  have hh : h < k := List.mem_range.mp hh_mem
  refine ⟨h, ?_⟩
  rcases List.mem_append.mp hch with hnf | hfin
  · obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hnf
    have hglt : g < numAuxGroups k := List.mem_range.mp hg
    have hg_bound : 2 * g + 2 < k := by unfold numAuxGroups at hglt; omega
    simp only [nonFinalDerivedClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl
    · refine ⟨2 * g + 1, groupFirstLit k g h, hh, rfl, by omega, ?_, ?_⟩
      · cases g with
        | zero => exact Or.inl ⟨0, by omega, rfl⟩
        | succ g' => exact Or.inr ⟨g', by omega, by omega, rfl⟩
      · intro g' _ hmem
        have := (mem_auxDefPos_of_x_pos (g := g') (h := h) (c := auxDefPos k g' h)
          (by simp [auxDefClauses]) hmem).2.2
        have hgg' : g' = g := by omega
        subst hgg'; simp [auxDefPos]
    · refine ⟨2 * g + 2, groupFirstLit k g h, hh, rfl, by omega, ?_, ?_⟩
      · cases g with
        | zero => exact Or.inl ⟨0, by omega, rfl⟩
        | succ g' => exact Or.inr ⟨g', by omega, by omega, rfl⟩
      · intro g' _ hmem
        have := (mem_auxDefPos_of_x_pos (g := g') (h := h) (c := auxDefPos k g' h)
          (by simp [auxDefClauses]) hmem).2.2
        have hgg' : g' = g := by omega
        subst hgg'; simp [auxDefPos]
    · refine ⟨2 * g + 2, (.x k (2 * g + 1) h, true), hh, rfl, by omega,
        Or.inl ⟨2 * g + 1, by omega, rfl⟩, ?_⟩
      intro g' _ hmem
      have := (mem_auxDefPos_of_x_pos (g := g') (h := h) (c := auxDefPos k g' h)
        (by simp [auxDefClauses]) hmem).2.2
      have hgg' : g' = g := by omega
      subst hgg'; simp [auxDefPos]
  · unfold finalGroupClauses at hfin
    split_ifs at hfin with h0 h1 heven
    · omega
    · subst h1
      obtain rfl := List.mem_singleton.mp hfin
      refine ⟨1, (.x 1 0 h, true), hh, rfl, le_rfl, Or.inl ⟨0, by omega, rfl⟩, ?_⟩
      intro g hg; unfold numAuxGroups at hg; omega
    · have hk2 : 2 ≤ k := by omega
      have hgf : 2 * numAuxGroups k + 2 = k := by unfold numAuxGroups; omega
      have hno_aux : ∀ g < numAuxGroups k, ∀ r ≥ 2 * numAuxGroups k + 1,
          (.x k r h, true) ∉ auxDefPos k g h := by
        intro g hg r hr hmem
        have := (mem_auxDefPos_of_x_pos (g := g) (h := h) (c := auxDefPos k g h)
          (by simp [auxDefClauses]) hmem).2.2
        omega
      have hl1_spec : ∀ r ≥ 2 * numAuxGroups k + 1,
          (∃ q < r, groupFirstLit k (numAuxGroups k) h = (.x k q h, true)) ∨
          (∃ f₀, 2 * f₀ + 2 < r ∧ f₀ < numAuxGroups k ∧
            groupFirstLit k (numAuxGroups k) h = (.y k f₀ h, false)) := by
        intro r hr
        rcases Nat.eq_zero_or_pos (numAuxGroups k) with hgf0 | hgfpos
        · rw [hgf0]; exact Or.inl ⟨0, by omega, rfl⟩
        · obtain ⟨g', hg'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : numAuxGroups k ≠ 0)
          rw [hg']
          exact Or.inr ⟨g', by omega, by omega, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl
      · exact ⟨2 * numAuxGroups k + 1, groupFirstLit k (numAuxGroups k) h, hh, rfl, by omega,
          hl1_spec _ le_rfl, fun g hg hm ↦ absurd hm (hno_aux g hg _ le_rfl)⟩
      · exact ⟨2 * numAuxGroups k + 2, groupFirstLit k (numAuxGroups k) h, hh, rfl, by omega,
          hl1_spec _ (by omega), fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩
      · exact ⟨2 * numAuxGroups k + 2, (.x k (2 * numAuxGroups k + 1) h, true), hh, rfl, by omega,
          Or.inl ⟨2 * numAuxGroups k + 1, by omega, rfl⟩,
          fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩
    · have hk3 : 3 ≤ k := by omega
      have hgf : 2 * numAuxGroups k + 3 = k := by unfold numAuxGroups; omega
      have hno_aux : ∀ g < numAuxGroups k, ∀ r ≥ 2 * numAuxGroups k + 1,
          (.x k r h, true) ∉ auxDefPos k g h := by
        intro g hg r hr hmem
        have := (mem_auxDefPos_of_x_pos (g := g) (h := h) (c := auxDefPos k g h)
          (by simp [auxDefClauses]) hmem).2.2
        omega
      have hl1_spec : ∀ r ≥ 2 * numAuxGroups k + 1,
          (∃ q < r, groupFirstLit k (numAuxGroups k) h = (.x k q h, true)) ∨
          (∃ f₀, 2 * f₀ + 2 < r ∧ f₀ < numAuxGroups k ∧
            groupFirstLit k (numAuxGroups k) h = (.y k f₀ h, false)) := by
        intro r hr
        rcases Nat.eq_zero_or_pos (numAuxGroups k) with hgf0 | hgfpos
        · rw [hgf0]; exact Or.inl ⟨0, by omega, rfl⟩
        · obtain ⟨g', hg'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : numAuxGroups k ≠ 0)
          rw [hg']
          exact Or.inr ⟨g', by omega, by omega, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2 * numAuxGroups k + 1, groupFirstLit k (numAuxGroups k) h, hh, rfl, by omega,
          hl1_spec _ le_rfl, fun g hg hm ↦ absurd hm (hno_aux g hg _ le_rfl)⟩
      · exact ⟨2 * numAuxGroups k + 2, groupFirstLit k (numAuxGroups k) h, hh, rfl, by omega,
          hl1_spec _ (by omega), fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩
      · exact ⟨2 * numAuxGroups k + 3, groupFirstLit k (numAuxGroups k) h, hh, rfl, by omega,
          hl1_spec _ (by omega), fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩
      · exact ⟨2 * numAuxGroups k + 2, (.x k (2 * numAuxGroups k + 1) h, true), hh, rfl, by omega,
          Or.inl ⟨2 * numAuxGroups k + 1, by omega, rfl⟩,
          fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩
      · exact ⟨2 * numAuxGroups k + 3, (.x k (2 * numAuxGroups k + 1) h, true), hh, rfl, by omega,
          Or.inl ⟨2 * numAuxGroups k + 1, by omega, rfl⟩,
          fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩
      · exact ⟨2 * numAuxGroups k + 3, (.x k (2 * numAuxGroups k + 2) h, true), hh, rfl, by omega,
          Or.inl ⟨2 * numAuxGroups k + 2, by omega, rfl⟩,
          fun g hg hm ↦ absurd hm (hno_aux g hg _ (by omega))⟩

/-- `allDerivedClauses k` contains no duplicate clauses. -/
theorem allDerivedClauses_nodup (k : ℕ) : (allDerivedClauses k).Nodup := by
  have hhole_var : ∀ h c, c ∈ derivedClausesPerHole k h →
      ∃ r, c.head? = some (.x k r h, false) := by
    intro h c hc
    rcases List.mem_append.mp hc with hnf | hfin
    · obtain ⟨g, -, hcg⟩ := List.mem_flatMap.mp hnf
      simp only [nonFinalDerivedClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
      rcases hcg with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · unfold finalGroupClauses at hfin
      split_ifs at hfin with h0 h1 heven
      · exact absurd hfin List.not_mem_nil
      · subst h1; obtain rfl := List.mem_singleton.mp hfin; exact ⟨1, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
        rcases hfin with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
        rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hper_hole : ∀ h, (derivedClausesPerHole k h).Nodup := by
    intro h
    rw [derivedClausesPerHole, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun g _ ↦ ?_, ?_⟩
      · simp only [nonFinalDerivedClauses, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]
        refine ⟨⟨fun h' ↦ ?_, fun h' ↦ ?_⟩, fun h' ↦ ?_⟩
        · simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq] at h'; omega
        · simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq] at h'; omega
        · simp only [List.cons.injEq, true_and] at h'
          cases g <;> simp [groupFirstLit, Std.Sat.Literal.negate] at h'
      · refine List.Pairwise.imp (fun hne c hc₁ hc₂ ↦ ?_) List.nodup_range
        simp only [nonFinalDerivedClauses, List.mem_cons, List.not_mem_nil, or_false] at hc₁ hc₂
        rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with h' | h' | h' <;>
          (simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq] at h'; omega)
    · unfold finalGroupClauses
      split_ifs with h0 h1 heven
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, not_or]
        refine ⟨⟨fun h' ↦ ?_, fun h' ↦ ?_⟩, fun h' ↦ ?_⟩
        · simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq] at h'; omega
        · simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq] at h'; omega
        · simp only [List.cons.injEq, true_and] at h'
          cases hgf : numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate, hgf] at h'
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, not_or]
        have hl1_ne_p0 : (groupFirstLit k (numAuxGroups k) h).negate ≠
            (.x k (2 * numAuxGroups k + 1) h, false) := by
          cases numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate]
        have hl1_ne_p1 : (groupFirstLit k (numAuxGroups k) h).negate ≠
            (.x k (2 * numAuxGroups k + 2) h, false) := by
          cases numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate]
        refine ⟨⟨fun h' ↦ by simp at h', fun h' ↦ by simp at h',
          fun h' ↦ by simp at h', fun h' ↦ by simp at h',
          fun h' ↦ by simp at h'⟩,
          ⟨fun h' ↦ by simp at h', fun h' ↦ hl1_ne_p0 (by simpa using h'),
          fun h' ↦ by simp at h', fun h' ↦ by simp at h'⟩,
          ⟨fun h' ↦ by simp at h', fun h' ↦ hl1_ne_p0 (by simpa using h'),
          fun h' ↦ hl1_ne_p1 (by simpa using h')⟩,
          ⟨fun h' ↦ by simp at h', fun h' ↦ by simp at h'⟩,
          fun h' ↦ by simp at h'⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      subst heq
      obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hc₁
      have hglt : g < numAuxGroups k := List.mem_range.mp hg
      have hc₁_r : ∃ r ≤ 2 * g + 2, c₁.head? = some (.x k r h, false) := by
        simp only [nonFinalDerivedClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
        rcases hcg with rfl | rfl | rfl <;> exact ⟨_, by omega, rfl⟩
      have hc₂_r : ∃ r ≥ 2 * numAuxGroups k + 1, c₁.head? = some (.x k r h, false) := by
        unfold finalGroupClauses at hc₂
        split_ifs at hc₂ with h0 h1 heven
        · exact absurd hc₂ List.not_mem_nil
        · unfold numAuxGroups at hglt; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₂
          rcases hc₂ with rfl | rfl | rfl <;> exact ⟨_, by omega, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₂
          rcases hc₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by omega, rfl⟩
      obtain ⟨r₁, hr₁, hh₁⟩ := hc₁_r
      obtain ⟨r₂, hr₂, hh₂⟩ := hc₂_r
      rw [hh₁] at hh₂
      simp only [Option.some.injEq, Prod.mk.injEq, PHPVar.x.injEq] at hh₂
      omega
  refine List.nodup_flatMap.mpr ⟨fun h _ ↦ hper_hole h, ?_⟩
  refine List.Pairwise.imp (fun hne c hc₁ hc₂ ↦ ?_) List.nodup_range
  obtain ⟨r₁, hh₁⟩ := hhole_var _ c hc₁
  obtain ⟨r₂, hh₂⟩ := hhole_var _ c hc₂
  rw [hh₁] at hh₂
  simp only [Option.some.injEq, Prod.mk.injEq, PHPVar.x.injEq] at hh₂
  exact hne hh₂.1.2.2

theorem allVarsGe_allAuxDefClauses (k : ℕ) : AllVarsGe (allAuxDefClauses k) k := by
  intro c hc l hl
  obtain ⟨h, -, g, -, hcg⟩ := by simpa [allAuxDefClauses] using hc
  simp only [auxDefClauses, auxDefPos, List.mem_cons, List.not_mem_nil, or_false] at hcg
  rcases hcg with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  · rcases hl with rfl | rfl | rfl | rfl
    · exact le_refl k
    · cases g <;> simp [groupFirstLit]
    · exact le_refl k
    · exact le_refl k
  · rcases hl with rfl | rfl
    · exact le_refl k
    · cases g <;> simp [groupFirstLit, Std.Sat.Literal.negate]
  · rcases hl with rfl | rfl <;> exact le_refl k
  · rcases hl with rfl | rfl <;> exact le_refl k

theorem allVarsGe_allDerivedClauses (k : ℕ) : AllVarsGe (allDerivedClauses k) k := by
  intro c hc l hl
  obtain ⟨h, -, hch⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp hch with hnf | hfin
  · obtain ⟨g, -, hcg⟩ := List.mem_flatMap.mp hnf
    simp only [nonFinalDerivedClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
    rcases hcg with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl <;>
      (try exact le_refl k) <;>
      cases g <;> simp [groupFirstLit, Std.Sat.Literal.negate]
  · unfold finalGroupClauses at hfin
    split_ifs at hfin with h0 h1 heven
    · exact absurd hfin List.not_mem_nil
    · subst h1
      obtain rfl := List.mem_singleton.mp hfin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact le_refl 1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl <;>
        (try exact le_refl k) <;>
        cases numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl <;>
        (try exact le_refl k) <;>
        cases numAuxGroups k <;> simp [groupFirstLit, Std.Sat.Literal.negate]

theorem allVarsGe_amoIterClauses (k : ℕ) : AllVarsGe (amoIterClauses k) k :=
  allVarsGe_append
    (allVarsGe_append
      (allVarsGe_append (allVarsGe_allBaseDefClausesOpt k) (allVarsGe_allAuxDefClauses k))
      (allVarsGe_allDerivedClauses k))
    (allVarsGe_allLevelPigeonClauses k)

theorem nil_notMem_amoIterClauses {k : ℕ} (hk : 1 ≤ k) : [] ∉ amoIterClauses k := by
  intro hnil
  simp only [amoIterClauses, List.mem_append] at hnil
  rcases hnil with ((h1 | h2) | h3) | h4
  · exact nil_notMem_allBaseDefClausesOpt k h1
  · obtain ⟨h, -, g, -, hc⟩ := by simpa [allAuxDefClauses] using h2
    simp [auxDefClauses, auxDefPos] at hc
  · obtain ⟨_, _, _, -, heq, -⟩ := mem_allDerivedClauses_spec hk h3
    simp at heq
  · obtain ⟨p, -, heq⟩ := List.mem_map.mp h4
    have hlen := congrArg List.length heq
    rw [length_levelPigeonClause] at hlen
    simp at hlen
    omega

theorem amoIterClauses_split (k : ℕ) :
    dratAddClauses (amoIterClauses k) =
      dratAddClauses (allBaseDefClausesOpt k) ++
      dratAddClauses (allAuxDefClauses k) ++
      dratAddClauses (allDerivedClauses k) ++
      dratAddClauses (allLevelPigeonClauses k) := by
  simp [amoIterClauses]

theorem mem_amoIterClauses_of_aux {k : ℕ} {c : Clause PHPVar} (hc : c ∈ allAuxDefClauses k) :
    c ∈ amoIterClauses k :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))

theorem mem_amoIterClauses_of_der {k : ℕ} {c : Clause PHPVar} (hc : c ∈ allDerivedClauses k) :
    c ∈ amoIterClauses k :=
  List.mem_append_left _ (List.mem_append_right _ hc)

theorem mem_amoIterClauses_of_pig {k p : ℕ} (hp : p ≤ k) :
    levelPigeonClause k p ∈ amoIterClauses k :=
  List.mem_append_right _ (mem_allLevelPigeonClauses hp)

@[simp] theorem iterLevels_one : iterLevels 1 = [] := rfl

theorem iterLevels_succ (m : ℕ) (hm : 1 ≤ m) :
    iterLevels (m + 1) = m :: iterLevels m := by
  unfold iterLevels
  have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
  rw [hsub, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons]
  congr 1
  omega

theorem amoDRATProof_eq (n : ℕ) :
    amoDRATProof n = dratAddClauses ((iterLevels n).flatMap amoIterClauses ++ [[]]) := rfl

@[simp] theorem amoDRATProof_getLast? (n : ℕ) :
    (amoDRATProof n).getLast? = some (.add []) :=
  getLast?_dratAddClauses_append_nil _

/-! ### Exact Length Lemmas for the AMO Encoding (`main.tex:728-762`) -/

/-- Exact count of Phase-2 auxiliary definition clauses at level `k`. -/
theorem length_allAuxDefClauses (k : ℕ) :
    (allAuxDefClauses k).length = k * (4 * numAuxGroups k) := by
  simp only [allAuxDefClauses, List.length_flatMap]
  have h1 : ∀ h : ℕ, ((List.range (numAuxGroups k)).map fun g ↦ (auxDefClauses k g h).length).sum =
      4 * numAuxGroups k := by
    intro h
    have : ((List.range (numAuxGroups k)).map fun g ↦ (auxDefClauses k g h).length) =
        (List.range (numAuxGroups k)).map fun _ ↦ 4 := rfl
    rw [this, sum_map_const_amo, List.length_range, Nat.mul_comm]
  have h2 : ((List.range k).map fun h ↦
      ((List.range (numAuxGroups k)).map fun g ↦ (auxDefClauses k g h).length).sum) =
      (List.range k).map fun _ ↦ 4 * numAuxGroups k :=
    List.map_congr_left fun h _ ↦ h1 h
  rw [h2, sum_map_const_amo, List.length_range]

/-- Exact count of Phase-3 derived clauses for a single hole `h` at level `k = 1`. -/
theorem length_derivedClausesPerHole_one (h : ℕ) :
    (derivedClausesPerHole 1 h).length = 1 :=
  rfl

/-- Exact count of Phase-3 derived clauses for a single hole `h` at level `k ≥ 2`. -/
theorem length_derivedClausesPerHole {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (derivedClausesPerHole k h).length = 3 * numAuxGroups k + if k % 2 = 0 then 3 else 6 := by
  rw [derivedClausesPerHole, List.length_append, List.length_flatMap, length_finalGroupClauses hk h]
  have h1 : ((List.range (numAuxGroups k)).map fun g ↦
      (nonFinalDerivedClauses k g h).length) =
      (List.range (numAuxGroups k)).map fun _ ↦ 3 := rfl
  rw [h1, sum_map_const_amo, List.length_range, Nat.mul_comm]

/-- Exact count of group clauses per hole `f(1) = 1` (`main.tex:747`). -/
theorem length_groupClausesPerHole_one (h : ℕ) :
    (groupClausesPerHole 1 h).length = 1 :=
  rfl

/-- Exact count of group clauses per hole `f(k) = ⌊(7/2) k⌋ - 4` for `k ≥ 2`
(`main.tex:745`). -/
theorem length_groupClausesPerHole {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    (groupClausesPerHole k h).length = 7 * k / 2 - 4 := by
  rw [groupClausesPerHole, List.length_append, List.length_flatMap,
    length_derivedClausesPerHole hk h]
  have h1 : ((List.range (numAuxGroups k)).map fun g ↦ (auxDefClauses k g h).length) =
      (List.range (numAuxGroups k)).map fun _ ↦ 4 := rfl
  rw [h1, sum_map_const_amo, List.length_range]
  unfold numAuxGroups
  split_ifs <;> omega

/-- Exact total count of Phase-3 derived clauses at level `k ≥ 2`. -/
theorem length_allDerivedClauses {k : ℕ} (hk : 2 ≤ k) :
    (allDerivedClauses k).length = k * (3 * numAuxGroups k + if k % 2 = 0 then 3 else 6) := by
  simp only [allDerivedClauses, List.length_flatMap]
  have h1 : ((List.range k).map fun h ↦ (derivedClausesPerHole k h).length) =
      (List.range k).map fun _ ↦ 3 * numAuxGroups k + if k % 2 = 0 then 3 else 6 :=
    List.map_congr_left fun h _ ↦ length_derivedClausesPerHole hk h
  rw [h1, sum_map_const_amo, List.length_range]

/-- Exact clause count of iteration `k = 1` of Grosof–Zhang–Heule's proof: `9` clauses
(`main.tex:760`). -/
theorem length_amoIterClauses_one : (amoIterClauses 1).length = 9 := by
  decide

/-- Exact clause count of iteration `k > 1` of Grosof–Zhang–Heule's proof:
`k(4k + 2) + k(⌊(7/2) k⌋ - 4) + (k + 1)` (`main.tex:756`). -/
theorem length_amoIterClauses {k : ℕ} (hk : 2 ≤ k) :
    (amoIterClauses k).length = k * (4 * k + 2) + k * (7 * k / 2 - 4) + (k + 1) := by
  simp only [amoIterClauses, List.length_append, length_allBaseDefClausesOpt,
    length_allAuxDefClauses, length_allDerivedClauses hk, length_allLevelPigeonClauses]
  have hgrp : 4 * numAuxGroups k + (3 * numAuxGroups k + if k % 2 = 0 then 3 else 6) =
      7 * k / 2 - 4 := by
    unfold numAuxGroups
    split_ifs <;> omega
  rw [Nat.add_assoc (k * (4 * k + 2)), ← Nat.mul_add, hgrp]

/-- Exact length of `amoDRATProof 1` (only the final empty clause). -/
theorem amoDRATProof_length_one : dratProofLength (amoDRATProof 1) = 1 := by
  decide

/-- Recurrence for the length of `amoDRATProof (m + 1)`. -/
theorem amoDRATProof_length_succ {m : ℕ} (hm : 1 ≤ m) :
    dratProofLength (amoDRATProof (m + 1)) =
      (amoIterClauses m).length + dratProofLength (amoDRATProof m) := by
  simp only [amoDRATProof, dratProofLength_dratAddClauses, iterLevels_succ m hm,
    List.flatMap_cons, List.length_append, List.length_singleton]
  omega

end Papers.arxiv_2207_11284
