module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.NormalizedSAT
public import Papers.arxiv_2208_12543.VertexCoverW3
public import Papers.arxiv_2208_12543.ModulatorFPT
public import Papers.arxiv_2208_12543.ElimForestFinder
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Even-Level `W[2d]`-Membership Core for List Coloring

This module formalizes the core formula construction and correctness proof for Appendix B of
`arXiv:2208.12543` (`lem:listcol_vc_membership`, `cor:listcol_even_membership`, and
`thm:listcol_even`):

* `listColToNormEven`: unified polynomial-time parameterized reduction from `ListColoring`
  parameterized by `graphModToTreedepth d` (`d ≥ 1`) to `WeightedNormSAT (2 * d)`.
  - For `d = 1`, `graphModToTreedepth 1 = vertexCoverNum`, giving `W[2]`-membership
    (Lemma `lem:listcol_vc_membership`).
  - For `d ≥ 2`, this gives `W[2d]`-membership (Corollary `cor:listcol_even_membership`).
* Uses the sorting-and-interval gadget for each distinct nonempty neighborhood `N(v) ∩ W` occurring
  among vertices outside the modulator `W`. Compared to the prose in Appendix B (where the
  wrap-around interval `C_{(a,b)}` checks `a ≤ b` vs `a > b` and collapses to `∅` when all vertices
  in `W` share one color `a = b`), we tag the exterior interval explicitly (`t + 1 = r`) and test
  `c < a ∨ b < c`, which is exact for all `r ≥ 1` including equal colors.
* `listColToNormEven_weight_le`: parameter bound `k' ≤ k + 2 * k * 2^k` where `k = |W|`.
* `listColToNormEven_mem_iff`: semantic equivalence `I ∈ ListColoring ↔ ... ∈ WeightedNormSAT`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity

public section

/-! ### Even-level padding and List Coloring gadget definitions -/

/-- Pad a `2`-normalized formula to a `(2 * r + 2)`-normalized formula by double singleton
wrapping, preserving evaluation. -/
@[expose] def padFrom2 : (r : ℕ) → NormFormula 2 → NormFormula (2 * r + 2)
  | 0, f => f
  | r + 1, f => [[padFrom2 r f]]

theorem evalNorm_padFrom2 (r : ℕ) (f : NormFormula 2) (α : ℕ → Bool) :
    evalNorm true (padFrom2 r f) α = evalNorm true f α := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [padFrom2, evalNorm_succ, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
      Bool.false_eq_true, List.any_cons, List.any_nil, Bool.or_false]
    exact ih

/-- Sorted list of modulator indices `i < W.length` whose vertex `W[i]` is adjacent to `v`. -/
@[expose] def lcNbhdIdx (G : Cslib.Complexity.Graph) (W : List ℕ) (v : ℕ) : List ℕ :=
  (List.range W.length).filter fun i => isAdjB G v (W.getD i 0)

theorem lcNbhdIdx_eq (G : Cslib.Complexity.Graph) (W : List ℕ) (v : ℕ) :
    lcNbhdIdx G W v = ((List.range W.length).filter fun i => isAdjB G v (W.getD i 0)) := rfl

/-- Distinct nonempty `W`-neighborhood index lists occurring among vertices in `tbl`. -/
@[expose] def lcGroups (G : Cslib.Complexity.Graph) (W : List ℕ) (tbl : List (ℕ × ℕ)) :
    List (List ℕ) :=
  (((tbl.map Prod.fst).map fun v => lcNbhdIdx G W v).filter fun S => !S.isEmpty).dedup

theorem lcGroups_eq (G : Cslib.Complexity.Graph) (W : List ℕ) (tbl : List (ℕ × ℕ)) :
    lcGroups G W tbl = (
  (((tbl.map Prod.fst).map fun v => lcNbhdIdx G W v).filter fun S => !S.isEmpty).dedup
    ) := rfl

/-- All distinct colors appearing in a `ListColoringInstance`. -/
@[expose] def lcColors (I : ListColoringInstance) : List ℕ :=
  (I.lists.map Prod.snd).dedup

theorem lcColors_eq (I : ListColoringInstance) :
    lcColors I = ((I.lists.map Prod.snd).dedup) := rfl

/-- All active slots `(tag, slot)` that must receive exactly one `true` variable:
* `tag = 0`: `slot = i < k` (color choice for modulator vertex `W[i]`),
* `tag = 1`: `slot = g * k + t` (`t`-th sorted color copy for group `g`),
* `tag = 2`: `slot = g * k + t` (`t`-th interval endpoint pair for group `g`). -/
@[expose] def lcSlots (k : ℕ) (groups : List (List ℕ)) : List (ℕ × ℕ) :=
  ((List.range k).map fun i => (0, i)) ++
  ((List.range groups.length).flatMap fun g =>
    (List.range (groups.getD g []).length).map fun t => (1, g * k + t)) ++
  ((List.range groups.length).flatMap fun g =>
    (List.range (groups.getD g []).length).map fun t => (2, g * k + t))

theorem lcSlots_eq (k : ℕ) (groups : List (List ℕ)) :
    lcSlots k groups = (
  ((List.range k).map fun i => (0, i)) ++
  ((List.range groups.length).flatMap fun g =>
    (List.range (groups.getD g []).length).map fun t => (1, g * k + t)) ++
  ((List.range groups.length).flatMap fun g =>
    (List.range (groups.getD g []).length).map fun t => (2, g * k + t))
    ) := rfl

/-- Variable descriptors `((tag, slot), (a, b))` for the sorting-and-interval encoding. -/
@[expose] def lcVars (I : ListColoringInstance) (W : List ℕ) (groups : List (List ℕ)) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let k := W.length
  let cols := lcColors I
  let vars0 := (List.range k).flatMap fun i =>
    let w := W.getD i 0
    ((I.lists.filter fun p => p.1 == w).map Prod.snd).map fun c => ((0, i), (0, c))
  let vars1 := (List.range groups.length).flatMap fun g =>
    let r := (groups.getD g []).length
    (List.range r).flatMap fun t =>
      (List.range r).flatMap fun q =>
        cols.map fun c => ((1, g * k + t), (q, c))
  let vars2 := (List.range groups.length).flatMap fun g =>
    let r := (groups.getD g []).length
    (List.range r).flatMap fun t =>
      cols.flatMap fun a =>
        (cols.filter fun b => decide (a ≤ b)).map fun b => ((2, g * k + t), (a, b))
  vars0 ++ vars1 ++ vars2

theorem lcVars_eq (I : ListColoringInstance) (W : List ℕ) (groups : List (List ℕ)) :
    lcVars I W groups = (
  let k := W.length
  let cols := lcColors I
  let vars0 := (List.range k).flatMap fun i =>
    let w := W.getD i 0
    ((I.lists.filter fun p => p.1 == w).map Prod.snd).map fun c => ((0, i), (0, c))
  let vars1 := (List.range groups.length).flatMap fun g =>
    let r := (groups.getD g []).length
    (List.range r).flatMap fun t =>
      (List.range r).flatMap fun q =>
        cols.map fun c => ((1, g * k + t), (q, c))
  let vars2 := (List.range groups.length).flatMap fun g =>
    let r := (groups.getD g []).length
    (List.range r).flatMap fun t =>
      cols.flatMap fun a =>
        (cols.filter fun b => decide (a ≤ b)).map fun b => ((2, g * k + t), (a, b))
  vars0 ++ vars1 ++ vars2
    ) := rfl

/-- Pairwise conflict test between two variable descriptors `e₁, e₂`. -/
@[expose] def lcConflictB (G : Cslib.Complexity.Graph) (W : List ℕ) (groups : List (List ℕ))
    (e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  let k := W.length
  if e₁.1.1 == 0 && e₂.1.1 == 0 then
    isAdjB G (W.getD e₁.1.2 0) (W.getD e₂.1.2 0) && (e₁.2.2 == e₂.2.2)
  else if e₁.1.1 == 0 && e₂.1.1 == 1 then
    let g := e₂.1.2 / k
    let S := groups.getD g []
    (S.getD e₂.2.1 0 == e₁.1.2) && (e₁.2.2 != e₂.2.2)
  else if e₁.1.1 == 1 && e₂.1.1 == 1 then
    let g₁ := e₁.1.2 / k
    let t₁ := e₁.1.2 % k
    let g₂ := e₂.1.2 / k
    let t₂ := e₂.1.2 % k
    (g₁ == g₂) && decide (t₁ < t₂) && ((e₁.2.1 == e₂.2.1) || decide (e₂.2.2 < e₁.2.2))
  else if e₁.1.1 == 1 && e₂.1.1 == 2 then
    let g₁ := e₁.1.2 / k
    let t₁ := e₁.1.2 % k
    let g₂ := e₂.1.2 / k
    let t₂ := e₂.1.2 % k
    let r := (groups.getD g₁ []).length
    (g₁ == g₂) &&
      if t₂ + 1 < r then
        ((t₁ == t₂) && (e₁.2.2 != e₂.2.1)) || ((t₁ == t₂ + 1) && (e₁.2.2 != e₂.2.2))
      else
        ((t₁ == 0) && (e₁.2.2 != e₂.2.1)) || ((t₁ + 1 == r) && (e₁.2.2 != e₂.2.2))
  else
    false

theorem lcConflictB_eq (G : Cslib.Complexity.Graph) (W : List ℕ) (groups : List (List ℕ))
    (e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)) :
    lcConflictB G W groups e₁ e₂ = (
  let k := W.length
  if e₁.1.1 == 0 && e₂.1.1 == 0 then
    isAdjB G (W.getD e₁.1.2 0) (W.getD e₂.1.2 0) && (e₁.2.2 == e₂.2.2)
  else if e₁.1.1 == 0 && e₂.1.1 == 1 then
    let g := e₂.1.2 / k
    let S := groups.getD g []
    (S.getD e₂.2.1 0 == e₁.1.2) && (e₁.2.2 != e₂.2.2)
  else if e₁.1.1 == 1 && e₂.1.1 == 1 then
    let g₁ := e₁.1.2 / k
    let t₁ := e₁.1.2 % k
    let g₂ := e₂.1.2 / k
    let t₂ := e₂.1.2 % k
    (g₁ == g₂) && decide (t₁ < t₂) && ((e₁.2.1 == e₂.2.1) || decide (e₂.2.2 < e₁.2.2))
  else if e₁.1.1 == 1 && e₂.1.1 == 2 then
    let g₁ := e₁.1.2 / k
    let t₁ := e₁.1.2 % k
    let g₂ := e₂.1.2 / k
    let t₂ := e₂.1.2 % k
    let r := (groups.getD g₁ []).length
    (g₁ == g₂) &&
      if t₂ + 1 < r then
        ((t₁ == t₂) && (e₁.2.2 != e₂.2.1)) || ((t₁ == t₂ + 1) && (e₁.2.2 != e₂.2.2))
      else
        ((t₁ == 0) && (e₁.2.2 != e₂.2.1)) || ((t₁ + 1 == r) && (e₁.2.2 != e₂.2.2))
  else
    false
    ) := rfl

/-- `F^1`: every active slot has at least one `true` variable (`2`-normalized). -/
@[expose] def lcF1 (slots : List (ℕ × ℕ)) (vars : List ((ℕ × ℕ) × (ℕ × ℕ))) : NormFormula 2 :=
  slots.map fun sl =>
    ((List.range vars.length).filter fun m =>
      (vars.getD m ((0, 0), (0, 0))).1 == sl).map fun m => (m, true)

theorem lcF1_eq (slots : List (ℕ × ℕ)) (vars : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    lcF1 slots vars = (
  slots.map fun sl =>
    ((List.range vars.length).filter fun m =>
      (vars.getD m ((0, 0), (0, 0))).1 == sl).map fun m => (m, true)
    ) := rfl

/-- `F^2`: no two conflicting variables are simultaneously `true` (`2`-normalized). -/
@[expose] def lcF2 (G : Cslib.Complexity.Graph) (W : List ℕ) (groups : List (List ℕ))
    (vars : List ((ℕ × ℕ) × (ℕ × ℕ))) : NormFormula 2 :=
  (List.range vars.length).flatMap fun m₁ =>
    ((List.range vars.length).filter fun m₂ =>
      lcConflictB G W groups (vars.getD m₁ ((0, 0), (0, 0)))
        (vars.getD m₂ ((0, 0), (0, 0)))).map fun m₂ =>
      [(m₁, false), (m₂, false)]

theorem lcF2_eq (G : Cslib.Complexity.Graph) (W : List ℕ) (groups : List (List ℕ))
    (vars : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    lcF2 G W groups vars = (
  (List.range vars.length).flatMap fun m₁ =>
    ((List.range vars.length).filter fun m₂ =>
      lcConflictB G W groups (vars.getD m₁ ((0, 0), (0, 0)))
        (vars.getD m₂ ((0, 0), (0, 0)))).map fun m₂ =>
      [(m₁, false), (m₂, false)]
    ) := rfl

/-- Check that color `c` for vertex `u` does not conflict with assigned ancestors `anc`. -/
@[expose] def lcCompatAnc (G : Cslib.Complexity.Graph) (u c : ℕ) (anc : List (ℕ × ℕ)) : Bool :=
  anc.all fun p => !(isAdjB G u p.1 && (p.2 == c))

theorem lcCompatAnc_eq (G : Cslib.Complexity.Graph) (u c : ℕ) (anc : List (ℕ × ℕ)) :
    lcCompatAnc G u c anc = (anc.all fun p => !(isAdjB G u p.1 && (p.2 == c))) := rfl

/-- `F^3` clauses for a depth-`d` vertex `u` given ancestor assignment `anc` (`2`-normalized):
returns `[]` or `[[]]` when `N(u) ∩ W = ∅`, and a single disjunction over interval variables
otherwise. -/
@[expose] def lcF3Clauses (I : ListColoringInstance) (W : List ℕ) (groups : List (List ℕ))
    (vars : List ((ℕ × ℕ) × (ℕ × ℕ))) (anc : List (ℕ × ℕ)) (u : ℕ) : NormFormula 2 :=
  let k := W.length
  let allowed := ((I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 anc).map Prod.snd)
  let S := lcNbhdIdx I.graph W u
  if S.isEmpty then
    if allowed.isEmpty then [[]] else []
  else
    let g := groups.idxOf S
    let r := S.length
    [(((List.range vars.length).filter fun m =>
      let e := vars.getD m ((0, 0), (0, 0))
      (e.1.1 == 2) && (e.1.2 / k == g) &&
      allowed.any fun c =>
        if e.1.2 % k + 1 < r then
          decide (e.2.1 < c && c < e.2.2)
        else
          decide (c < e.2.1 || e.2.2 < c)).map fun m => (m, true))]

/-- `F^5` for a non-leaf vertex `v` assigned color `c`: forbids conflicting colors on `N(v) ∩ W`
(`2`-normalized, conjunction of 1-literal clauses). -/
@[expose] def lcF5 (G : Cslib.Complexity.Graph) (W : List ℕ) (vars : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (v c : ℕ) : NormFormula 2 :=
  ((List.range vars.length).filter fun m =>
    let e := vars.getD m ((0, 0), (0, 0))
    (e.1.1 == 0) && isAdjB G v (W.getD e.1.2 0) && (e.2.2 == c)).map fun m => [(m, false)]

theorem lcF5_eq (G : Cslib.Complexity.Graph) (W : List ℕ) (vars : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (v c : ℕ) :
    lcF5 G W vars v c = (
  ((List.range vars.length).filter fun m =>
    let e := vars.getD m ((0, 0), (0, 0))
    (e.1.1 == 0) && isAdjB G v (W.getD e.1.2 0) && (e.2.2 == c)).map fun m => [(m, false)]
    ) := rfl

/-- Recursive `2*(r+1)`-normalized formula `F^6(r, v, c, anc)` for a vertex `v` at height at most
`r + 1` in the elimination forest `tbl`:
* `r = 0`: `v` is at depth `d - 1`; checks `lcF5 v c` and `lcF3Clauses` for every child of `v`.
* `r + 1`: checks `lcF5 v c` (padded) and for each child `u` branches over colors `cu ∈ L(u)`
  compatible with `(v, c) :: anc` and recurses with `r`. -/
@[expose] def lcF6 : (r : ℕ) → ListColoringInstance → List ℕ → List (List ℕ) →
    List ((ℕ × ℕ) × (ℕ × ℕ)) → List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → NormFormula (2 * r + 2)
  | 0, I, W, groups, vars, tbl, v, c, anc =>
      let children := (tbl.filter fun p => p.2 == v && p.1 != v).map Prod.fst
      lcF5 I.graph W vars v c ++
        children.flatMap (lcF3Clauses I W groups vars ((v, c) :: anc))
  | r + 1, I, W, groups, vars, tbl, v, c, anc =>
      let children := (tbl.filter fun p => p.2 == v && p.1 != v).map Prod.fst
      let anc' := (v, c) :: anc
      padFrom2 (r + 1) (lcF5 I.graph W vars v c) ++
        children.map fun u =>
          ((I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 anc').map Prod.snd).map
            fun cu => lcF6 r I W groups vars tbl u cu anc'

/-- Top-level `2*(m+1)`-normalized formula given explicit `W` and elimination table `tbl`. -/
@[expose] def listColToNormEvenAux : (m : ℕ) → ListColoringInstance → List ℕ → List (ℕ × ℕ) →
    NormSATInstance (2 * (m + 1))
  | 0, I, W, tbl =>
      let groups := lcGroups I.graph W tbl
      let slots := lcSlots W.length groups
      let vars := lcVars I W groups
      let body : NormFormula 2 :=
        lcF1 slots vars ++ lcF2 I.graph W groups vars ++
          (tbl.map Prod.fst).flatMap (lcF3Clauses I W groups vars [])
      ⟨vars.length, body, slots.length⟩
  | m + 1, I, W, tbl =>
      let groups := lcGroups I.graph W tbl
      let slots := lcSlots W.length groups
      let vars := lcVars I W groups
      let roots := (tbl.filter fun p => p.2 == p.1).map Prod.fst
      let base2 : NormFormula 2 := lcF1 slots vars ++ lcF2 I.graph W groups vars
      let body : NormFormula (2 * (m + 1) + 2) :=
        padFrom2 (m + 1) base2 ++
          roots.map fun root =>
            ((I.lists.filter fun p => p.1 == root).map Prod.snd).map fun c =>
              lcF6 m I W groups vars tbl root c []
      ⟨vars.length, body, slots.length⟩

/-- Unified polynomial-time reduction from `ListColoring / modToTreedepth (m + 1)` to
`WeightedNormSAT (2 * (m + 1))`. -/
@[expose] def listColToNormEven (m : ℕ) (I : ListColoringInstance) :
    NormSATInstance (2 * (m + 1)) :=
  let res := approxModTreedepth (m + 1) I.graph
  listColToNormEvenAux m I res.1 res.2

end

/-! ### Parameter bound for `listColToNormEven` -/

private lemma length_lcGroups_le_two_pow (G : Cslib.Complexity.Graph) (W : List ℕ)
    (tbl : List (ℕ × ℕ)) :
    (lcGroups G W tbl).length ≤ 2 ^ W.length := by
  classical
  let f : List ℕ → Finset (Fin W.length) := fun S =>
    Finset.univ.filter fun i : Fin W.length => i.val ∈ S
  have hsub_all : ∀ S ∈ lcGroups G W tbl, ∃ v, S = lcNbhdIdx G W v := by
    intro S hS
    simp only [lcGroups, List.mem_dedup, List.mem_filter, List.mem_map] at hS
    obtain ⟨⟨v, _, rfl⟩, _⟩ := hS
    exact ⟨v, rfl⟩
  have hinj : ∀ S₁ ∈ lcGroups G W tbl, ∀ S₂ ∈ lcGroups G W tbl, f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hfeq
    obtain ⟨v₁, rfl⟩ := hsub_all S₁ hS₁
    obtain ⟨v₂, rfl⟩ := hsub_all S₂ hS₂
    have hmem_iff : ∀ i < W.length, (i ∈ lcNbhdIdx G W v₁ ↔ i ∈ lcNbhdIdx G W v₂) := by
      intro i hi
      have h1 := Finset.ext_iff.1 hfeq ⟨i, hi⟩
      simpa [f] using h1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    have hiff := hmem_iff i hi
    simp only [lcNbhdIdx, List.mem_filter, List.mem_range, hi, true_and] at hiff
    exact Bool.eq_iff_iff.2 hiff
  have hnd : (lcGroups G W tbl).Nodup := List.nodup_dedup _
  have hnd_map : ((lcGroups G W tbl).map f).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hinj a ha b hb h) hnd
  have hcard : ((lcGroups G W tbl).map f).length ≤ Fintype.card (Finset (Fin W.length)) := by
    rw [← List.toFinset_card_of_nodup hnd_map]
    exact Finset.card_le_univ _
  rw [List.length_map, Fintype.card_finset, Fintype.card_fin] at hcard
  exact hcard

public theorem length_mem_lcGroups_le (G : Cslib.Complexity.Graph) (W : List ℕ)
    (tbl : List (ℕ × ℕ)) {S : List ℕ} (hS : S ∈ lcGroups G W tbl) :
    1 ≤ S.length ∧ S.length ≤ W.length := by
  simp only [lcGroups, List.mem_dedup, List.mem_filter, List.mem_map, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hS
  obtain ⟨⟨v, _, rfl⟩, hne⟩ := hS
  refine ⟨?_, ?_⟩
  · cases h : lcNbhdIdx G W v with
    | nil => exact (hne h).elim
    | cons _ _ => simp
  · exact (List.length_filter_le _ _).trans (by simp)

private lemma length_lcSlots_le (G : Cslib.Complexity.Graph) (W : List ℕ) (tbl : List (ℕ × ℕ)) :
    (lcSlots W.length (lcGroups G W tbl)).length ≤ W.length + 2 * W.length * 2 ^ W.length := by
  set gs := lcGroups G W tbl
  have hsum : ∀ l : List (List ℕ), (∀ S ∈ l, S.length ≤ W.length) →
      ((List.range l.length).flatMap fun g =>
        (List.range (l.getD g []).length).map fun t => (1, g * W.length + t)).length ≤
        l.length * W.length := by
    intro l hl
    rw [List.length_flatMap]
    have hle : ∀ g ∈ List.range l.length,
        ((List.range (l.getD g []).length).map fun t => (1, g * W.length + t)).length ≤
          W.length := by
      intro g hg
      rw [List.mem_range] at hg
      rw [List.length_map, List.length_range, List.getD_eq_getElem _ _ hg]
      exact hl _ (List.getElem_mem hg)
    calc (List.map _ (List.range l.length)).sum
        ≤ (List.map (fun _ => W.length) (List.range l.length)).sum :=
          List.sum_le_sum fun g hg => hle g hg
      _ = l.length * W.length := by simp [List.sum_replicate]
  have hsum2 : ((List.range gs.length).flatMap fun g =>
      (List.range (gs.getD g []).length).map fun t => (2, g * W.length + t)).length =
      ((List.range gs.length).flatMap fun g =>
        (List.range (gs.getD g []).length).map fun t => (1, g * W.length + t)).length := by
    simp only [List.length_flatMap, List.length_map, List.length_range]
  have h1 := hsum gs fun S hS => (length_mem_lcGroups_le G W tbl hS).2
  have hgs := length_lcGroups_le_two_pow G W tbl
  have hmul : gs.length * W.length ≤ W.length * 2 ^ W.length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left W.length hgs
  change (lcSlots W.length gs).length ≤ W.length + 2 * W.length * 2 ^ W.length
  simp only [lcSlots, List.length_append, List.length_map, List.length_range, hsum2]
  rw [Nat.mul_assoc]
  omega

public theorem listColToNormEven_weight_le (m : ℕ) (I : ListColoringInstance) :
    let B := tdObstructionBound (m + 1) * graphModToTreedepth (m + 1) I.graph
    (listColToNormEven m I).weight ≤ B + 2 * B * 2 ^ B := by
  have hspec := approxModTreedepth_spec (m + 1) I.graph
  set W := (approxModTreedepth (m + 1) I.graph).1
  set tbl := (approxModTreedepth (m + 1) I.graph).2
  have hW : W.length ≤ tdObstructionBound (m + 1) * graphModToTreedepth (m + 1) I.graph :=
    hspec.2.2.2.1
  have hwt : (listColToNormEven m I).weight =
      (lcSlots W.length (lcGroups I.graph W tbl)).length := by
    cases m <;> rfl
  rw [hwt]
  set B := tdObstructionBound (m + 1) * graphModToTreedepth (m + 1) I.graph
  calc (lcSlots W.length (lcGroups I.graph W tbl)).length
      ≤ W.length + 2 * W.length * 2 ^ W.length := length_lcSlots_le I.graph W tbl
    _ ≤ B + 2 * B * 2 ^ B := by
        have hp : 2 ^ W.length ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hW
        have hmul : 2 * W.length * 2 ^ W.length ≤ 2 * B * 2 ^ B :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hW) hp
        omega

/-! ### Sorting and interval helper lemmas -/

public theorem sorted_intervals_iff {r : ℕ} (hr : 1 ≤ r) (c_seq : ℕ → ℕ)
    (hmono : ∀ t₁ t₂, t₁ < t₂ → t₂ < r → c_seq t₁ ≤ c_seq t₂) (c : ℕ) :
    (∀ t < r, c ≠ c_seq t) ↔
      (∃ t < r, if t + 1 < r then c_seq t < c ∧ c < c_seq (t + 1)
                else c < c_seq 0 ∨ c_seq (r - 1) < c) := by
  have hmono_le : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ < r → c_seq t₁ ≤ c_seq t₂ := by
    intro t₁ t₂ hle ht₂
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact hmono t₁ t₂ hlt ht₂
  constructor
  · intro hne
    by_cases hlow : c < c_seq 0
    · refine ⟨r - 1, by omega, ?_⟩
      rw [ite_eq_right_iff.2 (by omega)]
      exact Or.inl hlow
    · by_cases hhigh : c_seq (r - 1) < c
      · refine ⟨r - 1, by omega, ?_⟩
        rw [ite_eq_right_iff.2 (by omega)]
        exact Or.inr hhigh
      · -- `c_seq 0 < c < c_seq (r - 1)`
        have h0 : c_seq 0 < c := by
          have := hne 0 (by omega); omega
        have hlast : c < c_seq (r - 1) := by
          have := hne (r - 1) (by omega); omega
        -- Find the largest `t < r` with `c_seq t < c` by induction on `r`
        have hex : ∀ m < r, c_seq 0 < c → c < c_seq m →
            ∃ t < m, c_seq t < c ∧ c < c_seq (t + 1) := by
          intro m
          induction m with
          | zero => intro _ h1 h2; omega
          | succ m ih =>
            intro hm h1 h2
            by_cases hcm : c_seq m < c
            · exact ⟨m, Nat.lt_succ_self m, hcm, h2⟩
            · have hne_m : c ≠ c_seq m := hne m (by omega)
              obtain ⟨t, ht, hlt1, hlt2⟩ := ih (by omega) h1 (by omega)
              exact ⟨t, by omega, hlt1, hlt2⟩
        obtain ⟨t, ht, hlt1, hlt2⟩ := hex (r - 1) (by omega) h0 hlast
        refine ⟨t, by omega, ?_⟩
        rw [ite_eq_left_iff.2 (by omega)]
        exact ⟨hlt1, hlt2⟩
  · rintro ⟨t, ht, hcond⟩ t' ht' heq
    subst heq
    split_ifs at hcond with hlt
    · rcases le_or_gt t' t with hle | hgt
      · have := hmono_le t' t hle ht; omega
      · have := hmono_le (t + 1) t' (by omega) ht'; omega
    · rcases hcond with hlow | hhigh
      · have := hmono_le 0 t' (Nat.zero_le _) ht'; omega
      · have := hmono_le t' (r - 1) (by omega) (by omega); omega

public theorem exists_sorted_perm (r : ℕ) (f : ℕ → ℕ) :
    ∃ π : ℕ → ℕ, (∀ t < r, π t < r) ∧
      (∀ t₁ < r, ∀ t₂ < r, π t₁ = π t₂ → t₁ = t₂) ∧
      (∀ q < r, ∃ t < r, π t = q) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < r → f (π t₁) ≤ f (π t₂)) := by
  let L := (List.range r).mergeSort (fun a b => decide (f a ≤ f b))
  have hperm : L.Perm (List.range r) := List.mergeSort_perm _ _
  have hlen : L.length = r := by rw [hperm.length_eq, List.length_range]
  have hnd : L.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hpw : L.Pairwise (fun a b => f a ≤ f b) := by
    have hsorted := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (List.range r)
    exact List.Pairwise.imp (fun h => of_decide_eq_true h) hsorted
  have hgetD : ∀ t (ht : t < r), L.getD t 0 = L[t]'(hlen.symm ▸ ht) :=
    fun t ht => List.getD_eq_getElem L 0 (hlen.symm ▸ ht)
  refine ⟨fun t => L.getD t 0, ?_, ?_, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hgetD t ht]
    have hmem : L[t]'(hlen.symm ▸ ht) ∈ List.range r := hperm.subset (List.getElem_mem _)
    exact List.mem_range.1 hmem
  · intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    rw [hgetD t₁ ht₁, hgetD t₂ ht₂] at heq
    exact (List.Nodup.getElem_inj_iff hnd).1 heq
  · intro q hq
    have hmem : q ∈ L := hperm.symm.subset (List.mem_range.2 hq)
    obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hmem
    exact ⟨t, hlen ▸ ht, by dsimp only; rw [List.getD_eq_getElem L 0 ht, hget]⟩
  · intro t₁ t₂ hlt ht₂
    have ht₁ : t₁ < r := lt_trans hlt ht₂
    dsimp only
    rw [hgetD t₁ ht₁, hgetD t₂ ht₂]
    exact List.pairwise_iff_getElem.1 hpw t₁ t₂ (hlen.symm ▸ ht₁) (hlen.symm ▸ ht₂) hlt

/-! ### Semantic correctness of `listColToNormEven` -/

public theorem nodup_lcSlots (G : Cslib.Complexity.Graph) (W : List ℕ) (tbl : List (ℕ × ℕ)) :
    (lcSlots W.length (lcGroups G W tbl)).Nodup := by
  set k := W.length
  set gs := lcGroups G W tbl
  have hlen_le : ∀ g < gs.length, (gs.getD g []).length ≤ k := by
    intro g hg
    rw [List.getD_eq_getElem _ _ hg]
    exact (length_mem_lcGroups_le G W tbl (List.getElem_mem hg)).2
  have hnd_block : ∀ tag : ℕ, ((List.range gs.length).flatMap fun g =>
        (List.range (gs.getD g []).length).map fun t => (tag, g * k + t)).Nodup := by
    intro tag
    rw [List.nodup_flatMap]
    refine ⟨fun g hg => ?_, ?_⟩
    · exact List.Nodup.map (fun t₁ t₂ h => by
        simp only [Prod.mk.injEq] at h; omega) List.nodup_range
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_range] at hi hj
      simp only [List.getElem_range]
      intro x hx₁ hx₂
      simp only [List.mem_map, List.mem_range] at hx₁ hx₂
      obtain ⟨t₁, ht₁, rfl⟩ := hx₁
      obtain ⟨t₂, ht₂, heq⟩ := hx₂
      simp only [Prod.mk.injEq] at heq
      have h1 : t₁ < k := lt_of_lt_of_le ht₁ (hlen_le i hi)
      have h2 : t₂ < k := lt_of_lt_of_le ht₂ (hlen_le j hj)
      have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h1
      have hdiv := congrArg (· / k) heq.2
      rw [Nat.mul_comm i k, Nat.mul_comm j k, Nat.mul_add_div hk_pos, Nat.mul_add_div hk_pos,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hdiv
      omega
  unfold lcSlots
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range,
      hnd_block 1, ?_⟩, hnd_block 2, ?_⟩
  · intro x hx₁ y hx₂ hxy
    subst hxy
    simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, _, _, h⟩ := hx₂
    exact absurd (congrArg Prod.fst h) (by simp)
  · intro x hx₁ y hx₂ hxy
    subst hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hx₁ hx₂
    obtain ⟨_, _, _, _, h2⟩ := hx₂
    rcases hx₁ with ⟨_, _, h1⟩ | ⟨_, _, _, _, h1⟩
    · exact absurd (congrArg Prod.fst (h1.trans h2.symm)) (by simp)
    · exact absurd (congrArg Prod.fst (h1.trans h2.symm)) (by simp)

public theorem mem_lcVars_mem_lcSlots (I : ListColoringInstance) (W : List ℕ) (tbl : List (ℕ × ℕ))
    {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ lcVars I W (lcGroups I.graph W tbl)) :
    e.1 ∈ lcSlots W.length (lcGroups I.graph W tbl) := by
  simp only [lcVars, lcSlots, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range] at he ⊢
  rcases he with (⟨i, hi, _, _, rfl⟩ | ⟨g, hg, t, ht, _, _, _, _, rfl⟩) |
      ⟨g, hg, t, ht, _, _, _, _, rfl⟩
  · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inl (Or.inr ⟨g, hg, t, ht, rfl⟩)
  · exact Or.inr ⟨g, hg, t, ht, rfl⟩

public theorem evalNorm_lcF5_iff (G : Cslib.Complexity.Graph) (W : List ℕ)
    (vars : List ((ℕ × ℕ) × (ℕ × ℕ))) (v c : ℕ) (α : ℕ → Bool) :
    evalNorm true (lcF5 G W vars v c) α = true ↔
      ∀ m < vars.length, let e := vars.getD m ((0, 0), (0, 0))
        e.1.1 = 0 → G.toSimpleGraph.Adj v (W.getD e.1.2 0) → e.2.2 = c → α m = false := by
  simp only [lcF5, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_eq_true, List.mem_map,
    List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro hall m hm htag hadj hcol
    have h := hall [(m, false)] ⟨m, ⟨hm, ⟨htag, (isAdjB_eq_true_iff G _ _).2 hadj⟩, hcol⟩, rfl⟩
    simpa [evalNorm_zero, evalNorm_succ] using h
  · rintro hall _ ⟨m, ⟨hm, ⟨htag, hadjB⟩, hcol⟩, rfl⟩
    have hm' := hall m hm htag ((isAdjB_eq_true_iff G _ _).1 hadjB) hcol
    simpa [evalNorm_zero, evalNorm_succ] using hm'

public theorem evalNorm_lcF3Clauses_iff (I : ListColoringInstance) (W : List ℕ)
    (tbl : List (ℕ × ℕ)) (anc : List (ℕ × ℕ)) {u : ℕ} (hu : u ∈ tbl.map Prod.fst)
    (α : ℕ → Bool) (colW : ℕ → ℕ)
    (hW_iv : ∀ g < (lcGroups I.graph W tbl).length, let S := (lcGroups I.graph W tbl).getD g []
      ∀ c : ℕ, (∃ m < (lcVars I W (lcGroups I.graph W tbl)).length,
          let e := (lcVars I W (lcGroups I.graph W tbl)).getD m ((0, 0), (0, 0))
          e.1.1 = 2 ∧ e.1.2 / W.length = g ∧ α m = true ∧
          if e.1.2 % W.length + 1 < S.length then e.2.1 < c ∧ c < e.2.2
          else c < e.2.1 ∨ e.2.2 < c) ↔
        ∀ i ∈ S, c ≠ colW i) :
    evalNorm true (lcF3Clauses I W (lcGroups I.graph W tbl)
        (lcVars I W (lcGroups I.graph W tbl)) anc u) α = true ↔
      ∃ c, (u, c) ∈ I.lists ∧
        (∀ p ∈ anc, I.graph.toSimpleGraph.Adj u p.1 → c ≠ p.2) ∧
        (∀ i < W.length, I.graph.toSimpleGraph.Adj u (W.getD i 0) → c ≠ colW i) := by
  set gs := lcGroups I.graph W tbl
  set vars := lcVars I W gs
  set S := lcNbhdIdx I.graph W u
  have hS_mem : ∀ i, i ∈ S ↔ i < W.length ∧ I.graph.toSimpleGraph.Adj u (W.getD i 0) := by
    intro i
    simp only [S, lcNbhdIdx, List.mem_filter, List.mem_range, isAdjB_eq_true_iff]
  have hcompat : ∀ c, lcCompatAnc I.graph u c anc = true ↔
      ∀ p ∈ anc, I.graph.toSimpleGraph.Adj u p.1 → c ≠ p.2 := by
    intro c
    simp only [lcCompatAnc, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Bool.and_eq_true, isAdjB_eq_true_iff, beq_iff_eq]
    constructor
    · intro h p hp hadj heq
      exact h p hp ⟨hadj, heq.symm⟩
    · intro h p hp ⟨hadj, heq⟩
      exact h p hp hadj heq.symm
  dsimp only [lcF3Clauses]
  by_cases hSem : S.isEmpty = true
  · rw [ite_eq_left_iff.2 fun h => (h hSem).elim]
    have hSnil : S = [] := List.isEmpty_iff.1 hSem
    have hnoW : ∀ i < W.length, ¬I.graph.toSimpleGraph.Adj u (W.getD i 0) := fun i hi hadj => by
      have : i ∈ S := (hS_mem i).2 ⟨hi, hadj⟩
      rw [hSnil] at this; simp at this
    by_cases hal : (((I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 anc).map
        Prod.snd).isEmpty) = true
    · rw [ite_eq_left_iff.2 fun h => (h hal).elim]
      simp only [evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_cons, List.all_nil,
        Bool.and_true, List.any_nil, Bool.false_eq_true, false_iff]
      rintro ⟨c, hc, hanc, _⟩
      have hnil := List.isEmpty_iff.1 hal
      have hmem : c ∈ (I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 anc).map
          Prod.snd :=
        List.mem_map.2 ⟨(u, c), List.mem_filter.2 ⟨hc, by
          simp [(hcompat c).2 hanc]⟩, rfl⟩
      rw [hnil] at hmem; simp at hmem
    · rw [ite_eq_right_iff.2 fun h => (hal h).elim]
      simp only [evalNorm_succ, ↓reduceIte, List.all_nil, true_iff]
      have hne : ((I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 anc).map
          Prod.snd) ≠ [] := fun h => hal (List.isEmpty_iff.2 h)
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨u', c'⟩, ⟨hmem, rfl, hca⟩, rfl⟩ := hc
      exact ⟨c', hmem, (hcompat c').1 hca, fun i hi hadj => (hnoW i hi hadj).elim⟩
  · rw [ite_eq_right_iff.2 fun h => (hSem h).elim]
    have hS_in_gs : S ∈ gs := by
      simp only [gs, lcGroups, List.mem_dedup, List.mem_filter, List.mem_map, Bool.not_eq_true']
      exact ⟨⟨u, List.mem_map.1 hu, rfl⟩, by simpa [S] using Bool.eq_false_iff.2 hSem⟩
    set g := gs.idxOf S
    have hg : g < gs.length := List.idxOf_lt_length_iff.2 hS_in_gs
    have hgs_g : gs.getD g [] = S := by
      rw [List.getD_eq_getElem _ _ hg]
      exact List.getElem_idxOf hg
    simp only [evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_cons, List.all_nil,
      Bool.and_true, List.any_eq_true, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨m, ⟨hm, ⟨htag, hdiv⟩, ⟨c, hc_mem, hc_iv⟩⟩, rfl⟩, hα⟩
      simp only [evalNorm_zero, ↓reduceIte] at hα
      obtain ⟨⟨u', c'⟩, ⟨hlist, rfl, hca⟩, rfl⟩ := hc_mem
      refine ⟨c', hlist, (hcompat c').1 hca, fun i hi hadj => ?_⟩
      have hcond : if (vars.getD m ((0, 0), (0, 0))).1.2 % W.length + 1 < (gs.getD g []).length then
          (vars.getD m ((0, 0), (0, 0))).2.1 < c' ∧ c' < (vars.getD m ((0, 0), (0, 0))).2.2
        else c' < (vars.getD m ((0, 0), (0, 0))).2.1 ∨ (vars.getD m ((0, 0), (0, 0))).2.2 < c' := by
        rw [hgs_g]
        split_ifs at hc_iv ⊢
        · simpa [Bool.and_eq_true, decide_eq_true_eq] using hc_iv
        · simpa [Bool.or_eq_true, decide_eq_true_eq] using hc_iv
      have hne_all := (hW_iv g hg c').1 ⟨m, hm, htag, hdiv, hα, hcond⟩
      exact hne_all i (by rw [hgs_g]; exact (hS_mem i).2 ⟨hi, hadj⟩)
    · rintro ⟨c, hlist, hanc, hW⟩
      have hne_S : ∀ i ∈ gs.getD g [], c ≠ colW i := by
        rw [hgs_g]
        intro i hi
        obtain ⟨hi_lt, hadj⟩ := (hS_mem i).1 hi
        exact hW i hi_lt hadj
      obtain ⟨m, hm, htag, hdiv, hα, hcond⟩ := (hW_iv g hg c).2 hne_S
      refine ⟨(m, true), ⟨m, ⟨hm, ⟨htag, hdiv⟩, ⟨c, ?_, ?_⟩⟩, rfl⟩, ?_⟩
      · exact ⟨(u, c), ⟨hlist, rfl, (hcompat c).2 hanc⟩, rfl⟩
      · rw [hgs_g] at hcond
        split_ifs at hcond ⊢
        · simp only [decide_eq_true_eq]; exact hcond
        · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hcond
      · simpa [evalNorm_zero, evalNorm_succ] using hα

private lemma validElimTable_parent_eq_lc {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u p : ℕ} (hmem : (u, p) ∈ P) :
    (ElimForestData.mk P d).parentOf u = p := by
  have hnd := hval.1
  dsimp only [ElimForestData.parentOf_eq]
  cases hf : P.find? (fun q => q.1 == u) with
  | none =>
    exfalso
    have h := List.find?_eq_none.1 hf (u, p) hmem
    simp at h
  | some q =>
    have hq_mem : q ∈ P := List.mem_of_find?_eq_some hf
    have hq_fst : q.1 = u := beq_iff_eq.1 (List.find?_some (p := fun q : ℕ × ℕ => q.1 == u) hf)
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq_mem
    have hij : i = j := by
      have h1 : (P.map Prod.fst)[i]'(by simpa using hi) =
          (P.map Prod.fst)[j]'(by simpa using hj) := by
        simp [hi_eq, hj_eq, hq_fst]
      exact (List.Nodup.getElem_inj_iff hnd).1 h1
    subst hij
    have hqp : q = (u, p) := hj_eq.symm.trans hi_eq
    rw [hqp]

private lemma parentOf_fixed_iter_lc {F : ElimForestData} {u : ℕ} (hfix : F.parentOf u = u) :
    ∀ k : ℕ, (F.parentOf)^[k] u = u
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', parentOf_fixed_iter_lc hfix k, hfix]

private lemma validElimTable_no_cycle {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u : ℕ} (hu : u ∈ S) {m : ℕ}
    (hm : 1 ≤ m) (hcyc : ((ElimForestData.mk P d).parentOf)^[m] u = u) :
    (ElimForestData.mk P d).parentOf u = u := by
  set F := ElimForestData.mk P d
  obtain ⟨r, _, hrfix⟩ := hval.2.2.2.1 u hu
  have hiter_mul : ∀ n, (F.parentOf)^[n * m] u = u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Function.iterate_add_apply, hcyc, ih]
  have hge : r ≤ r * m := Nat.le_mul_of_pos_right r hm
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hge
  have hfix_r : (F.parentOf)^[r * m] u = (F.parentOf)^[r] u := by
    rw [hq, Nat.add_comm, Function.iterate_add_apply]
    exact parentOf_fixed_iter_lc hrfix q
  rw [hiter_mul r] at hfix_r
  rwa [hfix_r]

private lemma validElimTable_iter_mem {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u : ℕ} (hu : u ∈ S) :
    ∀ k : ℕ, ((ElimForestData.mk P d).parentOf)^[k] u ∈ S
  | 0 => hu
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hval.2.2.1 _ (validElimTable_iter_mem hval hu k)

/-- Number of parent steps needed for vertex `v` to reach a root in `ValidElimTable`. -/
public noncomputable def lcStepsToRoot {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) (v : ℕ) : ℕ :=
  if hv : v ∈ S then Nat.find (hval.2.2.2.1 v hv) else 0

public theorem lcStepsToRoot_lt {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S) :
    lcStepsToRoot hval v < d := by
  classical
  simp only [lcStepsToRoot, hv, ↓reduceDIte]
  exact (Nat.find_spec (hval.2.2.2.1 v hv)).1

public theorem lcStepsToRoot_fixed {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S) :
    let F := ElimForestData.mk P d
    F.parentOf ((F.parentOf)^[lcStepsToRoot hval v] v) =
      (F.parentOf)^[lcStepsToRoot hval v] v := by
  classical
  simp only [lcStepsToRoot, hv, ↓reduceDIte]
  exact (Nat.find_spec (hval.2.2.2.1 v hv)).2

public theorem lcStepsToRoot_parent {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S)
    (hne : (ElimForestData.mk P d).parentOf v ≠ v) :
    lcStepsToRoot hval ((ElimForestData.mk P d).parentOf v) + 1 = lcStepsToRoot hval v := by
  classical
  set F := ElimForestData.mk P d
  have hpv : F.parentOf v ∈ S := hval.2.2.1 v hv
  have hs_pos : 0 < lcStepsToRoot hval v := by
    by_contra hz
    have h0 : lcStepsToRoot hval v = 0 := by omega
    have hfix := lcStepsToRoot_fixed hval hv
    dsimp only at hfix
    rw [h0] at hfix
    exact hne hfix
  have hlt_v : lcStepsToRoot hval v < d := lcStepsToRoot_lt hval hv
  have hle1 : lcStepsToRoot hval (F.parentOf v) ≤ lcStepsToRoot hval v - 1 := by
    rw [show lcStepsToRoot hval (F.parentOf v) = Nat.find (hval.2.2.2.1 (F.parentOf v) hpv) from by
      simp [lcStepsToRoot, hpv]]
    refine Nat.find_min' (hval.2.2.2.1 (F.parentOf v) hpv) ⟨by omega, ?_⟩
    have hfix := lcStepsToRoot_fixed hval hv
    dsimp only at hfix
    have hsub : lcStepsToRoot hval v = (lcStepsToRoot hval v - 1) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply] at hfix
    exact hfix
  have hle2 : lcStepsToRoot hval v ≤ lcStepsToRoot hval (F.parentOf v) + 1 := by
    rw [show lcStepsToRoot hval v = Nat.find (hval.2.2.2.1 v hv) from by simp [lcStepsToRoot, hv]]
    refine Nat.find_min' (hval.2.2.2.1 v hv) ⟨by omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact lcStepsToRoot_fixed hval hpv
  omega

public theorem lcStepsToRoot_eq_zero {d : ℕ} {G : Cslib.Complexity.Graph} {rem : List ℕ}
    {tbl : List (ℕ × ℕ)} (hval : ValidElimTable (d + 1) G rem tbl) {v : ℕ} (hv : v ∈ rem)
    (hfix : (ElimForestData.mk tbl (d + 1)).parentOf v = v) :
    lcStepsToRoot hval v = 0 := by
  classical
  simp only [lcStepsToRoot, hv, ↓reduceDIte]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (hval.2.2.2.1 v hv) ⟨Nat.succ_pos _, hfix⟩)

private lemma evalNorm_append_true {t : ℕ} (f g : List (NormFormula t)) (α : ℕ → Bool) :
    evalNorm (t := t + 1) true (f ++ g) α =
      (evalNorm (t := t + 1) true f α && evalNorm (t := t + 1) true g α) := by
  simp [evalNorm_succ]

public theorem evalNorm_lcF6_iff (r : ℕ) (I : ListColoringInstance) (W rem : List ℕ)
    (tbl : List (ℕ × ℕ)) (hvalid : ValidElimTable (r + 2) I.graph rem tbl)
    (α : ℕ → Bool) (colW : ℕ → ℕ)
    (hW_f5 : ∀ v c, evalNorm true (lcF5 I.graph W (lcVars I W (lcGroups I.graph W tbl)) v c) α =
        true ↔ ∀ i < W.length, I.graph.toSimpleGraph.Adj v (W.getD i 0) → c ≠ colW i)
    (hW_iv : ∀ g < (lcGroups I.graph W tbl).length, let S := (lcGroups I.graph W tbl).getD g []
      ∀ c : ℕ, (∃ m < (lcVars I W (lcGroups I.graph W tbl)).length,
          let e := (lcVars I W (lcGroups I.graph W tbl)).getD m ((0, 0), (0, 0))
          e.1.1 = 2 ∧ e.1.2 / W.length = g ∧ α m = true ∧
          if e.1.2 % W.length + 1 < S.length then e.2.1 < c ∧ c < e.2.2
          else c < e.2.1 ∨ e.2.2 < c) ↔
        ∀ i ∈ S, c ≠ colW i) :
    let F := ElimForestData.mk tbl (r + 2)
    ∀ (k : ℕ) (v c : ℕ) (anc : List (ℕ × ℕ)), v ∈ rem →
      lcStepsToRoot hvalid v + k = r →
      (∀ p ∈ anc, p.1 ∈ rem ∧ lcStepsToRoot hvalid p.1 < lcStepsToRoot hvalid v) →
      (∀ a ∈ anc, ∀ b ∈ anc, a.1 = b.1 → a.2 = b.2) →
      (evalNorm true (lcF6 k I W (lcGroups I.graph W tbl)
          (lcVars I W (lcGroups I.graph W tbl)) tbl v c anc) α = true ↔
        ∃ η : ℕ → ℕ, η v = c ∧
          (∀ p ∈ anc, η p.1 = p.2) ∧
          (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) → u ≠ v → (u, η u) ∈ I.lists) ∧
          (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) →
            ∀ i < W.length, I.graph.toSimpleGraph.Adj u (W.getD i 0) → η u ≠ colW i) ∧
          (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) →
            ∀ w ∈ rem, (∃ t, (F.parentOf)^[t] w = v) →
              I.graph.toSimpleGraph.Adj u w → η u ≠ η w) ∧
          (∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) →
            u ≠ v → ∀ p ∈ anc, I.graph.toSimpleGraph.Adj u p.1 → η u ≠ p.2)) := by
  dsimp only
  set F := ElimForestData.mk tbl (r + 2)
  set gs := lcGroups I.graph W tbl
  set vars := lcVars I W gs
  have hchild_iff : ∀ v' u', u' ∈ (tbl.filter fun p => p.2 == v' && p.1 != v').map Prod.fst ↔
      u' ∈ rem ∧ F.parentOf u' = v' ∧ u' ≠ v' := by
    intro v' u'
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hmem, rfl, hne⟩, rfl⟩
      exact ⟨(hvalid.2.1 a).1 (List.mem_map.2 ⟨(a, b), hmem, rfl⟩),
        validElimTable_parent_eq_lc hvalid hmem, hne⟩
    · rintro ⟨hu, hpar, hne⟩
      have huP : u' ∈ tbl.map Prod.fst := (hvalid.2.1 u').2 hu
      obtain ⟨⟨a, b⟩, hmem, rfl⟩ := List.mem_map.1 huP
      have hb : b = v' := (validElimTable_parent_eq_lc hvalid hmem).symm.trans hpar
      exact ⟨(a, b), ⟨hmem, hb, hne⟩, rfl⟩
  have hsteps_iter : ∀ {u v' : ℕ}, u ∈ rem → ∀ t, (F.parentOf)^[t] u = v' →
      lcStepsToRoot hvalid v' ≤ lcStepsToRoot hvalid u ∧
      (u ≠ v' → lcStepsToRoot hvalid v' < lcStepsToRoot hvalid u) := by
    intro u v' hu t
    induction t generalizing u with
    | zero => intro h; subst h; exact ⟨le_rfl, fun h => (h rfl).elim⟩
    | succ t ih =>
      intro h
      rw [Function.iterate_succ_apply] at h
      by_cases hfix : F.parentOf u = u
      · rw [hfix, parentOf_fixed_iter_lc (F := F) hfix t] at h
        subst h; exact ⟨le_rfl, fun hne => (hne rfl).elim⟩
      · have hpu : F.parentOf u ∈ rem := hvalid.2.2.1 u hu
        have hstep := lcStepsToRoot_parent hvalid hu hfix
        change lcStepsToRoot hvalid (F.parentOf u) + 1 = lcStepsToRoot hvalid u at hstep
        have ⟨hle, _⟩ := ih hpu h
        exact ⟨by omega, fun _ => by omega⟩
  have hstep_to_child : ∀ {v' u' : ℕ}, u' ∈ rem → u' ≠ v' →
      ∀ t, (F.parentOf)^[t] u' = v' →
        ∃ ch ∈ rem, F.parentOf ch = v' ∧ ch ≠ v' ∧
          ∃ t' < t, (F.parentOf)^[t'] u' = ch := by
    intro v' u' hu hne t
    induction t generalizing u' with
    | zero => intro h; exact (hne h).elim
    | succ t ih =>
      intro h
      rw [Function.iterate_succ_apply] at h
      by_cases hp : F.parentOf u' = v'
      · exact ⟨u', hu, hp, hne, 0, Nat.succ_pos t, rfl⟩
      · obtain ⟨ch, hch, hchp, hchne, t', ht', ht'eq⟩ := ih (hvalid.2.2.1 u' hu) hp h
        exact ⟨ch, hch, hchp, hchne, t' + 1, Nat.succ_lt_succ ht', by
          rw [Function.iterate_succ_apply, ht'eq]⟩
  have huniq_ch : ∀ {v' w ch₁ ch₂ : ℕ}, w ∈ rem → ch₁ ∈ rem → ch₂ ∈ rem →
      F.parentOf ch₁ = v' → F.parentOf ch₂ = v' → ch₁ ≠ v' → ch₂ ≠ v' →
      (∃ t₁, (F.parentOf)^[t₁] w = ch₁) →
      (∃ t₂, (F.parentOf)^[t₂] w = ch₂) → ch₁ = ch₂ := by
    intro v' w ch₁ ch₂ _ hc₁ hc₂ hp₁ hp₂ hn₁ hn₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have hs1 := lcStepsToRoot_parent hvalid hc₁
      (show (ElimForestData.mk tbl (r + 2)).parentOf ch₁ ≠ ch₁ from hp₁.symm ▸ hn₁.symm)
    have hs2 := lcStepsToRoot_parent hvalid hc₂
      (show (ElimForestData.mk tbl (r + 2)).parentOf ch₂ ≠ ch₂ from hp₂.symm ▸ hn₂.symm)
    change lcStepsToRoot hvalid (F.parentOf ch₁) + 1 = lcStepsToRoot hvalid ch₁ at hs1
    change lcStepsToRoot hvalid (F.parentOf ch₂) + 1 = lcStepsToRoot hvalid ch₂ at hs2
    rw [hp₁] at hs1; rw [hp₂] at hs2
    by_contra hdiff
    rcases le_or_gt t₁ t₂ with hle | hgt
    · have h1 : (F.parentOf)^[t₂ - t₁] ch₁ = ch₂ := by
        rw [← ht₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, ht₂]
      have hlt := (hsteps_iter hc₁ _ h1).2 hdiff
      omega
    · have h1 : (F.parentOf)^[t₁ - t₂] ch₂ = ch₁ := by
        rw [← ht₂, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ht₁]
      have hlt := (hsteps_iter hc₂ _ h1).2 (Ne.symm hdiff)
      omega
  have hsub_disj_adj : ∀ {v' ch₁ ch₂ u₁ u₂ : ℕ},
      ch₁ ∈ rem → ch₂ ∈ rem → F.parentOf ch₁ = v' → F.parentOf ch₂ = v' →
      ch₁ ≠ v' → ch₂ ≠ v' → ch₁ ≠ ch₂ → u₁ ∈ rem → u₂ ∈ rem →
      (∃ t₁, (F.parentOf)^[t₁] u₁ = ch₁) →
      (∃ t₂, (F.parentOf)^[t₂] u₂ = ch₂) →
      ¬I.graph.toSimpleGraph.Adj u₁ u₂ := by
    intro v' ch₁ ch₂ u₁ u₂ hc₁ hc₂ hp₁ hp₂ hn₁ hn₂ hdiff hu₁ hu₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hadj
    have hcomp := hvalid.2.2.2.2 u₁ hu₁ u₂ hu₂ hadj
    rcases hcomp with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hdiff (huniq_ch hu₂ hc₁ hc₂ hp₁ hp₂ hn₁ hn₂
        ⟨t₁ + s, by rw [Function.iterate_add_apply, hs, ht₁]⟩ ⟨t₂, ht₂⟩)
    · exact hdiff (huniq_ch hu₁ hc₁ hc₂ hp₁ hp₂ hn₁ hn₂
        ⟨t₁, ht₁⟩ ⟨t₂ + s, by rw [Function.iterate_add_apply, hs, ht₂]⟩)
  intro k
  induction k with
  | zero =>
    intro v c anc hv hdepth hanc_lt hanc_fn
    have hanc_disj : ∀ p ∈ anc, p.1 ≠ v ∧ ∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) → p.1 ≠ u := by
      intro p hp
      have hlt := (hanc_lt p hp).2
      refine ⟨fun h => by subst h; omega, fun u hu ⟨s, hs⟩ heq => ?_⟩
      subst heq
      have := (hsteps_iter hu s hs).1
      omega
    -- Every proper descendant `u` of `v` is a direct child of `v` (since `lcStepsToRoot v = r`)
    have hch_all : ∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) →
        u = v ∨ (F.parentOf u = v ∧ u ≠ v) := by
      intro u hu ⟨t, ht⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · obtain ⟨ch, hch, hchp, hchne, t', _, ht'eq⟩ := hstep_to_child hu huv t ht
        have hs_ch : lcStepsToRoot hvalid ch = r + 1 := by
          have := lcStepsToRoot_parent hvalid hch
            (show (ElimForestData.mk tbl (r + 2)).parentOf ch ≠ ch from hchp.symm ▸ hchne.symm)
          change lcStepsToRoot hvalid (F.parentOf ch) + 1 = lcStepsToRoot hvalid ch at this
          rw [hchp] at this; omega
        have hs_u_lt : lcStepsToRoot hvalid u < r + 2 := lcStepsToRoot_lt hvalid hu
        have huch : u = ch := by
          by_contra hne_ch
          have := (hsteps_iter hu t' ht'eq).2 hne_ch
          omega
        subst huch
        exact Or.inr ⟨hchp, hchne⟩
    dsimp only [lcF6]
    rw [evalNorm_append_true (t := 1), Bool.and_eq_true, hW_f5 v c]
    have hflat : evalNorm (t := 2) true
        (((tbl.filter fun p => p.2 == v && p.1 != v).map Prod.fst).flatMap
          (lcF3Clauses I W gs vars ((v, c) :: anc))) α = true ↔
        ∀ u ∈ rem, F.parentOf u = v → u ≠ v →
          evalNorm true (lcF3Clauses I W gs vars ((v, c) :: anc) u) α = true := by
      simp only [evalNorm_succ, ↓reduceIte, List.all_eq_true, List.mem_flatMap]
      constructor
      · intro hall u hu hpu hne cl hcl
        exact hall cl ⟨u, (hchild_iff v u).2 ⟨hu, hpu, hne⟩, hcl⟩
      · rintro hall cl ⟨u, hu_ch, hcl⟩
        obtain ⟨hu, hpu, hne⟩ := (hchild_iff v u).1 hu_ch
        exact hall u hu hpu hne cl hcl
    rw [hflat]
    constructor
    · rintro ⟨hf5, hch⟩
      have hch_ex : ∀ u, (hu : u ∈ rem) → F.parentOf u = v → u ≠ v →
          ∃ cu, (u, cu) ∈ I.lists ∧
            (∀ p ∈ (v, c) :: anc, I.graph.toSimpleGraph.Adj u p.1 → cu ≠ p.2) ∧
            (∀ i < W.length, I.graph.toSimpleGraph.Adj u (W.getD i 0) → cu ≠ colW i) := by
        intro u hu hpu hne
        exact (evalNorm_lcF3Clauses_iff I W tbl ((v, c) :: anc)
          ((hvalid.2.1 u).2 hu) α colW hW_iv).1 (hch u hu hpu hne)
      classical
      let η : ℕ → ℕ := fun x =>
        if x = v then c
        else if h : ∃ p ∈ anc, p.1 = x then (Classical.choose h).2
        else if h : x ∈ rem ∧ F.parentOf x = v ∧ x ≠ v then
          Classical.choose (hch_ex x h.1 h.2.1 h.2.2)
        else 0
      refine ⟨η, by simp [η], ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hne : p.1 ≠ v := (hanc_disj p hp).1
        have hex : ∃ q ∈ anc, q.1 = p.1 := ⟨p, hp, rfl⟩
        simp only [η, hne, ↓reduceIte, hex, ↓reduceDIte]
        exact hanc_fn _ (Classical.choose_spec hex).1 p hp (Classical.choose_spec hex).2
      · intro u hu hreach huv
        have hch_u : F.parentOf u = v ∧ u ≠ v := (hch_all u hu hreach).resolve_left huv
        have hnot_anc : ¬∃ p ∈ anc, p.1 = u := by
          rintro ⟨p, hp, heq⟩; exact (hanc_disj p hp).2 u hu hreach heq
        have hcond : u ∈ rem ∧ F.parentOf u = v ∧ u ≠ v := ⟨hu, hch_u⟩
        simp only [η, huv, ↓reduceIte, hnot_anc, ↓reduceDIte]
        rw [dite_eq_left hcond]
        exact (Classical.choose_spec (hch_ex u hu hch_u.1 hch_u.2)).1
      · intro u hu hreach i hi hadj
        rcases hch_all u hu hreach with rfl | hch_u
        · simp only [η, ↓reduceIte]; exact hf5 i hi hadj
        · have hnot_anc : ¬∃ p ∈ anc, p.1 = u := by
            rintro ⟨p, hp, heq⟩; exact (hanc_disj p hp).2 u hu hreach heq
          have hcond : u ∈ rem ∧ F.parentOf u = v ∧ u ≠ v := ⟨hu, hch_u⟩
          simp only [η, hch_u.2, ↓reduceIte, hnot_anc, ↓reduceDIte]
          rw [dite_eq_left hcond]
          exact (Classical.choose_spec (hch_ex u hu hch_u.1 hch_u.2)).2.2 i hi hadj
      · intro u hu hru w hw hrw hadj
        rcases hch_all u hu hru with huv | hch_u
        · subst u
          rcases hch_all w hw hrw with hwv | hch_w
          · subst w; exact (hadj.ne rfl).elim
          · have hnot_anc : ¬∃ p ∈ anc, p.1 = w := by
              rintro ⟨p, hp, heq⟩; exact (hanc_disj p hp).2 w hw hrw heq
            have hcond : w ∈ rem ∧ F.parentOf w = v ∧ w ≠ v := ⟨hw, hch_w⟩
            simp only [η, ↓reduceIte, hch_w.2, hnot_anc, ↓reduceDIte]
            rw [dite_eq_left hcond]
            exact ((Classical.choose_spec (hch_ex w hw hch_w.1 hch_w.2)).2.1 (v, c)
              (List.mem_cons_self ..) hadj.symm).symm
        · rcases hch_all w hw hrw with hwv | hch_w
          · subst w
            have hnot_anc : ¬∃ p ∈ anc, p.1 = u := by
              rintro ⟨p, hp, heq⟩; exact (hanc_disj p hp).2 u hu hru heq
            have hcond : u ∈ rem ∧ F.parentOf u = v ∧ u ≠ v := ⟨hu, hch_u⟩
            simp only [η, ↓reduceIte, hch_u.2, hnot_anc, ↓reduceDIte]
            rw [dite_eq_left hcond]
            exact (Classical.choose_spec (hch_ex u hu hch_u.1 hch_u.2)).2.1 (v, c)
              (List.mem_cons_self ..) hadj
          · exact (hsub_disj_adj hu hw hch_u.1 hch_w.1 hch_u.2 hch_w.2 hadj.ne hu hw
              ⟨0, rfl⟩ ⟨0, rfl⟩ hadj).elim
      · intro u hu hru huv p hp hadj
        have hch_u : F.parentOf u = v ∧ u ≠ v := (hch_all u hu hru).resolve_left huv
        have hnot_anc : ¬∃ q ∈ anc, q.1 = u := by
          rintro ⟨q, hq, heq⟩; exact (hanc_disj q hq).2 u hu hru heq
        have hcond : u ∈ rem ∧ F.parentOf u = v ∧ u ≠ v := ⟨hu, hch_u⟩
        simp only [η, huv, ↓reduceIte, hnot_anc, ↓reduceDIte]
        rw [dite_eq_left hcond]
        exact (Classical.choose_spec (hch_ex u hu hch_u.1 hch_u.2)).2.1 p
          (List.mem_cons_of_mem _ hp) hadj
    · rintro ⟨η, hηv, _, hηdom, hηW, hηedge, hηanc_e⟩
      refine ⟨fun i hi hadj => hηv ▸ hηW v hv ⟨0, rfl⟩ i hi hadj, ?_⟩
      intro u hu hpu hne
      rw [evalNorm_lcF3Clauses_iff I W tbl ((v, c) :: anc) ((hvalid.2.1 u).2 hu) α colW hW_iv]
      refine ⟨η u, hηdom u hu ⟨1, hpu⟩ hne, ?_, hηW u hu ⟨1, hpu⟩⟩
      intro p hp hadj
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hηv ▸ hηedge u hu ⟨1, hpu⟩ v hv ⟨0, rfl⟩ hadj
      · exact hηanc_e u hu ⟨1, hpu⟩ hne p hp' hadj
  | succ k ih =>
    intro v c anc hv hdepth hanc_lt hanc_fn
    have hanc_disj : ∀ p ∈ anc, p.1 ≠ v ∧ ∀ u ∈ rem, (∃ t, (F.parentOf)^[t] u = v) → p.1 ≠ u := by
      intro p hp
      have hlt := (hanc_lt p hp).2
      refine ⟨fun h => by subst h; omega, fun u hu ⟨s, hs⟩ heq => ?_⟩
      subst heq
      have := (hsteps_iter hu s hs).1
      omega
    dsimp only [lcF6]
    rw [evalNorm_append_true (t := 2 * (k + 1) + 1), evalNorm_padFrom2, Bool.and_eq_true, hW_f5 v c]
    have hch_eval : evalNorm (t := 2 * (k + 1) + 2) true
        (((tbl.filter fun p => p.2 == v && p.1 != v).map Prod.fst).map fun u =>
          ((I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 ((v, c) :: anc)).map
            Prod.snd).map fun cu => lcF6 k I W gs vars tbl u cu ((v, c) :: anc)) α = true ↔
        ∀ u ∈ rem, F.parentOf u = v → u ≠ v →
          ∃ cu, (u, cu) ∈ I.lists ∧
            (∀ p ∈ (v, c) :: anc, I.graph.toSimpleGraph.Adj u p.1 → cu ≠ p.2) ∧
            evalNorm true (lcF6 k I W gs vars tbl u cu ((v, c) :: anc)) α = true := by
      change ((((tbl.filter fun p => p.2 == v && p.1 != v).map Prod.fst).map fun u =>
          ((I.lists.filter fun p => p.1 == u && lcCompatAnc I.graph u p.2 ((v, c) :: anc)).map
            Prod.snd).map fun cu => lcF6 k I W gs vars tbl u cu ((v, c) :: anc)).all fun dis =>
          dis.any fun sub => evalNorm true sub α) = true ↔ _
      rw [List.all_eq_true]
      constructor
      · intro hall u hu hpu hne
        have hu_ch := (hchild_iff v u).2 ⟨hu, hpu, hne⟩
        have hdis := hall _ (List.mem_map.2 ⟨u, hu_ch, rfl⟩)
        simp only [List.any_eq_true, List.mem_map, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq] at hdis
        obtain ⟨_, ⟨cu, ⟨⟨u', cu'⟩, ⟨hlist, rfl, hca⟩, rfl⟩, rfl⟩, hev⟩ := hdis
        refine ⟨cu', hlist, ?_, hev⟩
        intro p hp hadj heq
        simp only [lcCompatAnc, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Bool.and_eq_true, isAdjB_eq_true_iff, beq_iff_eq] at hca
        exact hca p hp ⟨hadj, heq.symm⟩
      · intro hall dis hdis
        obtain ⟨u, hu_ch, rfl⟩ := List.mem_map.1 hdis
        obtain ⟨hu, hpu, hne⟩ := (hchild_iff v u).1 hu_ch
        obtain ⟨cu, hlist, hcompat, hev⟩ := hall u hu hpu hne
        simp only [List.any_eq_true, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
        refine ⟨lcF6 k I W gs vars tbl u cu ((v, c) :: anc),
          ⟨cu, ⟨(u, cu), ⟨hlist, rfl, ?_⟩, rfl⟩, rfl⟩, hev⟩
        simp only [lcCompatAnc, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Bool.and_eq_true, isAdjB_eq_true_iff, beq_iff_eq]
        intro p hp ⟨hadj, heq⟩
        exact hcompat p hp hadj heq.symm
    rw [hch_eval]
    have hchild_hyp : ∀ u ∈ rem, F.parentOf u = v → u ≠ v →
        lcStepsToRoot hvalid u + k = r ∧
        (∀ p ∈ (v, c) :: anc, p.1 ∈ rem ∧ lcStepsToRoot hvalid p.1 < lcStepsToRoot hvalid u) ∧
        (∀ a ∈ (v, c) :: anc, ∀ b ∈ (v, c) :: anc, a.1 = b.1 → a.2 = b.2) := by
      intro u hu hpu hne
      have hsu : lcStepsToRoot hvalid v + 1 = lcStepsToRoot hvalid u := by
        have := lcStepsToRoot_parent hvalid hu
          (show (ElimForestData.mk tbl (r + 2)).parentOf u ≠ u from hpu.symm ▸ hne.symm)
        change lcStepsToRoot hvalid (F.parentOf u) + 1 = lcStepsToRoot hvalid u at this
        rwa [hpu] at this
      refine ⟨by omega, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨hv, by dsimp only; omega⟩
        · exact ⟨(hanc_lt p hp').1, by have := (hanc_lt p hp').2; omega⟩
      · intro a ha b hb hab
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · exact ((hanc_disj b hb').1 hab.symm).elim
        · exact ((hanc_disj a ha').1 hab).elim
        · exact hanc_fn a ha' b hb' hab
    constructor
    · rintro ⟨hf5, hch⟩
      have hch_sol : ∀ u, (hu : u ∈ rem) → F.parentOf u = v → u ≠ v →
          ∃ cu, (u, cu) ∈ I.lists ∧
            (∀ p ∈ (v, c) :: anc, I.graph.toSimpleGraph.Adj u p.1 → cu ≠ p.2) ∧
            ∃ η_u : ℕ → ℕ, η_u u = cu ∧
              (∀ p ∈ (v, c) :: anc, η_u p.1 = p.2) ∧
              (∀ w ∈ rem, (∃ t, (F.parentOf)^[t] w = u) → w ≠ u → (w, η_u w) ∈ I.lists) ∧
              (∀ w ∈ rem, (∃ t, (F.parentOf)^[t] w = u) →
                ∀ i < W.length, I.graph.toSimpleGraph.Adj w (W.getD i 0) → η_u w ≠ colW i) ∧
              (∀ w₁ ∈ rem, (∃ t, (F.parentOf)^[t] w₁ = u) →
                ∀ w₂ ∈ rem, (∃ t, (F.parentOf)^[t] w₂ = u) →
                  I.graph.toSimpleGraph.Adj w₁ w₂ → η_u w₁ ≠ η_u w₂) ∧
              (∀ w ∈ rem, (∃ t, (F.parentOf)^[t] w = u) →
                w ≠ u → ∀ p ∈ (v, c) :: anc, I.graph.toSimpleGraph.Adj w p.1 → η_u w ≠ p.2) := by
        intro u hu hpu hne
        obtain ⟨cu, hlist, hcomp, hev⟩ := hch u hu hpu hne
        obtain ⟨hdep_u, hlt_u, hfn_u⟩ := hchild_hyp u hu hpu hne
        exact ⟨cu, hlist, hcomp, (ih u cu ((v, c) :: anc) hu hdep_u hlt_u hfn_u).1 hev⟩
      classical
      let ηOfChild : ∀ u, u ∈ rem → F.parentOf u = v → u ≠ v → (ℕ → ℕ) :=
        fun u hu hpu hne => Classical.choose (Classical.choose_spec (hch_sol u hu hpu hne)).2.2
      let η : ℕ → ℕ := fun x =>
        if x = v then c
        else if h : ∃ p ∈ anc, p.1 = x then (Classical.choose h).2
        else if h : ∃ ch, ch ∈ rem ∧ F.parentOf ch = v ∧ ch ≠ v ∧
            ∃ t, (F.parentOf)^[t] x = ch then
          let ch := Classical.choose h
          let hch := Classical.choose_spec h
          ηOfChild ch hch.1 hch.2.1 hch.2.2.1 x
        else 0
      have hη_ch : ∀ {u x : ℕ}, (hu : u ∈ rem) → (hpu : F.parentOf u = v) →
          (hne : u ≠ v) → x ∈ rem → (∃ t, (F.parentOf)^[t] x = u) →
          η x = ηOfChild u hu hpu hne x := by
        intro u x hu hpu hne hx ⟨t, ht⟩
        have hsu : lcStepsToRoot hvalid v + 1 = lcStepsToRoot hvalid u := by
          have := lcStepsToRoot_parent hvalid hu
            (show (ElimForestData.mk tbl (r + 2)).parentOf u ≠ u from hpu.symm ▸ hne.symm)
          change lcStepsToRoot hvalid (F.parentOf u) + 1 = lcStepsToRoot hvalid u at this
          rwa [hpu] at this
        have hsx := (hsteps_iter hx t ht).1
        have hxv : x ≠ v := fun h => by subst h; omega
        have hnot_anc : ¬∃ p ∈ anc, p.1 = x := by
          rintro ⟨p, hp, rfl⟩; have := (hanc_lt p hp).2; omega
        have hex : ∃ ch, ch ∈ rem ∧ F.parentOf ch = v ∧ ch ≠ v ∧
            ∃ t, (F.parentOf)^[t] x = ch := ⟨u, hu, hpu, hne, t, ht⟩
        simp only [η, hxv, ↓reduceIte, hnot_anc, hex, ↓reduceDIte]
        have hch_eq : Classical.choose hex = u := by
          have hs := Classical.choose_spec hex
          exact huniq_ch hx hs.1 hu hs.2.1 hpu hs.2.2.1 hne hs.2.2.2 ⟨t, ht⟩
        have hcongr : ∀ (a b : ℕ) (ha : a ∈ rem) (hb : b ∈ rem) (hpa : F.parentOf a = v)
            (hpb : F.parentOf b = v) (hna : a ≠ v) (hnb : b ≠ v), a = b →
            ηOfChild a ha hpa hna x = ηOfChild b hb hpb hnb x := by
          rintro a _ ha hb hpa hpb hna hnb rfl; rfl
        exact hcongr (Classical.choose hex) u (Classical.choose_spec hex).1 hu
          (Classical.choose_spec hex).2.1 hpu (Classical.choose_spec hex).2.2.1 hne hch_eq
      refine ⟨η, by simp [η], ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hne : p.1 ≠ v := (hanc_disj p hp).1
        have hex : ∃ q ∈ anc, q.1 = p.1 := ⟨p, hp, rfl⟩
        simp only [η, hne, ↓reduceIte, hex, ↓reduceDIte]
        exact hanc_fn _ (Classical.choose_spec hex).1 p hp (Classical.choose_spec hex).2
      · intro w hw ⟨t, ht⟩ hwv
        obtain ⟨u, hu, hpu, hne, t', _, ht'eq⟩ := hstep_to_child hw hwv t ht
        rw [hη_ch hu hpu hne hw ⟨t', ht'eq⟩]
        have hspec := Classical.choose_spec (Classical.choose_spec (hch_sol u hu hpu hne)).2.2
        by_cases hwu : w = u
        · rw [hwu]; dsimp only [ηOfChild]; rw [hspec.1]
          exact (Classical.choose_spec (hch_sol u hu hpu hne)).1
        · exact hspec.2.2.1 w hw ⟨t', ht'eq⟩ hwu
      · intro w hw ⟨t, ht⟩ i hi hadj
        by_cases hwv : w = v
        · subst w; simp only [η, ↓reduceIte]; exact hf5 i hi hadj
        · obtain ⟨u, hu, hpu, hne, t', _, ht'eq⟩ := hstep_to_child hw hwv t ht
          rw [hη_ch hu hpu hne hw ⟨t', ht'eq⟩]
          have hspec := Classical.choose_spec (Classical.choose_spec (hch_sol u hu hpu hne)).2.2
          exact hspec.2.2.2.1 w hw ⟨t', ht'eq⟩ i hi hadj
      · intro w₁ hw₁ ⟨t₁, ht₁⟩ w₂ hw₂ ⟨t₂, ht₂⟩ hadj
        by_cases h1v : w₁ = v
        · subst w₁
          have h2v : w₂ ≠ v := hadj.ne.symm
          obtain ⟨u, hu, hpu, hne, t', _, ht'eq⟩ := hstep_to_child hw₂ h2v t₂ ht₂
          rw [hη_ch hu hpu hne hw₂ ⟨t', ht'eq⟩]
          simp only [η, ↓reduceIte]
          have hspec := Classical.choose_spec (Classical.choose_spec (hch_sol u hu hpu hne)).2.2
          by_cases h2u : w₂ = u
          · rw [h2u]; dsimp only [ηOfChild]; rw [hspec.1]
            exact ((Classical.choose_spec (hch_sol u hu hpu hne)).2.1 (v, c)
              (List.mem_cons_self ..) (h2u ▸ hadj.symm)).symm
          · exact (hspec.2.2.2.2.2 w₂ hw₂ ⟨t', ht'eq⟩ h2u (v, c)
              (List.mem_cons_self ..) hadj.symm).symm
        · by_cases h2v : w₂ = v
          · subst w₂
            obtain ⟨u, hu, hpu, hne, t', _, ht'eq⟩ := hstep_to_child hw₁ h1v t₁ ht₁
            rw [hη_ch hu hpu hne hw₁ ⟨t', ht'eq⟩]
            simp only [η, ↓reduceIte]
            have hspec := Classical.choose_spec (Classical.choose_spec (hch_sol u hu hpu hne)).2.2
            by_cases h1u : w₁ = u
            · rw [h1u]; dsimp only [ηOfChild]; rw [hspec.1]
              exact (Classical.choose_spec (hch_sol u hu hpu hne)).2.1 (v, c)
                (List.mem_cons_self ..) (h1u ▸ hadj)
            · exact hspec.2.2.2.2.2 w₁ hw₁ ⟨t', ht'eq⟩ h1u (v, c) (List.mem_cons_self ..) hadj
          · obtain ⟨u₁, hu₁, hp₁, hn₁, t₁', _, ht₁'⟩ := hstep_to_child hw₁ h1v t₁ ht₁
            obtain ⟨u₂, hu₂, hp₂, hn₂, t₂', _, ht₂'⟩ := hstep_to_child hw₂ h2v t₂ ht₂
            have hu_eq : u₁ = u₂ := by
              by_contra hdiff
              exact hsub_disj_adj hu₁ hu₂ hp₁ hp₂ hn₁ hn₂ hdiff hw₁ hw₂ ⟨t₁', ht₁'⟩ ⟨t₂', ht₂'⟩ hadj
            subst hu_eq
            rw [hη_ch hu₁ hp₁ hn₁ hw₁ ⟨t₁', ht₁'⟩, hη_ch hu₁ hp₁ hn₁ hw₂ ⟨t₂', ht₂'⟩]
            have hspec := Classical.choose_spec (Classical.choose_spec (hch_sol u₁ hu₁ hp₁ hn₁)).2.2
            exact hspec.2.2.2.2.1 w₁ hw₁ ⟨t₁', ht₁'⟩ w₂ hw₂ ⟨t₂', ht₂'⟩ hadj
      · intro w hw ⟨t, ht⟩ hwv p hp hadj
        obtain ⟨u, hu, hpu, hne, t', _, ht'eq⟩ := hstep_to_child hw hwv t ht
        rw [hη_ch hu hpu hne hw ⟨t', ht'eq⟩]
        have hspec := Classical.choose_spec (Classical.choose_spec (hch_sol u hu hpu hne)).2.2
        by_cases hwu : w = u
        · rw [hwu]; dsimp only [ηOfChild]; rw [hspec.1]
          exact (Classical.choose_spec (hch_sol u hu hpu hne)).2.1 p
            (List.mem_cons_of_mem _ hp) (hwu ▸ hadj)
        · exact hspec.2.2.2.2.2 w hw ⟨t', ht'eq⟩ hwu p (List.mem_cons_of_mem _ hp) hadj
    · rintro ⟨η, hηv, hηanc, hηdom, hηW, hηedge, hηanc_e⟩
      refine ⟨fun i hi hadj => hηv ▸ hηW v hv ⟨0, rfl⟩ i hi hadj, ?_⟩
      intro u hu hpu hne
      obtain ⟨hdep_u, hlt_u, hfn_u⟩ := hchild_hyp u hu hpu hne
      refine ⟨η u, hηdom u hu ⟨1, hpu⟩ hne, ?_, ?_⟩
      · intro p hp hadj
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hηv ▸ hηedge u hu ⟨1, hpu⟩ v hv ⟨0, rfl⟩ hadj
        · exact hηanc_e u hu ⟨1, hpu⟩ hne p hp' hadj
      · rw [ih u (η u) ((v, c) :: anc) hu hdep_u hlt_u hfn_u]
        have hsu : lcStepsToRoot hvalid v + 1 = lcStepsToRoot hvalid u := by
          have := lcStepsToRoot_parent hvalid hu
            (show (ElimForestData.mk tbl (r + 2)).parentOf u ≠ u from hpu.symm ▸ hne.symm)
          change lcStepsToRoot hvalid (F.parentOf u) + 1 = lcStepsToRoot hvalid u at this
          rwa [hpu] at this
        refine ⟨η, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hηv
          · exact hηanc p hp'
        · intro w hw ⟨t, ht⟩ _
          have hwv : w ≠ v := fun h => by subst h; have := (hsteps_iter hw t ht).1; omega
          exact hηdom w hw ⟨t + 1, by rw [Function.iterate_succ_apply', ht, hpu]⟩ hwv
        · intro w hw ⟨t, ht⟩
          exact hηW w hw ⟨t + 1, by rw [Function.iterate_succ_apply', ht, hpu]⟩
        · intro w₁ hw₁ ⟨t₁, ht₁⟩ w₂ hw₂ ⟨t₂, ht₂⟩
          exact hηedge w₁ hw₁ ⟨t₁ + 1, by rw [Function.iterate_succ_apply', ht₁, hpu]⟩
            w₂ hw₂ ⟨t₂ + 1, by rw [Function.iterate_succ_apply', ht₂, hpu]⟩
        · intro w hw ⟨t, ht⟩ _ p hp hadj
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hηv ▸ hηedge w hw ⟨t + 1, by rw [Function.iterate_succ_apply', ht, hpu]⟩
              v hv ⟨0, rfl⟩ hadj
          · have hwv : w ≠ v := fun h => by subst h; have := (hsteps_iter hw t ht).1; omega
            exact hηanc_e w hw ⟨t + 1, by rw [Function.iterate_succ_apply', ht, hpu]⟩ hwv p hp' hadj

end Papers.arxiv_2208_12543
