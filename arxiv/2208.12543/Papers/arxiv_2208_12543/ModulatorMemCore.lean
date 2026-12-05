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
import Papers.arxiv_2208_12543.ElimForestFinder
public import Papers.arxiv_2208_12543.ModulatorFPT
import Mathlib.Data.List.GetD

/-!
# `W[2d+1]`-Membership and Completeness for Modulator to Treedepth `d`

This module formalizes Appendix A.2 (`lemma:in`, `corollary:in2`) and Theorem 3 (`thm:oddW`) of
`arXiv:2208.12543`:

* `binCSPToNormOdd`: polynomial-time parameterized reduction from `BinCSP` parameterized by the
  modulator size to treedepth `d = m + 1` to `WeightedNormSAT (2 * (m + 1) + 1)`, using the
  polynomial-time bounded-approximation modulator and elimination-forest finder
  `approxModTreedepth`.
* `lem_mod_treedepth_membership` (Lemma `lemma:in`): for every `d ≥ 1`, `BinCSP` parameterized by
  `graphModToTreedepth d` is in `W[2d+1]`.
* `cor_mod_depthForest_membership` (Corollary `corollary:in2`): for every `d ≥ 1`, `BinCSP`
  parameterized by `graphModToDepthForest d` is in `W[2d+1]`.
* `thm_oddW` (Theorem `thm:oddW`): for every `d ≥ 1`, `BinCSP` is `W[2d+1]`-complete when
  parameterized by either `graphModToTreedepth d` or `graphModToDepthForest d`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Padding helpers for odd-level normalized formulas -/

/-- Pad a `1`-normalized formula to a `(2 * r + 1)`-normalized formula by double singleton
wrapping, preserving evaluation. -/
@[expose] def padFrom1 : (r : ℕ) → NormFormula 1 → NormFormula (2 * r + 1)
  | 0, f => f
  | r + 1, f => [[padFrom1 r f]]

/-- Pad a `3`-normalized formula to a `(2 * (m + 1) + 1)`-normalized formula by double singleton
wrapping, preserving evaluation. -/
@[expose] def padFrom3 : (m : ℕ) → NormFormula 3 → NormFormula (2 * (m + 1) + 1)
  | 0, f => f
  | m + 1, f => [[padFrom3 m f]]

theorem evalNorm_padFrom1 (r : ℕ) (f : NormFormula 1) (α : ℕ → Bool) :
    evalNorm true (padFrom1 r f) α = evalNorm true f α := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [padFrom1, evalNorm_succ, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
      Bool.false_eq_true, List.any_cons, List.any_nil, Bool.or_false]
    exact ih

theorem evalNorm_padFrom3 (m : ℕ) (f : NormFormula 3) (α : ℕ → Bool) :
    evalNorm true (padFrom3 m f) α = evalNorm true f α := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [padFrom3, evalNorm_succ, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
      Bool.false_eq_true, List.any_cons, List.any_nil, Bool.or_false]
    exact ih

/-! ### Recursive `(2d+1)`-normalized formula construction -/

/-- For a vertex `v` outside the modulator `W` assigned color `c`, conjunction of negated variables
forbidding every conflicting `(w, c')` assignment on `W`. -/
@[expose] def f5Single (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (v c : ℕ) : NormFormula 1 :=
  ((List.range entries.length).filter fun m =>
    let e := entries.getD m (0, 0)
    let w := W.getD e.1 0
    isAdjB I.graph v w && !allowsB I v w c e.2).map fun m => (m, false)

/-- Check that assigning color `cy` to `y` satisfies all constraints with assigned ancestors
in `anc`. -/
@[expose] def compatAnc (I : BinCSPInstance) (y cy : ℕ) (anc : List (ℕ × ℕ)) : Bool :=
  anc.all fun p => !isAdjB I.graph y p.1 || allowsB I y p.1 cy p.2

/-- Recursive formula `F^6(r, v, c, anc)` of alternation depth `2 * r + 1`: checks that `(v, c)` is
compatible with `W` and can be extended to all descendants of `v` in the elimination forest `P`. -/
@[expose] def f6Form : (r : ℕ) → BinCSPInstance → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) →
    ℕ → ℕ → List (ℕ × ℕ) → NormFormula (2 * r + 1)
  | 0, I, W, entries, _, v, c, _ =>
      f5Single I W entries v c
  | r + 1, I, W, entries, P, v, c, anc =>
      let children := (P.filter fun p => p.2 == v && p.1 != v).map Prod.fst
      let childForms : NormFormula (2 * (r + 1) + 1) :=
        children.map fun y =>
          (I.domains.filter fun d => d.1 == y && compatAnc I y d.2 anc).map fun d =>
            f6Form r I W entries P y d.2 ((y, d.2) :: anc)
      padFrom1 (r + 1) (f5Single I W entries v c) ++ childForms

/-- Formula `F^1` (as a `3`-normalized formula): each modulator vertex receives at least one value
from its domain. -/
@[expose] def modF1 (W : List ℕ) (entries : List (ℕ × ℕ)) : NormFormula 3 :=
  (List.range W.length).map fun idx =>
    ((List.range entries.length).filter fun m => (entries.getD m (0, 0)).1 == idx).map
      fun m => [(m, true)]

theorem modF1_eq (W : List ℕ) (entries : List (ℕ × ℕ)) :
    modF1 W entries = (
  (List.range W.length).map fun idx =>
    ((List.range entries.length).filter fun m => (entries.getD m (0, 0)).1 == idx).map
      fun m => [(m, true)]
    ) := rfl

/-- Formula `F^2` (as a `3`-normalized formula): every edge inside the modulator `W` receives an
allowed pair of values. -/
@[expose] def modF2 (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ)) : NormFormula 3 :=
  (List.range W.length).flatMap fun i =>
    ((List.range W.length).filter fun j =>
        isAdjB I.graph (W.getD i 0) (W.getD j 0)).map fun j =>
      ((List.range entries.length).filter fun m₁ =>
          (entries.getD m₁ (0, 0)).1 == i).flatMap fun m₁ =>
        ((List.range entries.length).filter fun m₂ =>
          (entries.getD m₂ (0, 0)).1 == j &&
          allowsB I (W.getD i 0) (W.getD j 0)
            (entries.getD m₁ (0, 0)).2 (entries.getD m₂ (0, 0)).2).map fun m₂ =>
          [(m₁, true), (m₂, true)]

theorem modF2_eq (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ)) :
    modF2 I W entries = (
  (List.range W.length).flatMap fun i =>
    ((List.range W.length).filter fun j =>
        isAdjB I.graph (W.getD i 0) (W.getD j 0)).map fun j =>
      ((List.range entries.length).filter fun m₁ =>
          (entries.getD m₁ (0, 0)).1 == i).flatMap fun m₁ =>
        ((List.range entries.length).filter fun m₂ =>
          (entries.getD m₂ (0, 0)).1 == j &&
          allowsB I (W.getD i 0) (W.getD j 0)
            (entries.getD m₁ (0, 0)).2 (entries.getD m₂ (0, 0)).2).map fun m₂ =>
          [(m₁, true), (m₂, true)]
    ) := rfl

/-- Formula `F^7` for depth `d = m + 1`: every root of `P` has a domain color extending to its
subtree. -/
@[expose] def modF7 (m : ℕ) (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (P : List (ℕ × ℕ)) : NormFormula (2 * (m + 1) + 1) :=
  let roots := (P.filter fun p => p.1 == p.2).map Prod.fst
  roots.map fun r =>
    (I.domains.filter fun d => d.1 == r).map fun d =>
      f6Form m I W entries P r d.2 [(r, d.2)]

theorem modF7_eq (m : ℕ) (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (P : List (ℕ × ℕ)) :
    modF7 m I W entries P = (
  let roots := (P.filter fun p => p.1 == p.2).map Prod.fst
  roots.map fun r =>
    (I.domains.filter fun d => d.1 == r).map fun d =>
      f6Form m I W entries P r d.2 [(r, d.2)]
    ) := rfl

/-- Polynomial-time parameterized reduction from `BinCSP` (modulator to treedepth `d = m + 1`) to
`WeightedNormSAT (2 * (m + 1) + 1)`. -/
@[expose] def binCSPToNormOdd (m : ℕ) (I : BinCSPInstance) :
    NormSATInstance (2 * (m + 1) + 1) :=
  let res := approxModTreedepth (m + 1) I.graph
  let W := res.1
  let P := res.2
  let entries := vcEntries W I.domains
  { numVars := entries.length
    formula := padFrom3 m (modF1 W entries) ++ padFrom3 m (modF2 I W entries) ++
      modF7 m I W entries P
    weight := W.length }

end

/-! ### Elimination-table tree structure lemmas -/

section ElimTreeHelpers

private lemma validElimTable_parent_eq {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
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

private lemma validElimTable_mem_of_parent {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u : ℕ} (hu : u ∈ S) :
    (u, (ElimForestData.mk P d).parentOf u) ∈ P := by
  have huP : u ∈ P.map Prod.fst := (hval.2.1 u).2 hu
  obtain ⟨⟨u', p⟩, hmem, heq⟩ := List.mem_map.1 huP
  dsimp only at heq
  subst heq
  have hp := validElimTable_parent_eq hval hmem
  rwa [hp]

private lemma validElimTable_parentOf_iter_mem {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {u : ℕ} (hu : u ∈ S) :
    ∀ k : ℕ, ((ElimForestData.mk P d).parentOf)^[k] u ∈ S
  | 0 => hu
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hval.2.2.1 _ (validElimTable_parentOf_iter_mem hval hu k)

private lemma parentOf_fixed_iterate {F : ElimForestData} {u : ℕ} (hfix : F.parentOf u = u) :
    ∀ k : ℕ, (F.parentOf)^[k] u = u
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', parentOf_fixed_iterate hfix k, hfix]

private lemma parentOf_fixed_ge {F : ElimForestData} {u : ℕ} {m k : ℕ}
    (hfix : F.parentOf ((F.parentOf)^[m] u) = (F.parentOf)^[m] u) (hle : m ≤ k) :
    (F.parentOf)^[k] u = (F.parentOf)^[m] u := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, Function.iterate_add_apply, parentOf_fixed_iterate hfix t]

/-- Depth (number of parent steps to a root) of a vertex `v ∈ S` in a valid elimination table. -/
private noncomputable def stepsToRoot {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) (v : ℕ) : ℕ :=
  if hv : v ∈ S then
    Nat.find (hval.2.2.2.1 v hv)
  else 0

private lemma stepsToRoot_lt {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S) :
    stepsToRoot hval v < d := by
  classical
  simp only [stepsToRoot, hv, ↓reduceDIte]
  exact (Nat.find_spec (hval.2.2.2.1 v hv)).1

private lemma stepsToRoot_fixed {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S) :
    let F := ElimForestData.mk P d
    F.parentOf ((F.parentOf)^[stepsToRoot hval v] v) = (F.parentOf)^[stepsToRoot hval v] v := by
  classical
  simp only [stepsToRoot, hv, ↓reduceDIte]
  exact (Nat.find_spec (hval.2.2.2.1 v hv)).2

private lemma stepsToRoot_min {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S) {k : ℕ}
    (hfix : (ElimForestData.mk P d).parentOf (((ElimForestData.mk P d).parentOf)^[k] v) =
      ((ElimForestData.mk P d).parentOf)^[k] v) :
    stepsToRoot hval v ≤ k := by
  classical
  simp only [stepsToRoot, hv, ↓reduceDIte]
  by_cases hkd : k < d
  · exact Nat.find_min' (hval.2.2.2.1 v hv) ⟨hkd, hfix⟩
  · have hlt := (Nat.find_spec (hval.2.2.2.1 v hv)).1
    omega

private lemma stepsToRoot_eq_zero_iff {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S) :
    stepsToRoot hval v = 0 ↔ (ElimForestData.mk P d).parentOf v = v := by
  constructor
  · intro h0
    have hf := stepsToRoot_fixed hval hv
    simpa [h0] using hf
  · intro hfix
    exact Nat.le_zero.1 (stepsToRoot_min hval hv (k := 0) (by simpa using hfix))

private lemma stepsToRoot_child {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v : ℕ} (hv : v ∈ S)
    (hne : (ElimForestData.mk P d).parentOf v ≠ v) :
    stepsToRoot hval v = stepsToRoot hval ((ElimForestData.mk P d).parentOf v) + 1 := by
  set F := ElimForestData.mk P d
  have hpv : F.parentOf v ∈ S := hval.2.2.1 v hv
  have hle1 : stepsToRoot hval v ≤ stepsToRoot hval (F.parentOf v) + 1 := by
    refine stepsToRoot_min hval hv ?_
    rw [Function.iterate_succ_apply]
    exact stepsToRoot_fixed hval hpv
  have hpos : 0 < stepsToRoot hval v := by
    by_contra h0
    have h0' : stepsToRoot hval v = 0 := by omega
    exact hne ((stepsToRoot_eq_zero_iff hval hv).1 h0')
  have hle2 : stepsToRoot hval (F.parentOf v) ≤ stepsToRoot hval v - 1 := by
    refine stepsToRoot_min hval hpv ?_
    have h1 := stepsToRoot_fixed hval hv
    have hsucc : stepsToRoot hval v - 1 + 1 = stepsToRoot hval v := by omega
    rw [← Function.iterate_succ_apply F.parentOf, Nat.succ_eq_add_one, hsucc]
    exact h1
  omega

private lemma stepsToRoot_strict_ancestor {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {a u : ℕ} (hu : u ∈ S)
    (hanc : (ElimForestData.mk P d).IsAncestor a u) :
    stepsToRoot hval a ≤ stepsToRoot hval u ∧
      (a ≠ u → stepsToRoot hval a < stepsToRoot hval u) ∧
      ((ElimForestData.mk P d).parentOf)^[stepsToRoot hval u - stepsToRoot hval a] u = a := by
  obtain ⟨k, hk⟩ := hanc
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply] at hk
    subst hk
    exact ⟨le_rfl, fun h => (h rfl).elim, by simp⟩
  | succ k ih =>
    set F := ElimForestData.mk P d
    rw [Function.iterate_succ_apply] at hk
    by_cases hfix : F.parentOf u = u
    · rw [hfix] at hk
      obtain ⟨h1, h2, h3⟩ := ih hu hk
      exact ⟨h1, h2, h3⟩
    · have hpu : F.parentOf u ∈ S := hval.2.2.1 u hu
      have hsc : stepsToRoot hval u = stepsToRoot hval (F.parentOf u) + 1 :=
        stepsToRoot_child hval hu hfix
      obtain ⟨h1, _, h3⟩ := ih hpu hk
      refine ⟨by omega, fun _ => by omega, ?_⟩
      have hsub : stepsToRoot hval u - stepsToRoot hval a =
          (stepsToRoot hval (F.parentOf u) - stepsToRoot hval a) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
      exact h3

private lemma mem_childrenOf_iff {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) (v y : ℕ) :
    y ∈ (P.filter fun p => p.2 == v && p.1 != v).map Prod.fst ↔
      y ∈ S ∧ (ElimForestData.mk P d).parentOf y = v ∧ y ≠ v := by
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨y', p⟩, ⟨hmem, rfl, hne⟩, rfl⟩
    have hyS : y' ∈ S := (hval.2.1 y').1 (List.mem_map.2 ⟨(y', p), hmem, rfl⟩)
    exact ⟨hyS, validElimTable_parent_eq hval hmem, hne⟩
  · rintro ⟨hyS, hpar, hne⟩
    refine ⟨(y, v), ⟨?_, rfl, hne⟩, rfl⟩
    rw [← hpar]
    exact validElimTable_mem_of_parent hval hyS

private lemma mem_rootsOf_iff {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) (r : ℕ) :
    r ∈ (P.filter fun p => p.1 == p.2).map Prod.fst ↔
      r ∈ S ∧ (ElimForestData.mk P d).parentOf r = r := by
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨r', p⟩, ⟨hmem, heq⟩, rfl⟩
    dsimp only at heq
    subst heq
    have hrS : r' ∈ S := (hval.2.1 r').1 (List.mem_map.2 ⟨(r', r'), hmem, rfl⟩)
    exact ⟨hrS, validElimTable_parent_eq hval hmem⟩
  · rintro ⟨hrS, hpar⟩
    refine ⟨(r, r), ⟨?_, rfl⟩, rfl⟩
    have h := validElimTable_mem_of_parent hval hrS
    rwa [hpar] at h

private lemma exists_unique_child_of_strict_desc {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v u : ℕ} (hu : u ∈ S)
    (hanc : (ElimForestData.mk P d).IsAncestor v u) (hne : u ≠ v) :
    ∃ y, y ∈ S ∧ (ElimForestData.mk P d).parentOf y = v ∧ y ≠ v ∧
      (ElimForestData.mk P d).IsAncestor y u ∧
      ∀ y', y' ∈ S → (ElimForestData.mk P d).parentOf y' = v → y' ≠ v →
        (ElimForestData.mk P d).IsAncestor y' u → y' = y := by
  set F := ElimForestData.mk P d
  obtain ⟨hle, hlt, hiter⟩ := stepsToRoot_strict_ancestor hval hu hanc
  have hlt' : stepsToRoot hval v < stepsToRoot hval u := hlt (Ne.symm hne)
  set t := stepsToRoot hval u - stepsToRoot hval v - 1
  set y := (F.parentOf)^[t] u
  have hyS : y ∈ S := validElimTable_parentOf_iter_mem hval hu t
  have hpar : F.parentOf y = v := by
    have hsucc : t + 1 = stepsToRoot hval u - stepsToRoot hval v := by omega
    rw [← Function.iterate_succ_apply' F.parentOf t u, Nat.succ_eq_add_one, hsucc]
    exact hiter
  have hy_anc : F.IsAncestor y u := ⟨t, rfl⟩
  have hy_ne : y ≠ v := by
    intro hyeq
    have hiter_y : (F.parentOf)^[t] u = v := hyeq
    have hsu := stepsToRoot_strict_ancestor hval hu hy_anc
    -- `stepsToRoot y = stepsToRoot v`, contradicting `t < stepsToRoot u - stepsToRoot v`
    have hstep_le : ∀ (z : ℕ) (hz : z ∈ S) (k : ℕ),
        stepsToRoot hval z ≤ stepsToRoot hval ((F.parentOf)^[k] z) + k := by
      intro z hz k
      induction k generalizing z with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        by_cases hzf : F.parentOf z = z
        · rw [hzf]
          have h0 := (stepsToRoot_eq_zero_iff hval hz).2 hzf
          omega
        · have hsc : stepsToRoot hval z = stepsToRoot hval (F.parentOf z) + 1 :=
            stepsToRoot_child hval hz hzf
          have ih' := ih (F.parentOf z) (hval.2.2.1 z hz)
          omega
    have hbound := hstep_le u hu t
    rw [hiter_y] at hbound
    omega
  refine ⟨y, hyS, hpar, hy_ne, hy_anc, ?_⟩
  intro y' hy'S hpar' hy'_ne hy'_anc
  have hsy' : stepsToRoot hval y' = stepsToRoot hval v + 1 := by
    rw [stepsToRoot_child hval hy'S (by rw [hpar']; exact hy'_ne.symm), hpar']
  have hsy : stepsToRoot hval y = stepsToRoot hval v + 1 := by
    rw [stepsToRoot_child hval hyS (by rw [hpar]; exact hy_ne.symm), hpar]
  obtain ⟨_, _, hiter'⟩ := stepsToRoot_strict_ancestor hval hu hy'_anc
  obtain ⟨_, _, hiter_y⟩ := stepsToRoot_strict_ancestor hval hu hy_anc
  have hsub_eq : stepsToRoot hval u - stepsToRoot hval y' =
      stepsToRoot hval u - stepsToRoot hval y := by omega
  rw [← hiter', hsub_eq, hiter_y]

private lemma isAncestor_child_iff {d : ℕ} {P : List (ℕ × ℕ)} {v y a : ℕ}
    (hpar : (ElimForestData.mk P d).parentOf y = v) :
    (ElimForestData.mk P d).IsAncestor a y ↔ a = y ∨ (ElimForestData.mk P d).IsAncestor a v := by
  set F := ElimForestData.mk P d
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl hk.symm
    | succ k =>
      rw [Function.iterate_succ_apply, hpar] at hk
      exact Or.inr ⟨k, hk⟩
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply, hpar]; exact hk⟩

private lemma not_isAncestor_child_parent {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (hval : ValidElimTable d G S P) {v y : ℕ} (hyS : y ∈ S) (hvS : v ∈ S)
    (hpar : (ElimForestData.mk P d).parentOf y = v) (hne : y ≠ v) :
    ¬ (ElimForestData.mk P d).IsAncestor y v := by
  intro hanc
  have h1 := (stepsToRoot_strict_ancestor hval hvS hanc).1
  have h2 := stepsToRoot_child hval hyS (by rw [hpar]; exact hne.symm)
  rw [hpar] at h2
  omega

end ElimTreeHelpers

/-! ### Correctness of `binCSPToNormOdd` -/

section ModMemCorrectness

private theorem evalNorm_f5Single_iff {I : BinCSPInstance} {W : List ℕ}
    {entries : List (ℕ × ℕ)} {x : Cslib.BitString entries.length}
    {mOf : (idx : ℕ) → idx < W.length → ℕ}
    (hmOf_lt : ∀ idx (hidx : idx < W.length), mOf idx hidx < entries.length)
    (hmOf_fst : ∀ idx (hidx : idx < W.length), (entries.getD (mOf idx hidx) (0, 0)).1 = idx)
    (hmOf_true : ∀ idx (hidx : idx < W.length), bitAssign x (mOf idx hidx) = true)
    (hEntryDom : ∀ m < entries.length, (entries.getD m (0, 0)).1 < W.length)
    (hrow_uniq : ∀ m (hm : m < entries.length), bitAssign x m = true →
      m = mOf (entries.getD m (0, 0)).1 (hEntryDom m hm))
    (v c : ℕ) :
    evalNorm true (f5Single I W entries v c) (bitAssign x) = true ↔
      ∀ idx (hidx : idx < W.length), I.graph.toSimpleGraph.Adj v (W.getD idx 0) →
        I.allows v (W.getD idx 0) c (entries.getD (mOf idx hidx) (0, 0)).2 := by
  simp only [f5Single, evalNorm_zero, evalNorm_succ, ↓reduceIte, List.all_map, List.all_eq_true,
    List.mem_filter,
    List.mem_range, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, Function.comp_apply]
  constructor
  · intro hall idx hidx hadj
    by_contra hnall
    have hadjB : isAdjB I.graph v (W.getD idx 0) = true := (isAdjB_eq_true_iff I.graph _ _).2 hadj
    have hnallB : allowsB I v (W.getD idx 0) c (entries.getD (mOf idx hidx) (0, 0)).2 = false :=
      Bool.eq_false_iff.2 fun h => hnall ((allowsB_eq_true_iff I _ _ _ _).1 h)
    have hbf := hall (mOf idx hidx) ⟨hmOf_lt idx hidx, by rw [hmOf_fst idx hidx]; exact hadjB,
      by rw [hmOf_fst idx hidx]; exact hnallB⟩
    exact Bool.noConfusion ((hmOf_true idx hidx).symm.trans hbf)
  · intro hall m ⟨hm, hadjB, hnallB⟩
    by_contra hnt
    have hbt : bitAssign x m = true := by
      cases h : bitAssign x m with | true => rfl | false => exact (hnt h).elim
    have hmeq := hrow_uniq m hm hbt
    set idx := (entries.getD m (0, 0)).1
    have hidx : idx < W.length := hEntryDom m hm
    have hadj := (isAdjB_eq_true_iff I.graph _ _).1 hadjB
    have hallow := hall idx hidx hadj
    have hallowB : allowsB I v (W.getD idx 0) c (entries.getD (mOf idx hidx) (0, 0)).2 = true :=
      (allowsB_eq_true_iff I _ _ _ _).2 hallow
    rw [← hmeq] at hallowB
    exact Bool.noConfusion (hnallB.symm.trans hallowB)

private theorem evalNorm_f6Form_iff {m : ℕ} {I : BinCSPInstance} {W : List ℕ}
    {entries : List (ℕ × ℕ)} {rem : List ℕ} {P : List (ℕ × ℕ)}
    (hval : ValidElimTable (m + 1) I.graph rem P)
    {x : Cslib.BitString entries.length}
    {mOf : (idx : ℕ) → idx < W.length → ℕ}
    (hmOf_lt : ∀ idx (hidx : idx < W.length), mOf idx hidx < entries.length)
    (hmOf_fst : ∀ idx (hidx : idx < W.length), (entries.getD (mOf idx hidx) (0, 0)).1 = idx)
    (hmOf_true : ∀ idx (hidx : idx < W.length), bitAssign x (mOf idx hidx) = true)
    (hEntryDom : ∀ k < entries.length, (entries.getD k (0, 0)).1 < W.length)
    (hrow_uniq : ∀ k (hk : k < entries.length), bitAssign x k = true →
      k = mOf (entries.getD k (0, 0)).1 (hEntryDom k hk)) :
    ∀ (r : ℕ) (v c : ℕ) (anc : List (ℕ × ℕ)), v ∈ rem → stepsToRoot hval v + r = m →
      (anc.map Prod.fst).Nodup →
      (∀ a, a ∈ anc.map Prod.fst ↔ (ElimForestData.mk P (m + 1)).IsAncestor a v) →
      (v, c) ∈ anc →
      (evalNorm true (f6Form r I W entries P v c anc) (bitAssign x) = true ↔
        ∃ η : ℕ → ℕ, (∀ p ∈ anc, η p.1 = p.2) ∧
          (∀ u ∈ rem, (ElimForestData.mk P (m + 1)).IsAncestor v u → u ≠ v →
            (u, η u) ∈ I.domains) ∧
          (∀ u ∈ rem, (ElimForestData.mk P (m + 1)).IsAncestor v u →
            ∀ idx (hidx : idx < W.length), I.graph.toSimpleGraph.Adj u (W.getD idx 0) →
              I.allows u (W.getD idx 0) (η u) (entries.getD (mOf idx hidx) (0, 0)).2) ∧
          (∀ u ∈ rem, (ElimForestData.mk P (m + 1)).IsAncestor v u → u ≠ v →
            ∀ a ∈ rem, (ElimForestData.mk P (m + 1)).IsAncestor a u →
              I.graph.toSimpleGraph.Adj u a → I.allows u a (η u) (η a))) := by
  set F := ElimForestData.mk P (m + 1)
  have hvalW := evalNorm_f5Single_iff (I := I) hmOf_lt hmOf_fst hmOf_true hEntryDom hrow_uniq
  intro r
  induction r with
  | zero =>
    intro v c anc hv hr hanc_nd hanc_set hvc_mem
    have hno_desc : ∀ u ∈ rem, F.IsAncestor v u → u = v := by
      intro u hu hanc
      by_contra hne
      have hlt := (stepsToRoot_strict_ancestor hval hu hanc).2.1 (Ne.symm hne)
      have hbd := stepsToRoot_lt hval hu
      omega
    dsimp only [f6Form]
    rw [hvalW v c]
    constructor
    · intro hW
      refine ⟨fun u => (anc.find? fun p => p.1 == u).elim 0 Prod.snd, ?_, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only
        cases hf : anc.find? (fun q => q.1 == p.1) with
        | none =>
          exfalso
          have h := List.find?_eq_none.1 hf p hp
          simp at h
        | some q =>
          have hq_mem := List.mem_of_find?_eq_some hf
          have hq_fst : q.1 = p.1 :=
            beq_iff_eq.1 (List.find?_some (p := fun q : ℕ × ℕ => q.1 == p.1) hf)
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hp
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq_mem
          have hij : i = j := by
            have h1 : (anc.map Prod.fst)[i]'(by simpa using hi) =
                (anc.map Prod.fst)[j]'(by simpa using hj) := by simp [hi_eq, hj_eq, hq_fst]
            exact (List.Nodup.getElem_inj_iff hanc_nd).1 h1
          subst hij
          have hqp : q = p := hj_eq.symm.trans hi_eq
          rw [hqp]
          rfl
      · intro u hu hanc hne
        exact (hne (hno_desc u hu hanc)).elim
      · intro u hu hanc idx hidx hadj
        have huv := hno_desc u hu hanc
        subst u
        have hfv : (anc.find? fun p => p.1 == v).elim 0 Prod.snd = c := by
          cases hf : anc.find? (fun q => q.1 == v) with
          | none =>
            exfalso
            have h := List.find?_eq_none.1 hf (v, c) hvc_mem
            simp at h
          | some q =>
            have hq_mem := List.mem_of_find?_eq_some hf
            have hq_fst : q.1 = v :=
              beq_iff_eq.1 (List.find?_some (p := fun q : ℕ × ℕ => q.1 == v) hf)
            obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hvc_mem
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq_mem
            have hij : i = j := by
              have h1 : (anc.map Prod.fst)[i]'(by simpa using hi) =
                  (anc.map Prod.fst)[j]'(by simpa using hj) := by simp [hi_eq, hj_eq, hq_fst]
              exact (List.Nodup.getElem_inj_iff hanc_nd).1 h1
            subst hij
            have hqp : q = (v, c) := hj_eq.symm.trans hi_eq
            rw [hqp]
            rfl
        dsimp only
        rw [hfv]
        exact hW idx hidx hadj
      · intro u hu hanc hne
        exact (hne (hno_desc u hu hanc)).elim
    · rintro ⟨η, hη_anc, _, hη_W, _⟩ idx hidx hadj
      have hηv : η v = c := hη_anc (v, c) hvc_mem
      rw [← hηv]
      exact hη_W v hv ⟨0, rfl⟩ idx hidx hadj
  | succ r ih =>
    intro v c anc hv hr hanc_nd hanc_set hvc_mem
    dsimp only [f6Form]
    set ch := (P.filter fun p => p.2 == v && p.1 != v).map Prod.fst
    have hsplit : evalNorm true
        (padFrom1 (r + 1) (f5Single I W entries v c) ++
          ch.map fun y =>
            (I.domains.filter fun d => d.1 == y && compatAnc I y d.2 anc).map fun d =>
              f6Form r I W entries P y d.2 ((y, d.2) :: anc)) (bitAssign x) = true ↔
        evalNorm true (f5Single I W entries v c) (bitAssign x) = true ∧
        ∀ y ∈ ch, ∃ cy, (y, cy) ∈ I.domains ∧ compatAnc I y cy anc = true ∧
            evalNorm true (f6Form r I W entries P y cy ((y, cy) :: anc)) (bitAssign x) = true := by
      have happ : ∀ (A B : NormFormula (2 * (r + 1) + 1)), evalNorm true (A ++ B) (bitAssign x) =
            (evalNorm true A (bitAssign x) && evalNorm true B (bitAssign x)) := by
        intro A B
        simp only [evalNorm_succ, ↓reduceIte, List.all_append]
      rw [happ, Bool.and_eq_true, evalNorm_padFrom1]
      refine and_congr Iff.rfl ?_
      have hstep : ∀ (B : NormFormula (2 * (r + 1) + 1)),
          evalNorm true B (bitAssign x) = B.all (fun f => evalNorm false f (bitAssign x)) :=
        fun B => by simp only [evalNorm_succ, ↓reduceIte]
      rw [hstep]
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]
      constructor
      · intro hall y hy
        have h1 := hall y hy
        change ((I.domains.filter fun d => d.1 == y && compatAnc I y d.2 anc).map fun d =>
          f6Form r I W entries P y d.2 ((y, d.2) :: anc)).any
            (fun f => evalNorm true f (bitAssign x)) = true at h1
        simp only [List.any_map, List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
          Function.comp_apply] at h1
        obtain ⟨⟨y', cy⟩, ⟨hdom, heq, hcomp⟩, hev⟩ := h1
        dsimp only at heq
        subst y'
        exact ⟨cy, hdom, hcomp, hev⟩
      · intro hall y hy
        obtain ⟨cy, hdom, hcomp, hev⟩ := hall y hy
        change ((I.domains.filter fun d => d.1 == y && compatAnc I y d.2 anc).map fun d =>
          f6Form r I W entries P y d.2 ((y, d.2) :: anc)).any
            (fun f => evalNorm true f (bitAssign x)) = true
        simp only [List.any_map, List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
          Function.comp_apply]
        exact ⟨(y, cy), ⟨hdom, rfl, hcomp⟩, hev⟩
    rw [hsplit, hvalW v c]
    have hchild_hyp : ∀ y (hyS : y ∈ rem) (hpar : F.parentOf y = v) (hne : y ≠ v) (cy : ℕ),
        stepsToRoot hval y + r = m ∧
        (((y, cy) :: anc).map Prod.fst).Nodup ∧
        (∀ a, a ∈ ((y, cy) :: anc).map Prod.fst ↔ F.IsAncestor a y) ∧
        (y, cy) ∈ (y, cy) :: anc := by
      intro y hyS hpar hne cy
      have hsc := stepsToRoot_child hval hyS (by rw [hpar]; exact hne.symm)
      rw [hpar] at hsc
      refine ⟨by omega, ?_, ?_, List.mem_cons_self ..⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hanc_nd⟩
        intro hy_in
        exact not_isAncestor_child_parent hval hyS hv hpar hne ((hanc_set y).1 hy_in)
      · intro a
        simp only [List.map_cons, List.mem_cons]
        rw [hanc_set a, isAncestor_child_iff hpar]
    constructor
    · rintro ⟨hW, hch⟩
      -- For each child `y`, extract color `cy` and subtree assignment `η_y`
      have hch_ex : ∀ y, y ∈ rem → F.parentOf y = v → y ≠ v →
          ∃ (cy : ℕ) (η_y : ℕ → ℕ), (y, cy) ∈ I.domains ∧ compatAnc I y cy anc = true ∧
            (∀ p ∈ (y, cy) :: anc, η_y p.1 = p.2) ∧
            (∀ u ∈ rem, F.IsAncestor y u → u ≠ y → (u, η_y u) ∈ I.domains) ∧
            (∀ u ∈ rem, F.IsAncestor y u →
              ∀ idx (hidx : idx < W.length), I.graph.toSimpleGraph.Adj u (W.getD idx 0) →
                I.allows u (W.getD idx 0) (η_y u) (entries.getD (mOf idx hidx) (0, 0)).2) ∧
            (∀ u ∈ rem, F.IsAncestor y u → u ≠ y →
              ∀ a ∈ rem, F.IsAncestor a u → I.graph.toSimpleGraph.Adj u a →
                I.allows u a (η_y u) (η_y a)) := by
        intro y hyS hpar hne
        have hy_mem := (mem_childrenOf_iff hval v y).2 ⟨hyS, hpar, hne⟩
        obtain ⟨cy, hdom, hcomp, hev⟩ := hch y hy_mem
        obtain ⟨h1, h2, h3, h4⟩ := hchild_hyp y hyS hpar hne cy
        obtain ⟨η_y, hη1, hη2, hη3, hη4⟩ := (ih y cy ((y, cy) :: anc) hyS h1 h2 h3 h4).1 hev
        exact ⟨cy, η_y, hdom, hcomp, hη1, hη2, hη3, hη4⟩
      classical
      choose cyOf ηOf hcy_dom hcy_comp hη_anc hη_dom hη_W hη_edge using hch_ex
      let η : ℕ → ℕ := fun u =>
        if h : ∃ y, ∃ (hy : y ∈ rem) (hp : F.parentOf y = v) (hn : y ≠ v), F.IsAncestor y u then
          ηOf h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
            h.choose_spec.choose_spec.choose_spec.choose u
        else
          (anc.find? fun p => p.1 == u).elim 0 Prod.snd
      -- `η` agrees with `anc`
      have hη_on_anc : ∀ p ∈ anc, η p.1 = p.2 := by
        intro p hp
        have hno_ch : ¬ ∃ y, ∃ (_ : y ∈ rem) (_ : F.parentOf y = v) (_ : y ≠ v),
            F.IsAncestor y p.1 := by
          rintro ⟨y, hyS, hpar, hne, hy_p⟩
          have hp_v : F.IsAncestor p.1 v := (hanc_set p.1).1 (List.mem_map.2 ⟨p, hp, rfl⟩)
          obtain ⟨k₁, hk₁⟩ := hy_p
          obtain ⟨k₂, hk₂⟩ := hp_v
          have hy_v : F.IsAncestor y v := ⟨k₁ + k₂, by
            rw [Function.iterate_add_apply, hk₂, hk₁]⟩
          exact not_isAncestor_child_parent hval hyS hv hpar hne hy_v
        simp only [η, hno_ch, ↓reduceDIte]
        cases hf : anc.find? (fun q => q.1 == p.1) with
        | none =>
          exfalso
          have h := List.find?_eq_none.1 hf p hp
          simp at h
        | some q =>
          have hq_mem := List.mem_of_find?_eq_some hf
          have hq_fst : q.1 = p.1 :=
            beq_iff_eq.1 (List.find?_some (p := fun q : ℕ × ℕ => q.1 == p.1) hf)
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hp
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq_mem
          have hij : i = j := by
            have h1 : (anc.map Prod.fst)[i]'(by simpa using hi) =
                (anc.map Prod.fst)[j]'(by simpa using hj) := by simp [hi_eq, hj_eq, hq_fst]
            exact (List.Nodup.getElem_inj_iff hanc_nd).1 h1
          subst hij
          have hqp : q = p := hj_eq.symm.trans hi_eq
          rw [hqp]
          rfl
      -- `η` agrees with `ηOf y` on every `u ∈ rem` in `y`'s subtree
      have hη_on_sub : ∀ y (hy : y ∈ rem) (hp : F.parentOf y = v) (hn : y ≠ v)
          {u : ℕ} (hu : u ∈ rem) (hyu : F.IsAncestor y u), η u = ηOf y hy hp hn u := by
        intro y hy hp hn u hu hyu
        have hex : ∃ y', ∃ (_ : y' ∈ rem) (_ : F.parentOf y' = v) (_ : y' ≠ v),
            F.IsAncestor y' u := ⟨y, hy, hp, hn, hyu⟩
        simp only [η, hex, ↓reduceDIte]
        have hvu : F.IsAncestor v u := by
          obtain ⟨k, hk⟩ := hyu
          exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hp]⟩
        have hunv : u ≠ v := by
          intro huv
          subst huv
          exact not_isAncestor_child_parent hval hy hv hp hn hyu
        obtain ⟨y₀, _, _, _, _, huniq⟩ := exists_unique_child_of_strict_desc hval hu hvu hunv
        have h1 := huniq y hy hp hn hyu
        have h2 := huniq hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose
          hex.choose_spec.choose_spec.choose_spec.choose
          hex.choose_spec.choose_spec.choose_spec.choose_spec
        have heq : hex.choose = y := h2.trans h1.symm
        congr 1
      refine ⟨η, hη_on_anc, ?_, ?_, ?_⟩
      · intro u hu hvu hunv
        obtain ⟨y, hy, hp, hn, hyu, _⟩ := exists_unique_child_of_strict_desc hval hu hvu hunv
        rw [hη_on_sub y hy hp hn hu hyu]
        by_cases huy : u = y
        · subst u
          rw [hη_anc y hy hp hn (y, cyOf y hy hp hn) (List.mem_cons_self ..)]
          exact hcy_dom y hy hp hn
        · exact hη_dom y hy hp hn u hu hyu huy
      · intro u hu hvu idx hidx hadj
        by_cases huv : u = v
        · subst huv
          rw [hη_on_anc (u, c) hvc_mem]
          exact hW idx hidx hadj
        · obtain ⟨y, hy, hp, hn, hyu, _⟩ := exists_unique_child_of_strict_desc hval hu hvu huv
          rw [hη_on_sub y hy hp hn hu hyu]
          exact hη_W y hy hp hn u hu hyu idx hidx hadj
      · intro u hu hvu hunv a ha hau hadj
        obtain ⟨y, hy, hp, hn, hyu, _⟩ := exists_unique_child_of_strict_desc hval hu hvu hunv
        by_cases huy : u = y
        · subst huy
          have ha_ne_u : a ≠ u := hadj.ne.symm
          have ha_anc_v : F.IsAncestor a v := by
            rcases (isAncestor_child_iff hp).1 hau with rfl | h
            · exact (ha_ne_u rfl).elim
            · exact h
          obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.1 ((hanc_set a).2 ha_anc_v)
          rw [hη_on_sub u hy hp hn hu ⟨0, rfl⟩,
            hη_anc u hy hp hn (u, cyOf u hy hp hn) (List.mem_cons_self ..)]
          have hηa : η a = p.2 := by rw [← hp_fst]; exact hη_on_anc p hp_mem
          rw [hηa]
          have hcomp := hcy_comp u hy hp hn
          simp only [compatAnc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcomp
          rcases hcomp p hp_mem with hnadj | hallB
          · exfalso
            have hadjB : isAdjB I.graph u p.1 = true := by
              rw [hp_fst]; exact (isAdjB_eq_true_iff I.graph _ _).2 hadj
            exact Bool.noConfusion (hnadj.symm.trans hadjB)
          · rw [← hp_fst]
            exact (allowsB_eq_true_iff I _ _ _ _).1 hallB
        · rw [hη_on_sub y hy hp hn hu hyu]
          -- Show `η a = ηOf y ... a` whether `a` is in `y`'s subtree or in `anc`
          have hηa_eq : η a = ηOf y hy hp hn a := by
            by_cases hya : F.IsAncestor y a
            · exact hη_on_sub y hy hp hn ha hya
            · -- Both `a` and `y` are ancestors of `u`, and `¬ IsAncestor y a`, so `IsAncestor a y`
              have hay : F.IsAncestor a y := by
                obtain ⟨_, _, hit_a⟩ := stepsToRoot_strict_ancestor hval hu hau
                obtain ⟨_, _, hit_y⟩ := stepsToRoot_strict_ancestor hval hu hyu
                by_cases hle : stepsToRoot hval a ≤ stepsToRoot hval y
                · refine ⟨stepsToRoot hval y - stepsToRoot hval a, ?_⟩
                  have hadd : stepsToRoot hval y - stepsToRoot hval a +
                      (stepsToRoot hval u - stepsToRoot hval y) =
                      stepsToRoot hval u - stepsToRoot hval a := by
                    have := (stepsToRoot_strict_ancestor hval hu hyu).1
                    omega
                  calc (F.parentOf)^[stepsToRoot hval y - stepsToRoot hval a] y
                      = (F.parentOf)^[stepsToRoot hval y - stepsToRoot hval a]
                          ((F.parentOf)^[stepsToRoot hval u - stepsToRoot hval y] u) := by
                        rw [hit_y]
                    _ = (F.parentOf)^[stepsToRoot hval y - stepsToRoot hval a +
                          (stepsToRoot hval u - stepsToRoot hval y)] u :=
                        (Function.iterate_add_apply ..).symm
                    _ = a := by rw [hadd]; exact hit_a
                · exfalso
                  apply hya
                  refine ⟨stepsToRoot hval a - stepsToRoot hval y, ?_⟩
                  have hadd : stepsToRoot hval a - stepsToRoot hval y +
                      (stepsToRoot hval u - stepsToRoot hval a) =
                      stepsToRoot hval u - stepsToRoot hval y := by
                    have := (stepsToRoot_strict_ancestor hval hu hau).1
                    omega
                  calc (F.parentOf)^[stepsToRoot hval a - stepsToRoot hval y] a
                      = (F.parentOf)^[stepsToRoot hval a - stepsToRoot hval y]
                          ((F.parentOf)^[stepsToRoot hval u - stepsToRoot hval a] u) := by
                        rw [hit_a]
                    _ = (F.parentOf)^[stepsToRoot hval a - stepsToRoot hval y +
                          (stepsToRoot hval u - stepsToRoot hval a)] u :=
                        (Function.iterate_add_apply ..).symm
                    _ = y := by rw [hadd]; exact hit_y
              have ha_ne_y : a ≠ y := fun h => hya (h ▸ ⟨0, rfl⟩)
              have ha_anc_v : F.IsAncestor a v := by
                rcases (isAncestor_child_iff hp).1 hay with rfl | h
                · exact (ha_ne_y rfl).elim
                · exact h
              obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.1 ((hanc_set a).2 ha_anc_v)
              rw [← hp_fst, hη_on_anc p hp_mem, hη_anc y hy hp hn p (List.mem_cons_of_mem _ hp_mem)]
          rw [hηa_eq]
          exact hη_edge y hy hp hn u hu hyu huy a ha hau hadj
    · rintro ⟨η, hη_anc, hη_dom, hη_W, hη_edge⟩
      refine ⟨?_, ?_⟩
      · intro idx hidx hadj
        have hηv : η v = c := hη_anc (v, c) hvc_mem
        rw [← hηv]
        exact hη_W v hv ⟨0, rfl⟩ idx hidx hadj
      · intro y hy_ch
        obtain ⟨hyS, hpar, hne⟩ := (mem_childrenOf_iff hval v y).1 hy_ch
        have hvy : F.IsAncestor v y := ⟨1, by simpa using hpar⟩
        refine ⟨η y, hη_dom y hyS hvy hne, ?_, ?_⟩
        · simp only [compatAnc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          intro p hp
          by_cases hadj : I.graph.toSimpleGraph.Adj y p.1
          · right
            have hp_v : F.IsAncestor p.1 v := (hanc_set p.1).1 (List.mem_map.2 ⟨p, hp, rfl⟩)
            have hp_y : F.IsAncestor p.1 y :=
              (isAncestor_child_iff hpar).2 (Or.inr hp_v)
            have hp_rem : p.1 ∈ rem := by
              obtain ⟨k, hk⟩ := hp_y
              rw [← hk]
              exact validElimTable_parentOf_iter_mem hval hyS k
            rw [← hη_anc p hp]
            exact (allowsB_eq_true_iff I _ _ _ _).2 (hη_edge y hyS hvy hne p.1 hp_rem hp_y hadj)
          · left
            exact Bool.eq_false_iff.2 fun h => hadj ((isAdjB_eq_true_iff I.graph _ _).1 h)
        · obtain ⟨h1, h2, h3, h4⟩ := hchild_hyp y hyS hpar hne (η y)
          refine (ih y (η y) ((y, η y) :: anc) hyS h1 h2 h3 h4).2 ⟨η, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hp'
            · rfl
            · exact hη_anc p hp'
          · intro u hu hyu huy
            have hvu : F.IsAncestor v u := by
              obtain ⟨k, hk⟩ := hyu
              exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hpar]⟩
            have huv : u ≠ v := fun h =>
              not_isAncestor_child_parent hval hyS hv hpar hne (h ▸ hyu)
            exact hη_dom u hu hvu huv
          · intro u hu hyu idx hidx hadj
            have hvu : F.IsAncestor v u := by
              obtain ⟨k, hk⟩ := hyu
              exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hpar]⟩
            exact hη_W u hu hvu idx hidx hadj
          · intro u hu hyu huy a ha hau hadj
            have hvu : F.IsAncestor v u := by
              obtain ⟨k, hk⟩ := hyu
              exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hpar]⟩
            have huv : u ≠ v := fun h =>
              not_isAncestor_child_parent hval hyS hv hpar hne (h ▸ hyu)
            exact hη_edge u hu hvu huv a ha hau hadj

public theorem binCSPToNormOdd_weight_le (m : ℕ) (I : BinCSPInstance) :
    (binCSPToNormOdd m I).weight ≤
      tdObstructionBound (m + 1) * graphModToTreedepth (m + 1) I.graph :=
  (approxModTreedepth_spec (m + 1) I.graph).2.2.2.1

public theorem binCSPToNormOdd_mem_iff (m : ℕ) (I : BinCSPInstance) :
    I ∈ BinCSP ↔ binCSPToNormOdd m I ∈ WeightedNormSAT (2 * (m + 1) + 1) := by
  have hspec := approxModTreedepth_spec (m + 1) I.graph
  set W := (approxModTreedepth (m + 1) I.graph).1
  set P := (approxModTreedepth (m + 1) I.graph).2
  set rem := approxModRem (m + 1) I.graph
  have hWnodup : W.Nodup := hspec.1
  have hWsub : ∀ w ∈ W, w ∈ I.graph.vertices := hspec.2.1
  have hrem_iff : ∀ v, v ∈ rem ↔ v ∈ I.graph.vertices ∧ v ∉ W := hspec.2.2.1
  have hval : ValidElimTable (m + 1) I.graph rem P := hspec.2.2.2.2
  set F := ElimForestData.mk P (m + 1)
  set entries := vcEntries W I.domains
  set k := W.length
  set M := entries.length
  have hEntryDom : ∀ idx < M, (entries.getD idx (0, 0)).1 < k ∧
      (W.getD (entries.getD idx (0, 0)).1 0, (entries.getD idx (0, 0)).2) ∈ I.domains := by
    intro idx hidx
    rw [List.getD_eq_getElem _ _ hidx]
    have hmem : entries[idx] ∈ vcEntries W I.domains := List.getElem_mem hidx
    simp only [vcEntries_eq, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨i, hi, ⟨v, c⟩, ⟨hdom, hv⟩, heq⟩ := hmem
    rw [← heq]
    refine ⟨hi, ?_⟩
    dsimp only at hv ⊢
    rwa [← hv]
  have happ : ∀ (A B : NormFormula (2 * (m + 1) + 1)) (α : ℕ → Bool),
      evalNorm true (A ++ B) α = (evalNorm true A α && evalNorm true B α) := by
    intro A B α
    simp only [evalNorm_succ, ↓reduceIte, List.all_append]
  constructor
  · -- Forward: CSP solution `η` → weight-`k` satisfying assignment `x`
    rintro ⟨η, hηdom, hηcon⟩
    have hIdxEx : ∀ idx < k, ∃ p < M, entries.getD p (0, 0) = (idx, η (W.getD idx 0)) := by
      intro idx hidx
      have hmemW : W.getD idx 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hidx]
        exact hWsub _ (List.getElem_mem hidx)
      have hdom : (W.getD idx 0, η (W.getD idx 0)) ∈ I.domains := hηdom _ hmemW
      have hmemE : (idx, η (W.getD idx 0)) ∈ entries := by
        simp only [entries, vcEntries_eq, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter, beq_iff_eq]
        exact ⟨idx, hidx, (W.getD idx 0, η (W.getD idx 0)), ⟨hdom, rfl⟩, rfl⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.1 hmemE
      exact ⟨p, hp, by rw [List.getD_eq_getElem _ _ hp, hpeq]⟩
    choose pOf hpOf_lt hpOf_eq using hIdxEx
    have hpOf_inj : ∀ i (hi : i < k) j (hj : j < k), pOf i hi = pOf j hj → i = j := by
      intro i hi j hj heq
      have h1 := hpOf_eq i hi
      have h2 := hpOf_eq j hj
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      exact (Prod.mk.inj h3).1
    let x : Cslib.BitString M := fun j =>
      decide (∃ idx : Fin k, pOf idx.val idx.isLt = j.val)
    have hbx_true : ∀ p (hp : p < M), bitAssign x p = true ↔
        ∃ idx : Fin k, pOf idx.val idx.isLt = p := by
      intro p hp
      simp only [bitAssign_eq, hp, ↓reduceDIte, x, decide_eq_true_eq]
    have hwx : Cslib.BitString.weight x = k := by
      unfold Cslib.BitString.weight
      let f : Fin k → Fin M := fun idx => ⟨pOf idx.val idx.isLt, hpOf_lt idx.val idx.isLt⟩
      have hfinj : Function.Injective f := fun i j h =>
        Fin.ext (hpOf_inj i.val i.isLt j.val j.isLt (congrArg Fin.val h))
      have hfilt : (Finset.univ.filter fun j : Fin M => x j = true) =
          Finset.univ.image f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, x,
          decide_eq_true_eq]
        exact ⟨fun ⟨idx, h⟩ => ⟨idx, Fin.ext h⟩, fun ⟨idx, h⟩ => ⟨idx, congrArg Fin.val h⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨x, hwx, ?_⟩
    dsimp only [binCSPToNormOdd]
    rw [happ, happ, Bool.and_eq_true, Bool.and_eq_true, evalNorm_padFrom3, evalNorm_padFrom3]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- F1
      simp only [modF1, evalNorm_zero, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_map,
        List.all_eq_true,
        List.mem_range, List.any_map, List.any_eq_true, List.mem_filter, beq_iff_eq,
        List.all_cons, List.all_nil, Bool.and_true, Function.comp_apply]
      intro idx hidx
      refine ⟨pOf idx hidx, ⟨hpOf_lt idx hidx, ?_⟩, ?_⟩
      · rw [hpOf_eq idx hidx]
      · exact (hbx_true _ (hpOf_lt idx hidx)).2 ⟨⟨idx, hidx⟩, rfl⟩
    · -- F2
      simp only [modF2, evalNorm_zero, evalNorm_succ, ↓reduceIte, Bool.false_eq_true,
        List.all_flatMap, List.all_map,
        List.all_eq_true, List.mem_range, List.mem_filter, List.any_flatMap, List.any_map,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil,
        Bool.and_true, Function.comp_apply]
      intro i hi j ⟨hj, hadjB⟩
      have hadj := (isAdjB_eq_true_iff I.graph _ _).1 hadjB
      have hiV : W.getD i 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hi]; exact hWsub _ (List.getElem_mem hi)
      have hjV : W.getD j 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hj]; exact hWsub _ (List.getElem_mem hj)
      have hall := hηcon _ hiV _ hjV hadj
      refine ⟨pOf i hi, ⟨hpOf_lt i hi, by rw [hpOf_eq i hi]⟩,
        pOf j hj, ⟨hpOf_lt j hj, by rw [hpOf_eq j hj], ?_⟩,
        (hbx_true _ (hpOf_lt i hi)).2 ⟨⟨i, hi⟩, rfl⟩, (hbx_true _ (hpOf_lt j hj)).2 ⟨⟨j, hj⟩, rfl⟩⟩
      rw [hpOf_eq i hi, hpOf_eq j hj]
      exact (allowsB_eq_true_iff I _ _ _ _).2 hall
    · -- F7
      have hmOf_fst : ∀ idx (hidx : idx < k), (entries.getD (pOf idx hidx) (0, 0)).1 = idx :=
        fun idx hidx => by rw [hpOf_eq idx hidx]
      have hmOf_true : ∀ idx (hidx : idx < k), bitAssign x (pOf idx hidx) = true :=
        fun idx hidx => (hbx_true _ (hpOf_lt idx hidx)).2 ⟨⟨idx, hidx⟩, rfl⟩
      have hrow_uniq : ∀ p (hp : p < M), bitAssign x p = true →
          p = pOf (entries.getD p (0, 0)).1 (hEntryDom p hp).1 := by
        intro p hp hbt
        obtain ⟨⟨idx, hidx⟩, rfl⟩ := (hbx_true p hp).1 hbt
        dsimp only
        have hfst : (entries.getD (pOf idx hidx) (0, 0)).1 = idx := by rw [hpOf_eq idx hidx]
        generalize_proofs hlt
        revert hlt
        rw [hfst]
        intro hlt
        rfl
      simp only [modF7, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_map,
        List.all_eq_true,
        List.any_map, List.any_eq_true, List.mem_filter, beq_iff_eq, Function.comp_apply]
      rintro ⟨r, p⟩ ⟨hp_mem, heq⟩
      dsimp only at heq ⊢
      subst heq
      have hr_root : r ∈ (P.filter fun q => q.1 == q.2).map Prod.fst :=
        List.mem_map.2 ⟨(r, r), List.mem_filter.2 ⟨hp_mem, beq_self_eq_true r⟩, rfl⟩
      obtain ⟨hrS, hpar_r⟩ := (mem_rootsOf_iff hval r).1 hr_root
      have hrV : r ∈ I.graph.vertices := (hrem_iff r).1 hrS |>.1
      refine ⟨(r, η r), ⟨hηdom r hrV, rfl⟩, ?_⟩
      have hsr : stepsToRoot hval r + m = m := by
        rw [(stepsToRoot_eq_zero_iff hval hrS).2 hpar_r, zero_add]
      have hanc_set : ∀ a, a ∈ ([(r, η r)].map Prod.fst) ↔ F.IsAncestor a r := by
        intro a
        simp only [List.map_singleton, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, rfl⟩
        · rintro ⟨t, ht⟩; rw [parentOf_fixed_iterate hpar_r t] at ht; exact ht.symm
      have hev_f6 :
          evalNorm true (f6Form m I W entries P r (η r) [(r, η r)]) (bitAssign x) = true := by
        refine (evalNorm_f6Form_iff hval hpOf_lt hmOf_fst hmOf_true
          (fun p hp => (hEntryDom p hp).1) hrow_uniq m r (η r) [(r, η r)] hrS hsr
          (List.nodup_singleton r) hanc_set (List.mem_cons_self ..)).2 ⟨η, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rw [List.mem_singleton] at hp
          subst hp
          rfl
        · intro u hu _ _
          exact hηdom u ((hrem_iff u).1 hu).1
        · intro u hu _ idx hidx hadj
          have hwV : W.getD idx 0 ∈ I.graph.vertices := by
            rw [List.getD_eq_getElem _ _ hidx]; exact hWsub _ (List.getElem_mem hidx)
          rw [hpOf_eq idx hidx]
          exact hηcon u ((hrem_iff u).1 hu).1 _ hwV hadj
        · intro u hu _ _ a ha _ hadj
          exact hηcon u ((hrem_iff u).1 hu).1 a ((hrem_iff a).1 ha).1 hadj
      simp only [evalNorm_succ, ↓reduceIte, List.all_eq_true] at hev_f6
      exact hev_f6
  · -- Backward: weight-`k` satisfying assignment `x` → CSP solution `η`
    rintro ⟨x, hwx, hev⟩
    dsimp only [binCSPToNormOdd] at x hwx hev
    rw [happ, happ, Bool.and_eq_true, Bool.and_eq_true, evalNorm_padFrom3, evalNorm_padFrom3] at hev
    obtain ⟨⟨hF1, hF2⟩, hF7⟩ := hev
    -- Extract unique chosen entry `mOf idx` per row `idx < k` from F1 + weight `k`
    have hrow_ex : ∀ idx < k, ∃ p < M, (entries.getD p (0, 0)).1 = idx ∧ bitAssign x p = true := by
      simp only [modF1, evalNorm_zero, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_map,
        List.all_eq_true,
        List.mem_range, List.any_map, List.any_eq_true, List.mem_filter, beq_iff_eq,
        List.all_cons, List.all_nil, Bool.and_true, Function.comp_apply] at hF1
      intro idx hidx
      obtain ⟨p, ⟨hp, hfst⟩, hbt⟩ := hF1 idx hidx
      exact ⟨p, hp, hfst, hbt⟩
    classical
    let T : Finset (Fin M) := Finset.univ.filter fun p : Fin M => x p = true
    have hTcard : T.card = k := by
      change T.card = W.length
      rw [← hwx]; unfold Cslib.BitString.weight; congr 1
    let rowOf : Fin M → Fin k := fun p =>
      ⟨(entries.getD p.val (0, 0)).1, (hEntryDom p.val p.isLt).1⟩
    have hsurj : T.image rowOf = Finset.univ := by
      ext idx
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨p, hp, hfst, hbx⟩ := hrow_ex idx.val idx.isLt
      have hxp : x ⟨p, hp⟩ = true := by rw [bitAssign_eq, dite_eq_left hp] at hbx; exact hbx
      exact ⟨⟨p, hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ (⟨p, hp⟩ : Fin M), hxp⟩, Fin.ext hfst⟩
    have hinj : Set.InjOn rowOf T := by
      have hcard_eq : (T.image rowOf).card = T.card := by
        rw [hsurj, Finset.card_univ, Fintype.card_fin, hTcard]
      exact Finset.injOn_of_card_image_eq hcard_eq
    choose mOf hmOf_lt hmOf_fst hmOf_true using hrow_ex
    have hrow_uniq : ∀ p (hp : p < M), bitAssign x p = true →
        p = mOf (entries.getD p (0, 0)).1 (hEntryDom p hp).1 := by
      intro p hp hbx
      set idx := (entries.getD p (0, 0)).1
      have hidx := (hEntryDom p hp).1
      have hxp : x ⟨p, hp⟩ = true := by rw [bitAssign_eq, dite_eq_left hp] at hbx; exact hbx
      have hm2 : x ⟨mOf idx hidx, hmOf_lt idx hidx⟩ = true := by
        have ht := hmOf_true idx hidx
        rw [bitAssign_eq, dite_eq_left (hmOf_lt idx hidx)] at ht; exact ht
      have heq := hinj (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨p, hp⟩ : Fin M), hxp⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨mOf idx hidx, hmOf_lt idx hidx⟩ : Fin M), hm2⟩)
        (Fin.ext (hmOf_fst idx hidx).symm)
      exact congrArg Fin.val heq
    let valW : (idx : ℕ) → idx < k → ℕ := fun idx hidx =>
      (entries.getD (mOf idx hidx) (0, 0)).2
    have hvalW_dom : ∀ idx (hidx : idx < k), (W.getD idx 0, valW idx hidx) ∈ I.domains := by
      intro idx hidx
      have hd := (hEntryDom (mOf idx hidx) (hmOf_lt idx hidx)).2
      rwa [hmOf_fst idx hidx] at hd
    -- For each root `r ∈ rootsOf P`, extract color `cr` and subtree assignment `η_r` from F7
    have hroot_ex : ∀ r, r ∈ rem → F.parentOf r = r →
        ∃ (cr : ℕ) (η_r : ℕ → ℕ), (r, cr) ∈ I.domains ∧ η_r r = cr ∧
          (∀ u ∈ rem, F.IsAncestor r u → u ≠ r → (u, η_r u) ∈ I.domains) ∧
          (∀ u ∈ rem, F.IsAncestor r u →
            ∀ idx (hidx : idx < k), I.graph.toSimpleGraph.Adj u (W.getD idx 0) →
              I.allows u (W.getD idx 0) (η_r u) (valW idx hidx)) ∧
          (∀ u ∈ rem, F.IsAncestor r u → u ≠ r →
            ∀ a ∈ rem, F.IsAncestor a u → I.graph.toSimpleGraph.Adj u a →
              I.allows u a (η_r u) (η_r a)) := by
      simp only [modF7, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_map,
        List.all_eq_true,
        List.any_map, List.any_eq_true, List.mem_filter, beq_iff_eq, Function.comp_apply] at hF7
      intro r hrS hpar_r
      have hrr : (r, r) ∈ P := by
        have h := validElimTable_mem_of_parent hval hrS
        rwa [hpar_r] at h
      obtain ⟨⟨r', cr⟩, ⟨hdom, heq⟩, hev_r⟩ := hF7 (r, r) ⟨hrr, rfl⟩
      dsimp only at heq
      subst r'
      have hsr : stepsToRoot hval r + m = m := by
        rw [(stepsToRoot_eq_zero_iff hval hrS).2 hpar_r, zero_add]
      have hanc_set : ∀ a, a ∈ ([(r, cr)].map Prod.fst) ↔ F.IsAncestor a r := by
        intro a
        simp only [List.map_singleton, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, rfl⟩
        · rintro ⟨t, ht⟩; rw [parentOf_fixed_iterate hpar_r t] at ht; exact ht.symm
      have hev_r' :
          evalNorm true (f6Form m I W entries P r cr [(r, cr)]) (bitAssign x) = true := by
        simp only [evalNorm_succ, ↓reduceIte, List.all_eq_true]
        exact hev_r
      obtain ⟨η_r, h1, h2, h3, h4⟩ :=
        (evalNorm_f6Form_iff hval hmOf_lt hmOf_fst hmOf_true
          (fun p hp => (hEntryDom p hp).1) hrow_uniq m r cr [(r, cr)] hrS hsr
          (List.nodup_singleton r) hanc_set (List.mem_cons_self ..)).1 hev_r'
      exact ⟨cr, η_r, hdom, h1 (r, cr) (List.mem_cons_self ..), h2, h3, h4⟩
    choose crOf ηRoot hcr_dom hηRoot_r hηRoot_dom hηRoot_W hηRoot_edge using hroot_ex
    -- Every `u ∈ rem` has a unique root `rootOf u = F.parentOf^[stepsToRoot hval u] u`
    let rootOf : ℕ → ℕ := fun u => (F.parentOf)^[stepsToRoot hval u] u
    have hrootOf_mem : ∀ u (hu : u ∈ rem), rootOf u ∈ rem := fun u hu =>
      validElimTable_parentOf_iter_mem hval hu (stepsToRoot hval u)
    have hrootOf_fix : ∀ u (hu : u ∈ rem), F.parentOf (rootOf u) = rootOf u := fun u hu =>
      stepsToRoot_fixed hval hu
    have hrootOf_anc : ∀ u, F.IsAncestor (rootOf u) u := fun u => ⟨stepsToRoot hval u, rfl⟩
    have hrootOf_eq_of_anc : ∀ {a u : ℕ}, a ∈ rem → u ∈ rem → F.IsAncestor a u →
        rootOf a = rootOf u := by
      intro a u ha hu hanc
      obtain ⟨k₁, hk₁⟩ := hanc
      have hfa := stepsToRoot_fixed hval ha
      have hfu := stepsToRoot_fixed hval hu
      set hmax := max (stepsToRoot hval u) (stepsToRoot hval a + k₁)
      have h1 : (F.parentOf)^[hmax] u = rootOf u :=
        parentOf_fixed_ge hfu (le_max_left _ _)
      have h2 : (F.parentOf)^[hmax] u = rootOf a := by
        have hstep : (F.parentOf)^[hmax - k₁] a = rootOf a :=
          parentOf_fixed_ge hfa (by omega)
        rw [← hstep, ← hk₁, ← Function.iterate_add_apply]
        have hadd : hmax - k₁ + k₁ = hmax := by omega
        rw [hadd]
      exact h2.symm.trans h1
    -- Assemble global CSP assignment `η`
    let η : ℕ → ℕ := fun u =>
      if hW : u ∈ W then
        valW (W.idxOf u) (List.idxOf_lt_length_iff.2 hW)
      else if hu : u ∈ rem then
        ηRoot (rootOf u) (hrootOf_mem u hu) (hrootOf_fix u hu) u
      else 0
    have hη_W : ∀ idx (hidx : idx < k), η (W.getD idx 0) = valW idx hidx := by
      intro idx hidx
      rw [List.getD_eq_getElem _ _ hidx]
      have hmem : W[idx]'hidx ∈ W := List.getElem_mem hidx
      simp only [η, hmem, ↓reduceDIte]
      have hidxEq : W.idxOf W[idx] = idx := List.Nodup.idxOf_getElem hWnodup idx hidx
      congr 1
    have hη_rem : ∀ u (hu : u ∈ rem),
        η u = ηRoot (rootOf u) (hrootOf_mem u hu) (hrootOf_fix u hu) u := by
      intro u hu
      have hnotW : u ∉ W := ((hrem_iff u).1 hu).2
      simp only [η, hnotW, hu, ↓reduceDIte]
    refine ⟨η, ?_, ?_⟩
    · -- Domain condition
      intro u huV
      by_cases huW : u ∈ W
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 huW
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1]
        have h2 := hvalW_dom idx hidx
        rwa [List.getD_eq_getElem _ _ hidx] at h2
      · have huR : u ∈ rem := (hrem_iff u).2 ⟨huV, huW⟩
        rw [hη_rem u huR]
        by_cases hur : u = rootOf u
        · have h1 := hηRoot_r (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)
          have h2 := hcr_dom (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)
          have h4 : ηRoot (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR) u =
              crOf (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR) := by
            rw [← h1]
            exact congrArg (ηRoot (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)) hur
          have hpair : (u, crOf (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)) =
              (rootOf u, crOf (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)) :=
            Prod.ext hur rfl
          rw [h4, hpair]
          exact h2
        · exact hηRoot_dom (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)
            u huR (hrootOf_anc u) hur
    · -- Constraint condition
      intro u huV v hvV huv
      by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
      · -- Both in `W`: from F2
        obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.1 huW
        obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.1 hvW
        have h1 := hη_W idx₁ hidx₁
        have h2 := hη_W idx₂ hidx₂
        rw [List.getD_eq_getElem _ _ hidx₁] at h1
        rw [List.getD_eq_getElem _ _ hidx₂] at h2
        rw [h1, h2]
        simp only [modF2, evalNorm_zero, evalNorm_succ, ↓reduceIte, Bool.false_eq_true,
          List.all_flatMap, List.all_map,
          List.all_eq_true, List.mem_range, List.mem_filter, List.any_flatMap, List.any_map,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil,
          Bool.and_true, Function.comp_apply] at hF2
        have hadjB : isAdjB I.graph (W.getD idx₁ 0) (W.getD idx₂ 0) = true := by
          rw [List.getD_eq_getElem _ _ hidx₁, List.getD_eq_getElem _ _ hidx₂]
          exact (isAdjB_eq_true_iff I.graph _ _).2 huv
        obtain ⟨p₁, ⟨hp₁, hfst₁⟩, p₂, ⟨hp₂, hfst₂, hallB⟩, hbx₁, hbx₂⟩ :=
          hF2 idx₁ hidx₁ idx₂ ⟨hidx₂, hadjB⟩
        have hp1eq : p₁ = mOf idx₁ hidx₁ := by
          have hu1 := hrow_uniq p₁ hp₁ hbx₁
          generalize_proofs hlt1 at hu1; revert hlt1 hu1; rw [hfst₁]; intro hlt1 hu1; exact hu1
        have hp2eq : p₂ = mOf idx₂ hidx₂ := by
          have hu2 := hrow_uniq p₂ hp₂ hbx₂
          generalize_proofs hlt2 at hu2; revert hlt2 hu2; rw [hfst₂]; intro hlt2 hu2; exact hu2
        subst hp1eq; subst hp2eq
        have hall := (allowsB_eq_true_iff I _ _ _ _).1 hallB
        rwa [List.getD_eq_getElem _ _ hidx₁, List.getD_eq_getElem _ _ hidx₂] at hall
      · -- `u ∈ W`, `v ∈ rem`
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 huW
        have hvR : v ∈ rem := (hrem_iff v).2 ⟨hvV, hvW⟩
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1, hη_rem v hvR, BinCSPInstance.allows_symm]
        have h3 := hηRoot_W (rootOf v) (hrootOf_mem v hvR) (hrootOf_fix v hvR)
          v hvR (hrootOf_anc v) idx hidx (by
            rw [List.getD_eq_getElem _ _ hidx]; exact huv.symm)
        rwa [List.getD_eq_getElem _ _ hidx] at h3
      · -- `u ∈ rem`, `v ∈ W`
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hvW
        have huR : u ∈ rem := (hrem_iff u).2 ⟨huV, huW⟩
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1, hη_rem u huR]
        have h3 := hηRoot_W (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)
          u huR (hrootOf_anc u) idx hidx (by
            rw [List.getD_eq_getElem _ _ hidx]; exact huv)
        rwa [List.getD_eq_getElem _ _ hidx] at h3
      · -- Both in `rem`: one is a strict ancestor of the other in `F`
        have huR : u ∈ rem := (hrem_iff u).2 ⟨huV, huW⟩
        have hvR : v ∈ rem := (hrem_iff v).2 ⟨hvV, hvW⟩
        rw [hη_rem u huR, hη_rem v hvR]
        rcases hval.2.2.2.2 u huR v hvR huv with huv_anc | hvu_anc
        · -- `u` is an ancestor of `v` (and `u ≠ v`)
          have hreq : rootOf u = rootOf v := hrootOf_eq_of_anc huR hvR huv_anc
          have hv_ne_r : v ≠ rootOf v := by
            intro hvr
            have hlt := (stepsToRoot_strict_ancestor hval hvR huv_anc).2.1 huv.ne
            have h0 := (stepsToRoot_eq_zero_iff hval hvR).2 (hvr ▸ hrootOf_fix v hvR)
            omega
          have hsym := hηRoot_edge (rootOf v) (hrootOf_mem v hvR) (hrootOf_fix v hvR)
            v hvR (hrootOf_anc v) hv_ne_r u huR huv_anc huv.symm
          rw [BinCSPInstance.allows_symm]
          convert hsym using 2
        · -- `v` is an ancestor of `u` (and `v ≠ u`)
          have hreq : rootOf v = rootOf u := hrootOf_eq_of_anc hvR huR hvu_anc
          have hu_ne_r : u ≠ rootOf u := by
            intro hur
            have hlt := (stepsToRoot_strict_ancestor hval huR hvu_anc).2.1 huv.ne.symm
            have h0 := (stepsToRoot_eq_zero_iff hval huR).2 (hur ▸ hrootOf_fix u huR)
            omega
          have hdir := hηRoot_edge (rootOf u) (hrootOf_mem u huR) (hrootOf_fix u huR)
            u huR (hrootOf_anc u) hu_ne_r v hvR hvu_anc huv
          convert hdir using 2

end ModMemCorrectness

/-! ### Polynomial-time computability of `binCSPToNormOdd` -/

end Papers.arxiv_2208_12543
