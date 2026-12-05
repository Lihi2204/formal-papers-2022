module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Thomas Bäck, Alfons
   Laarman, "A Decision Diagram Operation for Reachability", arXiv:2212.03684,
   https://arxiv.org/abs/2212.03684, DOI: https://doi.org/10.1007/978-3-031-27481-7_29. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03684.Defs
public import Papers.arxiv_2212_03684.Operations
public import Papers.arxiv_2212_03684.SymbolicTS

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# `ReachMdd` and Appendix A Algorithm-Transformation Correctness Proof

This module formalizes the MDD reachability operation `ReachMdd` (Section 3.3, `alg:reach-rec-mdds`,
`main.tex:856-913`), the full algorithm-transformation chain of Appendix A
(`app:reach-correctness-proof`, `main.tex:1179-1297`), Theorem 1 (`th:reachmdd-proof`,
`main.tex:919-922`), arbitrary loop-order permutation invariance (`main.tex:1320`), and the
Quasi-ROBDD specialization of Corollary 1 (`th:reachbdd-proof`, `main.tex:943-950`) of
Sebastiaan Brand, Thomas Bäck, and Alfons Laarman,
*A Decision Diagram Operation for Reachability* (`arXiv:2212.03684`).

## Main definitions

- `Papers.arxiv_2212_03684.allPairs`, `foldl_infl`, `foldl_invariant`,
  `foldl_fixed_imp_mem_fixed`: generic schedule-fold lemmas for inflationary fixed-point loops.
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.reachShannonBfs`: Algorithm A2
  (Shannon-decomposed BFS over all `(i, j) ∈ D × D`, `main.tex:1221-1228`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.reachInnerBfs`: Algorithm A3
  (inner BFS while-loop for diagonal `i = j`, `main.tex:1239-1253`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.reachMdd`, `reachMddAt`,
  `reachMddPermAt`: Algorithm 3 (`ReachMdd`, `alg:reach-rec-mdds`, `main.tex:905-910, 1267-1294`)
  and its arbitrary-schedule permutation variant (`main.tex:1320`).

## Main results

- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.reachShannonBfs_eq_reachBfs`,
  `reachInnerBfs_eq_reachShannonBfs`, `reachMddAt_eq_reachInnerBfs`: step-by-step formalization
  of Appendix A's algorithm-transformation chain (`main.tex:1205-1282`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.reachMdd_correct`: **Theorem 1**
  (`th:reachmdd-proof`, `main.tex:919-922`) for `QuasiMDD`.
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.reachMddPerm_correct`: loop-order
  invariance under arbitrary permutations of `Fin m × Fin m` (`main.tex:1320`).
- `Papers.arxiv_2212_03684.DecisionDiagram.QuasiMDDAt.quasiROBDD_reachBdd_correct`:
  Corollary 1 specialization for `QuasiROBDD`.
-/

public section

namespace Papers.arxiv_2212_03684

/-! ### Generic list-fold lemmas for inflationary schedules -/

/-- Canonical row-major enumeration of all index pairs `(i, j) ∈ Fin m × Fin m`. -/
def allPairs (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)

/-- Every pair `(i, j) : Fin m × Fin m` appears in `allPairs m`. -/
theorem mem_allPairs {m : ℕ} (i j : Fin m) : (i, j) ∈ allPairs m := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, j, rfl⟩

/-- If every step in a list preserves a reflexive transitive relation `R` (inflationarity), then
`List.foldl` is inflationary. -/
theorem foldl_infl {α β : Type*} (step : β → α → β) (R : β → β → Prop)
    (h_refl : ∀ x, R x x) (h_trans : ∀ x y z, R x y → R y z → R x z)
    (h_infl : ∀ a x, R x (step x a)) :
    ∀ (l : List α) (x : β), R x (l.foldl step x)
  | [], x => h_refl x
  | a :: l, x => h_trans x (step x a) (l.foldl step (step x a))
      (h_infl a x) (foldl_infl step R h_refl h_trans h_infl l (step x a))

/-- If every step in a list preserves an invariant `P`, then `List.foldl` preserves `P`. -/
theorem foldl_invariant {α β : Type*} (step : β → α → β) (P : β → Prop)
    (hP : ∀ a x, P x → P (step x a)) :
    ∀ (l : List α) {x : β}, P x → P (l.foldl step x)
  | [], _, hx => hx
  | a :: l, _, hx => foldl_invariant step P hP l (hP a _ hx)

/-- If every atomic step is inflationary with respect to an antisymmetric preorder `R`, then any
fixed point of `l.foldl step` is simultaneously a fixed point of every atomic step `a ∈ l`. -/
theorem foldl_fixed_imp_mem_fixed {α β : Type*} (step : β → α → β) (R : β → β → Prop)
    (h_refl : ∀ x, R x x) (h_trans : ∀ x y z, R x y → R y z → R x z)
    (h_antisymm : ∀ x y, R x y → R y x → x = y)
    (h_infl : ∀ a x, R x (step x a)) :
    ∀ (l : List α) {x : β}, l.foldl step x = x → ∀ a ∈ l, step x a = x
  | [], _, _, _, ha => nomatch ha
  | a :: l, x, hfix, b, hb => by
    have h1 : R x (step x a) := h_infl a x
    have h2 : R (step x a) (l.foldl step (step x a)) :=
      foldl_infl step R h_refl h_trans h_infl l (step x a)
    rw [List.foldl_cons] at hfix
    rw [hfix] at h2
    have hax : step x a = x := h_antisymm (step x a) x h2 h1
    rw [List.mem_cons] at hb
    rcases hb with rfl | hbl
    · exact hax
    · rw [hax] at hfix
      exact foldl_fixed_imp_mem_fixed step R h_refl h_trans h_antisymm h_infl l hfix b hbl

namespace DecisionDiagram

namespace QuasiMDDAt

/-! ### Slice-vector ordering, weight, and block invariance -/

/-- Pointwise state-finset inclusion order on slice vectors `Fin m → QuasiMDDAt m n (k + 1)`. -/
def sliceLe {m n k : ℕ} (cs₁ cs₂ : Fin m → QuasiMDDAt m n (k + 1)) : Prop :=
  ∀ i : Fin m, (cs₁ i).stateFinset ⊆ (cs₂ i).stateFinset

/-- Total state-count weight of a slice vector (used for `fixpointLoop` termination). -/
def sliceWeight {m n k : ℕ} (cs : Fin m → QuasiMDDAt m n (k + 1)) : ℕ :=
  ∑ i : Fin m, (cs i).stateFinset.card

/-- `sliceWeight` is bounded by `m * Fintype.card (Fin n → Fin m)`. -/
theorem sliceWeight_le {m n k : ℕ} (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceWeight cs ≤ m * Fintype.card (Fin n → Fin m) := by
  calc
    sliceWeight cs = ∑ i : Fin m, (cs i).stateFinset.card := rfl
    _ ≤ ∑ _i : Fin m, Fintype.card (Fin n → Fin m) :=
      Finset.sum_le_sum fun i _ => Finset.card_le_univ (cs i).stateFinset
    _ = m * Fintype.card (Fin n → Fin m) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- `sliceLe` is antisymmetric on canonical `QuasiMDDAt` slice vectors. -/
theorem sliceLe_antisymm {m n k : ℕ} [NeZero m] {cs₁ cs₂ : Fin m → QuasiMDDAt m n (k + 1)}
    (h12 : sliceLe cs₁ cs₂) (h21 : sliceLe cs₂ cs₁) : cs₁ = cs₂ := by
  funext i
  exact eq_of_stateFinset_eq (Finset.Subset.antisymm (h12 i) (h21 i))

/-- Strictly increasing `sliceWeight` whenever a slice-inflationary step changes `cs`. -/
theorem sliceWeight_lt_of_sliceLe_ne {m n k : ℕ} [NeZero m]
    {cs₁ cs₂ : Fin m → QuasiMDDAt m n (k + 1)} (hle : sliceLe cs₁ cs₂) (hne : cs₂ ≠ cs₁) :
    sliceWeight cs₁ < sliceWeight cs₂ := by
  have hex : ∃ i : Fin m, cs₂ i ≠ cs₁ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  apply Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hle i))
  refine ⟨i₀, Finset.mem_univ i₀, Finset.card_lt_card ?_⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hle i₀, ?_⟩
  intro heq
  exact hi₀ (eq_of_stateFinset_eq heq.symm)

/-- Pointwise inclusion of slices implies inclusion of the combined `makeNode` state sets. -/
theorem stateSet_makeNode_mono {m n k : ℕ} (hk : k < n)
    {cs₁ cs₂ : Fin m → QuasiMDDAt m n (k + 1)} (hle : sliceLe cs₁ cs₂) :
    (makeNode hk cs₁).stateSet ⊆ (makeNode hk cs₂).stateSet := by
  intro x hx
  rw [mem_stateSet, eval_makeNode hk] at hx ⊢
  have hsub := hle (x ⟨k, hk⟩)
  exact (mem_stateFinset (cs₂ (x ⟨k, hk⟩)) x).mp
    (hsub ((mem_stateFinset (cs₁ (x ⟨k, hk⟩)) x).mpr hx))

/-- Updating slice `j` with an image block `Image(cs i, R[i][j])` preserves membership inside
any `suffixRel k R.toRel`-closed superset `U`. -/
theorem slice_image_block_invariant {m n k : ℕ} [NeZero m] (hk : k < n)
    (R : QuasiMDDAt m (2 * n) (2 * k)) {U : Set (Fin n → Fin m)}
    (hU : relImage U (suffixRel k R.toRel) ⊆ U)
    {cs : Fin m → QuasiMDDAt m n (k + 1)} (hcs : (makeNode hk cs).stateSet ⊆ U)
    (i j : Fin m) :
    (makeNode hk (Function.update cs j ((cs j).union ((cs i).image (R.relCofactor i j))))).stateSet
      ⊆ U := by
  intro y hy
  rw [mem_stateSet, eval_makeNode hk] at hy
  by_cases hyj : y ⟨k, hk⟩ = j
  · rw [hyj, Function.update_self, eval_union, Bool.or_eq_true] at hy
    rcases hy with hyOld | hyNew
    · apply hcs
      rw [mem_stateSet, eval_makeNode hk, hyj]
      exact hyOld
    · have himg := Set.ext_iff.mp (stateSet_image_at (cs i) (R.relCofactor i j)) y
      rw [mem_stateSet, mem_relImage_suffixRel] at himg
      obtain ⟨x', hx'S, hx'eq, hx'R⟩ := himg.mp hyNew
      let x : Fin n → Fin m := Function.update x' ⟨k, hk⟩ i
      apply hU
      rw [mem_relImage_suffixRel]
      refine ⟨x, ?_, ?_, ?_⟩
      · apply hcs
        rw [mem_stateSet, eval_makeNode hk]
        simp only [x, Function.update_self]
        rw [(cs i).eval_congr_of_level (y := x') fun t ht => by
          have hne : t ≠ ⟨k, hk⟩ := fun heq => by
            have := congrArg Fin.val heq
            dsimp only at this
            omega
          exact Function.update_of_ne hne i x']
        exact (mem_stateSet (cs i) x').mp hx'S
      · intro t ht
        have hne : t ≠ ⟨k, hk⟩ := fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        simp only [x, Function.update_of_ne hne]
        exact hx'eq t (by omega)
      · rw [toRel_iff] at hx'R ⊢
        rw [eval_relCofactor R hk i j x' y] at hx'R
        have hyupd : Function.update y ⟨k, hk⟩ j = y := by
          rw [← hyj, Function.update_eq_self]
        rw [hyupd] at hx'R
        exact hx'R
  · rw [Function.update_of_ne hyj] at hy
    apply hcs
    rw [mem_stateSet, eval_makeNode hk]
    exact hy

/-- Updating diagonal slice `i` with `reachableStates (cs i) (suffixRel (k + 1) R[i][i])` preserves
membership inside any `suffixRel k R.toRel`-closed superset `U`. -/
theorem slice_diag_reach_invariant {m n k : ℕ} (hk : k < n)
    (R : QuasiMDDAt m (2 * n) (2 * k)) {U : Set (Fin n → Fin m)}
    (hU : relImage U (suffixRel k R.toRel) ⊆ U)
    {cs : Fin m → QuasiMDDAt m n (k + 1)} (hcs : (makeNode hk cs).stateSet ⊆ U)
    (i : Fin m) {d : QuasiMDDAt m n (k + 1)}
    (hd : d.stateSet =
      reachableStates (cs i).stateSet (suffixRel (k + 1) (R.relCofactor i i).toRel)) :
    (makeNode hk (Function.update cs i d)).stateSet ⊆ U := by
  intro y hy
  rw [mem_stateSet, eval_makeNode hk] at hy
  by_cases hyi : y ⟨k, hk⟩ = i
  · rw [hyi, Function.update_self] at hy
    have hmem :
        y ∈ reachableStates (cs i).stateSet (suffixRel (k + 1) (R.relCofactor i i).toRel) :=
      hd ▸ (mem_stateSet d y).mpr hy
    obtain ⟨x, hx, hrt⟩ := (mem_reachableStates).mp hmem
    suffices ∀ z, Relation.ReflTransGen (suffixRel (k + 1) (R.relCofactor i i).toRel) x z →
        Function.update z ⟨k, hk⟩ i ∈ U by
      have hz := this y hrt
      rwa [← hyi, Function.update_eq_self] at hz
    intro z hxz
    induction hxz with
    | refl =>
      apply hcs
      rw [mem_stateSet, eval_makeNode hk, Function.update_self]
      rw [(cs i).eval_congr_of_level (y := x) fun t ht => by
        have hne : t ≠ ⟨k, hk⟩ := fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        exact Function.update_of_ne hne i x]
      exact (mem_stateSet (cs i) x).mp hx
    | tail _ hstep ih =>
      rcases (suffixRel_iff).mp hstep with ⟨heq, hRii⟩
      apply hU
      rw [mem_relImage_suffixRel]
      refine ⟨_, ih, ?_, ?_⟩
      · intro t ht
        have hne : t ≠ ⟨k, hk⟩ := fun h => by
          have := congrArg Fin.val h
          dsimp only at this
          omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact heq t (by omega)
      · rw [toRel_iff] at hRii ⊢
        rwa [eval_relCofactor R hk i i] at hRii
  · rw [Function.update_of_ne hyi] at hy
    apply hcs
    rw [mem_stateSet, eval_makeNode hk]
    exact hy

/-- If a slice vector `cs` is closed under all blocks `Image(cs i, R[i][j]) ⊆ cs j`, then
`(makeNode hk cs).stateSet` is closed under `suffixRel k R.toRel`. -/
theorem closed_of_all_blocks_closed {m n k : ℕ} [NeZero m] (hk : k < n)
    (R : QuasiMDDAt m (2 * n) (2 * k)) {cs : Fin m → QuasiMDDAt m n (k + 1)}
    (hblocks : ∀ i j : Fin m, ((cs i).image (R.relCofactor i j)).stateSet ⊆ (cs j).stateSet) :
    relImage (makeNode hk cs).stateSet (suffixRel k R.toRel) ⊆ (makeNode hk cs).stateSet := by
  intro y hy
  rw [← stateSet_image_at] at hy
  have h1 : (((makeNode hk cs).image R).cofactor (y ⟨k, hk⟩)).eval y = true := by
    rw [eval_cofactor _ hk, Function.update_eq_self]
    exact (mem_stateSet _ y).mp hy
  rw [cofactor_image hk, eval_unionFin_eq_true] at h1
  obtain ⟨i, hi⟩ := h1
  rw [cofactor_makeNode hk] at hi
  have hsub := hblocks i (y ⟨k, hk⟩) ((mem_stateSet _ y).mpr hi)
  rw [mem_stateSet, eval_makeNode hk]
  exact (mem_stateSet _ y).mp hsub

/-! ### Algorithm A2: Shannon-decomposed BFS (`main.tex:1221-1228`) -/

/-- Single `(i, j)` update of Algorithm A2: `S[j] ← Union(S[j], Image(S[i], R[i][j]))`. -/
def shannonBlockStep {m n k : ℕ} [NeZero m] (R : QuasiMDDAt m (2 * n) (2 * k))
    (cs : Fin m → QuasiMDDAt m n (k + 1)) (p : Fin m × Fin m) :
    Fin m → QuasiMDDAt m n (k + 1) :=
  Function.update cs p.2 ((cs p.2).union ((cs p.1).image (R.relCofactor p.1 p.2)))

/-- One full `for i, j ∈ D` iteration of Algorithm A2 (`main.tex:1223-1225`). -/
def shannonLoopStep {m n k : ℕ} [NeZero m] (R : QuasiMDDAt m (2 * n) (2 * k))
    (cs : Fin m → QuasiMDDAt m n (k + 1)) : Fin m → QuasiMDDAt m n (k + 1) :=
  (allPairs m).foldl (shannonBlockStep R) cs

private theorem shannonBlockStep_infl {m n k : ℕ} [NeZero m]
    (R : QuasiMDDAt m (2 * n) (2 * k)) (p : Fin m × Fin m)
    (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceLe cs (shannonBlockStep R cs p) := by
  intro t
  by_cases h : t = p.2
  · subst h
    simp only [shannonBlockStep, Function.update_self]
    exact stateFinset_subset_union_left _ _
  · simp only [shannonBlockStep, Function.update_of_ne h]
    exact Finset.Subset.rfl

private theorem shannonLoopStep_infl {m n k : ℕ} [NeZero m]
    (R : QuasiMDDAt m (2 * n) (2 * k)) (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceLe cs (shannonLoopStep R cs) :=
  foldl_infl (shannonBlockStep R) sliceLe (fun _ _ => Finset.Subset.rfl)
    (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
    (shannonBlockStep_infl R) (allPairs m) cs

/-- **Algorithm A2** (`main.tex:1221-1228`): Shannon-decomposed BFS loop on `QuasiMDDAt`. -/
def reachShannonBfs {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) : QuasiMDDAt m n k :=
  if hk : k < n then
    let csFinal :=
      fixpointLoop (shannonLoopStep R) sliceWeight (m * Fintype.card (Fin n → Fin m))
        sliceWeight_le
        (fun cs hne => sliceWeight_lt_of_sliceLe_ne (shannonLoopStep_infl R cs) hne)
        (fun i => S.cofactor i)
    makeNode hk csFinal
  else
    S.reachBfs R

/-- **Appendix A Transformation Step 1 → Step 2** (`main.tex:1215-1230`):
Algorithm A2 computes the exact same diagram as Algorithm A1 (`reachBfs`). -/
theorem reachShannonBfs_eq_reachBfs {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    S.reachShannonBfs R = S.reachBfs R := by
  unfold reachShannonBfs
  split_ifs with hk
  · apply eq_of_stateSet_eq
    rw [stateSet_reachBfs_at]
    apply fixpointLoop_proj_eq (proj := fun cs => (makeNode hk cs).stateSet)
      (target := reachableStates S.stateSet (suffixRel k R.toRel))
    · rw [makeNode_cofactor hk]
      exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
    · intro cs
      exact stateSet_makeNode_mono hk (shannonLoopStep_infl R cs)
    · intro cs hcs
      exact foldl_invariant (shannonBlockStep R)
        (fun x => (makeNode hk x).stateSet ⊆ reachableStates S.stateSet (suffixRel k R.toRel))
        (fun p x hx => slice_image_block_invariant hk R
          (relImage_reachableStates_subset _ _) hx p.1 p.2)
        (allPairs m) hcs
    · intro cs hS hfix
      rw [makeNode_cofactor hk] at hS
      apply reachableStates_subset_of_closed hS
      apply closed_of_all_blocks_closed hk R
      intro i j
      have hpair : shannonBlockStep R cs (i, j) = cs :=
        foldl_fixed_imp_mem_fixed (shannonBlockStep R) sliceLe
          (fun _ _ => Finset.Subset.rfl)
          (fun _ _ _ h1 h2 t => Finset.Subset.trans (h1 t) (h2 t))
          (fun _ _ h1 h2 => sliceLe_antisymm h1 h2)
          (shannonBlockStep_infl R) (allPairs m) hfix (i, j) (mem_allPairs i j)
      have hj : (cs j).union ((cs i).image (R.relCofactor i j)) = cs j := by
        have := congrFun hpair j
        simpa only [shannonBlockStep, Function.update_self] using this
      have hset := congrArg QuasiMDDAt.stateSet hj
      rw [stateSet_union] at hset
      exact (Set.union_subset_iff.mp hset.subset).2
  · rfl

/-! ### Algorithm A3: Inner BFS while-loop for `i = j` (`main.tex:1239-1253`) -/

/-- Single `(i, j)` update of Algorithm A3: runs inner BFS (`reachBfs`) when `i = j` and
`Union(S[j], Image(S[i], R[i][j]))` when `i ≠ j` (`main.tex:1242-1249`). -/
def innerBfsBlockStep {m n k : ℕ} [NeZero m] (R : QuasiMDDAt m (2 * n) (2 * k))
    (cs : Fin m → QuasiMDDAt m n (k + 1)) (p : Fin m × Fin m) :
    Fin m → QuasiMDDAt m n (k + 1) :=
  if p.1 = p.2 then
    Function.update cs p.1 ((cs p.1).reachBfs (R.relCofactor p.1 p.1))
  else
    Function.update cs p.2 ((cs p.2).union ((cs p.1).image (R.relCofactor p.1 p.2)))

/-- One full `for i, j ∈ D` iteration of Algorithm A3. -/
def innerBfsLoopStep {m n k : ℕ} [NeZero m] (R : QuasiMDDAt m (2 * n) (2 * k))
    (cs : Fin m → QuasiMDDAt m n (k + 1)) : Fin m → QuasiMDDAt m n (k + 1) :=
  (allPairs m).foldl (innerBfsBlockStep R) cs

private theorem stateFinset_subset_reachBfs {m n k : ℕ} [NeZero m]
    (S : QuasiMDDAt m n k) (R : QuasiMDDAt m (2 * n) (2 * k)) :
    S.stateFinset ⊆ (S.reachBfs R).stateFinset := by
  intro x hx
  rw [mem_stateFinset, ← mem_stateSet, stateSet_reachBfs_at]
  exact subset_reachableStates S.stateSet (suffixRel k R.toRel) ((mem_stateSet S x).mpr
    ((mem_stateFinset S x).mp hx))

private theorem innerBfsBlockStep_infl {m n k : ℕ} [NeZero m]
    (R : QuasiMDDAt m (2 * n) (2 * k)) (p : Fin m × Fin m)
    (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceLe cs (innerBfsBlockStep R cs p) := by
  intro t
  unfold innerBfsBlockStep
  split_ifs with heq
  · by_cases ht : t = p.1
    · subst ht
      simp only [Function.update_self]
      exact stateFinset_subset_reachBfs _ _
    · simp only [Function.update_of_ne ht]
      exact Finset.Subset.rfl
  · by_cases ht : t = p.2
    · subst ht
      simp only [Function.update_self]
      exact stateFinset_subset_union_left _ _
    · simp only [Function.update_of_ne ht]
      exact Finset.Subset.rfl

private theorem innerBfsLoopStep_infl {m n k : ℕ} [NeZero m]
    (R : QuasiMDDAt m (2 * n) (2 * k)) (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceLe cs (innerBfsLoopStep R cs) :=
  foldl_infl (innerBfsBlockStep R) sliceLe (fun _ _ => Finset.Subset.rfl)
    (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
    (innerBfsBlockStep_infl R) (allPairs m) cs

/-- **Algorithm A3** (`main.tex:1239-1253`): replaces diagonal image steps `i = j` with inner
BFS fixed-point loops. -/
def reachInnerBfs {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) : QuasiMDDAt m n k :=
  if hk : k < n then
    let csFinal :=
      fixpointLoop (innerBfsLoopStep R) sliceWeight (m * Fintype.card (Fin n → Fin m))
        sliceWeight_le
        (fun cs hne => sliceWeight_lt_of_sliceLe_ne (innerBfsLoopStep_infl R cs) hne)
        (fun i => S.cofactor i)
    makeNode hk csFinal
  else
    S.reachBfs R

/-- **Appendix A Transformation Step 2 → Step 3** (`main.tex:1233-1255`):
Algorithm A3 computes the exact same diagram as Algorithm A2 (`reachShannonBfs`) and BFS. -/
theorem reachInnerBfs_eq_reachShannonBfs {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    S.reachInnerBfs R = S.reachShannonBfs R := by
  rw [reachShannonBfs_eq_reachBfs]
  unfold reachInnerBfs
  split_ifs with hk
  · apply eq_of_stateSet_eq
    rw [stateSet_reachBfs_at]
    apply fixpointLoop_proj_eq (proj := fun cs => (makeNode hk cs).stateSet)
      (target := reachableStates S.stateSet (suffixRel k R.toRel))
    · rw [makeNode_cofactor hk]
      exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
    · intro cs
      exact stateSet_makeNode_mono hk (innerBfsLoopStep_infl R cs)
    · intro cs hcs
      exact foldl_invariant (innerBfsBlockStep R)
        (fun x => (makeNode hk x).stateSet ⊆ reachableStates S.stateSet (suffixRel k R.toRel))
        (fun p x hx => by
          unfold innerBfsBlockStep
          split_ifs with heq
          · exact slice_diag_reach_invariant hk R (relImage_reachableStates_subset _ _) hx p.1
              (stateSet_reachBfs_at (x p.1) (R.relCofactor p.1 p.1))
          · exact slice_image_block_invariant hk R
              (relImage_reachableStates_subset _ _) hx p.1 p.2)
        (allPairs m) hcs
    · intro cs hS hfix
      rw [makeNode_cofactor hk] at hS
      apply reachableStates_subset_of_closed hS
      apply closed_of_all_blocks_closed hk R
      intro i j
      have hpair : innerBfsBlockStep R cs (i, j) = cs :=
        foldl_fixed_imp_mem_fixed (innerBfsBlockStep R) sliceLe
          (fun _ _ => Finset.Subset.rfl)
          (fun _ _ _ h1 h2 t => Finset.Subset.trans (h1 t) (h2 t))
          (fun _ _ h1 h2 => sliceLe_antisymm h1 h2)
          (innerBfsBlockStep_infl R) (allPairs m) hfix (i, j) (mem_allPairs i j)
      by_cases hij : i = j
      · subst hij
        have hi : (cs i).reachBfs (R.relCofactor i i) = cs i := by
          have := congrFun hpair i
          simpa only [innerBfsBlockStep, ↓reduceIte, Function.update_self] using this
        have hset : reachableStates (cs i).stateSet
            (suffixRel (k + 1) (R.relCofactor i i).toRel) = (cs i).stateSet := by
          rw [← stateSet_reachBfs_at, hi]
        rw [stateSet_image_at]
        calc
          relImage (cs i).stateSet (suffixRel (k + 1) (R.relCofactor i i).toRel)
              ⊆ relImage (reachableStates (cs i).stateSet
                (suffixRel (k + 1) (R.relCofactor i i).toRel))
                (suffixRel (k + 1) (R.relCofactor i i).toRel) :=
            relImage_mono (subset_reachableStates _ _)
          _ ⊆ reachableStates (cs i).stateSet (suffixRel (k + 1) (R.relCofactor i i).toRel) :=
            relImage_reachableStates_subset _ _
          _ = (cs i).stateSet := hset
      · have hj : (cs j).union ((cs i).image (R.relCofactor i j)) = cs j := by
          have := congrFun hpair j
          simpa only [innerBfsBlockStep, hij, ↓reduceIte, Function.update_self] using this
        have hset := congrArg QuasiMDDAt.stateSet hj
        rw [stateSet_union] at hset
        exact (Set.union_subset_iff.mp hset.subset).2
  · rfl

/-! ### Algorithm 3: `ReachMdd` (`alg:reach-rec-mdds`, `main.tex:905-910, 1267-1294`) -/

/-- Single `(i, j)` update of Algorithm 3 (`ReachMdd`), parameterized by the recursive call `recFn`
at level `k + 1` (`main.tex:1269-1276`). -/
def reachMddBlockStep {m n k : ℕ} [NeZero m]
    (recFn : QuasiMDDAt m n (k + 1) → QuasiMDDAt m (2 * n) (2 * (k + 1)) → QuasiMDDAt m n (k + 1))
    (R : QuasiMDDAt m (2 * n) (2 * k))
    (cs : Fin m → QuasiMDDAt m n (k + 1)) (p : Fin m × Fin m) :
    Fin m → QuasiMDDAt m n (k + 1) :=
  if p.1 = p.2 then
    Function.update cs p.1 (recFn (cs p.1) (R.relCofactor p.1 p.1))
  else
    Function.update cs p.2 ((cs p.2).union ((cs p.1).image (R.relCofactor p.1 p.2)))

/-- One loop iteration of `ReachMdd` along an arbitrary schedule
`schedule : List (Fin m × Fin m)`. -/
def reachMddScheduleStep {m n k : ℕ} [NeZero m]
    (recFn : QuasiMDDAt m n (k + 1) → QuasiMDDAt m (2 * n) (2 * (k + 1)) → QuasiMDDAt m n (k + 1))
    (schedule : List (Fin m × Fin m))
    (R : QuasiMDDAt m (2 * n) (2 * k))
    (cs : Fin m → QuasiMDDAt m n (k + 1)) : Fin m → QuasiMDDAt m n (k + 1) :=
  schedule.foldl (reachMddBlockStep recFn R) cs

private theorem reachMddBlockStep_infl {m n k : ℕ} [NeZero m]
    (recFn : QuasiMDDAt m n (k + 1) → QuasiMDDAt m (2 * n) (2 * (k + 1)) → QuasiMDDAt m n (k + 1))
    (h_rec : ∀ S' R', S'.stateFinset ⊆ (recFn S' R').stateFinset)
    (R : QuasiMDDAt m (2 * n) (2 * k)) (p : Fin m × Fin m)
    (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceLe cs (reachMddBlockStep recFn R cs p) := by
  intro t
  unfold reachMddBlockStep
  split_ifs with heq
  · by_cases ht : t = p.1
    · subst ht
      simp only [Function.update_self]
      exact h_rec _ _
    · simp only [Function.update_of_ne ht]
      exact Finset.Subset.rfl
  · by_cases ht : t = p.2
    · subst ht
      simp only [Function.update_self]
      exact stateFinset_subset_union_left _ _
    · simp only [Function.update_of_ne ht]
      exact Finset.Subset.rfl

/-- Inflationarity of one full `reachMddScheduleStep` loop iteration. -/
theorem reachMddScheduleStep_infl {m n k : ℕ} [NeZero m]
    (recFn : QuasiMDDAt m n (k + 1) → QuasiMDDAt m (2 * n) (2 * (k + 1)) → QuasiMDDAt m n (k + 1))
    (h_rec : ∀ S' R', S'.stateFinset ⊆ (recFn S' R').stateFinset)
    (schedule : List (Fin m × Fin m))
    (R : QuasiMDDAt m (2 * n) (2 * k)) (cs : Fin m → QuasiMDDAt m n (k + 1)) :
    sliceLe cs (reachMddScheduleStep recFn schedule R cs) :=
  foldl_infl (reachMddBlockStep recFn R) sliceLe (fun _ _ => Finset.Subset.rfl)
    (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
    (reachMddBlockStep_infl recFn h_rec R) schedule cs

private def reachMddPermCore {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m)) :
    (k : ℕ) → (S : QuasiMDDAt m n k) → (R : QuasiMDDAt m (2 * n) (2 * k)) →
      {res : QuasiMDDAt m n k // S.stateFinset ⊆ res.stateFinset}
  | k, S, R =>
    if hS0 : S = leaf false then
      ⟨leaf false, by rw [hS0]⟩
    else if R = leaf false then
      ⟨S, Finset.Subset.rfl⟩
    else if hS1 : S = leaf true then
      ⟨leaf true, by rw [hS1]⟩
    else if R = leaf true then
      ⟨leaf true, fun x _ => by simp⟩
    else if hk : k < n then
      let recFn := fun S' R' => (reachMddPermCore schedule (k + 1) S' R').val
      let h_rec := fun S' R' => (reachMddPermCore schedule (k + 1) S' R').property
      let cs₀ : Fin m → QuasiMDDAt m n (k + 1) := fun i => S.cofactor i
      let csFinal :=
        fixpointLoop (reachMddScheduleStep recFn schedule R) sliceWeight
          (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
          (fun cs hne =>
            sliceWeight_lt_of_sliceLe_ne (reachMddScheduleStep_infl recFn h_rec schedule R cs) hne)
          cs₀
      ⟨makeNode hk csFinal, by
        have hle : sliceLe cs₀ csFinal :=
          fixpointLoop_le_of_step_infl (reachMddScheduleStep recFn schedule R) sliceWeight
            (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
            (fun cs hne => sliceWeight_lt_of_sliceLe_ne
              (reachMddScheduleStep_infl recFn h_rec schedule R cs) hne)
            sliceLe (fun _ _ => Finset.Subset.rfl)
            (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
            (reachMddScheduleStep_infl recFn h_rec schedule R) cs₀
        have hsub := stateSet_makeNode_mono hk hle
        rw [makeNode_cofactor hk] at hsub
        intro x hx
        exact (mem_stateFinset _ x).mpr ((mem_stateSet _ x).mp (hsub ((mem_stateSet S x).mpr
          ((mem_stateFinset S x).mp hx))))⟩
    else
      ⟨S, Finset.Subset.rfl⟩
termination_by k _ _ => n - k

/-- Schedule-parameterized `ReachMdd` at level `k`. -/
def reachMddPermAt {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m)) {k : ℕ}
    (S : QuasiMDDAt m n k) (R : QuasiMDDAt m (2 * n) (2 * k)) : QuasiMDDAt m n k :=
  (reachMddPermCore schedule k S R).val

/-- Inflationarity of `reachMddPermAt`: every initial state remains in the output. -/
theorem stateFinset_subset_reachMddPermAt {m n k : ℕ} [NeZero m]
    (schedule : List (Fin m × Fin m)) (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    S.stateFinset ⊆ (reachMddPermAt schedule S R).stateFinset :=
  (reachMddPermCore schedule k S R).property

/-- **Algorithm 3 (`ReachMdd`) at level `k`**
(`alg:reach-rec-mdds`, `main.tex:905-910, 1267-1294`). -/
def reachMddAt {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) : QuasiMDDAt m n k :=
  reachMddPermAt (allPairs m) S R

/-- **Algorithm 3 (`ReachMdd`)** (`alg:reach-rec-mdds`, `main.tex:905-910`): computes all reachable
states `S.R*` given an `n`-variable state MDD `S` and a `2n`-variable interleaved transition
relation MDD `R`. -/
def reachMdd {m n : ℕ} [NeZero m] (S : QuasiMDD m n) (R : QuasiMDD m (2 * n)) : QuasiMDD m n :=
  reachMddAt S R

/-- Verbatim unfolding equation for `reachMddPermAt` showing the 4 terminal cases and recursive
loop (`main.tex:1267-1294`). -/
theorem reachMddPermAt_eq {m n k : ℕ} [NeZero m] (schedule : List (Fin m × Fin m))
    (S : QuasiMDDAt m n k) (R : QuasiMDDAt m (2 * n) (2 * k)) :
    reachMddPermAt schedule S R =
      if S = leaf false then leaf false
      else if R = leaf false then S
      else if S = leaf true then leaf true
      else if R = leaf true then leaf true
      else if hk : k < n then
        makeNode hk (fixpointLoop (reachMddScheduleStep (reachMddPermAt schedule) schedule R)
          sliceWeight (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
          (fun cs hne => sliceWeight_lt_of_sliceLe_ne
            (reachMddScheduleStep_infl (reachMddPermAt schedule)
              (stateFinset_subset_reachMddPermAt schedule) schedule R cs) hne)
          (fun i => S.cofactor i))
      else S := by
  unfold reachMddPermAt
  rw [reachMddPermCore]
  split_ifs <;> rfl

/-- Inflationarity of `reachMddAt`: every initial state remains in the output. -/
theorem stateFinset_subset_reachMddAt {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    S.stateFinset ⊆ (reachMddAt S R).stateFinset :=
  stateFinset_subset_reachMddPermAt (allPairs m) S R

/-- Verbatim unfolding equation for Algorithm 3 (`reachMddAt`, `main.tex:1267-1294`). -/
theorem reachMddAt_eq {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    reachMddAt S R =
      if S = leaf false then leaf false
      else if R = leaf false then S
      else if S = leaf true then leaf true
      else if R = leaf true then leaf true
      else if hk : k < n then
        makeNode hk (fixpointLoop (reachMddScheduleStep reachMddAt (allPairs m) R)
          sliceWeight (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
          (fun cs hne => sliceWeight_lt_of_sliceLe_ne
            (reachMddScheduleStep_infl reachMddAt
              stateFinset_subset_reachMddAt (allPairs m) R cs) hne)
          (fun i => S.cofactor i))
      else S := by
  unfold reachMddAt
  exact reachMddPermAt_eq (allPairs m) S R

/-- **Appendix A Transformation Step 3 → Step 4 + Terminal Cases + Permutation Invariance**
(`main.tex:1260-1296, 1320`): for any schedule covering every `(i, j) ∈ Fin m × Fin m`,
`reachMddPermAt schedule S R` computes `reachableStates S.stateSet (suffixRel k R.toRel)`. -/
theorem stateSet_reachMddPermAt {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m))
    (hcover : ∀ i j : Fin m, (i, j) ∈ schedule) :
    ∀ {k : ℕ} (S : QuasiMDDAt m n k) (R : QuasiMDDAt m (2 * n) (2 * k)),
      (reachMddPermAt schedule S R).stateSet =
        reachableStates S.stateSet (suffixRel k R.toRel)
  | k, S, R => by
    rw [reachMddPermAt_eq]
    split_ifs with hS0 hR0 hS1 hR1 hk
    · subst hS0
      simp only [stateSet_leaf_false, reachableStates_empty]
    · subst hR0
      have hbot : suffixRel k (leaf false : QuasiMDDAt m (2 * n) (2 * k)).toRel =
          fun _ _ => False := by
        rw [suffixRel_congr (fun x y => toRel_leaf_false x y), suffixRel_bot]
      rw [hbot, reachableStates_bot]
    · subst hS1
      simp only [stateSet_leaf_true, reachableStates_univ]
    · subst hR1
      have htop : suffixRel k (leaf true : QuasiMDDAt m (2 * n) (2 * k)).toRel =
          suffixRel k (fun _ _ => True) :=
        suffixRel_congr (fun x y => toRel_leaf_true x y)
      rw [stateSet_leaf_true, htop]
      refine (reachableStates_suffixRel_top ?_ ((ne_leaf_false_iff_nonempty S).mp hS0)).symm
      intro x y hxy
      simp only [mem_stateSet, S.eval_congr_of_level hxy]
    · have ih : ∀ (S' : QuasiMDDAt m n (k + 1)) (R' : QuasiMDDAt m (2 * n) (2 * (k + 1))),
          (reachMddPermAt schedule S' R').stateSet =
            reachableStates S'.stateSet (suffixRel (k + 1) R'.toRel) :=
        fun S' R' => stateSet_reachMddPermAt schedule hcover S' R'
      apply fixpointLoop_proj_eq (proj := fun cs => (makeNode hk cs).stateSet)
        (target := reachableStates S.stateSet (suffixRel k R.toRel))
      · rw [makeNode_cofactor hk]
        exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
      · intro cs
        exact stateSet_makeNode_mono hk
          (reachMddScheduleStep_infl (reachMddPermAt schedule)
            (stateFinset_subset_reachMddPermAt schedule) schedule R cs)
      · intro cs hcs
        exact foldl_invariant (reachMddBlockStep (reachMddPermAt schedule) R)
          (fun x => (makeNode hk x).stateSet ⊆ reachableStates S.stateSet (suffixRel k R.toRel))
          (fun p x hx => by
            unfold reachMddBlockStep
            split_ifs with heq
            · exact slice_diag_reach_invariant hk R (relImage_reachableStates_subset _ _) hx p.1
                (ih (x p.1) (R.relCofactor p.1 p.1))
            · exact slice_image_block_invariant hk R
                (relImage_reachableStates_subset _ _) hx p.1 p.2)
          schedule hcs
      · intro cs hS hfix
        rw [makeNode_cofactor hk] at hS
        apply reachableStates_subset_of_closed hS
        apply closed_of_all_blocks_closed hk R
        intro i j
        have hpair : reachMddBlockStep (reachMddPermAt schedule) R cs (i, j) = cs :=
          foldl_fixed_imp_mem_fixed (reachMddBlockStep (reachMddPermAt schedule) R) sliceLe
            (fun _ _ => Finset.Subset.rfl)
            (fun _ _ _ h1 h2 t => Finset.Subset.trans (h1 t) (h2 t))
            (fun _ _ h1 h2 => sliceLe_antisymm h1 h2)
            (reachMddBlockStep_infl (reachMddPermAt schedule)
              (stateFinset_subset_reachMddPermAt schedule) R)
            schedule hfix (i, j) (hcover i j)
        by_cases hij : i = j
        · subst hij
          have hi : reachMddPermAt schedule (cs i) (R.relCofactor i i) = cs i := by
            have := congrFun hpair i
            simpa only [reachMddBlockStep, ↓reduceIte, Function.update_self] using this
          have hset : reachableStates (cs i).stateSet
              (suffixRel (k + 1) (R.relCofactor i i).toRel) = (cs i).stateSet := by
            rw [← ih, hi]
          rw [stateSet_image_at]
          calc
            relImage (cs i).stateSet (suffixRel (k + 1) (R.relCofactor i i).toRel)
                ⊆ relImage (reachableStates (cs i).stateSet
                  (suffixRel (k + 1) (R.relCofactor i i).toRel))
                  (suffixRel (k + 1) (R.relCofactor i i).toRel) :=
              relImage_mono (subset_reachableStates _ _)
            _ ⊆ reachableStates (cs i).stateSet (suffixRel (k + 1) (R.relCofactor i i).toRel) :=
              relImage_reachableStates_subset _ _
            _ = (cs i).stateSet := hset
        · have hj : (cs j).union ((cs i).image (R.relCofactor i j)) = cs j := by
            have := congrFun hpair j
            simpa only [reachMddBlockStep, hij, ↓reduceIte, Function.update_self] using this
          have hset := congrArg QuasiMDDAt.stateSet hj
          rw [stateSet_union] at hset
          exact (Set.union_subset_iff.mp hset.subset).2
    · obtain ⟨bS, rfl⟩ := eq_leaf_of_ge (by omega) S
      cases bS
      · exact absurd rfl hS0
      · exact absurd rfl hS1
termination_by k _ _ => n - k

/-- Equivalence of Algorithm 3 (`reachMddAt`) with Algorithm A3 (`reachInnerBfs`), completing the
Appendix A transformation chain `reachBfs = reachShannonBfs = reachInnerBfs = reachMddAt`. -/
theorem reachMddAt_eq_reachInnerBfs {m n k : ℕ} [NeZero m] (S : QuasiMDDAt m n k)
    (R : QuasiMDDAt m (2 * n) (2 * k)) :
    reachMddAt S R = S.reachInnerBfs R := by
  rw [reachInnerBfs_eq_reachShannonBfs, reachShannonBfs_eq_reachBfs]
  apply eq_of_stateSet_eq
  rw [reachMddAt, stateSet_reachMddPermAt (allPairs m) mem_allPairs, stateSet_reachBfs_at]

/-- **Theorem 1 (`th:reachmdd-proof`, `main.tex:919-922`)**: Given two MDDs `S` and `R` with `n`
and `2n` variables respectively, `reachMdd S R` (Algorithm 3) computes all reachable states
`S.R*`. -/
theorem reachMdd_correct {m n : ℕ} [NeZero m] (S : QuasiMDD m n) (R : QuasiMDD m (2 * n)) :
    (reachMdd S R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [reachMdd, reachMddAt, suffixRel_zero] using
    stateSet_reachMddPermAt (allPairs m) mem_allPairs S R

/-- **Loop-order permutation correctness** (`main.tex:1320`): for any schedule covering all pairs
`Fin m × Fin m`, permuted `ReachMdd` computes the exact reachable state set `S.R*`. -/
theorem reachMddPerm_correct {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m))
    (hcover : ∀ i j : Fin m, (i, j) ∈ schedule) (S : QuasiMDD m n) (R : QuasiMDD m (2 * n)) :
    (reachMddPermAt schedule S R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [suffixRel_zero] using stateSet_reachMddPermAt schedule hcover S R

/-- Corollary 1 specialization on Quasi-ROBDDs (`m = 2`, permuted schedule matching Algorithm 1,
`main.tex:943-950, 1299-1322`): `ReachBdd` on `QuasiROBDD` computes `S.R*`. -/
theorem quasiROBDD_reachBdd_correct {n : ℕ} (S : QuasiROBDD n) (R : QuasiROBDD (2 * n)) :
    (reachMddPermAt [(0, 0), (0, 1), (1, 1), (1, 0)] S R).stateSet =
      reachableStates S.stateSet R.toRel := by
  apply reachMddPerm_correct
  intro i j
  fin_cases i <;> fin_cases j <;> simp

end QuasiMDDAt

end DecisionDiagram

end Papers.arxiv_2212_03684
