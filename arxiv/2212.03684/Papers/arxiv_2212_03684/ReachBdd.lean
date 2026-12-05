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
public import Papers.arxiv_2212_03684.ReachMdd
public import Papers.arxiv_2212_03684.SymbolicTS

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# `ReachRomdd`, `ReachBdd` (Algorithm 1), and `ReachBddPar` (Algorithm 2)

This module formalizes Bryant-reduced MDD reachability (`ROMDDAt.reachRomdd`), the sequential
ROBDD reachability operation `ReachBdd` (Section 3.1, `alg:reach-rec`, `main.tex:698-740,
816-822`), the parallelized ROBDD reachability operation `ReachBddPar` (Section 3.1,
`alg:reach-rec-par`, `main.tex:742-754`), and **Corollary 1** (`th:reachbdd-proof`,
`main.tex:943-950, 1299-1322`) of Sebastiaan Brand, Thomas Bäck, and Alfons Laarman,
*A Decision Diagram Operation for Reachability* (`arXiv:2212.03684`).

## Main definitions

- `Papers.arxiv_2212_03684.DecisionDiagram.ROMDDAt.reachRomdd`, `reachRomddAt`,
  `reachRomddPermAt`: Bryant-reduced MDD generalization of Algorithm 3.
- `Papers.arxiv_2212_03684.DecisionDiagram.ROBDD.reachBdd`, `reachBddAt`, `reachBddLoopStep`,
  `reachBddLoopSteps`: Algorithm 1 (`ReachBdd`, `alg:reach-rec`).
- `Papers.arxiv_2212_03684.DecisionDiagram.ROBDD.reachBddPar`, `reachBddParAt`,
  `reachBddParLoopStep`, `reachBddParLoopSteps`: Algorithm 2 (`ReachBddPar`, `alg:reach-rec-par`).

## Main results

- `Papers.arxiv_2212_03684.DecisionDiagram.ROMDDAt.reachRomdd_correct`: **Theorem 1** for
  Bryant-reduced `ROMDD`.
- `Papers.arxiv_2212_03684.DecisionDiagram.ROBDD.reachBdd_correct`: **Corollary 1**
  (`th:reachbdd-proof`, `main.tex:943-946`) for `ROBDD`.
- `Papers.arxiv_2212_03684.DecisionDiagram.ROBDD.reachBddPar_correct`: correctness of the
  parallelized algorithm `ReachBddPar` (`alg:reach-rec-par`, `main.tex:748-753`).
-/

public section

namespace Papers.arxiv_2212_03684

namespace DecisionDiagram

/-! ### Bryant-reduced MDD reachability (`ROMDDAt`) -/

namespace ROMDDAt

/-- Pointwise state-finset inclusion order on `ROMDDAt` slice vectors. -/
def sliceLe {m n k : ℕ} (cs₁ cs₂ : Fin m → ROMDDAt m n (k + 1)) : Prop :=
  ∀ i : Fin m, (cs₁ i).stateFinset ⊆ (cs₂ i).stateFinset

/-- Total state-count weight of a `ROMDDAt` slice vector. -/
def sliceWeight {m n k : ℕ} (cs : Fin m → ROMDDAt m n (k + 1)) : ℕ :=
  ∑ i : Fin m, (cs i).stateFinset.card

/-- `sliceWeight` is bounded by `m * Fintype.card (Fin n → Fin m)`. -/
theorem sliceWeight_le {m n k : ℕ} (cs : Fin m → ROMDDAt m n (k + 1)) :
    sliceWeight cs ≤ m * Fintype.card (Fin n → Fin m) := by
  calc
    sliceWeight cs = ∑ i : Fin m, (cs i).stateFinset.card := rfl
    _ ≤ ∑ _i : Fin m, Fintype.card (Fin n → Fin m) :=
      Finset.sum_le_sum fun i _ => Finset.card_le_univ (cs i).stateFinset
    _ = m * Fintype.card (Fin n → Fin m) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Antisymmetry of `sliceLe` on canonical `ROMDDAt` slice vectors. -/
theorem sliceLe_antisymm {m n k : ℕ} [NeZero m] {cs₁ cs₂ : Fin m → ROMDDAt m n (k + 1)}
    (h12 : sliceLe cs₁ cs₂) (h21 : sliceLe cs₂ cs₁) : cs₁ = cs₂ := by
  funext i
  exact eq_of_stateFinset_eq (Finset.Subset.antisymm (h12 i) (h21 i))

/-- Strictly increasing `sliceWeight` whenever a slice-inflationary step changes `cs`. -/
theorem sliceWeight_lt_of_sliceLe_ne {m n k : ℕ} [NeZero m]
    {cs₁ cs₂ : Fin m → ROMDDAt m n (k + 1)} (hle : sliceLe cs₁ cs₂) (hne : cs₂ ≠ cs₁) :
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

/-- Pointwise inclusion of `ROMDDAt` slices implies inclusion of `makeNode` state sets. -/
theorem stateSet_makeNode_mono {m n k : ℕ} [NeZero m] (hk : k < n)
    {cs₁ cs₂ : Fin m → ROMDDAt m n (k + 1)} (hle : sliceLe cs₁ cs₂) :
    (makeNode hk cs₁).stateSet ⊆ (makeNode hk cs₂).stateSet := by
  intro x hx
  rw [mem_stateSet, eval_makeNode hk] at hx ⊢
  have hsub := hle (x ⟨k, hk⟩)
  exact (mem_stateFinset (cs₂ (x ⟨k, hk⟩)) x).mp
    (hsub ((mem_stateFinset (cs₁ (x ⟨k, hk⟩)) x).mpr hx))

/-- Updating slice `j` with `Image(cs i, R[i][j])` preserves any `suffixRel k R.toRel`-closed
superset `U`. -/
theorem slice_image_block_invariant {m n k : ℕ} [NeZero m] (hk : k < n)
    (R : ROMDDAt m (2 * n) (2 * k)) {U : Set (Fin n → Fin m)}
    (hU : relImage U (suffixRel k R.toRel) ⊆ U)
    {cs : Fin m → ROMDDAt m n (k + 1)} (hcs : (makeNode hk cs).stateSet ⊆ U)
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

/-- Updating diagonal slice `i` with its internal reachability closure preserves any
`suffixRel k R.toRel`-closed superset `U`. -/
theorem slice_diag_reach_invariant {m n k : ℕ} [NeZero m] (hk : k < n)
    (R : ROMDDAt m (2 * n) (2 * k)) {U : Set (Fin n → Fin m)}
    (hU : relImage U (suffixRel k R.toRel) ⊆ U)
    {cs : Fin m → ROMDDAt m n (k + 1)} (hcs : (makeNode hk cs).stateSet ⊆ U)
    (i : Fin m) {d : ROMDDAt m n (k + 1)}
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

/-- If a `ROMDDAt` slice vector is closed under all `(i, j)`-image blocks, then `makeNode hk cs`
is closed under `suffixRel k R.toRel`. -/
theorem closed_of_all_blocks_closed {m n k : ℕ} [NeZero m] (hk : k < n)
    (R : ROMDDAt m (2 * n) (2 * k)) {cs : Fin m → ROMDDAt m n (k + 1)}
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

/-- Single `(i, j)` update of `ReachMdd` on Bryant-reduced `ROMDDAt`. -/
def reachRomddBlockStep {m n k : ℕ} [NeZero m]
    (recFn : ROMDDAt m n (k + 1) → ROMDDAt m (2 * n) (2 * (k + 1)) → ROMDDAt m n (k + 1))
    (R : ROMDDAt m (2 * n) (2 * k))
    (cs : Fin m → ROMDDAt m n (k + 1)) (p : Fin m × Fin m) :
    Fin m → ROMDDAt m n (k + 1) :=
  if p.1 = p.2 then
    Function.update cs p.1 (recFn (cs p.1) (R.relCofactor p.1 p.1))
  else
    Function.update cs p.2 ((cs p.2).union ((cs p.1).image (R.relCofactor p.1 p.2)))

/-- One loop iteration of `ReachMdd` on `ROMDDAt` along an arbitrary schedule. -/
def reachRomddScheduleStep {m n k : ℕ} [NeZero m]
    (recFn : ROMDDAt m n (k + 1) → ROMDDAt m (2 * n) (2 * (k + 1)) → ROMDDAt m n (k + 1))
    (schedule : List (Fin m × Fin m))
    (R : ROMDDAt m (2 * n) (2 * k))
    (cs : Fin m → ROMDDAt m n (k + 1)) : Fin m → ROMDDAt m n (k + 1) :=
  schedule.foldl (reachRomddBlockStep recFn R) cs

private theorem reachRomddBlockStep_infl {m n k : ℕ} [NeZero m]
    (recFn : ROMDDAt m n (k + 1) → ROMDDAt m (2 * n) (2 * (k + 1)) → ROMDDAt m n (k + 1))
    (h_rec : ∀ S' R', S'.stateFinset ⊆ (recFn S' R').stateFinset)
    (R : ROMDDAt m (2 * n) (2 * k)) (p : Fin m × Fin m)
    (cs : Fin m → ROMDDAt m n (k + 1)) :
    sliceLe cs (reachRomddBlockStep recFn R cs p) := by
  intro t
  unfold reachRomddBlockStep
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

/-- Inflationarity of one full `reachRomddScheduleStep` loop iteration. -/
theorem reachRomddScheduleStep_infl {m n k : ℕ} [NeZero m]
    (recFn : ROMDDAt m n (k + 1) → ROMDDAt m (2 * n) (2 * (k + 1)) → ROMDDAt m n (k + 1))
    (h_rec : ∀ S' R', S'.stateFinset ⊆ (recFn S' R').stateFinset)
    (schedule : List (Fin m × Fin m))
    (R : ROMDDAt m (2 * n) (2 * k)) (cs : Fin m → ROMDDAt m n (k + 1)) :
    sliceLe cs (reachRomddScheduleStep recFn schedule R cs) :=
  foldl_infl (reachRomddBlockStep recFn R) sliceLe (fun _ _ => Finset.Subset.rfl)
    (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
    (reachRomddBlockStep_infl recFn h_rec R) schedule cs

private def reachRomddPermCore {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m)) :
    (k : ℕ) → (S : ROMDDAt m n k) → (R : ROMDDAt m (2 * n) (2 * k)) →
      {res : ROMDDAt m n k // S.stateFinset ⊆ res.stateFinset}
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
      let recFn := fun S' R' => (reachRomddPermCore schedule (k + 1) S' R').val
      let h_rec := fun S' R' => (reachRomddPermCore schedule (k + 1) S' R').property
      let cs₀ : Fin m → ROMDDAt m n (k + 1) := fun i => S.cofactor i
      let csFinal :=
        fixpointLoop (reachRomddScheduleStep recFn schedule R) sliceWeight
          (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
          (fun cs hne => sliceWeight_lt_of_sliceLe_ne
            (reachRomddScheduleStep_infl recFn h_rec schedule R cs) hne)
          cs₀
      ⟨makeNode hk csFinal, by
        have hle : sliceLe cs₀ csFinal :=
          fixpointLoop_le_of_step_infl (reachRomddScheduleStep recFn schedule R) sliceWeight
            (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
            (fun cs hne => sliceWeight_lt_of_sliceLe_ne
              (reachRomddScheduleStep_infl recFn h_rec schedule R cs) hne)
            sliceLe (fun _ _ => Finset.Subset.rfl)
            (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
            (reachRomddScheduleStep_infl recFn h_rec schedule R) cs₀
        have hsub := stateSet_makeNode_mono hk hle
        rw [makeNode_cofactor hk] at hsub
        intro x hx
        exact (mem_stateFinset _ x).mpr ((mem_stateSet _ x).mp (hsub ((mem_stateSet S x).mpr
          ((mem_stateFinset S x).mp hx))))⟩
    else
      ⟨S, Finset.Subset.rfl⟩
termination_by k _ _ => n - k

/-- Schedule-parameterized `ReachMdd` on Bryant-reduced `ROMDDAt` at level `k`. -/
def reachRomddPermAt {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m)) {k : ℕ}
    (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k)) : ROMDDAt m n k :=
  (reachRomddPermCore schedule k S R).val

/-- Inflationarity of `reachRomddPermAt`. -/
theorem stateFinset_subset_reachRomddPermAt {m n k : ℕ} [NeZero m]
    (schedule : List (Fin m × Fin m)) (S : ROMDDAt m n k)
    (R : ROMDDAt m (2 * n) (2 * k)) :
    S.stateFinset ⊆ (reachRomddPermAt schedule S R).stateFinset :=
  (reachRomddPermCore schedule k S R).property

/-- Algorithm 3 (`ReachMdd`) on Bryant-reduced `ROMDDAt` at level `k`. -/
def reachRomddAt {m n k : ℕ} [NeZero m] (S : ROMDDAt m n k)
    (R : ROMDDAt m (2 * n) (2 * k)) : ROMDDAt m n k :=
  reachRomddPermAt (allPairs m) S R

/-- Algorithm 3 (`ReachMdd`) on Bryant-reduced `ROMDD m n`. -/
def reachRomdd {m n : ℕ} [NeZero m] (S : ROMDD m n) (R : ROMDD m (2 * n)) : ROMDD m n :=
  reachRomddAt S R

/-- Verbatim unfolding equation for `reachRomddPermAt`. -/
theorem reachRomddPermAt_eq {m n k : ℕ} [NeZero m] (schedule : List (Fin m × Fin m))
    (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k)) :
    reachRomddPermAt schedule S R =
      if S = leaf false then leaf false
      else if R = leaf false then S
      else if S = leaf true then leaf true
      else if R = leaf true then leaf true
      else if hk : k < n then
        makeNode hk (fixpointLoop (reachRomddScheduleStep (reachRomddPermAt schedule) schedule R)
          sliceWeight (m * Fintype.card (Fin n → Fin m)) sliceWeight_le
          (fun cs hne => sliceWeight_lt_of_sliceLe_ne
            (reachRomddScheduleStep_infl (reachRomddPermAt schedule)
              (stateFinset_subset_reachRomddPermAt schedule) schedule R cs) hne)
          (fun i => S.cofactor i))
      else S := by
  unfold reachRomddPermAt
  rw [reachRomddPermCore]
  split_ifs <;> rfl

/-- Correctness of schedule-parameterized `ReachMdd` on `ROMDDAt` at arbitrary level `k ≤ n`. -/
theorem stateSet_reachRomddPermAt {m n : ℕ} [NeZero m] (schedule : List (Fin m × Fin m))
    (hcover : ∀ i j : Fin m, (i, j) ∈ schedule) :
    ∀ {k : ℕ} (S : ROMDDAt m n k) (R : ROMDDAt m (2 * n) (2 * k)),
      (reachRomddPermAt schedule S R).stateSet =
        reachableStates S.stateSet (suffixRel k R.toRel)
  | k, S, R => by
    rw [reachRomddPermAt_eq]
    split_ifs with hS0 hR0 hS1 hR1 hk
    · subst hS0
      simp only [stateSet_leaf_false, reachableStates_empty]
    · subst hR0
      have hbot : suffixRel k (leaf false : ROMDDAt m (2 * n) (2 * k)).toRel =
          fun _ _ => False := by
        rw [suffixRel_congr (fun x y => toRel_leaf_false x y), suffixRel_bot]
      rw [hbot, reachableStates_bot]
    · subst hS1
      simp only [stateSet_leaf_true, reachableStates_univ]
    · subst hR1
      have htop : suffixRel k (leaf true : ROMDDAt m (2 * n) (2 * k)).toRel =
          suffixRel k (fun _ _ => True) :=
        suffixRel_congr (fun x y => toRel_leaf_true x y)
      rw [stateSet_leaf_true, htop]
      refine (reachableStates_suffixRel_top ?_ ((ne_leaf_false_iff_nonempty S).mp hS0)).symm
      intro x y hxy
      simp only [mem_stateSet, S.eval_congr_of_level hxy]
    · have ih : ∀ (S' : ROMDDAt m n (k + 1)) (R' : ROMDDAt m (2 * n) (2 * (k + 1))),
          (reachRomddPermAt schedule S' R').stateSet =
            reachableStates S'.stateSet (suffixRel (k + 1) R'.toRel) :=
        fun S' R' => stateSet_reachRomddPermAt schedule hcover S' R'
      apply fixpointLoop_proj_eq (proj := fun cs => (makeNode hk cs).stateSet)
        (target := reachableStates S.stateSet (suffixRel k R.toRel))
      · rw [makeNode_cofactor hk]
        exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
      · intro cs
        exact stateSet_makeNode_mono hk
          (reachRomddScheduleStep_infl (reachRomddPermAt schedule)
            (stateFinset_subset_reachRomddPermAt schedule) schedule R cs)
      · intro cs hcs
        exact foldl_invariant (reachRomddBlockStep (reachRomddPermAt schedule) R)
          (fun x => (makeNode hk x).stateSet ⊆ reachableStates S.stateSet (suffixRel k R.toRel))
          (fun p x hx => by
            unfold reachRomddBlockStep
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
        have hpair : reachRomddBlockStep (reachRomddPermAt schedule) R cs (i, j) = cs :=
          foldl_fixed_imp_mem_fixed (reachRomddBlockStep (reachRomddPermAt schedule) R) sliceLe
            (fun _ _ => Finset.Subset.rfl)
            (fun _ _ _ h1 h2 t => Finset.Subset.trans (h1 t) (h2 t))
            (fun _ _ h1 h2 => sliceLe_antisymm h1 h2)
            (reachRomddBlockStep_infl (reachRomddPermAt schedule)
              (stateFinset_subset_reachRomddPermAt schedule) R)
            schedule hfix (i, j) (hcover i j)
        by_cases hij : i = j
        · subst hij
          have hi : reachRomddPermAt schedule (cs i) (R.relCofactor i i) = cs i := by
            have := congrFun hpair i
            simpa only [reachRomddBlockStep, ↓reduceIte, Function.update_self] using this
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
            simpa only [reachRomddBlockStep, hij, ↓reduceIte, Function.update_self] using this
          have hset := congrArg ROMDDAt.stateSet hj
          rw [stateSet_union] at hset
          exact (Set.union_subset_iff.mp hset.subset).2
    · obtain ⟨bS, rfl⟩ := eq_leaf_of_ge (by omega) S
      cases bS
      · exact absurd rfl hS0
      · exact absurd rfl hS1
termination_by k _ _ => n - k

/-- **Theorem 1 for Bryant-reduced MDDs (`ROMDD`)**: `reachRomdd S R` computes `S.R*`. -/
theorem reachRomdd_correct {m n : ℕ} [NeZero m] (S : ROMDD m n) (R : ROMDD m (2 * n)) :
    (reachRomdd S R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [reachRomdd, reachRomddAt, suffixRel_zero] using
    stateSet_reachRomddPermAt (allPairs m) mem_allPairs S R

end ROMDDAt

/-! ### Algorithm 1 (`ReachBdd`) and Algorithm 2 (`ReachBddPar`) on ROBDDs -/

namespace ROBDD

/-- Explicit 4-step loop body of Algorithm 1 (`ReachBdd`, `main.tex:816-822, 1308-1320`):
1. `S[0] ← recFn(S[0], R[00])`
2. `S[1] ← Union(S[1], Image(S[0], R[01]))`
3. `S[1] ← recFn(S[1], R[11])`
4. `S[0] ← Union(S[0], Image(S[1], R[10]))` -/
def reachBddLoopStep {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k))
    (cs : Fin 2 → ROMDDAt 2 n (k + 1)) : Fin 2 → ROMDDAt 2 n (k + 1) :=
  let s0 := recFn (cs 0) (R.relCofactor 0 0)
  let s1 := (cs 1).union (s0.image (R.relCofactor 0 1))
  let s1' := recFn s1 (R.relCofactor 1 1)
  let s0' := s0.union (s1'.image (R.relCofactor 1 0))
  fun i => if i = 0 then s0' else s1'

/-- Slice `0` output of `reachBddLoopStep`. -/
theorem reachBddLoopStep_zero {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    reachBddLoopStep recFn R cs 0 =
      let s0 := recFn (cs 0) (R.relCofactor 0 0)
      let s1 := (cs 1).union (s0.image (R.relCofactor 0 1))
      let s1' := recFn s1 (R.relCofactor 1 1)
      s0.union (s1'.image (R.relCofactor 1 0)) := by
  simp [reachBddLoopStep]

/-- Slice `1` output of `reachBddLoopStep`. -/
theorem reachBddLoopStep_one {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    reachBddLoopStep recFn R cs 1 =
      let s0 := recFn (cs 0) (R.relCofactor 0 0)
      let s1 := (cs 1).union (s0.image (R.relCofactor 0 1))
      recFn s1 (R.relCofactor 1 1) := by
  simp [reachBddLoopStep]

/-- Exact equivalence between the explicit 4-line `reachBddLoopStep` and the permuted `m = 2`
schedule `[(0, 0), (0, 1), (1, 1), (1, 0)]` of Appendix A (`main.tex:1302-1320`). -/
theorem reachBddLoopStep_eq_schedule {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    reachBddLoopStep recFn R cs =
      ROMDDAt.reachRomddScheduleStep recFn [(0, 0), (0, 1), (1, 1), (1, 0)] R cs := by
  funext i
  fin_cases i <;>
    simp [reachBddLoopStep, ROMDDAt.reachRomddScheduleStep, ROMDDAt.reachRomddBlockStep]

/-- **Algorithm 1 (`ReachBdd`) at level `k`** (`alg:reach-rec`, `main.tex:706-718, 816-822`). -/
def reachBddAt {n k : ℕ} (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k)) :
    ROMDDAt 2 n k :=
  ROMDDAt.reachRomddPermAt [(0, 0), (0, 1), (1, 1), (1, 0)] S R

/-- **Algorithm 1 (`ReachBdd`)** (`alg:reach-rec`, `main.tex:706-710`): computes all reachable
states `S.R*` given ROBDDs `S` (over `n` variables) and `R` (over `2n` interleaved variables). -/
def reachBdd {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) : ROBDD n :=
  reachBddAt S R

/-- Unfolding `reachBdd` to `reachBddAt` at level `0`. -/
theorem reachBdd_eq_reachBddAt {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) :
    reachBdd S R = reachBddAt S R := by
  rfl

/-- Inflationarity of `reachBddAt`. -/
theorem stateFinset_subset_reachBddAt {n k : ℕ} (S : ROMDDAt 2 n k)
    (R : ROMDDAt 2 (2 * n) (2 * k)) :
    S.stateFinset ⊆ (reachBddAt S R).stateFinset :=
  ROMDDAt.stateFinset_subset_reachRomddPermAt [(0, 0), (0, 1), (1, 1), (1, 0)] S R

/-- `reachBddLoopStep` is slice-inflationary whenever `recFn` is inflationary. -/
theorem reachBddLoopStep_infl {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (h_rec : ∀ S' R', S'.stateFinset ⊆ (recFn S' R').stateFinset)
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    ROMDDAt.sliceLe cs (reachBddLoopStep recFn R cs) := by
  rw [reachBddLoopStep_eq_schedule]
  exact ROMDDAt.reachRomddScheduleStep_infl recFn h_rec [(0, 0), (0, 1), (1, 1), (1, 0)] R cs

/-- Verbatim unfolding equation for Algorithm 1 (`reachBddAt`), displaying the exact 4 terminal
cases and 4-statement loop (`main.tex:736-738, 816-822`). -/
theorem reachBddAt_eq {n k : ℕ} (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k)) :
    reachBddAt S R =
      if S = ROMDDAt.leaf false then ROMDDAt.leaf false
      else if R = ROMDDAt.leaf false then S
      else if S = ROMDDAt.leaf true then ROMDDAt.leaf true
      else if R = ROMDDAt.leaf true then ROMDDAt.leaf true
      else if hk : k < n then
        ROMDDAt.makeNode hk
          (fixpointLoop (reachBddLoopStep reachBddAt R) ROMDDAt.sliceWeight
            (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
            (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
              (reachBddLoopStep_infl reachBddAt stateFinset_subset_reachBddAt R cs) hne)
            (fun i => S.cofactor i))
      else S := by
  have hstep :
      reachBddLoopStep reachBddAt R =
        ROMDDAt.reachRomddScheduleStep reachBddAt [(0, 0), (0, 1), (1, 1), (1, 0)] R :=
    funext fun cs => reachBddLoopStep_eq_schedule reachBddAt R cs
  rw [reachBddAt, ROMDDAt.reachRomddPermAt_eq]
  split_ifs with h1 h2 h3 h4 hk <;> try rfl
  congr 1
  simp only [hstep]
  rfl

/-- Number of non-trivial top-level loop iterations executed by `reachBddAt` when `k < n` and
neither `S` nor `R` is a terminal leaf. -/
def reachBddLoopSteps {n k : ℕ} (R : ROMDDAt 2 (2 * n) (2 * k))
    (cs : Fin 2 → ROMDDAt 2 n (k + 1)) : ℕ :=
  fixpointLoopSteps (reachBddLoopStep reachBddAt R) ROMDDAt.sliceWeight
    (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
    (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
      (reachBddLoopStep_infl reachBddAt stateFinset_subset_reachBddAt R cs) hne)
    cs

/-- If `reachBddLoopStep` changes `cs` once and then stabilizes, `reachBddLoopSteps = 1`. -/
theorem reachBddLoopSteps_eq_one_of {n k : ℕ} (R : ROMDDAt 2 (2 * n) (2 * k))
    {cs : Fin 2 → ROMDDAt 2 n (k + 1)}
    (hne : reachBddLoopStep reachBddAt R cs ≠ cs)
    (hfix : reachBddLoopStep reachBddAt R (reachBddLoopStep reachBddAt R cs) =
      reachBddLoopStep reachBddAt R cs) :
    reachBddLoopSteps R cs = 1 :=
  fixpointLoopSteps_eq_one_of (reachBddLoopStep reachBddAt R) ROMDDAt.sliceWeight
    (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
    (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
      (reachBddLoopStep_infl reachBddAt stateFinset_subset_reachBddAt R cs) hne)
    hne hfix

/-- When neither `S` nor `R` is a leaf and `k < n`, `reachBddAt S R` equals `makeNode hk` applied
to iterating `reachBddLoopStep` exactly `reachBddLoopSteps` times. -/
theorem reachBddAt_eq_makeNode_iterate {n k : ℕ} (hk : k < n)
    (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k))
    (hS0 : S ≠ ROMDDAt.leaf false) (hR0 : R ≠ ROMDDAt.leaf false)
    (hS1 : S ≠ ROMDDAt.leaf true) (hR1 : R ≠ ROMDDAt.leaf true) :
    reachBddAt S R = ROMDDAt.makeNode hk
      ((reachBddLoopStep reachBddAt R)^[reachBddLoopSteps R (fun i => S.cofactor i)]
        (fun i => S.cofactor i)) := by
  rw [reachBddAt_eq]
  simp only [hS0, hR0, hS1, hR1, hk, ↓reduceIte, ↓reduceDIte]
  congr 1
  exact fixpointLoop_eq_iterate (reachBddLoopStep reachBddAt R) ROMDDAt.sliceWeight
    (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
    (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
      (reachBddLoopStep_infl reachBddAt stateFinset_subset_reachBddAt R cs) hne)
    (fun i => S.cofactor i)

/-- **Corollary 1 (`th:reachbdd-proof`, `main.tex:943-946, 1299-1322`)**: Given two ROBDDs `S`
and `R` with `n` and `2n` variables respectively, `reachBdd S R` (Algorithm 1) computes all
reachable states `S.R*`. -/
theorem reachBdd_correct {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) :
    (reachBdd S R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [reachBdd, reachBddAt, suffixRel_zero] using
    ROMDDAt.stateSet_reachRomddPermAt [(0, 0), (0, 1), (1, 1), (1, 0)]
      (fun i j => by fin_cases i <;> fin_cases j <;> simp) S R

/-- Level-`k` correctness of `reachBddAt`. -/
theorem stateSet_reachBddAt {n k : ℕ} (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k)) :
    (reachBddAt S R).stateSet = reachableStates S.stateSet (suffixRel k R.toRel) :=
  ROMDDAt.stateSet_reachRomddPermAt [(0, 0), (0, 1), (1, 1), (1, 0)]
    (fun i j => by fin_cases i <;> fin_cases j <;> simp) S R

/-- `reachBdd` agrees identically with `reachRomdd` at `m = 2` (by Bryant canonicity). -/
theorem reachBdd_eq_reachRomdd {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) :
    reachBdd S R = ROMDDAt.reachRomdd S R := by
  apply ROMDDAt.eq_of_stateSet_eq
  rw [reachBdd_correct, ROMDDAt.reachRomdd_correct]

/-! #### Algorithm 2: `ReachBddPar` (`alg:reach-rec-par`, `main.tex:742-754`) -/

/-- Parallelized loop body of Algorithm 2 (`ReachBddPar`, `main.tex:742-754`):
Phase 1 (independent recursive calls, parallelizable via Spawn/Sync):
  `s0' := recFn(S[0], R[00])`, `s1' := recFn(S[1], R[11])`
Phase 2 (independent Image/Union calls, parallelizable via Spawn/Sync):
  `s0'' := Union(s0', Image(s1', R[10]))`, `s1'' := Union(s1', Image(s0', R[01]))`. -/
def reachBddParLoopStep {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k))
    (cs : Fin 2 → ROMDDAt 2 n (k + 1)) : Fin 2 → ROMDDAt 2 n (k + 1) :=
  let s0' := recFn (cs 0) (R.relCofactor 0 0)
  let s1' := recFn (cs 1) (R.relCofactor 1 1)
  let t1 := s0'.image (R.relCofactor 0 1)
  let t0 := s1'.image (R.relCofactor 1 0)
  fun i => if i = 0 then s0'.union t0 else s1'.union t1

/-- Slice `0` output of `reachBddParLoopStep`. -/
theorem reachBddParLoopStep_zero {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    reachBddParLoopStep recFn R cs 0 =
      (recFn (cs 0) (R.relCofactor 0 0)).union
        ((recFn (cs 1) (R.relCofactor 1 1)).image (R.relCofactor 1 0)) := by
  simp [reachBddParLoopStep]

/-- Slice `1` output of `reachBddParLoopStep`. -/
theorem reachBddParLoopStep_one {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    reachBddParLoopStep recFn R cs 1 =
      (recFn (cs 1) (R.relCofactor 1 1)).union
        ((recFn (cs 0) (R.relCofactor 0 0)).image (R.relCofactor 0 1)) := by
  simp [reachBddParLoopStep]

/-- `reachBddParLoopStep` is slice-inflationary whenever `recFn` is inflationary. -/
theorem reachBddParLoopStep_infl {n k : ℕ}
    (recFn : ROMDDAt 2 n (k + 1) → ROMDDAt 2 (2 * n) (2 * (k + 1)) → ROMDDAt 2 n (k + 1))
    (h_rec : ∀ S' R', S'.stateFinset ⊆ (recFn S' R').stateFinset)
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1)) :
    ROMDDAt.sliceLe cs (reachBddParLoopStep recFn R cs) := by
  intro i
  fin_cases i
  · simp only [reachBddParLoopStep, Fin.zero_eta, ↓reduceIte]
    exact Finset.Subset.trans (h_rec _ _) (ROMDDAt.stateFinset_subset_union_left _ _)
  · simp only [reachBddParLoopStep, Fin.mk_one, one_ne_zero, ↓reduceIte]
    exact Finset.Subset.trans (h_rec _ _) (ROMDDAt.stateFinset_subset_union_left _ _)

private def reachBddParCore {n : ℕ} :
    (k : ℕ) → (S : ROMDDAt 2 n k) → (R : ROMDDAt 2 (2 * n) (2 * k)) →
      {res : ROMDDAt 2 n k // S.stateFinset ⊆ res.stateFinset}
  | k, S, R =>
    if hS0 : S = ROMDDAt.leaf false then
      ⟨ROMDDAt.leaf false, by rw [hS0]⟩
    else if R = ROMDDAt.leaf false then
      ⟨S, Finset.Subset.rfl⟩
    else if hS1 : S = ROMDDAt.leaf true then
      ⟨ROMDDAt.leaf true, by rw [hS1]⟩
    else if R = ROMDDAt.leaf true then
      ⟨ROMDDAt.leaf true, fun x _ => by simp⟩
    else if hk : k < n then
      let recFn := fun S' R' => (reachBddParCore (k + 1) S' R').val
      let h_rec := fun S' R' => (reachBddParCore (k + 1) S' R').property
      let cs₀ : Fin 2 → ROMDDAt 2 n (k + 1) := fun i => S.cofactor i
      let csFinal :=
        fixpointLoop (reachBddParLoopStep recFn R) ROMDDAt.sliceWeight
          (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
          (fun cs hne =>
            ROMDDAt.sliceWeight_lt_of_sliceLe_ne (reachBddParLoopStep_infl recFn h_rec R cs) hne)
          cs₀
      ⟨ROMDDAt.makeNode hk csFinal, by
        have hle : ROMDDAt.sliceLe cs₀ csFinal :=
          fixpointLoop_le_of_step_infl (reachBddParLoopStep recFn R) ROMDDAt.sliceWeight
            (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
            (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
              (reachBddParLoopStep_infl recFn h_rec R cs) hne)
            ROMDDAt.sliceLe (fun _ _ => Finset.Subset.rfl)
            (fun _ _ _ h1 h2 i => Finset.Subset.trans (h1 i) (h2 i))
            (reachBddParLoopStep_infl recFn h_rec R) cs₀
        have hsub := ROMDDAt.stateSet_makeNode_mono hk hle
        rw [ROMDDAt.makeNode_cofactor hk] at hsub
        intro x hx
        exact (ROMDDAt.mem_stateFinset _ x).mpr ((ROMDDAt.mem_stateSet _ x).mp
          (hsub ((ROMDDAt.mem_stateSet S x).mpr ((ROMDDAt.mem_stateFinset S x).mp hx))))⟩
    else
      ⟨S, Finset.Subset.rfl⟩
termination_by k _ _ => n - k

/-- **Algorithm 2 (`ReachBddPar`) at level `k`** (`alg:reach-rec-par`, `main.tex:742-754`). -/
def reachBddParAt {n k : ℕ} (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k)) :
    ROMDDAt 2 n k :=
  (reachBddParCore k S R).val

/-- **Algorithm 2 (`ReachBddPar`)** (`alg:reach-rec-par`, `main.tex:748-753`): parallelized BDD
reachability operation. -/
def reachBddPar {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) : ROBDD n :=
  reachBddParAt S R

/-- Inflationarity of `reachBddParAt`. -/
theorem stateFinset_subset_reachBddParAt {n k : ℕ} (S : ROMDDAt 2 n k)
    (R : ROMDDAt 2 (2 * n) (2 * k)) :
    S.stateFinset ⊆ (reachBddParAt S R).stateFinset :=
  (reachBddParCore k S R).property

/-- Verbatim unfolding equation for Algorithm 2 (`reachBddParAt`, `main.tex:742-754`). -/
theorem reachBddParAt_eq {n k : ℕ} (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k)) :
    reachBddParAt S R =
      if S = ROMDDAt.leaf false then ROMDDAt.leaf false
      else if R = ROMDDAt.leaf false then S
      else if S = ROMDDAt.leaf true then ROMDDAt.leaf true
      else if R = ROMDDAt.leaf true then ROMDDAt.leaf true
      else if hk : k < n then
        ROMDDAt.makeNode hk
          (fixpointLoop (reachBddParLoopStep reachBddParAt R) ROMDDAt.sliceWeight
            (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
            (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
              (reachBddParLoopStep_infl reachBddParAt stateFinset_subset_reachBddParAt R cs) hne)
            (fun i => S.cofactor i))
      else S := by
  unfold reachBddParAt
  rw [reachBddParCore]
  split_ifs <;> rfl

/-- Number of non-trivial top-level loop iterations executed by `reachBddParAt`. -/
def reachBddParLoopSteps {n k : ℕ} (R : ROMDDAt 2 (2 * n) (2 * k))
    (cs : Fin 2 → ROMDDAt 2 n (k + 1)) : ℕ :=
  fixpointLoopSteps (reachBddParLoopStep reachBddParAt R) ROMDDAt.sliceWeight
    (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
    (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
      (reachBddParLoopStep_infl reachBddParAt stateFinset_subset_reachBddParAt R cs) hne)
    cs

/-- Exact iteration count characterization for `reachBddParLoopSteps`. -/
theorem reachBddParLoopSteps_eq_of_first_fixed {n k : ℕ} (t : ℕ)
    (R : ROMDDAt 2 (2 * n) (2 * k)) (cs : Fin 2 → ROMDDAt 2 n (k + 1))
    (hne : ∀ j < t,
      reachBddParLoopStep reachBddParAt R ((reachBddParLoopStep reachBddParAt R)^[j] cs) ≠
        (reachBddParLoopStep reachBddParAt R)^[j] cs)
    (hfix :
      reachBddParLoopStep reachBddParAt R ((reachBddParLoopStep reachBddParAt R)^[t] cs) =
        (reachBddParLoopStep reachBddParAt R)^[t] cs) :
    reachBddParLoopSteps R cs = t :=
  fixpointLoopSteps_eq_of_first_fixed (reachBddParLoopStep reachBddParAt R) ROMDDAt.sliceWeight
    (2 * Fintype.card (Fin n → Fin 2)) ROMDDAt.sliceWeight_le
    (fun cs hne => ROMDDAt.sliceWeight_lt_of_sliceLe_ne
      (reachBddParLoopStep_infl reachBddParAt stateFinset_subset_reachBddParAt R cs) hne)
    t cs hne hfix

/-- Level-`k` correctness of Algorithm 2 (`reachBddParAt`). -/
theorem stateSet_reachBddParAt {n : ℕ} :
    ∀ {k : ℕ} (S : ROMDDAt 2 n k) (R : ROMDDAt 2 (2 * n) (2 * k)),
      (reachBddParAt S R).stateSet = reachableStates S.stateSet (suffixRel k R.toRel)
  | k, S, R => by
    rw [reachBddParAt_eq]
    split_ifs with hS0 hR0 hS1 hR1 hk
    · subst hS0
      simp only [ROMDDAt.stateSet_leaf_false, reachableStates_empty]
    · subst hR0
      have hbot : suffixRel k (ROMDDAt.leaf false : ROMDDAt 2 (2 * n) (2 * k)).toRel =
          fun _ _ => False := by
        rw [suffixRel_congr (fun x y => ROMDDAt.toRel_leaf_false x y), suffixRel_bot]
      rw [hbot, reachableStates_bot]
    · subst hS1
      simp only [ROMDDAt.stateSet_leaf_true, reachableStates_univ]
    · subst hR1
      have htop : suffixRel k (ROMDDAt.leaf true : ROMDDAt 2 (2 * n) (2 * k)).toRel =
          suffixRel k (fun _ _ => True) :=
        suffixRel_congr (fun x y => ROMDDAt.toRel_leaf_true x y)
      rw [ROMDDAt.stateSet_leaf_true, htop]
      refine (reachableStates_suffixRel_top ?_
        ((ROMDDAt.ne_leaf_false_iff_nonempty S).mp hS0)).symm
      intro x y hxy
      simp only [ROMDDAt.mem_stateSet, S.eval_congr_of_level hxy]
    · have ih : ∀ (S' : ROMDDAt 2 n (k + 1)) (R' : ROMDDAt 2 (2 * n) (2 * (k + 1))),
          (reachBddParAt S' R').stateSet =
            reachableStates S'.stateSet (suffixRel (k + 1) R'.toRel) :=
        fun S' R' => stateSet_reachBddParAt S' R'
      apply fixpointLoop_proj_eq (proj := fun cs => (ROMDDAt.makeNode hk cs).stateSet)
        (target := reachableStates S.stateSet (suffixRel k R.toRel))
      · rw [ROMDDAt.makeNode_cofactor hk]
        exact subset_reachableStates S.stateSet (suffixRel k R.toRel)
      · intro cs
        exact ROMDDAt.stateSet_makeNode_mono hk
          (reachBddParLoopStep_infl reachBddParAt stateFinset_subset_reachBddParAt R cs)
      · intro cs hcs
        set U := reachableStates S.stateSet (suffixRel k R.toRel)
        have hU : relImage U (suffixRel k R.toRel) ⊆ U := relImage_reachableStates_subset _ _
        let cs1 : Fin 2 → ROMDDAt 2 n (k + 1) :=
          Function.update cs 0 (reachBddParAt (cs 0) (R.relCofactor 0 0))
        have hcs1 : (ROMDDAt.makeNode hk cs1).stateSet ⊆ U :=
          ROMDDAt.slice_diag_reach_invariant hk R hU hcs 0 (ih (cs 0) (R.relCofactor 0 0))
        let cs2 : Fin 2 → ROMDDAt 2 n (k + 1) :=
          Function.update cs1 1 (reachBddParAt (cs1 1) (R.relCofactor 1 1))
        have hcs2 : (ROMDDAt.makeNode hk cs2).stateSet ⊆ U :=
          ROMDDAt.slice_diag_reach_invariant hk R hU hcs1 1 (ih (cs1 1) (R.relCofactor 1 1))
        have hcs2_0 : cs2 0 = reachBddParAt (cs 0) (R.relCofactor 0 0) := by
          simp [cs2, cs1]
        have hcs2_1 : cs2 1 = reachBddParAt (cs 1) (R.relCofactor 1 1) := by
          simp [cs2, cs1]
        let cs3 := Function.update cs2 0 ((cs2 0).union ((cs2 1).image (R.relCofactor 1 0)))
        have hcs3 : (ROMDDAt.makeNode hk cs3).stateSet ⊆ U :=
          ROMDDAt.slice_image_block_invariant hk R hU hcs2 1 0
        have hcs4 : (ROMDDAt.makeNode hk
            (Function.update cs2 1 ((cs2 1).union ((cs2 0).image (R.relCofactor 0 1))))).stateSet
            ⊆ U :=
          ROMDDAt.slice_image_block_invariant hk R hU hcs2 0 1
        intro y hy
        rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_makeNode hk] at hy
        generalize hb : y ⟨k, hk⟩ = b
        rw [hb] at hy
        fin_cases b
        · apply hcs3
          rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_makeNode hk, hb]
          simpa only [reachBddParLoopStep, cs3, hcs2_0, hcs2_1, Fin.zero_eta, ↓reduceIte,
            Function.update_self] using hy
        · apply hcs4
          rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_makeNode hk, hb]
          simpa only [reachBddParLoopStep, hcs2_0, hcs2_1, Fin.mk_one, one_ne_zero, ↓reduceIte,
            Function.update_self] using hy
      · intro cs hS hfix
        rw [ROMDDAt.makeNode_cofactor hk] at hS
        apply reachableStates_subset_of_closed hS
        apply ROMDDAt.closed_of_all_blocks_closed hk R
        have hfix0 :
            (reachBddParAt (cs 0) (R.relCofactor 0 0)).union
              ((reachBddParAt (cs 1) (R.relCofactor 1 1)).image (R.relCofactor 1 0)) = cs 0 := by
          have := congrFun hfix 0
          simpa only [reachBddParLoopStep, ↓reduceIte] using this
        have hfix1 :
            (reachBddParAt (cs 1) (R.relCofactor 1 1)).union
              ((reachBddParAt (cs 0) (R.relCofactor 0 0)).image (R.relCofactor 0 1)) = cs 1 := by
          have := congrFun hfix 1
          simpa only [reachBddParLoopStep, one_ne_zero, ↓reduceIte] using this
        have h0_eq : reachBddParAt (cs 0) (R.relCofactor 0 0) = cs 0 := by
          apply ROMDDAt.eq_of_stateFinset_eq
          apply Finset.Subset.antisymm
          · have hsub := ROMDDAt.stateFinset_subset_union_left
              (reachBddParAt (cs 0) (R.relCofactor 0 0))
              ((reachBddParAt (cs 1) (R.relCofactor 1 1)).image (R.relCofactor 1 0))
            rwa [hfix0] at hsub
          · exact stateFinset_subset_reachBddParAt (cs 0) (R.relCofactor 0 0)
        have h1_eq : reachBddParAt (cs 1) (R.relCofactor 1 1) = cs 1 := by
          apply ROMDDAt.eq_of_stateFinset_eq
          apply Finset.Subset.antisymm
          · have hsub := ROMDDAt.stateFinset_subset_union_left
              (reachBddParAt (cs 1) (R.relCofactor 1 1))
              ((reachBddParAt (cs 0) (R.relCofactor 0 0)).image (R.relCofactor 0 1))
            rwa [hfix1] at hsub
          · exact stateFinset_subset_reachBddParAt (cs 1) (R.relCofactor 1 1)
        intro i j
        fin_cases i <;> fin_cases j
        · rw [ROMDDAt.stateSet_image_at]
          have hset : reachableStates (cs 0).stateSet
              (suffixRel (k + 1) (R.relCofactor 0 0).toRel) = (cs 0).stateSet := by
            rw [← ih, h0_eq]
          exact Set.Subset.trans
            (relImage_mono (subset_reachableStates _ _))
            (Set.Subset.trans (relImage_reachableStates_subset _ _) hset.subset)
        · rw [h0_eq, h1_eq] at hfix1
          have hset := congrArg ROMDDAt.stateSet hfix1
          rw [ROMDDAt.stateSet_union] at hset
          exact (Set.union_subset_iff.mp hset.subset).2
        · rw [h0_eq, h1_eq] at hfix0
          have hset := congrArg ROMDDAt.stateSet hfix0
          rw [ROMDDAt.stateSet_union] at hset
          exact (Set.union_subset_iff.mp hset.subset).2
        · rw [ROMDDAt.stateSet_image_at]
          have hset : reachableStates (cs 1).stateSet
              (suffixRel (k + 1) (R.relCofactor 1 1).toRel) = (cs 1).stateSet := by
            rw [← ih, h1_eq]
          exact Set.Subset.trans
            (relImage_mono (subset_reachableStates _ _))
            (Set.Subset.trans (relImage_reachableStates_subset _ _) hset.subset)
    · obtain ⟨bS, rfl⟩ := ROMDDAt.eq_leaf_of_ge (by omega) S
      cases bS
      · exact absurd rfl hS0
      · exact absurd rfl hS1
termination_by k _ _ => n - k

/-- **Correctness of Algorithm 2 (`ReachBddPar`, `alg:reach-rec-par`, `main.tex:742-754`)**:
`reachBddPar S R` computes all reachable states `S.R*`. -/
theorem reachBddPar_correct {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) :
    (reachBddPar S R).stateSet = reachableStates S.stateSet R.toRel := by
  simpa only [reachBddPar, suffixRel_zero] using stateSet_reachBddParAt S R

/-- `ReachBddPar` produces the exact same canonical ROBDD as `ReachBdd`. -/
theorem reachBddPar_eq_reachBdd {n : ℕ} (S : ROBDD n) (R : ROBDD (2 * n)) :
    reachBddPar S R = reachBdd S R := by
  apply ROMDDAt.eq_of_stateSet_eq
  rw [reachBddPar_correct, reachBdd_correct]

end ROBDD

end DecisionDiagram

end Papers.arxiv_2212_03684
