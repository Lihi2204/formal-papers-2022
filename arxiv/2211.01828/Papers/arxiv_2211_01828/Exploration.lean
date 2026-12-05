module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2211_01828.PoissonModel

import Mathlib.Data.Finset.Sort

/-!
# Lukasiewicz Exploration Walk and Component-Excursion Invariants

This module formalizes the deterministic Lukasiewicz exploration of `PoissonERGraph` and its
component-excursion correspondence from Section 1 and Section 2.1 of Nicolas Curien's
*Erdős–Rényi Poissonized* (`arXiv:2211.01828`, lines 213–226 and 251–252):

- Iterated exploration & walk: `explorationState`, `stepDiscovery`, `lukasiewiczWalk`,
  `firstHitBelow`.
- Vertex-tracking embeddings & stack accounting: `traceCoreEmb`, `traceVisitedCore`, `traceEmb`,
  `stackCounts`, `traceEmb_stack_dichotomy`.
- Component-excursion invariants: `no_coreGraph_adj_across_traceVisitedCore`,
  `connectedComponent_subset_or_disjoint_traceVisitedCore`,
  `excursion_visitedCore_sdiff_union_components`, `subexcursion_connected_and_card_le`,
  `argmin_excursion_component_card_ge`, `ncard_connectedComponent_le_explorationState_of_disjoint`,
  `connectedComponent_excursion_or_disjoint`.

## Source correspondence

`PoissonER.tex` (lines 213–226, 251–252).
-/

@[expose] public section

namespace Papers.arxiv_2211_01828

open MeasureTheory SimpleGraph
open scoped Finset

/-! ### 1. Iterated Exploration and Lukasiewicz Walk -/

/-- State of the Lukasiewicz exploration after `k` steps of popping the top stack vertex `0`. -/
noncomputable def explorationState : ℕ → PoissonERGraph → PoissonERGraph
  | 0, g => g
  | k + 1, g => (exploreStep (explorationState k g)).2

@[simp]
theorem explorationState_zero (g : PoissonERGraph) : explorationState 0 g = g := rfl

@[simp]
theorem explorationState_succ (k : ℕ) (g : PoissonERGraph) :
    explorationState (k + 1) g = (exploreStep (explorationState k g)).2 := rfl

/-- Measurability of `explorationState k`. -/
@[fun_prop]
theorem measurable_explorationState (k : ℕ) : Measurable (explorationState k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact (measurable_snd.comp measurable_exploreStep).comp ih

/-- For `k ≥ 1`, `explorationState k g` has no edges between stack vertices; at `k = 0`, this
holds whenever `g` itself has no stack-stack edges. -/
theorem explorationState_no_stack_edges {g : PoissonERGraph}
    (hns : ∀ i j : ℕ, ¬ g.2.Adj (Sum.inl i) (Sum.inl j)) (k i j : ℕ) :
    ¬ (explorationState k g).2.Adj (Sum.inl i) (Sum.inl j) := by
  cases k with
  | zero => exact hns i j
  | succ k => exact exploreStepAt_no_stack_edges 0 (explorationState k g) i j

/-- Number of new core vertices discovered at step `k ≥ 1` of the Lukasiewicz exploration. -/
noncomputable def stepDiscovery (k : ℕ) (g : PoissonERGraph) : ℕ :=
  (exploreStep (explorationState (k - 1) g)).1

@[simp]
theorem stepDiscovery_succ (i : ℕ) (g : PoissonERGraph) :
    stepDiscovery (i + 1) g = (exploreStep (explorationState i g)).1 := rfl

/-- The `(i + 1)`-st discovery count equals the top-stack core degree of `explorationState i g`. -/
theorem stepDiscovery_succ_eq_degree (i : ℕ) (g : PoissonERGraph) :
    stepDiscovery (i + 1) g = stackCoreDegree 0 (explorationState i g) := rfl

/-- Measurability of `stepDiscovery k`. -/
@[fun_prop]
theorem measurable_stepDiscovery (k : ℕ) : Measurable (stepDiscovery k) :=
  (measurable_fst.comp measurable_exploreStep).comp (measurable_explorationState (k - 1))

/-- The Lukasiewicz exploration walk `(S_k)_{k ≥ 0}` of `g`, starting at `S_0 = 0` with
increments `ΔS_{i+1} = stepDiscovery (i + 1) g - 1`. -/
noncomputable def lukasiewiczWalk (g : PoissonERGraph) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, ((stepDiscovery (i + 1) g : ℤ) - 1)

/-- Definitional unfolding of `lukasiewiczWalk`. -/
theorem lukasiewiczWalk_def (g : PoissonERGraph) (k : ℕ) :
    lukasiewiczWalk g k = ∑ i ∈ Finset.range k, ((stepDiscovery (i + 1) g : ℤ) - 1) := rfl

@[simp]
theorem lukasiewiczWalk_zero (g : PoissonERGraph) : lukasiewiczWalk g 0 = 0 := by
  simp [lukasiewiczWalk]

/-- One-step recurrence for `lukasiewiczWalk`. -/
theorem lukasiewiczWalk_succ (g : PoissonERGraph) (k : ℕ) :
    lukasiewiczWalk g (k + 1) = lukasiewiczWalk g k + ((stepDiscovery (k + 1) g : ℤ) - 1) := by
  simp only [lukasiewiczWalk, Finset.sum_range_succ]

/-- Increments of `lukasiewiczWalk` over `[s, t)` as a sum over `Finset.Ico s t`. -/
theorem lukasiewiczWalk_sub (g : PoissonERGraph) {s t : ℕ} (hst : s ≤ t) :
    lukasiewiczWalk g t - lukasiewiczWalk g s =
      ∑ j ∈ Finset.Ico s t, ((stepDiscovery (j + 1) g : ℤ) - 1) := by
  simp only [lukasiewiczWalk]
  have hsum := Finset.sum_range_add_sum_Ico (fun j ↦ ((stepDiscovery (j + 1) g : ℤ) - 1)) hst
  omega

/-- Every single-step increment of `lukasiewiczWalk g` is at least `-1`. -/
theorem neg_one_le_lukasiewiczWalk_sub (g : PoissonERGraph) (k : ℕ) :
    -1 ≤ lukasiewiczWalk g (k + 1) - lukasiewiczWalk g k := by
  rw [lukasiewiczWalk_succ]; omega

/-- Measurability of `fun g ↦ lukasiewiczWalk g k`. -/
@[fun_prop]
theorem measurable_lukasiewiczWalk (k : ℕ) : Measurable (fun g ↦ lukasiewiczWalk g k) := by
  unfold lukasiewiczWalk
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_of_countable (fun n : ℕ ↦ (n : ℤ) - 1)).comp (measurable_stepDiscovery (i + 1))

/-- Earliest time `i ≥ a` at which `S i = m`, defaulting to `a` if unattained. -/
noncomputable def firstHitBelow (S : ℕ → ℤ) (a : ℕ) (m : ℤ) : ℕ := by
  classical
  exact if h : ∃ i ≥ a, S i = m then Nat.find h else a

private lemma exists_eq_of_neg_one_le_step {S : ℕ → ℤ}
    (hstep : ∀ i, -1 ≤ S (i + 1) - S i) {a b : ℕ} (hab : a ≤ b) {m : ℤ}
    (ha : m ≤ S a) (hb : S b ≤ m) : ∃ i, a ≤ i ∧ i ≤ b ∧ S i = m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact ⟨a, le_rfl, le_rfl, le_antisymm (by simpa using hb) ha⟩
  | succ d ih =>
    by_cases hhit : S (a + (d + 1)) = m
    · exact ⟨a + (d + 1), Nat.le_add_right a (d + 1), le_rfl, hhit⟩
    · have hlt : S (a + (d + 1)) < m := lt_of_le_of_ne hb hhit
      have hprev : S (a + d) ≤ m := by
        have hs := hstep (a + d); rw [show a + d + 1 = a + (d + 1) by ring] at hs; omega
      obtain ⟨i, hai, hid, hi⟩ := ih hprev
      exact ⟨i, hai, hid.trans (Nat.le_succ _), hi⟩

/-- `firstHitBelow S a m` is always at least `a`. -/
theorem firstHitBelow_ge (S : ℕ → ℤ) (a : ℕ) (m : ℤ) : a ≤ firstHitBelow S a m := by
  classical
  dsimp only [firstHitBelow]; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- `firstHitBelow S a m` is at most any `i ≥ a` attaining `S i = m`. -/
theorem firstHitBelow_le {S : ℕ → ℤ} {a i : ℕ} {m : ℤ} (hai : a ≤ i) (hi : S i = m) :
    firstHitBelow S a m ≤ i := by
  classical
  have h : ∃ j ≥ a, S j = m := ⟨i, hai, hi⟩
  simp only [firstHitBelow, h, ↓reduceDIte]; exact Nat.find_min' h ⟨hai, hi⟩

/-- When `m` is attained at some time `i ≥ a`, `S (firstHitBelow S a m) = m`. -/
theorem firstHitBelow_eq {S : ℕ → ℤ} {a : ℕ} {m : ℤ} (h : ∃ i ≥ a, S i = m) :
    S (firstHitBelow S a m) = m := by
  classical
  simp only [firstHitBelow, h, ↓reduceDIte]; exact (Nat.find_spec h).2

/-- When `m` is never attained at or after `a`, `firstHitBelow S a m = a`. -/
theorem firstHitBelow_of_not_exists {S : ℕ → ℤ} {a : ℕ} {m : ℤ} (h : ¬ ∃ i ≥ a, S i = m) :
    firstHitBelow S a m = a := by
  classical
  simp only [firstHitBelow, h, ↓reduceDIte]

/-- For a skip-free downward walk starting at `m ≤ S a`, the walk stays strictly above `m` on
`[a, firstHitBelow S a m)`. -/
theorem firstHitBelow_lt {S : ℕ → ℤ} (hstep : ∀ i, -1 ≤ S (i + 1) - S i)
    {a : ℕ} {m : ℤ} (h : ∃ i ≥ a, S i = m) (ha : m ≤ S a)
    {j : ℕ} (haj : a ≤ j) (hj : j < firstHitBelow S a m) : m < S j := by
  classical
  have hmin : ∀ k < firstHitBelow S a m, ¬ (k ≥ a ∧ S k = m) := fun k hk ↦ by
    simp only [firstHitBelow, h, ↓reduceDIte] at hk; exact Nat.find_min h hk
  have hne : S j ≠ m := fun hjm ↦ hmin j hj ⟨haj, hjm⟩
  by_contra! hle
  obtain ⟨i, hai, hij, him⟩ := exists_eq_of_neg_one_le_step hstep haj ha hle
  exact hmin i (lt_of_le_of_lt hij hj) ⟨hai, him⟩

/-! ### 2. Vertex-Tracking Embeddings and Stack Accounting -/

/-- Deterministic embedding of the remaining core vertices after `k` exploration steps into the
initial core `Fin g.1`. -/
noncomputable def traceCoreEmb :
    (k : ℕ) → (g : PoissonERGraph) → Fin (explorationState k g).1 ↪ Fin g.1
  | 0, g => Function.Embedding.refl (Fin g.1)
  | k + 1, g =>
    (exploreCoreStepEmb (explorationState k g).1
      (stackCoreNeighbors 0 (explorationState k g))).trans (traceCoreEmb k g)

/-- Step-by-step evaluation of `traceCoreEmb`. -/
theorem traceCoreEmb_succ (k : ℕ) (g : PoissonERGraph) (j : Fin (explorationState (k + 1) g).1) :
    traceCoreEmb (k + 1) g j = traceCoreEmb k g
      (exploreCoreStepEmb (explorationState k g).1
        (stackCoreNeighbors 0 (explorationState k g)) j) := rfl

/-- The finite set of initial core vertices discovered during the first `k` exploration steps. -/
noncomputable def traceVisitedCore (k : ℕ) (g : PoissonERGraph) : Finset (Fin g.1) :=
  (Finset.univ.map (traceCoreEmb k g))ᶜ

@[simp]
theorem traceVisitedCore_zero (g : PoissonERGraph) : traceVisitedCore 0 g = ∅ := by
  ext x; simp only [traceVisitedCore, Finset.mem_compl, Finset.notMem_empty, iff_false, not_not]
  exact Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩

/-- One-step update of the visited core vertex set `traceVisitedCore`. -/
theorem traceVisitedCore_succ (k : ℕ) (g : PoissonERGraph) :
    traceVisitedCore (k + 1) g =
      traceVisitedCore k g ∪
        (stackCoreNeighbors 0 (explorationState k g)).map (traceCoreEmb k g) := by
  ext x
  simp only [traceVisitedCore, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and,
    not_exists, Finset.mem_union]
  constructor
  · intro hx
    by_cases hmem : ∃ y, traceCoreEmb k g y = x
    · obtain ⟨y, rfl⟩ := hmem; right; refine ⟨y, ?_, rfl⟩
      by_contra hy
      have hyc : y ∈ Set.range (exploreCoreStepEmb (explorationState k g).1
          (stackCoreNeighbors 0 (explorationState k g))) := by
        rw [range_exploreCoreStepEmb]; exact Finset.mem_coe.mpr (Finset.mem_compl.mpr hy)
      obtain ⟨z, hz⟩ := hyc
      exact hx z (show traceCoreEmb k g (exploreCoreStepEmb _ _ z) = _ by rw [hz])
    · exact Or.inl fun y hy ↦ hmem ⟨y, hy⟩
  · rintro (hx | ⟨y, hy, rfl⟩) z hz
    · rw [traceCoreEmb_succ] at hz; exact hx _ hz
    · rw [traceCoreEmb_succ] at hz
      exact exploreCoreStepEmb_notMem _ _ z (((traceCoreEmb k g).injective hz.symm) ▸ hy)

/-- Newly discovered core vertices at step `k + 1` are disjoint from `traceVisitedCore k g`. -/
theorem disjoint_traceVisitedCore_succ (k : ℕ) (g : PoissonERGraph) :
    Disjoint (traceVisitedCore k g)
      ((stackCoreNeighbors 0 (explorationState k g)).map (traceCoreEmb k g)) := by
  rw [Finset.disjoint_left]; intro x hx hx'
  rw [traceVisitedCore, Finset.mem_compl, Finset.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'; exact hx ⟨y, Finset.mem_univ y, rfl⟩

/-- `traceVisitedCore k g` is monotone in `k`. -/
theorem traceVisitedCore_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (g : PoissonERGraph) :
    traceVisitedCore k₁ g ⊆ traceVisitedCore k₂ g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction d with
  | zero => exact subset_rfl
  | succ d ih =>
    exact ih.trans (by rw [← add_assoc, traceVisitedCore_succ]; exact Finset.subset_union_left)

/-- One-step cardinality recurrence for `traceVisitedCore`. -/
theorem card_traceVisitedCore_succ (k : ℕ) (g : PoissonERGraph) :
    (traceVisitedCore (k + 1) g).card =
      (traceVisitedCore k g).card + stepDiscovery (k + 1) g := by
  rw [traceVisitedCore_succ, Finset.card_union_of_disjoint (disjoint_traceVisitedCore_succ k g),
    Finset.card_map]; rfl

/-- Conservation of core vertices: visited plus remaining core equals initial core size `g.1`. -/
theorem card_traceVisitedCore_add (k : ℕ) (g : PoissonERGraph) :
    (traceVisitedCore k g).card + (explorationState k g).1 = g.1 := by
  have hle : (explorationState k g).1 ≤ g.1 := by
    simpa using Fintype.card_le_of_embedding (traceCoreEmb k g)
  rw [traceVisitedCore, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]; omega

/-- Exact identity relating the Lukasiewicz walk to visited core vertices: `S_k = |V_k| - k`. -/
theorem lukasiewiczWalk_eq_card_visited_sub (k : ℕ) (g : PoissonERGraph) :
    lukasiewiczWalk g k = ((traceVisitedCore k g).card : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [lukasiewiczWalk_succ, ih, card_traceVisitedCore_succ]; push_cast; ring

/-- Upper bound `S_k ≤ g.1 - k` from the finite initial core size `g.1`. -/
theorem lukasiewiczWalk_le_sub (k : ℕ) (g : PoissonERGraph) :
    lukasiewiczWalk g k ≤ (g.1 : ℤ) - (k : ℤ) := by
  rw [lukasiewiczWalk_eq_card_visited_sub]; have := card_traceVisitedCore_add k g; omega

/-- Every level `m ≤ lukasiewiczWalk g a` is attained at some finite time `i ≥ a`. -/
theorem exists_lukasiewiczWalk_eq (g : PoissonERGraph) {a : ℕ} {m : ℤ}
    (hm : m ≤ lukasiewiczWalk g a) : ∃ i ≥ a, lukasiewiczWalk g i = m := by
  let b : ℕ := a + g.1 + (-m).toNat + 1
  have hb : lukasiewiczWalk g b ≤ m := by
    have := lukasiewiczWalk_le_sub b g; have := Int.self_le_toNat (-m)
    have : (b : ℤ) = (a : ℤ) + (g.1 : ℤ) + ((-m).toNat : ℤ) + 1 := by
      dsimp only [b]; push_cast; ring
    omega
  obtain ⟨i, hai, _, hi⟩ :=
    exists_eq_of_neg_one_le_step (neg_one_le_lukasiewiczWalk_sub g) (by omega) hm hb
  exact ⟨i, hai, hi⟩

/-- Full vertex embedding of the `k`-th exploration state into `ℕ ⊕ Fin g.1`. -/
noncomputable def traceEmb :
    (k : ℕ) → (g : PoissonERGraph) → ℕ ⊕ Fin (explorationState k g).1 ↪ ℕ ⊕ Fin g.1
  | 0, g => Function.Embedding.refl (ℕ ⊕ Fin g.1)
  | k + 1, g =>
    (exploreEmbOfFinset 0 (explorationState k g).1
      (stackCoreNeighbors 0 (explorationState k g))).trans (traceEmb k g)

/-- Step-by-step evaluation of `traceEmb`. -/
theorem traceEmb_succ (k : ℕ) (g : PoissonERGraph) (u : ℕ ⊕ Fin (explorationState (k + 1) g).1) :
    traceEmb (k + 1) g u = traceEmb k g
      (exploreEmbOfFinset 0 (explorationState k g).1
        (stackCoreNeighbors 0 (explorationState k g)) u) := rfl

/-- On remaining core vertices, `traceEmb k g` agrees with `traceCoreEmb k g`. -/
theorem traceEmb_inr (k : ℕ) (g : PoissonERGraph) (j : Fin (explorationState k g).1) :
    traceEmb k g (Sum.inr j) = Sum.inr (traceCoreEmb k g j) := by
  induction k with | zero => rfl | succ _ ih => exact ih _

private lemma traceEmb_succ_inl_of_lt {k : ℕ} {g : PoissonERGraph} {t : ℕ}
    (ht : t < (stackCoreNeighbors 0 (explorationState k g)).card) :
    traceEmb (k + 1) g (Sum.inl t) =
      Sum.inr (traceCoreEmb k g
        ((stackCoreNeighbors 0 (explorationState k g)).orderEmbOfFin rfl ⟨t, ht⟩)) := by
  change traceEmb k g (exploreEmbOfFinset 0 (explorationState k g).1
    (stackCoreNeighbors 0 (explorationState k g)) (Sum.inl t)) = _
  rw [exploreEmbOfFinset_inl_of_lt ht, traceEmb_inr]

private lemma traceEmb_succ_inl_of_ge {k : ℕ} {g : PoissonERGraph} {t : ℕ}
    (ht : (stackCoreNeighbors 0 (explorationState k g)).card ≤ t) :
    traceEmb (k + 1) g (Sum.inl t) =
      traceEmb k g (Sum.inl (t - (stackCoreNeighbors 0 (explorationState k g)).card + 1)) := by
  change traceEmb k g (exploreEmbOfFinset 0 (explorationState k g).1
    (stackCoreNeighbors 0 (explorationState k g)) (Sum.inl t)) = _
  rw [exploreEmbOfFinset_zero_inl_of_ge ht]

/-- `traceEmb k g` preserves and reflects adjacency on all non-stack-stack pairs. -/
theorem traceEmb_adj_iff (g : PoissonERGraph) (k : ℕ)
    {u v : ℕ ⊕ Fin (explorationState k g).1} (huv : ¬ (u.isLeft ∧ v.isLeft)) :
    (explorationState k g).2.Adj u v ↔ g.2.Adj (traceEmb k g u) (traceEmb k g v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hadj : (explorationState (k + 1) g).2.Adj u v ↔
        (explorationState k g).2.Adj
          (exploreEmbOfFinset 0 (explorationState k g).1
            (stackCoreNeighbors 0 (explorationState k g)) u)
          (exploreEmbOfFinset 0 (explorationState k g).1
            (stackCoreNeighbors 0 (explorationState k g)) v) ∧
          ¬ (u.isLeft ∧ v.isLeft) := Iff.rfl
    rw [hadj, traceEmb_succ, traceEmb_succ]
    simp only [huv, not_false_eq_true, and_true]
    exact ih fun h ↦ huv ⟨exploreEmbOfFinset_isLeft_imp h.1, exploreEmbOfFinset_isLeft_imp h.2⟩

/-- Pair `(r, q)` at step `k`: `r` counts how many initial stack vertices have been popped so far,
and `q` counts how many discovered core vertices currently sit at the top of the stack. -/
noncomputable def stackCounts : ℕ → PoissonERGraph → ℕ × ℕ
  | 0, _ => (0, 0)
  | k + 1, g =>
    let p := stackCounts k g
    if p.2 = 0 then (p.1 + 1, stepDiscovery (k + 1) g)
    else (p.1, p.2 - 1 + stepDiscovery (k + 1) g)

private lemma stackCounts_succ_of_eq_zero {k : ℕ} {g : PoissonERGraph}
    (hq : (stackCounts k g).2 = 0) :
    stackCounts (k + 1) g = ((stackCounts k g).1 + 1, stepDiscovery (k + 1) g) := by
  dsimp only [stackCounts]; simp only [hq, ↓reduceIte]

private lemma stackCounts_succ_of_ne_zero {k : ℕ} {g : PoissonERGraph}
    (hq : (stackCounts k g).2 ≠ 0) :
    stackCounts (k + 1) g =
      ((stackCounts k g).1, (stackCounts k g).2 - 1 + stepDiscovery (k + 1) g) := by
  dsimp only [stackCounts]; simp only [hq, ↓reduceIte]

/-- Balance identity `q_k - r_k = S_k` between `stackCounts` and `lukasiewiczWalk`. -/
theorem stackCounts_sub_eq (k : ℕ) (g : PoissonERGraph) :
    ((stackCounts k g).2 : ℤ) - ((stackCounts k g).1 : ℤ) = lukasiewiczWalk g k := by
  induction k with
  | zero => simp [stackCounts]
  | succ k ih =>
    rw [lukasiewiczWalk_succ]; dsimp only [stackCounts]
    split_ifs with hq
    · rw [hq] at ih; push_cast at ih ⊢; omega
    · have hq1 : 1 ≤ (stackCounts k g).2 := Nat.pos_of_ne_zero hq
      push_cast [hq1]; omega

private lemma stackCounts_fst_strict_of_pos {k : ℕ} (hk : 1 ≤ k) (g : PoissonERGraph) :
    1 ≤ (stackCounts k g).1 ∧ ∀ j < k, 1 - ((stackCounts k g).1 : ℤ) ≤ lukasiewiczWalk g j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · refine ⟨by simp [stackCounts], fun j hj ↦ ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hj); simp [stackCounts]
    · obtain ⟨hr, hprev⟩ := ih hkpos
      by_cases hq : (stackCounts k g).2 = 0
      · rw [stackCounts_succ_of_eq_zero hq]
        refine ⟨by omega, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hj_eq
        · have := hprev j hjk; omega
        · subst hj_eq; have := stackCounts_sub_eq j g; rw [hq] at this; push_cast at this ⊢; omega
      · rw [stackCounts_succ_of_ne_zero hq]
        refine ⟨hr, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hj_eq
        · exact hprev j hjk
        · subst hj_eq; have := stackCounts_sub_eq j g; omega

/-- The active core queue `(stackCounts k g).2` is empty if and only if `k` is a strict
running-minimum record of `lukasiewiczWalk g`. -/
theorem stackCounts_snd_eq_zero_iff (k : ℕ) (g : PoissonERGraph) :
    (stackCounts k g).2 = 0 ↔ ∀ j < k, lukasiewiczWalk g k < lukasiewiczWalk g j := by
  cases k with
  | zero => simp [stackCounts]
  | succ k =>
    have hprev := (stackCounts_fst_strict_of_pos (k := k + 1) (by omega) g).2
    have hsub := stackCounts_sub_eq (k + 1) g
    constructor
    · intro hq j hj; have := hprev j hj; omega
    · intro hmin
      have hex : ∃ j < k + 1, lukasiewiczWalk g j ≤ 1 - ((stackCounts (k + 1) g).1 : ℤ) := by
        clear hprev hsub hmin
        induction k with
        | zero => exact ⟨0, Nat.zero_lt_one, by simp [stackCounts]⟩
        | succ k ih =>
          by_cases hq : (stackCounts (k + 1) g).2 = 0
          · refine ⟨k + 1, Nat.lt_succ_self _, ?_⟩
            have h1 := stackCounts_sub_eq (k + 1) g; rw [hq] at h1
            have hr' : (stackCounts (k + 1 + 1) g).1 = (stackCounts (k + 1) g).1 + 1 := by
              rw [stackCounts_succ_of_eq_zero hq]
            omega
          · obtain ⟨j, hj, hjl⟩ := ih
            refine ⟨j, hj.trans (Nat.lt_succ_self _), ?_⟩
            have hr' : (stackCounts (k + 1 + 1) g).1 = (stackCounts (k + 1) g).1 := by
              rw [stackCounts_succ_of_ne_zero hq]
            omega
      obtain ⟨j, hj, hjl⟩ := hex; have hlt := hmin j hj; omega

/-- Stack-position dichotomy at step `k`: positions `t < q_k` hold visited core vertices, while
positions `t ≥ q_k` hold untouched initial stack vertices `r_k + (t - q_k)`. -/
theorem traceEmb_stack_dichotomy (k : ℕ) (g : PoissonERGraph) (t : ℕ) :
    (t < (stackCounts k g).2 →
        ∃ c ∈ traceVisitedCore k g, traceEmb k g (Sum.inl t) = Sum.inr c) ∧
      ((stackCounts k g).2 ≤ t →
        traceEmb k g (Sum.inl t) = Sum.inl ((stackCounts k g).1 + (t - (stackCounts k g).2))) := by
  induction k generalizing t with
  | zero => exact ⟨fun ht ↦ by simp [stackCounts] at ht,
      fun _ ↦ by simp only [stackCounts, Nat.sub_zero, zero_add]; rfl⟩
  | succ k ih =>
    let K := (stackCoreNeighbors 0 (explorationState k g)).card
    have hK : stepDiscovery (k + 1) g = K := rfl
    by_cases hq : (stackCounts k g).2 = 0
    · rw [stackCounts_succ_of_eq_zero hq]
      constructor
      · intro ht
        have htK : t < K := by dsimp only at ht; omega
        rw [traceEmb_succ_inl_of_lt htK]
        refine ⟨traceCoreEmb k g ((stackCoreNeighbors 0 (explorationState k g)).orderEmbOfFin rfl
          ⟨t, htK⟩), ?_, rfl⟩
        rw [traceVisitedCore_succ]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨_, (stackCoreNeighbors 0 (explorationState k g)).orderEmbOfFin_mem rfl ⟨t, htK⟩, rfl⟩)
      · intro ht
        have htk : K ≤ t := by dsimp only at ht; omega
        rw [traceEmb_succ_inl_of_ge htk]
        have hih := (ih (t - K + 1)).2 (by omega)
        rw [hq, Nat.sub_zero] at hih; rw [hih]; dsimp only; congr 1; omega
    · rw [stackCounts_succ_of_ne_zero hq]
      constructor
      · intro ht
        by_cases htk : t < K
        · rw [traceEmb_succ_inl_of_lt htk]
          refine ⟨traceCoreEmb k g ((stackCoreNeighbors 0 (explorationState k g)).orderEmbOfFin rfl
            ⟨t, htk⟩), ?_, rfl⟩
          rw [traceVisitedCore_succ]
          exact Finset.mem_union_right _ (Finset.mem_map.mpr
            ⟨_, (stackCoreNeighbors 0 (explorationState k g)).orderEmbOfFin_mem rfl ⟨t, htk⟩, rfl⟩)
        · rw [traceEmb_succ_inl_of_ge (Nat.le_of_not_lt htk)]
          obtain ⟨c, hc, hce⟩ := (ih (t - K + 1)).1 (by dsimp only at ht; omega)
          exact ⟨c, traceVisitedCore_mono (Nat.le_succ k) g hc, hce⟩
      · intro ht
        have htk : K ≤ t := by dsimp only at ht; omega
        rw [traceEmb_succ_inl_of_ge htk]
        have hih := (ih (t - K + 1)).2 (by dsimp only at ht; omega)
        rw [hih]; dsimp only; congr 1; omega

private lemma traceVisitedCore_popped_or_stack (k : ℕ) (g : PoissonERGraph) :
    ∀ u ∈ traceVisitedCore k g,
      (∃ s < k, traceEmb s g (Sum.inl 0) = Sum.inr u) ∨
        ∃ t < (stackCounts k g).2, traceEmb k g (Sum.inl t) = Sum.inr u := by
  induction k with
  | zero => intro u hu; simp at hu
  | succ k ih =>
    intro u hu; rw [traceVisitedCore_succ] at hu
    rcases Finset.mem_union.mp hu with huk | hnew
    · rcases ih u huk with ⟨s, hs, hsu⟩ | ⟨t, ht, htu⟩
      · exact Or.inl ⟨s, hs.trans (Nat.lt_succ_self k), hsu⟩
      · cases t with
        | zero => exact Or.inl ⟨k, Nat.lt_succ_self k, htu⟩
        | succ t =>
          right; have hq : (stackCounts k g).2 ≠ 0 := by omega
          let K := (stackCoreNeighbors 0 (explorationState k g)).card
          have hK : stepDiscovery (k + 1) g = K := rfl
          refine ⟨K + t, by rw [stackCounts_succ_of_ne_zero hq]; dsimp only; omega, ?_⟩
          rw [traceEmb_succ_inl_of_ge (Nat.le_add_right K t), Nat.add_sub_cancel_left]; exact htu
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hnew
      let S := stackCoreNeighbors 0 (explorationState k g)
      have hK : stepDiscovery (k + 1) g = S.card := rfl
      let t := ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩ : ℕ)
      have ht : t < S.card := ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩).2
      right; refine ⟨t, ?_, ?_⟩
      · by_cases hq : (stackCounts k g).2 = 0
        · rw [stackCounts_succ_of_eq_zero hq]; dsimp only; omega
        · rw [stackCounts_succ_of_ne_zero hq]; dsimp only; omega
      · rw [traceEmb_succ_inl_of_lt ht]
        congr 2
        have hcoe : S.orderEmbOfFin rfl ⟨t, ht⟩ =
            ((S.orderIsoOfFin rfl ⟨t, ht⟩ : S) : Fin (explorationState k g).1) := rfl
        rw [hcoe]; simp [t]

/-! ### 3. Component-Excursion Invariants -/

/-- **Excursion Component Invariant 1**: At any strict running-minimum record `k`
(`∀ j < k, lukasiewiczWalk g k < lukasiewiczWalk g j`), no edge of `coreGraph g` crosses between
`traceVisitedCore k g` and its complement. -/
theorem no_coreGraph_adj_across_traceVisitedCore {g : PoissonERGraph} {k : ℕ}
    (hk : ∀ j < k, lukasiewiczWalk g k < lukasiewiczWalk g j)
    {u v : Fin g.1} (hu : u ∈ traceVisitedCore k g) (hv : v ∉ traceVisitedCore k g) :
    ¬ (coreGraph g).Adj u v := by
  have hq : (stackCounts k g).2 = 0 := (stackCounts_snd_eq_zero_iff k g).mpr hk
  rcases traceVisitedCore_popped_or_stack k g u hu with ⟨s, hs, hsu⟩ | ⟨_, ht, _⟩
  · have hvs1 : v ∉ traceVisitedCore (s + 1) g := fun h ↦ hv (traceVisitedCore_mono hs g h)
    have hvs : v ∉ traceVisitedCore s g := fun h ↦ hvs1 (traceVisitedCore_mono (Nat.le_succ s) g h)
    have hvnew : v ∉ (stackCoreNeighbors 0 (explorationState s g)).map (traceCoreEmb s g) :=
      fun h ↦ hvs1 (by rw [traceVisitedCore_succ]; exact Finset.mem_union_right _ h)
    have hvmem : v ∈ Finset.univ.map (traceCoreEmb s g) := by simpa [traceVisitedCore] using hvs
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvmem
    have hj : j ∉ stackCoreNeighbors 0 (explorationState s g) :=
      fun h ↦ hvnew (Finset.mem_map.mpr ⟨j, h, rfl⟩)
    intro hadj
    rw [coreGraph_adj, ← traceEmb_inr, ← hsu, ← traceEmb_adj_iff g s (by simp)] at hadj
    exact hj (mem_stackCoreNeighbors.mpr hadj)
  · omega

/-- At any strict running-minimum record `k`, every connected component of `coreGraph g` is either
contained in or disjoint from `traceVisitedCore k g`. -/
theorem connectedComponent_subset_or_disjoint_traceVisitedCore {g : PoissonERGraph} {k : ℕ}
    (hk : ∀ j < k, lukasiewiczWalk g k < lukasiewiczWalk g j)
    (C : (coreGraph g).ConnectedComponent) :
    C.supp ⊆ (traceVisitedCore k g : Set (Fin g.1)) ∨
      Disjoint C.supp (traceVisitedCore k g : Set (Fin g.1)) := by
  by_cases hdisj : Disjoint C.supp (traceVisitedCore k g : Set (Fin g.1))
  · exact Or.inr hdisj
  · left
    obtain ⟨u, huC, huV⟩ := Set.not_disjoint_iff.mp hdisj
    intro v hvC
    obtain ⟨w⟩ : (coreGraph g).Reachable u v := ConnectedComponent.exact
      (((ConnectedComponent.mem_supp_iff C u).mp huC).trans
        ((ConnectedComponent.mem_supp_iff C v).mp hvC).symm)
    clear huC hvC
    induction w with
    | nil => exact huV
    | @cons a b c hadj _ ih =>
      exact by_contra fun hnc ↦ no_coreGraph_adj_across_traceVisitedCore hk huV (hnc ∘ ih) hadj

/-- Basic endpoint properties of an excursion `[I, J]` starting at a strict running-minimum record
`I` and ending at `J = firstHitBelow (lukasiewiczWalk g) I (S_I - 1)`: `I < J`, `S_J = S_I - 1`,
and `J` is itself a strict running-minimum record. -/
theorem excursion_end_props (g : PoissonERGraph) {I : ℕ}
    (hI : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j) :
    let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
    I < J ∧ lukasiewiczWalk g J = lukasiewiczWalk g I - 1 ∧
      ∀ j < J, lukasiewiczWalk g J < lukasiewiczWalk g j := by
  intro J
  have hex : ∃ i ≥ I, lukasiewiczWalk g i = lukasiewiczWalk g I - 1 :=
    exists_lukasiewiczWalk_eq g (by omega)
  have heq : lukasiewiczWalk g J = lukasiewiczWalk g I - 1 := firstHitBelow_eq hex
  refine ⟨lt_of_le_of_ne (firstHitBelow_ge _ _ _) fun h ↦ by rw [← h] at heq; omega, heq,
    fun j hj ↦ ?_⟩
  rcases lt_or_ge j I with hjI | hIj
  · have := hI j hjI; omega
  · have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex (by omega) hIj hj; omega

/-- **Excursion Component Invariant 2**: For any excursion `[I, J]` starting at a strict
running-minimum record `I` and ending at `J = firstHitBelow (lukasiewiczWalk g) I (S_I - 1)`,
the newly discovered core vertices `traceVisitedCore J g \ traceVisitedCore I g` form a union of
connected components of `coreGraph g` of total cardinality `J - I - 1`. -/
theorem excursion_visitedCore_sdiff_union_components (g : PoissonERGraph) {I : ℕ}
    (hI : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j) :
    let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
    I < J ∧
      (traceVisitedCore J g \ traceVisitedCore I g).card = J - I - 1 ∧
      ∀ C : (coreGraph g).ConnectedComponent,
        C.supp ⊆
            ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) ∨
          Disjoint C.supp
            ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) := by
  intro J
  obtain ⟨hIJ, hJeq, hJmin⟩ := excursion_end_props g hI
  refine ⟨hIJ, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (traceVisitedCore_mono hIJ.le g)]
    have := lukasiewiczWalk_eq_card_visited_sub I g
    have hSJ := lukasiewiczWalk_eq_card_visited_sub J g; dsimp only [J] at hSJ ⊢; omega
  · intro C
    rcases connectedComponent_subset_or_disjoint_traceVisitedCore hJmin C with hJsub | hJdisj
    · rcases connectedComponent_subset_or_disjoint_traceVisitedCore hI C with hIsub | hIdisj
      · right; rw [Finset.coe_sdiff, Set.disjoint_left]; exact fun x hxC hx ↦ hx.2 (hIsub hxC)
      · left; rw [Finset.coe_sdiff]; exact Set.subset_sdiff.mpr ⟨hJsub, hIdisj⟩
    · right; rw [Finset.coe_sdiff]; exact hJdisj.mono_right Set.sdiff_subset

/-- Along an excursion `[I + 1, J]`, `stackCounts` keeps `r_k = r_I + 1` and
`q_k = S_k - S_I + 1`. -/
theorem stackCounts_on_excursion (g : PoissonERGraph) {I : ℕ}
    (hI : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j) :
    let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
    ∀ k, I + 1 ≤ k → k ≤ J →
      (stackCounts k g).1 = (stackCounts I g).1 + 1 ∧
        ((stackCounts k g).2 : ℤ) = lukasiewiczWalk g k - lukasiewiczWalk g I + 1 := by
  intro J k hk1 hkJ
  have hex : ∃ i ≥ I, lukasiewiczWalk g i = lukasiewiczWalk g I - 1 :=
    exists_lukasiewiczWalk_eq g (by omega)
  have hqI : (stackCounts I g).2 = 0 := (stackCounts_snd_eq_zero_iff I g).mpr hI
  have hSI : lukasiewiczWalk g I = -((stackCounts I g).1 : ℤ) := by
    have := stackCounts_sub_eq I g; rw [hqI] at this; omega
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk1 with heq | hk_gt
    · obtain rfl : k = I := by omega
      refine ⟨by rw [stackCounts_succ_of_eq_zero hqI], ?_⟩
      have := stackCounts_sub_eq (k + 1) g; rw [stackCounts_succ_of_eq_zero hqI] at this ⊢; omega
    · have hk_lt_J : k < J := hkJ
      obtain ⟨hrk, hqk⟩ := ih (by omega) hk_lt_J.le
      have hSk : lukasiewiczWalk g I ≤ lukasiewiczWalk g k := by
        by_contra! hlt
        have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex
          (by omega) (by omega) hk_lt_J; omega
      have hqk_pos : (stackCounts k g).2 ≠ 0 := by omega
      have hr : (stackCounts (k + 1) g).1 = (stackCounts k g).1 := by
        rw [stackCounts_succ_of_ne_zero hqk_pos]
      refine ⟨hr.trans hrk, ?_⟩; have := stackCounts_sub_eq (k + 1) g; omega

private lemma induce_reachable_mono {V : Type*} {G : SimpleGraph V} {s t : Set V} (hst : s ⊆ t)
    {a b : s} (h : (G.induce s).Reachable a b) :
    (G.induce t).Reachable ⟨a.1, hst a.2⟩ ⟨b.1, hst b.2⟩ := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hadj _ ih =>
    exact (show (G.induce t).Adj ⟨x.1, hst x.2⟩ ⟨y.1, hst y.2⟩ from hadj).reachable.trans ih

private lemma reachable_of_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b : s} (h : (G.induce s).Reachable a b) : G.Reachable a.1 b.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hadj _ ih => exact (SimpleGraph.induce_adj.mp hadj).reachable.trans ih

/-- **Excursion Component Invariant 3**: When an excursion `[I, J]` is nontrivial (`I + 1 < J`),
partitioning `[I + 1, J]` at `t_r = firstHitBelow S (I + 1) (S_{I+1} - r)` (`0 ≤ r ≤ d`) yields
for each `r < d` a connected nonempty core subset of size `t_{r+1} - t_r` contained in a single
connected component `C` of `coreGraph g` with `t_{r+1} - t_r ≤ C.supp.ncard ≤ J - I - 1`. -/
theorem subexcursion_connected_and_card_le (g : PoissonERGraph) {I : ℕ}
    (hI : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j)
    (hJ : I + 1 < firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1))
    {r : ℕ} (hr : r < stepDiscovery (I + 1) g) :
    let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
    let t := fun m : ℕ ↦
      firstHitBelow (lukasiewiczWalk g) (I + 1) (lukasiewiczWalk g (I + 1) - (m : ℤ))
    t r < t (r + 1) ∧ I + 1 ≤ t r ∧ t (r + 1) ≤ J ∧
      ∃ B : Finset (Fin g.1), B.Nonempty ∧ B.card = t (r + 1) - t r ∧
        ((coreGraph g).induce (B : Set (Fin g.1))).Connected ∧
        ∃ C : (coreGraph g).ConnectedComponent,
          (B : Set (Fin g.1)) ⊆ C.supp ∧
          C.supp ⊆
            ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) ∧
          t (r + 1) - t r ≤ C.supp.ncard ∧ C.supp.ncard ≤ J - I - 1 := by
  intro J t
  let d := stepDiscovery (I + 1) g
  have hSI1 : lukasiewiczWalk g (I + 1) = lukasiewiczWalk g I + (d : ℤ) - 1 := by
    rw [lukasiewiczWalk_succ]; ring
  obtain ⟨hIJ, hJeq, _⟩ := excursion_end_props g hI
  have hex_t : ∀ m ≤ d, ∃ i ≥ I + 1, lukasiewiczWalk g i = lukasiewiczWalk g (I + 1) - (m : ℤ) :=
    fun m hm ↦ exists_lukasiewiczWalk_eq g (by omega)
  have ht_ge : ∀ m, I + 1 ≤ t m := fun m ↦ firstHitBelow_ge _ _ _
  have ht_eq : ∀ m ≤ d, lukasiewiczWalk g (t m) = lukasiewiczWalk g (I + 1) - (m : ℤ) :=
    fun m hm ↦ firstHitBelow_eq (hex_t m hm)
  have ht_d : t d = J := le_antisymm
    (firstHitBelow_le hJ.le (by dsimp only [J] at *; omega))
    (firstHitBelow_le ((Nat.le_succ I).trans (ht_ge d)) (by rw [ht_eq d le_rfl]; omega))
  have ht_mono : ∀ m < d, t m < t (m + 1) := by
    intro m hm
    have h1 := ht_eq m hm.le; have h2 := ht_eq (m + 1) hm
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at h1; omega
    · have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) (hex_t m hm.le) (by omega)
        (ht_ge (m + 1)) hlt; omega
  have htr_lt : t r < t (r + 1) := ht_mono r hr
  have htr_le_J : t (r + 1) ≤ J := by
    rw [← ht_d]
    have hmono_le : ∀ δ, r + 1 + δ ≤ d → t (r + 1) ≤ t (r + 1 + δ) := fun δ hδ ↦ by
      induction δ with
      | zero => exact le_rfl
      | succ δ ih => exact (ih (by omega)).trans (ht_mono _ (by omega)).le
    obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
    have hle := hmono_le δ (by omega); rwa [← hδ] at hle
  have hqI : (stackCounts I g).2 = 0 := (stackCounts_snd_eq_zero_iff I g).mpr hI
  let S_I := stackCoreNeighbors 0 (explorationState I g)
  have hd_eq : S_I.card = d := rfl
  let y_r : Fin g.1 := traceCoreEmb I g (S_I.orderEmbOfFin rfl ⟨r, hd_eq.symm ▸ hr⟩)
  have hy_r_mem_I1 : y_r ∈ traceVisitedCore (I + 1) g := by
    rw [traceVisitedCore_succ]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr
      ⟨_, S_I.orderEmbOfFin_mem rfl ⟨r, hd_eq.symm ▸ hr⟩, rfl⟩)
  have hy_r_not_I : y_r ∉ traceVisitedCore I g := by
    rw [traceVisitedCore, Finset.mem_compl, Finset.mem_map, not_not]
    exact ⟨_, Finset.mem_univ _, rfl⟩
  have hy_pos : ∀ k, I + 1 ≤ k → k ≤ t r →
      (stackCounts k g).2 ≥ d - r ∧
        traceEmb k g (Sum.inl ((stackCounts k g).2 - (d - r))) = Sum.inr y_r := by
    intro k hk1 hktr
    have hkJ : k ≤ J := hktr.trans (htr_lt.le.trans htr_le_J)
    have hSk_ge : lukasiewiczWalk g (I + 1) - (r : ℤ) ≤ lukasiewiczWalk g k := by
      rcases eq_or_lt_of_le hktr with rfl | hlt
      · exact (ht_eq r hr.le).ge
      · exact (firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) (hex_t r hr.le)
          (by omega) hk1 hlt).le
    have hqk := (stackCounts_on_excursion g hI k hk1 hkJ).2
    refine ⟨by omega, ?_⟩; clear hSk_ge hqk hkJ
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with heq | hk_gt
      · obtain rfl : k = I := by omega
        have hqI1 : (stackCounts (k + 1) g).2 = d := by rw [stackCounts_succ_of_eq_zero hqI]
        rw [hqI1, Nat.sub_sub_self hr.le, traceEmb_succ_inl_of_lt (hd_eq.symm ▸ hr)]
      · have hktr' : k ≤ t r := Nat.le_of_succ_le hktr
        have hSk'_gt : lukasiewiczWalk g (I + 1) - (r : ℤ) < lukasiewiczWalk g k :=
          firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) (hex_t r hr.le)
            (by omega) (by omega) hktr
        have hqk' := (stackCounts_on_excursion g hI k (by omega)
          (hktr'.trans (htr_lt.le.trans htr_le_J))).2
        have hemb' := ih (by omega) hktr'
        have hq'_ne : (stackCounts k g).2 ≠ 0 := by omega
        let K' := (stackCoreNeighbors 0 (explorationState k g)).card
        have hq_step : (stackCounts (k + 1) g).2 = (stackCounts k g).2 - 1 + K' := by
          rw [stackCounts_succ_of_ne_zero hq'_ne]; rfl
        have hpos_ge : K' ≤ (stackCounts (k + 1) g).2 - (d - r) := by omega
        rw [traceEmb_succ_inl_of_ge hpos_ge,
          show (stackCounts (k + 1) g).2 - (d - r) - K' + 1 = (stackCounts k g).2 - (d - r) by
            omega]
        exact hemb'
  have htr_zero : traceEmb (t r) g (Sum.inl 0) = Sum.inr y_r := by
    obtain ⟨_, hemb⟩ := hy_pos (t r) (ht_ge r) le_rfl
    have hq_tr := (stackCounts_on_excursion g hI (t r) (ht_ge r) (htr_lt.le.trans htr_le_J)).2
    rw [ht_eq r hr.le] at hq_tr
    have hq_eq : (stackCounts (t r) g).2 = d - r := by omega
    rwa [hq_eq, Nat.sub_self] at hemb
  let R := d - r - 1
  let B_of : ℕ → Finset (Fin g.1) := fun δ ↦
    insert y_r (traceVisitedCore (t r + δ) g \ traceVisitedCore (t r) g)
  have hB_ind : ∀ δ ≤ t (r + 1) - t r,
      (∀ z (hz : z ∈ B_of δ), ((coreGraph g).induce (B_of δ : Set (Fin g.1))).Reachable
          ⟨y_r, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩ ⟨z, Finset.mem_coe.mpr hz⟩) ∧
        (∀ s < (stackCounts (t r + δ) g).2 - R,
          ∃ c ∈ B_of δ, traceEmb (t r + δ) g (Sum.inl s) = Sum.inr c) := by
    intro δ hδ
    induction δ with
    | zero =>
      refine ⟨fun z hz ↦ ?_, fun s hs ↦ ?_⟩
      · have hB0 : B_of 0 = {y_r} := by simp [B_of]
        simp only [hB0, Finset.mem_singleton] at hz; subst hz; exact Reachable.refl _
      · have hq_tr := (stackCounts_on_excursion g hI (t r) (ht_ge r) (htr_lt.le.trans htr_le_J)).2
        rw [ht_eq r hr.le] at hq_tr; rw [Nat.add_zero] at hs; dsimp only [R] at hs
        have hs0 : s = 0 := by omega
        subst hs0; refine ⟨y_r, Finset.mem_insert_self _ _, ?_⟩; simpa using htr_zero
    | succ δ ih =>
      obtain ⟨ih_reach, ih_stack⟩ := ih (Nat.le_of_succ_le hδ)
      have hlt_tr1 : t r + δ < t (r + 1) := by omega
      have hSk_gt : lukasiewiczWalk g (I + 1) - ((r + 1 : ℕ) : ℤ) <
          lukasiewiczWalk g (t r + δ) :=
        firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) (hex_t (r + 1) hr)
          (by omega) ((ht_ge r).trans (Nat.le_add_right _ _)) hlt_tr1
      have hqk := (stackCounts_on_excursion g hI (t r + δ) ((ht_ge r).trans (Nat.le_add_right _ _))
        (hlt_tr1.le.trans htr_le_J)).2
      have hm_pos : 0 < (stackCounts (t r + δ) g).2 - R := by dsimp only [R]; omega
      have hq_ne : (stackCounts (t r + δ) g).2 ≠ 0 := by omega
      obtain ⟨c, hcB, hce⟩ := ih_stack 0 hm_pos
      have hB_sub : (B_of δ : Set (Fin g.1)) ⊆ (B_of (δ + 1) : Set (Fin g.1)) := fun x hx ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨traceVisitedCore_mono (Nat.le_succ _) g (Finset.mem_sdiff.mp hx').1,
              (Finset.mem_sdiff.mp hx').2⟩))
      refine ⟨fun z hz ↦ ?_, fun s hs ↦ ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Reachable.refl _
        · obtain ⟨hz_in, hz_out⟩ := Finset.mem_sdiff.mp hz'
          rw [← add_assoc, traceVisitedCore_succ] at hz_in
          rcases Finset.mem_union.mp hz_in with hz_prev | hz_new
          · exact induce_reachable_mono hB_sub (ih_reach z
              (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz_prev, hz_out⟩)))
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz_new
            have hadj : (coreGraph g).Adj c (traceCoreEmb (t r + δ) g j) := by
              rw [coreGraph_adj, ← traceEmb_inr, ← hce, ← traceEmb_adj_iff g (t r + δ) (by simp)]
              exact mem_stackCoreNeighbors.mp hj
            have hadj' : ((coreGraph g).induce (B_of (δ + 1) : Set (Fin g.1))).Adj
                ⟨c, hB_sub (Finset.mem_coe.mpr hcB)⟩
                ⟨traceCoreEmb (t r + δ) g j, Finset.mem_coe.mpr hz⟩ := hadj
            exact (induce_reachable_mono hB_sub (ih_reach c hcB)).trans hadj'.reachable
      · let S := stackCoreNeighbors 0 (explorationState (t r + δ) g)
        have hq_step : (stackCounts (t r + δ + 1) g).2 =
            (stackCounts (t r + δ) g).2 - 1 + S.card := by
          rw [stackCounts_succ_of_ne_zero hq_ne]; rfl
        rw [show t r + (δ + 1) = t r + δ + 1 by ring] at hs ⊢
        by_cases hsK : s < S.card
        · let w := traceCoreEmb (t r + δ) g (S.orderEmbOfFin rfl ⟨s, hsK⟩)
          have hw_in : w ∈ traceVisitedCore (t r + δ + 1) g := by
            rw [traceVisitedCore_succ]
            exact Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨_, S.orderEmbOfFin_mem rfl ⟨s, hsK⟩, rfl⟩)
          have hw_out : w ∉ traceVisitedCore (t r) g := fun h ↦ by
            have h1 := traceVisitedCore_mono (Nat.le_add_right (t r) δ) g h
            rw [traceVisitedCore, Finset.mem_compl, Finset.mem_map] at h1
            exact h1 ⟨_, Finset.mem_univ _, rfl⟩
          refine ⟨w, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hw_in, hw_out⟩), ?_⟩
          rw [traceEmb_succ_inl_of_lt hsK]
        · obtain ⟨c', hc'B, hc'e⟩ := ih_stack (s - S.card + 1) (by omega)
          refine ⟨c', Finset.mem_coe.mp (hB_sub (Finset.mem_coe.mpr hc'B)), ?_⟩
          rw [traceEmb_succ_inl_of_ge (Nat.le_of_not_lt hsK)]; exact hc'e
  let B := B_of (t (r + 1) - t r)
  have htr_add : t r + (t (r + 1) - t r) = t (r + 1) := Nat.add_sub_of_le htr_lt.le
  have hy_in_tr : y_r ∈ traceVisitedCore (t r) g := traceVisitedCore_mono (ht_ge r) g hy_r_mem_I1
  have hB_card : B.card = t (r + 1) - t r := by
    dsimp only [B, B_of]
    rw [htr_add, Finset.card_insert_of_notMem (by simp [hy_in_tr]),
      Finset.card_sdiff_of_subset (traceVisitedCore_mono htr_lt.le g)]
    have := lukasiewiczWalk_eq_card_visited_sub (t r) g
    have := lukasiewiczWalk_eq_card_visited_sub (t (r + 1)) g
    have := ht_eq r hr.le; have := ht_eq (r + 1) hr; omega
  have hB_conn : ((coreGraph g).induce (B : Set (Fin g.1))).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨y_r, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩, fun ⟨z, hz⟩ ↦
      (hB_ind (t (r + 1) - t r) le_rfl).1 z (Finset.mem_coe.mp hz)⟩
  let C := (coreGraph g).connectedComponentMk y_r
  have hB_sub_C : (B : Set (Fin g.1)) ⊆ C.supp := fun z hz ↦ by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (reachable_of_induce
      ((hB_ind (t (r + 1) - t r) le_rfl).1 z (Finset.mem_coe.mp hz)))).symm
  have hB_sub_exc : B ⊆ traceVisitedCore J g \ traceVisitedCore I g := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_sdiff.mpr
        ⟨traceVisitedCore_mono ((ht_ge r).trans (htr_lt.le.trans htr_le_J)) g hy_r_mem_I1,
          hy_r_not_I⟩
    · obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz'; rw [htr_add] at hz1
      exact Finset.mem_sdiff.mpr ⟨traceVisitedCore_mono htr_le_J g hz1,
        fun h ↦ hz2 (traceVisitedCore_mono ((Nat.le_succ I).trans (ht_ge r)) g h)⟩
  obtain ⟨_, hcard_exc, hcomp⟩ := excursion_visitedCore_sdiff_union_components g hI
  have hC_sub_exc : C.supp ⊆
      ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) :=
    (hcomp C).resolve_right fun hdisj ↦
      Set.disjoint_left.mp hdisj ((ConnectedComponent.mem_supp_iff C y_r).mpr rfl)
        (Finset.mem_coe.mpr (hB_sub_exc (Finset.mem_insert_self _ _)))
  refine ⟨htr_lt, ht_ge r, htr_le_J, B, ⟨y_r, Finset.mem_insert_self _ _⟩, hB_card, hB_conn,
    C, hB_sub_C, hC_sub_exc, ?_, ?_⟩
  · have hnc := Set.ncard_le_ncard hB_sub_C C.supp.toFinite
    rwa [Set.ncard_coe_finset, hB_card] at hnc
  · have hnc := Set.ncard_le_ncard hC_sub_exc (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, hcard_exc] at hnc

/-- Corollary for the earliest argmin index `I_tilde ∈ [I + 1, M]` inside an excursion `[I, J]`
with `M < J`: its own excursion `[I_tilde, J_tilde]` lies in `[I + 1, J]` and bounds a connected
component `C` of `coreGraph g` with `J_tilde - I_tilde ≤ C.supp.ncard ≤ J - I - 1`. -/
theorem argmin_excursion_component_card_ge (g : PoissonERGraph) {I M I_tilde : ℕ}
    (hI : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j)
    (hMI : I + 1 ≤ M)
    (hMJ : M < firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1))
    (hIt_ge : I + 1 ≤ I_tilde) (hIt_le : I_tilde ≤ M)
    (hIt_min : ∀ j, I + 1 ≤ j → j < I_tilde → lukasiewiczWalk g I_tilde < lukasiewiczWalk g j) :
    let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
    let J_tilde := firstHitBelow (lukasiewiczWalk g) I_tilde (lukasiewiczWalk g I_tilde - 1)
    I + 1 ≤ I_tilde ∧ I_tilde < J_tilde ∧ J_tilde ≤ J ∧
      ∃ C : (coreGraph g).ConnectedComponent,
        C.supp ⊆
          ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) ∧
        J_tilde - I_tilde ≤ C.supp.ncard ∧ C.supp.ncard ≤ J - I - 1 := by
  intro J J_tilde
  have hex_J : ∃ i ≥ I, lukasiewiczWalk g i = lukasiewiczWalk g I - 1 :=
    exists_lukasiewiczWalk_eq g (by omega)
  have hIt_lt_J : I_tilde < J := lt_of_le_of_lt hIt_le hMJ
  have hS_It_ge : lukasiewiczWalk g I ≤ lukasiewiczWalk g I_tilde := by
    by_contra! hlt
    have := firstHitBelow_lt (neg_one_le_lukasiewiczWalk_sub g) hex_J (by omega)
      ((Nat.le_succ I).trans hIt_ge) hIt_lt_J; omega
  have hS_It_le : lukasiewiczWalk g I_tilde ≤ lukasiewiczWalk g (I + 1) := by
    by_cases h : I + 1 = I_tilde
    · rw [h]
    · exact (hIt_min (I + 1) le_rfl (lt_of_le_of_ne hIt_ge h)).le
  let d := stepDiscovery (I + 1) g
  have hSI1 : lukasiewiczWalk g (I + 1) = lukasiewiczWalk g I + (d : ℤ) - 1 := by
    rw [lukasiewiczWalk_succ]; ring
  let r : ℕ := (lukasiewiczWalk g (I + 1) - lukasiewiczWalk g I_tilde).toNat
  have hr_coe : (r : ℤ) = lukasiewiczWalk g (I + 1) - lukasiewiczWalk g I_tilde :=
    Int.toNat_of_nonneg (by omega)
  have hr : r < d := by omega
  have hr_eq : lukasiewiczWalk g I_tilde = lukasiewiczWalk g (I + 1) - (r : ℤ) := by omega
  have hex_r : ∃ i ≥ I + 1, lukasiewiczWalk g i = lukasiewiczWalk g (I + 1) - (r : ℤ) :=
    ⟨I_tilde, hIt_ge, hr_eq⟩
  have htr_eq : firstHitBelow (lukasiewiczWalk g) (I + 1) (lukasiewiczWalk g (I + 1) - (r : ℤ)) =
      I_tilde := le_antisymm (firstHitBelow_le hIt_ge hr_eq) (by
    by_contra! hlt
    have := firstHitBelow_eq hex_r; have := hIt_min _ (firstHitBelow_ge _ _ _) hlt; omega)
  have hex_r1 : ∃ i ≥ I + 1, lukasiewiczWalk g i = lukasiewiczWalk g (I + 1) - ((r + 1 : ℕ) : ℤ) :=
    exists_lukasiewiczWalk_eq g (by omega)
  have hex_Jt : ∃ i ≥ I_tilde, lukasiewiczWalk g i = lukasiewiczWalk g I_tilde - 1 :=
    exists_lukasiewiczWalk_eq g (by omega)
  have htr1_eq :
      firstHitBelow (lukasiewiczWalk g) (I + 1) (lukasiewiczWalk g (I + 1) - ((r + 1 : ℕ) : ℤ)) =
        J_tilde := by
    have hJt_eq : lukasiewiczWalk g J_tilde = lukasiewiczWalk g (I + 1) - ((r + 1 : ℕ) : ℤ) := by
      have : lukasiewiczWalk g J_tilde = lukasiewiczWalk g I_tilde - 1 := firstHitBelow_eq hex_Jt
      omega
    refine le_antisymm (firstHitBelow_le (hIt_ge.trans (firstHitBelow_ge _ _ _)) hJt_eq) ?_
    have hge_It : I_tilde ≤ firstHitBelow (lukasiewiczWalk g) (I + 1)
        (lukasiewiczWalk g (I + 1) - ((r + 1 : ℕ) : ℤ)) := by
      by_contra! hlt
      have := firstHitBelow_eq hex_r1; have := hIt_min _ (firstHitBelow_ge _ _ _) hlt; omega
    exact firstHitBelow_le hge_It (by rw [firstHitBelow_eq hex_r1]; omega)
  obtain ⟨ht_lt, _, ht_le, _, _, _, _, C, _, hC_sub, hC_ge, hC_le⟩ :=
    subexcursion_connected_and_card_le g hI (lt_of_le_of_lt hMI hMJ) hr
  dsimp only at ht_lt ht_le hC_ge
  rw [htr_eq, htr1_eq] at ht_lt hC_ge; rw [htr1_eq] at ht_le
  exact ⟨hIt_ge, ht_lt, ht_le, C, hC_sub, hC_ge, hC_le⟩

/-- **Excursion Component Invariant 4 (unexplored case)**: Any connected component of
`coreGraph g` disjoint from `traceVisitedCore k g` has cardinality at most
`(explorationState k g).1`. -/
theorem ncard_connectedComponent_le_explorationState_of_disjoint (g : PoissonERGraph) (k : ℕ)
    {C : (coreGraph g).ConnectedComponent}
    (hdisj : Disjoint C.supp (traceVisitedCore k g : Set (Fin g.1))) :
    C.supp.ncard ≤ (explorationState k g).1 := by
  have hsub : C.supp ⊆ (Finset.univ.map (traceCoreEmb k g) : Set (Fin g.1)) := fun x hx ↦ by
    simpa [traceVisitedCore] using Set.disjoint_left.mp hdisj hx
  have hnc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hnc

/-- **Excursion Component Invariant 4**: For any `k` and any connected component `C` of
`coreGraph g`, either `C` is disjoint from `traceVisitedCore k g` (with size at most
`(explorationState k g).1`) or `C` lies inside an excursion `[I, J]` starting at a strict
running-minimum record `I < k` (with size at most `J - I - 1`). -/
theorem connectedComponent_excursion_or_disjoint (g : PoissonERGraph) (k : ℕ)
    (C : (coreGraph g).ConnectedComponent) :
    (Disjoint C.supp (traceVisitedCore k g : Set (Fin g.1)) ∧
        C.supp.ncard ≤ (explorationState k g).1) ∨
      ∃ I < k, (∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j) ∧
        let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
        C.supp ⊆
            ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) ∧
          C.supp.ncard ≤ J - I - 1 := by
  classical
  by_cases hdisj : Disjoint C.supp (traceVisitedCore k g : Set (Fin g.1))
  · exact Or.inl ⟨hdisj, ncard_connectedComponent_le_explorationState_of_disjoint g k hdisj⟩
  · right
    obtain ⟨x, hxC, hxV⟩ := Set.not_disjoint_iff.mp hdisj
    let S_m := (Finset.range (k + 1)).filter fun m ↦ x ∈ traceVisitedCore m g
    have hSm_ne : S_m.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hxV⟩⟩
    let m := S_m.min' hSm_ne
    have hm_mem : m ∈ S_m := Finset.min'_mem S_m hSm_ne
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hxm : x ∈ traceVisitedCore m g := (Finset.mem_filter.mp hm_mem).2
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      rw [show m = 0 by omega, traceVisitedCore_zero] at hxm; simp at hxm
    let S_I := (Finset.range m).filter fun i ↦ ∀ j < i, lukasiewiczWalk g i < lukasiewiczWalk g j
    have hSI_ne : S_I.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, fun j hj ↦ by omega⟩⟩
    let I := S_I.max' hSI_ne
    have hI_mem : I ∈ S_I := Finset.max'_mem S_I hSI_ne
    have hI_lt_m : I < m := Finset.mem_range.mp (Finset.mem_filter.mp hI_mem).1
    have hI_min : ∀ j < I, lukasiewiczWalk g I < lukasiewiczWalk g j :=
      (Finset.mem_filter.mp hI_mem).2
    let J := firstHitBelow (lukasiewiczWalk g) I (lukasiewiczWalk g I - 1)
    obtain ⟨_, _, hJmin⟩ := excursion_end_props g hI_min
    have hm_le_J : m ≤ J := by
      by_contra! hJ_lt_m
      have := Finset.le_max' S_I J (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ_lt_m, hJmin⟩)
      omega
    have hx_not_I : x ∉ traceVisitedCore I g := fun hxI ↦ by
      have := Finset.min'_le S_m I (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxI⟩)
      omega
    have hx_exc : x ∈ traceVisitedCore J g \ traceVisitedCore I g :=
      Finset.mem_sdiff.mpr ⟨traceVisitedCore_mono hm_le_J g hxm, hx_not_I⟩
    obtain ⟨_, hcard_exc, hcomp⟩ := excursion_visitedCore_sdiff_union_components g hI_min
    have hC_sub : C.supp ⊆
        ((traceVisitedCore J g \ traceVisitedCore I g : Finset (Fin g.1)) : Set (Fin g.1)) :=
      (hcomp C).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxC (Finset.mem_coe.mpr hx_exc)
    have hnc := Set.ncard_le_ncard hC_sub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, hcard_exc] at hnc
    exact ⟨I, hI_lt_m.trans_le hm_le, hI_min, hC_sub, hnc⟩

end Papers.arxiv_2211_01828
