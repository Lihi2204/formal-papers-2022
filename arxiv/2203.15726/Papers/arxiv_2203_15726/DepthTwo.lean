module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruzayn Quaddoura, Gassan Samara,
   "Scheduling UET-UCT DAGs of Depth Two on Two Processors", arXiv:2203.15726,
   https://arxiv.org/abs/2203.15726, DOI: https://doi.org/10.1109/ACIT53391.2021.9677100.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15726.Defs
import Mathlib.Tactic.FinCases

/-!
# Depth-Two DAGs: Makespan Bounds and Refutations of Natural-Schedule & Greedy-Hinge Optimality

This module formalizes the depth-two DAG results of Quaddoura and Samara (`arXiv:2203.15726`,
Sections 2–3):

1. **Section 2 makespan bounds**: every DAG of depth two `G = (A ∪ B ∪ C, E)`
   satisfies `⌈|A ∪ B ∪ C|/2⌉ ≤ C_max*(G) ≤ ⌈|A ∪ B ∪ C|/2⌉ + 2`, with an explicit level-ordered
   schedule achieving the upper bound and a concrete tightness witness (`K_{2,2} + K_{2,2}`).
2. **Refutation of optimal natural schedule existence (Sections 1–3, Definition 1)**: on a weakly
   connected, all-positive-degree depth-two DAG with `|A| = 4`, `|B| = 3`,
   `|C| = 3`, the optimal UET-UCT makespan is `5 = ⌈10/2⌉`, whereas *every* feasible level-ordered
   schedule (and hence every natural schedule under Definition 1) has makespan `≥ 6`. Consequently
   no natural schedule is optimal, refuting the optimality of the Section 3 scheduling algorithm.
3. **Refutation of greedy two-phase hinge selection (Section 3)**: even on a
   weakly connected, all-positive-degree depth-two DAG (`|A| = 2`, `|B| = 4 > 3`, `|C| = 2`) that
   *does* admit an optimal natural schedule of makespan `4 = ⌈8/2⌉`, an admissible full vertical
   hinge `((c₀, c₁), (b₀, b₁))` of `G[B ∪ C]` leaves `G[A ∪ (B \ {b₀, b₁})] ≅ K_{2,2}` and forces
   makespan `≥ 5` for every feasible schedule extending that hinge boundary.

## Main definitions

* `Papers.arxiv_2203_15726.naturalRefutationDAG`: the 10-vertex weakly connected,
  all-positive-degree depth-two DAG refuting optimal natural schedule existence.
* `Papers.arxiv_2203_15726.greedyRefutationDAG`: the 8-vertex weakly connected,
  all-positive-degree depth-two DAG refuting greedy two-phase hinge optimality among natural
  schedules.

## Main results

* `Papers.arxiv_2203_15726.DepthTwoDAG.exists_levelOrdered_makespan_le` and
  `Papers.arxiv_2203_15726.DepthTwoDAG.optMakespan_bounds`: full proof of the Section 2
  inequality `⌈|V|/2⌉ ≤ C_max*(G) ≤ ⌈|V|/2⌉ + 2`.
* `Papers.arxiv_2203_15726.DepthTwoDAG.upper_bound_tight`: sharpness of the `+2` bound.
* `Papers.arxiv_2203_15726.refute_optimal_natural_schedule_existence`: public `0-sorry`
  refutation of optimal natural schedule existence (and Section 3 algorithm optimality).
* `Papers.arxiv_2203_15726.greedyRefutationDAG_greedy_hinge_suboptimal`: public `0-sorry`
  refutation of greedy two-phase hinge optimality even when an optimal natural schedule exists.
* `Papers.arxiv_2203_15726.exists_depthTwo_with_naturalSchedule`: non-vacuity witness showing
  that `DepthTwoDAG.IsNaturalSchedule` is inhabited on a non-degenerate connected depth-two DAG.

## References

* Ruzayn Quaddoura and Gassan Samara, *Scheduling UET-UCT DAGs of Depth Two on Two Processors*,
  `arXiv:2203.15726` (2022), Sections 2–3.
-/

public section

namespace Papers.arxiv_2203_15726

open Finset

private def slotTime₂ (k : ℕ) : ℕ := k / 2 + 1

private def slotProc₂ (k : ℕ) : Processor := if k % 2 = 0 then .p1 else .p2

private theorem slotProc₂_ne_iff {k₁ k₂ : ℕ} :
    slotProc₂ k₁ ≠ slotProc₂ k₂ ↔ k₁ % 2 ≠ k₂ % 2 := by
  simp only [slotProc₂]
  split_ifs with h1 h2 <;> constructor <;> intro h <;> first | omega | exact (h rfl).elim | decide

private theorem slot₂_injective {k₁ k₂ : ℕ}
    (ht : slotTime₂ k₁ = slotTime₂ k₂) (hp : slotProc₂ k₁ = slotProc₂ k₂) : k₁ = k₂ := by
  simp only [slotTime₂, slotProc₂] at ht hp
  split_ifs at hp with h1 h2 <;> omega

namespace DepthTwoDAG

/-! ### Section 2 makespan bounds -/

/-- Lower bound (Section 2): every feasible schedule of a depth-two DAG satisfies
`⌈|A ∪ B ∪ C|/2⌉ ≤ C_max(σ)`. -/
theorem ceil_half_le_makespan {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : DepthTwoDAG A B C) {σ : Schedule (A ⊕ B ⊕ C)} (hσ : IsFeasible G.toDigraph σ) :
    (Fintype.card A + Fintype.card B + Fintype.card C + 1) / 2 ≤ σ.makespan := by
  have h := hσ.ceil_half_le_makespan
  simpa [Fintype.card_sum, Nat.add_assoc] using h

/-- Constructive upper bound (Section 2): every finite depth-two DAG admits a feasible
level-ordered schedule with makespan at most `⌈|A ∪ B ∪ C|/2⌉ + 2`. -/
theorem exists_levelOrdered_makespan_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : DepthTwoDAG A B C) :
    ∃ σ : Schedule (A ⊕ B ⊕ C),
      IsFeasible G.toDigraph σ ∧ IsLevelOrdered σ ∧
      σ.makespan ≤ (Fintype.card A + Fintype.card B + Fintype.card C + 1) / 2 + 2 := by
  classical
  let nA := Fintype.card A
  let nB := Fintype.card B
  let nC := Fintype.card C
  let eA := Fintype.equivFin A
  let eB := Fintype.equivFin B
  let eC := Fintype.equivFin C
  let bSlot : ℕ → ℕ := fun j =>
    if nA % 2 = 0 then nA + 2 + j
    else if j = 0 then nA + 1
    else nA + 2 + j
  let bLast : ℕ :=
    if nB = 0 then nA + 1
    else if nA % 2 = 0 then nA + 1 + nB
    else if nB = 1 then nA + 1
    else nA + 1 + nB
  let cSlot : ℕ → ℕ := fun l =>
    if bLast % 2 = 0 then
      if l = 0 then bLast + 2 else bLast + 3 + l
    else
      bLast + 3 + l
  let idx : A ⊕ B ⊕ C → ℕ
    | Sum.inl a => (eA a).val
    | Sum.inr (Sum.inl b) => bSlot (eB b).val
    | Sum.inr (Sum.inr c) => cSlot (eC c).val
  have hb_le_bLast : ∀ b : B, bSlot (eB b).val ≤ bLast := by
    intro b
    have hb := (eB b).isLt
    have hnB : 1 ≤ nB := Fintype.card_pos_iff.mpr ⟨b⟩
    simp only [bSlot, bLast]
    split_ifs <;> omega
  have ha_lt_b : ∀ (a : A) (b : B), (eA a).val < bSlot (eB b).val := by
    intro a b
    have ha := (eA a).isLt
    simp only [bSlot]
    split_ifs <;> omega
  have hb_lt_c : ∀ (b : B) (c : C), bSlot (eB b).val < cSlot (eC c).val := by
    intro b c
    have hle := hb_le_bLast b
    simp only [cSlot]
    split_ifs <;> omega
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with a₁ | (b₁ | c₁) <;> rcases v with a₂ | (b₂ | c₂)
    · exact congrArg Sum.inl (eA.injective (Fin.ext huv))
    · have := ha_lt_b a₁ b₂; simp only [idx] at huv; omega
    · obtain ⟨b, _⟩ := G.c_has_pred c₂
      have h1 := ha_lt_b a₁ b; have h2 := hb_lt_c b c₂
      simp only [idx] at huv; omega
    · have := ha_lt_b a₂ b₁; simp only [idx] at huv; omega
    · simp only [idx, bSlot] at huv
      split_ifs at huv with h1 h2 h3 <;>
        exact congrArg (fun b => Sum.inr (Sum.inl b)) (eB.injective (Fin.ext (by omega)))
    · have := hb_lt_c b₁ c₂; simp only [idx] at huv; omega
    · obtain ⟨b, _⟩ := G.c_has_pred c₁
      have h1 := ha_lt_b a₂ b; have h2 := hb_lt_c b c₁
      simp only [idx] at huv; omega
    · have := hb_lt_c b₂ c₁; simp only [idx] at huv; omega
    · simp only [idx, cSlot] at huv
      split_ifs at huv with h1 h2 h3 <;>
        exact congrArg (fun c => Sum.inr (Sum.inr c)) (eC.injective (Fin.ext (by omega)))
  let σ : Schedule (A ⊕ B ⊕ C) :=
    ⟨fun v => slotTime₂ (idx v), fun v => slotProc₂ (idx v), fun _ => by simp [slotTime₂]⟩
  have hfeas : IsFeasible G.toDigraph σ := by
    constructor
    · intro u v huv
      exact hinj (slot₂_injective (congrArg Prod.fst huv) (congrArg Prod.snd huv))
    · intro u v huv
      rcases u with a | (b | c) <;> rcases v with a' | (b' | c')
      · exact False.elim (G.toDigraph_adj_AA a a' huv)
      · have ha := (eA a).isLt
        simp only [σ, idx, bSlot, slotTime₂]
        constructor
        · intro _; split_ifs <;> omega
        · intro hne
          rw [slotProc₂_ne_iff] at hne
          split_ifs at hne ⊢ <;> omega
      · exact False.elim (G.toDigraph_adj_AC a c' huv)
      · exact False.elim (G.toDigraph_adj_BA b a' huv)
      · exact False.elim (G.toDigraph_adj_BB b b' huv)
      · have hle := hb_le_bLast b
        simp only [σ, idx, cSlot, slotTime₂]
        constructor
        · intro _; split_ifs <;> omega
        · intro hne
          rw [slotProc₂_ne_iff] at hne
          split_ifs at hne ⊢ <;> omega
      · exact False.elim (G.toDigraph_adj_CA c a' huv)
      · exact False.elim (G.toDigraph_adj_CB c b' huv)
      · exact False.elim (G.toDigraph_adj_CC c c' huv)
  have hord : IsLevelOrdered σ := by
    rw [isLevelOrdered_iff]
    constructor
    · intro a b
      have := ha_lt_b a b
      simp only [σ, idx, slotTime₂]; omega
    · intro b c
      have := hb_lt_c b c
      simp only [σ, idx, slotTime₂]; omega
  have hmk : σ.makespan ≤ (nA + nB + nC + 1) / 2 + 2 := by
    rw [Schedule.makespan_le_iff]
    intro v
    rcases v with a | (b | c)
    · have ha := (eA a).isLt
      simp only [σ, idx, slotTime₂]; omega
    · have hb := (eB b).isLt
      obtain ⟨a, _⟩ := G.b_has_pred b
      have hnA : 1 ≤ nA := Fintype.card_pos_iff.mpr ⟨a⟩
      simp only [σ, idx, bSlot, slotTime₂]
      split_ifs <;> omega
    · have hc := (eC c).isLt
      obtain ⟨b, _⟩ := G.c_has_pred c
      obtain ⟨a, _⟩ := G.b_has_pred b
      have hnB : 1 ≤ nB := Fintype.card_pos_iff.mpr ⟨b⟩
      have hnA : 1 ≤ nA := Fintype.card_pos_iff.mpr ⟨a⟩
      simp only [σ, idx, cSlot, bLast, slotTime₂]
      split_ifs <;> omega
  exact ⟨σ, hfeas, hord, hmk⟩

/-- Every finite depth-two DAG admits at least one feasible schedule. -/
theorem exists_isFeasible {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (G : DepthTwoDAG A B C) :
    ∃ σ : Schedule (A ⊕ B ⊕ C), IsFeasible G.toDigraph σ := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  obtain ⟨σ, hσ, _, _⟩ := G.exists_levelOrdered_makespan_le
  exact ⟨σ, hσ⟩

/-- Section 2 double inequality:
`⌈|A ∪ B ∪ C|/2⌉ ≤ optMakespan(G) ≤ ⌈|A ∪ B ∪ C|/2⌉ + 2`. -/
theorem optMakespan_bounds {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : DepthTwoDAG A B C) :
    (Fintype.card A + Fintype.card B + Fintype.card C + 1) / 2 ≤ optMakespan G.toDigraph ∧
    optMakespan G.toDigraph ≤ (Fintype.card A + Fintype.card B + Fintype.card C + 1) / 2 + 2 := by
  constructor
  · exact le_optMakespan_of_forall G.exists_isFeasible fun _ hσ => G.ceil_half_le_makespan hσ
  · obtain ⟨σ, hσ, _, hmk⟩ := G.exists_levelOrdered_makespan_le
    exact le_trans (optMakespan_le_makespan hσ) hmk

/-- Tightness of the `+2` upper bound: the complete depth-two DAG `K_{2,2} + K_{2,2}` on `6`
vertices has `optMakespan = 5 = ⌈6/2⌉ + 2`. -/
theorem upper_bound_tight :
    ∃ G : DepthTwoDAG (Fin 2) (Fin 2) (Fin 2),
      G.HasAllPositiveDegrees ∧
      optMakespan G.toDigraph =
        (Fintype.card (Fin 2) + Fintype.card (Fin 2) + Fintype.card (Fin 2) + 1) / 2 + 2 := by
  let G : DepthTwoDAG (Fin 2) (Fin 2) (Fin 2) :=
    { edgeAB := fun _ _ => True
      edgeBC := fun _ _ => True
      b_has_pred := fun _ => ⟨0, trivial⟩
      c_has_pred := fun _ => ⟨0, trivial⟩ }
  refine ⟨G, hasAllPositiveDegrees_iff.mpr ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩, ?_⟩
  apply le_antisymm
  · exact G.optMakespan_bounds.2
  · refine le_optMakespan_of_forall G.exists_isFeasible fun σ hσ => ?_
    -- Both a0 and a1 are ≥ 1; hence every b is ≥ 3; hence every c is ≥ 5!
    have hB3 : ∀ b : Fin 2, 3 ≤ σ.time (Sum.inr (Sum.inl b)) := by
      intro b
      have ha0 := σ.time_pos (Sum.inl 0)
      have ha1 := σ.time_pos (Sum.inl 1)
      have h0 := hσ.same_proc_le (u := Sum.inl 0) (v := Sum.inr (Sum.inl b))
        ((G.toDigraph_adj_AB 0 b).mpr trivial)
      have h1 := hσ.same_proc_le (u := Sum.inl 1) (v := Sum.inr (Sum.inl b))
        ((G.toDigraph_adj_AB 1 b).mpr trivial)
      by_cases ht : σ.time (Sum.inl 0) = 1 ∧ σ.time (Sum.inl 1) = 1
      · have hpne : σ.proc (Sum.inl 0) ≠ σ.proc (Sum.inl 1) := fun hp => by
          have := hσ.injective (Prod.ext (ht.1.trans ht.2.symm) hp)
          cases this
        by_cases hpb : σ.proc (Sum.inl 0) = σ.proc (Sum.inr (Sum.inl b))
        · have hne1 : σ.proc (Sum.inl 1) ≠ σ.proc (Sum.inr (Sum.inl b)) :=
            fun h => hpne (hpb.trans h.symm)
          have := hσ.diff_proc_le (u := Sum.inl 1) (v := Sum.inr (Sum.inl b))
            ((G.toDigraph_adj_AB 1 b).mpr trivial) hne1
          omega
        · have := hσ.diff_proc_le (u := Sum.inl 0) (v := Sum.inr (Sum.inl b))
            ((G.toDigraph_adj_AB 0 b).mpr trivial) hpb
          omega
      · omega
    have hC5 : 5 ≤ σ.time (Sum.inr (Sum.inr 0)) := by
      have hb0 := hB3 0
      have hb1 := hB3 1
      have h0 := hσ.same_proc_le (u := Sum.inr (Sum.inl 0)) (v := Sum.inr (Sum.inr 0))
        ((G.toDigraph_adj_BC 0 0).mpr trivial)
      have h1 := hσ.same_proc_le (u := Sum.inr (Sum.inl 1)) (v := Sum.inr (Sum.inr 0))
        ((G.toDigraph_adj_BC 1 0).mpr trivial)
      by_cases ht : σ.time (Sum.inr (Sum.inl 0)) = 3 ∧ σ.time (Sum.inr (Sum.inl 1)) = 3
      · have hpne : σ.proc (Sum.inr (Sum.inl 0)) ≠ σ.proc (Sum.inr (Sum.inl 1)) := fun hp => by
          have := hσ.injective (Prod.ext (ht.1.trans ht.2.symm) hp)
          cases this
        by_cases hpc : σ.proc (Sum.inr (Sum.inl 0)) = σ.proc (Sum.inr (Sum.inr 0))
        · have hne1 : σ.proc (Sum.inr (Sum.inl 1)) ≠ σ.proc (Sum.inr (Sum.inr 0)) :=
            fun h => hpne (hpc.trans h.symm)
          have := hσ.diff_proc_le (u := Sum.inr (Sum.inl 1)) (v := Sum.inr (Sum.inr 0))
            ((G.toDigraph_adj_BC 1 0).mpr trivial) hne1
          omega
        · have := hσ.diff_proc_le (u := Sum.inr (Sum.inl 0)) (v := Sum.inr (Sum.inr 0))
            ((G.toDigraph_adj_BC 0 0).mpr trivial) hpc
          omega
      · omega
    exact le_trans (by decide) (le_trans hC5 (σ.le_makespan (Sum.inr (Sum.inr 0))))

end DepthTwoDAG

/-! ### Refutation 1: No Optimal Natural Schedule Exists in General (Section 2, Definition 1) -/

/-- The 10-vertex weakly connected, all-positive-degree depth-two DAG (`|A| = 4`, `|B| = 3`,
`|C| = 3`) refuting optimal natural schedule existence:
* `A → B`: `a₁ → b₀`, `a₂ → b₁`, and `a₀, a₁, a₂, a₃ → b₂`;
* `B → C`: `b₀ → c₀, c₁, c₂`, `b₁ → c₀, c₁, c₂`, and `b₂ → c₂`. -/
def naturalRefutationDAG : DepthTwoDAG (Fin 4) (Fin 3) (Fin 3) where
  edgeAB a b := (b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ b = 2
  edgeBC b c := b = 0 ∨ b = 1 ∨ (b = 2 ∧ c = 2)
  b_has_pred b := by
    fin_cases b
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
  c_has_pred c := ⟨0, Or.inl rfl⟩

/-- `naturalRefutationDAG` satisfies strict all-positive-degree non-degeneracy: every `a ∈ A` has
a successor in `B`, and every `b ∈ B` has both a predecessor in `A` and a successor in `C`. -/
theorem naturalRefutationDAG_hasAllPositiveDegrees :
    naturalRefutationDAG.HasAllPositiveDegrees := by
  rw [DepthTwoDAG.hasAllPositiveDegrees_iff]
  refine ⟨fun a => ⟨2, Or.inr (Or.inr rfl)⟩, fun b => ⟨2, ?_⟩⟩
  fin_cases b <;> simp [naturalRefutationDAG]

/-- `naturalRefutationDAG` is weakly connected. -/
theorem naturalRefutationDAG_isWeaklyConnected :
    naturalRefutationDAG.IsWeaklyConnected := by
  rw [DepthTwoDAG.isWeaklyConnected_iff]
  let R := fun x y : Fin 4 ⊕ Fin 3 ⊕ Fin 3 =>
    naturalRefutationDAG.toDigraph.Adj x y ∨ naturalRefutationDAG.toDigraph.Adj y x
  have hsymm : ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (hstep.elim Or.inr Or.inl) ih
  -- Show every vertex reaches `Sum.inr (Sum.inr 2)` (vertex `c₂`)!
  let root : Fin 4 ⊕ Fin 3 ⊕ Fin 3 := Sum.inr (Sum.inr 2)
  have hreach : ∀ v : Fin 4 ⊕ Fin 3 ⊕ Fin 3, Relation.ReflTransGen R v root := by
    intro v
    rcases v with a | (b | c)
    · have h1 : R (Sum.inl a) (Sum.inr (Sum.inl 2)) :=
        Or.inl ((naturalRefutationDAG.toDigraph_adj_AB a 2).mpr (Or.inr (Or.inr rfl)))
      have h2 : R (Sum.inr (Sum.inl 2)) root :=
        Or.inl ((naturalRefutationDAG.toDigraph_adj_BC 2 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
    · fin_cases b
      · exact Relation.ReflTransGen.single
          (Or.inl ((naturalRefutationDAG.toDigraph_adj_BC 0 2).mpr (Or.inl rfl)))
      · exact Relation.ReflTransGen.single
          (Or.inl ((naturalRefutationDAG.toDigraph_adj_BC 1 2).mpr (Or.inr (Or.inl rfl))))
      · exact Relation.ReflTransGen.single
          (Or.inl ((naturalRefutationDAG.toDigraph_adj_BC 2 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · have h1 : R (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inl 0)) :=
        Or.inr ((naturalRefutationDAG.toDigraph_adj_BC 0 c).mpr (Or.inl rfl))
      have h2 : R (Sum.inr (Sum.inl 0)) root :=
        Or.inl ((naturalRefutationDAG.toDigraph_adj_BC 0 2).mpr (Or.inl rfl))
      exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
  intro u v
  exact (hreach u).trans (hsymm v root (hreach v))

/-- An explicit feasible interleaved schedule of `naturalRefutationDAG` achieving makespan `5`:
`t=1: (a₀, a₁)`, `t=2: (a₂, b₀)`, `t=3: (b₁, a₃)`, `t=4: (c₀, b₂)`, `t=5: (c₁, c₂)`. -/
def naturalRefutationSchedule : Schedule (Fin 4 ⊕ Fin 3 ⊕ Fin 3) where
  time
    | Sum.inl 0 => 1
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inl 3 => 3
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inl 1) => 3
    | Sum.inr (Sum.inl 2) => 4
    | Sum.inr (Sum.inr 0) => 4
    | Sum.inr (Sum.inr 1) => 5
    | Sum.inr (Sum.inr 2) => 5
  proc
    | Sum.inl 0 => .p1
    | Sum.inl 1 => .p2
    | Sum.inl 2 => .p1
    | Sum.inl 3 => .p2
    | Sum.inr (Sum.inl 0) => .p2
    | Sum.inr (Sum.inl 1) => .p1
    | Sum.inr (Sum.inl 2) => .p2
    | Sum.inr (Sum.inr 0) => .p1
    | Sum.inr (Sum.inr 1) => .p1
    | Sum.inr (Sum.inr 2) => .p2
  time_pos v := by
    rcases v with a | (b | c)
    · fin_cases a <;> decide
    · fin_cases b <;> decide
    · fin_cases c <;> decide

theorem naturalRefutationSchedule_isFeasible :
    IsFeasible naturalRefutationDAG.toDigraph naturalRefutationSchedule := by
  constructor
  · intro u v huv
    rcases u with a₁ | (b₁ | c₁) <;> rcases v with a₂ | (b₂ | c₂) <;>
      first
      | (fin_cases a₁ <;> fin_cases a₂ <;> simp [naturalRefutationSchedule] at huv ⊢)
      | (fin_cases a₁ <;> fin_cases b₂ <;> simp [naturalRefutationSchedule] at huv)
      | (fin_cases a₁ <;> fin_cases c₂ <;> simp [naturalRefutationSchedule] at huv)
      | (fin_cases b₁ <;> fin_cases a₂ <;> simp [naturalRefutationSchedule] at huv)
      | (fin_cases b₁ <;> fin_cases b₂ <;> simp [naturalRefutationSchedule] at huv ⊢)
      | (fin_cases b₁ <;> fin_cases c₂ <;> simp [naturalRefutationSchedule] at huv)
      | (fin_cases c₁ <;> fin_cases a₂ <;> simp [naturalRefutationSchedule] at huv)
      | (fin_cases c₁ <;> fin_cases b₂ <;> simp [naturalRefutationSchedule] at huv)
      | (fin_cases c₁ <;> fin_cases c₂ <;> simp [naturalRefutationSchedule] at huv ⊢)
  · intro u v huv
    rcases u with a₁ | (b₁ | c₁) <;> rcases v with a₂ | (b₂ | c₂)
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_AA a₁ a₂ huv)
    · rw [DepthTwoDAG.toDigraph_adj_AB] at huv
      fin_cases a₁ <;> fin_cases b₂ <;>
        simp [naturalRefutationDAG, naturalRefutationSchedule] at huv ⊢
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_AC a₁ c₂ huv)
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_BA b₁ a₂ huv)
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_BB b₁ b₂ huv)
    · rw [DepthTwoDAG.toDigraph_adj_BC] at huv
      fin_cases b₁ <;> fin_cases c₂ <;>
        simp [naturalRefutationDAG, naturalRefutationSchedule] at huv ⊢
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_CA c₁ a₂ huv)
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_CB c₁ b₂ huv)
    · exact False.elim (naturalRefutationDAG.toDigraph_adj_CC c₁ c₂ huv)

theorem naturalRefutationSchedule_makespan : naturalRefutationSchedule.makespan = 5 := by
  apply le_antisymm
  · rw [Schedule.makespan_le_iff]
    intro v
    rcases v with a | (b | c)
    · fin_cases a <;> decide
    · fin_cases b <;> decide
    · fin_cases c <;> decide
  · exact naturalRefutationSchedule.le_makespan (Sum.inr (Sum.inr 2))

theorem naturalRefutationSchedule_isOptimal :
    IsOptimal naturalRefutationDAG.toDigraph naturalRefutationSchedule :=
  isOptimal_of_makespan_eq_ceil_half naturalRefutationSchedule_isFeasible
    (by rw [naturalRefutationSchedule_makespan]; decide)

/-- The optimal makespan of `naturalRefutationDAG` is `5`. -/
theorem naturalRefutationDAG_optMakespan :
    optMakespan naturalRefutationDAG.toDigraph = 5 := by
  rw [← naturalRefutationSchedule_isOptimal.makespan_eq_optMakespan,
    naturalRefutationSchedule_makespan]

/-- Every feasible level-ordered schedule of `naturalRefutationDAG` has makespan at least `6`. -/
theorem naturalRefutationDAG_levelOrdered_makespan_ge_six
    {σ : Schedule (Fin 4 ⊕ Fin 3 ⊕ Fin 3)}
    (hσ : IsFeasible naturalRefutationDAG.toDigraph σ)
    (hord : DepthTwoDAG.IsLevelOrdered σ) :
    6 ≤ σ.makespan := by
  by_contra hlt
  have hmk : σ.makespan ≤ 5 := by omega
  have ⟨hAB, _⟩ := DepthTwoDAG.isLevelOrdered_iff.mp hord
  -- Step 1: Every b ∈ B must execute at time ≥ 3 (otherwise A ∪ {b} gives 5 tasks in times {1,2})
  have hB3 : ∀ b : Fin 3, 3 ≤ σ.time (Sum.inr (Sum.inl b)) := by
    intro b
    by_contra hb2
    have hsub : (Finset.univ.image Sum.inl ∪ {Sum.inr (Sum.inl b)} :
        Finset (Fin 4 ⊕ Fin 3 ⊕ Fin 3)) ⊆ σ.atTime 1 ∪ σ.atTime 2 := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
      rw [Finset.mem_union, Schedule.mem_atTime, Schedule.mem_atTime]
      rcases hv with ⟨a, _, rfl⟩ | rfl
      · have hpos := σ.time_pos (Sum.inl a)
        have hle := hAB a b
        omega
      · have hpos := σ.time_pos (Sum.inr (Sum.inl b))
        omega
    have hdisj : Disjoint (Finset.univ.image Sum.inl : Finset (Fin 4 ⊕ Fin 3 ⊕ Fin 3))
        {Sum.inr (Sum.inl b)} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨a, _, h⟩; exact Sum.inl_ne_inr h
    have hcard_lhs : #(Finset.univ.image Sum.inl ∪ {Sum.inr (Sum.inl b)} :
        Finset (Fin 4 ⊕ Fin 3 ⊕ Fin 3)) = 5 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_singleton]
      decide
    have hcard_rhs : #(σ.atTime 1 ∪ σ.atTime 2) ≤ 4 :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add (hσ.card_atTime_le_two 1) (hσ.card_atTime_le_two 2))
    have hle := Finset.card_le_card hsub
    omega
  -- Step 2: Every c ∈ C depends on both b₀ and b₁ (at times ≥ 3), so every c ∈ C has time ≥ 5!
  have hC5 : ∀ c : Fin 3, 5 ≤ σ.time (Sum.inr (Sum.inr c)) := by
    intro c
    have hb0 := hB3 0
    have hb1 := hB3 1
    have h0 := hσ.same_proc_le (u := Sum.inr (Sum.inl 0)) (v := Sum.inr (Sum.inr c))
      ((naturalRefutationDAG.toDigraph_adj_BC 0 c).mpr (Or.inl rfl))
    have h1 := hσ.same_proc_le (u := Sum.inr (Sum.inl 1)) (v := Sum.inr (Sum.inr c))
      ((naturalRefutationDAG.toDigraph_adj_BC 1 c).mpr (Or.inr (Or.inl rfl)))
    by_cases ht : σ.time (Sum.inr (Sum.inl 0)) = 3 ∧ σ.time (Sum.inr (Sum.inl 1)) = 3
    · have hpne : σ.proc (Sum.inr (Sum.inl 0)) ≠ σ.proc (Sum.inr (Sum.inl 1)) := fun hp => by
        have := hσ.injective (Prod.ext (ht.1.trans ht.2.symm) hp)
        cases this
      by_cases hpc : σ.proc (Sum.inr (Sum.inl 0)) = σ.proc (Sum.inr (Sum.inr c))
      · have hne1 : σ.proc (Sum.inr (Sum.inl 1)) ≠ σ.proc (Sum.inr (Sum.inr c)) :=
          fun h => hpne (hpc.trans h.symm)
        have := hσ.diff_proc_le (u := Sum.inr (Sum.inl 1)) (v := Sum.inr (Sum.inr c))
          ((naturalRefutationDAG.toDigraph_adj_BC 1 c).mpr (Or.inr (Or.inl rfl))) hne1
        omega
      · have := hσ.diff_proc_le (u := Sum.inr (Sum.inl 0)) (v := Sum.inr (Sum.inr c))
          ((naturalRefutationDAG.toDigraph_adj_BC 0 c).mpr (Or.inl rfl)) hpc
        omega
    · omega
  -- Step 3: All 3 sinks must execute at time 5, contradicting at most 2 tasks at time 5!
  have hsubC : (Finset.univ.image (fun c : Fin 3 => Sum.inr (Sum.inr c)) :
      Finset (Fin 4 ⊕ Fin 3 ⊕ Fin 3)) ⊆ σ.atTime 5 := by
    intro v hv
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    rw [Schedule.mem_atTime]
    have hge := hC5 c
    have hle := le_trans (σ.le_makespan (Sum.inr (Sum.inr c))) hmk
    omega
  have hcardC : #(Finset.univ.image (fun c : Fin 3 => Sum.inr (Sum.inr c)) :
      Finset (Fin 4 ⊕ Fin 3 ⊕ Fin 3)) = 3 := by decide
  have hle := Finset.card_le_card hsubC
  have htwo := hσ.card_atTime_le_two 5
  omega

/-- **Refutation of Optimal Natural Schedule Existence** (Sections 1–3, Definition 1):
there exists a weakly connected, all-positive-degree depth-two DAG admitting an
optimal schedule (of makespan `5`) yet admitting *no* optimal natural schedule (every level-ordered
schedule has makespan `≥ 6`). Consequently, no algorithm whose output is a natural schedule
(including the Section 3 scheduling algorithm) can solve UET-UCT depth-two scheduling optimally. -/
theorem refute_optimal_natural_schedule_existence :
    ∃ G : DepthTwoDAG (Fin 4) (Fin 3) (Fin 3),
      G.HasAllPositiveDegrees ∧
      G.IsWeaklyConnected ∧
      (∃ σ : Schedule (Fin 4 ⊕ Fin 3 ⊕ Fin 3), IsOptimal G.toDigraph σ) ∧
      ¬ ∃ σ : Schedule (Fin 4 ⊕ Fin 3 ⊕ Fin 3), G.IsNaturalSchedule σ := by
  refine ⟨naturalRefutationDAG, naturalRefutationDAG_hasAllPositiveDegrees,
    naturalRefutationDAG_isWeaklyConnected,
    ⟨naturalRefutationSchedule, naturalRefutationSchedule_isOptimal⟩, ?_⟩
  rintro ⟨σ, hnat⟩
  have ⟨hopt, hord⟩ := DepthTwoDAG.isNaturalSchedule_iff.mp hnat
  have hge := naturalRefutationDAG_levelOrdered_makespan_ge_six hopt.isFeasible hord
  have hle := hopt.makespan_le naturalRefutationSchedule_isFeasible
  rw [naturalRefutationSchedule_makespan] at hle
  omega

/-! ### Refutation 2: Greedy Two-Phase Hinge Optimality Fails Even on Natural DAGs -/

/-- An 8-vertex weakly connected, all-positive-degree depth-two DAG (`|A| = 2`, `|B| = 4 > 3`,
`|C| = 2`) that *does* admit an optimal natural schedule of makespan `4 = ⌈8/2⌉`, yet where an
admissible full vertical hinge `((c₀, c₁), (b₀, b₁))` of `G[B ∪ C]` leaves
`G[A ∪ (B \ {b₀, b₁})] ≅ K_{2,2}` and forces makespan `≥ 5`. -/
def greedyRefutationDAG : DepthTwoDAG (Fin 2) (Fin 4) (Fin 2) where
  edgeAB a b := (b = 0 ∧ a = 0) ∨ (b = 1 ∧ a = 1) ∨ b = 2 ∨ b = 3
  edgeBC b c := ((b = 0 ∨ b = 2) ∧ c = 0) ∨ ((b = 1 ∨ b = 3) ∧ c = 1)
  b_has_pred b := by
    fin_cases b
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩
  c_has_pred c := by
    fin_cases c
    · exact ⟨0, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨Or.inl rfl, rfl⟩⟩

theorem greedyRefutationDAG_hasAllPositiveDegrees :
    greedyRefutationDAG.HasAllPositiveDegrees := by
  rw [DepthTwoDAG.hasAllPositiveDegrees_iff]
  refine ⟨fun _ => ⟨2, Or.inr (Or.inr (Or.inl rfl))⟩, fun b => ?_⟩
  fin_cases b
  · exact ⟨0, Or.inl ⟨Or.inl rfl, rfl⟩⟩
  · exact ⟨1, Or.inr ⟨Or.inl rfl, rfl⟩⟩
  · exact ⟨0, Or.inl ⟨Or.inr rfl, rfl⟩⟩
  · exact ⟨1, Or.inr ⟨Or.inr rfl, rfl⟩⟩

theorem greedyRefutationDAG_isWeaklyConnected :
    greedyRefutationDAG.IsWeaklyConnected := by
  rw [DepthTwoDAG.isWeaklyConnected_iff]
  let R := fun x y : Fin 2 ⊕ Fin 4 ⊕ Fin 2 =>
    greedyRefutationDAG.toDigraph.Adj x y ∨ greedyRefutationDAG.toDigraph.Adj y x
  have hsymm : ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (hstep.elim Or.inr Or.inl) ih
  let root : Fin 2 ⊕ Fin 4 ⊕ Fin 2 := Sum.inr (Sum.inl 2)
  have hreach : ∀ v : Fin 2 ⊕ Fin 4 ⊕ Fin 2, Relation.ReflTransGen R v root := by
    intro v
    rcases v with a | (b | c)
    · exact Relation.ReflTransGen.single
        (Or.inl ((greedyRefutationDAG.toDigraph_adj_AB a 2).mpr (Or.inr (Or.inr (Or.inl rfl)))))
    · fin_cases b
      · have h1 : R (Sum.inr (Sum.inl 0)) (Sum.inl 0) :=
          Or.inr ((greedyRefutationDAG.toDigraph_adj_AB 0 0).mpr (Or.inl ⟨rfl, rfl⟩))
        have h2 : R (Sum.inl 0) root :=
          Or.inl ((greedyRefutationDAG.toDigraph_adj_AB 0 2).mpr (Or.inr (Or.inr (Or.inl rfl))))
        exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
      · have h1 : R (Sum.inr (Sum.inl 1)) (Sum.inl 1) :=
          Or.inr ((greedyRefutationDAG.toDigraph_adj_AB 1 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h2 : R (Sum.inl 1) root :=
          Or.inl ((greedyRefutationDAG.toDigraph_adj_AB 1 2).mpr (Or.inr (Or.inr (Or.inl rfl))))
        exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
      · exact Relation.ReflTransGen.refl
      · have h1 : R (Sum.inr (Sum.inl 3)) (Sum.inl 0) :=
          Or.inr ((greedyRefutationDAG.toDigraph_adj_AB 0 3).mpr (Or.inr (Or.inr (Or.inr rfl))))
        have h2 : R (Sum.inl 0) root :=
          Or.inl ((greedyRefutationDAG.toDigraph_adj_AB 0 2).mpr (Or.inr (Or.inr (Or.inl rfl))))
        exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
    · fin_cases c
      · exact Relation.ReflTransGen.single
          (Or.inr ((greedyRefutationDAG.toDigraph_adj_BC 2 0).mpr (Or.inl ⟨Or.inr rfl, rfl⟩)))
      · have h1 : R (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl 1)) :=
          Or.inr ((greedyRefutationDAG.toDigraph_adj_BC 1 1).mpr (Or.inr ⟨Or.inl rfl, rfl⟩))
        have h2 : R (Sum.inr (Sum.inl 1)) (Sum.inl 1) :=
          Or.inr ((greedyRefutationDAG.toDigraph_adj_AB 1 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h3 : R (Sum.inl 1) root :=
          Or.inl ((greedyRefutationDAG.toDigraph_adj_AB 1 2).mpr (Or.inr (Or.inr (Or.inl rfl))))
        exact Relation.ReflTransGen.head h1
          (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.single h3))
  intro u v
  exact (hreach u).trans (hsymm v root (hreach v))

/-- An optimal natural schedule of `greedyRefutationDAG` with makespan `4 = ⌈8/2⌉` (placing
`(b₀, b₁)` adjacent to `A` and `(b₂, b₃)` adjacent to `C`). -/
def greedyOptimalNaturalSchedule : Schedule (Fin 2 ⊕ Fin 4 ⊕ Fin 2) where
  time
    | Sum.inl 0 => 1
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inl 1) => 2
    | Sum.inr (Sum.inl 2) => 3
    | Sum.inr (Sum.inl 3) => 3
    | Sum.inr (Sum.inr 0) => 4
    | Sum.inr (Sum.inr 1) => 4
  proc
    | Sum.inl 0 => .p1
    | Sum.inl 1 => .p2
    | Sum.inr (Sum.inl 0) => .p1
    | Sum.inr (Sum.inl 1) => .p2
    | Sum.inr (Sum.inl 2) => .p1
    | Sum.inr (Sum.inl 3) => .p2
    | Sum.inr (Sum.inr 0) => .p1
    | Sum.inr (Sum.inr 1) => .p2
  time_pos v := by
    rcases v with a | (b | c)
    · fin_cases a <;> decide
    · fin_cases b <;> decide
    · fin_cases c <;> decide

theorem greedyOptimalNaturalSchedule_isNatural :
    greedyRefutationDAG.IsNaturalSchedule greedyOptimalNaturalSchedule := by
  have hfeas : IsFeasible greedyRefutationDAG.toDigraph greedyOptimalNaturalSchedule := by
    constructor
    · intro u v huv
      rcases u with a₁ | (b₁ | c₁) <;> rcases v with a₂ | (b₂ | c₂) <;>
        first
        | (fin_cases a₁ <;> fin_cases a₂ <;> simp [greedyOptimalNaturalSchedule] at huv ⊢)
        | (fin_cases a₁ <;> fin_cases b₂ <;> simp [greedyOptimalNaturalSchedule] at huv)
        | (fin_cases a₁ <;> fin_cases c₂ <;> simp [greedyOptimalNaturalSchedule] at huv)
        | (fin_cases b₁ <;> fin_cases a₂ <;> simp [greedyOptimalNaturalSchedule] at huv)
        | (fin_cases b₁ <;> fin_cases b₂ <;> simp [greedyOptimalNaturalSchedule] at huv ⊢)
        | (fin_cases b₁ <;> fin_cases c₂ <;> simp [greedyOptimalNaturalSchedule] at huv)
        | (fin_cases c₁ <;> fin_cases a₂ <;> simp [greedyOptimalNaturalSchedule] at huv)
        | (fin_cases c₁ <;> fin_cases b₂ <;> simp [greedyOptimalNaturalSchedule] at huv)
        | (fin_cases c₁ <;> fin_cases c₂ <;> simp [greedyOptimalNaturalSchedule] at huv ⊢)
    · intro u v huv
      rcases u with a₁ | (b₁ | c₁) <;> rcases v with a₂ | (b₂ | c₂)
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_AA a₁ a₂ huv)
      · rw [DepthTwoDAG.toDigraph_adj_AB] at huv
        fin_cases a₁ <;> fin_cases b₂ <;>
          simp [greedyRefutationDAG, greedyOptimalNaturalSchedule] at huv ⊢
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_AC a₁ c₂ huv)
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_BA b₁ a₂ huv)
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_BB b₁ b₂ huv)
      · rw [DepthTwoDAG.toDigraph_adj_BC] at huv
        fin_cases b₁ <;> fin_cases c₂ <;>
          simp [greedyRefutationDAG, greedyOptimalNaturalSchedule] at huv ⊢
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_CA c₁ a₂ huv)
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_CB c₁ b₂ huv)
      · exact False.elim (greedyRefutationDAG.toDigraph_adj_CC c₁ c₂ huv)
  have hmk : greedyOptimalNaturalSchedule.makespan = 4 := by
    apply le_antisymm
    · rw [Schedule.makespan_le_iff]
      intro v; rcases v with a | (b | c)
      · fin_cases a <;> decide
      · fin_cases b <;> decide
      · fin_cases c <;> decide
    · exact greedyOptimalNaturalSchedule.le_makespan (Sum.inr (Sum.inr 0))
  have hopt : IsOptimal greedyRefutationDAG.toDigraph greedyOptimalNaturalSchedule :=
    isOptimal_of_makespan_eq_ceil_half hfeas (by rw [hmk]; decide)
  have hord : DepthTwoDAG.IsLevelOrdered greedyOptimalNaturalSchedule := by
    rw [DepthTwoDAG.isLevelOrdered_iff]
    constructor
    · intro a b; fin_cases a <;> fin_cases b <;> decide
    · intro b c; fin_cases b <;> fin_cases c <;> decide
  exact DepthTwoDAG.isNaturalSchedule_iff.mpr ⟨hopt, hord⟩

/-- **Refutation of Greedy Two-Phase Hinge Selection** (Section 3): on
`greedyRefutationDAG` (which admits an optimal natural schedule of makespan `4`), the pair
`(b₀, b₁)` with `(c₀, c₁)` is an admissible full vertical hinge of `G[B ∪ C]`
(`¬edgeBC b₀ c₁ ∧ ¬edgeBC b₁ c₀`), yet removing `{b₀, b₁}` leaves `{b₂, b₃}` completely connected
to `A`, so *every* feasible schedule placing `{b₀, b₁}` immediately before `C` (at time `T - 1`
with `C` at time `T`) must have makespan `≥ 5`. -/
theorem greedyRefutationDAG_greedy_hinge_suboptimal :
    (¬ greedyRefutationDAG.edgeBC 0 1 ∧ ¬ greedyRefutationDAG.edgeBC 1 0) ∧
    (∀ a : Fin 2, greedyRefutationDAG.edgeAB a 2 ∧ greedyRefutationDAG.edgeAB a 3) ∧
    optMakespan greedyRefutationDAG.toDigraph = 4 ∧
    (∀ σ : Schedule (Fin 2 ⊕ Fin 4 ⊕ Fin 2),
      IsFeasible greedyRefutationDAG.toDigraph σ →
      (∀ c : Fin 2, σ.time (Sum.inr (Sum.inr c)) = σ.makespan) →
      σ.time (Sum.inr (Sum.inl 0)) + 1 = σ.makespan →
      σ.time (Sum.inr (Sum.inl 1)) + 1 = σ.makespan →
      5 ≤ σ.makespan) := by
  refine ⟨by simp [greedyRefutationDAG], fun a => by simp [greedyRefutationDAG], ?_, ?_⟩
  · have hopt := (DepthTwoDAG.isNaturalSchedule_iff.mp greedyOptimalNaturalSchedule_isNatural).1
    rw [← hopt.makespan_eq_optMakespan]
    apply le_antisymm
    · rw [Schedule.makespan_le_iff]
      intro v; rcases v with a | (b | c)
      · fin_cases a <;> decide
      · fin_cases b <;> decide
      · fin_cases c <;> decide
    · exact greedyOptimalNaturalSchedule.le_makespan (Sum.inr (Sum.inr 0))
  · intro σ hσ hC hb0 hb1
    by_contra hlt
    have hmk : σ.makespan ≤ 4 := by omega
    -- Since b₂ depends on both a₀ and a₁ (at times ≥ 1), b₂ must execute at time ≥ 3!
    have hb2_ge3 : 3 ≤ σ.time (Sum.inr (Sum.inl 2)) := by
      have ha0 := σ.time_pos (Sum.inl 0)
      have ha1 := σ.time_pos (Sum.inl 1)
      have h0 := hσ.same_proc_le (u := Sum.inl 0) (v := Sum.inr (Sum.inl 2))
        ((greedyRefutationDAG.toDigraph_adj_AB 0 2).mpr (Or.inr (Or.inr (Or.inl rfl))))
      have h1 := hσ.same_proc_le (u := Sum.inl 1) (v := Sum.inr (Sum.inl 2))
        ((greedyRefutationDAG.toDigraph_adj_AB 1 2).mpr (Or.inr (Or.inr (Or.inl rfl))))
      by_cases ht : σ.time (Sum.inl 0) = 1 ∧ σ.time (Sum.inl 1) = 1
      · have hpne : σ.proc (Sum.inl 0) ≠ σ.proc (Sum.inl 1) := fun hp => by
          have := hσ.injective (Prod.ext (ht.1.trans ht.2.symm) hp)
          cases this
        by_cases hpb : σ.proc (Sum.inl 0) = σ.proc (Sum.inr (Sum.inl 2))
        · have hne1 : σ.proc (Sum.inl 1) ≠ σ.proc (Sum.inr (Sum.inl 2)) :=
            fun h => hpne (hpb.trans h.symm)
          have := hσ.diff_proc_le (u := Sum.inl 1) (v := Sum.inr (Sum.inl 2))
            ((greedyRefutationDAG.toDigraph_adj_AB 1 2).mpr (Or.inr (Or.inr (Or.inl rfl)))) hne1
          omega
        · have := hσ.diff_proc_le (u := Sum.inl 0) (v := Sum.inr (Sum.inl 2))
            ((greedyRefutationDAG.toDigraph_adj_AB 0 2).mpr (Or.inr (Or.inr (Or.inl rfl)))) hpb
          omega
      · omega
    -- Also b₂ → c₀ forces t(b₂) + 1 ≤ t(c₀) = σ.makespan ≤ 4, so t(b₂) = 3 and σ.makespan = 4!
    have hb2_lt : σ.time (Sum.inr (Sum.inl 2)) + 1 ≤ σ.time (Sum.inr (Sum.inr 0)) :=
      hσ.same_proc_le (u := Sum.inr (Sum.inl 2)) (v := Sum.inr (Sum.inr 0))
        ((greedyRefutationDAG.toDigraph_adj_BC 2 0).mpr (Or.inl ⟨Or.inr rfl, rfl⟩))
    have hc0 := hC 0
    have hmk4 : σ.makespan = 4 := by omega
    -- Now b₀, b₁, b₂ ALL execute at time 3, contradicting #(σ.atTime 3) ≤ 2!
    have hsub : ({Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 2)} :
        Finset (Fin 2 ⊕ Fin 4 ⊕ Fin 2)) ⊆ σ.atTime 3 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Schedule.mem_atTime]
      rcases hv with rfl | rfl | rfl <;> omega
    have hcard : #({Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 2)} :
        Finset (Fin 2 ⊕ Fin 4 ⊕ Fin 2)) = 3 := by decide
    have hle := Finset.card_le_card hsub
    have htwo := hσ.card_atTime_le_two 3
    omega

/-! ### Non-vacuity witness for `DepthTwoDAG.IsNaturalSchedule` -/

/-- Joint non-vacuity witness: `DepthTwoDAG.IsNaturalSchedule` is inhabited on a weakly connected,
all-positive-degree depth-two DAG (`greedyRefutationDAG`). -/
theorem exists_depthTwo_with_naturalSchedule :
    ∃ (G : DepthTwoDAG (Fin 2) (Fin 4) (Fin 2)) (σ : Schedule (Fin 2 ⊕ Fin 4 ⊕ Fin 2)),
      G.HasAllPositiveDegrees ∧ G.IsWeaklyConnected ∧ G.IsNaturalSchedule σ :=
  ⟨greedyRefutationDAG, greedyOptimalNaturalSchedule,
    greedyRefutationDAG_hasAllPositiveDegrees, greedyRefutationDAG_isWeaklyConnected,
    greedyOptimalNaturalSchedule_isNatural⟩

end Papers.arxiv_2203_15726
