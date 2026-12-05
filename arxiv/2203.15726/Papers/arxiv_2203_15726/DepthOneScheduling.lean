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

public import Papers.arxiv_2203_15726.DepthOneCombinatorics
import Mathlib.Tactic.Push

/-!
# Depth-One Bipartite Scheduling: Level-Ordering, Constructions, and Lower Bounds

This module proves the structural scheduling theorems for depth-one bipartite DAGs
`G = (B ∪ W, E)` used in Section 3 of Quaddoura and Samara (`arXiv:2203.15726`):

## Main results

* `Papers.arxiv_2203_15726.BipartiteDAG.exists_levelOrdered_same_makespan` and
  `Papers.arxiv_2203_15726.BipartiteDAG.exists_revLevelOrdered_makespan_le`: every feasible
  schedule of a depth-one bipartite DAG can be transformed into a level-ordered (or reverse
  level-ordered) schedule of identical makespan via adjacent-inversion swaps.
* `Papers.arxiv_2203_15726.BipartiteDAG.exists_feasible_makespan_le_ceil_half_add_one`:
  every depth-one bipartite DAG admits a feasible schedule of makespan `≤ ⌈(|B| + |W|)/2⌉ + 1`.
* `Papers.arxiv_2203_15726.BipartiteDAG.exists_tight_of_even_verticalFullHinge`,
  `Papers.arxiv_2203_15726.BipartiteDAG.exists_tight_of_odd_sum_not_complete`,
  `Papers.arxiv_2203_15726.BipartiteDAG.exists_tight_of_odd_horizontalFullHinge`,
  `Papers.arxiv_2203_15726.BipartiteDAG.exists_tight_of_cardW_one`,
  `Papers.arxiv_2203_15726.BipartiteDAG.exists_tight_of_cardB_one`,
  `Papers.arxiv_2203_15726.BipartiteDAG.exists_tight_of_card_one_one`: constructive tight
  schedules achieving `⌈(|B| + |W|)/2⌉`.
* `Papers.arxiv_2203_15726.BipartiteDAG.complete_makespan_ge`,
  `Papers.arxiv_2203_15726.BipartiteDAG.hasVerticalFullHinge_of_tight_even_even`,
  `Papers.arxiv_2203_15726.BipartiteDAG.tight_odd_odd_structure`: matching exact lower bounds.

## References

* Ruzayn Quaddoura and Gassan Samara, *Scheduling UET-UCT DAGs of Depth Two on Two Processors*,
  `arXiv:2203.15726` (2022), Section 3.
* Ruzayn Quaddoura, *An O(n) Time Algorithm for Scheduling UET-UCT of Bipartite Digraphs of Depth
  One on Two Processors*, American Journal of Operations Research **6** (2016), 75–80.
-/

public section

namespace Papers.arxiv_2203_15726

open Finset

/-! ### Slot encoding and finite-type index placement helpers -/

private def slotTime (k : ℕ) : ℕ := k / 2 + 1

private def slotProc (k : ℕ) : Processor := if k % 2 = 0 then .p1 else .p2

private theorem slotProc_ne_iff {k₁ k₂ : ℕ} :
    slotProc k₁ ≠ slotProc k₂ ↔ k₁ % 2 ≠ k₂ % 2 := by
  simp only [slotProc]
  split_ifs with h1 h2 <;> constructor <;> intro h <;> first | omega | exact (h rfl).elim | decide

private theorem slot_injective {k₁ k₂ : ℕ}
    (ht : slotTime k₁ = slotTime k₂) (hp : slotProc k₁ = slotProc k₂) : k₁ = k₂ := by
  simp only [slotTime, slotProc] at ht hp
  split_ifs at hp with h1 h2 <;> omega

private theorem slotTime_pos (k : ℕ) : 1 ≤ slotTime k := by
  simp [slotTime]

private theorem equivFin_at_idx {X : Type*} [Fintype X] (x : X) (i : Fin (Fintype.card X)) :
    ∃ e : X ≃ Fin (Fintype.card X), e x = i := by
  classical
  let e₀ := Fintype.equivFin X
  exact ⟨e₀.trans (Equiv.swap (e₀ x) i), by simp⟩

private theorem equivFin_at_two_idx {X : Type*} [Fintype X] {x₁ x₂ : X} (hx : x₁ ≠ x₂)
    {i₁ i₂ : Fin (Fintype.card X)} (hi : i₁ ≠ i₂) :
    ∃ e : X ≃ Fin (Fintype.card X), e x₁ = i₁ ∧ e x₂ = i₂ := by
  classical
  let e₀ := Fintype.equivFin X
  let e₁ := e₀.trans (Equiv.swap (e₀ x₁) i₁)
  have h1 : e₁ x₁ = i₁ := by simp [e₁]
  have hne : e₁ x₂ ≠ i₁ := fun h => hx (e₁.injective (h.trans h1.symm)).symm
  let e₂ := e₁.trans (Equiv.swap (e₁ x₂) i₂)
  refine ⟨e₂, ?_, by simp [e₂]⟩
  simp only [e₂, Equiv.trans_apply, h1]
  exact Equiv.swap_apply_of_ne_of_ne hne.symm hi

namespace BipartiteDAG

/-! ### Level-ordered optimality for depth-one bipartite DAGs -/

private noncomputable def swapBW {B W : Type*} (σ : Schedule (B ⊕ W)) (b : B) (w : W) :
    Schedule (B ⊕ W) := by
  classical
  exact
    { time := fun v =>
        if v = Sum.inl b then σ.time (Sum.inr w)
        else if v = Sum.inr w then σ.time (Sum.inl b)
        else σ.time v
      proc := fun v =>
        if v = Sum.inl b then σ.proc (Sum.inr w)
        else if v = Sum.inr w then σ.proc (Sum.inl b)
        else σ.proc v
      time_pos := fun v => by
        split_ifs
        · exact σ.time_pos (Sum.inr w)
        · exact σ.time_pos (Sum.inl b)
        · exact σ.time_pos v }

private theorem swapBW_isFeasible {B W : Type*} {G : BipartiteDAG B W} {σ : Schedule (B ⊕ W)}
    (hσ : IsFeasible G.toDigraph σ) {b : B} {w : W}
    (hlt : σ.time (Sum.inr w) < σ.time (Sum.inl b)) :
    IsFeasible G.toDigraph (swapBW σ b w) := by
  classical
  have hswap_eq : ∀ v : B ⊕ W,
      ((swapBW σ b w).time v, (swapBW σ b w).proc v) =
        (σ.time (Equiv.swap (Sum.inl b) (Sum.inr w) v),
         σ.proc (Equiv.swap (Sum.inl b) (Sum.inr w) v)) := by
    intro v
    simp only [swapBW]
    by_cases h1 : v = Sum.inl b
    · subst h1; simp
    · by_cases h2 : v = Sum.inr w
      · subst h2; simp [h1]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  constructor
  · intro u v huv
    dsimp only at huv
    rw [hswap_eq u, hswap_eq v] at huv
    exact (Equiv.swap (Sum.inl b) (Sum.inr w)).injective (hσ.injective huv)
  · intro u v huv
    rcases u with b' | w' <;> rcases v with b'' | w''
    · exact False.elim (G.toDigraph_adj_inl_inl b' b'' huv)
    · have horig_same := hσ.same_proc_le huv
      have hbw_ne : ¬ (b' = b ∧ w'' = w) := by
        rintro ⟨rfl, rfl⟩
        omega
      simp only [swapBW]
      by_cases hb : b' = b
      · subst hb
        have hw : w'' ≠ w := fun h => hbw_ne ⟨rfl, h⟩
        simp only [↓reduceIte, reduceCtorEq, Sum.inr.injEq, hw]
        constructor
        · intro _; omega
        · intro _
          by_cases horig_p : σ.proc (Sum.inl b') = σ.proc (Sum.inr w'')
          · omega
          · have h2 := hσ.diff_proc_le huv horig_p
            omega
      · by_cases hw : w'' = w
        · subst hw
          simp only [Sum.inl.injEq, hb, ↓reduceIte, reduceCtorEq]
          constructor <;> intro _ <;> omega
        · simp only [Sum.inl.injEq, hb, ↓reduceIte, reduceCtorEq, Sum.inr.injEq, hw]
          exact hσ.prec_delay huv
    · exact False.elim (G.toDigraph_adj_inr_inl w' b'' huv)
    · exact False.elim (G.toDigraph_adj_inr_inr w' w'' huv)

private theorem swapBW_makespan {B W : Type*} [Fintype B] [Fintype W]
    (σ : Schedule (B ⊕ W)) (b : B) (w : W) :
    (swapBW σ b w).makespan = σ.makespan := by
  classical
  apply le_antisymm
  · rw [Schedule.makespan_le_iff]
    intro v
    simp only [swapBW]
    split_ifs
    · exact σ.le_makespan (Sum.inr w)
    · exact σ.le_makespan (Sum.inl b)
    · exact σ.le_makespan v
  · rw [Schedule.makespan_le_iff]
    intro v
    by_cases h1 : v = Sum.inl b
    · subst h1
      simpa [swapBW] using (swapBW σ b w).le_makespan (Sum.inr w)
    · by_cases h2 : v = Sum.inr w
      · subst h2
        simpa [swapBW] using (swapBW σ b w).le_makespan (Sum.inl b)
      · simpa [swapBW, h1, h2] using (swapBW σ b w).le_makespan v

private theorem swapBW_sum_lt {B W : Type*} [Fintype B]
    (σ : Schedule (B ⊕ W)) {b : B} {w : W}
    (hlt : σ.time (Sum.inr w) < σ.time (Sum.inl b)) :
    ∑ b' : B, (swapBW σ b w).time (Sum.inl b') < ∑ b' : B, σ.time (Sum.inl b') := by
  classical
  refine Finset.sum_lt_sum ?_ ⟨b, Finset.mem_univ b, by simp [swapBW, hlt]⟩
  intro b' _
  by_cases h : b' = b
  · subst h; simp [swapBW]; omega
  · simp [swapBW, h]

/-- Every feasible schedule of a depth-one bipartite DAG can be transformed into a feasible
level-ordered schedule (`∀ b w, t(b) ≤ t(w)`) with the exact same makespan. -/
theorem exists_levelOrdered_same_makespan {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) {σ : Schedule (B ⊕ W)} (hσ : IsFeasible G.toDigraph σ) :
    ∃ τ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph τ ∧ IsLevelOrdered τ ∧ τ.makespan = σ.makespan := by
  suffices h : ∀ n : ℕ, ∀ σ : Schedule (B ⊕ W),
      ∑ b : B, σ.time (Sum.inl b) = n → IsFeasible G.toDigraph σ →
      ∃ τ : Schedule (B ⊕ W),
        IsFeasible G.toDigraph τ ∧ IsLevelOrdered τ ∧ τ.makespan = σ.makespan from
    h _ σ rfl hσ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hsum hfeas
    by_cases hord : IsLevelOrdered σ
    · exact ⟨σ, hfeas, hord, rfl⟩
    · rw [isLevelOrdered_iff] at hord
      push Not at hord
      obtain ⟨b, w, hlt⟩ := hord
      have hsum_lt := swapBW_sum_lt σ hlt
      obtain ⟨τ, hτf, hτo, hτm⟩ :=
        ih _ (hsum ▸ hsum_lt) (swapBW σ b w) rfl (swapBW_isFeasible hfeas hlt)
      exact ⟨τ, hτf, hτo, hτm.trans (swapBW_makespan σ b w)⟩

/-- Reverse-time version: every feasible schedule of `G` with makespan `≤ T` yields a feasible
reverse-level-ordered schedule of `reverseDigraph G.toDigraph` (`∀ w b, t(w) ≤ t(b)`) with
makespan `≤ T`. -/
theorem exists_revLevelOrdered_makespan_le {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) {σ : Schedule (B ⊕ W)} (hσ : IsFeasible G.toDigraph σ)
    {T : ℕ} (hT : σ.makespan ≤ T) :
    ∃ ρ : Schedule (B ⊕ W),
      IsFeasible (reverseDigraph G.toDigraph) ρ ∧ IsRevLevelOrdered ρ ∧ ρ.makespan ≤ T := by
  obtain ⟨τ, hτf, hτo, hτm⟩ := G.exists_levelOrdered_same_makespan hσ
  have hτT : τ.makespan ≤ T := hτm.symm ▸ hT
  refine ⟨τ.reverse T, hτf.reverse hτT, ?_, Schedule.reverse_makespan_le hτT⟩
  rw [isRevLevelOrdered_iff]
  intro w b
  have hb := le_trans (τ.le_makespan (Sum.inl b)) hτT
  have hw := le_trans (τ.le_makespan (Sum.inr w)) hτT
  rw [Schedule.reverse_time_of_le hw, Schedule.reverse_time_of_le hb]
  have hbw := isLevelOrdered_iff.mp hτo b w
  omega

/-! ### Constructive reverse-time depth-one schedules -/

private theorem reverse_feasible_of_slot {B W : Type*} {G : BipartiteDAG B W}
    (idx : B ⊕ W → ℕ) (hinj : Function.Injective idx)
    (hprec : ∀ (b : B) (w : W), G.edge b w →
      (idx (Sum.inr w) / 2 + 1 ≤ idx (Sum.inl b) / 2) ∧
      (idx (Sum.inr w) % 2 ≠ idx (Sum.inl b) % 2 →
        idx (Sum.inr w) / 2 + 2 ≤ idx (Sum.inl b) / 2)) :
    IsFeasible (reverseDigraph G.toDigraph)
      ⟨fun v => slotTime (idx v), fun v => slotProc (idx v), fun v => slotTime_pos (idx v)⟩ where
  injective u v huv :=
    hinj (slot_injective (congrArg Prod.fst huv) (congrArg Prod.snd huv))
  prec_delay u v huv := by
    rw [reverseDigraph_adj] at huv
    rcases u with b | w <;> rcases v with b' | w'
    · exact False.elim (G.toDigraph_adj_inl_inl b' b huv)
    · exact False.elim (G.toDigraph_adj_inr_inl w' b huv)
    · have ⟨h1, h2⟩ := hprec b' w ((G.toDigraph_adj_inl_inr b' w).mp huv)
      refine ⟨fun _ => by simp only [slotTime]; omega, fun hne => ?_⟩
      have hm := slotProc_ne_iff.mp hne
      have := h2 hm
      simp only [slotTime]; omega
    · exact False.elim (G.toDigraph_adj_inr_inr w' w huv)

private theorem exists_tight_of_rev_slot {B W : Type*} [Fintype B] [Fintype W]
    {G : BipartiteDAG B W} (idx : B ⊕ W → ℕ) (hinj : Function.Injective idx)
    (hprec : ∀ (b : B) (w : W), G.edge b w →
      (idx (Sum.inr w) / 2 + 1 ≤ idx (Sum.inl b) / 2) ∧
      (idx (Sum.inr w) % 2 ≠ idx (Sum.inl b) % 2 →
        idx (Sum.inr w) / 2 + 2 ≤ idx (Sum.inl b) / 2))
    (hbound : ∀ v : B ⊕ W, slotTime (idx v) ≤ (Fintype.card B + Fintype.card W + 1) / 2) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  let T := (Fintype.card B + Fintype.card W + 1) / 2
  let ρ : Schedule (B ⊕ W) :=
    ⟨fun v => slotTime (idx v), fun v => slotProc (idx v), fun v => slotTime_pos (idx v)⟩
  have hρ := reverse_feasible_of_slot idx hinj hprec
  have hT : ρ.makespan ≤ T := Schedule.makespan_le_iff.mpr hbound
  let σ := ρ.reverse T
  have hσ : IsFeasible G.toDigraph σ := by
    simpa [reverseDigraph_reverseDigraph] using hρ.reverse hT
  have hle : σ.makespan ≤ T := Schedule.reverse_makespan_le hT
  have hge : T ≤ σ.makespan := by
    simpa [Fintype.card_sum, T] using hσ.ceil_half_le_makespan
  exact ⟨σ, hσ, le_antisymm hle hge⟩

/-- Universal feasible schedule for ANY depth-one bipartite DAG with makespan
`≤ (|B| + |W| + 1) / 2 + 1` (even when `G` is complete bipartite). -/
theorem exists_feasible_makespan_le_ceil_half_add_one {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan ≤ (Fintype.card B + Fintype.card W + 1) / 2 + 1 := by
  classical
  let nB := Fintype.card B
  let nW := Fintype.card W
  let eW := Fintype.equivFin W
  let eB := Fintype.equivFin B
  let idx : B ⊕ W → ℕ
    | Sum.inr w => (eW w).val
    | Sum.inl b =>
        if nW % 2 = 0 then nW + 2 + (eB b).val
        else if (eB b).val = 0 then nW + 1
        else nW + 2 + (eB b).val
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with b₁ | w₁ <;> rcases v with b₂ | w₂
    · simp only [idx] at huv
      split_ifs at huv with h1 h2 h3 <;>
        exact congrArg Sum.inl (eB.injective (Fin.ext (by omega)))
    · simp only [idx] at huv
      have hw := (eW w₂).isLt
      split_ifs at huv <;> omega
    · simp only [idx] at huv
      have hw := (eW w₁).isLt
      split_ifs at huv <;> omega
    · exact congrArg Sum.inr (eW.injective (Fin.ext huv))
  have hprec : ∀ (b : B) (w : W), G.edge b w →
      (idx (Sum.inr w) / 2 + 1 ≤ idx (Sum.inl b) / 2) ∧
      (idx (Sum.inr w) % 2 ≠ idx (Sum.inl b) % 2 →
        idx (Sum.inr w) / 2 + 2 ≤ idx (Sum.inl b) / 2) := by
    intro b w _
    have hw := (eW w).isLt
    simp only [idx]
    split_ifs <;> constructor <;> omega
  let ρ : Schedule (B ⊕ W) :=
    ⟨fun v => slotTime (idx v), fun v => slotProc (idx v), fun v => slotTime_pos (idx v)⟩
  have hρ : IsFeasible (reverseDigraph G.toDigraph) ρ := reverse_feasible_of_slot idx hinj hprec
  have hT : ρ.makespan ≤ (nB + nW + 1) / 2 + 1 := by
    rw [Schedule.makespan_le_iff]
    intro v
    rcases v with b | w
    · have hb := (eB b).isLt
      simp only [ρ, idx, slotTime]
      split_ifs <;> omega
    · have hw := (eW w).isLt
      simp only [ρ, idx, slotTime]
      omega
  refine ⟨ρ.reverse ((nB + nW + 1) / 2 + 1), ?_, Schedule.reverse_makespan_le hT⟩
  simpa [reverseDigraph_reverseDigraph] using hρ.reverse hT

/-- Every finite depth-one bipartite DAG admits at least one feasible schedule. -/
theorem exists_isFeasible {B W : Type*} [Finite B] [Finite W] (G : BipartiteDAG B W) :
    ∃ σ : Schedule (B ⊕ W), IsFeasible G.toDigraph σ := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite W
  obtain ⟨σ, hσ, _⟩ := G.exists_feasible_makespan_le_ceil_half_add_one
  exact ⟨σ, hσ⟩

/-- Optimal makespan of any depth-one bipartite DAG is at most `⌈(|B| + |W|)/2⌉ + 1`. -/
theorem optMakespan_le_ceil_half_add_one {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) :
    optMakespan G.toDigraph ≤ (Fintype.card B + Fintype.card W + 1) / 2 + 1 := by
  obtain ⟨σ, hσ, hle⟩ := G.exists_feasible_makespan_le_ceil_half_add_one
  exact le_trans (optMakespan_le_makespan hσ) hle

/-- Optimal makespan of any depth-one bipartite DAG is at least `⌈(|B| + |W|)/2⌉`. -/
theorem ceil_half_le_optMakespan {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) :
    (Fintype.card B + Fintype.card W + 1) / 2 ≤ optMakespan G.toDigraph := by
  refine le_optMakespan_of_forall G.exists_isFeasible fun σ hσ => ?_
  simpa [Fintype.card_sum] using hσ.ceil_half_le_makespan

/-- Constructive tight schedule (`C_max = ⌈(|B| + |W|)/2⌉`) when `|W|` is even and `G` has a
full vertical hinge (`HasVerticalFullHinge`). -/
theorem exists_tight_of_even_verticalFullHinge {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hWeven : Even (Fintype.card W)) (hfull : G.HasVerticalFullHinge) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  obtain ⟨w₁, w₂, b₁, b₂, hwne, hbne, h12, h21⟩ := hasVerticalFullHinge_iff.mp hfull
  let nB := Fintype.card B
  let nW := Fintype.card W
  have hnW2 : 2 ≤ nW := by
    have hlt : 1 < #(Finset.univ : Finset W) :=
      Finset.one_lt_card.mpr ⟨w₁, Finset.mem_univ w₁, w₂, Finset.mem_univ w₂, hwne⟩
    have : 1 < nW := by simpa [nW] using hlt
    omega
  have hnB2 : 2 ≤ nB := by
    have hlt : 1 < #(Finset.univ : Finset B) :=
      Finset.one_lt_card.mpr ⟨b₁, Finset.mem_univ b₁, b₂, Finset.mem_univ b₂, hbne⟩
    have : 1 < nB := by simpa [nB] using hlt
    omega
  have hmod : nW % 2 = 0 := Nat.even_iff.mp hWeven
  obtain ⟨eW, heW1, heW2⟩ := equivFin_at_two_idx hwne
    (i₁ := ⟨nW - 2, by omega⟩) (i₂ := ⟨nW - 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
  obtain ⟨eB, heB1, heB2⟩ := equivFin_at_two_idx hbne
    (i₁ := ⟨0, by omega⟩) (i₂ := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
  let idx : B ⊕ W → ℕ
    | Sum.inr w => (eW w).val
    | Sum.inl b => nW + (eB b).val
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with b | w <;> rcases v with b' | w'
    · exact congrArg Sum.inl (eB.injective (Fin.ext (by simp [idx] at huv; omega)))
    · have := (eW w').isLt; simp [idx] at huv; omega
    · have := (eW w).isLt; simp [idx] at huv; omega
    · exact congrArg Sum.inr (eW.injective (Fin.ext huv))
  refine exists_tight_of_rev_slot idx hinj ?_ ?_
  · intro b w hedge
    have hw := (eW w).isLt
    simp only [idx]
    constructor
    · omega
    · intro hne
      by_cases hbw : nW - 2 ≤ (eW w).val ∧ (eB b).val ≤ 1
      · rcases hbw with ⟨hwge, hble⟩
        have hwcase : (eW w).val = nW - 2 ∨ (eW w).val = nW - 1 := by omega
        have hbcase : (eB b).val = 0 ∨ (eB b).val = 1 := by omega
        rcases hwcase with hw1 | hw2 <;> rcases hbcase with hb1 | hb2
        · omega
        · have hw' : w = w₁ := eW.injective (Fin.ext (by rw [heW1]; exact hw1))
          have hb' : b = b₂ := eB.injective (Fin.ext (by rw [heB2]; exact hb2))
          subst hw'; subst hb'; exact False.elim (h21 hedge)
        · have hw' : w = w₂ := eW.injective (Fin.ext (by rw [heW2]; exact hw2))
          have hb' : b = b₁ := eB.injective (Fin.ext (by rw [heB1]; exact hb1))
          subst hw'; subst hb'; exact False.elim (h12 hedge)
        · omega
      · omega
  · intro v
    rcases v with b | w
    · have hb := (eB b).isLt; simp [idx, slotTime]; omega
    · have hw := (eW w).isLt; simp [idx, slotTime]; omega

/-- Constructive tight schedule when `|B| + |W|` is odd and `G` is not complete bipartite. -/
theorem exists_tight_of_odd_sum_not_complete {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hodd : Odd (Fintype.card B + Fintype.card W))
    (hnc : ¬ G.IsComplete) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  obtain ⟨b₀, w₀, hbw0⟩ := BipartiteDAG.not_isComplete_iff.mp hnc
  let nB := Fintype.card B
  let nW := Fintype.card W
  have hnB : 1 ≤ nB := Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hnW : 1 ≤ nW := Fintype.card_pos_iff.mpr ⟨w₀⟩
  have hsum_mod : (nB + nW) % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨eW, heW0⟩ := equivFin_at_idx w₀ ⟨nW - 1, by omega⟩
  obtain ⟨eB, heB0⟩ := equivFin_at_idx b₀ ⟨0, by omega⟩
  let idx : B ⊕ W → ℕ
    | Sum.inr w => (eW w).val
    | Sum.inl b =>
        if nW % 2 = 0 then
          if (eB b).val = 0 then nW else nW + 1 + (eB b).val
        else
          if (eB b).val = 0 then nW + 2
          else if (eB b).val = 1 then nW + 1
          else nW + 1 + (eB b).val
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with b₁ | w₁ <;> rcases v with b₂ | w₂
    · simp only [idx] at huv
      split_ifs at huv with h1 h2 h3 h4 h5 <;>
        exact congrArg Sum.inl (eB.injective (Fin.ext (by omega)))
    · have := (eW w₂).isLt; simp only [idx] at huv; split_ifs at huv <;> omega
    · have := (eW w₁).isLt; simp only [idx] at huv; split_ifs at huv <;> omega
    · exact congrArg Sum.inr (eW.injective (Fin.ext huv))
  refine exists_tight_of_rev_slot idx hinj ?_ ?_
  · intro b w hedge
    have hw := (eW w).isLt
    simp only [idx]
    split_ifs with hWe hb0 hb1
    · constructor
      · omega
      · intro hne
        by_cases hwlast : (eW w).val = nW - 1
        · have hb' : b = b₀ := eB.injective (Fin.ext (by rw [heB0]; exact hb0))
          have hw' : w = w₀ := eW.injective (Fin.ext (by rw [heW0]; exact hwlast))
          subst hb'; subst hw'; exact False.elim (hbw0 hedge)
        · omega
    · constructor <;> omega
    · constructor
      · omega
      · intro _
        by_cases hwlast : (eW w).val = nW - 1
        · have hb' : b = b₀ := eB.injective (Fin.ext (by rw [heB0]; exact hb1))
          have hw' : w = w₀ := eW.injective (Fin.ext (by rw [heW0]; exact hwlast))
          subst hb'; subst hw'; exact False.elim (hbw0 hedge)
        · omega
    · constructor <;> omega
    · constructor <;> omega
  · intro v
    rcases v with b | w
    · have hb := (eB b).isLt
      simp only [idx, slotTime]
      split_ifs <;> omega
    · have hw := (eW w).isLt
      simp only [idx, slotTime]
      omega

/-- Constructive tight schedule when `|W| ≥ 3` is odd and `G` has a full horizontal hinge
(`HasHorizontalFullHinge`). -/
theorem exists_tight_of_odd_horizontalFullHinge {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hWodd : Odd (Fintype.card W)) (hW3 : 3 ≤ Fintype.card W)
    (hfull : G.HasHorizontalFullHinge) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  obtain ⟨w₁, w₂, b₁, b₂, hwne, hbne, h11, h12, h22⟩ := hasHorizontalFullHinge_iff.mp hfull
  let nB := Fintype.card B
  let nW := Fintype.card W
  have hnB2 : 2 ≤ nB := by
    have hlt : 1 < #(Finset.univ : Finset B) :=
      Finset.one_lt_card.mpr ⟨b₁, Finset.mem_univ b₁, b₂, Finset.mem_univ b₂, hbne⟩
    have : 1 < nB := by simpa [nB] using hlt
    omega
  have hWmod : nW % 2 = 1 := Nat.odd_iff.mp hWodd
  obtain ⟨eW, heW1, heW2⟩ := equivFin_at_two_idx hwne
    (i₁ := ⟨nW - 3, by omega⟩) (i₂ := ⟨nW - 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
  obtain ⟨eB, heB1, heB2⟩ := equivFin_at_two_idx hbne
    (i₁ := ⟨0, by omega⟩) (i₂ := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
  let idx : B ⊕ W → ℕ
    | Sum.inr w => (eW w).val
    | Sum.inl b =>
        if (eB b).val = 0 then nW
        else if (eB b).val = 1 then if nB = 2 then nW + 1 else nW + 2
        else if (eB b).val = 2 then nW + 1
        else nW + (eB b).val
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with b | w <;> rcases v with b' | w'
    · simp only [idx] at huv
      split_ifs at huv with h1 h2 h3 h4 h5 h6 h7 h8 <;>
        exact congrArg Sum.inl (eB.injective (Fin.ext (by omega)))
    · have := (eW w').isLt; simp only [idx] at huv; split_ifs at huv <;> omega
    · have := (eW w).isLt; simp only [idx] at huv; split_ifs at huv <;> omega
    · exact congrArg Sum.inr (eW.injective (Fin.ext huv))
  refine exists_tight_of_rev_slot idx hinj ?_ ?_
  · intro b w hedge
    have hw := (eW w).isLt
    simp only [idx]
    split_ifs with hb0 hb1 hnB_eq hb2
    · have hb' : b = b₁ := eB.injective (Fin.ext (by rw [heB1]; exact hb0))
      subst hb'
      by_cases hw_last : (eW w).val = nW - 1
      · have hw' : w = w₂ := eW.injective (Fin.ext (by rw [heW2]; exact hw_last))
        subst hw'; exact False.elim (h12 hedge)
      · by_cases hw_prev : (eW w).val = nW - 3
        · have hw' : w = w₁ := eW.injective (Fin.ext (by rw [heW1]; exact hw_prev))
          subst hw'; exact False.elim (h11 hedge)
        · constructor <;> omega
    · constructor <;> omega
    · have hb' : b = b₂ := eB.injective (Fin.ext (by rw [heB2]; exact hb1))
      subst hb'
      by_cases hw_last : (eW w).val = nW - 1
      · have hw' : w = w₂ := eW.injective (Fin.ext (by rw [heW2]; exact hw_last))
        subst hw'; exact False.elim (h22 hedge)
      · constructor <;> omega
    · constructor <;> omega
    · constructor <;> omega
  · intro v
    rcases v with b | w
    · have hb := (eB b).isLt
      simp only [idx, slotTime]
      split_ifs <;> omega
    · have hw := (eW w).isLt
      simp only [idx, slotTime]
      omega

/-- Constructive tight schedule when `|W| = 1`, `|B| ≥ 3`, and the unique sink has at least two
non-neighbors in `B`. -/
theorem exists_tight_of_cardW_one {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hW1 : Fintype.card W = 1) (hB3 : 3 ≤ Fintype.card B)
    (hnon : ∃ (w : W) (b₁ b₂ : B), b₁ ≠ b₂ ∧ ¬ G.edge b₁ w ∧ ¬ G.edge b₂ w) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  obtain ⟨w₀, b₁, b₂, hbne, h1, h2⟩ := hnon
  let nB := Fintype.card B
  have huniqW : ∀ w : W, w = w₀ := by
    intro w
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim w w₀
  obtain ⟨eB, heB1, heB2⟩ := equivFin_at_two_idx hbne
    (i₁ := ⟨0, by omega⟩) (i₂ := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
  let idx : B ⊕ W → ℕ
    | Sum.inr _ => 0
    | Sum.inl b =>
        if (eB b).val = 0 then 1
        else if (eB b).val = 1 then 3
        else if (eB b).val = 2 then 2
        else 1 + (eB b).val
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with b | w <;> rcases v with b' | w'
    · simp only [idx] at huv
      split_ifs at huv with h1' h2' h3' h4' h5' h6' <;>
        exact congrArg Sum.inl (eB.injective (Fin.ext (by omega)))
    · simp only [idx] at huv; split_ifs at huv; omega
    · simp only [idx] at huv; split_ifs at huv; omega
    · exact congrArg Sum.inr ((huniqW w).trans (huniqW w').symm)
  refine exists_tight_of_rev_slot idx hinj ?_ ?_
  · intro b w hedge
    rw [huniqW w] at hedge
    simp only [idx]
    split_ifs with hb0 hb1 hb2
    · have hb' : b = b₁ := eB.injective (Fin.ext (by rw [heB1]; exact hb0))
      subst hb'; exact False.elim (h1 hedge)
    · have hb' : b = b₂ := eB.injective (Fin.ext (by rw [heB2]; exact hb1))
      subst hb'; exact False.elim (h2 hedge)
    · constructor <;> omega
    · constructor <;> omega
  · intro v
    rcases v with b | w
    · have hb := (eB b).isLt
      simp only [idx, slotTime]
      split_ifs <;> omega
    · simp only [idx, slotTime]; omega

/-- Constructive tight schedule when `|B| = 1`, `|W| ≥ 3` is odd, and the unique source has at
least two non-neighbors in `W`. -/
theorem exists_tight_of_cardB_one {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hB1 : Fintype.card B = 1) (hWodd : Odd (Fintype.card W))
    (hW3 : 3 ≤ Fintype.card W)
    (hnon : ∃ (b : B) (w₁ w₂ : W), w₁ ≠ w₂ ∧ ¬ G.edge b w₁ ∧ ¬ G.edge b w₂) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  obtain ⟨b₀, w₁, w₂, hwne, h1, h2⟩ := hnon
  let nW := Fintype.card W
  have hWmod : nW % 2 = 1 := Nat.odd_iff.mp hWodd
  have huniqB : ∀ b : B, b = b₀ := by
    intro b
    have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim b b₀
  obtain ⟨eW, heW1, heW2⟩ := equivFin_at_two_idx hwne
    (i₁ := ⟨nW - 3, by omega⟩) (i₂ := ⟨nW - 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
  let idx : B ⊕ W → ℕ
    | Sum.inr w => (eW w).val
    | Sum.inl _ => nW
  have hinj : Function.Injective idx := by
    intro u v huv
    rcases u with b | w <;> rcases v with b' | w'
    · exact congrArg Sum.inl ((huniqB b).trans (huniqB b').symm)
    · have := (eW w').isLt; simp [idx] at huv; omega
    · have := (eW w).isLt; simp [idx] at huv; omega
    · exact congrArg Sum.inr (eW.injective (Fin.ext huv))
  refine exists_tight_of_rev_slot idx hinj ?_ ?_
  · intro b w hedge
    rw [huniqB b] at hedge
    have hw := (eW w).isLt
    simp only [idx]
    by_cases hw_last : (eW w).val = nW - 1
    · have hw' : w = w₂ := eW.injective (Fin.ext (by rw [heW2]; exact hw_last))
      subst hw'; exact False.elim (h2 hedge)
    · by_cases hw_prev : (eW w).val = nW - 3
      · have hw' : w = w₁ := eW.injective (Fin.ext (by rw [heW1]; exact hw_prev))
        subst hw'; exact False.elim (h1 hedge)
      · constructor <;> omega
  · intro v
    rcases v with b | w
    · simp only [idx, slotTime]; omega
    · have hw := (eW w).isLt; simp only [idx, slotTime]; omega

/-- Constructive tight schedule when `|B| = 1`, `|W| = 1`, and `G` is not complete. -/
theorem exists_tight_of_card_one_one {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hB1 : Fintype.card B = 1) (hW1 : Fintype.card W = 1)
    (hnc : ¬ G.IsComplete) :
    ∃ σ : Schedule (B ⊕ W),
      IsFeasible G.toDigraph σ ∧ σ.makespan = (Fintype.card B + Fintype.card W + 1) / 2 := by
  obtain ⟨b₀, w₀, hbw⟩ := BipartiteDAG.not_isComplete_iff.mp hnc
  have huniqB : ∀ b : B, b = b₀ := by
    intro b
    have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim b b₀
  have huniqW : ∀ w : W, w = w₀ := by
    intro w
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim w w₀
  let σ : Schedule (B ⊕ W) :=
    { time := fun _ => 1
      proc := fun
        | Sum.inl _ => .p1
        | Sum.inr _ => .p2
      time_pos := fun _ => le_rfl }
  have hσ : IsFeasible G.toDigraph σ := by
    constructor
    · intro u v huv
      rcases u with b | w <;> rcases v with b' | w'
      · exact congrArg Sum.inl ((huniqB b).trans (huniqB b').symm)
      · simp [σ] at huv
      · simp [σ] at huv
      · exact congrArg Sum.inr ((huniqW w).trans (huniqW w').symm)
    · intro u v huv
      rcases u with b | w <;> rcases v with b' | w'
      · exact False.elim (G.toDigraph_adj_inl_inl b b' huv)
      · have hedge := (G.toDigraph_adj_inl_inr b w').mp huv
        rw [huniqB b, huniqW w'] at hedge
        exact False.elim (hbw hedge)
      · exact False.elim (G.toDigraph_adj_inr_inl w b' huv)
      · exact False.elim (G.toDigraph_adj_inr_inr w w' huv)
  have hle : σ.makespan ≤ 1 := Schedule.makespan_le_iff.mpr fun _ => le_rfl
  have hge : 1 ≤ σ.makespan := by
    have : Nonempty (B ⊕ W) := ⟨Sum.inl b₀⟩
    exact σ.makespan_pos
  exact ⟨σ, hσ, by omega⟩

/-! ### Exact lower bounds for depth-one bipartite DAGs -/

/-- If `G = (B ∪ W, E)` is complete bipartite with `B, W` nonempty, then EVERY feasible schedule
has `C_max(σ) ≥ ⌈(|B| + |W|)/2⌉ + 1`. -/
theorem complete_makespan_ge {B W : Type*} [Fintype B] [Fintype W] [Nonempty B] [Nonempty W]
    (G : BipartiteDAG B W) (hcomp : G.IsComplete) {σ : Schedule (B ⊕ W)}
    (hσ : IsFeasible G.toDigraph σ) :
    (Fintype.card B + Fintype.card W + 1) / 2 + 1 ≤ σ.makespan := by
  let T := σ.makespan
  obtain ⟨ρ, hρ, _, hρT⟩ := G.exists_revLevelOrdered_makespan_le hσ le_rfl
  have hpart : ∑ k ∈ Finset.Icc 1 T, #(ρ.atTime k) = Fintype.card B + Fintype.card W := by
    simpa [Fintype.card_sum] using Schedule.sum_card_atTime hρT
  let tW := (Finset.univ : Finset W).sup (fun w => ρ.time (Sum.inr w))
  obtain ⟨w_max, _, hw_max⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset W) Finset.univ_nonempty
      (fun w => ρ.time (Sum.inr w))
  have htW_eq : ρ.time (Sum.inr w_max) = tW := hw_max.symm
  have htW_ge : ∀ w : W, ρ.time (Sum.inr w) ≤ tW := fun w =>
    Finset.le_sup (f := fun w => ρ.time (Sum.inr w)) (Finset.mem_univ w)
  have htW_pos : 1 ≤ tW := htW_eq ▸ ρ.time_pos (Sum.inr w_max)
  have hadj : ∀ (w : W) (b : B), (reverseDigraph G.toDigraph).Adj (Sum.inr w) (Sum.inl b) :=
    fun w b => (reverseDigraph_adj G.toDigraph _ _).mpr ((G.toDigraph_adj_inl_inr b w).mpr
      (hcomp.edge b w))
  have htB_gt : ∀ b : B, tW + 1 ≤ ρ.time (Sum.inl b) := fun b => by
    have h1 := hρ.same_proc_le (hadj w_max b)
    omega
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have htW_lt_T : tW + 1 ≤ T := le_trans (htB_gt b₀) (le_trans (ρ.le_makespan (Sum.inl b₀)) hρT)
  have hsum_le : ∑ k ∈ Finset.Icc 1 T, #(ρ.atTime k) ≤ 2 * T - 2 := by
    by_cases hempty : #(ρ.atTime (tW + 1)) = 0
    · have hmem : tW + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, htW_lt_T⟩
      calc ∑ k ∈ Finset.Icc 1 T, #(ρ.atTime k)
          = #(ρ.atTime (tW + 1)) + ∑ k ∈ (Finset.Icc 1 T).erase (tW + 1), #(ρ.atTime k) :=
              (Finset.add_sum_erase _ _ hmem).symm
        _ ≤ 0 + ∑ _k ∈ (Finset.Icc 1 T).erase (tW + 1), 2 := by
              rw [hempty]
              exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ => hρ.card_atTime_le_two k) 0
        _ = 2 * T - 2 := by
              rw [zero_add, Finset.sum_const, Finset.card_erase_of_mem hmem]
              simp [Nat.card_Icc]; omega
    · obtain ⟨v₁, hv1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
      have hv1_t : ρ.time v₁ = tW + 1 := Schedule.mem_atTime.mp hv1
      rcases v₁ with b₁ | w₁
      · have hcard_tW : #(ρ.atTime tW) ≤ 1 := by
          refine Finset.card_le_one.mpr fun u hu v hv => ?_
          rw [Schedule.mem_atTime] at hu hv
          have hu_proc : ρ.proc u = ρ.proc (Sum.inl b₁) := by
            rcases u with bu | wu
            · have := htB_gt bu; omega
            · by_contra hne
              have := hρ.diff_proc_le (hadj wu b₁) hne; omega
          have hv_proc : ρ.proc v = ρ.proc (Sum.inl b₁) := by
            rcases v with bv | wv
            · have := htB_gt bv; omega
            · by_contra hne
              have := hρ.diff_proc_le (hadj wv b₁) hne; omega
          exact hρ.injective (Prod.ext (hu.trans hv.symm) (hu_proc.trans hv_proc.symm))
        have hcard_tW1 : #(ρ.atTime (tW + 1)) ≤ 1 := by
          refine Finset.card_le_one.mpr fun u hu v hv => ?_
          rw [Schedule.mem_atTime] at hu hv
          have hu_proc : ρ.proc u = ρ.proc (Sum.inr w_max) := by
            rcases u with bu | wu
            · by_contra hne
              have := hρ.diff_proc_le (hadj w_max bu) (Ne.symm hne); omega
            · have := htW_ge wu; omega
          have hv_proc : ρ.proc v = ρ.proc (Sum.inr w_max) := by
            rcases v with bv | wv
            · by_contra hne
              have := hρ.diff_proc_le (hadj w_max bv) (Ne.symm hne); omega
            · have := htW_ge wv; omega
          exact hρ.injective (Prod.ext (hu.trans hv.symm) (hu_proc.trans hv_proc.symm))
        have hm1 : tW ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨htW_pos, by omega⟩
        have hm2 : tW + 1 ∈ (Finset.Icc 1 T).erase tW :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, htW_lt_T⟩⟩
        have hrest := Finset.sum_le_sum
          (s := ((Finset.Icc 1 T).erase tW).erase (tW + 1))
          fun k _ => hρ.card_atTime_le_two k
        have hsplit : ∑ k ∈ Finset.Icc 1 T, #(ρ.atTime k) =
            #(ρ.atTime tW) + (#(ρ.atTime (tW + 1)) +
              ∑ k ∈ ((Finset.Icc 1 T).erase tW).erase (tW + 1), #(ρ.atTime k)) := by
          rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
        have hconst : ∑ _k ∈ ((Finset.Icc 1 T).erase tW).erase (tW + 1), 2 = 2 * T - 4 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]
          simp [Nat.card_Icc]; omega
        omega
      · have := htW_ge w₁; omega
  rw [hpart] at hsum_le
  omega

/-- Lower bound for `|W|` even, `|B|` even: a tight schedule (`C_max = (|B| + |W|) / 2`) implies
`G.HasVerticalFullHinge`. -/
theorem hasVerticalFullHinge_of_tight_even_even {B W : Type*} [Fintype B] [Fintype W]
    [Nonempty B] [Nonempty W] (G : BipartiteDAG B W)
    (hBeven : Even (Fintype.card B)) (hWeven : Even (Fintype.card W))
    {σ : Schedule (B ⊕ W)} (hσ : IsFeasible G.toDigraph σ)
    (htight : σ.makespan ≤ (Fintype.card B + Fintype.card W + 1) / 2) :
    G.HasVerticalFullHinge := by
  classical
  let nB := Fintype.card B
  let nW := Fintype.card W
  obtain ⟨k, hk⟩ := hWeven
  obtain ⟨j, hj⟩ := hBeven
  have hkpos : 1 ≤ k := by have : 0 < nW := Fintype.card_pos; omega
  have hjpos : 1 ≤ j := by have : 0 < nB := Fintype.card_pos; omega
  let T := k + j
  have hT_eq : (nB + nW + 1) / 2 = T := by omega
  have hcard_eq : Fintype.card (B ⊕ W) = 2 * T := by rw [Fintype.card_sum]; omega
  obtain ⟨ρ, hρ, hrev, hρT⟩ := G.exists_revLevelOrdered_makespan_le hσ (hT_eq ▸ htight)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) (fun t => ρ.atTime t) := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    rw [Schedule.mem_atTime] at hv1 hv2
    exact hne (hv1.symm.trans hv2)
  have hcard_prefix : #((Finset.Icc 1 k).biUnion (fun t => ρ.atTime t)) = 2 * k := by
    rw [Finset.card_biUnion hdisj]
    have h2 : ∀ t ∈ Finset.Icc 1 k, #(ρ.atTime t) = 2 := fun t ht =>
      hρ.card_atTime_eq_two_of_tight hρT hcard_eq (Finset.mem_Icc.mp ht).1
        (le_trans (Finset.mem_Icc.mp ht).2 (by omega))
    rw [Finset.sum_congr rfl h2, Finset.sum_const]
    simp [Nat.card_Icc]; omega
  have hW_le_k : ∀ w : W, ρ.time (Sum.inr w) ≤ k := by
    intro w
    by_contra hgt
    have hsub : (Finset.Icc 1 k).biUnion (fun t => ρ.atTime t) ⊆
        (Finset.univ.erase w).image Sum.inr := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨t, ht, hvt⟩ := hv
      rw [Finset.mem_Icc] at ht; rw [Schedule.mem_atTime] at hvt
      rcases v with b | w'
      · have := isRevLevelOrdered_iff.mp hrev w b; omega
      · refine Finset.mem_image.mpr ⟨w', Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w'⟩, rfl⟩
        intro heq; subst heq; omega
    have hle := Finset.card_le_card hsub
    rw [hcard_prefix, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hle
    omega
  have hB_ge : ∀ b : B, k + 1 ≤ ρ.time (Sum.inl b) := by
    intro b
    by_contra hlt
    have hsub : (Finset.univ.image Sum.inr : Finset (B ⊕ W)) ⊆
        (Finset.Icc 1 k).biUnion (fun t => ρ.atTime t) := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_biUnion.mpr ⟨ρ.time (Sum.inr w),
        Finset.mem_Icc.mpr ⟨ρ.time_pos _, hW_le_k w⟩, Schedule.mem_atTime.mpr rfl⟩
    have hcard_lhs : #(Finset.univ.image Sum.inr : Finset (B ⊕ W)) = 2 * k := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]; omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hb_mem : Sum.inl b ∈ (Finset.Icc 1 k).biUnion (fun t => ρ.atTime t) :=
      Finset.mem_biUnion.mpr ⟨ρ.time (Sum.inl b),
        Finset.mem_Icc.mpr ⟨ρ.time_pos _, by omega⟩, Schedule.mem_atTime.mpr rfl⟩
    rw [← heq] at hb_mem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hb_mem
    exact Sum.inr_ne_inl hw
  obtain ⟨u₁, hu1t, hu1p⟩ := hρ.exists_at_slot_of_tight hρT hcard_eq (t := k) hkpos (by omega) .p1
  obtain ⟨u₂, hu2t, hu2p⟩ := hρ.exists_at_slot_of_tight hρT hcard_eq (t := k) hkpos (by omega) .p2
  obtain ⟨v₁, hv1t, hv1p⟩ :=
    hρ.exists_at_slot_of_tight hρT hcard_eq (t := k + 1) (by omega) (by omega) .p1
  obtain ⟨v₂, hv2t, hv2p⟩ :=
    hρ.exists_at_slot_of_tight hρT hcard_eq (t := k + 1) (by omega) (by omega) .p2
  rcases u₁ with b | w₁; · have := hB_ge b; omega
  rcases u₂ with b | w₂; · have := hB_ge b; omega
  rcases v₁ with b₁ | w; swap; · have := hW_le_k w; omega
  rcases v₂ with b₂ | w; swap; · have := hW_le_k w; omega
  have hwne : w₁ ≠ w₂ := fun h => by
    subst h; rw [hu1p] at hu2p; cases hu2p
  have hbne : b₁ ≠ b₂ := fun h => by
    subst h; rw [hv1p] at hv2p; cases hv2p
  have h12 : ¬ G.edge b₁ w₂ := fun hedge => by
    have hadj : (reverseDigraph G.toDigraph).Adj (Sum.inr w₂) (Sum.inl b₁) :=
      (reverseDigraph_adj G.toDigraph _ _).mpr ((G.toDigraph_adj_inl_inr b₁ w₂).mpr hedge)
    have := hρ.diff_proc_le hadj (by rw [hu2p, hv1p]; decide)
    omega
  have h21 : ¬ G.edge b₂ w₁ := fun hedge => by
    have hadj : (reverseDigraph G.toDigraph).Adj (Sum.inr w₁) (Sum.inl b₂) :=
      (reverseDigraph_adj G.toDigraph _ _).mpr ((G.toDigraph_adj_inl_inr b₂ w₁).mpr hedge)
    have := hρ.diff_proc_le hadj (by rw [hu1p, hv2p]; decide)
    omega
  exact hasVerticalFullHinge_iff.mpr ⟨w₁, w₂, b₁, b₂, hwne, hbne, h12, h21⟩

/-- Lower bound for `|W|` odd, `|B|` odd: extracts the exact transition non-edges at time
`(Fintype.card W + 1) / 2` from any tight schedule (`C_max = (|B| + |W|) / 2`). -/
theorem tight_odd_odd_structure {B W : Type*} [Fintype B] [Fintype W]
    (G : BipartiteDAG B W) (hBodd : Odd (Fintype.card B)) (hWodd : Odd (Fintype.card W))
    {σ : Schedule (B ⊕ W)} (hσ : IsFeasible G.toDigraph σ)
    (htight : σ.makespan ≤ (Fintype.card B + Fintype.card W + 1) / 2) :
    ∃ (w₂ : W) (b₁ : B), ¬ G.edge b₁ w₂ ∧
      (3 ≤ Fintype.card W → ∃ w₁ : W, w₁ ≠ w₂ ∧ ¬ G.edge b₁ w₁) ∧
      (3 ≤ Fintype.card B → ∃ b₂ : B, b₁ ≠ b₂ ∧ ¬ G.edge b₂ w₂) := by
  classical
  let nB := Fintype.card B
  let nW := Fintype.card W
  obtain ⟨k, hk⟩ := hWodd
  obtain ⟨j, hj⟩ := hBodd
  let T := k + j + 1
  have hT_eq : (nB + nW + 1) / 2 = T := by omega
  have hcard_eq : Fintype.card (B ⊕ W) = 2 * T := by rw [Fintype.card_sum]; omega
  obtain ⟨ρ, hρ, hrev, hρT⟩ := G.exists_revLevelOrdered_makespan_le hσ (hT_eq ▸ htight)
  have hdisj : ∀ m : ℕ, Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) (fun t => ρ.atTime t) := by
    intro m t₁ _ t₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    rw [Schedule.mem_atTime] at hv1 hv2
    exact hne (hv1.symm.trans hv2)
  have hcard_prefix : ∀ m : ℕ, m ≤ T →
      #((Finset.Icc 1 m).biUnion (fun t => ρ.atTime t)) = 2 * m := by
    intro m hm
    rw [Finset.card_biUnion (hdisj m)]
    have h2 : ∀ t ∈ Finset.Icc 1 m, #(ρ.atTime t) = 2 := fun t ht =>
      hρ.card_atTime_eq_two_of_tight hρT hcard_eq (Finset.mem_Icc.mp ht).1
        (le_trans (Finset.mem_Icc.mp ht).2 hm)
    rw [Finset.sum_congr rfl h2, Finset.sum_const]
    simp [Nat.card_Icc]; omega
  have hW_le : ∀ w : W, ρ.time (Sum.inr w) ≤ k + 1 := by
    intro w
    by_contra hgt
    have hsub : (Finset.Icc 1 (k + 1)).biUnion (fun t => ρ.atTime t) ⊆
        (Finset.univ : Finset W).image Sum.inr := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨t, ht, hvt⟩ := hv
      rw [Finset.mem_Icc] at ht; rw [Schedule.mem_atTime] at hvt
      rcases v with b | w'
      · have := isRevLevelOrdered_iff.mp hrev w b; omega
      · exact Finset.mem_image.mpr ⟨w', Finset.mem_univ w', rfl⟩
    have hle := Finset.card_le_card hsub
    rw [hcard_prefix (k + 1) (by omega),
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ] at hle
    omega
  have hB_ge : ∀ b : B, k + 1 ≤ ρ.time (Sum.inl b) := by
    intro b
    by_contra hlt
    have hsubW : (Finset.univ : Finset W).image Sum.inr ⊆
        (Finset.Icc 1 k).biUnion (fun t => ρ.atTime t) := by
      intro u hu
      obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hu
      have hwb := isRevLevelOrdered_iff.mp hrev w' b
      exact Finset.mem_biUnion.mpr ⟨ρ.time (Sum.inr w'),
        Finset.mem_Icc.mpr ⟨ρ.time_pos _, by omega⟩, Schedule.mem_atTime.mpr rfl⟩
    have hle := Finset.card_le_card hsubW
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      hcard_prefix k (by omega)] at hle
    omega
  obtain ⟨u₁, hu1t, hu1p⟩ :=
    hρ.exists_at_slot_of_tight hρT hcard_eq (t := k + 1) (by omega) (by omega) .p1
  obtain ⟨u₂, hu2t, hu2p⟩ :=
    hρ.exists_at_slot_of_tight hρT hcard_eq (t := k + 1) (by omega) (by omega) .p2
  have hnot_both_W : ¬ (∃ w₁' w₂' : W, u₁ = Sum.inr w₁' ∧ u₂ = Sum.inr w₂') := by
    rintro ⟨w₁', w₂', rfl, rfl⟩
    have hsub : (Finset.Icc 1 (k + 1)).biUnion (fun t => ρ.atTime t) ⊆
        (Finset.univ : Finset W).image Sum.inr := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨t, ht, hvt⟩ := hv
      rw [Finset.mem_Icc] at ht; rw [Schedule.mem_atTime] at hvt
      rcases v with b | w
      · have hge := hB_ge b
        have ht_eq : t = k + 1 := by omega
        subst ht_eq
        rcases Processor.eq_or_eq_other .p1 (ρ.proc (Sum.inl b)) with hp | hp
        · exact False.elim (Sum.inl_ne_inr
            (hρ.injective (Prod.ext (hvt.trans hu1t.symm) (hp.trans hu1p.symm))))
        · exact False.elim (Sum.inl_ne_inr
            (hρ.injective (Prod.ext (hvt.trans hu2t.symm) (hp.trans hu2p.symm))))
      · exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [hcard_prefix (k + 1) (by omega),
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ] at hle
    omega
  have hnot_both_B : ¬ (∃ b₁' b₂' : B, u₁ = Sum.inl b₁' ∧ u₂ = Sum.inl b₂') := by
    rintro ⟨b₁', b₂', rfl, rfl⟩
    have hsub : (Finset.univ : Finset W).image Sum.inr ⊆
        (Finset.Icc 1 k).biUnion (fun t => ρ.atTime t) := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      have hle := hW_le w
      have hne : ρ.time (Sum.inr w) ≠ k + 1 := by
        intro heq
        rcases Processor.eq_or_eq_other .p1 (ρ.proc (Sum.inr w)) with hp | hp
        · exact Sum.inr_ne_inl (hρ.injective (Prod.ext (heq.trans hu1t.symm) (hp.trans hu1p.symm)))
        · exact Sum.inr_ne_inl (hρ.injective (Prod.ext (heq.trans hu2t.symm) (hp.trans hu2p.symm)))
      exact Finset.mem_biUnion.mpr ⟨ρ.time (Sum.inr w),
        Finset.mem_Icc.mpr ⟨ρ.time_pos _, by omega⟩, Schedule.mem_atTime.mpr rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      hcard_prefix k (by omega)] at hle
    omega
  obtain ⟨w₂, b₁, hw2t, hb1t, hp_ne⟩ :
      ∃ (w₂ : W) (b₁ : B), ρ.time (Sum.inr w₂) = k + 1 ∧ ρ.time (Sum.inl b₁) = k + 1 ∧
        ρ.proc (Sum.inr w₂) ≠ ρ.proc (Sum.inl b₁) := by
    rcases u₁ with b₁' | w₁' <;> rcases u₂ with b₂' | w₂'
    · exact False.elim (hnot_both_B ⟨b₁', b₂', rfl, rfl⟩)
    · exact ⟨w₂', b₁', hu2t, hu1t, by rw [hu2p, hu1p]; decide⟩
    · exact ⟨w₁', b₂', hu1t, hu2t, by rw [hu1p, hu2p]; decide⟩
    · exact False.elim (hnot_both_W ⟨w₁', w₂', rfl, rfl⟩)
  refine ⟨w₂, b₁, ?_, ?_, ?_⟩
  · intro hedge
    have hadj : (reverseDigraph G.toDigraph).Adj (Sum.inr w₂) (Sum.inl b₁) :=
      (reverseDigraph_adj G.toDigraph _ _).mpr ((G.toDigraph_adj_inl_inr b₁ w₂).mpr hedge)
    exact hρ.not_adj_of_same_time (hw2t.trans hb1t.symm) hadj
  · intro hW3
    have hk1 : 1 ≤ k := by omega
    obtain ⟨v_prev, hvpt, hvpp⟩ :=
      hρ.exists_at_slot_of_tight hρT hcard_eq hk1 (by omega) (ρ.proc (Sum.inr w₂))
    rcases v_prev with b' | w₁
    · have := hB_ge b'; omega
    · refine ⟨w₁, fun h => by subst h; omega, fun hedge => ?_⟩
      have hadj : (reverseDigraph G.toDigraph).Adj (Sum.inr w₁) (Sum.inl b₁) :=
        (reverseDigraph_adj G.toDigraph _ _).mpr ((G.toDigraph_adj_inl_inr b₁ w₁).mpr hedge)
      have := hρ.diff_proc_le hadj (hvpp.symm ▸ hp_ne)
      omega
  · intro hB3
    have hj1 : 1 ≤ j := by omega
    obtain ⟨v_next, hvnt, hvnp⟩ := hρ.exists_at_slot_of_tight hρT hcard_eq
      (t := k + 2) (by omega) (by omega) (ρ.proc (Sum.inl b₁))
    rcases v_next with b₂ | w'
    · refine ⟨b₂, fun h => by subst h; omega, fun hedge => ?_⟩
      have hadj : (reverseDigraph G.toDigraph).Adj (Sum.inr w₂) (Sum.inl b₂) :=
        (reverseDigraph_adj G.toDigraph _ _).mpr ((G.toDigraph_adj_inl_inr b₂ w₂).mpr hedge)
      have := hρ.diff_proc_le hadj (hvnp.symm ▸ hp_ne)
      omega
    · have := hW_le w'; omega

end BipartiteDAG

end Papers.arxiv_2203_15726
