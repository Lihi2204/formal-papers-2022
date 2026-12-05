module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Combinators
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.SpecialFamiliesDet

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Binary Search & `r`-Round Lower Bound (Section 6 & Appendix B.4)

Formalization of the Appendix B.4 adaptive binary search lemma (`main.tex:851-860`) and the
unconditional Gerbner–Vizer (2016) `r`-round deterministic lower bound
(Lemma `\label{thm:LDrounds}`, `main.tex:669-671`) of Ron Kupfer and Noam Nisan,
*"Finding a Hidden Edge"* (`arXiv:2207.02344`).

## Main definitions

* `DetAdaptiveAlg.maxPerRoundQueries`: maximum number of queries asked in any single round.
* `detBinarySearchAlgOn`: 4-way halving binary search (`≤ 6` queries/round).
* `advBound`: exact recursive adversary bound for `r`-round deterministic OR-queries.

## Main results

* `lemma_binary_search`: Appendix B.4 Lemma (`main.tex:852-859`).
* `lemma_det_rounds_lower_exact`: unconditional Gerbner–Vizer (2016) lower bound
  `r · (C(n, 2)^(1/r) - 1) ≤ alg.maxQueries` for all `r ≥ 1, n ≥ 2`.
* `lemma_det_rounds_lower`: **Lemma `\label{thm:LDrounds}`** (`main.tex:669-671`),
  `(1/4) r n^(2/r) ≤ alg.maxQueries` for all `n ≥ 4` and `1 ≤ r ≤ log₂ n`.
* `counterexample_det_rounds_large_r`: demonstrates why `r ≤ O(log₂ n)` is necessary for
  `Ω(r n^(2/r))`.
-/

public section

namespace Papers.arxiv_2207_02344

open scoped ENNReal NNReal

section BinarySearch

/-- Specification of finding an edge of `G` with both endpoints inside a subset `S ⊆ V`. -/
@[expose] def FindsEdgeIn {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (out : Option (Sym2 V)) : Prop :=
  (∀ e : Sym2 V, out = some e → e ∈ G.edgeSet ∧ ∀ w ∈ e, w ∈ S) ∧
  ((∃ u ∈ S, ∃ v ∈ S, G.Adj u v) → out.isSome)

/-- Auxiliary bound on `Finset.sup` of naturals cast to `ℝ`. -/
lemma nat_sup_cast_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, (f i : ℝ) ≤ B) :
    ((s.sup f : ℕ) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sup_insert, Nat.cast_max]
    exact max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Maximum number of queries asked in any single round of an adaptive algorithm. -/
@[expose] def DetAdaptiveAlg.maxPerRoundQueries {V α : Type*} :
    ∀ {r : ℕ}, DetAdaptiveAlg V α r → ℕ
  | _, .done _ => 0
  | _, .round q _ next => max q (Finset.univ.sup fun ans => (next ans).maxPerRoundQueries)

/-- Transparent empty-round padding for `maxPerRoundQueries` tracking. -/
@[expose] def padAlgLe {V α : Type*} :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → DetAdaptiveAlg V α r₁ → DetAdaptiveAlg V α r₂
  | r₁, r₂, h, alg =>
    if heq : r₁ = r₂ then heq ▸ alg
    else
      match r₂, h, heq with
      | 0, h, heq => (heq (Nat.le_zero.mp h)).elim
      | _ + 1, h, heq =>
        .round 0 Fin.elim0 fun _ => padAlgLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg

lemma padAlgLe_eval {V α : Type*} :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (alg : DetAdaptiveAlg V α r₁) (G : SimpleGraph V),
      (padAlgLe h alg).eval G = alg.eval G
  | r₁, r₂, h, alg, G => by
    unfold padAlgLe
    split_ifs with heq
    · subst heq; rfl
    · cases r₂ with
      | zero => exact (heq (Nat.le_zero.mp h)).elim
      | succ r₂' =>
        rw [DetAdaptiveAlg.eval_round]
        exact padAlgLe_eval (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg G

lemma padAlgLe_maxQueries {V α : Type*} :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (alg : DetAdaptiveAlg V α r₁),
      (padAlgLe h alg).maxQueries = alg.maxQueries
  | r₁, r₂, h, alg => by
    unfold padAlgLe
    split_ifs with heq
    · subst heq; rfl
    · cases r₂ with
      | zero => exact (heq (Nat.le_zero.mp h)).elim
      | succ r₂' =>
        rw [DetAdaptiveAlg.maxQueries_round, zero_add]
        have hsup : Finset.univ.sup (fun _ : Fin 0 → Bool =>
            (padAlgLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg).maxQueries) =
            (padAlgLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg).maxQueries := by
          apply le_antisymm
          · exact Finset.sup_le fun _ _ => le_rfl
          · exact Finset.le_sup (f := fun _ : Fin 0 → Bool => _) (Finset.mem_univ Fin.elim0)
        rw [hsup]
        exact padAlgLe_maxQueries (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg

lemma padAlgLe_maxPerRoundQueries {V α : Type*} :
    ∀ {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (alg : DetAdaptiveAlg V α r₁),
      (padAlgLe h alg).maxPerRoundQueries = alg.maxPerRoundQueries
  | r₁, r₂, h, alg => by
    unfold padAlgLe
    split_ifs with heq
    · subst heq; rfl
    · cases r₂ with
      | zero => exact (heq (Nat.le_zero.mp h)).elim
      | succ r₂' =>
        simp only [DetAdaptiveAlg.maxPerRoundQueries]
        have hsup : Finset.univ.sup (fun _ : Fin 0 → Bool =>
            (padAlgLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg).maxPerRoundQueries) =
            (padAlgLe (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg).maxPerRoundQueries := by
          apply le_antisymm
          · exact Finset.sup_le fun _ _ => le_rfl
          · exact Finset.le_sup (f := fun _ : Fin 0 → Bool => _) (Finset.mem_univ Fin.elim0)
        rw [hsup, Nat.zero_max]
        exact padAlgLe_maxPerRoundQueries (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) alg

/-- Helper: 1-round exhaustive pair-query algorithm on a subset `S : Finset V`. -/
noncomputable def detPairsOn {V : Type*} [DecidableEq V] (S : Finset V) :
    DetAdaptiveAlg V (Option (Sym2 V)) 1 := by
  classical
  let pairs := S.powersetCard 2
  let eqv : {P : Finset V // P ∈ pairs} ≃ Fin pairs.card :=
    (Fintype.equivFin {P : Finset V // P ∈ pairs}).trans (finCongr (Fintype.card_coe pairs))
  exact .round pairs.card (fun i => (eqv.symm i).1) fun ans =>
    .done (if h : ∃ i : Fin pairs.card, ans i = true then
      let P := (eqv.symm h.choose).1
      have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp (eqv.symm h.choose).2).2
      let hxy := Finset.card_eq_two.mp hP2
      some s(hxy.choose, hxy.choose_spec.choose)
    else none)

lemma detPairsOn_spec {V : Type*} [DecidableEq V] (S : Finset V) :
    (detPairsOn S).maxQueries = S.card.choose 2 ∧
    (detPairsOn S).maxPerRoundQueries = S.card.choose 2 ∧
    ∀ G : SimpleGraph V, FindsEdgeIn G S ((detPairsOn S).eval G) := by
  classical
  let pairs := S.powersetCard 2
  let eqv : {P : Finset V // P ∈ pairs} ≃ Fin pairs.card :=
    (Fintype.equivFin {P : Finset V // P ∈ pairs}).trans (finCongr (Fintype.card_coe pairs))
  have hmax : (detPairsOn S).maxQueries = S.card.choose 2 := by
    unfold detPairsOn
    dsimp only
    simp [DetAdaptiveAlg.maxQueries_round, DetAdaptiveAlg.maxQueries_done]
  have hper : (detPairsOn S).maxPerRoundQueries = S.card.choose 2 := by
    unfold detPairsOn DetAdaptiveAlg.maxPerRoundQueries
    dsimp only
    simp [DetAdaptiveAlg.maxPerRoundQueries]
  refine ⟨hmax, hper, fun G => ?_⟩
  have heval : (detPairsOn S).eval G =
      if h : ∃ i : Fin pairs.card, isQuery G (eqv.symm i).1 = true then
        let P := (eqv.symm h.choose).1
        have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp (eqv.symm h.choose).2).2
        let hxy := Finset.card_eq_two.mp hP2
        some s(hxy.choose, hxy.choose_spec.choose)
      else none := rfl
  rw [heval]
  refine ⟨?_, ?_⟩
  · intro edge hedge
    split_ifs at hedge with h
    injection hedge with hEq
    subst hEq
    set P := (eqv.symm h.choose).1
    have hPsub : P ⊆ S := (Finset.mem_powersetCard.mp (eqv.symm h.choose).2).1
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp (eqv.symm h.choose).2).2
    set x := (Finset.card_eq_two.mp hP2).choose
    set y := (Finset.card_eq_two.mp hP2).choose_spec.choose
    have hxy_spec : x ≠ y ∧ P = {x, y} := (Finset.card_eq_two.mp hP2).choose_spec.choose_spec
    have hq : isQuery G P = true := h.choose_spec
    rw [hxy_spec.2, isQuery_pair] at hq
    change s(x, y) ∈ G.edgeSet ∧ ∀ w ∈ s(x, y), w ∈ S
    refine ⟨hq, fun w hw => ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hPsub (hxy_spec.2 ▸ Finset.mem_insert_self _ _)
    · exact hPsub (hxy_spec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rintro ⟨u, hu, v, hv, huv⟩
    have hPmem : ({u, v} : Finset V) ∈ pairs :=
      Finset.mem_powersetCard.mpr ⟨by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hu
        · rw [Finset.mem_singleton.mp hw']; exact hv, Finset.card_pair huv.ne⟩
    let i₀ : Fin pairs.card := eqv ⟨{u, v}, hPmem⟩
    have hi₀ : isQuery G (eqv.symm i₀).1 = true := by
      dsimp only [i₀]
      rw [Equiv.symm_apply_apply]
      exact (isQuery_pair G u v).mpr huv
    have hex : ∃ i : Fin pairs.card, isQuery G (eqv.symm i).1 = true := ⟨i₀, hi₀⟩
    simp [hex]

/-- Partition a finite set `S` into `k` disjoint parts of size `≤ t` when `S.card ≤ k * t`. -/
noncomputable def chunkPartition {V : Type*} (S : Finset V) (k t : ℕ) :
    Fin k → Finset V :=
  fun i => (S.attach.filter fun x => (Fintype.equivFin {x : V // x ∈ S} x).1 / t = i.1).map
    ⟨Subtype.val, Subtype.val_injective⟩

lemma chunkPartition_spec {V : Type*} (S : Finset V) {k t : ℕ}
    (ht : 1 ≤ t) (hcov : S.card ≤ k * t) :
    (∀ i : Fin k, chunkPartition S k t i ⊆ S) ∧
    (∀ i : Fin k, (chunkPartition S k t i).card ≤ t) ∧
    (∀ x ∈ S, ∃ i : Fin k, x ∈ chunkPartition S k t i) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (chunkPartition S k t i) (chunkPartition S k t j)) := by
  let eqv := Fintype.equivFin {x : V // x ∈ S}
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i v hv
    rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
    exact x.2
  · intro i
    dsimp only [chunkPartition]
    rw [Finset.card_map]
    have hcard_eq : (S.attach.filter fun x => (eqv x).1 / t = i.1).card ≤
        (Finset.Ico (i.1 * t) (i.1 * t + t)).card := by
      refine Finset.card_le_card_of_injOn (fun x => (eqv x).1) ?_ ?_
      · intro x hx
        have hdiv : (eqv x).1 / t = i.1 := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_coe, Finset.mem_Ico]
        have h1 : i.1 * t ≤ (eqv x).1 := hdiv ▸ Nat.div_mul_le_self (eqv x).1 t
        have h2 : (eqv x).1 < i.1 * t + t := by
          have hdiv_mod := Nat.div_add_mod (eqv x).1 t
          have hmod_lt := Nat.mod_lt (eqv x).1 (by omega : 0 < t)
          rw [hdiv] at hdiv_mod
          nlinarith
        exact ⟨h1, h2⟩
      · intro x₁ _ x₂ _ hEq
        exact eqv.injective (Fin.ext hEq)
    simpa [Nat.card_Ico, eqv] using hcard_eq
  · intro x hx
    have hlt : (eqv ⟨x, hx⟩).1 < S.card :=
      (eqv ⟨x, hx⟩).2.trans_eq (Fintype.card_coe S)
    have hdiv_lt : (eqv ⟨x, hx⟩).1 / t < k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < t)]
      omega
    refine ⟨⟨(eqv ⟨x, hx⟩).1 / t, hdiv_lt⟩, ?_⟩
    dsimp only [chunkPartition]
    exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_map.mp hvi with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hvj with ⟨y, hy, hxy⟩
    have hxe : x = y := Subtype.ext hxy.symm
    subst hxe
    have h1 : (eqv x).1 / t = i.1 := (Finset.mem_filter.mp hx).2
    have h2 : (eqv x).1 / t = j.1 := (Finset.mem_filter.mp hy).2
    exact hij (Fin.ext (h1.symm.trans h2))

private def fourPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private lemma exists_fourPairs_cover (a b : Fin 4) :
    ∃ idx : Fin 6, (a = (fourPairs idx).1 ∨ a = (fourPairs idx).2) ∧
      (b = (fourPairs idx).1 ∨ b = (fourPairs idx).2) := by
  fin_cases a <;> fin_cases b
  · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨0, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨1, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨2, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨0, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨3, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨4, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨1, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨3, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨5, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨2, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨4, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨5, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨2, Or.inr rfl, Or.inr rfl⟩

/-- 4-way halving binary search algorithm on `S` in `r` rounds (Appendix B.4, `main.tex:852-859`):
asks at most `6` queries per round and succeeds whenever `|S| ≤ 2^(r + 1)`. -/
noncomputable def detBinarySearchAlgOn {V : Type*} [DecidableEq V] :
    ∀ (r : ℕ) (_S : Finset V), DetAdaptiveAlg V (Option (Sym2 V)) r
  | 0, _ => .done none
  | 1, S => if S.card ≤ 4 then detPairsOn S else .round 0 Fin.elim0 fun _ => .done none
  | r + 2, S =>
    if S.card ≤ 4 then
      padAlgLe (by omega) (detPairsOn S)
    else
      let t := max 1 ((S.card + 3) / 4)
      let parts := chunkPartition S 4 t
      .round 6 (fun idx => parts (fourPairs idx).1 ∪ parts (fourPairs idx).2) fun ans =>
        if h : ∃ idx : Fin 6, ans idx = true then
          detBinarySearchAlgOn (r + 1) (parts (fourPairs h.choose).1 ∪ parts (fourPairs h.choose).2)
        else
          padAlgLe (Nat.zero_le (r + 1)) (DetAdaptiveAlg.done none)

theorem detBinarySearchAlgOn_spec {V : Type*} [DecidableEq V] :
    ∀ (r : ℕ) (S : Finset V),
      (detBinarySearchAlgOn r S).maxPerRoundQueries ≤ 6 ∧
      (detBinarySearchAlgOn r S).maxQueries ≤ 6 * r ∧
      (1 ≤ r → S.card ≤ 2 ^ (r + 1) → ∀ G : SimpleGraph V,
        FindsEdgeIn G S ((detBinarySearchAlgOn r S).eval G))
  | 0, S => by
    refine ⟨by simp [detBinarySearchAlgOn, DetAdaptiveAlg.maxPerRoundQueries],
      by simp [detBinarySearchAlgOn, DetAdaptiveAlg.maxQueries], fun hr => by omega⟩
  | 1, S => by
    unfold detBinarySearchAlgOn
    split_ifs with h4
    · have hp := detPairsOn_spec S
      have hch : S.card.choose 2 ≤ 6 := by
        have : S.card ≤ 4 := h4
        interval_cases h : S.card <;> norm_num [Nat.choose_two_right]
      refine ⟨by omega, by omega, fun _ _ G => hp.2.2 G⟩
    · refine ⟨by simp [DetAdaptiveAlg.maxPerRoundQueries],
        by simp [DetAdaptiveAlg.maxQueries_round, DetAdaptiveAlg.maxQueries_done],
        fun _ hle => by omega⟩
  | r + 2, S => by
    unfold detBinarySearchAlgOn
    split_ifs with h4
    · have hp := detPairsOn_spec S
      have hch : S.card.choose 2 ≤ 6 := by
        have : S.card ≤ 4 := h4
        interval_cases h : S.card <;> norm_num [Nat.choose_two_right]
      refine ⟨?_, ?_, fun _ _ G => ?_⟩
      · rw [padAlgLe_maxPerRoundQueries]; omega
      · rw [padAlgLe_maxQueries]; omega
      · rw [padAlgLe_eval]; exact hp.2.2 G
    · set t := max 1 ((S.card + 3) / 4)
      set parts := chunkPartition S 4 t
      refine ⟨?_, ?_, fun _ hS_le G => ?_⟩
      · simp only [DetAdaptiveAlg.maxPerRoundQueries]
        refine max_le le_rfl (Finset.sup_le fun ans _ => ?_)
        split_ifs with h
        · exact (detBinarySearchAlgOn_spec (r + 1) _).1
        · rw [padAlgLe_maxPerRoundQueries]
          simp [DetAdaptiveAlg.maxPerRoundQueries]
      · rw [DetAdaptiveAlg.maxQueries_round]
        have hsup : Finset.univ.sup (fun ans : Fin 6 → Bool =>
            (if h : ∃ idx : Fin 6, ans idx = true then
              detBinarySearchAlgOn (r + 1)
                (parts (fourPairs h.choose).1 ∪ parts (fourPairs h.choose).2)
            else padAlgLe (Nat.zero_le (r + 1)) (DetAdaptiveAlg.done none)).maxQueries) ≤
            6 * (r + 1) := by
          refine Finset.sup_le fun ans _ => ?_
          split_ifs with h
          · exact (detBinarySearchAlgOn_spec (r + 1) _).2.1
          · rw [padAlgLe_maxQueries, DetAdaptiveAlg.maxQueries_done]
            exact Nat.zero_le _
        exact Nat.add_le_add_left hsup 6 |>.trans (by omega)
      · have hpart := chunkPartition_spec S (k := 4) (t := t) (le_max_left _ _) (by
          have : (S.card + 3) / 4 ≤ t := le_max_right _ _
          omega)
        have ht_le : t ≤ 2 ^ (r + 1) := by
          have hpow : 2 ^ (r + 2 + 1) = 4 * 2 ^ (r + 1) := by
            rw [show r + 2 + 1 = (r + 1) + 2 by omega, pow_add]; ring
          have hdiv : (S.card + 3) / 4 ≤ 2 ^ (r + 1) := by omega
          have hpow_ge1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
          exact max_le hpow_ge1 hdiv
        rw [DetAdaptiveAlg.eval_round]
        split_ifs with h
        · set idx := h.choose
          set S' := parts (fourPairs idx).1 ∪ parts (fourPairs idx).2
          have hS'_sub : S' ⊆ S := Finset.union_subset (hpart.1 _) (hpart.1 _)
          have hS'_card : S'.card ≤ 2 ^ (r + 1 + 1) := by
            have hu : S'.card ≤ (parts (fourPairs idx).1).card + (parts (fourPairs idx).2).card :=
              Finset.card_union_le _ _
            have h1 : (parts (fourPairs idx).1).card ≤ t := hpart.2.1 (fourPairs idx).1
            have h2 : (parts (fourPairs idx).2).card ≤ t := hpart.2.1 (fourPairs idx).2
            rw [pow_succ]; omega
          have hih := (detBinarySearchAlgOn_spec (r + 1) S').2.2 (by omega) hS'_card G
          refine ⟨fun e he => ?_, fun _ => ?_⟩
          · rcases hih.1 e he with ⟨heG, hw⟩
            exact ⟨heG, fun w hwe => hS'_sub (hw w hwe)⟩
          · have hq : isQuery G S' = true := h.choose_spec
            rcases (isQuery_eq_true_iff G S').mp hq with ⟨x, hx, y, hy, hxy⟩
            exact hih.2 ⟨x, hx, y, hy, hxy⟩
        · rw [padAlgLe_eval]
          refine ⟨fun _ he => (by cases he), ?_⟩
          rintro ⟨u, hu, v, hv, huv⟩
          obtain ⟨a, ha⟩ := hpart.2.2.1 u hu
          obtain ⟨b, hb⟩ := hpart.2.2.1 v hv
          obtain ⟨idx, ha_idx, hb_idx⟩ := exists_fourPairs_cover a b
          have hu' : u ∈ parts (fourPairs idx).1 ∪ parts (fourPairs idx).2 := by
            rcases ha_idx with rfl | rfl
            · exact Finset.mem_union_left _ ha
            · exact Finset.mem_union_right _ ha
          have hv' : v ∈ parts (fourPairs idx).1 ∪ parts (fourPairs idx).2 := by
            rcases hb_idx with rfl | rfl
            · exact Finset.mem_union_left _ hb
            · exact Finset.mem_union_right _ hb
          have hq : isQuery G (parts (fourPairs idx).1 ∪ parts (fourPairs idx).2) = true :=
            (isQuery_eq_true_iff _ _).mpr ⟨u, hu', v, hv', huv⟩
          exact (h ⟨idx, hq⟩).elim

/-- **Appendix B.4, Lemma** (`main.tex:852-859`):
For `|V| ≥ 2`, there exists a deterministic `⌈log₂ |V|⌉`-round adaptive IS algorithm finding an
edge in any graph using at most `6` queries per round (and `≤ 6 ⌈log₂ |V|⌉` total queries). -/
theorem lemma_binary_search (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ∃ alg : DetAdaptiveAlg V (Option (Sym2 V)) (Nat.ceil (Real.logb 2 (Fintype.card V : ℝ))),
      alg.maxPerRoundQueries ≤ 6 ∧
      alg.maxQueries ≤ 6 * Nat.ceil (Real.logb 2 (Fintype.card V : ℝ)) ∧
      DetAdaptiveFindsEdge alg Set.univ := by
  classical
  set r := Nat.ceil (Real.logb 2 (Fintype.card V : ℝ))
  have hr_eq : r = Nat.clog 2 (Fintype.card V) := (nat_clog_two_eq_ceil_logb (by omega)).symm
  have hr_pos : 1 ≤ r := by
    rw [hr_eq]
    have : 0 < Nat.clog 2 (Fintype.card V) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hle : (Finset.univ : Finset V).card ≤ 2 ^ (r + 1) := by
    rw [Finset.card_univ, hr_eq]
    calc Fintype.card V ≤ 2 ^ Nat.clog 2 (Fintype.card V) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ (Nat.clog 2 (Fintype.card V) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨detBinarySearchAlgOn r Finset.univ, ?_, ?_, fun G _ => ?_⟩
  · exact (detBinarySearchAlgOn_spec r Finset.univ).1
  · exact (detBinarySearchAlgOn_spec r Finset.univ).2.1
  · have hfe := (detBinarySearchAlgOn_spec r Finset.univ).2.2 hr_pos hle G
    refine ⟨fun e he => (hfe.1 e he).1, fun hne => hfe.2 ?_⟩
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, he⟩

end BinarySearch

section RoundsLowerBound

/-- Recursive adversary bound `D(r, Q)` for `r`-round deterministic OR-queries with budget `Q`:
`D(0, Q) = 1`, `D(r + 1, Q) = max_{0 ≤ q ≤ Q} (1 + q) · D(r, Q - q)`. -/
def advBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, Q => (Finset.range (Q + 1)).sup fun q => (1 + q) * advBound r (Q - q)

private lemma advBound_mono_right : ∀ (r : ℕ) {Q₁ Q₂ : ℕ}, Q₁ ≤ Q₂ → advBound r Q₁ ≤ advBound r Q₂
  | 0, _, _, _ => le_rfl
  | r + 1, Q₁, Q₂, hQ => by
    simp only [advBound]
    refine Finset.sup_le fun q hq => ?_
    have hq_le : q ≤ Q₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    calc (1 + q) * advBound r (Q₁ - q)
        ≤ (1 + q) * advBound r (Q₂ - q) :=
          Nat.mul_le_mul_left _ (advBound_mono_right r (by omega))
      _ ≤ (Finset.range (Q₂ + 1)).sup (fun q' => (1 + q') * advBound r (Q₂ - q')) :=
          Finset.le_sup (f := fun q' => (1 + q') * advBound r (Q₂ - q'))
            (Finset.mem_range.mpr (by omega))

/-- Weighted AM-GM via `x ≤ exp(x - 1)`: `a · b^r ≤ ((a + r b) / (r + 1))^(r + 1)`. -/
private lemma weighted_am_gm_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    a * b ^ r ≤ ((a + (r : ℝ) * b) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
  set M : ℝ := (a + (r : ℝ) * b) / ((r + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have h1 : a / M ≤ Real.exp (a / M - 1) := by linarith [Real.add_one_le_exp (a / M - 1)]
  have h2 : b / M ≤ Real.exp (b / M - 1) := by linarith [Real.add_one_le_exp (b / M - 1)]
  have h2pow : (b / M) ^ r ≤ Real.exp ((r : ℝ) * (b / M - 1)) := by
    calc (b / M) ^ r ≤ (Real.exp (b / M - 1)) ^ r := pow_le_pow_left₀ (by positivity) h2 r
      _ = Real.exp ((r : ℝ) * (b / M - 1)) := (Real.exp_nat_mul _ r).symm
  have hprod : (a / M) * (b / M) ^ r ≤ 1 := by
    calc (a / M) * (b / M) ^ r
        ≤ Real.exp (a / M - 1) * Real.exp ((r : ℝ) * (b / M - 1)) :=
          mul_le_mul h1 h2pow (by positivity) (by positivity)
      _ = Real.exp (a / M - 1 + (r : ℝ) * (b / M - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp 0 := by
          congr 1
          have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hM_eq : a + (r : ℝ) * b = ((r + 1 : ℕ) : ℝ) * M := by
            dsimp only [M]; field_simp [hr1]
          have hsum : (a + (r : ℝ) * b) / M = ((r + 1 : ℕ) : ℝ) := by
            rw [hM_eq, mul_div_cancel_right₀ _ hM_pos.ne']
          push_cast at hsum ⊢
          have : a / M + (r : ℝ) * (b / M) = (a + (r : ℝ) * b) / M := by ring
          linarith
      _ = 1 := Real.exp_zero
  have hMpow_pos : 0 < M ^ (r + 1) := pow_pos hM_pos _
  have hmul : (a * b ^ r) / M ^ (r + 1) ≤ 1 := by
    have heq : (a / M) * (b / M) ^ r = (a * b ^ r) / M ^ (r + 1) := by
      rw [div_pow b M, div_mul_div_comm, ← pow_succ']
    rw [← heq]; exact hprod
  exact (div_le_one hMpow_pos).mp hmul

/-- AM-GM upper bound on `advBound`: for all `r ≥ 1` and `Q : ℕ`,
`advBound r Q ≤ (1 + Q / r)^r`. -/
theorem advBound_le_pow {r : ℕ} (hr : 1 ≤ r) :
    ∀ Q : ℕ, (advBound r Q : ℝ) ≤ (1 + (Q : ℝ) / (r : ℝ)) ^ r := by
  induction r with
  | zero => omega
  | succ r' ih =>
    intro Q
    cases r' with
    | zero =>
      simp only [advBound, Nat.zero_add, Nat.cast_one, div_one, pow_one]
      have hsup : (Finset.range (Q + 1)).sup (fun q => (1 + q) * 1) ≤ 1 + Q := by
        refine Finset.sup_le fun q hq => ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega
      exact_mod_cast hsup
    | succ r'' =>
      set r1 := r'' + 1
      have hr1 : 1 ≤ r1 := by omega
      have hsup_le : ∀ q ∈ Finset.range (Q + 1),
          (((1 + q) * advBound r1 (Q - q) : ℕ) : ℝ) ≤
            (1 + (Q : ℝ) / ((r1 + 1 : ℕ) : ℝ)) ^ (r1 + 1) := by
        intro q hq
        have hq_le : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hih := ih hr1 (Q - q)
        have hcast : (((1 + q) * advBound r1 (Q - q) : ℕ) : ℝ) =
            (1 + (q : ℝ)) * (advBound r1 (Q - q) : ℝ) := by push_cast; ring
        rw [hcast]
        have ha : (0 : ℝ) < 1 + (q : ℝ) := by positivity
        have hb : (0 : ℝ) < 1 + ((Q - q : ℕ) : ℝ) / (r1 : ℝ) := by positivity
        have h1 : (1 + (q : ℝ)) * (advBound r1 (Q - q) : ℝ) ≤
            (1 + (q : ℝ)) * (1 + ((Q - q : ℕ) : ℝ) / (r1 : ℝ)) ^ r1 :=
          mul_le_mul_of_nonneg_left hih ha.le
        refine h1.trans ?_
        have hgm := weighted_am_gm_pow ha hb r1
        refine hgm.trans (le_of_eq ?_)
        congr 1
        have hsub : ((Q - q : ℕ) : ℝ) = (Q : ℝ) - (q : ℝ) := Nat.cast_sub hq_le
        have hr1_ne : (r1 : ℝ) ≠ 0 := by positivity
        have hr2_ne : ((r1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hsub]
        push_cast
        field_simp [hr1_ne, hr2_ne]
        ring
      exact nat_sup_cast_le (Finset.range (Q + 1)) (fun q => (1 + q) * advBound r1 (Q - q))
        (by positivity) hsup_le

/-- Unconditional Gerbner–Vizer (2016) `r`-round adaptive adversary on finite ground set `U`:
for any `r`-round deterministic adaptive IS algorithm on `V` with `alg.maxQueries ≤ Q` and any
set `E` of non-diagonal candidate edges with `advBound r Q ≤ E.card`, there exists `F ⊆ E` with
`E.card - F.card ≤ advBound r Q` on which `alg` fails to find an edge. -/
private theorem gerbner_vizer_adversary {V : Type*} :
    ∀ (r Q : ℕ) (alg : DetAdaptiveAlg V (Option (Sym2 V)) r),
      alg.maxQueries ≤ Q →
      ∀ E : Finset (Sym2 V), (∀ e ∈ E, ¬ e.IsDiag) → advBound r Q ≤ E.card →
        ∃ F : Finset (Sym2 V), F ⊆ E ∧ E.card - F.card ≤ advBound r Q ∧
          ¬ FindsEdge (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
            (alg.eval (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))))
  | 0, Q, .done out, _, E, hnd, hcard => by
    classical
    cases out with
    | none =>
      refine ⟨E, Finset.Subset.rfl, by simp, ?_⟩
      intro hfe
      have hE_ne : E.Nonempty := Finset.card_pos.mp (by simpa [advBound] using hcard)
      rcases hE_ne with ⟨e, he⟩
      have hG_ne : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet.Nonempty := by
        refine ⟨e, ?_⟩
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨he, hnd e he⟩
      have := hfe.2 hG_ne
      rw [DetAdaptiveAlg.eval_done] at this
      simp at this
    | some e =>
      refine ⟨E.erase e, Finset.erase_subset e E, ?_, ?_⟩
      · have : E.card - 1 ≤ (E.erase e).card := Finset.pred_card_le_card_erase
        simp only [advBound]; omega
      · intro hfe
        have he_mem : e ∈ (SimpleGraph.fromEdgeSet
            ((E.erase e : Finset (Sym2 V)) : Set (Sym2 V))).edgeSet :=
          hfe.1 e rfl
        rw [SimpleGraph.edgeSet_fromEdgeSet] at he_mem
        exact Finset.notMem_erase e E he_mem.1
  | r + 1, Q, .round q queries next, hmax, E, hnd, hcard => by
    classical
    rw [DetAdaptiveAlg.maxQueries_round] at hmax
    have hq_le : q ≤ Q := by omega
    set M : ℕ := advBound r (Q - q)
    have hbound_le : (1 + q) * M ≤ advBound (r + 1) Q :=
      Finset.le_sup (f := fun q' => (1 + q') * advBound r (Q - q'))
        (Finset.mem_range.mpr (by omega))
    have hE_ge : (1 + q) * M ≤ E.card := hbound_le.trans hcard
    let hit (j : Fin q) (A : Finset (Sym2 V)) : Finset (Sym2 V) :=
      A.filter fun e => ∀ w ∈ e, w ∈ queries j
    let zeroCount (A : Finset (Sym2 V)) : ℕ :=
      (Finset.univ.filter fun j : Fin q => hit j A = ∅).card
    let goodSets : Finset (Finset (Sym2 V)) :=
      E.powerset.filter fun A => E.card ≤ A.card + M * zeroCount A
    have hE_good : E ∈ goodSets := by
      simp only [goodSets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.rfl, by omega⟩
    obtain ⟨E', hE'_good, hE'_min⟩ :=
      Finset.exists_min_image goodSets Finset.card ⟨E, hE_good⟩
    have hE'_sub : E' ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hE'_good).1
    have hE'_ineq : E.card ≤ E'.card + M * zeroCount E' := (Finset.mem_filter.mp hE'_good).2
    -- Every query hits either `0` or `≥ M + 1` edges of `E'`
    have hdichot : ∀ j : Fin q, hit j E' = ∅ ∨ M + 1 ≤ (hit j E').card := by
      intro j
      by_contra hbad
      push Not at hbad
      have hpos : 0 < (hit j E').card := Finset.card_pos.mpr hbad.1
      have hleM : (hit j E').card ≤ M := by omega
      let E'' := E' \ hit j E'
      have hsub_hit : hit j E' ⊆ E' := Finset.filter_subset _ _
      have hcard'' : E''.card + (hit j E').card = E'.card :=
        Finset.card_sdiff_add_card_eq_card hsub_hit
      have hhit_empty : hit j E'' = ∅ := by
        ext e
        simp only [hit, E'', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heE', hnot⟩, hall⟩
        exact hnot ⟨heE', hall⟩
      have hssub : Finset.univ.filter (fun i : Fin q => hit i E' = ∅) ⊂
          Finset.univ.filter (fun i : Fin q => hit i E'' = ∅) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit_empty⟩, ?_⟩
          simp [Finset.nonempty_iff_ne_empty.mp hbad.1]
        · intro i hi
          have hi0 : hit i E' = ∅ := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he' : e ∈ hit i E' := Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
          rw [hi0] at he'; exact Finset.notMem_empty e he'
      have hzc_lt : zeroCount E' < zeroCount E'' := Finset.card_lt_card hssub
      have hE''_good : E'' ∈ goodSets := by
        simp only [goodSets, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset.trans hE'_sub, ?_⟩
        have hmul : M * (zeroCount E' + 1) ≤ M * zeroCount E'' := Nat.mul_le_mul_left M (by omega)
        nlinarith
      have hle := hE'_min E'' hE''_good
      omega
    have hzc_le : zeroCount E' ≤ q := by
      calc zeroCount E' ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
        _ = q := Fintype.card_fin q
    have hE'_geM : M ≤ E'.card := by
      have : M * zeroCount E' ≤ M * q := Nat.mul_le_mul_left M hzc_le
      nlinarith
    have hE_drop : E.card - E'.card ≤ q * M := by
      have h1 : M * zeroCount E' ≤ q * M := by
        rw [mul_comm q M]; exact Nat.mul_le_mul_left M hzc_le
      omega
    let ans₀ : Fin q → Bool := fun j => decide ((hit j E').Nonempty)
    have hnext_max : (next ans₀).maxQueries ≤ Q - q := by
      have hle : (next ans₀).maxQueries ≤ Finset.univ.sup (fun a => (next a).maxQueries) :=
        Finset.le_sup (f := fun a => (next a).maxQueries) (Finset.mem_univ ans₀)
      omega
    obtain ⟨F, hFE', hF_drop, hF_fail⟩ :=
      gerbner_vizer_adversary r (Q - q) (next ans₀) hnext_max E'
        (fun e he => hnd e (hE'_sub he)) hE'_geM
    -- Show `fromEdgeSet F` produces round-1 answer vector `ans₀`!
    have hans_eq : (fun j : Fin q =>
        isQuery (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) (queries j)) = ans₀ := by
      funext j
      apply Bool.eq_iff_iff.mpr
      dsimp only [ans₀]
      rw [decide_eq_true_eq, isQuery_eq_true_iff]
      rcases hdichot j with hj0 | hjM
      · constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          rw [SimpleGraph.fromEdgeSet_adj] at hxy
          have hmem : s(x, y) ∈ hit j E' := by
            refine Finset.mem_filter.mpr ⟨hFE' hxy.1, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          rw [hj0] at hmem; exact (Finset.notMem_empty _ hmem).elim
        · intro hne; rw [hj0] at hne; exact (Finset.not_nonempty_empty hne).elim
      · constructor
        · intro _; exact Finset.card_pos.mp (by omega)
        · intro _
          have hcov_hit : hit j E' ⊆ hit j F ∪ (E' \ F) := by
            intro e he
            have heE' := (Finset.mem_filter.mp he).1
            have hall := (Finset.mem_filter.mp he).2
            by_cases heF : e ∈ F
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heF, hall⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨heE', heF⟩)
          have hsdiff_card : (E' \ F).card ≤ M := by
            rw [Finset.card_sdiff_of_subset hFE']; exact hF_drop
          have hhitF_pos : 0 < (hit j F).card := by
            have h1 := Finset.card_le_card hcov_hit
            have h2 := Finset.card_union_le (hit j F) (E' \ F)
            omega
          obtain ⟨e, he⟩ := Finset.card_pos.mp hhitF_pos
          have heF : e ∈ F := (Finset.mem_filter.mp he).1
          have hall : ∀ w ∈ e, w ∈ queries j := (Finset.mem_filter.mp he).2
          have hne_diag : ¬ e.IsDiag := hnd e (hE'_sub (hFE' heF))
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hne_diag
            refine ⟨x, hall x (Sym2.mem_mk_left x y), y, hall y (Sym2.mem_mk_right x y), ?_⟩
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨heF, hxy⟩
    refine ⟨F, hFE'.trans hE'_sub, ?_, ?_⟩
    · have hF_le_E' : F.card ≤ E'.card := Finset.card_le_card hFE'
      have hE'_le_E : E'.card ≤ E.card := Finset.card_le_card hE'_sub
      have hmul_eq : (1 + q) * M = M + q * M := by ring
      have htotal : E.card - F.card ≤ (1 + q) * M := by omega
      exact htotal.trans hbound_le
    · rw [DetAdaptiveAlg.eval_round, hans_eq]
      exact hF_fail

/-- Exact unconditional Gerbner–Vizer (2016) `r`-round lower bound for ALL `r ≥ 1` and finite `V`:
`r · (C(n, 2)^(1/r) - 1) ≤ alg.maxQueries`. -/
theorem lemma_det_rounds_lower_exact {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (alg : DetAdaptiveAlg V (Option (Sym2 V)) r)
    (h : DetAdaptiveFindsEdge alg Set.univ) :
    (r : ℝ) * (((Fintype.card V).choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1) ≤
      (alg.maxQueries : ℝ) := by
  classical
  let E : Finset (Sym2 V) := Finset.univ.filter fun e => ¬ e.IsDiag
  have hE_card : E.card = (Fintype.card V).choose 2 := by
    have h1 : E.card = Fintype.card {e : Sym2 V // ¬ e.IsDiag} := by
      rw [Fintype.card_subtype]
    rw [h1, card_offDiag_sym2]
  have hlt : (Fintype.card V).choose 2 < advBound r alg.maxQueries := by
    by_contra hge
    push Not at hge
    obtain ⟨F, _, _, hfail⟩ := gerbner_vizer_adversary r alg.maxQueries alg le_rfl E
      (fun e he => (Finset.mem_filter.mp he).2) (hE_card.symm ▸ hge)
    exact hfail (h _ (Set.mem_univ _))
  have hpow : ((Fintype.card V).choose 2 : ℝ) ≤
      (1 + (alg.maxQueries : ℝ) / (r : ℝ)) ^ r :=
    le_trans (by exact_mod_cast hlt.le) (advBound_le_pow hr alg.maxQueries)
  have hbase_nn : 0 ≤ 1 + (alg.maxQueries : ℝ) / (r : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrpow : ((Fintype.card V).choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤
      1 + (alg.maxQueries : ℝ) / (r : ℝ) := by
    calc ((Fintype.card V).choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ))
        ≤ ((1 + (alg.maxQueries : ℝ) / (r : ℝ)) ^ r) ^ ((1 : ℝ) / (r : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = ((1 + (alg.maxQueries : ℝ) / (r : ℝ)) ^ (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = 1 + (alg.maxQueries : ℝ) / (r : ℝ) := by
          rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hsub : ((Fintype.card V).choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1 ≤
      (alg.maxQueries : ℝ) / (r : ℝ) := by linarith
  have hmul := (le_div_iff₀ hr_pos).mp hsub
  linarith

/-- **Lemma `\label{thm:LDrounds}`** (`main.tex:669-671`, Gerbner–Vizer 2016):
For `|V| ≥ 4` and `1 ≤ r ≤ log₂ |V|`, any deterministic `r`-round adaptive IS algorithm finding
an edge in every graph requires at least `(1/4) · r · |V|^(2/r)` queries. -/
theorem lemma_det_rounds_lower {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hn : 4 ≤ Fintype.card V) (hr_le : (r : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ))
    (alg : DetAdaptiveAlg V (Option (Sym2 V)) r) (h : DetAdaptiveFindsEdge alg Set.univ) :
    (1 : ℝ) / 4 * (r : ℝ) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤
      (alg.maxQueries : ℝ) := by
  set n := Fintype.card V
  have hexact := lemma_det_rounds_lower_exact hr alg h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hR : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this
      linarith
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.cast_one, div_one, Real.rpow_one, one_mul, mul_one] at hexact ⊢
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hR : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this
      linarith
    nlinarith
  · have hr2 : 2 ≤ r := by omega
    have h4pow : (1 : ℝ) / 2 ≤ ((1 : ℝ) / 4) ^ ((1 : ℝ) / (r : ℝ)) := by
      have h1 : (1 : ℝ) / 2 = ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) := by
        rw [show (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2))
    have hpow_ge : (1 : ℝ) / 2 * (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤
        (n.choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      calc (1 : ℝ) / 2 * (n : ℝ) ^ ((2 : ℝ) / (r : ℝ))
          ≤ ((1 : ℝ) / 4) ^ ((1 : ℝ) / (r : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by gcongr
        _ = ((1 : ℝ) / 4) ^ ((1 : ℝ) / (r : ℝ)) * ((n : ℝ) ^ 2) ^ ((1 : ℝ) / (r : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; ring
        _ = ((1 : ℝ) / 4 * (n : ℝ) ^ 2) ^ ((1 : ℝ) / (r : ℝ)) :=
            (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ = ((n : ℝ) ^ 2 / 4) ^ ((1 : ℝ) / (r : ℝ)) := by ring_nf
        _ ≤ (n.choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hchoose_ge (by positivity)
    have hn_rpow_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by
      have h2r : (2 : ℝ) ^ (r : ℝ) ≤ (n : ℝ) := by
        calc (2 : ℝ) ^ (r : ℝ)
            ≤ (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le
          _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
      calc (4 : ℝ) = ((2 : ℝ) ^ (r : ℝ)) ^ ((2 : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hr_pos.ne',
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        _ ≤ (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h2r (by positivity)
    have hstep : (1 : ℝ) / 4 * (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤
        (n.choose 2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hr_pos.le
    linarith

/-- **Refutation of uniform `Ω(r · n^(2/r))` without `r ≤ O(log₂ n)`** (`main.tex:669-671`):
for any constant `c > 0` and any `n ≥ 2`, choosing `r > 6 ⌈log₂ n⌉ / c` gives an `r`-round
algorithm (padded Appendix B.4 binary search) using fewer than `c · r · n^(2/r)` queries. -/
theorem counterexample_det_rounds_large_r {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (r : ℕ) (alg : DetAdaptiveAlg (Fin n) (Option (Sym2 (Fin n))) r),
      1 ≤ r ∧ DetAdaptiveFindsEdge alg Set.univ ∧
      (alg.maxQueries : ℝ) < c * (r : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by
  let r₀ := Nat.ceil (Real.logb 2 (Fintype.card (Fin n) : ℝ))
  let r := max r₀ (Nat.ceil ((6 * (r₀ : ℝ)) / c) + 1)
  obtain ⟨alg₀, _, hmax₀, hfinds₀⟩ := lemma_binary_search (Fin n) (by simpa using hn)
  have hr₀_le : r₀ ≤ r := le_max_left _ _
  have hr_pos : 1 ≤ r := by
    have : 1 ≤ Nat.ceil ((6 * (r₀ : ℝ)) / c) + 1 := by omega
    exact this.trans (le_max_right _ _)
  refine ⟨r, alg₀.castRoundsLe hr₀_le, hr_pos, fun G _ => ?_, ?_⟩
  · rw [DetAdaptiveAlg.eval_castRoundsLe]; exact hfinds₀ G (Set.mem_univ _)
  · rw [DetAdaptiveAlg.maxQueries_castRoundsLe]
    have h1 : (alg₀.maxQueries : ℝ) ≤ 6 * (r₀ : ℝ) := by
      dsimp only [r₀]; exact_mod_cast hmax₀
    have h2 : 6 * (r₀ : ℝ) / c < (r : ℝ) := by
      have hceil : 6 * (r₀ : ℝ) / c ≤ (Nat.ceil (6 * (r₀ : ℝ) / c) : ℝ) := Nat.le_ceil _
      have hr_ge : Nat.ceil (6 * (r₀ : ℝ) / c) + 1 ≤ r := le_max_right _ _
      have hr_geR : (Nat.ceil (6 * (r₀ : ℝ) / c) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_ge
      linarith
    have h3 : 6 * (r₀ : ℝ) < c * (r : ℝ) := by
      have := (div_lt_iff₀ hc).mp h2
      linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    have h4 : c * (r : ℝ) ≤ c * (r : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (r : ℝ)) := by
      nlinarith [show (0 : ℝ) < c * (r : ℝ) by positivity]
    linarith

end RoundsLowerBound

end Papers.arxiv_2207_02344
