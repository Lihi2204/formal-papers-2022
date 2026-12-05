module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Variations
   on the Missionaries and Cannibals Problem", arXiv:2210.12269,
   https://arxiv.org/abs/2210.12269. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12269.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Equal-Count Missionaries and Cannibals (`d = 0, M = C`) and Proposition 1

This module formalizes the equal-count (`M = C`, `d = 0`) solvability classification and
Proposition 1 of Spahn and Zeilberger (`arXiv:2210.12269`):

- `Papers.arxiv_2210_12269.equalCounts_boat2_solvable_iff`: for `1 ≤ n`, `(n, n, 2, 0)` is
  solvable iff `n ≤ 3`.
- `Papers.arxiv_2210_12269.equalCounts_boat3_solvable_iff`: for `1 ≤ n`, `(n, n, 3, 0)` is
  solvable iff `n ≤ 5`.
- `Papers.arxiv_2210_12269.equalCounts_boatGeFour_solvable`: for `1 ≤ n` and `4 ≤ B`,
  `(n, n, B, 0)` is solvable.
- `Papers.arxiv_2210_12269.prop1_equalCounts_boat4_minLength`: for `7 ≤ i`, the minimum crossing
  length of `(i, i, 4, 0)` is `2 * i - 3`.
- `Papers.arxiv_2210_12269.prop1_equalCounts_boat4_solutionCount`: for `7 ≤ i`, the number of
  shortest solutions to `(i, i, 4, 0)` is `361`.

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2210_12269

open Digraph TauCeti

/-! ### Bank legality characterization and reachability helpers -/

private lemma isLegalBank_equalCounts_iff (n m c : ℕ) (hm : m ≤ n) (hc : c ≤ n) :
    isLegalBank n n 0 m c ↔ m = 0 ∨ m = n ∨ m = c := by
  rw [isLegalBank_def]
  constructor
  · rintro ⟨_, _, h1, h2⟩
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · by_cases hmn : m = n
      · exact Or.inr (Or.inl hmn)
      · right; right
        by_cases hc0 : c = 0
        · have := h2 (by omega) (by omega); omega
        · by_cases hcn : c = n
          · have := h1 (by omega) (by omega); omega
          · have := h1 (by omega) (by omega); have := h2 (by omega) (by omega); omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨hm, hc, by omega, ?_⟩; omega
    · refine ⟨hm, hc, ?_, by omega⟩; omega
    · refine ⟨hm, hc, ?_, ?_⟩ <;> omega

private lemma isLegalState_equalCounts_iff (n : ℕ) (s : MCState n n) :
    isLegalState n n 0 s ↔ s.1.val = 0 ∨ s.1.val = n ∨ s.1.val = s.2.1.val := by
  rw [isLegalState_iff]
  exact isLegalBank_equalCounts_iff n s.1.val s.2.1.val
    (Nat.lt_succ_iff.mp s.1.isLt) (Nat.lt_succ_iff.mp s.2.1.isLt)

private lemma not_mcSolvable_of_invariant {M C B d : ℕ} (I : MCState M C → Prop)
    (hstart : I (mcStart M C))
    (hstep : ∀ u v, I u → (mcDigraph M C B d).Adj u v → I v)
    (hgoal : ¬ I (mcGoal M C)) : ¬ mcSolvable M C B d := by
  rw [mcSolvable_iff_reflTransGen]
  intro hreach
  suffices ∀ v, Relation.ReflTransGen (mcDigraph M C B d).Adj (mcStart M C) v → I v from
    hgoal (this _ hreach)
  intro v hv
  induction hv with
  | refl => exact hstart
  | tail _ hadj ih => exact hstep _ _ ih hadj

private def mkState (M C m c : ℕ) (b : Bool) (hm : m ≤ M := by omega)
    (hc : c ≤ C := by omega) : MCState M C :=
  (⟨m, Nat.lt_succ_of_le hm⟩, ⟨c, Nat.lt_succ_of_le hc⟩, b)

private lemma rStep {M C B d : ℕ} {u v w : MCState M C}
    (h1 : (mcDigraph M C B d).Adj u v)
    (h2 : Relation.ReflTransGen (mcDigraph M C B d).Adj v w) :
    Relation.ReflTransGen (mcDigraph M C B d).Adj u w :=
  Relation.ReflTransGen.head h1 h2

private def chainOk {M C B d : ℕ} : MCState M C → List (MCState M C) → MCState M C → Prop
  | u, [], w => (mcDigraph M C B d).Adj u w
  | u, v :: vs, w => (mcDigraph M C B d).Adj u v ∧ chainOk (B := B) (d := d) v vs w

private instance instDecidableChainOk {M C B d : ℕ} (u : MCState M C) (l : List (MCState M C))
    (w : MCState M C) : Decidable (chainOk (B := B) (d := d) u l w) := by
  induction l generalizing u with
  | nil => exact instDecidableRelMcDigraphAdj M C B d u w
  | cons v vs ih =>
      exact instDecidableAnd (dp := instDecidableRelMcDigraphAdj M C B d u v) (dq := ih v)

private lemma reach_of_chainOk {M C B d : ℕ} {u w : MCState M C} (l : List (MCState M C))
    (h : chainOk (B := B) (d := d) u l w) :
    Relation.ReflTransGen (mcDigraph M C B d).Adj u w := by
  induction l generalizing u with
  | nil => exact Relation.ReflTransGen.single h
  | cons v vs ih => exact Relation.ReflTransGen.head h.1 (ih h.2)

private lemma mcSolvable_mono_boat {M C B₁ B₂ d : ℕ} (hB : B₁ ≤ B₂)
    (h : mcSolvable M C B₁ d) : mcSolvable M C B₂ d := by
  rw [mcSolvable_iff_reflTransGen] at h ⊢
  generalize mcGoal M C = t at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    refine ih.tail ?_
    rw [mcDigraph_adj_iff] at huv ⊢
    rcases huv with ⟨hu, hv, ⟨h1, h2, h3, h4, hb⟩ | ⟨h1, h2, h3, h4, hb⟩⟩
    · exact ⟨hu, hv, Or.inl ⟨h1, h2, h3, h4, hb.1, le_trans hb.2.1 hB, hb.2.2⟩⟩
    · exact ⟨hu, hv, Or.inr ⟨h1, h2, h3, h4, hb.1, le_trans hb.2.1 hB, hb.2.2⟩⟩

/-! ### Exact `d = 0, M = C` solvability classification -/

private lemma equalCounts_not_solvable_small_boat (n B : ℕ)
    (hB1 : 1 ≤ B) (hB3 : B ≤ 3) (hn : 2 * B ≤ n) : ¬ mcSolvable n n B 0 := by
  let I : MCState n n → Prop := fun s ↦
    (s.2.2 = true ∧ (s.1.val = n ∨ (s.1.val = s.2.1.val ∧ n - (B - 1) ≤ s.1.val))) ∨
    (s.2.2 = false ∧ (s.1.val = n ∨ (s.1.val = s.2.1.val ∧ n - B ≤ s.1.val)))
  refine not_mcSolvable_of_invariant I (Or.inl ⟨rfl, Or.inl rfl⟩) ?_ ?_
  · intro u v hu hadj
    rw [mcDigraph_adj_iff] at hadj
    obtain ⟨_, hv_leg, hdir⟩ := hadj
    rw [isLegalState_equalCounts_iff] at hv_leg
    have hv1 : v.1.val ≤ n := Nat.lt_succ_iff.mp v.1.isLt
    rcases hdir with ⟨hb1, hb2, hm, hc, hboat⟩ | ⟨hb1, hb2, hm, hc, hboat⟩
    · rw [isLegalBoat_def] at hboat
      rcases hu with ⟨_, hu_m⟩ | ⟨hu_f, _⟩
      · right; refine ⟨hb2, ?_⟩; omega
      · simp [hb1] at hu_f
    · rw [isLegalBoat_def] at hboat
      rcases hu with ⟨hu_t, _⟩ | ⟨_, hu_m⟩
      · simp [hb1] at hu_t
      · left; refine ⟨hb2, ?_⟩; omega
  · simp only [I, mcGoal_fst, mcGoal_snd_fst, mcGoal_snd_snd]; omega

/-- For `1 ≤ n`, the equal-count puzzle with boat capacity `B = 2` and safety margin `d = 0` is
solvable if and only if `n ≤ 3`. -/
theorem equalCounts_boat2_solvable_iff (n : ℕ) (hn : 1 ≤ n) :
    mcSolvable n n 2 0 ↔ n ≤ 3 := by
  constructor
  · intro hsolv; by_contra hgt
    exact equalCounts_not_solvable_small_boat n 2 (by omega) (by omega) (by omega) hsolv
  · intro hle
    rw [mcSolvable_iff_reflTransGen]
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    clear hn hle
    rcases hcases with rfl | rfl | rfl
    · exact Relation.ReflTransGen.single (by decide)
    · exact reach_of_chainOk
        [mkState 2 2 2 0 false, mkState 2 2 2 1 true, mkState 2 2 0 1 false,
         mkState 2 2 0 2 true] (by decide)
    · exact reach_of_chainOk
        [mkState 3 3 3 1 false, mkState 3 3 3 2 true, mkState 3 3 3 0 false,
         mkState 3 3 3 1 true, mkState 3 3 1 1 false, mkState 3 3 2 2 true,
         mkState 3 3 0 2 false, mkState 3 3 0 3 true, mkState 3 3 0 1 false,
         mkState 3 3 0 2 true] (by decide)

/-- For `1 ≤ n`, the equal-count puzzle with boat capacity `B = 3` and safety margin `d = 0` is
solvable if and only if `n ≤ 5`. -/
theorem equalCounts_boat3_solvable_iff (n : ℕ) (hn : 1 ≤ n) :
    mcSolvable n n 3 0 ↔ n ≤ 5 := by
  constructor
  · intro hsolv; by_contra hgt
    exact equalCounts_not_solvable_small_boat n 3 (by omega) (by omega) (by omega) hsolv
  · intro hle
    by_cases h3 : n ≤ 3
    · exact mcSolvable_mono_boat (by omega) ((equalCounts_boat2_solvable_iff n hn).mpr h3)
    · rw [mcSolvable_iff_reflTransGen]
      have hcases : n = 4 ∨ n = 5 := by omega
      clear hn hle h3
      rcases hcases with rfl | rfl
      · exact reach_of_chainOk
          [mkState 4 4 4 1 false, mkState 4 4 4 2 true, mkState 4 4 4 0 false,
           mkState 4 4 4 1 true, mkState 4 4 1 1 false, mkState 4 4 2 2 true,
           mkState 4 4 0 2 false, mkState 4 4 0 3 true] (by decide)
      · exact reach_of_chainOk
          [mkState 5 5 5 2 false, mkState 5 5 5 3 true, mkState 5 5 5 0 false,
           mkState 5 5 5 2 true, mkState 5 5 2 2 false, mkState 5 5 3 3 true,
           mkState 5 5 0 3 false, mkState 5 5 0 5 true, mkState 5 5 0 2 false,
           mkState 5 5 0 3 true] (by decide)

private lemma mkState_start (M C : ℕ) :
    mkState M C M C true le_rfl le_rfl = mcStart M C := by
  ext <;> simp [mkState]

private lemma adj_equal_bwd (n a : ℕ) (ha : a + 1 ≤ n) :
    (mcDigraph n n 4 0).Adj
      (mkState n n a a false (by omega) (by omega))
      (mkState n n (a + 1) (a + 1) true ha ha) := by
  rw [mcDigraph_adj_iff]
  refine ⟨(isLegalState_equalCounts_iff n _).mpr (Or.inr (Or.inr rfl)),
    (isLegalState_equalCounts_iff n _).mpr (Or.inr (Or.inr rfl)),
    Or.inr ⟨rfl, rfl, by dsimp [mkState]; omega, by dsimp [mkState]; omega, ?_⟩⟩
  rw [isLegalBoat_def]; dsimp [mkState]; omega

private lemma adj_equal_fwd (n m : ℕ) (hm : m + 2 ≤ n) :
    (mcDigraph n n 4 0).Adj
      (mkState n n (m + 2) (m + 2) true hm hm)
      (mkState n n m m false (by omega) (by omega)) := by
  rw [mcDigraph_adj_iff]
  refine ⟨(isLegalState_equalCounts_iff n _).mpr (Or.inr (Or.inr rfl)),
    (isLegalState_equalCounts_iff n _).mpr (Or.inr (Or.inr rfl)),
    Or.inl ⟨rfl, rfl, by dsimp [mkState]; omega, by dsimp [mkState]; omega, ?_⟩⟩
  rw [isLegalBoat_def]; dsimp [mkState]; omega

/-- For `1 ≤ n` and `4 ≤ B`, the equal-count puzzle `(n, n, B, 0)` is always solvable by
alternating `(2, 2)` forward and `(1, 1)` backward. -/
theorem equalCounts_boatGeFour_solvable (n B : ℕ) (hn : 1 ≤ n) (hB : 4 ≤ B) :
    mcSolvable n n B 0 := by
  refine mcSolvable_mono_boat hB ?_
  rw [mcSolvable_iff_reflTransGen]
  suffices ∀ k, 1 ≤ k → (hk : k ≤ n) →
      Relation.ReflTransGen (mcDigraph n n 4 0).Adj
        (mkState n n k k true hk hk) (mcGoal n n) by
    rw [← mkState_start n n]; exact this n hn le_rfl
  intro k
  induction k with
  | zero => intro h0; omega
  | succ m ih =>
    intro hm hk
    by_cases hle2 : m + 1 ≤ 2
    · refine Relation.ReflTransGen.single ?_
      rw [mcDigraph_adj_iff]
      refine ⟨(isLegalState_equalCounts_iff n _).mpr (Or.inr (Or.inr rfl)),
        (isLegalState_equalCounts_iff n _).mpr (Or.inl rfl),
        Or.inl ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, ?_⟩⟩
      rw [isLegalBoat_def]; simp only [mkState, mcGoal_fst, mcGoal_snd_fst]; omega
    · have h1 := adj_equal_fwd n (m - 1) (by omega)
      have h2 := adj_equal_bwd n (m - 1) (by omega)
      have heq1 : mkState n n (m + 1) (m + 1) true hk hk =
          mkState n n (m - 1 + 2) (m - 1 + 2) true (by omega) (by omega) := by
        ext <;> simp [mkState] <;> omega
      have heq2 : mkState n n (m - 1 + 1) (m - 1 + 1) true (by omega) (by omega) =
          mkState n n m m true (by omega) (by omega) := by
        ext <;> simp [mkState] <;> omega
      rw [heq1]; rw [heq2] at h2
      exact rStep h1 (rStep h2 (ih (by omega) (by omega)))

/-! ### Exact shortest-path length and count `361` for `(i, i, 4, 0)`, `i ≥ 7` -/

private lemma adjMatrix_pow_eq_mcWalkDP (n t : ℕ) (v : MCState n n) :
    ((mcDigraph n n 4 0).adjMatrix ℕ ^ t) (mcStart n n) v = mcWalkDP n n 4 0 t v := by
  rw [mcWalkDP_eq_card_finsetWalkLength, Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength]
  simp

private lemma adjMatrix_transpose_eq (n : ℕ) :
    Matrix.transpose ((mcDigraph n n 4 0).adjMatrix ℕ) = (mcDigraph n n 4 0).adjMatrix ℕ := by
  ext u v
  simp only [Matrix.transpose_apply, Digraph.adjMatrix_apply]
  have hsym : (mcDigraph n n 4 0).Adj v u ↔ (mcDigraph n n 4 0).Adj u v :=
    ⟨fun h ↦ (mcDigraph_isSymmetric n n 4 0) h, fun h ↦ (mcDigraph_isSymmetric n n 4 0) h⟩
  simp [hsym]

private lemma adjMatrix_pow_symm (n t : ℕ) (u v : MCState n n) :
    ((mcDigraph n n 4 0).adjMatrix ℕ ^ t) u v =
      ((mcDigraph n n 4 0).adjMatrix ℕ ^ t) v u := by
  have hT : Matrix.transpose ((mcDigraph n n 4 0).adjMatrix ℕ ^ t) =
      (mcDigraph n n 4 0).adjMatrix ℕ ^ t := by
    rw [Matrix.transpose_pow, adjMatrix_transpose_eq]
  simpa [Matrix.transpose_apply] using congrFun (congrFun hT v) u

private def equalCountsRevIso (n : ℕ) :
    (mcDigraph n n 4 0).Iso (mcDigraph n n 4 0) where
  toEquiv := mcReverseEquiv n n
  map_rel_iff' := by
    intro u v
    have hleg1 := isLegalState_mcReverseEquiv_iff n n 0 u
    have hleg2 := isLegalState_mcReverseEquiv_iff n n 0 v
    simp only [mcDigraph_adj_iff, hleg1, hleg2, mcReverseEquiv_apply_fst,
      mcReverseEquiv_apply_snd_fst, mcReverseEquiv_apply_snd_snd]
    have hm1 : u.1.val ≤ n := Nat.lt_succ_iff.mp u.1.isLt
    have hm2 : v.1.val ≤ n := Nat.lt_succ_iff.mp v.1.isLt
    have hc1 : u.2.1.val ≤ n := Nat.lt_succ_iff.mp u.2.1.isLt
    have hc2 : v.2.1.val ≤ n := Nat.lt_succ_iff.mp v.2.1.isLt
    constructor
    · rintro ⟨hu, hv, ⟨h1, h2, h3, h4, hboat⟩ | ⟨h1, h2, h3, h4, hboat⟩⟩
      · refine ⟨hu, hv, Or.inr ⟨by simpa using h1, by simpa using h2, by omega, by omega, ?_⟩⟩
        rw [show v.1.val - u.1.val = (n - u.1.val) - (n - v.1.val) by omega,
            show v.2.1.val - u.2.1.val = (n - u.2.1.val) - (n - v.2.1.val) by omega]; exact hboat
      · refine ⟨hu, hv, Or.inl ⟨by simpa using h1, by simpa using h2, by omega, by omega, ?_⟩⟩
        rw [show u.1.val - v.1.val = (n - v.1.val) - (n - u.1.val) by omega,
            show u.2.1.val - v.2.1.val = (n - v.2.1.val) - (n - u.2.1.val) by omega]; exact hboat
    · rintro ⟨hu, hv, ⟨h1, h2, h3, h4, hboat⟩ | ⟨h1, h2, h3, h4, hboat⟩⟩
      · refine ⟨hu, hv, Or.inr ⟨by simp [h1], by simp [h2], by omega, by omega, ?_⟩⟩
        rw [show (n - v.1.val) - (n - u.1.val) = u.1.val - v.1.val by omega,
            show (n - v.2.1.val) - (n - u.2.1.val) = u.2.1.val - v.2.1.val by omega]; exact hboat
      · refine ⟨hu, hv, Or.inl ⟨by simp [h1], by simp [h2], by omega, by omega, ?_⟩⟩
        rw [show (n - u.1.val) - (n - v.1.val) = v.1.val - u.1.val by omega,
            show (n - u.2.1.val) - (n - v.2.1.val) = v.2.1.val - u.2.1.val by omega]; exact hboat

private lemma adjMatrix_pow_to_goal_eq_mcWalkDP (n t : ℕ) (u : MCState n n) :
    ((mcDigraph n n 4 0).adjMatrix ℕ ^ t) u (mcGoal n n) =
      mcWalkDP n n 4 0 t (mcReverseEquiv n n u) := by
  rw [adjMatrix_pow_symm, Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength,
    mcWalkDP_eq_card_finsetWalkLength]
  simp only [Nat.cast_id]
  have h := Digraph.Iso.card_finsetWalkLength_eq (equalCountsRevIso n) t (mcGoal n n) u
  have h1 : (equalCountsRevIso n) (mcGoal n n) = mcStart n n := mcReverseEquiv_mcGoal n n
  have h2 : (equalCountsRevIso n) u = mcReverseEquiv n n u := rfl
  rw [h1, h2] at h
  exact h.symm

/-- Forward reachability support invariant for `mcWalkDP n n 4 0 t u` up to `t ≤ 2n - 8`. -/
private def fwdInv (n t : ℕ) (u : MCState n n) : Prop :=
  match t with
  | 0 => u.2.2 = true ∧ u.1.val = n ∧ u.2.1.val = n
  | 1 => u.2.2 = false ∧ ((u.1.val = n ∧ n - 4 ≤ u.2.1.val) ∨
      (u.1.val = u.2.1.val ∧ n - 2 ≤ u.1.val))
  | 2 => u.2.2 = true ∧ ((u.1.val = n ∧ n - 3 ≤ u.2.1.val) ∨
      (u.1.val = u.2.1.val ∧ n - 1 ≤ u.1.val))
  | 3 => u.2.2 = false ∧ ((u.1.val = n ∧ n - 7 ≤ u.2.1.val) ∨
      (u.1.val = u.2.1.val ∧ n - 3 ≤ u.1.val))
  | t =>
      if t % 2 = 0 then
        u.2.2 = true ∧ (u.1.val = n ∨ (u.1.val = u.2.1.val ∧ n - t / 2 ≤ u.1.val))
      else
        u.2.2 = false ∧ (u.1.val = n ∨ (u.1.val = u.2.1.val ∧ n - t / 2 - 2 ≤ u.1.val))

private lemma fwdInv_step (n : ℕ) (hn : 7 ≤ n) {t : ℕ} (ht : t + 1 ≤ 2 * n - 8)
    {u v : MCState n n} (hu : fwdInv n t u) (hadj : (mcDigraph n n 4 0).Adj u v) :
    fwdInv n (t + 1) v := by
  rw [mcDigraph_adj_iff] at hadj
  obtain ⟨_, hv_leg, hdir⟩ := hadj
  rw [isLegalState_equalCounts_iff] at hv_leg
  have hu1 : u.1.val ≤ n := Nat.lt_succ_iff.mp u.1.isLt
  have hu2 : u.2.1.val ≤ n := Nat.lt_succ_iff.mp u.2.1.isLt
  have hv1 : v.1.val ≤ n := Nat.lt_succ_iff.mp v.1.isLt
  have hv2 : v.2.1.val ≤ n := Nat.lt_succ_iff.mp v.2.1.isLt
  match t with
  | 0 =>
    rcases hu with ⟨hub, hum, huc⟩
    rcases hdir with ⟨_, hvb, hm, hc, hboat⟩ | ⟨huf, _⟩
    · rw [isLegalBoat_def] at hboat; exact ⟨hvb, by omega⟩
    · simp [hub] at huf
  | 1 =>
    rcases hu with ⟨hub, hum⟩
    rcases hdir with ⟨hut, _⟩ | ⟨_, hvb, hm, hc, hboat⟩
    · simp [hub] at hut
    · rw [isLegalBoat_def] at hboat; exact ⟨hvb, by omega⟩
  | 2 =>
    rcases hu with ⟨hub, hum⟩
    rcases hdir with ⟨_, hvb, hm, hc, hboat⟩ | ⟨huf, _⟩
    · rw [isLegalBoat_def] at hboat; exact ⟨hvb, by omega⟩
    · simp [hub] at huf
  | 3 =>
    rcases hu with ⟨hub, hum⟩
    rcases hdir with ⟨hut, _⟩ | ⟨_, hvb, hm, hc, hboat⟩
    · simp [hub] at hut
    · rw [isLegalBoat_def] at hboat
      simp only [fwdInv, show (4 : ℕ) % 2 = 0 by omega, ↓reduceIte]; exact ⟨hvb, by omega⟩
  | k + 4 =>
    simp only [fwdInv] at hu ⊢
    by_cases hev : (k + 4) % 2 = 0
    · simp only [hev, show (k + 5) % 2 ≠ 0 by omega, ↓reduceIte] at hu ⊢
      rcases hu with ⟨hub, hum⟩
      rcases hdir with ⟨_, hvb, hm, hc, hboat⟩ | ⟨huf, _⟩
      · rw [isLegalBoat_def] at hboat; exact ⟨hvb, by omega⟩
      · simp [hub] at huf
    · simp only [hev, show (k + 5) % 2 = 0 by omega, ↓reduceIte] at hu ⊢
      rcases hu with ⟨hub, hum⟩
      rcases hdir with ⟨hut, _⟩ | ⟨_, hvb, hm, hc, hboat⟩
      · simp [hub] at hut
      · rw [isLegalBoat_def] at hboat; exact ⟨hvb, by omega⟩

private lemma fwdInv_of_mcWalkDP_ne_zero (n : ℕ) (hn : 7 ≤ n) {t : ℕ} (ht : t ≤ 2 * n - 8)
    {u : MCState n n} (h : mcWalkDP n n 4 0 t u ≠ 0) : fwdInv n t u := by
  induction t generalizing u with
  | zero =>
    rw [mcWalkDP_zero] at h
    have hu : u = mcStart n n := by by_contra hne; simp [hne] at h
    subst hu; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [mcWalkDP_succ] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hw with hadj
    · exact fwdInv_step n hn ht (ih (by omega) hw) hadj
    · exact absurd rfl hw

private lemma fwdInv_even (n : ℕ) {t : ℕ} (ht : t % 2 = 0) {u : MCState n n} (h : fwdInv n t u) :
    u.2.2 = true ∧ (u.1.val = n ∨ (u.1.val = u.2.1.val ∧ n - t / 2 ≤ u.1.val)) := by
  match t with
  | 0 => exact ⟨h.1, Or.inl h.2.1⟩
  | 1 | 3 => omega
  | 2 =>
    rcases h with ⟨h1, ⟨h2, _⟩ | ⟨h2, h3⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨h2, by omega⟩⟩
  | k + 4 => simp only [fwdInv, ht, ↓reduceIte] at h; exact h

private lemma fwdInv_odd (n : ℕ) {t : ℕ} (ht : t % 2 = 1) {u : MCState n n} (h : fwdInv n t u) :
    u.2.2 = false ∧ (u.1.val = n ∨ (u.1.val = u.2.1.val ∧ n - t / 2 - 2 ≤ u.1.val)) := by
  match t with
  | 0 | 2 => omega
  | 1 | 3 =>
    rcases h with ⟨h1, ⟨h2, _⟩ | ⟨h2, h3⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨h2, by omega⟩⟩
  | k + 4 => simp only [fwdInv, show (k + 4) % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h

private lemma mcWalkCount_eq_zero_of_lt (n : ℕ) (hn : 7 ≤ n) {j : ℕ} (hj : j < 2 * n - 3) :
    mcWalkCount n n 4 0 j = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := (mcWalkCount_pos_iff_exists_walk n n 4 0 j).mp (Nat.pos_of_ne_zero hne)
  have hodd : j % 2 = 1 := hp ▸ odd_length_of_walk_start_goal p
  by_cases hle : j ≤ 2 * n - 8
  · rw [mcWalkCount_eq_mcWalkDP] at hne
    have hinv := fwdInv_odd n hodd (fwdInv_of_mcWalkDP_ne_zero n hn hle hne)
    simp only [mcGoal_fst, mcGoal_snd_fst, mcGoal_snd_snd] at hinv; omega
  · have hsplit : j = (2 * n - 8) + (j - (2 * n - 8)) := by omega
    set r := j - (2 * n - 8)
    rw [mcWalkCount_eq_adjMatrix_pow, hsplit, pow_add, Matrix.mul_apply] at hne
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := left_ne_zero_of_mul hw
    have h2 := right_ne_zero_of_mul hw
    rw [adjMatrix_pow_eq_mcWalkDP] at h1
    rw [adjMatrix_pow_to_goal_eq_mcWalkDP] at h2
    have hinv1 := fwdInv_even n (by omega) (fwdInv_of_mcWalkDP_ne_zero n hn le_rfl h1)
    have hinv2 := fwdInv_odd n (by omega) (fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h2)
    simp only [mcReverseEquiv_apply_fst, mcReverseEquiv_apply_snd_fst] at hinv2
    have hw1 : w.1.val ≤ n := Nat.lt_succ_iff.mp w.1.isLt
    omega

private lemma unique_corridor_bwd (n a : ℕ) (hn : 7 ≤ n) (ha3 : 3 ≤ a) (ha : a ≤ n - 4)
    {u : MCState n n}
    (hadj : (mcDigraph n n 4 0).Adj (mkState n n a a false (by omega) (by omega)) u)
    (hreach : ((mcDigraph n n 4 0).adjMatrix ℕ ^ (2 * a - 1)) u (mcGoal n n) ≠ 0) :
    u = mkState n n (a + 1) (a + 1) true (by omega) (by omega) := by
  rw [adjMatrix_pow_to_goal_eq_mcWalkDP] at hreach
  have hinv := fwdInv_odd n (by omega) (fwdInv_of_mcWalkDP_ne_zero n hn (by omega) hreach)
  simp only [mcReverseEquiv_apply_fst, mcReverseEquiv_apply_snd_fst,
    mcReverseEquiv_apply_snd_snd] at hinv
  rw [mcDigraph_adj_iff] at hadj
  obtain ⟨_, _, hdir⟩ := hadj
  have hu1 : u.1.val ≤ n := Nat.lt_succ_iff.mp u.1.isLt
  have hu2 : u.2.1.val ≤ n := Nat.lt_succ_iff.mp u.2.1.isLt
  rcases hdir with ⟨hf, _⟩ | ⟨_, hvb, hm, hc, hboat⟩
  · simp [mkState] at hf
  · rw [isLegalBoat_def] at hboat; dsimp [mkState] at hm hc hboat
    rcases u with ⟨⟨um, hum⟩, ⟨uc, huc⟩, ub⟩
    dsimp at hinv hvb hm hc hboat hu1 hu2
    have hEq : um = a + 1 ∧ uc = a + 1 := by omega
    ext <;> simp [mkState, hvb, hEq.1, hEq.2]

private lemma unique_corridor_fwd (n m : ℕ) (hn : 7 ≤ n) (hm3 : 3 ≤ m) (hm : m + 1 ≤ n - 4)
    {v : MCState n n}
    (hadj : (mcDigraph n n 4 0).Adj (mkState n n (m + 2) (m + 2) true (by omega) (by omega)) v)
    (hreach : ((mcDigraph n n 4 0).adjMatrix ℕ ^ (2 * m)) v (mcGoal n n) ≠ 0) :
    v = mkState n n m m false (by omega) (by omega) := by
  rw [adjMatrix_pow_to_goal_eq_mcWalkDP] at hreach
  have hinv := fwdInv_even n (by omega) (fwdInv_of_mcWalkDP_ne_zero n hn (by omega) hreach)
  simp only [mcReverseEquiv_apply_fst, mcReverseEquiv_apply_snd_fst,
    mcReverseEquiv_apply_snd_snd] at hinv
  rw [mcDigraph_adj_iff] at hadj
  obtain ⟨_, _, hdir⟩ := hadj
  have hv1 : v.1.val ≤ n := Nat.lt_succ_iff.mp v.1.isLt
  have hv2 : v.2.1.val ≤ n := Nat.lt_succ_iff.mp v.2.1.isLt
  rcases hdir with ⟨_, hvb, hvm, hvc, hboat⟩ | ⟨hf, _⟩
  · rw [isLegalBoat_def] at hboat; dsimp [mkState] at hvm hvc hboat
    rcases v with ⟨⟨vm, hlt1⟩, ⟨vc, hlt2⟩, vb⟩
    dsimp at hinv hvb hvm hvc hboat hv1 hv2
    have hEq : vm = m ∧ vc = m := by omega
    ext <;> simp [mkState, hvb, hEq.1, hEq.2]
  · simp [mkState] at hf

/-- Unique middle-corridor recursion for `3 ≤ a ≤ n - 4`. -/
private lemma middle_corridor_eq (n : ℕ) (hn : 7 ≤ n) (a : ℕ) (ha3 : 3 ≤ a) (ha : a ≤ n - 4) :
    ((mcDigraph n n 4 0).adjMatrix ℕ ^ (2 * a))
        (mkState n n a a false (by omega) (by omega)) (mcGoal n n) =
      ((mcDigraph n n 4 0).adjMatrix ℕ ^ 5)
        (mkState n n 4 4 true (by omega) (by omega)) (mcGoal n n) := by
  induction a with
  | zero => omega
  | succ m ih =>
    have hstepBwd :
        ((mcDigraph n n 4 0).adjMatrix ℕ ^ (2 * (m + 1)))
            (mkState n n (m + 1) (m + 1) false (by omega) (by omega)) (mcGoal n n) =
          ((mcDigraph n n 4 0).adjMatrix ℕ ^ (2 * m + 1))
            (mkState n n (m + 2) (m + 2) true (by omega) (by omega)) (mcGoal n n) := by
      rw [show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (mkState n n (m + 2) (m + 2) true (by omega) (by omega))]
      · simp [Digraph.adjMatrix_apply, adj_equal_bwd n (m + 1) (by omega)]
      · intro u _ hne; by_contra hmul
        have hadj : (mcDigraph n n 4 0).Adj
            (mkState n n (m + 1) (m + 1) false (by omega) (by omega)) u := by
          simpa [Digraph.adjMatrix_apply] using left_ne_zero_of_mul hmul
        exact hne (unique_corridor_bwd n (m + 1) hn ha3 ha hadj (right_ne_zero_of_mul hmul))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstepBwd]
    by_cases hm2 : m = 2
    · subst hm2; rfl
    · have hm3 : 3 ≤ m := by omega
      rw [show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (mkState n n m m false (by omega) (by omega))]
      · simp only [Digraph.adjMatrix_apply, adj_equal_fwd n m (by omega), ↓reduceIte, one_mul]
        exact ih hm3 (by omega)
      · intro v _ hne; by_contra hmul
        have hadj : (mcDigraph n n 4 0).Adj
            (mkState n n (m + 2) (m + 2) true (by omega) (by omega)) v := by
          simpa [Digraph.adjMatrix_apply] using left_ne_zero_of_mul hmul
        exact hne (unique_corridor_fwd n m hn hm3 ha hadj (right_ne_zero_of_mul hmul))
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Factorization of `(2 * n - 3)`-step walks as the square of the 5-step start count. -/
private lemma mcWalkCount_two_mul_sub_three (n : ℕ) (hn : 7 ≤ n) :
    mcWalkCount n n 4 0 (2 * n - 3) =
      mcWalkDP n n 4 0 5 (mkState n n (n - 4) (n - 4) false (by omega) (by omega)) *
        mcWalkDP n n 4 0 5 (mkState n n (n - 4) (n - 4) false (by omega) (by omega)) := by
  rw [mcWalkCount_eq_adjMatrix_pow, show 2 * n - 3 = 5 + 2 * (n - 4) by omega,
    pow_add, Matrix.mul_apply]
  let wL := mkState n n (n - 4) (n - 4) false (by omega) (by omega)
  rw [Finset.sum_eq_single wL]
  · rw [adjMatrix_pow_eq_mcWalkDP, middle_corridor_eq n hn (n - 4) (by omega) le_rfl,
      adjMatrix_pow_to_goal_eq_mcWalkDP]
    have hrev : mcReverseEquiv n n (mkState n n 4 4 true (by omega) (by omega)) = wL := by
      ext <;> simp [mkState, wL]
    rw [hrev]
  · intro w _ hne; by_contra hmul
    have h1 := left_ne_zero_of_mul hmul
    have h2 := right_ne_zero_of_mul hmul
    rw [adjMatrix_pow_eq_mcWalkDP] at h1
    rw [adjMatrix_pow_to_goal_eq_mcWalkDP] at h2
    have hinv1 := fwdInv_odd n (by omega) (fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h1)
    have hinv2 := fwdInv_even n (by omega) (fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h2)
    simp only [mcReverseEquiv_apply_fst, mcReverseEquiv_apply_snd_fst,
      mcReverseEquiv_apply_snd_snd] at hinv2
    have hw1 : w.1.val ≤ n := Nat.lt_succ_iff.mp w.1.isLt
    have hw2 : w.2.1.val ≤ n := Nat.lt_succ_iff.mp w.2.1.isLt
    have hw_eq : w = wL := by
      rcases w with ⟨⟨wm, hwm⟩, ⟨wc, hwc⟩, wb⟩
      dsimp at hinv1 hinv2 hw1 hw2
      have hEq : wm = n - 4 ∧ wc = n - 4 := by omega
      ext <;> simp [wL, mkState, hinv1.1, hEq.1, hEq.2]
    exact hne hw_eq
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### `n`-independent 5-step start DP (`= 19`) -/

private abbrev StartState : Type := Fin 5 × Fin 8 × Bool

private def startAdj (u v : StartState) : Prop :=
  (u.1.val = 0 ∨ u.1.val = u.2.1.val) ∧ (v.1.val = 0 ∨ v.1.val = v.2.1.val) ∧
  ((u.2.2 = true ∧ v.2.2 = false ∧ u.1.val ≤ v.1.val ∧ u.2.1.val ≤ v.2.1.val ∧
      isLegalBoat 4 0 (v.1.val - u.1.val) (v.2.1.val - u.2.1.val)) ∨
   (u.2.2 = false ∧ v.2.2 = true ∧ v.1.val ≤ u.1.val ∧ v.2.1.val ≤ u.2.1.val ∧
      isLegalBoat 4 0 (u.1.val - v.1.val) (u.2.1.val - v.2.1.val)))

private instance instDecidableRelStartAdj : DecidableRel startAdj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ (_ ∨ _)))

private def startDP : ℕ → StartState → ℕ
  | 0, v => if v = (0, 0, true) then 1 else 0
  | k + 1, v => ∑ u : StartState, if startAdj u v then startDP k u else 0

private def supportList (b : Bool) : List StartState :=
  [(0, 0, b), (0, 1, b), (0, 2, b), (0, 3, b), (0, 4, b), (0, 5, b), (0, 6, b), (0, 7, b),
   (1, 1, b), (2, 2, b), (3, 3, b), (4, 4, b)]

private lemma supportList_nodup (b : Bool) : (supportList b).Nodup := by
  cases b <;> decide

private lemma mem_supportList_of_startAdj {u v : StartState} (h : startAdj u v) :
    u ∈ supportList (!v.2.2) := by
  have hb : u.2.2 = !v.2.2 := by
    rcases h.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
  rw [← hb]
  have hall : ∀ x : StartState, (x.1.val = 0 ∨ x.1.val = x.2.1.val) →
      x ∈ supportList x.2.2 := by decide
  exact hall u h.1

private def startStep (f : StartState → ℕ) (v : StartState) : ℕ :=
  ((supportList (!v.2.2)).map fun u ↦ if startAdj u v then f u else 0).sum

private lemma sum_startAdj_eq_startStep (f : StartState → ℕ) (v : StartState) :
    (∑ u : StartState, if startAdj u v then f u else 0) = startStep f v := by
  have hsub : (∑ u ∈ (supportList (!v.2.2)).toFinset, if startAdj u v then f u else 0) =
      ∑ u : StartState, if startAdj u v then f u else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not ↦ ?_
    have hna : ¬ startAdj u v := fun h ↦
      hu_not (List.mem_toFinset.mpr (mem_supportList_of_startAdj h))
    simp [hna]
  rw [← hsub, List.sum_toFinset _ (supportList_nodup (!v.2.2))]
  rfl

private def startDPTable (k : ℕ) (v : StartState) : ℕ :=
  match k, v.1.val, v.2.1.val, v.2.2 with
  | 0, 0, 0, true => 1
  | 1, 0, 1, false | 1, 0, 2, false | 1, 0, 3, false | 1, 0, 4, false
  | 1, 1, 1, false | 1, 2, 2, false => 1
  | 2, 0, 0, true => 6 | 2, 0, 1, true => 5 | 2, 0, 2, true => 3
  | 2, 0, 3, true | 2, 1, 1, true => 1
  | 3, 0, 1, false => 6 | 3, 0, 2, false | 3, 1, 1, false => 11 | 3, 0, 3, false => 14
  | 3, 0, 4, false | 3, 2, 2, false => 15 | 3, 0, 5, false => 9 | 3, 0, 6, false => 4
  | 3, 0, 7, false => 1 | 3, 3, 3, false => 5
  | 4, 0, 0, true => 72 | 4, 0, 1, true => 75 | 4, 0, 2, true => 62 | 4, 0, 3, true => 34
  | 4, 0, 4, true => 14 | 4, 0, 5, true | 4, 2, 2, true => 5 | 4, 0, 6, true => 1
  | 4, 1, 1, true => 20
  | _, _, _, _ => 0

private lemma startDP_step_table {k : ℕ}
    (hk : ∀ u : StartState, startDP k u = startDPTable k u) (v : StartState) :
    startDP (k + 1) v = startStep (startDPTable k) v := by
  dsimp [startDP]; rw [sum_startAdj_eq_startStep]; congr 1; funext u; exact hk u

private lemma startDP_five_four_four :
    startDP 5 (⟨4, by omega⟩, ⟨4, by omega⟩, false) = 19 := by
  have h0 : ∀ v : StartState, startDP 0 v = startDPTable 0 v := by decide
  have h1 : ∀ v : StartState, startDP 1 v = startDPTable 1 v := by
    intro v; rw [startDP_step_table h0 v]; revert v; decide
  have h2 : ∀ v : StartState, startDP 2 v = startDPTable 2 v := by
    intro v; rw [startDP_step_table h1 v]; revert v; decide
  have h3 : ∀ v : StartState, startDP 3 v = startDPTable 3 v := by
    intro v; rw [startDP_step_table h2 v]; revert v; decide
  have h4 : ∀ v : StartState, startDP 4 v = startDPTable 4 v := by
    intro v; rw [startDP_step_table h3 v]; revert v; decide
  rw [startDP_step_table h4]; decide

private def embedStart (n : ℕ) (hn : 7 ≤ n) (u : StartState) : MCState n n :=
  (⟨n - u.1.val, by omega⟩, ⟨n - u.2.1.val, by omega⟩, u.2.2)

private lemma embedStart_injective (n : ℕ) (hn : 7 ≤ n) : Function.Injective (embedStart n hn) := by
  intro u v h
  rcases u with ⟨⟨um, hum⟩, ⟨uc, huc⟩, ub⟩
  rcases v with ⟨⟨vm, hvm⟩, ⟨vc, hvc⟩, vb⟩
  simp only [embedStart, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> simp [h.2.2] <;> omega

private lemma adj_embedStart_iff (n : ℕ) (hn : 7 ≤ n) (u v : StartState) :
    (mcDigraph n n 4 0).Adj (embedStart n hn u) (embedStart n hn v) ↔ startAdj u v := by
  rw [mcDigraph_adj_iff, isLegalState_equalCounts_iff, isLegalState_equalCounts_iff]
  have hu1 : u.1.val ≤ 4 := Nat.lt_succ_iff.mp u.1.isLt
  have hu2 : u.2.1.val ≤ 7 := Nat.lt_succ_iff.mp u.2.1.isLt
  have hv1 : v.1.val ≤ 4 := Nat.lt_succ_iff.mp v.1.isLt
  have hv2 : v.2.1.val ≤ 7 := Nat.lt_succ_iff.mp v.2.1.isLt
  simp only [embedStart, startAdj]
  rw [show (n - u.1.val = 0 ∨ n - u.1.val = n ∨ n - u.1.val = n - u.2.1.val) ↔
        (u.1.val = 0 ∨ u.1.val = u.2.1.val) by omega,
      show (n - v.1.val = 0 ∨ n - v.1.val = n ∨ n - v.1.val = n - v.2.1.val) ↔
        (v.1.val = 0 ∨ v.1.val = v.2.1.val) by omega]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · constructor <;> rintro ⟨h1, h2, h3, h4, hboat⟩ <;> refine ⟨h1, h2, by omega, by omega, ?_⟩
    · rwa [show v.1.val - u.1.val = n - u.1.val - (n - v.1.val) by omega,
        show v.2.1.val - u.2.1.val = n - u.2.1.val - (n - v.2.1.val) by omega]
    · rwa [show n - u.1.val - (n - v.1.val) = v.1.val - u.1.val by omega,
        show n - u.2.1.val - (n - v.2.1.val) = v.2.1.val - u.2.1.val by omega]
  · constructor <;> rintro ⟨h1, h2, h3, h4, hboat⟩ <;> refine ⟨h1, h2, by omega, by omega, ?_⟩
    · rwa [show u.1.val - v.1.val = n - v.1.val - (n - u.1.val) by omega,
        show u.2.1.val - v.2.1.val = n - v.2.1.val - (n - u.2.1.val) by omega]
    · rwa [show n - v.1.val - (n - u.1.val) = u.1.val - v.1.val by omega,
        show n - v.2.1.val - (n - u.2.1.val) = u.2.1.val - v.2.1.val by omega]

private lemma start_range_of_mcWalkDP_ne_zero (n : ℕ) (hn : 7 ≤ n) {k : ℕ} (hk : k ≤ 4)
    {u : MCState n n} (h : mcWalkDP n n 4 0 k u ≠ 0) :
    n - u.1.val ≤ 4 ∧ n - u.2.1.val ≤ 7 := by
  have hu1 : u.1.val ≤ n := Nat.lt_succ_iff.mp u.1.isLt
  have hu2 : u.2.1.val ≤ n := Nat.lt_succ_iff.mp u.2.1.isLt
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rcases fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h with ⟨_, h1, h2⟩; omega
  · rcases fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  · rcases fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  · rcases fwdInv_of_mcWalkDP_ne_zero n hn (by omega) h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  · rw [mcWalkDP_succ] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hw with hadj
    · rcases fwdInv_of_mcWalkDP_ne_zero n hn (by omega) hw with ⟨hwb, hwm⟩
      rw [mcDigraph_adj_iff] at hadj
      obtain ⟨_, hu_leg, hdir⟩ := hadj
      rw [isLegalState_equalCounts_iff] at hu_leg
      have hw1 : w.1.val ≤ n := Nat.lt_succ_iff.mp w.1.isLt
      have hw2 : w.2.1.val ≤ n := Nat.lt_succ_iff.mp w.2.1.isLt
      rcases hdir with ⟨ht, _⟩ | ⟨_, _, hm, hc, hboat⟩
      · simp [hwb] at ht
      · rw [isLegalBoat_def] at hboat
        rcases hwm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · exact absurd rfl hw

private lemma mcWalkDP_embedStart_eq (n : ℕ) (hn : 7 ≤ n) {k : ℕ} (hk : k ≤ 5) (v : StartState) :
    mcWalkDP n n 4 0 k (embedStart n hn v) = startDP k v := by
  induction k generalizing v with
  | zero =>
    rw [mcWalkDP_zero]; dsimp [startDP]
    have hiff : embedStart n hn v = mcStart n n ↔ v = (0, 0, true) := by
      rw [← mkState_start n n]
      rcases v with ⟨⟨vm, hvm⟩, ⟨vc, hvc⟩, vb⟩
      simp only [embedStart, mkState, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, h3⟩⟩
    split_ifs <;> simp_all
  | succ k ih =>
    rw [mcWalkDP_succ]; dsimp [startDP]
    have hsub :
        (∑ u ∈ Finset.univ.image (embedStart n hn),
            if (mcDigraph n n 4 0).Adj u (embedStart n hn v) then mcWalkDP n n 4 0 k u else 0) =
          ∑ u : MCState n n,
            if (mcDigraph n n 4 0).Adj u (embedStart n hn v) then mcWalkDP n n 4 0 k u else 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not ↦ ?_
      by_cases h0 : mcWalkDP n n 4 0 k u = 0
      · simp [h0]
      · exfalso
        have hrange := start_range_of_mcWalkDP_ne_zero n hn (by omega) h0
        apply hu_not; rw [Finset.mem_image]
        refine ⟨(⟨n - u.1.val, by omega⟩, ⟨n - u.2.1.val, by omega⟩, u.2.2), Finset.mem_univ _, ?_⟩
        rcases u with ⟨⟨um, hum⟩, ⟨uc, huc⟩, ub⟩
        ext <;> simp [embedStart] <;> omega
    rw [← hsub, Finset.sum_image (fun a _ b _ hab ↦ embedStart_injective n hn hab)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hadj : startAdj u v
    · have hadj' := (adj_embedStart_iff n hn u v).mpr hadj
      simp [hadj, hadj', ih (by omega) u]
    · have hadj' := mt (adj_embedStart_iff n hn u v).mp hadj
      simp [hadj, hadj']

private lemma mcWalkDP_five_sub_four (i : ℕ) (hi : 7 ≤ i) :
    mcWalkDP i i 4 0 5 (mkState i i (i - 4) (i - 4) false (by omega) (by omega)) = 19 := by
  have h := mcWalkDP_embedStart_eq i hi le_rfl (⟨4, by omega⟩, ⟨4, by omega⟩, false)
  rw [startDP_five_four_four] at h
  exact h

/-- For `7 ≤ i`, the minimum crossing length of the equal-count Missionaries and Cannibals problem
with `i` missionaries, `i` cannibals, boat capacity `4`, and safety margin `0` is `2 * i - 3`. -/
theorem prop1_equalCounts_boat4_minLength (i : ℕ) (hi : 7 ≤ i) :
    mcMinLength i i 4 0 = ((2 * i - 3 : ℕ) : ℕ∞) := by
  rw [mcMinLength_eq_coe_iff]
  refine ⟨?_, fun j hj ↦ mcWalkCount_eq_zero_of_lt i hi hj⟩
  rw [mcWalkCount_two_mul_sub_three i hi, mcWalkDP_five_sub_four i hi]
  omega

/-- For `7 ≤ i`, the number of shortest solutions to the Missionaries and Cannibals problem with
`i` missionaries, `i` cannibals, boat capacity `4`, and safety margin `0` is `361`. -/
theorem prop1_equalCounts_boat4_solutionCount (i : ℕ) (hi : 7 ≤ i) :
    mcSolutionCount i i 4 0 = 361 := by
  rw [mcSolutionCount_eq_of_minLength i i 4 0 (2 * i - 3) (prop1_equalCounts_boat4_minLength i hi),
    mcWalkCount_two_mul_sub_three i hi, mcWalkDP_five_sub_four i hi]

end Papers.arxiv_2210_12269
