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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Prod
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.Digraph.WalkCounting

/-!
# Generalized Missionaries and Cannibals: Core Definitions

Core state space, legality predicates, directed graph, shortest-path distance, solution count,
reversal symmetry, and dynamic-programming walk counter for the generalized Missionaries and
Cannibals problem with parameters `(M, C, B, d)` from Spahn and Zeilberger (`arXiv:2210.12269`).

## Main declarations

- `Papers.arxiv_2210_12269.MCState`: state space `Fin (M + 1) × Fin (C + 1) × Bool`.
- `Papers.arxiv_2210_12269.isLegalBank`, `isLegalState`, `isLegalBoat`: bank and boat safety
  predicates.
- `Papers.arxiv_2210_12269.mcDigraph`: canonical `Digraph (MCState M C)` of legal crossings.
- `Papers.arxiv_2210_12269.mcStart`, `mcGoal`: initial state `[M, C, 1]` and final `[0, 0, 0]`.
- `Papers.arxiv_2210_12269.mcSolvable`, `mcMinLength`, `mcWalkCount`, `mcSolutionCount`:
  reachability, minimal crossing length, walk counts, and number of shortest solutions.
- `Papers.arxiv_2210_12269.mcReverseIso`: bank-reversal automorphism of `mcDigraph`.
- `Papers.arxiv_2210_12269.mcWalkDP`: dynamic-programming walk counter matching `mcWalkCount`.
-/

public section

namespace Papers.arxiv_2210_12269

open Digraph TauCeti

/-- State of the generalized Missionaries and Cannibals problem with `M` missionaries and `C`
cannibals: `(m, c, b)` where `m` is the number of missionaries on the first bank, `c` is the
number of cannibals on the first bank, and `b = true` (resp. `false`) indicates that the boat is
at the first (resp. second) bank. -/
abbrev MCState (M C : ℕ) : Type := Fin (M + 1) × Fin (C + 1) × Bool

/-- Bank legality predicate: with `m` missionaries and `c` cannibals on the first bank (and
`M - m`, `C - c` on the second bank), on each bank where both missionaries and cannibals are
present, missionaries must outnumber cannibals by at least `d`. -/
@[expose] def isLegalBank (M C d m c : ℕ) : Prop :=
  m ≤ M ∧ c ≤ C ∧
  (0 < m → 0 < c → c + d ≤ m) ∧
  (0 < M - m → 0 < C - c → C - c + d ≤ M - m)

lemma isLegalBank_def (M C d m c : ℕ) :
    isLegalBank M C d m c ↔
      m ≤ M ∧ c ≤ C ∧
      (0 < m → 0 < c → c + d ≤ m) ∧
      (0 < M - m → 0 < C - c → C - c + d ≤ M - m) :=
  Iff.rfl

instance instDecidableIsLegalBank (M C d m c : ℕ) : Decidable (isLegalBank M C d m c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- State legality predicate for `s = (m, c, b)`. -/
@[expose] def isLegalState (M C d : ℕ) (s : MCState M C) : Prop :=
  isLegalBank M C d s.1.val s.2.1.val

@[simp]
lemma isLegalState_iff (M C d : ℕ) (s : MCState M C) :
    isLegalState M C d s ↔ isLegalBank M C d s.1.val s.2.1.val :=
  Iff.rfl

instance instDecidableIsLegalState (M C d : ℕ) (s : MCState M C) :
    Decidable (isLegalState M C d s) :=
  inferInstanceAs (Decidable (isLegalBank M C d s.1.val s.2.1.val))

/-- Boat legality predicate: `e₁` missionaries and `e₂` cannibals form a valid crossing for boat
capacity `B` and safety margin `d` iff `0 < e₁ + e₂ ≤ B` and, if both `e₁ > 0` and `e₂ > 0`,
then `e₁ ≥ e₂ + d`. -/
@[expose] def isLegalBoat (B d e₁ e₂ : ℕ) : Prop :=
  0 < e₁ + e₂ ∧ e₁ + e₂ ≤ B ∧ (0 < e₁ → 0 < e₂ → e₂ + d ≤ e₁)

lemma isLegalBoat_def (B d e₁ e₂ : ℕ) :
    isLegalBoat B d e₁ e₂ ↔
      0 < e₁ + e₂ ∧ e₁ + e₂ ≤ B ∧ (0 < e₁ → 0 < e₂ → e₂ + d ≤ e₁) :=
  Iff.rfl

instance instDecidableIsLegalBoat (B d e₁ e₂ : ℕ) : Decidable (isLegalBoat B d e₁ e₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The directed graph of legal crossings for parameters `(M, C, B, d)`. -/
@[expose] def mcDigraph (M C B d : ℕ) : Digraph (MCState M C) where
  Adj u v :=
    isLegalState M C d u ∧ isLegalState M C d v ∧
    ((u.2.2 = true ∧ v.2.2 = false ∧ v.1.val ≤ u.1.val ∧ v.2.1.val ≤ u.2.1.val ∧
        isLegalBoat B d (u.1.val - v.1.val) (u.2.1.val - v.2.1.val)) ∨
     (u.2.2 = false ∧ v.2.2 = true ∧ u.1.val ≤ v.1.val ∧ u.2.1.val ≤ v.2.1.val ∧
        isLegalBoat B d (v.1.val - u.1.val) (v.2.1.val - u.2.1.val)))

lemma mcDigraph_adj_iff (M C B d : ℕ) (u v : MCState M C) :
    (mcDigraph M C B d).Adj u v ↔
      isLegalState M C d u ∧ isLegalState M C d v ∧
      ((u.2.2 = true ∧ v.2.2 = false ∧ v.1.val ≤ u.1.val ∧ v.2.1.val ≤ u.2.1.val ∧
          isLegalBoat B d (u.1.val - v.1.val) (u.2.1.val - v.2.1.val)) ∨
       (u.2.2 = false ∧ v.2.2 = true ∧ u.1.val ≤ v.1.val ∧ u.2.1.val ≤ v.2.1.val ∧
          isLegalBoat B d (v.1.val - u.1.val) (v.2.1.val - u.2.1.val))) :=
  Iff.rfl

instance instDecidableRelMcDigraphAdj (M C B d : ℕ) :
    DecidableRel (mcDigraph M C B d).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ (_ ∨ _)))

/-- Equivalence between `mcDigraph` adjacency and the existential boat-load formulation
`[m, c, 1] → [m - e₁, c - e₂, 0]` and `[m, c, 0] → [m + e₁, c + e₂, 1]`. -/
theorem mcDigraph_adj_iff_exists_boat (M C B d : ℕ) (u v : MCState M C) :
    (mcDigraph M C B d).Adj u v ↔
      isLegalState M C d u ∧ isLegalState M C d v ∧
      ∃ e₁ e₂ : ℕ, isLegalBoat B d e₁ e₂ ∧
        ((u.2.2 = true ∧ v.2.2 = false ∧ v.1.val + e₁ = u.1.val ∧ v.2.1.val + e₂ = u.2.1.val) ∨
         (u.2.2 = false ∧ v.2.2 = true ∧ u.1.val + e₁ = v.1.val ∧ u.2.1.val + e₂ = v.2.1.val)) := by
  rw [mcDigraph_adj_iff]
  constructor
  · rintro ⟨hu, hv, ⟨hb1, hb2, hm, hc, hboat⟩ | ⟨hb1, hb2, hm, hc, hboat⟩⟩
    · exact ⟨hu, hv, u.1.val - v.1.val, u.2.1.val - v.2.1.val, hboat,
        Or.inl ⟨hb1, hb2, Nat.add_sub_of_le hm, Nat.add_sub_of_le hc⟩⟩
    · exact ⟨hu, hv, v.1.val - u.1.val, v.2.1.val - u.2.1.val, hboat,
        Or.inr ⟨hb1, hb2, Nat.add_sub_of_le hm, Nat.add_sub_of_le hc⟩⟩
  · rintro ⟨hu, hv, e₁, e₂, hboat, ⟨hb1, hb2, hm, hc⟩ | ⟨hb1, hb2, hm, hc⟩⟩
    · refine ⟨hu, hv, Or.inl ⟨hb1, hb2, by omega, by omega, ?_⟩⟩
      have h1 : u.1.val - v.1.val = e₁ := by omega
      have h2 : u.2.1.val - v.2.1.val = e₂ := by omega
      rwa [h1, h2]
    · refine ⟨hu, hv, Or.inr ⟨hb1, hb2, by omega, by omega, ?_⟩⟩
      have h1 : v.1.val - u.1.val = e₁ := by omega
      have h2 : v.2.1.val - u.2.1.val = e₂ := by omega
      rwa [h1, h2]

/-- `mcDigraph` is loopless since every crossing flips the boat bank. -/
theorem mcDigraph_isLoopless (M C B d : ℕ) : (mcDigraph M C B d).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v h
  rcases h.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all

/-- `mcDigraph` is symmetric: every legal crossing can be reversed. -/
theorem mcDigraph_isSymmetric (M C B d : ℕ) : (mcDigraph M C B d).IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  intro u v h
  rcases h with ⟨hu, hv, hdir | hdir⟩
  · exact ⟨hv, hu, Or.inr ⟨hdir.2.1, hdir.1, hdir.2.2.1, hdir.2.2.2.1, hdir.2.2.2.2⟩⟩
  · exact ⟨hv, hu, Or.inl ⟨hdir.2.1, hdir.1, hdir.2.2.1, hdir.2.2.2.1, hdir.2.2.2.2⟩⟩

/-- Initial state `[M, C, 1]`. -/
@[expose] def mcStart (M C : ℕ) : MCState M C :=
  (⟨M, Nat.lt_succ_self M⟩, ⟨C, Nat.lt_succ_self C⟩, true)

/-- Target state `[0, 0, 0]`. -/
@[expose] def mcGoal (M C : ℕ) : MCState M C :=
  (⟨0, Nat.zero_lt_succ M⟩, ⟨0, Nat.zero_lt_succ C⟩, false)

@[simp]
lemma mcStart_fst (M C : ℕ) : (mcStart M C).1.val = M := rfl

@[simp]
lemma mcStart_snd_fst (M C : ℕ) : (mcStart M C).2.1.val = C := rfl

@[simp]
lemma mcStart_snd_snd (M C : ℕ) : (mcStart M C).2.2 = true := rfl

@[simp]
lemma mcGoal_fst (M C : ℕ) : (mcGoal M C).1.val = 0 := rfl

@[simp]
lemma mcGoal_snd_fst (M C : ℕ) : (mcGoal M C).2.1.val = 0 := rfl

@[simp]
lemma mcGoal_snd_snd (M C : ℕ) : (mcGoal M C).2.2 = false := rfl

/-- The initial state `[M, C, 1]` is legal whenever `0 < M → 0 < C → C + d ≤ M`. -/
theorem isLegalState_mcStart (M C d : ℕ) (h : 0 < M → 0 < C → C + d ≤ M) :
    isLegalState M C d (mcStart M C) := by
  refine ⟨le_rfl, le_rfl, h, ?_⟩
  simp

/-- The goal state `[0, 0, 0]` is legal whenever `0 < M → 0 < C → C + d ≤ M`. -/
theorem isLegalState_mcGoal (M C d : ℕ) (h : 0 < M → 0 < C → C + d ≤ M) :
    isLegalState M C d (mcGoal M C) := by
  refine ⟨Nat.zero_le M, Nat.zero_le C, by simp, ?_⟩
  simpa using h

/-- Bank-reversal involution `(m, c, b) ↦ (M - m, C - c, !b)`. -/
def mcReverseEquiv (M C : ℕ) : MCState M C ≃ MCState M C where
  toFun s := (⟨M - s.1.val, by omega⟩, ⟨C - s.2.1.val, by omega⟩, !s.2.2)
  invFun s := (⟨M - s.1.val, by omega⟩, ⟨C - s.2.1.val, by omega⟩, !s.2.2)
  left_inv s := by
    rcases s with ⟨⟨m, hm⟩, ⟨c, hc⟩, b⟩
    ext <;> simp <;> omega
  right_inv s := by
    rcases s with ⟨⟨m, hm⟩, ⟨c, hc⟩, b⟩
    ext <;> simp <;> omega

@[simp]
lemma mcReverseEquiv_apply_fst (M C : ℕ) (s : MCState M C) :
    (mcReverseEquiv M C s).1.val = M - s.1.val := by rfl

@[simp]
lemma mcReverseEquiv_apply_snd_fst (M C : ℕ) (s : MCState M C) :
    (mcReverseEquiv M C s).2.1.val = C - s.2.1.val := by rfl

@[simp]
lemma mcReverseEquiv_apply_snd_snd (M C : ℕ) (s : MCState M C) :
    (mcReverseEquiv M C s).2.2 = !s.2.2 := by rfl

@[simp]
lemma mcReverseEquiv_mcStart (M C : ℕ) :
    mcReverseEquiv M C (mcStart M C) = mcGoal M C := by
  ext <;> simp [mcStart, mcGoal]

@[simp]
lemma mcReverseEquiv_mcGoal (M C : ℕ) :
    mcReverseEquiv M C (mcGoal M C) = mcStart M C := by
  ext <;> simp [mcStart, mcGoal]

theorem isLegalState_mcReverseEquiv_iff (M C d : ℕ) (s : MCState M C) :
    isLegalState M C d (mcReverseEquiv M C s) ↔ isLegalState M C d s := by
  rcases s with ⟨⟨m, hm⟩, ⟨c, hc⟩, b⟩
  simp only [isLegalState_iff, isLegalBank_def, mcReverseEquiv_apply_fst,
    mcReverseEquiv_apply_snd_fst]
  have hm' : m ≤ M := Nat.lt_succ_iff.mp hm
  have hc' : c ≤ C := Nat.lt_succ_iff.mp hc
  have hMm : M - (M - m) = m := Nat.sub_sub_self hm'
  have hCc : C - (C - c) = c := Nat.sub_sub_self hc'
  have hMm_le : M - m ≤ M := Nat.sub_le M m
  have hCc_le : C - c ≤ C := Nat.sub_le C c
  rw [hMm, hCc]
  tauto

/-- Bank reversal is an automorphism of `mcDigraph M C B d`. -/
def mcReverseIso (M C B d : ℕ) :
    (mcDigraph M C B d).Iso (mcDigraph M C B d) where
  toEquiv := mcReverseEquiv M C
  map_rel_iff' := by
    intro u v
    rcases u with ⟨⟨m₁, hm₁⟩, ⟨c₁, hc₁⟩, b₁⟩
    rcases v with ⟨⟨m₂, hm₂⟩, ⟨c₂, hc₂⟩, b₂⟩
    have hleg1 := isLegalState_mcReverseEquiv_iff M C d (⟨m₁, hm₁⟩, ⟨c₁, hc₁⟩, b₁)
    have hleg2 := isLegalState_mcReverseEquiv_iff M C d (⟨m₂, hm₂⟩, ⟨c₂, hc₂⟩, b₂)
    simp only [mcDigraph_adj_iff, hleg1, hleg2, mcReverseEquiv_apply_fst,
      mcReverseEquiv_apply_snd_fst, mcReverseEquiv_apply_snd_snd]
    have hm1' : m₁ ≤ M := Nat.lt_succ_iff.mp hm₁
    have hm2' : m₂ ≤ M := Nat.lt_succ_iff.mp hm₂
    have hc1' : c₁ ≤ C := Nat.lt_succ_iff.mp hc₁
    have hc2' : c₂ ≤ C := Nat.lt_succ_iff.mp hc₂
    constructor
    · rintro ⟨hu, hv, ⟨h1, h2, h3, h4, hboat⟩ | ⟨h1, h2, h3, h4, hboat⟩⟩
      · refine ⟨hu, hv, Or.inr ⟨by cases b₁ <;> simp_all, by cases b₂ <;> simp_all,
          by omega, by omega, ?_⟩⟩
        have ha : m₂ - m₁ = (M - m₁) - (M - m₂) := by omega
        have hb : c₂ - c₁ = (C - c₁) - (C - c₂) := by omega
        rwa [ha, hb]
      · refine ⟨hu, hv, Or.inl ⟨by cases b₁ <;> simp_all, by cases b₂ <;> simp_all,
          by omega, by omega, ?_⟩⟩
        have ha : m₁ - m₂ = (M - m₂) - (M - m₁) := by omega
        have hb : c₁ - c₂ = (C - c₂) - (C - c₁) := by omega
        rwa [ha, hb]
    · rintro ⟨hu, hv, ⟨h1, h2, h3, h4, hboat⟩ | ⟨h1, h2, h3, h4, hboat⟩⟩
      · refine ⟨hu, hv, Or.inr ⟨by simp [h1], by simp [h2], by omega, by omega, ?_⟩⟩
        have ha : (M - m₂) - (M - m₁) = m₁ - m₂ := by omega
        have hb : (C - c₂) - (C - c₁) = c₁ - c₂ := by omega
        rwa [ha, hb]
      · refine ⟨hu, hv, Or.inl ⟨by simp [h1], by simp [h2], by omega, by omega, ?_⟩⟩
        have ha : (M - m₁) - (M - m₂) = m₂ - m₁ := by omega
        have hb : (C - c₁) - (C - c₂) = c₂ - c₁ := by omega
        rwa [ha, hb]

/-- Shortest-path length (in `ℕ∞`) from `[M, C, 1]` to `[0, 0, 0]`. -/
noncomputable def mcMinLength (M C B d : ℕ) : ℕ∞ :=
  (mcDigraph M C B d).edist (mcStart M C) (mcGoal M C)

lemma mcMinLength_def (M C B d : ℕ) :
    mcMinLength M C B d = (mcDigraph M C B d).edist (mcStart M C) (mcGoal M C) := by
  rfl

/-- Solvability of the `(M, C, B, d)` puzzle: `[0, 0, 0]` is reachable from `[M, C, 1]`. -/
def mcSolvable (M C B d : ℕ) : Prop :=
  mcMinLength M C B d ≠ ⊤

lemma mcSolvable_def (M C B d : ℕ) :
    mcSolvable M C B d ↔ mcMinLength M C B d ≠ ⊤ := by
  rfl

theorem mcSolvable_iff_reflTransGen (M C B d : ℕ) :
    mcSolvable M C B d ↔
      Relation.ReflTransGen (mcDigraph M C B d).Adj (mcStart M C) (mcGoal M C) := by
  rw [mcSolvable_def, mcMinLength_def, Digraph.edist_ne_top_iff_reflTransGen]

theorem mcSolvable_iff_nonempty_walk (M C B d : ℕ) :
    mcSolvable M C B d ↔
      Nonempty (ArrowWalk (mcDigraph M C B d).AdjHom (mcStart M C) (mcGoal M C)) := by
  rw [mcSolvable_iff_reflTransGen, Digraph.nonempty_arrowWalk_iff_reflTransGen]

/-- Number of legal walks of length `k` from `[M, C, 1]` to `[0, 0, 0]`. -/
noncomputable def mcWalkCount (M C B d k : ℕ) : ℕ :=
  Fintype.card
    {p : ArrowWalk (mcDigraph M C B d).AdjHom (mcStart M C) (mcGoal M C) // p.length = k}

lemma mcWalkCount_def (M C B d k : ℕ) :
    mcWalkCount M C B d k =
      Fintype.card
        {p : ArrowWalk (mcDigraph M C B d).AdjHom (mcStart M C) (mcGoal M C) // p.length = k} := by
  rfl

theorem mcWalkCount_eq_card_finsetWalkLength (M C B d k : ℕ) :
    mcWalkCount M C B d k =
      ((mcDigraph M C B d).finsetWalkLength k (mcStart M C) (mcGoal M C)).card := by
  have h1 := Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength
    (mcDigraph M C B d) ℕ k (mcStart M C) (mcGoal M C)
  have h2 := Digraph.adjMatrix_pow_apply_nat_eq_card
    (mcDigraph M C B d) k (mcStart M C) (mcGoal M C)
  rw [mcWalkCount_def, ← h2]
  simpa using h1

theorem mcWalkCount_eq_adjMatrix_pow (M C B d k : ℕ) :
    mcWalkCount M C B d k =
      ((mcDigraph M C B d).adjMatrix ℕ ^ k) (mcStart M C) (mcGoal M C) := by
  rw [mcWalkCount_def, Digraph.adjMatrix_pow_apply_nat_eq_card]

theorem mcWalkCount_pos_iff_exists_walk (M C B d k : ℕ) :
    0 < mcWalkCount M C B d k ↔
      ∃ p : ArrowWalk (mcDigraph M C B d).AdjHom (mcStart M C) (mcGoal M C), p.length = k := by
  rw [mcWalkCount_def, Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨p, hp⟩⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨⟨p, hp⟩⟩⟩

theorem mcMinLength_eq_coe_iff (M C B d k : ℕ) :
    mcMinLength M C B d = (k : ℕ∞) ↔
      0 < mcWalkCount M C B d k ∧ ∀ j < k, mcWalkCount M C B d j = 0 := by
  rw [mcMinLength_def]
  constructor
  · intro hk
    refine ⟨?_, ?_⟩
    · rw [mcWalkCount_pos_iff_exists_walk]
      obtain ⟨p, _, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hk
      exact ⟨p, hp⟩
    · intro j hj
      by_contra hne
      have hpos : 0 < mcWalkCount M C B d j := Nat.pos_of_ne_zero hne
      rw [mcWalkCount_pos_iff_exists_walk] at hpos
      obtain ⟨p, hp⟩ := hpos
      have hle : (mcDigraph M C B d).edist (mcStart M C) (mcGoal M C) ≤ p.length :=
        Digraph.edist_le_length p
      rw [hk, hp] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (not_le_of_gt hj)
  · rintro ⟨hpos, hzero⟩
    rw [mcWalkCount_pos_iff_exists_walk] at hpos
    obtain ⟨p, hp⟩ := hpos
    have hle : (mcDigraph M C B d).edist (mcStart M C) (mcGoal M C) ≤ (k : ℕ∞) := by
      rw [← hp]
      exact Digraph.edist_le_length p
    have hne : (mcDigraph M C B d).edist (mcStart M C) (mcGoal M C) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨q, hq⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top hne
    have hqk : q.length ≤ k := ENat.natCast_le_natCast.mp (hq ▸ hle)
    have hlt : ¬ q.length < k := by
      intro hlt
      have h0 := hzero q.length hlt
      have hp' : 0 < mcWalkCount M C B d q.length :=
        (mcWalkCount_pos_iff_exists_walk M C B d q.length).mpr ⟨q, rfl⟩
      omega
    have hlen : q.length = k := le_antisymm hqk (not_lt.mp hlt)
    rw [← hq, hlen]

/-- Number of shortest solutions to the `(M, C, B, d)` puzzle (or `0` if unsolvable). -/
noncomputable def mcSolutionCount (M C B d : ℕ) : ℕ := by
  classical
  exact if mcSolvable M C B d then mcWalkCount M C B d (mcMinLength M C B d).toNat else 0

lemma mcSolutionCount_def (M C B d : ℕ) :
    mcSolutionCount M C B d =
      @ite ℕ (mcSolvable M C B d) (Classical.propDecidable _)
        (mcWalkCount M C B d (mcMinLength M C B d).toNat) 0 := by
  rfl

theorem mcSolutionCount_eq_zero_of_not_solvable (M C B d : ℕ) (h : ¬ mcSolvable M C B d) :
    mcSolutionCount M C B d = 0 := by
  rw [mcSolutionCount_def]
  simp [h]

theorem mcSolutionCount_eq_of_minLength (M C B d k : ℕ) (hk : mcMinLength M C B d = (k : ℕ∞)) :
    mcSolutionCount M C B d = mcWalkCount M C B d k := by
  have hsolv : mcSolvable M C B d := by
    rw [mcSolvable_def, hk]
    exact ENat.natCast_ne_top k
  rw [mcSolutionCount_def]
  simp [hsolv, hk]

theorem mcSolvable_iff_solutionCount_pos (M C B d : ℕ) :
    mcSolvable M C B d ↔ 0 < mcSolutionCount M C B d := by
  constructor
  · intro hsolv
    obtain ⟨p, hp⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top hsolv
    have hk : mcMinLength M C B d = (p.length : ℕ∞) := hp.symm
    rw [mcSolutionCount_eq_of_minLength M C B d p.length hk, mcWalkCount_pos_iff_exists_walk]
    exact ⟨p, rfl⟩
  · intro hpos
    by_contra hns
    rw [mcSolutionCount_eq_zero_of_not_solvable M C B d hns] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Computable dynamic-programming walk counter: `mcWalkDP M C B d k v` is the number of legal
walks of length `k` from `[M, C, 1]` to `v`. -/
@[expose] def mcWalkDP (M C B d : ℕ) : ℕ → MCState M C → ℕ
  | 0, v => if v = mcStart M C then 1 else 0
  | k + 1, v =>
      ∑ u : MCState M C, if (mcDigraph M C B d).Adj u v then mcWalkDP M C B d k u else 0

@[simp]
lemma mcWalkDP_zero (M C B d : ℕ) (v : MCState M C) :
    mcWalkDP M C B d 0 v = if v = mcStart M C then 1 else 0 := rfl

lemma mcWalkDP_succ (M C B d k : ℕ) (v : MCState M C) :
    mcWalkDP M C B d (k + 1) v =
      ∑ u : MCState M C, if (mcDigraph M C B d).Adj u v then mcWalkDP M C B d k u else 0 := rfl

theorem mcWalkDP_eq_card_finsetWalkLength (M C B d k : ℕ) (v : MCState M C) :
    mcWalkDP M C B d k v =
      ((mcDigraph M C B d).finsetWalkLength k (mcStart M C) v).card := by
  induction k generalizing v with
  | zero =>
    by_cases h : v = mcStart M C
    · subst h
      simp [mcWalkDP, Digraph.finsetWalkLength_zero_self]
    · simp [mcWalkDP, h,
        Digraph.finsetWalkLength_zero_of_ne (D := mcDigraph M C B d) (Ne.symm h)]
  | succ k ih =>
    rw [mcWalkDP_succ, Digraph.card_finsetWalkLength_succ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp [ih]

theorem mcWalkCount_eq_mcWalkDP (M C B d k : ℕ) :
    mcWalkCount M C B d k = mcWalkDP M C B d k (mcGoal M C) := by
  rw [mcWalkCount_eq_card_finsetWalkLength, mcWalkDP_eq_card_finsetWalkLength]

/-- Helper: every walk in `mcDigraph` starting from a state with boat bit `b₀` alternates the
boat bit at every step. -/
theorem walk_boat_parity {M C B d : ℕ} {u v : MCState M C}
    (p : ArrowWalk (mcDigraph M C B d).AdjHom u v) :
    v.2.2 = (if ArrowWalk.length p % 2 = 0 then u.2.2 else !u.2.2) := by
  induction p with
  | nil => simp
  | @cons t x q e ih =>
    have hadj : (mcDigraph M C B d).Adj t x := e.down
    have hflip : x.2.2 = !t.2.2 := by
      rcases hadj.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
    have hlen : ArrowWalk.length (ArrowWalk.cons q e) = ArrowWalk.length q + 1 := rfl
    change x.2.2 = if ArrowWalk.length (ArrowWalk.cons q e) % 2 = 0 then u.2.2 else !u.2.2
    rw [hlen, hflip, ih]
    by_cases hpar : ArrowWalk.length q % 2 = 0
    · have hpar' : (ArrowWalk.length q + 1) % 2 ≠ 0 := by omega
      simp [hpar, hpar']
    · have hpar' : (ArrowWalk.length q + 1) % 2 = 0 := by omega
      simp [hpar, hpar']

/-- Every walk from `mcStart` to `mcGoal` has odd length. -/
theorem odd_length_of_walk_start_goal {M C B d : ℕ}
    (p : ArrowWalk (mcDigraph M C B d).AdjHom (mcStart M C) (mcGoal M C)) :
    p.length % 2 = 1 := by
  have h := walk_boat_parity p
  simp only [mcStart_snd_snd, mcGoal_snd_snd, Bool.not_true] at h
  by_contra hne
  have hev : p.length % 2 = 0 := by omega
  simp [hev] at h

/-- Constructive step helper: build a walk of length `1` from a single legal adjacency. -/
def walkOfAdj {M C B d : ℕ} {u v : MCState M C} (h : (mcDigraph M C B d).Adj u v) :
    ArrowWalk (mcDigraph M C B d).AdjHom u v :=
  (ArrowWalk.nil u).cons ⟨h⟩

end Papers.arxiv_2210_12269
