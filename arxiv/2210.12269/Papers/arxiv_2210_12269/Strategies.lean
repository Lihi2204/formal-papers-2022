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
public import Papers.arxiv_2210_12269.EqualCounts

/-!
# General Solvability Strategies and Erratum Analysis

This module formalizes the general sufficient solvability strategies, the `d = 0` strategies, the
non-necessity example, and the Simultaneous Ferry counterexample and sharp repair from Spahn and
Zeilberger (`arXiv:2210.12269`):

- `Papers.arxiv_2210_12269.twoBoat_solvable`: Two Boat Strategy (`M - C ≥ 2d + 3`).
- `Papers.arxiv_2210_12269.bigBoat1_solvable`: Big Boat Strategy #1 (`B ≥ C + d + 1`).
- `Papers.arxiv_2210_12269.bigBoat2_solvable`: Big Boat Strategy #2 (`B ≥ M`, `C ≥ 2`).
- `Papers.arxiv_2210_12269.splitCannibals_solvable`: Split Cannibals Strategy
  (`M - C ≥ 2d + 1`, `B > ⌈C/2⌉ + d + 1`).
- `Papers.arxiv_2210_12269.simultaneousFerry_counterexample`: counterexample `(4, 4, 2, 0)` to
  the unguarded Simultaneous Ferry claim when `d = 0`.
- `Papers.arxiv_2210_12269.simultaneousFerry_solvable_repaired`: sharp repair of the
  Simultaneous Ferry Strategy requiring `1 ≤ d` in addition to `M - C ≥ 3d` and `B ≥ d + 2`.
- `Papers.arxiv_2210_12269.zeroMargin_gt_solvable`: `d = 0, M > C` strategy.
- `Papers.arxiv_2210_12269.zeroMargin_eq_ge_four_solvable`: `d = 0, M = C, B ≥ 4` strategy.
- `Papers.arxiv_2210_12269.generalStrategies_not_necessary`: explicit solvable witness
  `(7, 2, 4, 2)` violating all five general strategy conditions.

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2210_12269

open Digraph

/-! ### Step and ferrying helpers -/

private def mkSt {M C : ℕ} (m c : ℕ) (b : Bool) (hm : m ≤ M := by omega)
    (hc : c ≤ C := by omega) : MCState M C :=
  (⟨m, Nat.lt_succ_of_le hm⟩, ⟨c, Nat.lt_succ_of_le hc⟩, b)

private lemma mkSt_start (M C : ℕ) :
    mkSt (M := M) (C := C) M C true le_rfl le_rfl = mcStart M C := by
  ext <;> simp [mkSt]

private lemma mkSt_goal (M C : ℕ) :
    mkSt (M := M) (C := C) 0 0 false (Nat.zero_le M) (Nat.zero_le C) = mcGoal M C := by
  ext <;> simp [mkSt]

private lemma adj_fwd {M C B d m₁ c₁ m₂ c₂ : ℕ}
    (hm₁ : m₁ ≤ M) (hc₁ : c₁ ≤ C) (hm₂ : m₂ ≤ M) (hc₂ : c₂ ≤ C)
    (hleg₁ : (0 < m₁ → 0 < c₁ → c₁ + d ≤ m₁) ∧
      (0 < M - m₁ → 0 < C - c₁ → C - c₁ + d ≤ M - m₁))
    (hleg₂ : (0 < m₂ → 0 < c₂ → c₂ + d ≤ m₂) ∧
      (0 < M - m₂ → 0 < C - c₂ → C - c₂ + d ≤ M - m₂))
    (hm : m₂ ≤ m₁) (hc : c₂ ≤ c₁)
    (hboat : 0 < (m₁ - m₂) + (c₁ - c₂) ∧ (m₁ - m₂) + (c₁ - c₂) ≤ B ∧
      (0 < m₁ - m₂ → 0 < c₁ - c₂ → (c₁ - c₂) + d ≤ m₁ - m₂)) :
    (mcDigraph M C B d).Adj (mkSt m₁ c₁ true hm₁ hc₁) (mkSt m₂ c₂ false hm₂ hc₂) := by
  rw [mcDigraph_adj_iff]
  exact ⟨⟨hm₁, hc₁, hleg₁.1, hleg₁.2⟩, ⟨hm₂, hc₂, hleg₂.1, hleg₂.2⟩,
    Or.inl ⟨rfl, rfl, hm, hc, hboat⟩⟩

private lemma adj_bwd {M C B d m₁ c₁ m₂ c₂ : ℕ}
    (hm₁ : m₁ ≤ M) (hc₁ : c₁ ≤ C) (hm₂ : m₂ ≤ M) (hc₂ : c₂ ≤ C)
    (hleg₁ : (0 < m₁ → 0 < c₁ → c₁ + d ≤ m₁) ∧
      (0 < M - m₁ → 0 < C - c₁ → C - c₁ + d ≤ M - m₁))
    (hleg₂ : (0 < m₂ → 0 < c₂ → c₂ + d ≤ m₂) ∧
      (0 < M - m₂ → 0 < C - c₂ → C - c₂ + d ≤ M - m₂))
    (hm : m₁ ≤ m₂) (hc : c₁ ≤ c₂)
    (hboat : 0 < (m₂ - m₁) + (c₂ - c₁) ∧ (m₂ - m₁) + (c₂ - c₁) ≤ B ∧
      (0 < m₂ - m₁ → 0 < c₂ - c₁ → (c₂ - c₁) + d ≤ m₂ - m₁)) :
    (mcDigraph M C B d).Adj (mkSt m₁ c₁ false hm₁ hc₁) (mkSt m₂ c₂ true hm₂ hc₂) := by
  rw [mcDigraph_adj_iff]
  exact ⟨⟨hm₁, hc₁, hleg₁.1, hleg₁.2⟩, ⟨hm₂, hc₂, hleg₂.1, hleg₂.2⟩,
    Or.inr ⟨rfl, rfl, hm, hc, hboat⟩⟩

/-- Ferry missionaries from `(m₂, C, true)` down to `(m₁, C, true)` using `(2, 0)` forward and
`(1, 0)` backward while keeping `C + d + 1 ≤ m₁`. -/
private lemma ferry_missionaries_left {M C B d : ℕ} (hB : 2 ≤ B)
    {m₁ m₂ : ℕ} (hm₁ : C + d + 1 ≤ m₁) (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ M) :
    Relation.ReflTransGen (mcDigraph M C B d).Adj
      (mkSt m₂ C true hm₂ le_rfl) (mkSt m₁ C true (by omega) le_rfl) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
    have hstep1 : (mcDigraph M C B d).Adj
        (mkSt (m₁ + j + 1) C true hm₂ le_rfl)
        (mkSt (m₁ + j - 1) C false (by omega) le_rfl) :=
      adj_fwd hm₂ le_rfl (by omega) le_rfl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega) le_rfl ⟨by omega, by omega, by omega⟩
    have hstep2 : (mcDigraph M C B d).Adj
        (mkSt (m₁ + j - 1) C false (by omega) le_rfl)
        (mkSt (m₁ + j) C true (by omega) le_rfl) :=
      adj_bwd (by omega) le_rfl (by omega) le_rfl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by omega) le_rfl ⟨by omega, by omega, by omega⟩
    exact Relation.ReflTransGen.head hstep1
      (Relation.ReflTransGen.head hstep2 (ih (by omega) (by omega)))

/-- Ferry all remaining missionaries from `(m, 0, true)` to `mcGoal M C` via `(2, 0)/(1, 0)`
whenever `1 ≤ m` and `m + C + d ≤ M`. -/
private lemma ferry_missionaries_zero_cannibals {M C B d : ℕ} (hB : 2 ≤ B)
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m + C + d ≤ M) :
    Relation.ReflTransGen (mcDigraph M C B d).Adj
      (mkSt m 0 true (by omega) (Nat.zero_le C)) (mcGoal M C) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hle2 : k + 1 ≤ 2
    · have hstep : (mcDigraph M C B d).Adj
          (mkSt (k + 1) 0 true (by omega) (Nat.zero_le C))
          (mkSt 0 0 false (Nat.zero_le M) (Nat.zero_le C)) :=
        adj_fwd (by omega) (Nat.zero_le C) (Nat.zero_le M) (Nat.zero_le C)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (Nat.zero_le _) le_rfl ⟨by omega, by omega, by omega⟩
      rw [mkSt_goal] at hstep
      exact Relation.ReflTransGen.single hstep
    · have h1 : (mcDigraph M C B d).Adj
          (mkSt (k + 1) 0 true (by omega) (Nat.zero_le C))
          (mkSt (k - 1) 0 false (by omega) (Nat.zero_le C)) :=
        adj_fwd (by omega) (Nat.zero_le C) (by omega) (Nat.zero_le C)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega) le_rfl ⟨by omega, by omega, by omega⟩
      have h2 : (mcDigraph M C B d).Adj
          (mkSt (k - 1) 0 false (by omega) (Nat.zero_le C))
          (mkSt k 0 true (by omega) (Nat.zero_le C)) :=
        adj_bwd (by omega) (Nat.zero_le C) (by omega) (Nat.zero_le C)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega) le_rfl ⟨by omega, by omega, by omega⟩
      exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (ih (by omega) (by omega)))

/-! ### General Strategy 1: Two Boat Strategy -/

/-- Two Boat Strategy: whenever `1 ≤ C`, `2 ≤ B`, and `M - C ≥ 2d + 3` (which implies `1 ≤ M`),
the puzzle `(M, C, B, d)` is solvable using boats of size at most `2`. -/
theorem twoBoat_solvable (M C B d : ℕ) (hC : 1 ≤ C) (hB : 2 ≤ B)
    (h : C + 2 * d + 3 ≤ M) : mcSolvable M C B d := by
  rw [mcSolvable_iff_reflTransGen]
  have h1 : Relation.ReflTransGen (mcDigraph M C B d).Adj
      (mcStart M C) (mkSt (C + d + 1) C true (by omega) le_rfl) := by
    rw [← mkSt_start M C]
    exact ferry_missionaries_left (M := M) (C := C) (B := B) (d := d)
      hB le_rfl (by omega) le_rfl
  have hloop : ∀ c, 1 ≤ c → (hc : c ≤ C) →
      Relation.ReflTransGen (mcDigraph M C B d).Adj
        (mkSt (c + d + 1) c true (by omega) hc)
        (mkSt (d + 2) 1 true (by omega) hC) := by
    intro c
    induction c with
    | zero => intro h0; omega
    | succ k ih =>
      intro hk hle
      by_cases hk0 : k = 0
      · subst hk0
        have heq : (mkSt (0 + 1 + d + 1) (0 + 1) true (by omega) hle : MCState M C) =
            mkSt (d + 2) 1 true (by omega) hC := by
          ext <;> simp [mkSt]; omega
        rw [heq]
      · have s1 : (mcDigraph M C B d).Adj
            (mkSt (k + 1 + d + 1) (k + 1) true (by omega) hle)
            (mkSt (k + 1 + d + 1) (k - 1) false (by omega) (by omega)) :=
          adj_fwd (by omega) hle (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            le_rfl (by omega) ⟨by omega, by omega, by omega⟩
        have s2 : (mcDigraph M C B d).Adj
            (mkSt (k + 1 + d + 1) (k - 1) false (by omega) (by omega))
            (mkSt (k + 1 + d + 1) k true (by omega) (by omega)) :=
          adj_bwd (by omega) (by omega) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            le_rfl (by omega) ⟨by omega, by omega, by omega⟩
        have s3 : (mcDigraph M C B d).Adj
            (mkSt (k + 1 + d + 1) k true (by omega) (by omega))
            (mkSt (k + d) k false (by omega) (by omega)) :=
          adj_fwd (by omega) (by omega) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega) le_rfl ⟨by omega, by omega, by omega⟩
        have s4 : (mcDigraph M C B d).Adj
            (mkSt (k + d) k false (by omega) (by omega))
            (mkSt (k + d + 1) k true (by omega) (by omega)) :=
          adj_bwd (by omega) (by omega) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega) le_rfl ⟨by omega, by omega, by omega⟩
        exact Relation.ReflTransGen.head s1
          (Relation.ReflTransGen.head s2
            (Relation.ReflTransGen.head s3
              (Relation.ReflTransGen.head s4 (ih (by omega) (by omega)))))
  have hf1 : (mcDigraph M C B d).Adj
      (mkSt (d + 2) 1 true (by omega) hC)
      (mkSt (d + 2) 0 false (by omega) (Nat.zero_le C)) :=
    adj_fwd (by omega) hC (by omega) (Nat.zero_le C)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      le_rfl (by omega) ⟨by omega, by omega, by omega⟩
  have hf2 : (mcDigraph M C B d).Adj
      (mkSt (d + 2) 0 false (by omega) (Nat.zero_le C))
      (mkSt (d + 3) 0 true (by omega) (Nat.zero_le C)) :=
    adj_bwd (by omega) (Nat.zero_le C) (by omega) (Nat.zero_le C)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) le_rfl ⟨by omega, by omega, by omega⟩
  have hf3 := ferry_missionaries_zero_cannibals (M := M) (C := C) (B := B) (d := d)
    hB (m := d + 3) (by omega) (by omega)
  exact h1.trans ((hloop C hC le_rfl).trans
    (Relation.ReflTransGen.head hf1 (Relation.ReflTransGen.head hf2 hf3)))

/-! ### General Strategy 2: Big Boat Strategy #1 -/

/-- Big Boat Strategy #1: whenever `1 ≤ M`, `1 ≤ C`, `2 ≤ B`, `C + d ≤ M`, and `C + d + 1 ≤ B`,
the puzzle `(M, C, B, d)` is solvable. -/
theorem bigBoat1_solvable (M C B d : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) (hB : 2 ≤ B)
    (hMC : C + d ≤ M) (hB' : C + d + 1 ≤ B) : mcSolvable M C B d := by
  rw [mcSolvable_iff_reflTransGen]
  have hfrom : ∀ m, C + d ≤ m → m ≤ C + d + 1 → (hm : m ≤ M) →
      Relation.ReflTransGen (mcDigraph M C B d).Adj
        (mkSt m C true hm le_rfl) (mcGoal M C) := by
    intro m hm1 hm2 hmM
    have s1 : (mcDigraph M C B d).Adj
        (mkSt m C true hmM le_rfl)
        (mkSt 0 C false (Nat.zero_le M) le_rfl) :=
      adj_fwd hmM le_rfl (Nat.zero_le M) le_rfl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (Nat.zero_le _) le_rfl ⟨by omega, by omega, by omega⟩
    have s2 : (mcDigraph M C B d).Adj
        (mkSt 0 C false (Nat.zero_le M) le_rfl)
        (mkSt (C + d) C true hMC le_rfl) :=
      adj_bwd (Nat.zero_le M) le_rfl hMC le_rfl
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (Nat.zero_le _) le_rfl ⟨by omega, by omega, by omega⟩
    have s3 : (mcDigraph M C B d).Adj
        (mkSt (C + d) C true hMC le_rfl)
        (mkSt 0 (C - 1) false (Nat.zero_le M) (by omega)) :=
      adj_fwd hMC le_rfl (Nat.zero_le M) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (Nat.zero_le _) (by omega) ⟨by omega, by omega, by omega⟩
    by_cases hC1 : C = 1
    · subst hC1
      rw [mkSt_goal] at s3
      exact Relation.ReflTransGen.head s1
        (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s3))
    · have s4 : (mcDigraph M C B d).Adj
          (mkSt 0 (C - 1) false (Nat.zero_le M) (by omega))
          (mkSt 0 C true (Nat.zero_le M) le_rfl) :=
        adj_bwd (Nat.zero_le M) (by omega) (Nat.zero_le M) le_rfl
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          le_rfl (by omega) ⟨by omega, by omega, by omega⟩
      have s5 : (mcDigraph M C B d).Adj
          (mkSt 0 C true (Nat.zero_le M) le_rfl)
          (mkSt 0 0 false (Nat.zero_le M) (Nat.zero_le C)) :=
        adj_fwd (Nat.zero_le M) le_rfl (Nat.zero_le M) (Nat.zero_le C)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          le_rfl (Nat.zero_le _) ⟨by omega, by omega, by omega⟩
      rw [mkSt_goal] at s5
      exact Relation.ReflTransGen.head s1
        (Relation.ReflTransGen.head s2
          (Relation.ReflTransGen.head s3
            (Relation.ReflTransGen.head s4 (Relation.ReflTransGen.single s5))))
  by_cases hle : M ≤ C + d + 1
  · rw [← mkSt_start M C]; exact hfrom M hMC hle le_rfl
  · have hred : Relation.ReflTransGen (mcDigraph M C B d).Adj
        (mcStart M C) (mkSt (C + d + 1) C true (by omega) le_rfl) := by
      rw [← mkSt_start M C]
      exact ferry_missionaries_left (M := M) (C := C) (B := B) (d := d)
        hB le_rfl (by omega) le_rfl
    exact hred.trans (hfrom (C + d + 1) (by omega) le_rfl (by omega))

/-! ### General Strategy 3: Big Boat Strategy #2 -/

/-- Big Boat Strategy #2: whenever `1 ≤ M`, `2 ≤ C`, `C + d ≤ M`, and `M ≤ B`, the puzzle
`(M, C, B, d)` is solvable in 5 crossings. -/
theorem bigBoat2_solvable (M C B d : ℕ) (hM : 1 ≤ M) (hC : 2 ≤ C)
    (hMC : C + d ≤ M) (hB : M ≤ B) : mcSolvable M C B d := by
  rw [mcSolvable_iff_reflTransGen]
  have s1 : (mcDigraph M C B d).Adj
      (mkSt M C true le_rfl le_rfl)
      (mkSt M (C - 2) false le_rfl (by omega)) :=
    adj_fwd le_rfl le_rfl le_rfl (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      le_rfl (by omega) ⟨by omega, by omega, by omega⟩
  have s2 : (mcDigraph M C B d).Adj
      (mkSt M (C - 2) false le_rfl (by omega))
      (mkSt M (C - 1) true le_rfl (by omega)) :=
    adj_bwd le_rfl (by omega) le_rfl (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      le_rfl (by omega) ⟨by omega, by omega, by omega⟩
  have s3 : (mcDigraph M C B d).Adj
      (mkSt M (C - 1) true le_rfl (by omega))
      (mkSt 0 (C - 1) false (Nat.zero_le M) (by omega)) :=
    adj_fwd le_rfl (by omega) (Nat.zero_le M) (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (Nat.zero_le _) le_rfl ⟨by omega, by omega, by omega⟩
  have s4 : (mcDigraph M C B d).Adj
      (mkSt 0 (C - 1) false (Nat.zero_le M) (by omega))
      (mkSt 0 C true (Nat.zero_le M) le_rfl) :=
    adj_bwd (Nat.zero_le M) (by omega) (Nat.zero_le M) le_rfl
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      le_rfl (by omega) ⟨by omega, by omega, by omega⟩
  have s5 : (mcDigraph M C B d).Adj
      (mkSt 0 C true (Nat.zero_le M) le_rfl)
      (mkSt 0 0 false (Nat.zero_le M) (Nat.zero_le C)) :=
    adj_fwd (Nat.zero_le M) le_rfl (Nat.zero_le M) (Nat.zero_le C)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      le_rfl (Nat.zero_le _) ⟨by omega, by omega, by omega⟩
  rw [mkSt_start] at s1
  rw [mkSt_goal] at s5
  exact Relation.ReflTransGen.head s1
    (Relation.ReflTransGen.head s2
      (Relation.ReflTransGen.head s3
        (Relation.ReflTransGen.head s4 (Relation.ReflTransGen.single s5))))

/-! ### General Strategy 4: Split Cannibals Strategy -/

/-- Split Cannibals Strategy: whenever `1 ≤ M`, `1 ≤ C`, `2 ≤ B`, `M - C ≥ 2d + 1`, and
`B > ⌈C/2⌉ + d + 1` (where `(C + 1) / 2 = ⌈C/2⌉`), the puzzle `(M, C, B, d)` is solvable. -/
theorem splitCannibals_solvable (M C B d : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) (hB : 2 ≤ B)
    (hMC : C + 2 * d + 1 ≤ M) (hB' : (C + 1) / 2 + d + 1 < B) : mcSolvable M C B d := by
  by_cases hC1 : C = 1
  · subst hC1
    exact bigBoat1_solvable M 1 B d hM le_rfl hB (by omega) (by omega)
  · by_cases hbig : C + 2 * d + 3 ≤ M
    · exact twoBoat_solvable M C B d hC hB hbig
    · rw [mcSolvable_iff_reflTransGen]
      set h := (C + 1) / 2
      set r := C - h
      set mRem := M - (h + d + 1)
      have hhr : h + r = C ∧ r ≤ h ∧ h ≤ r + 1 ∧ 1 ≤ h ∧ 1 ≤ r := by omega
      have s1 : (mcDigraph M C B d).Adj
          (mkSt M C true le_rfl le_rfl)
          (mkSt M (r - 1) false le_rfl (by omega)) :=
        adj_fwd le_rfl le_rfl le_rfl (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          le_rfl (by omega) ⟨by omega, by omega, by omega⟩
      have s2 : (mcDigraph M C B d).Adj
          (mkSt M (r - 1) false le_rfl (by omega))
          (mkSt M r true le_rfl (by omega)) :=
        adj_bwd le_rfl (by omega) le_rfl (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          le_rfl (by omega) ⟨by omega, by omega, by omega⟩
      have s3 : (mcDigraph M C B d).Adj
          (mkSt M r true le_rfl (by omega))
          (mkSt mRem r false (by omega) (by omega)) :=
        adj_fwd le_rfl (by omega) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega) le_rfl ⟨by omega, by omega, by omega⟩
      have s4 : (mcDigraph M C B d).Adj
          (mkSt mRem r false (by omega) (by omega))
          (mkSt (mRem + 1) r true (by omega) (by omega)) :=
        adj_bwd (by omega) (by omega) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega) le_rfl ⟨by omega, by omega, by omega⟩
      have s5 : (mcDigraph M C B d).Adj
          (mkSt (mRem + 1) r true (by omega) (by omega))
          (mkSt 0 r false (Nat.zero_le M) (by omega)) :=
        adj_fwd (by omega) (by omega) (Nat.zero_le M) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (Nat.zero_le _) le_rfl ⟨by omega, by omega, by omega⟩
      have s6 : (mcDigraph M C B d).Adj
          (mkSt 0 r false (Nat.zero_le M) (by omega))
          (mkSt 0 (r + 1) true (Nat.zero_le M) (by omega)) :=
        adj_bwd (Nat.zero_le M) (by omega) (Nat.zero_le M) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          le_rfl (by omega) ⟨by omega, by omega, by omega⟩
      have s7 : (mcDigraph M C B d).Adj
          (mkSt 0 (r + 1) true (Nat.zero_le M) (by omega))
          (mkSt 0 0 false (Nat.zero_le M) (Nat.zero_le C)) :=
        adj_fwd (Nat.zero_le M) (by omega) (Nat.zero_le M) (Nat.zero_le C)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          le_rfl (Nat.zero_le _) ⟨by omega, by omega, by omega⟩
      rw [mkSt_start] at s1
      rw [mkSt_goal] at s7
      exact Relation.ReflTransGen.head s1
        (Relation.ReflTransGen.head s2
          (Relation.ReflTransGen.head s3
            (Relation.ReflTransGen.head s4
              (Relation.ReflTransGen.head s5
                (Relation.ReflTransGen.head s6 (Relation.ReflTransGen.single s7))))))

/-! ### General Strategy 5: Simultaneous Ferry Counterexample and Sharp Repair -/

/-- Counterexample to the unguarded Simultaneous Ferry claim: when `d = 0`, the parameters
`(M, C, B, d) = (4, 4, 2, 0)` satisfy all standing assumptions together with `M - C ≥ 3d` and
`B ≥ d + 2`, yet the puzzle is unsolvable. -/
theorem simultaneousFerry_counterexample :
    ∃ M C B d : ℕ, 1 ≤ M ∧ 1 ≤ C ∧ 2 ≤ B ∧ C + d ≤ M ∧ C + 3 * d ≤ M ∧ d + 2 ≤ B ∧
      ¬ mcSolvable M C B d := by
  refine ⟨4, 4, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [equalCounts_boat2_solvable_iff 4 (by omega)]
  omega

/-- Repaired Simultaneous Ferry Strategy: adding the sharp condition `1 ≤ d` (so that returning
`d` missionaries forms a nonempty boat), every `(M, C, B, d)` with `1 ≤ M`, `1 ≤ C`, `1 ≤ d`,
`M - C ≥ 3d`, and `B ≥ d + 2` is solvable. -/
theorem simultaneousFerry_solvable_repaired (M C B d : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hd : 1 ≤ d) (hMC : C + 3 * d ≤ M) (hB : d + 2 ≤ B) : mcSolvable M C B d := by
  rw [mcSolvable_iff_reflTransGen]
  have s0a : (mcDigraph M C B d).Adj
      (mkSt M C true le_rfl le_rfl)
      (mkSt (M - (d + 1)) C false (by omega) le_rfl) :=
    adj_fwd le_rfl le_rfl (by omega) le_rfl
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) le_rfl ⟨by omega, by omega, by omega⟩
  have s0b : (mcDigraph M C B d).Adj
      (mkSt (M - (d + 1)) C false (by omega) le_rfl)
      (mkSt (M - d) C true (by omega) le_rfl) :=
    adj_bwd (by omega) le_rfl (by omega) le_rfl
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) le_rfl ⟨by omega, by omega, by omega⟩
  have hloop : ∀ c, (hc : c ≤ C) →
      Relation.ReflTransGen (mcDigraph M C B d).Adj
        (mkSt (M - d - (C - c)) c true (by omega) hc)
        (mkSt (M - d - C) 0 true (by omega) (Nat.zero_le C)) := by
    intro c
    induction c with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hle
      have hfwd : (mcDigraph M C B d).Adj
          (mkSt (M - d - (C - (k + 1))) (k + 1) true (by omega) hle)
          (mkSt (M - d - (C - (k + 1)) - (d + 1)) k false (by omega) (by omega)) :=
        adj_fwd (by omega) hle (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega) (by omega) ⟨by omega, by omega, by omega⟩
      have hbwd : (mcDigraph M C B d).Adj
          (mkSt (M - d - (C - (k + 1)) - (d + 1)) k false (by omega) (by omega))
          (mkSt (M - d - (C - k)) k true (by omega) (by omega)) :=
        adj_bwd (by omega) (by omega) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by omega) le_rfl ⟨by omega, by omega, by omega⟩
      exact Relation.ReflTransGen.head hfwd (Relation.ReflTransGen.head hbwd (ih (by omega)))
  have hstart : Relation.ReflTransGen (mcDigraph M C B d).Adj
      (mcStart M C) (mkSt (M - d - (C - C)) C true (by omega) le_rfl) := by
    rw [mkSt_start] at s0a
    have h1 := Relation.ReflTransGen.head s0a (Relation.ReflTransGen.single s0b)
    simpa [Nat.sub_self, Nat.sub_zero] using h1
  have hfinish := ferry_missionaries_zero_cannibals (M := M) (C := C) (B := B) (d := d)
    (by omega) (m := M - d - C) (by omega) (by omega)
  exact hstart.trans ((hloop C le_rfl).trans hfinish)

/-! ### Special strategies for `d = 0` -/

/-- Zero-margin strict-surplus strategy: whenever `1 ≤ C`, `C < M`, and `2 ≤ B`, the puzzle
`(M, C, B, 0)` is solvable. -/
theorem zeroMargin_gt_solvable (M C B : ℕ) (hC : 1 ≤ C) (hMC : C < M) (hB : 2 ≤ B) :
    mcSolvable M C B 0 := by
  rw [mcSolvable_iff_reflTransGen]
  have hred : Relation.ReflTransGen (mcDigraph M C B 0).Adj
      (mcStart M C) (mkSt (C + 1) C true (by omega) le_rfl) := by
    rw [← mkSt_start M C]
    exact ferry_missionaries_left (M := M) (C := C) (B := B) (d := 0)
      hB (by omega) (by omega) le_rfl
  have hloop : ∀ c, 1 ≤ c → (hc : c ≤ C) →
      Relation.ReflTransGen (mcDigraph M C B 0).Adj
        (mkSt (c + 1) c true (by omega) hc)
        (mkSt 2 1 true (by omega) hC) := by
    intro c
    induction c with
    | zero => intro h0; omega
    | succ k ih =>
      intro hk hle
      by_cases hk0 : k = 0
      · subst hk0; exact Relation.ReflTransGen.refl
      · have s1 : (mcDigraph M C B 0).Adj
            (mkSt (k + 2) (k + 1) true (by omega) hle)
            (mkSt (k + 1) k false (by omega) (by omega)) :=
          adj_fwd (by omega) hle (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega) (by omega) ⟨by omega, by omega, by omega⟩
        have s2 : (mcDigraph M C B 0).Adj
            (mkSt (k + 1) k false (by omega) (by omega))
            (mkSt (k + 1) (k + 1) true (by omega) hle) :=
          adj_bwd (by omega) (by omega) (by omega) hle
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            le_rfl (by omega) ⟨by omega, by omega, by omega⟩
        have s3 : (mcDigraph M C B 0).Adj
            (mkSt (k + 1) (k + 1) true (by omega) hle)
            (mkSt k k false (by omega) (by omega)) :=
          adj_fwd (by omega) hle (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega) (by omega) ⟨by omega, by omega, by omega⟩
        have s4 : (mcDigraph M C B 0).Adj
            (mkSt k k false (by omega) (by omega))
            (mkSt (k + 1) k true (by omega) (by omega)) :=
          adj_bwd (by omega) (by omega) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega) le_rfl ⟨by omega, by omega, by omega⟩
        exact Relation.ReflTransGen.head s1
          (Relation.ReflTransGen.head s2
            (Relation.ReflTransGen.head s3
              (Relation.ReflTransGen.head s4 (ih (by omega) (by omega)))))
  have hf1 : (mcDigraph M C B 0).Adj
      (mkSt 2 1 true (by omega) hC)
      (mkSt 1 0 false (by omega) (Nat.zero_le C)) :=
    adj_fwd (by omega) hC (by omega) (Nat.zero_le C)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  have hf2 : (mcDigraph M C B 0).Adj
      (mkSt 1 0 false (by omega) (Nat.zero_le C))
      (mkSt 1 1 true (by omega) hC) :=
    adj_bwd (by omega) (Nat.zero_le C) (by omega) hC
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      le_rfl (by omega) ⟨by omega, by omega, by omega⟩
  have hf3 : (mcDigraph M C B 0).Adj
      (mkSt 1 1 true (by omega) hC)
      (mkSt 0 0 false (Nat.zero_le M) (Nat.zero_le C)) :=
    adj_fwd (by omega) hC (Nat.zero_le M) (Nat.zero_le C)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) (by omega) ⟨by omega, by omega, by omega⟩
  rw [mkSt_goal] at hf3
  exact hred.trans ((hloop C hC le_rfl).trans
    (Relation.ReflTransGen.head hf1
      (Relation.ReflTransGen.head hf2 (Relation.ReflTransGen.single hf3))))

/-- Zero-margin equal-count strategy: whenever `1 ≤ M` and `4 ≤ B`, the puzzle `(M, M, B, 0)` is
solvable. -/
theorem zeroMargin_eq_ge_four_solvable (M B : ℕ) (hM : 1 ≤ M) (hB : 4 ≤ B) :
    mcSolvable M M B 0 :=
  equalCounts_boatGeFour_solvable M B hM hB

/-! ### Non-necessity of the five general strategy conditions -/

/-- The five general strategy sufficient conditions are not necessary for solvability: the puzzle
`(M, C, B, d) = (7, 2, 4, 2)` satisfies all standing assumptions (`1 ≤ M`, `1 ≤ C`, `2 ≤ B`,
`C + d ≤ M`), violates every one of the five general conditions (including the unguarded
Simultaneous Ferry condition), and yet admits a 7-crossing solution. -/
theorem generalStrategies_not_necessary :
    ∃ M C B d : ℕ, 1 ≤ M ∧ 1 ≤ C ∧ 2 ≤ B ∧ C + d ≤ M ∧
      ¬ (C + 2 * d + 3 ≤ M) ∧
      ¬ (C + d + 1 ≤ B) ∧
      ¬ (M ≤ B ∧ 2 ≤ C) ∧
      ¬ (C + 2 * d + 1 ≤ M ∧ (C + 1) / 2 + d + 1 < B) ∧
      ¬ (C + 3 * d ≤ M ∧ d + 2 ≤ B) ∧
      mcSolvable M C B d := by
  refine ⟨7, 2, 4, 2, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [mcSolvable_iff_reflTransGen]
  have s1 : (mcDigraph 7 2 4 2).Adj (mcStart 7 2) (mkSt 7 0 false) := by decide
  have s2 : (mcDigraph 7 2 4 2).Adj (mkSt 7 0 false) (mkSt 7 1 true) := by decide
  have s3 : (mcDigraph 7 2 4 2).Adj (mkSt 7 1 true) (mkSt 3 1 false) := by decide
  have s4 : (mcDigraph 7 2 4 2).Adj (mkSt 3 1 false) (mkSt 4 1 true) := by decide
  have s5 : (mcDigraph 7 2 4 2).Adj (mkSt 4 1 true) (mkSt 1 0 false) := by decide
  have s6 : (mcDigraph 7 2 4 2).Adj (mkSt 1 0 false) (mkSt 2 0 true) := by decide
  have s7 : (mcDigraph 7 2 4 2).Adj (mkSt 2 0 true) (mcGoal 7 2) := by decide
  exact Relation.ReflTransGen.head s1
    (Relation.ReflTransGen.head s2
      (Relation.ReflTransGen.head s3
        (Relation.ReflTransGen.head s4
          (Relation.ReflTransGen.head s5
            (Relation.ReflTransGen.head s6
              (Relation.ReflTransGen.single s7))))))

end Papers.arxiv_2210_12269
