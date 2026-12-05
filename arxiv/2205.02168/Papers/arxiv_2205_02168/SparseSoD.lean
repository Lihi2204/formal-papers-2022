module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2205_02168.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Constant-Width Sparse `SoD` CNF and Width-3 Resolution Refutation

This module implements the constant-width (width-3) binary-tree sparsification `sparseSoDCNF N` of
`sodCNF N` (`main.tex:800, 956`) and proves that it admits a linear-size width-3 Resolution
refutation (`sparseSoDCNF_refutableInWidth_three`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Binary-tree sparsification `sparseSoDCNF` -/

/-- Number of binary-tree routing bits `max 1 ⌈log₂ N⌉` for `sparseSoDCNF N`. -/
@[expose] public def sparseBits (N : ℕ) : ℕ :=
  max 1 (Nat.clog 2 N)

public theorem sparseBits_pos (N : ℕ) : 0 < sparseBits N := by
  unfold sparseBits
  omega

public theorem le_two_pow_sparseBits (N : ℕ) : N ≤ 2 ^ sparseBits N := by
  have h1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
  have h2 : Nat.clog 2 N ≤ sparseBits N := le_max_right _ _
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)

/-- Routing nodes in the disjoint binary-tree sparsification of `SoD_N`:
each macro-node `(i, j)` sits at `t = 0, p = 0`, and branches through depths `t = 0, ..., b - 1`
over partial prefixes `p : Fin (2 ^ t)`. -/
public abbrev SparseNode (N : ℕ) :=
  Fin N × Fin N × (t : Fin (sparseBits N)) × Fin (2 ^ t.val)

/-- Variables of `sparseSoDCNF N`: `false` = activity bit, `true` = branch direction bit. -/
public abbrev SparseSoDVar (N : ℕ) := Bool × SparseNode N

/-- Activity variable of a routing node. -/
@[expose] public def sparseActVar {N : ℕ} (u : SparseNode N) : SparseSoDVar N := (false, u)

public theorem sparseActVar_eq_pair {N : ℕ} (u : SparseNode N) :
    sparseActVar u = (false, u) := rfl

/-- Direction variable of a routing node. -/
@[expose] public def sparseDirVar {N : ℕ} (u : SparseNode N) : SparseSoDVar N := (true, u)

public theorem sparseDirVar_eq_pair {N : ℕ} (u : SparseNode N) :
    sparseDirVar u = (true, u) := rfl

/-- Macro-node `(i, j)` viewed as a `SparseNode N` at tree depth `0`. -/
@[expose] public def sparseMacro {N : ℕ} (i j : Fin N) : SparseNode N :=
  (i, j, ⟨⟨0, sparseBits_pos N⟩, ⟨0, by simp⟩⟩)

public theorem sparseMacro_eq_tuple {N : ℕ} (i j : Fin N) :
    sparseMacro i j = (i, j, ⟨⟨0, sparseBits_pos N⟩, ⟨0, by simp⟩⟩) := rfl

/-- Left (`bit = false`) or right (`bit = true`) internal child of a routing node at `t + 1 < b`. -/
@[expose] public def sparseChild {N : ℕ} (i j : Fin N) (t : Fin (sparseBits N))
    (ht : t.val + 1 < sparseBits N) (p : Fin (2 ^ t.val)) (bit : Bool) : SparseNode N :=
  let p' : ℕ := p.val + if bit then 2 ^ t.val else 0
  have hp' : p' < 2 ^ (t.val + 1) := by
    have hp := p.isLt
    dsimp only [p']
    rw [pow_succ]
    split_ifs <;> omega
  (i, j, ⟨⟨t.val + 1, ht⟩, ⟨p', hp'⟩⟩)

public theorem sparseChild_eq_tuple {N : ℕ} (i j : Fin N) (t : Fin (sparseBits N))
    (ht : t.val + 1 < sparseBits N) (p : Fin (2 ^ t.val)) (bit : Bool) :
    sparseChild i j t ht p bit =
      (i, j, ⟨⟨t.val + 1, ht⟩, ⟨p.val + if bit then 2 ^ t.val else 0, by
        have hp := p.isLt; rw [pow_succ]; split_ifs <;> omega⟩⟩) := rfl

/-- Upper bound on the number of variables of `sparseSoDCNF N`: `≤ 4 * N ^ 3` (for `N ≥ 1`). -/
public theorem card_sparseSoDVar_le (N : ℕ) [NeZero N] :
    Fintype.card (SparseSoDVar N) ≤ 4 * N ^ 3 := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsum : ∀ b : ℕ, (∑ t : Fin b, 2 ^ t.val) + 1 = 2 ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      omega
  have h2b : 2 ^ sparseBits N ≤ 2 * N := by
    unfold sparseBits
    by_cases h1 : Nat.clog 2 N ≤ 1
    · have hmax : max 1 (Nat.clog 2 N) = 1 := max_eq_left h1
      rw [hmax]
      omega
    · have hpos : 0 < Nat.clog 2 N := by omega
      have hmax : max 1 (Nat.clog 2 N) = Nat.clog 2 N := max_eq_right (by omega)
      rw [hmax]
      have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
        by_contra hle
        have := (Nat.clog_le_iff_le_pow (by decide)).mpr (not_lt.mp hle)
        omega
      have heq : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        conv_lhs => rw [show Nat.clog 2 N = (Nat.clog 2 N - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hcard : Fintype.card (SparseSoDVar N) =
      2 * (N * (N * ∑ t : Fin (sparseBits N), 2 ^ t.val)) := by
    simp [Fintype.card_sigma, Fintype.card_prod]
  rw [hcard]
  have hsum_le : (∑ t : Fin (sparseBits N), 2 ^ t.val) ≤ 2 * N := by
    have := hsum (sparseBits N)
    omega
  calc 2 * (N * (N * ∑ t : Fin (sparseBits N), 2 ^ t.val))
      ≤ 2 * (N * (N * (2 * N))) := by gcongr
    _ = 4 * N ^ 3 := by ring

/-- Explicit width-3 CNF encoding `sparseSoDCNF N` of the disjoint binary-tree sparsification of
`SoD_N` (`main.tex:800, 956`). -/
@[expose] public def sparseSoDCNF (N : ℕ) [NeZero N] : CNF (SparseSoDVar N) :=
  let hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let z : Fin N := ⟨0, hn⟩
  let last : Fin N := ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩
  let srcClause : Clause (SparseSoDVar N) := [(sparseActVar (sparseMacro z z), true)]
  let lastRowClauses : CNF (SparseSoDVar N) :=
    (List.finRange N).map fun j => [(sparseActVar (sparseMacro last j), false)]
  let stepClauses : CNF (SparseSoDVar N) :=
    (List.finRange N).flatMap fun i =>
      if hi : i.val + 1 < N then
        let i1 : Fin N := ⟨i.val + 1, hi⟩
        (List.finRange N).flatMap fun j =>
          (List.finRange (sparseBits N)).flatMap fun t =>
            (List.finRange (2 ^ t.val)).flatMap fun p =>
              let u : SparseNode N := (i, j, ⟨t, p⟩)
              if ht : t.val + 1 < sparseBits N then
                [ [(sparseActVar u, false), (sparseDirVar u, true),
                    (sparseActVar (sparseChild i j t ht p false), true)],
                  [(sparseActVar u, false), (sparseDirVar u, false),
                    (sparseActVar (sparseChild i j t ht p true), true)] ]
              else
                let k0 := p.val
                let k1 := p.val + 2 ^ t.val
                let c0 : Clause (SparseSoDVar N) :=
                  if hk0 : k0 < N then
                    [(sparseActVar u, false), (sparseDirVar u, true),
                      (sparseActVar (sparseMacro i1 ⟨k0, hk0⟩), true)]
                  else [(sparseActVar u, false), (sparseDirVar u, true)]
                let c1 : Clause (SparseSoDVar N) :=
                  if hk1 : k1 < N then
                    [(sparseActVar u, false), (sparseDirVar u, false),
                      (sparseActVar (sparseMacro i1 ⟨k1, hk1⟩), true)]
                  else [(sparseActVar u, false), (sparseDirVar u, false)]
                [c0, c1]
      else []
  srcClause :: (lastRowClauses ++ stepClauses)

public theorem sparseSoDCNF_eq_cons (N : ℕ) [NeZero N] :
    sparseSoDCNF N =
      let hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      let z : Fin N := ⟨0, hn⟩
      let last : Fin N := ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩
      let srcClause : Clause (SparseSoDVar N) := [(sparseActVar (sparseMacro z z), true)]
      let lastRowClauses : CNF (SparseSoDVar N) :=
        (List.finRange N).map fun j => [(sparseActVar (sparseMacro last j), false)]
      let stepClauses : CNF (SparseSoDVar N) :=
        (List.finRange N).flatMap fun i =>
          if hi : i.val + 1 < N then
            let i1 : Fin N := ⟨i.val + 1, hi⟩
            (List.finRange N).flatMap fun j =>
              (List.finRange (sparseBits N)).flatMap fun t =>
                (List.finRange (2 ^ t.val)).flatMap fun p =>
                  let u : SparseNode N := (i, j, ⟨t, p⟩)
                  if ht : t.val + 1 < sparseBits N then
                    [ [(sparseActVar u, false), (sparseDirVar u, true),
                        (sparseActVar (sparseChild i j t ht p false), true)],
                      [(sparseActVar u, false), (sparseDirVar u, false),
                        (sparseActVar (sparseChild i j t ht p true), true)] ]
                  else
                    let k0 := p.val
                    let k1 := p.val + 2 ^ t.val
                    let c0 : Clause (SparseSoDVar N) :=
                      if hk0 : k0 < N then
                        [(sparseActVar u, false), (sparseDirVar u, true),
                          (sparseActVar (sparseMacro i1 ⟨k0, hk0⟩), true)]
                      else [(sparseActVar u, false), (sparseDirVar u, true)]
                    let c1 : Clause (SparseSoDVar N) :=
                      if hk1 : k1 < N then
                        [(sparseActVar u, false), (sparseDirVar u, false),
                          (sparseActVar (sparseMacro i1 ⟨k1, hk1⟩), true)]
                      else [(sparseActVar u, false), (sparseDirVar u, false)]
                    [c0, c1]
          else []
      srcClause :: (lastRowClauses ++ stepClauses) := rfl

/-- Every clause of `sparseSoDCNF N` has length (and hence width) at most `3`. -/
public theorem sparseSoDCNF_width_le (N : ℕ) [NeZero N] {c : Clause (SparseSoDVar N)}
    (hc : c ∈ sparseSoDCNF N) :
    c.length ≤ 3 := by
  unfold sparseSoDCNF at hc
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hc
  rcases hc with rfl | ⟨j, rfl⟩ | ⟨i, hi⟩
  · simp
  · simp
  · split_ifs at hi with hlt
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, t, p, hp⟩
      by_cases ht : t.val + 1 < sparseBits N
      · simp only [ht, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp
      · simp only [ht, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> split_ifs <;> simp
    · simp at hi

/-- Polynomial size bound on the number of clauses of `sparseSoDCNF N`: `≤ 1 + N + 4 * N ^ 3`. -/
public theorem length_sparseSoDCNF_le (N : ℕ) [NeZero N] :
    (sparseSoDCNF N).length ≤ 1 + N + 4 * N ^ 3 := by
  have hsum : ∀ b : ℕ, (∑ t : Fin b, 2 ^ t.val) + 1 = 2 ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      omega
  have h2b : 2 ^ sparseBits N ≤ 2 * N := by
    have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    unfold sparseBits
    by_cases h1 : Nat.clog 2 N ≤ 1
    · rw [max_eq_left h1]; omega
    · rw [max_eq_right (by omega)]
      have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
        by_contra hle
        have := (Nat.clog_le_iff_le_pow (by decide)).mpr (not_lt.mp hle)
        omega
      have heq : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        conv_lhs => rw [show Nat.clog 2 N = (Nat.clog 2 N - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hlist_sum : ∀ {α : Type} (l : List α) (f : α → List (Clause (SparseSoDVar N))) (B : ℕ),
      (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α l f B hB
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB a List.mem_cons_self
      have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
      have : (tl.length + 1) * B = tl.length * B + B := Nat.succ_mul _ _
      omega
  unfold sparseSoDCNF
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange]
  have hsteps :
      ((List.finRange N).flatMap fun i =>
        if hi : i.val + 1 < N then
          (List.finRange N).flatMap fun j =>
            (List.finRange (sparseBits N)).flatMap fun t =>
              (List.finRange (2 ^ t.val)).flatMap fun p =>
                let u : SparseNode N := (i, j, ⟨t, p⟩)
                if ht : t.val + 1 < sparseBits N then
                  [ [(sparseActVar u, false), (sparseDirVar u, true),
                      (sparseActVar (sparseChild i j t ht p false), true)],
                    [(sparseActVar u, false), (sparseDirVar u, false),
                      (sparseActVar (sparseChild i j t ht p true), true)] ]
                else
                  let k0 := p.val
                  let k1 := p.val + 2 ^ t.val
                  let c0 : Clause (SparseSoDVar N) :=
                    if hk0 : k0 < N then
                      [(sparseActVar u, false), (sparseDirVar u, true),
                        (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k0, hk0⟩), true)]
                    else [(sparseActVar u, false), (sparseDirVar u, true)]
                  let c1 : Clause (SparseSoDVar N) :=
                    if hk1 : k1 < N then
                      [(sparseActVar u, false), (sparseDirVar u, false),
                        (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k1, hk1⟩), true)]
                    else [(sparseActVar u, false), (sparseDirVar u, false)]
                  [c0, c1]
        else []).length ≤ 4 * N ^ 3 := by
    refine le_trans (hlist_sum (List.finRange N) _ (4 * N ^ 2) ?_) ?_
    · intro i _
      split_ifs with hi
      · refine le_trans (hlist_sum (List.finRange N) _ (4 * N) ?_) ?_
        · intro j _
          have h3 :
              ((List.finRange (sparseBits N)).flatMap fun t =>
                (List.finRange (2 ^ t.val)).flatMap fun p =>
                  let u : SparseNode N := (i, j, ⟨t, p⟩)
                  if ht : t.val + 1 < sparseBits N then
                    [ [(sparseActVar u, false), (sparseDirVar u, true),
                        (sparseActVar (sparseChild i j t ht p false), true)],
                      [(sparseActVar u, false), (sparseDirVar u, false),
                        (sparseActVar (sparseChild i j t ht p true), true)] ]
                  else
                    let k0 := p.val
                    let k1 := p.val + 2 ^ t.val
                    let c0 : Clause (SparseSoDVar N) :=
                      if hk0 : k0 < N then
                        [(sparseActVar u, false), (sparseDirVar u, true),
                          (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k0, hk0⟩), true)]
                      else [(sparseActVar u, false), (sparseDirVar u, true)]
                    let c1 : Clause (SparseSoDVar N) :=
                      if hk1 : k1 < N then
                        [(sparseActVar u, false), (sparseDirVar u, false),
                          (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k1, hk1⟩), true)]
                      else [(sparseActVar u, false), (sparseDirVar u, false)]
                    [c0, c1]).length ≤
              2 * ∑ t : Fin (sparseBits N), 2 ^ t.val := by
            rw [List.length_flatMap]
            have hmap : ∀ t : Fin (sparseBits N),
                ((List.finRange (2 ^ t.val)).flatMap fun p =>
                  let u : SparseNode N := (i, j, ⟨t, p⟩)
                  if ht : t.val + 1 < sparseBits N then
                    [ [(sparseActVar u, false), (sparseDirVar u, true),
                        (sparseActVar (sparseChild i j t ht p false), true)],
                      [(sparseActVar u, false), (sparseDirVar u, false),
                        (sparseActVar (sparseChild i j t ht p true), true)] ]
                  else
                    let k0 := p.val
                    let k1 := p.val + 2 ^ t.val
                    let c0 : Clause (SparseSoDVar N) :=
                      if hk0 : k0 < N then
                        [(sparseActVar u, false), (sparseDirVar u, true),
                          (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k0, hk0⟩), true)]
                      else [(sparseActVar u, false), (sparseDirVar u, true)]
                    let c1 : Clause (SparseSoDVar N) :=
                      if hk1 : k1 < N then
                        [(sparseActVar u, false), (sparseDirVar u, false),
                          (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k1, hk1⟩), true)]
                      else [(sparseActVar u, false), (sparseDirVar u, false)]
                    [c0, c1]).length = 2 * 2 ^ t.val := by
              intro t
              rw [List.length_flatMap]
              have hlen2 : ∀ p : Fin (2 ^ t.val),
                  (let u : SparseNode N := (i, j, ⟨t, p⟩)
                    if ht : t.val + 1 < sparseBits N then
                      [ [(sparseActVar u, false), (sparseDirVar u, true),
                          (sparseActVar (sparseChild i j t ht p false), true)],
                        [(sparseActVar u, false), (sparseDirVar u, false),
                          (sparseActVar (sparseChild i j t ht p true), true)] ]
                    else
                      let k0 := p.val
                      let k1 := p.val + 2 ^ t.val
                      let c0 : Clause (SparseSoDVar N) :=
                        if hk0 : k0 < N then
                          [(sparseActVar u, false), (sparseDirVar u, true),
                            (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k0, hk0⟩), true)]
                        else [(sparseActVar u, false), (sparseDirVar u, true)]
                      let c1 : Clause (SparseSoDVar N) :=
                        if hk1 : k1 < N then
                          [(sparseActVar u, false), (sparseDirVar u, false),
                            (sparseActVar (sparseMacro ⟨i.val + 1, hi⟩ ⟨k1, hk1⟩), true)]
                        else [(sparseActVar u, false), (sparseDirVar u, false)]
                      [c0, c1]).length = 2 := by
                intro p
                split_ifs <;> rfl
              simp_rw [hlen2]
              simp [Nat.mul_comm]
            simp_rw [hmap]
            rw [← Fin.sum_univ_def, Finset.mul_sum]
          have := hsum (sparseBits N)
          omega
        · rw [List.length_finRange]
          exact le_of_eq (by ring)
      · simp
    · rw [List.length_finRange]
      exact le_of_eq (by ring)
  dsimp only at hsteps
  omega

/-! ## Width-3 linear-size Resolution refutation of `sparseSoDCNF N` -/

private theorem sparseNode_eq {N : ℕ} {i j : Fin N} {t₁ t₂ : Fin (sparseBits N)}
    {p₁ : Fin (2 ^ t₁.val)} {p₂ : Fin (2 ^ t₂.val)}
    (ht : t₁ = t₂) (hp : p₁.val = p₂.val) :
    ((i, j, ⟨t₁, p₁⟩) : SparseNode N) = (i, j, ⟨t₂, p₂⟩) := by
  subst ht
  congr 2
  exact congrArg (Sigma.mk t₁) (Fin.ext hp)

private theorem width_le_length {V : Type*} [DecidableEq V] (c : Clause V) :
    c.width ≤ c.length :=
  List.toFinset_card_le c

private theorem resolvent_dir_step {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) :
    Clause.resolvent [(u, false), (v, true)] [(u, false), (v, false)] v =
      [(u, false), (u, false)] := by
  simp [Clause.resolvent, huv]

private theorem resolvent_with_neg_copies {V : Type*} [DecidableEq V]
    (a b w : V) (dirBit : Bool) (haw : a ≠ w) (hbw : b ≠ w) (cNeg : Clause V)
    (honly : ∀ l ∈ cNeg, l = (w, false)) :
    Clause.resolvent [(a, false), (b, dirBit), (w, true)] cNeg w =
      [(a, false), (b, dirBit)] := by
  have herase : cNeg.filter (· ≠ (w, false)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    simp [honly l hl]
  rw [Clause.resolvent, herase]
  simp [haw, hbw]

private theorem derive_sparse_unit {N : ℕ} [NeZero N] (u : SparseNode N)
    {ls : List (Clause (SparseSoDVar N))}
    (hls : (sparseSoDCNF N).IsProof ls)
    (hw : ∀ c ∈ ls, c.width ≤ 3)
    (h0 : ∃ c ∈ ls, c = [(sparseActVar u, false), (sparseDirVar u, true)])
    (h1 : ∃ c ∈ ls, c = [(sparseActVar u, false), (sparseDirVar u, false)]) :
    ∃ ls', (sparseSoDCNF N).IsProof ls' ∧
      (∀ c ∈ ls, c ∈ ls') ∧
      (∀ c ∈ ls', c.width ≤ 3) ∧
      ∃ c ∈ ls', (sparseActVar u, false) ∈ c ∧ ∀ l ∈ c, l = (sparseActVar u, false) := by
  rcases h0 with ⟨c0, hc0, rfl⟩
  rcases h1 with ⟨c1, hc1, rfl⟩
  have hne : sparseActVar u ≠ sparseDirVar u := by simp [sparseActVar, sparseDirVar]
  let cRes : Clause (SparseSoDVar N) :=
    Clause.resolvent [(sparseActVar u, false), (sparseDirVar u, true)]
      [(sparseActVar u, false), (sparseDirVar u, false)] (sparseDirVar u)
  have hres_eq : cRes = [(sparseActVar u, false), (sparseActVar u, false)] :=
    resolvent_dir_step _ _ hne
  refine ⟨cRes :: ls, hls.resolvent (sparseDirVar u) hc0 hc1 (by simp) (by simp),
    fun c hc => List.mem_cons_of_mem _ hc, ?_, cRes, List.mem_cons_self, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [hres_eq]
      exact le_trans (width_le_length _) (by simp)
    · exact hw c hc
  · rw [hres_eq]; simp
  · intro l hl
    rw [hres_eq] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl

/-- Constant-width (width-3) Resolution refutation of `sparseSoDCNF N` (`main.tex:956`). -/
public theorem sparseSoDCNF_refutableInWidth_three (N : ℕ) [NeZero N] :
    (sparseSoDCNF N).RefutableInWidth 3 := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let z : Fin N := ⟨0, hn⟩
  let last : Fin N := ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩
  let HasNeg (ls : List (Clause (SparseSoDVar N))) (u : SparseNode N) : Prop :=
    ∃ c ∈ ls, (sparseActVar u, false) ∈ c ∧ ∀ l ∈ c, l = (sparseActVar u, false)
  -- Step helper: derive `HasNeg` for a single node `u` given `HasNeg` for its children.
  have hnode_step : ∀ (i j : Fin N) (hi : i.val + 1 < N) (t : Fin (sparseBits N))
      (p : Fin (2 ^ t.val)) (ls : List (Clause (SparseSoDVar N))),
      (sparseSoDCNF N).IsProof ls → (∀ c ∈ ls, c.width ≤ 3) →
      (∀ ht : t.val + 1 < sparseBits N,
        HasNeg ls (sparseChild i j t ht p false) ∧ HasNeg ls (sparseChild i j t ht p true)) →
      (¬ t.val + 1 < sparseBits N →
        (∀ hk0 : p.val < N, HasNeg ls (sparseMacro ⟨i.val + 1, hi⟩ ⟨p.val, hk0⟩)) ∧
        (∀ hk1 : p.val + 2 ^ t.val < N,
          HasNeg ls (sparseMacro ⟨i.val + 1, hi⟩ ⟨p.val + 2 ^ t.val, hk1⟩))) →
      ∃ ls', (sparseSoDCNF N).IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
        (∀ c ∈ ls', c.width ≤ 3) ∧ HasNeg ls' (i, j, ⟨t, p⟩) := by
    intro i j hi t p ls hls hw hint hleaf
    let u : SparseNode N := (i, j, ⟨t, p⟩)
    let i1 : Fin N := ⟨i.val + 1, hi⟩
    -- Helper: derive `[(act u, false), (dir u, dirBit)]` from an axiom + optional child `HasNeg`
    have hbranch : ∀ (dirBit : Bool) (ls0 : List (Clause (SparseSoDVar N))),
        (sparseSoDCNF N).IsProof ls0 → (∀ c ∈ ls0, c.width ≤ 3) →
        (∀ c ∈ ls, c ∈ ls0) →
        (if ht : t.val + 1 < sparseBits N then
          [(sparseActVar u, false), (sparseDirVar u, dirBit),
            (sparseActVar (sparseChild i j t ht p (!dirBit)), true)] ∈ sparseSoDCNF N
         else
          let kVal := p.val + if (!dirBit) then 2 ^ t.val else 0
          (if hk : kVal < N then
            [(sparseActVar u, false), (sparseDirVar u, dirBit),
              (sparseActVar (sparseMacro i1 ⟨kVal, hk⟩), true)]
           else [(sparseActVar u, false), (sparseDirVar u, dirBit)]) ∈ sparseSoDCNF N) →
        ∃ ls1, (sparseSoDCNF N).IsProof ls1 ∧ (∀ c ∈ ls0, c ∈ ls1) ∧
          (∀ c ∈ ls1, c.width ≤ 3) ∧
          [(sparseActVar u, false), (sparseDirVar u, dirBit)] ∈ ls1 := by
      intro dirBit ls0 hls0 hw0 hsub hax
      by_cases ht : t.val + 1 < sparseBits N
      · simp only [ht, ↓reduceDIte] at hax
        let ch := sparseChild i j t ht p (!dirBit)
        have hch_neg : HasNeg ls0 ch := by
          have hpair := hint ht
          cases dirBit
          · rcases hpair.2 with ⟨c, hc, hm, ho⟩
            exact ⟨c, hsub c hc, hm, ho⟩
          · rcases hpair.1 with ⟨c, hc, hm, ho⟩
            exact ⟨c, hsub c hc, hm, ho⟩
        rcases hch_neg with ⟨cNeg, hcNeg_mem, hcNeg_in, hcNeg_only⟩
        have hne_act : sparseActVar u ≠ sparseActVar ch := by
          intro heq
          have h1 := congrArg (fun v => v.2.2.2.1.val) heq
          dsimp [sparseActVar, u, ch, sparseChild] at h1
          omega
        have hne_dir : sparseDirVar u ≠ sparseActVar ch := by
          simp [sparseDirVar, sparseActVar]
        let cAx : Clause (SparseSoDVar N) :=
          [(sparseActVar u, false), (sparseDirVar u, dirBit), (sparseActVar ch, true)]
        let ls1 := cAx :: ls0
        have hls1 : (sparseSoDCNF N).IsProof ls1 := hls0.mem hax
        let cRes := Clause.resolvent cAx cNeg (sparseActVar ch)
        have hres : cRes = [(sparseActVar u, false), (sparseDirVar u, dirBit)] :=
          resolvent_with_neg_copies _ _ _ dirBit hne_act hne_dir cNeg hcNeg_only
        refine ⟨cRes :: ls1,
          hls1.resolvent (sparseActVar ch) List.mem_cons_self (List.mem_cons_of_mem _ hcNeg_mem)
            (by simp [cAx]) hcNeg_in,
          fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · rw [hres]; exact le_trans (width_le_length _) (by simp)
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact le_trans (width_le_length _) (by simp [cAx])
            · exact hw0 c hc
        · rw [← hres]; exact List.mem_cons_self
      · simp only [ht, ↓reduceDIte] at hax
        let kVal := p.val + if (!dirBit) then 2 ^ t.val else 0
        change (if hk : kVal < N then
          [(sparseActVar u, false), (sparseDirVar u, dirBit),
            (sparseActVar (sparseMacro i1 ⟨kVal, hk⟩), true)]
          else [(sparseActVar u, false), (sparseDirVar u, dirBit)]) ∈ sparseSoDCNF N at hax
        by_cases hk : kVal < N
        · simp only [hk, ↓reduceDIte] at hax
          let ch := sparseMacro i1 ⟨kVal, hk⟩
          have hch_neg : HasNeg ls0 ch := by
            have hpair := hleaf ht
            cases dirBit
            · rcases hpair.2 hk with ⟨c, hc, hm, ho⟩
              exact ⟨c, hsub c hc, hm, ho⟩
            · rcases hpair.1 (by simpa [kVal] using hk) with ⟨c, hc, hm, ho⟩
              exact ⟨c, hsub c hc, hm, ho⟩
          rcases hch_neg with ⟨cNeg, hcNeg_mem, hcNeg_in, hcNeg_only⟩
          have hne_act : sparseActVar u ≠ sparseActVar ch := by
            intro heq
            have h1 := congrArg (fun v => v.2.1.val) heq
            dsimp [sparseActVar, u, ch, sparseMacro, i1] at h1
            omega
          have hne_dir : sparseDirVar u ≠ sparseActVar ch := by
            simp [sparseDirVar, sparseActVar]
          let cAx : Clause (SparseSoDVar N) :=
            [(sparseActVar u, false), (sparseDirVar u, dirBit), (sparseActVar ch, true)]
          let ls1 := cAx :: ls0
          have hls1 : (sparseSoDCNF N).IsProof ls1 := hls0.mem hax
          let cRes := Clause.resolvent cAx cNeg (sparseActVar ch)
          have hres : cRes = [(sparseActVar u, false), (sparseDirVar u, dirBit)] :=
            resolvent_with_neg_copies _ _ _ dirBit hne_act hne_dir cNeg hcNeg_only
          refine ⟨cRes :: ls1,
            hls1.resolvent (sparseActVar ch) List.mem_cons_self (List.mem_cons_of_mem _ hcNeg_mem)
              (by simp [cAx]) hcNeg_in,
            fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · rw [hres]; exact le_trans (width_le_length _) (by simp)
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact le_trans (width_le_length _) (by simp [cAx])
              · exact hw0 c hc
          · rw [← hres]; exact List.mem_cons_self
        · simp only [hk, ↓reduceDIte] at hax
          let cAx : Clause (SparseSoDVar N) := [(sparseActVar u, false), (sparseDirVar u, dirBit)]
          refine ⟨cAx :: ls0, hls0.mem hax, fun c hc => List.mem_cons_of_mem _ hc, ?_,
            List.mem_cons_self⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact le_trans (width_le_length _) (by simp [cAx])
          · exact hw0 c hc
    have hax_mem : ∀ dirBit : Bool,
        if ht : t.val + 1 < sparseBits N then
          [(sparseActVar u, false), (sparseDirVar u, dirBit),
            (sparseActVar (sparseChild i j t ht p (!dirBit)), true)] ∈ sparseSoDCNF N
        else
          let kVal := p.val + if (!dirBit) then 2 ^ t.val else 0
          (if hk : kVal < N then
            [(sparseActVar u, false), (sparseDirVar u, dirBit),
              (sparseActVar (sparseMacro i1 ⟨kVal, hk⟩), true)]
           else [(sparseActVar u, false), (sparseDirVar u, dirBit)]) ∈ sparseSoDCNF N := by
      intro dirBit
      by_cases ht : t.val + 1 < sparseBits N
      · simp only [ht, ↓reduceDIte]
        unfold sparseSoDCNF
        refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, ?_⟩
        simp only [hi, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨j, t, p, ?_⟩
        simp only [ht, ↓reduceDIte]
        cases dirBit <;> simp [u]
      · simp only [ht, ↓reduceDIte]
        unfold sparseSoDCNF
        refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, ?_⟩
        simp only [hi, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨j, t, p, ?_⟩
        simp only [ht, ↓reduceDIte]
        cases dirBit <;> simp [u, i1]
    obtain ⟨ls1, hls1, hsub1, hw1, hdirT⟩ := hbranch true ls hls hw (fun _ h => h) (hax_mem true)
    obtain ⟨ls2, hls2, hsub2, hw2, hdirF⟩ :=
      hbranch false ls1 hls1 hw1 hsub1 (hax_mem false)
    obtain ⟨ls3, hls3, hsub3, hw3, hneg⟩ :=
      derive_sparse_unit u hls2 hw2 ⟨_, hsub2 _ hdirT, rfl⟩ ⟨_, hdirF, rfl⟩
    exact ⟨ls3, hls3, fun c hc => hsub3 c (hsub2 c (hsub1 c hc)), hw3, hneg⟩
  -- For a fixed row `i` with `i + 1 < N` and column `j`, derive `HasNeg (sparseMacro i j)` given
  -- `∀ k, HasNeg (sparseMacro (i + 1) k)` by downward induction on `t`.
  have htree_step : ∀ (i j : Fin N) (hi : i.val + 1 < N) (ls : List (Clause (SparseSoDVar N))),
      (sparseSoDCNF N).IsProof ls → (∀ c ∈ ls, c.width ≤ 3) →
      (∀ k : Fin N, HasNeg ls (sparseMacro ⟨i.val + 1, hi⟩ k)) →
      ∃ ls', (sparseSoDCNF N).IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
        (∀ c ∈ ls', c.width ≤ 3) ∧ HasNeg ls' (sparseMacro i j) := by
    intro i j hi ls hls hw hnext
    have hb := sparseBits_pos N
    suffices ∀ (rem : ℕ), rem < sparseBits N →
        ∃ ls', (sparseSoDCNF N).IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
          (∀ c ∈ ls', c.width ≤ 3) ∧
          ∀ p : Fin (2 ^ (sparseBits N - 1 - rem)),
            HasNeg ls' (i, j, ⟨⟨sparseBits N - 1 - rem, by omega⟩, p⟩) by
      obtain ⟨ls', hls', hsub', hw', hall⟩ := this (sparseBits N - 1) (by omega)
      have ht0 : sparseBits N - 1 - (sparseBits N - 1) = 0 := by omega
      refine ⟨ls', hls', hsub', hw', ?_⟩
      have h0 := hall ⟨0, by simp⟩
      have heq : ((i, j, ⟨⟨sparseBits N - 1 - (sparseBits N - 1), by omega⟩,
          ⟨0, by simp⟩⟩) : SparseNode N) = sparseMacro i j :=
        sparseNode_eq (Fin.ext ht0) rfl
      rwa [heq] at h0
    intro rem
    induction rem with
    | zero =>
      intro hrem
      let t : Fin (sparseBits N) := ⟨sparseBits N - 1, by omega⟩
      have hnt : ¬ t.val + 1 < sparseBits N := by dsimp [t]; omega
      suffices ∀ (ps : List (Fin (2 ^ t.val))),
          ∃ ls', (sparseSoDCNF N).IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧
            (∀ c ∈ ls', c.width ≤ 3) ∧ ∀ p ∈ ps, HasNeg ls' (i, j, ⟨t, p⟩) by
        obtain ⟨ls', hls', hsub', hw', hall⟩ := this (List.finRange (2 ^ t.val))
        exact ⟨ls', hls', hsub', hw', fun p => hall p (List.mem_finRange p)⟩
      intro ps
      induction ps with
      | nil => exact ⟨ls, hls, fun _ h => h, hw, by simp⟩
      | cons p ps ihp =>
        obtain ⟨ls1, hls1, hsub1, hw1, hall1⟩ := ihp
        obtain ⟨ls2, hls2, hsub2, hw2, hp2⟩ := hnode_step i j hi t p ls1 hls1 hw1
          (fun ht => (hnt ht).elim)
          (fun _ =>
            ⟨fun hk0 => by
                rcases hnext ⟨p.val, hk0⟩ with ⟨c, hc, h1, h2⟩
                exact ⟨c, hsub1 c hc, h1, h2⟩,
             fun hk1 => by
                rcases hnext ⟨p.val + 2 ^ t.val, hk1⟩ with ⟨c, hc, h1, h2⟩
                exact ⟨c, hsub1 c hc, h1, h2⟩⟩)
        refine ⟨ls2, hls2, fun c hc => hsub2 c (hsub1 c hc), hw2, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp2
        · rcases hall1 q hq with ⟨c, hc, h1, h2⟩
          exact ⟨c, hsub2 c hc, h1, h2⟩
    | succ rem ih =>
      intro hrem
      obtain ⟨ls1, hls1, hsub1, hw1, hall1⟩ := ih (by omega)
      let t : Fin (sparseBits N) := ⟨sparseBits N - 1 - (rem + 1), by omega⟩
      have ht_lt : t.val + 1 < sparseBits N := by dsimp [t]; omega
      have ht_eq : t.val + 1 = sparseBits N - 1 - rem := by dsimp [t]; omega
      suffices ∀ (ps : List (Fin (2 ^ t.val))),
          ∃ ls', (sparseSoDCNF N).IsProof ls' ∧ (∀ c ∈ ls1, c ∈ ls') ∧
            (∀ c ∈ ls', c.width ≤ 3) ∧ ∀ p ∈ ps, HasNeg ls' (i, j, ⟨t, p⟩) by
        obtain ⟨ls2, hls2, hsub2, hw2, hall2⟩ := this (List.finRange (2 ^ t.val))
        exact ⟨ls2, hls2, fun c hc => hsub2 c (hsub1 c hc), hw2,
          fun p => hall2 p (List.mem_finRange p)⟩
      intro ps
      induction ps with
      | nil => exact ⟨ls1, hls1, fun _ h => h, hw1, by simp⟩
      | cons p ps ihp =>
        obtain ⟨ls2, hls2, hsub2, hw2, hall2⟩ := ihp
        have hch_ok : ∀ (ht' : t.val + 1 < sparseBits N),
            HasNeg ls2 (sparseChild i j t ht' p false) ∧
            HasNeg ls2 (sparseChild i j t ht' p true) := by
          intro ht'
          constructor
          · have hp0 : p.val < 2 ^ (sparseBits N - 1 - rem) := by
              have := p.isLt; rw [← ht_eq, pow_succ]; omega
            have hq := hall1 ⟨p.val, hp0⟩
            have heq : ((i, j, ⟨⟨sparseBits N - 1 - rem, by omega⟩,
                ⟨p.val, hp0⟩⟩) : SparseNode N) =
                sparseChild i j t ht' p false :=
              sparseNode_eq (Fin.ext ht_eq.symm) (by simp)
            rw [heq] at hq
            rcases hq with ⟨c, hc, h1, h2⟩
            exact ⟨c, hsub2 c hc, h1, h2⟩
          · have hp1 : p.val + 2 ^ t.val < 2 ^ (sparseBits N - 1 - rem) := by
              have := p.isLt; rw [← ht_eq, pow_succ]; omega
            have hq := hall1 ⟨p.val + 2 ^ t.val, hp1⟩
            have heq : ((i, j, ⟨⟨sparseBits N - 1 - rem, by omega⟩,
                ⟨p.val + 2 ^ t.val, hp1⟩⟩) : SparseNode N) =
                sparseChild i j t ht' p true :=
              sparseNode_eq (Fin.ext ht_eq.symm) (by simp)
            rw [heq] at hq
            rcases hq with ⟨c, hc, h1, h2⟩
            exact ⟨c, hsub2 c hc, h1, h2⟩
        obtain ⟨ls3, hls3, hsub3, hw3, hp3⟩ := hnode_step i j hi t p ls2 hls2 hw2
          hch_ok (fun hnot => (hnot ht_lt).elim)
        refine ⟨ls3, hls3, fun c hc => hsub3 c (hsub2 c hc), hw3, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp3
        · rcases hall2 q hq with ⟨c, hc, h1, h2⟩
          exact ⟨c, hsub3 c hc, h1, h2⟩
  -- Row-by-row downward induction from row `N - 1` down to row `0`.
  have hrows : ∀ (d : ℕ), d < N →
      ∃ ls, (sparseSoDCNF N).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 3) ∧
        ∀ j : Fin N, HasNeg ls (sparseMacro ⟨N - 1 - d, by omega⟩ j) := by
    intro d
    induction d with
    | zero =>
      intro _
      let ls0 : List (Clause (SparseSoDVar N)) :=
        (List.finRange N).map fun j => [(sparseActVar (sparseMacro last j), false)]
      have hls0 : (sparseSoDCNF N).IsProof ls0 := by
        suffices ∀ (js : List (Fin N)),
            (sparseSoDCNF N).IsProof
              (js.map fun j => [(sparseActVar (sparseMacro last j), false)]) from
          this (List.finRange N)
        intro js
        induction js with
        | nil => exact CNF.IsProof.nil
        | cons j tl ih =>
          refine ih.mem ?_
          unfold sparseSoDCNF
          refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
          exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      refine ⟨ls0, hls0, ?_, ?_⟩
      · intro c hc
        simp only [ls0, List.mem_map] at hc
        rcases hc with ⟨j, _, rfl⟩
        exact le_trans (width_le_length _) (by simp)
      · intro j
        have hlast : (⟨N - 1 - 0, by omega⟩ : Fin N) = last := Fin.ext (by simp [last])
        rw [hlast]
        refine ⟨[(sparseActVar (sparseMacro last j), false)],
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, by simp, by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨ls1, hls1, hw1, hall1⟩ := ih (by omega)
      let i : Fin N := ⟨N - 1 - (d + 1), by omega⟩
      have hi : i.val + 1 < N := by dsimp [i]; omega
      have hnext : ∀ k : Fin N, HasNeg ls1 (sparseMacro ⟨i.val + 1, hi⟩ k) := by
        intro k
        have heq : (⟨i.val + 1, hi⟩ : Fin N) = ⟨N - 1 - d, by omega⟩ :=
          Fin.ext (by dsimp [i]; omega)
        rw [heq]
        exact hall1 k
      suffices ∀ (js : List (Fin N)),
          ∃ ls', (sparseSoDCNF N).IsProof ls' ∧ (∀ c ∈ ls1, c ∈ ls') ∧
            (∀ c ∈ ls', c.width ≤ 3) ∧ ∀ j ∈ js, HasNeg ls' (sparseMacro i j) by
        obtain ⟨ls2, hls2, _, hw2, hall2⟩ := this (List.finRange N)
        exact ⟨ls2, hls2, hw2, fun j => hall2 j (List.mem_finRange j)⟩
      intro js
      induction js with
      | nil => exact ⟨ls1, hls1, fun _ h => h, hw1, by simp⟩
      | cons j tl ihj =>
        obtain ⟨ls2, hls2, hsub2, hw2, hall2⟩ := ihj
        obtain ⟨ls3, hls3, hsub3, hw3, hj3⟩ := htree_step i j hi ls2 hls2 hw2
          (fun k => by rcases hnext k with ⟨c, hc, h1, h2⟩; exact ⟨c, hsub2 c hc, h1, h2⟩)
        refine ⟨ls3, hls3, fun c hc => hsub3 c (hsub2 c hc), hw3, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hj3
        · rcases hall2 q hq with ⟨c, hc, h1, h2⟩
          exact ⟨c, hsub3 c hc, h1, h2⟩
  -- Finish by resolving the source unit clause `[(act (0,0), true)]` with `HasNeg (0,0)`.
  obtain ⟨ls, hls, hw, hall⟩ := hrows (N - 1) (by omega)
  have h0_eq : (⟨N - 1 - (N - 1), by omega⟩ : Fin N) = z := Fin.ext (by simp [z])
  have hneg0 := hall z
  rw [h0_eq] at hneg0
  rcases hneg0 with ⟨cNeg, hcNeg_mem, hcNeg_in, hcNeg_only⟩
  let cSrc : Clause (SparseSoDVar N) := [(sparseActVar (sparseMacro z z), true)]
  have hSrc_mem : cSrc ∈ sparseSoDCNF N := by
    unfold sparseSoDCNF
    exact List.mem_cons_self
  let ls1 := cSrc :: ls
  have hls1 : (sparseSoDCNF N).IsProof ls1 := hls.mem hSrc_mem
  have hres_nil : Clause.resolvent cSrc cNeg (sparseActVar (sparseMacro z z)) = [] := by
    have herase : cNeg.filter (· ≠ (sparseActVar (sparseMacro z z), false)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl
      simp [hcNeg_only l hl]
    rw [Clause.resolvent, herase]
    simp [cSrc]
  refine ⟨[] :: ls1, ?_, List.mem_cons_self, ?_⟩
  · rw [← hres_nil]
    exact hls1.resolvent (sparseActVar (sparseMacro z z)) List.mem_cons_self
      (List.mem_cons_of_mem _ hcNeg_mem) (by simp [cSrc]) hcNeg_in
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact le_trans (width_le_length _) (by simp [cSrc])
      · exact hw c hc

end

end Papers.arxiv_2205_02168
