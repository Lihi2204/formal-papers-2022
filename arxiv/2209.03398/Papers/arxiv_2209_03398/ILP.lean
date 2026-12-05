module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03398.ProofBounds
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Integer Linear Programming Formulation of the Minimum DAG Size Problem

This module formalizes Section 3.2 and Figure 3 (`main.tex:1034-1135`) of Flatt et al.,
*Small Proofs from Congruence Closure* (`arXiv:2209.03398`).

We formalize both:
1. The **literal** Figure 3 ILP (`LiteralILPSolution`) and path-length bound
   `ℓ = |C|^{|C| + 1} |E|` (`literalBigM`), proving unconditionally that `LiteralILPSolution` has
   no feasible solutions on any finite c-graph (`literalILP_isEmpty`, because
   `C[i, j] = ∑_k P[i, k, j]` lacks the `C[j, j] = 1` base case and forces a strictly decreasing
   sequence in `D[·, j]`), and exhibiting concrete valid c-graphs where `literalBigM` is strictly
   smaller than the unique valid proof's tree size (`|C| = 0` and `|C| = 1`).
2. The **repaired** ILP (`RepairedILPSolution`), correcting the four concrete discrepancies in
   Figure 3 (`P[i, k, j] ≤ V[i, k]`, base case `C[i, i] = 1` and `D[i, i] = 0`, congruence
   connectivity `M[i, j, l, r] ≤ C[l, r]` with strict cycle-breaking `D[i, j] ≥ D[l, r] + 1`,
   and valid big-M constant `2 * 2 ^ |C| * (|E \ C| + 1)`), and proving exact soundness,
   completeness, and optimality equivalence with the Minimum DAG Size Problem (Definition 6).

## Main definitions

* `Papers.arxiv_2209_03398.literalBigM`: literal bound `|C|^{|C| + 1} |E|` (`main.tex:1074`).
* `Papers.arxiv_2209_03398.LiteralILPSolution`: literal Figure 3 ILP constraints.
* `Papers.arxiv_2209_03398.repairedBigM`: valid big-M constant `2 * 2 ^ |C| * (|E \ C| + 1)`.
* `Papers.arxiv_2209_03398.RepairedILPSolution`: repaired Figure 3 ILP constraints.

## Main results

* `Papers.arxiv_2209_03398.literalILP_isEmpty`: the literal Figure 3 ILP is infeasible on
  every finite c-graph.
* `Papers.arxiv_2209_03398.literalBigM_lt_minTreeSize_zero_cong` and
  `Papers.arxiv_2209_03398.literalBigM_lt_minTreeSize_one_cong`: concrete counterexamples to
  the literal bound `|C|^{|C| + 1} |E|` at `|C| = 0` and `|C| = 1`.
* `Papers.arxiv_2209_03398.RepairedILPSolution.exists_subCGraph_le`: soundness of the repaired
  ILP (`2 * G'.dagSize ≤ sol.objective`).
* `Papers.arxiv_2209_03398.exists_repairedILP_of_subCGraph`: completeness of the repaired ILP
  (`sol.objective ≤ 2 * G'.dagSize`).
* `Papers.arxiv_2209_03398.repairedILP_minObjective_eq`: exact optimality equivalence with the
  Minimum DAG Size Problem (Definition 6).
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

/-! ### Literal Figure 3 ILP and Disproofs -/

/-- Literal big-M path-length bound `ℓ = |C|^{|C| + 1} |E|` stated in the caption of Figure 3
(`main.tex:1074`). -/
def literalBigM {V : Type u} {E : Type v} (G : CGraph V E) : ℕ :=
  G.congEdges.card ^ (G.congEdges.card + 1) * G.edges.card

/-- Literal integer linear program from Figure 3 (`main.tex:1036-1078`). Boolean variables are
modeled as `{0, 1}`-valued natural numbers and `D` as integer-valued. -/
structure LiteralILPSolution {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
    (G : CGraph V E) (s t : V) where
  /-- Selected non-congruence edges `S[i, j] ∈ {0, 1}`. -/
  S : V → V → ℕ
  /-- Selected congruence edges `M[i, j, l, r] ∈ {0, 1}`. -/
  M : V → V → V → V → ℕ
  /-- Edge validity indicator `V[i, j] ∈ {0, 1}`. -/
  Vvar : V → V → ℕ
  /-- Next-hop path indicator `P[i, k, j] ∈ {0, 1}`. -/
  P : V → V → V → ℕ
  /-- E-connectivity indicator `C[i, j] ∈ {0, 1}`. -/
  Cvar : V → V → ℕ
  /-- Integer distance variable `D[i, j] ∈ ℤ`. -/
  D : V → V → ℤ
  /-- `S` is boolean. -/
  S_bool : ∀ i j, S i j ≤ 1
  /-- `M` is boolean. -/
  M_bool : ∀ i j l r, M i j l r ≤ 1
  /-- `V` is boolean. -/
  V_bool : ∀ i j, Vvar i j ≤ 1
  /-- `P` is boolean. -/
  P_bool : ∀ i k j, P i k j ≤ 1
  /-- `C` is boolean. -/
  C_bool : ∀ i j, Cvar i j ≤ 1
  /-- `S[i, j] ≤ ((i, j) ∈ E \ C)`. -/
  S_edge : ∀ i j, S i j = 1 → ∃ e ∈ G.nonCongEdges, G.Links e i j
  /-- `S[i, j] = S[j, i]`. -/
  S_symm : ∀ i j, S i j = S j i
  /-- `M[i, j, l, r] ≤ ((i, j) ∈ E ∧ j(i, j) = (l = r))`. -/
  M_edge : ∀ i j l r, M i j l r = 1 →
    ∃ e ∈ G.edges, G.Links e i j ∧ (G.just e = .cong l r ∨ G.just e = .cong r l)
  /-- `M[i, j, l, r] = M[j, i, r, l]`. -/
  M_symm : ∀ i j l r, M i j l r = M j i r l
  /-- `P[i, i, j] = 0`. -/
  P_diag : ∀ i j, P i i j = 0
  /-- Literal Figure 3 constraint `P[i, k, j] ≤ V[i, j]` (`main.tex:1046`). -/
  P_le_V : ∀ i k j, P i k j ≤ Vvar i j
  /-- `C[i, j] = ∑_k P[i, k, j]`. -/
  C_eq_sum : ∀ i j, Cvar i j = ∑ k : V, P i k j
  /-- `P[i, k, j] ≤ C[k, j]`. -/
  P_le_C : ∀ i k j, P i k j ≤ Cvar k j
  /-- `V[i, j] ≤ S[i, j] + ∑_{l, r} M[i, j, l, r]`. -/
  V_le : ∀ i j, Vvar i j ≤ S i j + ∑ l : V, ∑ r : V, M i j l r
  /-- `0 ≤ D[i, j]`. -/
  D_nonneg : ∀ i j, 0 ≤ D i j
  /-- `D[i, j] ≤ ℓ`. -/
  D_le_ell : ∀ i j, D i j ≤ (literalBigM G : ℤ)
  /-- `D[i, j] ≥ 1` whenever `i ≠ j`. -/
  D_pos_of_ne : ∀ i j, i ≠ j → 1 ≤ D i j
  /-- `(1 - P[i, k, j]) ℓ + (D[i, j] - D[k, j]) ≥ D[i, k]`. -/
  no_cycle_path : ∀ i k j,
    (1 - (P i k j : ℤ)) * (literalBigM G : ℤ) + (D i j - D k j) ≥ D i k
  /-- `(1 - M[i, j, l, r]) ℓ + D[i, j] ≥ D[l, r]`. -/
  no_cycle_cong : ∀ i j l r,
    (1 - (M i j l r : ℤ)) * (literalBigM G : ℤ) + D i j ≥ D l r
  /-- Goal constraint `C[v_s, v_t] = 1`. -/
  goal : Cvar s t = 1

/-- **Disproof of the literal Figure 3 ILP (`main.tex:1036-1078`)**: for every finite c-graph `G`
and every vertex pair `s, t`, `LiteralILPSolution G s t` is empty. Because
`C[i, j] = ∑_k P[i, k, j]` lacks the base case `C[j, j] = 1` while `P[i, i, j] = 0`,
`D[i, k] ≥ 1 (i ≠ k)`, and `D[i, j] - D[k, j] ≥ D[i, k]` force a strictly decreasing sequence in
`D[·, j] ≥ 0`, every feasible assignment has `C[i, j] = 0` identically, contradicting
`C[s, t] = 1`. -/
theorem literalILP_isEmpty {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
    (G : CGraph V E) (s t : V) : IsEmpty (LiteralILPSolution G s t) := by
  refine ⟨fun sol ↦ ?_⟩
  -- Prove by strong induction on `n = (sol.D x t).toNat` that `sol.Cvar x t = 0` for all `x`.
  have hzero : ∀ n (x : V), (sol.D x t).toNat ≤ n → sol.Cvar x t ≠ 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx hC
      have hsum : ∑ k : V, sol.P x k t = 1 := (sol.C_eq_sum x t).symm.trans hC
      have hex : ∃ k : V, sol.P x k t ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ k : V, sol.P x k t = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
        omega
      obtain ⟨k, hk⟩ := hex
      have hP1 : sol.P x k t = 1 := by have := sol.P_bool x k t; omega
      have hkx : x ≠ k := fun h ↦ by subst h; have := sol.P_diag x t; omega
      have hDxk : 1 ≤ sol.D x k := sol.D_pos_of_ne x k hkx
      have hnc := sol.no_cycle_path x k t
      rw [hP1] at hnc
      simp only [Nat.cast_one, sub_self, zero_mul, zero_add] at hnc
      have hDxt0 : sol.D x t = 0 := by
        have := sol.D_nonneg x t
        omega
      have hDkt : 0 ≤ sol.D k t := sol.D_nonneg k t
      linarith
    | succ n ih =>
      intro x hx hC
      have hsum : ∑ k : V, sol.P x k t = 1 := (sol.C_eq_sum x t).symm.trans hC
      have hex : ∃ k : V, sol.P x k t ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ k : V, sol.P x k t = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
        omega
      obtain ⟨k, hk⟩ := hex
      have hP1 : sol.P x k t = 1 := by have := sol.P_bool x k t; omega
      have hkx : x ≠ k := fun h ↦ by subst h; have := sol.P_diag x t; omega
      have hDxk : 1 ≤ sol.D x k := sol.D_pos_of_ne x k hkx
      have hnc := sol.no_cycle_path x k t
      rw [hP1] at hnc
      simp only [Nat.cast_one, sub_self, zero_mul, zero_add] at hnc
      have hCk1 : sol.Cvar k t = 1 := by
        have h1 := sol.P_le_C x k t
        have h2 := sol.C_bool k t
        omega
      have hDkt_nn : 0 ≤ sol.D k t := sol.D_nonneg k t
      have hDxt_nn : 0 ≤ sol.D x t := sol.D_nonneg x t
      have hlt : (sol.D k t).toNat ≤ n := by omega
      exact ih k hlt hCk1
  exact hzero (sol.D s t).toNat s le_rfl sol.goal

/-- Concrete valid c-graph with `|C| = 0` and `|E| = 1` (single direct equality `0 = 1`) showing
that the literal Figure 3 bound `ℓ = |C|^{|C| + 1} |E| = 0` is strictly smaller than the unique
valid proof tree size `1` (`main.tex:1074`). -/
theorem literalBigM_lt_minTreeSize_zero_cong :
    ∃ (G : CGraph (Fin 2) (Fin 1)),
      G.IsValidCGraph ∧ G.congEdges.card = 0 ∧ G.EConnected 0 1 ∧
      (literalBigM G : ℕ∞) < G.minTreeSize 0 1 := by
  let G : CGraph (Fin 2) (Fin 1) :=
    { edges := Finset.univ
      fst := fun _ ↦ 0
      snd := fun _ ↦ 1
      just := fun _ ↦ .eq }
  have hval : G.IsValidCGraph :=
    (G.isValidCGraph_iff).mpr fun e he ↦ G.validEdge_of_eq he rfl
  have hcong : G.congEdges.card = 0 := by
    have : G.congEdges = ∅ := by
      ext e
      simp [CGraph.mem_congEdges, G]
    simp [this]
  have hconn : G.EConnected 0 1 :=
    G.eConnected_of_validEdge (G.links_fst_snd (Finset.mem_univ 0))
      ((G.isValidCGraph_iff).mp hval 0 (Finset.mem_univ 0))
  have hbigM : literalBigM G = 0 := by simp [literalBigM, hcong]
  have hmin : (1 : ℕ∞) ≤ G.minTreeSize 0 1 := by
    rw [CGraph.le_minTreeSize_iff]
    intro p
    have hpos : 1 ≤ p.treeSize := by
      have hne : (0 : Fin 2) ≠ 1 := by decide
      have aux : ∀ {u v : Fin 2} (q : ProofTree G u v), u ≠ v → 1 ≤ q.treeSize := by
        intro u v q huv
        induction q with
        | refl _ => exact (huv rfl).elim
        | eqEdge _ _ _ => simp
        | congEdge _ _ hj _ _ => simp [G] at hj
        | @trans a x b q₁ q₂ ih₁ ih₂ =>
          by_cases hax : a = x
          · subst hax; simp only [ProofTree.treeSize_trans]; have := ih₂ huv; omega
          · simp only [ProofTree.treeSize_trans]; have := ih₁ hax; omega
      exact aux p hne
    exact ENat.natCast_le_natCast.mpr hpos
  exact ⟨G, hval, hcong, hconn, lt_of_lt_of_le (by simp [hbigM]) hmin⟩

/-- Concrete valid c-graph with `|C| = 1`, `|E \ C| = 2`, `|E| = 3` (a path `v₁ - v₂ - v₃` of two
direct equalities plus a congruence edge `(v₀, v₁)` justified by `(v₁, v₃)`) showing that the
literal Figure 3 bound `ℓ = 1^2 * 3 = 3` is strictly smaller than the unique valid proof tree
size `4` for `v₀ = v₃` (`main.tex:1074`). -/
theorem literalBigM_lt_minTreeSize_one_cong :
    ∃ (G : CGraph (Fin 4) (Fin 3)),
      G.IsValidCGraph ∧ G.congEdges.card = 1 ∧ G.edges.card = 3 ∧ G.EConnected 0 3 ∧
      (literalBigM G : ℕ∞) < G.minTreeSize 0 3 := by
  let G : CGraph (Fin 4) (Fin 3) :=
    { edges := Finset.univ
      fst := fun e ↦ match e with | 0 => 1 | 1 => 2 | 2 => 0
      snd := fun e ↦ match e with | 0 => 2 | 1 => 3 | 2 => 1
      just := fun e ↦ match e with | 0 => .eq | 1 => .eq | 2 => .cong 1 3 }
  have h0 : G.Links 0 1 2 := G.links_fst_snd (Finset.mem_univ 0)
  have h1 : G.Links 1 2 3 := G.links_fst_snd (Finset.mem_univ 1)
  have h2 : G.Links 2 0 1 := G.links_fst_snd (Finset.mem_univ 2)
  have h13_erase : (G.eraseEdge 2).EConnected 1 3 := by
    have he0 : (0 : Fin 3) ∈ (G.eraseEdge 2).edges := by decide
    have he1 : (1 : Fin 3) ∈ (G.eraseEdge 2).edges := by decide
    have hc0 : (G.eraseEdge 2).EConnected 1 2 :=
      (G.eraseEdge 2).eConnected_of_validEdge ((G.eraseEdge 2).links_fst_snd he0)
        ((G.eraseEdge 2).validEdge_of_eq he0 rfl)
    have hc1 : (G.eraseEdge 2).EConnected 2 3 :=
      (G.eraseEdge 2).eConnected_of_validEdge ((G.eraseEdge 2).links_fst_snd he1)
        ((G.eraseEdge 2).validEdge_of_eq he1 rfl)
    exact hc0.trans hc1
  have hval : G.IsValidCGraph := by
    rw [CGraph.isValidCGraph_iff]
    intro e he
    fin_cases e
    · exact G.validEdge_of_eq he rfl
    · exact G.validEdge_of_eq he rfl
    · exact (G.validEdge_cong_iff (c₁ := 1) (c₂ := 3) rfl).mpr ⟨he, h13_erase⟩
  have hcong : G.congEdges.card = 1 := by
    have hset : G.congEdges = {2} := by
      ext e
      fin_cases e <;> simp [CGraph.mem_congEdges, G]
    simp [hset]
  have hedges : G.edges.card = 3 := by decide
  have hconn : G.EConnected 0 3 :=
    (G.eConnected_of_validEdge h2 ((G.isValidCGraph_iff).mp hval 2 (Finset.mem_univ 2))).trans
      ((G.eConnected_of_validEdge h0 ((G.isValidCGraph_iff).mp hval 0 (Finset.mem_univ 0))).trans
        (G.eConnected_of_validEdge h1 ((G.isValidCGraph_iff).mp hval 1 (Finset.mem_univ 1))))
  -- Potential function `φ : Fin 4 → ℕ`: `φ 0 = 0`, `φ 1 = 2`, `φ 2 = 3`, `φ 3 = 4`.
  -- Every edge changes `φ` by at most its minimum tree size: `e0` by 1, `e1` by 1, `e2` by 2.
  let φ : Fin 4 → ℕ := fun x ↦ match x with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  have hpot : ∀ {u v : Fin 4} (p : ProofTree G u v),
      (φ u : ℤ) - (φ v : ℤ) ≤ (p.treeSize : ℤ) ∧
      (φ v : ℤ) - (φ u : ℤ) ≤ (p.treeSize : ℤ) := by
    intro u v p
    induction p with
    | refl _ => simp
    | eqEdge e hl hj =>
      have hend := hl.endpoints
      fin_cases e
      · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, φ]
      · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, φ]
      · simp [G] at hj
    | congEdge e hl hj _ ih =>
      have hend := hl.endpoints
      fin_cases e
      · simp [G] at hj
      · simp [G] at hj
      · simp only [G, Justification.cong.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [ProofTree.treeSize_congEdge, G, φ] at ih ⊢ <;> omega
    | trans _ _ ih₁ ih₂ =>
      simp only [ProofTree.treeSize_trans, Nat.cast_add]
      omega
  have hmin : (4 : ℕ∞) ≤ G.minTreeSize 0 3 := by
    rw [CGraph.le_minTreeSize_iff]
    intro p
    have h4 : 4 ≤ p.treeSize := by
      have := (hpot p).2
      simp only [φ] at this
      omega
    exact ENat.natCast_le_natCast.mpr h4
  have hbigM : literalBigM G = 3 := by simp [literalBigM, hcong, hedges]
  have hlt34 : (literalBigM G : ℕ∞) < (4 : ℕ∞) := by
    rw [hbigM]
    change ((3 : ℕ) : ℕ∞) < ((4 : ℕ) : ℕ∞)
    exact ENat.natCast_lt_natCast.mpr (by omega)
  exact ⟨G, hval, hcong, hedges, hconn, lt_of_lt_of_le hlt34 hmin⟩

/-! ### Repaired Figure 3 ILP: Soundness, Completeness, and Optimality -/

/-- Valid universal big-M constant `2 * 2 ^ |C| * (|E \ C| + 1)` for the repaired Figure 3 ILP,
ensuring `0 ≤ D[i, j] ≤ ℓ / 2` so both non-selected path and congruence constraints are
automatically slack. -/
def repairedBigM {V : Type u} {E : Type v} (G : CGraph V E) : ℕ :=
  2 * (2 ^ G.congEdges.card * (G.dagSize + 1))

/-- **Repaired Figure 3 ILP** for the Minimum DAG Size Problem (Definition 6,
`main.tex:1036-1108`), correcting the four concrete discrepancies of `LiteralILPSolution`:
1. `P[i, k, j] ≤ V[i, k]` (validity of the first-hop edge `(i, k)` rather than `(i, j)`),
2. base case `C[i, i] = 1` and `D[i, i] = 0`, restricting `C[i, j] = ∑_k P[i, k, j]` to `i ≠ j`,
3. congruence validity `M[i, j, l, r] ≤ C[l, r]` and strict cycle-breaking
   `(1 - M[i, j, l, r]) ℓ + D[i, j] ≥ D[l, r] + 1`,
4. valid universal bound `ℓ = 2 * 2 ^ |C| * (|E \ C| + 1)`. -/
structure RepairedILPSolution {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
    (G : CGraph V E) (s t : V) where
  /-- Selected non-congruence edges `S[i, j] ∈ {0, 1}`. -/
  S : V → V → ℕ
  /-- Selected congruence edges `M[i, j, l, r] ∈ {0, 1}`. -/
  M : V → V → V → V → ℕ
  /-- Edge validity indicator `V[i, j] ∈ {0, 1}`. -/
  Vvar : V → V → ℕ
  /-- Next-hop path indicator `P[i, k, j] ∈ {0, 1}`. -/
  P : V → V → V → ℕ
  /-- E-connectivity indicator `C[i, j] ∈ {0, 1}`. -/
  Cvar : V → V → ℕ
  /-- Integer strict-size distance variable `D[i, j] ∈ ℤ`. -/
  D : V → V → ℤ
  /-- `S` is boolean. -/
  S_bool : ∀ i j, S i j ≤ 1
  /-- `M` is boolean. -/
  M_bool : ∀ i j l r, M i j l r ≤ 1
  /-- `V` is boolean. -/
  V_bool : ∀ i j, Vvar i j ≤ 1
  /-- `P` is boolean. -/
  P_bool : ∀ i k j, P i k j ≤ 1
  /-- `C` is boolean. -/
  C_bool : ∀ i j, Cvar i j ≤ 1
  /-- `S[i, j] ≤ ((i, j) ∈ E \ C)`. -/
  S_edge : ∀ i j, S i j = 1 → ∃ e ∈ G.nonCongEdges, G.Links e i j
  /-- `S[i, j] = S[j, i]`. -/
  S_symm : ∀ i j, S i j = S j i
  /-- `M[i, j, l, r] ≤ ((i, j) ∈ E ∧ j(i, j) = (l = r))`. -/
  M_edge : ∀ i j l r, M i j l r = 1 →
    ∃ e ∈ G.edges, G.Links e i j ∧ (G.just e = .cong l r ∨ G.just e = .cong r l)
  /-- `M[i, j, l, r] = M[j, i, r, l]`. -/
  M_symm : ∀ i j l r, M i j l r = M j i r l
  /-- Congruence justification connectivity `M[i, j, l, r] ≤ C[l, r]`. -/
  M_le_C : ∀ i j l r, M i j l r ≤ Cvar l r
  /-- `P[i, i, j] = 0`. -/
  P_diag : ∀ i j, P i i j = 0
  /-- Repaired path-edge validity `P[i, k, j] ≤ V[i, k]`. -/
  P_le_V : ∀ i k j, P i k j ≤ Vvar i k
  /-- Base case `C[i, i] = 1`. -/
  C_diag : ∀ i, Cvar i i = 1
  /-- For `i ≠ j`, `C[i, j] = ∑_k P[i, k, j]`. -/
  C_eq_sum : ∀ i j, i ≠ j → Cvar i j = ∑ k : V, P i k j
  /-- `P[i, k, j] ≤ C[k, j]`. -/
  P_le_C : ∀ i k j, P i k j ≤ Cvar k j
  /-- `V[i, j] ≤ S[i, j] + ∑_{l, r} M[i, j, l, r]`. -/
  V_le : ∀ i j, Vvar i j ≤ S i j + ∑ l : V, ∑ r : V, M i j l r
  /-- `0 ≤ D[i, j]`. -/
  D_nonneg : ∀ i j, 0 ≤ D i j
  /-- `D[i, j] ≤ ℓ`. -/
  D_le_ell : ∀ i j, D i j ≤ (repairedBigM G : ℤ)
  /-- Base distance `D[i, i] = 0`. -/
  D_diag : ∀ i, D i i = 0
  /-- `D[i, j] ≥ 1` whenever `i ≠ j`. -/
  D_pos_of_ne : ∀ i j, i ≠ j → 1 ≤ D i j
  /-- `(1 - P[i, k, j]) ℓ + (D[i, j] - D[k, j]) ≥ D[i, k]`. -/
  no_cycle_path : ∀ i k j,
    (1 - (P i k j : ℤ)) * (repairedBigM G : ℤ) + (D i j - D k j) ≥ D i k
  /-- Strict congruence cycle-breaking `(1 - M[i, j, l, r]) ℓ + D[i, j] ≥ D[l, r] + 1`. -/
  no_cycle_cong : ∀ i j l r,
    (1 - (M i j l r : ℤ)) * (repairedBigM G : ℤ) + D i j ≥ D l r + 1
  /-- Goal constraint `C[v_s, v_t] = 1`. -/
  goal : Cvar s t = 1

namespace RepairedILPSolution

/-- Objective value `∑_{i, j} S[i, j]` of a repaired ILP solution (`main.tex:1062`). Because `S`
is symmetric over unordered non-loop edges, this equals twice the number of selected non-loop
non-congruence edges. -/
def objective {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
    {G : CGraph V E} {s t : V} (sol : RepairedILPSolution G s t) : ℕ :=
  ∑ i : V, ∑ j : V, sol.S i j

/-- **Soundness of the repaired ILP**: every feasible solution `sol : RepairedILPSolution G s t`
extracts a valid sub-c-graph `(G', j) ⊆ (G, j)` e-connecting `s` and `t` with
`2 * G'.dagSize ≤ sol.objective`. -/
theorem exists_subCGraph_le {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : CGraph V E} {s t : V} (sol : RepairedILPSolution G s t) :
    ∃ G' : CGraph V E, G'.IsSubCGraph G ∧ G'.EConnected s t ∧
      2 * G'.dagSize ≤ sol.objective := by
  classical
  -- Choose at most one non-loop non-congruence edge per unordered pair `Sym2 V` with `S i j = 1`.
  let ordPairs : Finset (V × V) := Finset.univ.filter fun xy ↦ xy.1 ≠ xy.2 ∧ sol.S xy.1 xy.2 = 1
  let activePairs : Finset (Sym2 V) := ordPairs.image fun xy ↦ s(xy.1, xy.2)
  have hpick : ∀ p ∈ activePairs, ∃ e ∈ G.nonCongEdges, s(G.fst e, G.snd e) = p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_filter.mp hij with ⟨_, _, hS⟩
    obtain ⟨e, he, hl⟩ := sol.S_edge i j hS
    refine ⟨e, he, ?_⟩
    rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  let eqSel : Finset E :=
    activePairs.attach.image fun p ↦ Classical.choose (hpick p.1 p.2)
  let congSel : Finset E := G.congEdges
  let Gsel : CGraph V E := G.withEdges (eqSel ∪ congSel)
  have heqSel_sub : eqSel ⊆ G.nonCongEdges := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact (Classical.choose_spec (hpick p.1 p.2)).1
  have hGsel_sub : Gsel.EdgeSubset G :=
    CGraph.withEdges_edgeSubset
      (Finset.union_subset (heqSel_sub.trans G.nonCongEdges_subset) G.congEdges_subset)
  -- Build a `ProofTree Gsel i j` whenever `sol.Cvar i j = 1`, by strong induction on `D[i, j]`.
  have htree : ∀ n (i j : V), (sol.D i j).toNat ≤ n → sol.Cvar i j = 1 →
      Nonempty (ProofTree Gsel i j) := by
    intro n
    induction n with
    | zero =>
      intro i j hD hC
      by_cases hij : i = j
      · subst hij; exact ⟨.refl i⟩
      · have := sol.D_pos_of_ne i j hij
        omega
    | succ n ih =>
      intro i j hD hC
      by_cases hij : i = j
      · subst hij; exact ⟨.refl i⟩
      · have hsum : ∑ k : V, sol.P i k j = 1 := (sol.C_eq_sum i j hij).symm.trans hC
        have hex : ∃ k : V, sol.P i k j ≠ 0 := by
          by_contra hall
          push Not at hall
          have : ∑ k : V, sol.P i k j = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
          omega
        obtain ⟨k, hk⟩ := hex
        have hP1 : sol.P i k j = 1 := by have := sol.P_bool i k j; omega
        have hik : i ≠ k := fun h ↦ by subst h; have := sol.P_diag i j; omega
        have hDik : 1 ≤ sol.D i k := sol.D_pos_of_ne i k hik
        have hnc := sol.no_cycle_path i k j
        rw [hP1] at hnc
        have hCk1 : sol.Cvar k j = 1 := by
          have := sol.P_le_C i k j
          have := sol.C_bool k j
          omega
        have hDkj_nn : 0 ≤ sol.D k j := sol.D_nonneg k j
        have hDij_nn : 0 ≤ sol.D i j := sol.D_nonneg i j
        have hDkj_le : (sol.D k j).toNat ≤ n := by omega
        obtain ⟨pkj⟩ := ih k j hDkj_le hCk1
        -- Now prove `ProofTree Gsel i k` from `Vvar i k = 1`.
        have hVik : sol.Vvar i k = 1 := by
          have := sol.P_le_V i k j
          have := sol.V_bool i k
          omega
        have hVle := sol.V_le i k
        by_cases hSik : sol.S i k = 1
        · have hp_mem : s(i, k) ∈ activePairs :=
            Finset.mem_image.mpr
              ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hSik⟩, rfl⟩
          let e := Classical.choose (hpick s(i, k) hp_mem)
          have hspec := Classical.choose_spec (hpick s(i, k) hp_mem)
          have he_sel : e ∈ Gsel.edges :=
            Finset.mem_union_left congSel
              (Finset.mem_image.mpr ⟨⟨s(i, k), hp_mem⟩, Finset.mem_attach _ _, rfl⟩)
          have hl : Gsel.Links e i k := by
            refine CGraph.Links.mk he_sel ?_
            have hsym : s(G.fst e, G.snd e) = s(i, k) := hspec.2
            exact Sym2.eq_iff.mp hsym
          have hj : Gsel.just e = .eq := (CGraph.mem_nonCongEdges.mp hspec.1).2
          exact ⟨.trans (.eqEdge e hl hj) pkj⟩
        · have hSik0 : sol.S i k = 0 := by have := sol.S_bool i k; omega
          have hsumM : 1 ≤ ∑ l : V, ∑ r : V, sol.M i k l r := by omega
          have hexM : ∃ l r : V, sol.M i k l r ≠ 0 := by
            by_contra hall
            push Not at hall
            have : ∑ l : V, ∑ r : V, sol.M i k l r = 0 :=
              Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦ hall l r
            omega
          obtain ⟨l, r, hMne⟩ := hexM
          have hM1 : sol.M i k l r = 1 := by have := sol.M_bool i k l r; omega
          have hClr : sol.Cvar l r = 1 := by
            have := sol.M_le_C i k l r
            have := sol.C_bool l r
            omega
          have hncM := sol.no_cycle_cong i k l r
          rw [hM1] at hncM
          have hDlr_nn : 0 ≤ sol.D l r := sol.D_nonneg l r
          have hDlr_le : (sol.D l r).toNat ≤ n := by omega
          obtain ⟨plr⟩ := ih l r hDlr_le hClr
          obtain ⟨e, he_edges, hlG, hje⟩ := sol.M_edge i k l r hM1
          have he_cong : e ∈ congSel := by
            refine CGraph.mem_congEdges.mpr ⟨he_edges, ?_⟩
            rcases hje with h | h <;> simp [h]
          have hl_sel : Gsel.Links e i k :=
            CGraph.Links.mk (Finset.mem_union_right eqSel he_cong) hlG.endpoints
          rcases hje with hje | hje
          · exact ⟨.trans (.congEdge e hl_sel hje plr) pkj⟩
          · exact ⟨.trans (.congEdge e hl_sel hje plr.symm) pkj⟩
  obtain ⟨p_raw⟩ := htree (sol.D s t).toNat s t le_rfl sol.goal
  obtain ⟨p, ha, _, _, _, _⟩ := p_raw.exists_isAcyclic_le
  let G' : CGraph V E := Gsel.withEdges p.usedEdges
  have hG'sub : G'.IsSubCGraph G :=
    (G'.isSubCGraph_iff G).mpr
      ⟨ha.isSubCGraph_usedEdges.1.edgeSubset.trans hGsel_sub,
        ha.isSubCGraph_usedEdges.1.isValid⟩
  have hG'conn : G'.EConnected s t := ha.isSubCGraph_usedEdges.2
  -- Bound `2 * G'.dagSize ≤ sol.objective` via `G'.nonCongEdges ⊆ eqSel`.
  have hnc_sub : G'.nonCongEdges ⊆ eqSel := by
    intro e he
    have he' := CGraph.mem_nonCongEdges.mp he
    have he_sel : e ∈ eqSel ∪ congSel := p.usedEdges_subset he'.1
    rcases Finset.mem_union.mp he_sel with h1 | h2
    · exact h1
    · have h1 := (CGraph.mem_congEdges.mp h2).2
      have h2' : G.just e = .eq := he'.2
      simp [h2'] at h1
  have hcard_le : G'.dagSize ≤ activePairs.card := by
    calc G'.dagSize = G'.nonCongEdges.card := G'.dagSize_eq_card_nonCongEdges
      _ ≤ eqSel.card := Finset.card_le_card hnc_sub
      _ ≤ activePairs.attach.card := Finset.card_image_le
      _ = activePairs.card := Finset.card_attach
  -- Every unordered non-diagonal pair in `activePairs` contributes `2` ordered pairs.
  have htwo : 2 * activePairs.card ≤ sol.objective := by
    have hcard_ord : ordPairs.card ≤ sol.objective := by
      have hsum_prod : sol.objective = ∑ xy : V × V, sol.S xy.1 xy.2 := by
        simp [objective, Fintype.sum_prod_type]
      rw [hsum_prod]
      calc ordPairs.card = ∑ _xy ∈ ordPairs, 1 := by simp
        _ = ∑ xy ∈ ordPairs, sol.S xy.1 xy.2 :=
          Finset.sum_congr rfl fun xy hxy ↦ (Finset.mem_filter.mp hxy).2.2.symm
        _ ≤ ∑ xy ∈ (Finset.univ : Finset (V × V)), sol.S xy.1 xy.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.zero_le _)
    have hfiber : 2 * activePairs.card = ordPairs.card := by
      have h2eq : 2 * activePairs.card = ∑ _p ∈ activePairs, 2 := by
        simp [Nat.mul_comm]
      rw [h2eq]
      have hmaps : ∀ xy ∈ ordPairs, s(xy.1, xy.2) ∈ activePairs := fun xy hxy ↦
        Finset.mem_image.mpr ⟨xy, hxy, rfl⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab_mem, rfl⟩
      rcases Finset.mem_filter.mp hab_mem with ⟨_, hab, hS⟩
      have hfib : ordPairs.filter (fun xy ↦ s(xy.1, xy.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨⟨_, _⟩, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hab, hS⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hab.symm, sol.S_symm _ _ ▸ hS⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
    omega
  exact ⟨G', hG'sub, hG'conn, by omega⟩

end RepairedILPSolution

/-- Helper: symmetry of `minStrictSize`. -/
private theorem minStrictSize_symm {V : Type u} {E : Type v} (G : CGraph V E) (u v : V) :
    G.minStrictSize u v = G.minStrictSize v u := by
  refine le_antisymm ?_ ?_
  · rw [CGraph.le_minStrictSize_iff]
    intro p
    simpa [ProofTree.strictSize_symm] using G.minStrictSize_le p.symm
  · rw [CGraph.le_minStrictSize_iff]
    intro p
    simpa [ProofTree.strictSize_symm] using G.minStrictSize_le p.symm

/-- Helper: triangle inequality for `minStrictSize`. -/
private theorem minStrictSize_triangle {V : Type u} {E : Type v} (G : CGraph V E) (u v w : V) :
    G.minStrictSize u w ≤ G.minStrictSize u v + G.minStrictSize v w := by
  by_cases h1 : G.minStrictSize u v = ⊤
  · simp [h1]
  · by_cases h2 : G.minStrictSize v w = ⊤
    · simp [h2]
    · classical
      have hc1 : G.EConnected u v := (G.minStrictSize_lt_top_iff u v).mp (lt_top_iff_ne_top.mpr h1)
      have hc2 : G.EConnected v w := (G.minStrictSize_lt_top_iff v w).mp (lt_top_iff_ne_top.mpr h2)
      obtain ⟨p₁, _, hp₁⟩ := G.exists_proofTree_eq_minStrictSize hc1
      obtain ⟨p₂, _, hp₂⟩ := G.exists_proofTree_eq_minStrictSize hc2
      rw [← hp₁, ← hp₂, ← Nat.cast_add]
      simpa using G.minStrictSize_le (p₁.trans p₂)

/-- Helper: first-hop decomposition of a `strictSize`-optimal proof tree. -/
private theorem exists_firstStep_of_minStrictSize {V : Type u} {E : Type v} [DecidableEq E]
    {G' : CGraph V E} {i j : V} (hij : i ≠ j) (hconn : G'.EConnected i j) :
    ∃ k : V, i ≠ k ∧ G'.EConnected k j ∧
      (G'.minStrictSize i j).toNat =
        (G'.minStrictSize i k).toNat + (G'.minStrictSize k j).toNat ∧
      ((∃ e ∈ G'.nonCongEdges, G'.Links e i k) ∨
        ∃ l r : V, G'.EConnected l r ∧
          (∃ e ∈ G'.edges, G'.Links e i k ∧ (G'.just e = .cong l r ∨ G'.just e = .cong r l)) ∧
          (G'.minStrictSize i k).toNat = (G'.minStrictSize l r).toNat + 1) := by
  classical
  obtain ⟨p, _, hp_eq⟩ := G'.exists_proofTree_eq_minStrictSize hconn
  have aux : ∀ {a b : V} (q : ProofTree G' a b), a ≠ b →
      (q.strictSize : ℕ∞) = G'.minStrictSize a b →
      ∃ k : V, a ≠ k ∧ G'.EConnected k b ∧
        (G'.minStrictSize a b).toNat =
          (G'.minStrictSize a k).toNat + (G'.minStrictSize k b).toNat ∧
        ((∃ e ∈ G'.nonCongEdges, G'.Links e a k) ∨
          ∃ l r : V, G'.EConnected l r ∧
            (∃ e ∈ G'.edges, G'.Links e a k ∧ (G'.just e = .cong l r ∨ G'.just e = .cong r l)) ∧
            (G'.minStrictSize a k).toNat = (G'.minStrictSize l r).toNat + 1) := by
    intro a b q hab hq
    induction q with
    | refl _ => exact (hab rfl).elim
    | eqEdge e hl hj =>
      refine ⟨_, hab, G'.eConnected_refl _, ?_,
        Or.inl ⟨e, CGraph.mem_nonCongEdges.mpr ⟨hl.edge_mem, hj⟩, hl⟩⟩
      simp
    | @congEdge e u v c₁ c₂ hl hj sub _ =>
      have hsub_conn : G'.EConnected c₁ c₂ := sub.toEConnected
      have hsub_opt : (sub.strictSize : ℕ∞) = G'.minStrictSize c₁ c₂ := by
        refine le_antisymm ?_ (G'.minStrictSize_le sub)
        obtain ⟨sub', _, hsub'⟩ := G'.exists_proofTree_eq_minStrictSize hsub_conn
        rw [← hsub']
        have hle := G'.minStrictSize_le (ProofTree.congEdge e hl hj sub')
        rw [← hq] at hle
        simp only [ProofTree.strictSize_congEdge, ENat.natCast_le_natCast] at hle
        exact ENat.natCast_le_natCast.mpr (by omega)
      refine ⟨v, hab, G'.eConnected_refl v, ?_, Or.inr ⟨c₁, c₂, hsub_conn,
        ⟨e, hl.edge_mem, hl, Or.inl hj⟩, ?_⟩⟩
      · simp
      · rw [← hq, ← hsub_opt]
        simp
    | @trans a m b q₁ q₂ ih₁ ih₂ =>
      by_cases ham : a = m
      · subst ham
        have hq₂ : (q₂.strictSize : ℕ∞) = G'.minStrictSize a b := by
          refine le_antisymm ?_ (G'.minStrictSize_le q₂)
          rw [← hq]
          exact ENat.natCast_le_natCast.mpr (by simp)
        exact ih₂ hab hq₂
      · have hq₁ : (q₁.strictSize : ℕ∞) = G'.minStrictSize a m := by
          refine le_antisymm ?_ (G'.minStrictSize_le q₁)
          obtain ⟨q₁', _, hq₁'⟩ := G'.exists_proofTree_eq_minStrictSize q₁.toEConnected
          rw [← hq₁']
          have hle := G'.minStrictSize_le (q₁'.trans q₂)
          rw [← hq] at hle
          simp only [ProofTree.strictSize_trans, ENat.natCast_le_natCast] at hle
          exact ENat.natCast_le_natCast.mpr (by omega)
        have hq₂ : (q₂.strictSize : ℕ∞) = G'.minStrictSize m b := by
          refine le_antisymm ?_ (G'.minStrictSize_le q₂)
          obtain ⟨q₂', _, hq₂'⟩ := G'.exists_proofTree_eq_minStrictSize q₂.toEConnected
          rw [← hq₂']
          have hle := G'.minStrictSize_le (q₁.trans q₂')
          rw [← hq] at hle
          simp only [ProofTree.strictSize_trans, ENat.natCast_le_natCast] at hle
          exact ENat.natCast_le_natCast.mpr (by omega)
        obtain ⟨k, hak, hkm, hsplit, hedge⟩ := ih₁ ham hq₁
        have hkb : G'.EConnected k b := hkm.trans q₂.toEConnected
        refine ⟨k, hak, hkb, ?_, hedge⟩
        have hle1 : (G'.minStrictSize a b).toNat ≤
            (G'.minStrictSize a k).toNat + (G'.minStrictSize k b).toNat := by
          have htri := minStrictSize_triangle G' a k b
          obtain ⟨p₁, _, hp₁⟩ := G'.exists_proofTree_eq_minStrictSize
            (q₁.toEConnected.trans hkm.symm)
          obtain ⟨p₂, _, hp₂⟩ := G'.exists_proofTree_eq_minStrictSize hkb
          rw [← hq, ← hp₁, ← hp₂] at htri ⊢
          simp only [← Nat.cast_add, ENat.natCast_le_natCast, ENat.toNat_natCast] at htri ⊢
          exact htri
        have hle2 : (G'.minStrictSize k b).toNat ≤
            (G'.minStrictSize k m).toNat + (G'.minStrictSize m b).toNat := by
          have htri := minStrictSize_triangle G' k m b
          obtain ⟨p₁, _, hp₁⟩ := G'.exists_proofTree_eq_minStrictSize hkm
          obtain ⟨p₂, _, hp₂⟩ := G'.exists_proofTree_eq_minStrictSize hkb
          rw [← hq₂, ← hp₁, ← hp₂] at htri ⊢
          simp only [← Nat.cast_add, ENat.natCast_le_natCast, ENat.toNat_natCast] at htri ⊢
          exact htri
        have hab_sum : (G'.minStrictSize a b).toNat =
            (G'.minStrictSize a m).toNat + (G'.minStrictSize m b).toNat := by
          rw [← hq, ← hq₁, ← hq₂, ProofTree.strictSize_trans, ENat.toNat_natCast,
            ENat.toNat_natCast, ENat.toNat_natCast]
        omega
  exact aux p hij hp_eq

/-- **Completeness of the repaired ILP**: every valid sub-c-graph `(G', j) ⊆ (G, j)` e-connecting
`s` and `t` induces a feasible `RepairedILPSolution G s t` with `sol.objective ≤ 2 * G'.dagSize`. -/
theorem exists_repairedILP_of_subCGraph {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G G' : CGraph V E} {s t : V}
    (hsub : G'.IsSubCGraph G) (hconn : G'.EConnected s t) :
    ∃ sol : RepairedILPSolution G s t, sol.objective ≤ 2 * G'.dagSize := by
  classical
  let Mbound : ℕ := 2 ^ G.congEdges.card * (G.dagSize + 1)
  have hMpos : 1 ≤ Mbound :=
    Nat.mul_pos (Nat.one_le_two_pow) (Nat.succ_pos _)
  have hDbound : ∀ i j : V, G'.EConnected i j → (G'.minStrictSize i j).toNat ≤ Mbound := by
    intro i j hc
    have hlt := G'.minStrictSize_lt_exp_bound hc
    have hc_le : G'.congEdges.card ≤ G.congEdges.card := by
      apply Finset.card_le_card
      intro e he
      rw [CGraph.mem_congEdges] at he ⊢
      exact ⟨hsub.edgeSubset.edges_subset he.1, hsub.edgeSubset.just_eq he.1 ▸ he.2⟩
    have hd_le : G'.dagSize ≤ G.dagSize := hsub.edgeSubset.dagSize_le
    have hpow : 2 ^ G'.congEdges.card ≤ 2 ^ G.congEdges.card :=
      Nat.pow_le_pow_right (by omega) hc_le
    have hle_m : 2 ^ G'.congEdges.card * (G'.dagSize + 1) ≤ Mbound :=
      Nat.mul_le_mul hpow (Nat.add_le_add_right hd_le 1)
    exact (ENat.toNat_le_of_le_natCast hlt.le).trans hle_m
  let Dfn : V → V → ℤ := fun i j ↦
    if i = j then 0
    else if G'.EConnected i j then ((G'.minStrictSize i j).toNat : ℤ)
    else 1
  have hDfn_symm : ∀ i j, Dfn i j = Dfn j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [Dfn]
    · have hji : j ≠ i := Ne.symm hij
      simp only [Dfn, hij, hji, ↓reduceIte]
      by_cases hc : G'.EConnected i j
      · simp only [hc, hc.symm, ↓reduceIte, minStrictSize_symm G' i j]
      · have hc' : ¬G'.EConnected j i := fun h ↦ hc h.symm
        simp [hc, hc']
  have hDfn_eq : ∀ i j, G'.EConnected i j → Dfn i j = ((G'.minStrictSize i j).toNat : ℤ) := by
    intro i j hc
    by_cases hij : i = j
    · subst hij
      simp [Dfn]
    · simp [Dfn, hij, hc]
  have hDfn_nn : ∀ i j, 0 ≤ Dfn i j := by
    intro i j
    by_cases hij : i = j
    · simp [Dfn, hij]
    · by_cases hc : G'.EConnected i j <;> simp [Dfn, hij, hc]
  have hDfn_le_M : ∀ i j, Dfn i j ≤ (Mbound : ℤ) := by
    intro i j
    by_cases hij : i = j
    · simp only [Dfn, hij, ↓reduceIte]; omega
    · by_cases hc : G'.EConnected i j
      · simp only [Dfn, hij, hc, ↓reduceIte]
        exact Int.ofNat_le.mpr (hDbound i j hc)
      · simp only [Dfn, hij, hc, ↓reduceIte]; omega
  have hDfn_pos : ∀ i j, i ≠ j → 1 ≤ Dfn i j := by
    intro i j hij
    by_cases hc : G'.EConnected i j
    · simp only [Dfn, hij, hc, ↓reduceIte]
      obtain ⟨p, _, hp⟩ := G'.exists_proofTree_eq_minStrictSize hc
      rw [← hp, ENat.toNat_natCast]
      exact Int.ofNat_le.mpr (p.strictSize_pos_of_ne hij)
    · simp [Dfn, hij, hc]
  let Sfn : V → V → ℕ := fun i j ↦
    if i ≠ j ∧ ∃ e ∈ G'.nonCongEdges, G'.Links e i j then 1 else 0
  let Mfn : V → V → V → V → ℕ := fun i j l r ↦
    if i ≠ j ∧ G'.EConnected l r ∧
        (∃ e ∈ G'.edges, G'.Links e i j ∧ (G'.just e = .cong l r ∨ G'.just e = .cong r l)) ∧
        Dfn i j = Dfn l r + 1
    then 1 else 0
  let Vfn : V → V → ℕ := fun i j ↦
    if Sfn i j = 1 ∨ ∃ l r, Mfn i j l r = 1 then 1 else 0
  let Cfn : V → V → ℕ := fun i j ↦ if G'.EConnected i j then 1 else 0
  let Pfn : V → V → V → ℕ := fun i k j ↦
    if h : i ≠ j ∧ G'.EConnected i j then
      if k = Classical.choose (exists_firstStep_of_minStrictSize h.1 h.2) then 1 else 0
    else 0
  have hS_symm : ∀ i j, Sfn i j = Sfn j i := by
    intro i j
    simp only [Sfn]
    congr 1
    exact propext ⟨fun ⟨hne, e, he, hl⟩ ↦ ⟨hne.symm, e, he, hl.symm⟩,
      fun ⟨hne, e, he, hl⟩ ↦ ⟨hne.symm, e, he, hl.symm⟩⟩
  have hM_symm : ∀ i j l r, Mfn i j l r = Mfn j i r l := by
    intro i j l r
    simp only [Mfn]
    congr 1
    exact propext
      ⟨fun ⟨hne, hc, ⟨e, he, hl, hj⟩, hD⟩ ↦
        ⟨hne.symm, hc.symm, ⟨e, he, hl.symm, hj.symm⟩,
          by rw [hDfn_symm j i, hDfn_symm r l]; exact hD⟩,
       fun ⟨hne, hc, ⟨e, he, hl, hj⟩, hD⟩ ↦
        ⟨hne.symm, hc.symm, ⟨e, he, hl.symm, hj.symm⟩,
          by rw [hDfn_symm i j, hDfn_symm l r]; exact hD⟩⟩
  let sol : RepairedILPSolution G s t :=
    { S := Sfn
      M := Mfn
      Vvar := Vfn
      P := Pfn
      Cvar := Cfn
      D := Dfn
      S_bool := fun i j ↦ by simp only [Sfn]; split_ifs <;> omega
      M_bool := fun i j l r ↦ by simp only [Mfn]; split_ifs <;> omega
      V_bool := fun i j ↦ by simp only [Vfn]; split_ifs <;> omega
      P_bool := fun i k j ↦ by simp only [Pfn]; split_ifs <;> omega
      C_bool := fun i j ↦ by simp only [Cfn]; split_ifs <;> omega
      S_edge := fun i j h ↦ by
        simp only [Sfn] at h
        split_ifs at h with hcond
        · rcases hcond with ⟨_, e, he, hl⟩
          have he' := CGraph.mem_nonCongEdges.mp he
          refine ⟨e, CGraph.mem_nonCongEdges.mpr
            ⟨hsub.edgeSubset.edges_subset he'.1, hsub.edgeSubset.just_eq he'.1 ▸ he'.2⟩,
            hsub.edgeSubset.links hl⟩
      S_symm := hS_symm
      M_edge := fun i j l r h ↦ by
        simp only [Mfn] at h
        split_ifs at h with hcond
        · rcases hcond with ⟨_, _, ⟨e, he, hl, hj⟩, _⟩
          exact ⟨e, hsub.edgeSubset.edges_subset he, hsub.edgeSubset.links hl,
            hsub.edgeSubset.just_eq he ▸ hj⟩
      M_symm := hM_symm
      M_le_C := fun i j l r ↦ by
        simp only [Mfn, Cfn]
        split_ifs with h1 h2
        · omega
        · exact (h2 h1.2.1).elim
        · omega
        · omega
      P_diag := fun i j ↦ by
        simp only [Pfn]
        split_ifs with h1 h2
        · exact ((Classical.choose_spec (exists_firstStep_of_minStrictSize h1.1 h1.2)).1 h2).elim
        · rfl
        · rfl
      P_le_V := fun i k j ↦ by
        simp only [Pfn]
        split_ifs with h1 h2
        · subst h2
          have hspec := Classical.choose_spec (exists_firstStep_of_minStrictSize h1.1 h1.2)
          have hV1 : Vfn i (Classical.choose (exists_firstStep_of_minStrictSize h1.1 h1.2)) =
            1 := by
            simp only [Vfn]
            rw [ite_eq_left_iff]
            intro hnot
            exfalso
            apply hnot
            rcases hspec.2.2.2 with hS | ⟨l, r, hclr, hedg, hD⟩
            · left; exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hspec.1, hS⟩ hn
            · right
              refine ⟨l, r, ?_⟩
              have hconnik : G'.EConnected i
                  (Classical.choose (exists_firstStep_of_minStrictSize h1.1 h1.2)) :=
                h1.2.trans hspec.2.1.symm
              have hDeq : Dfn i (Classical.choose (exists_firstStep_of_minStrictSize h1.1 h1.2)) =
                  Dfn l r + 1 := by
                rw [hDfn_eq _ _ hconnik, hDfn_eq l r hclr, hD]
                simp
              exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hspec.1, hclr, hedg, hDeq⟩ hn
          omega
        · omega
        · omega
      C_diag := fun i ↦ by simp [Cfn, G'.eConnected_refl i]
      C_eq_sum := fun i j hij ↦ by
        simp only [Cfn, Pfn]
        by_cases hc : G'.EConnected i j
        · simp only [hc, hij, ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte]
          rw [Finset.sum_ite_eq' Finset.univ
            (Classical.choose (exists_firstStep_of_minStrictSize hij hc))]
          simp
        · simp [hc]
      P_le_C := fun i k j ↦ by
        simp only [Pfn, Cfn]
        split_ifs with h1 h2 h3
        · omega
        · subst h2
          exact (h3 (Classical.choose_spec (exists_firstStep_of_minStrictSize h1.1 h1.2)).2.1).elim
        · omega
        · omega
        · omega
        · omega
      V_le := fun i j ↦ by
        simp only [Vfn]
        split_ifs with h
        · rcases h with hS | ⟨l, r, hM⟩
          · omega
          · have h1 : Mfn i j l r ≤ ∑ r' : V, Mfn i j l r' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
            have h2 : ∑ r' : V, Mfn i j l r' ≤ ∑ l' : V, ∑ r' : V, Mfn i j l' r' :=
              Finset.single_le_sum (f := fun l' ↦ ∑ r' : V, Mfn i j l' r')
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
            omega
        · omega
      D_nonneg := hDfn_nn
      D_le_ell := fun i j ↦ by
        have h1 := hDfn_le_M i j
        have h2 : (repairedBigM G : ℤ) = 2 * (Mbound : ℤ) := by
          simp [repairedBigM, Mbound]
        omega
      D_diag := fun i ↦ by simp [Dfn]
      D_pos_of_ne := hDfn_pos
      no_cycle_path := fun i k j ↦ by
        have hell : (repairedBigM G : ℤ) = 2 * (Mbound : ℤ) := by
          simp [repairedBigM, Mbound]
        by_cases hP : Pfn i k j = 1
        · rw [hP]
          simp only [Nat.cast_one, sub_self, zero_mul, zero_add]
          simp only [Pfn] at hP
          split_ifs at hP with h1 h2
          subst h2
          have hspec := Classical.choose_spec (exists_firstStep_of_minStrictSize h1.1 h1.2)
          have hconnik : G'.EConnected i
              (Classical.choose (exists_firstStep_of_minStrictSize h1.1 h1.2)) :=
            h1.2.trans hspec.2.1.symm
          rw [hDfn_eq i j h1.2, hDfn_eq _ j hspec.2.1, hDfn_eq i _ hconnik]
          have hsum := hspec.2.2.1
          omega
        · have hP0 : Pfn i k j = 0 := by simp only [Pfn] at hP ⊢; split_ifs at hP ⊢ <;> omega
          rw [hP0, hell]
          simp only [Nat.cast_zero, sub_zero, one_mul]
          have := hDfn_nn i j
          have := hDfn_le_M k j
          have := hDfn_le_M i k
          linarith
      no_cycle_cong := fun i j l r ↦ by
        have hell : (repairedBigM G : ℤ) = 2 * (Mbound : ℤ) := by
          simp [repairedBigM, Mbound]
        by_cases hM : Mfn i j l r = 1
        · rw [hM]
          simp only [Nat.cast_one, sub_self, zero_mul, zero_add]
          simp only [Mfn] at hM
          split_ifs at hM with hc
          linarith [hc.2.2.2]
        · have hM0 : Mfn i j l r = 0 := by simp only [Mfn] at hM ⊢; split_ifs at hM ⊢ <;> omega
          rw [hM0, hell]
          simp only [Nat.cast_zero, sub_zero, one_mul]
          have := hDfn_nn i j
          have := hDfn_le_M l r
          linarith
      goal := by simp [Cfn, hconn] }
  refine ⟨sol, ?_⟩
  -- Bound `sol.objective ≤ 2 * G'.dagSize`: every ordered `(i, j)` with `Sfn i j = 1` maps
  -- to some `e ∈ G'.nonCongEdges` with `G'.Links e i j`, and each edge covers at most 2 pairs.
  let activeOrd : Finset (V × V) := Finset.univ.filter fun xy ↦ Sfn xy.1 xy.2 = 1
  have hobj_eq : sol.objective = activeOrd.card := by
    have hsum_prod : sol.objective = ∑ xy : V × V, Sfn xy.1 xy.2 := by
      simp [RepairedILPSolution.objective, sol, Fintype.sum_prod_type]
    rw [hsum_prod]
    calc ∑ xy : V × V, Sfn xy.1 xy.2
        = ∑ xy ∈ activeOrd, Sfn xy.1 xy.2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun xy _ hnot ↦ ?_
          simp only [activeOrd, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp only [Sfn] at hnot ⊢
          split_ifs at hnot ⊢ <;> omega
      _ = ∑ _xy ∈ activeOrd, 1 :=
          Finset.sum_congr rfl fun xy hxy ↦ (Finset.mem_filter.mp hxy).2
      _ = activeOrd.card := by simp
  rw [hobj_eq, G'.dagSize_eq_card_nonCongEdges]
  have hcover : activeOrd ⊆ G'.nonCongEdges.biUnion fun e ↦ {(G'.fst e, G'.snd e), (G'.snd e,
    G'.fst e)} := by
    intro ⟨i, j⟩ hmem
    have hS1 : Sfn i j = 1 := (Finset.mem_filter.mp hmem).2
    simp only [Sfn] at hS1
    split_ifs at hS1 with hc
    rcases hc with ⟨_, e, he, hl⟩
    refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
    rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  calc activeOrd.card
      ≤ (G'.nonCongEdges.biUnion fun e ↦ {(G'.fst e, G'.snd e), (G'.snd e, G'.fst e)}).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ e ∈ G'.nonCongEdges, ({(G'.fst e, G'.snd e), (G'.snd e,
      G'.fst e)} : Finset (V × V)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ G'.nonCongEdges, 2 :=
        Finset.sum_le_sum fun e _ ↦ Finset.card_le_two
    _ = 2 * G'.nonCongEdges.card := by simp [Nat.mul_comm]

/-- **Exact optimality equivalence** between the repaired Figure 3 ILP and the Minimum DAG Size
Problem (Definition 6, `main.tex:1104-1108`): whenever `s` and `t` are e-connected in `G`, the
minimum value of `sol.objective` over all `sol : RepairedILPSolution G s t` equals
`2 * G'.dagSize` for any optimal-DAG-size valid sub-c-graph `G'`. -/
theorem repairedILP_minObjective_eq {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G G' : CGraph V E} {s t : V} (hmin : G.IsMinDagSize G' s t) :
    (∃ sol : RepairedILPSolution G s t, sol.objective = 2 * G'.dagSize) ∧
    (∀ sol : RepairedILPSolution G s t, 2 * G'.dagSize ≤ sol.objective) := by
  have hlower : ∀ sol : RepairedILPSolution G s t, 2 * G'.dagSize ≤ sol.objective := by
    intro sol
    obtain ⟨G'', hsub'', hconn'', hle''⟩ := sol.exists_subCGraph_le
    have := hmin.le_dagSize hsub'' hconn''
    omega
  obtain ⟨sol₀, hle₀⟩ := exists_repairedILP_of_subCGraph hmin.isSubCGraph hmin.eConnected
  exact ⟨⟨sol₀, le_antisymm hle₀ (hlower sol₀)⟩, hlower⟩

end Papers.arxiv_2209_03398
