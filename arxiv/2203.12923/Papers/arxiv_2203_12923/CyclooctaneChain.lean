module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Jiao-Jiao Gu, Kang Wang, "The
   expected values and limiting behaviours for the Gutman index, Schultz index, multiplicative
   degree-Kirchhoff index and additive degree-kirchhoff index of a random cyclooctane chain",
   arXiv:2203.12923, https://arxiv.org/abs/2203.12923. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12923.TopologicalIndices
public import Papers.arxiv_2203_12923.RandomChainProcess

/-!
# Cyclooctane Chains, Structural Isomorphisms, Rooted Sums, and Index Recurrences

This module constructs the deterministic and random cyclooctane chains `COC_n` for
`arXiv:2203.12923v1` under standard Lean axioms, establishes their inductive bridge-attachment
and dihedral choice-symmetry isomorphisms, and derives the exact rooted auxiliary recurrences,
one-step topological index recurrences, and base values (`n = 0, 1, 2`).

## Main declarations

* `Papers.arxiv_2203_12923.cyclooctaneChainFromOffsets`,
  `Papers.arxiv_2203_12923.cyclooctaneChainFromOffsetsOneIso`,
  `Papers.arxiv_2203_12923.cyclooctaneChainFromOffsetsSuccIso`,
  `Papers.arxiv_2203_12923.cyclooctaneChainFromOffsetsIso`: general offset-indexed cyclooctane
  chain on `Fin n × Fin 8`, base octagon isomorphism, bridge-attachment decomposition, and dihedral
  choice-symmetry invariance of all five topological indices.
* `Papers.arxiv_2203_12923.choiceOffset`, `Papers.arxiv_2203_12923.chainOffsets`,
  `Papers.arxiv_2203_12923.cyclooctaneChain`, `Papers.arxiv_2203_12923.attachVertex`,
  `card_verts_cyclooctaneChain`: canonical 4-way random cyclooctane chain on `Fin n × Fin 8`,
  vertex/edge/degree counts, connectivity, and subgraph degree sums.
* `Papers.arxiv_2203_12923.dist_prevChainVertex_terminalOctagonVertex`,
  `Papers.arxiv_2203_12923.sum_terminalOctagon_degree_mul_dist`,
  `Papers.arxiv_2203_12923.effectiveResistance_prevChainVertex_terminalOctagonVertex`,
  `Papers.arxiv_2203_12923.sum_terminalOctagon_degree_mul_effectiveResistance`: exact cross-bridge
  distance and effective-resistance identities on `COC_{n+1}`.
* `Papers.arxiv_2203_12923.rootedDegDistSum`, `Papers.arxiv_2203_12923.rootedDistSum`,
  `Papers.arxiv_2203_12923.rootedDegResSum`, `Papers.arxiv_2203_12923.rootedResSum`:
  attachment-rooted auxiliary sums, base values at `n = 1`, exact one-step recurrences, one-step
  index recurrences (`Gut`, `S`, `Kf*`, `Kf+`), and deterministic base values at `n = 0, 1, 2`.

## Source correspondence

* `Manuscript.tex`, Section 1 (lines 145–180): inductive
  cyclooctane chain construction `COC_n` and four attachment types `COC_n^1, ..., COC_n^4`.
* `Manuscript.tex`, Section 2 (lines 212–265, 300–325, 346–442):
  Eqs. (2.7)–(2.9), (2.12)–(2.13), subgraph degree sums, rooted distance sums, and `n = 1` base
  values.
* `Manuscript.tex`, Section 4 (lines 660–676, 708–715, 807–815):
  Eqs. (4.20)–(4.21) and cited one-step resistance-distance index recurrences `[a29, Eqs. (11),
  (15)]`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open ElectricalNetwork

namespace Papers.arxiv_2203_12923

/-! ### 1. General Vertex-Offset Cyclooctane Chain -/

section FromOffsets

/-- Cyclooctane chain of `n` octagons `Fin n × Fin 8` determined by bridge-attachment offsets
`r : ℕ → Fin 8`: within each octagon `i`, vertices follow `SimpleGraph.cycleGraph 8`, and for
consecutive octagons `i` and `i + 1`, vertex `(i, r (i + 1))` joins `(i + 1, 0)` by a bridge. -/
def cyclooctaneChainFromOffsets (n : ℕ) (r : ℕ → Fin 8) : SimpleGraph (Fin n × Fin 8) where
  Adj u v :=
    (u.1 = v.1 ∧ (SimpleGraph.cycleGraph 8).Adj u.2 v.2) ∨
      (u.1.val + 1 = v.1.val ∧ u.2 = r (u.1.val + 1) ∧ v.2 = 0) ∨
      (v.1.val + 1 = u.1.val ∧ v.2 = r (v.1.val + 1) ∧ u.2 = 0)
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ (⟨hij, hadj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨hij.symm, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ (⟨_, hadj⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩)
    · exact (SimpleGraph.cycleGraph 8).loopless.irrefl a hadj
    · omega
    · omega⟩

/-- Definitional unfolding of `cyclooctaneChainFromOffsets`. -/
theorem cyclooctaneChainFromOffsets_def (n : ℕ) (r : ℕ → Fin 8) :
    cyclooctaneChainFromOffsets n r =
      { Adj := fun u v ↦
          (u.1 = v.1 ∧ (SimpleGraph.cycleGraph 8).Adj u.2 v.2) ∨
            (u.1.val + 1 = v.1.val ∧ u.2 = r (u.1.val + 1) ∧ v.2 = 0) ∨
            (v.1.val + 1 = u.1.val ∧ v.2 = r (v.1.val + 1) ∧ u.2 = 0)
        symm := ⟨by
          rintro ⟨i, a⟩ ⟨j, b⟩ (⟨hij, hadj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl ⟨hij.symm, hadj.symm⟩
          · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
        loopless := ⟨by
          rintro ⟨i, a⟩ (⟨_, hadj⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩)
          · exact (SimpleGraph.cycleGraph 8).loopless.irrefl a hadj
          · omega
          · omega⟩ } := by rfl

/-- Adjacency characterization in `cyclooctaneChainFromOffsets n r`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsets_adj (n : ℕ) (r : ℕ → Fin 8) (i j : Fin n) (a b : Fin 8) :
    (cyclooctaneChainFromOffsets n r).Adj (i, a) (j, b) ↔
      (i = j ∧ (SimpleGraph.cycleGraph 8).Adj a b) ∨
        (i.val + 1 = j.val ∧ a = r (i.val + 1) ∧ b = 0) ∨
        (j.val + 1 = i.val ∧ b = r (j.val + 1) ∧ a = 0) := by rfl

/-- Decidable adjacency instance for `cyclooctaneChainFromOffsets n r`. -/
instance instDecidableRelCyclooctaneChainFromOffsets (n : ℕ) (r : ℕ → Fin 8) :
    DecidableRel (cyclooctaneChainFromOffsets n r).Adj
  | (i, a), (j, b) => decidable_of_iff _ (cyclooctaneChainFromOffsets_adj n r i j a b).symm

/-- Base isomorphism identifying `cyclooctaneChainFromOffsets 1 r` with
`SimpleGraph.cycleGraph 8`. -/
def cyclooctaneChainFromOffsetsOneIso (r : ℕ → Fin 8) :
    cyclooctaneChainFromOffsets 1 r ≃g SimpleGraph.cycleGraph 8 where
  toFun v := v.2
  invFun x := (0, x)
  left_inv v := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [Equiv.coe_fn_mk, cyclooctaneChainFromOffsets_adj]
    have hij : i = j := Subsingleton.elim i j
    simp [hij]

/-- Forward evaluation of `cyclooctaneChainFromOffsetsOneIso r`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsOneIso_apply (r : ℕ → Fin 8) (v : Fin 1 × Fin 8) :
    cyclooctaneChainFromOffsetsOneIso r v = v.2 := by rfl

/-- Inverse evaluation of `cyclooctaneChainFromOffsetsOneIso r`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsOneIso_symm_apply (r : ℕ → Fin 8) (x : Fin 8) :
    (cyclooctaneChainFromOffsetsOneIso r).symm x = (0, x) := by rfl

/-- Embedding of a vertex `v : Fin n × Fin 8` of `COC_n` into `COC_{n+1}` via `Fin.castSucc`. -/
def prevChainVertex {n : ℕ} (v : Fin n × Fin 8) : Fin (n + 1) × Fin 8 :=
  (Fin.castSucc v.1, v.2)

/-- Definitional unfolding of `prevChainVertex`. -/
theorem prevChainVertex_def {n : ℕ} (v : Fin n × Fin 8) :
    prevChainVertex v = (Fin.castSucc v.1, v.2) := by rfl

/-- First coordinate of `prevChainVertex v`. -/
@[simp, grind =]
theorem prevChainVertex_fst {n : ℕ} (v : Fin n × Fin 8) :
    (prevChainVertex v).1 = Fin.castSucc v.1 := by rfl

/-- Second coordinate of `prevChainVertex v`. -/
@[simp, grind =]
theorem prevChainVertex_snd {n : ℕ} (v : Fin n × Fin 8) :
    (prevChainVertex v).2 = v.2 := by rfl

/-- Injectivity of `prevChainVertex`. -/
theorem prevChainVertex_injective {n : ℕ} : Function.Injective (@prevChainVertex n) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  have h1 : Fin.castSucc i₁ = Fin.castSucc i₂ := congrArg Prod.fst h
  have h2 : a₁ = a₂ := congrArg Prod.snd h
  exact Prod.ext (Fin.castSucc_injective n h1) h2

/-- Equality characterization for `prevChainVertex`. -/
@[simp, grind =]
theorem prevChainVertex_inj {n : ℕ} (u v : Fin n × Fin 8) :
    prevChainVertex u = prevChainVertex v ↔ u = v :=
  prevChainVertex_injective.eq_iff

/-- Embedding of a vertex `x : Fin 8` of the terminal octagon `O_{n+1}` into `COC_{n+1}` at
block index `Fin.last n`. -/
def terminalOctagonVertex (n : ℕ) (x : Fin 8) : Fin (n + 1) × Fin 8 := (Fin.last n, x)

/-- Definitional unfolding of `terminalOctagonVertex`. -/
theorem terminalOctagonVertex_def (n : ℕ) (x : Fin 8) :
    terminalOctagonVertex n x = (Fin.last n, x) := by rfl

/-- First coordinate of `terminalOctagonVertex n x`. -/
@[simp, grind =]
theorem terminalOctagonVertex_fst (n : ℕ) (x : Fin 8) :
    (terminalOctagonVertex n x).1 = Fin.last n := by rfl

/-- Second coordinate of `terminalOctagonVertex n x`. -/
@[simp, grind =]
theorem terminalOctagonVertex_snd (n : ℕ) (x : Fin 8) :
    (terminalOctagonVertex n x).2 = x := by rfl

/-- Equality characterization for `terminalOctagonVertex`. -/
@[simp, grind =]
theorem terminalOctagonVertex_inj (n : ℕ) (x y : Fin 8) :
    terminalOctagonVertex n x = terminalOctagonVertex n y ↔ x = y := by
  simp [terminalOctagonVertex]

/-- `prevChainVertex v` and `terminalOctagonVertex n x` are always distinct in
`Fin (n + 1) × Fin 8`. -/
@[simp]
theorem prevChainVertex_ne_terminalOctagonVertex {n : ℕ} (v : Fin n × Fin 8) (x : Fin 8) :
    prevChainVertex v ≠ terminalOctagonVertex n x := by
  intro h
  have h1 := congrArg (fun p : Fin (n + 1) × Fin 8 ↦ p.1.val) h
  simp only [prevChainVertex, terminalOctagonVertex, Fin.val_castSucc, Fin.val_last] at h1
  exact absurd h1 v.1.isLt.ne

private lemma succBridge_inl_inr_iff {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) (i : Fin n)
    (a x : Fin 8) :
    (i.val + 1 = n ∧ a = r (i.val + 1) ∧ x = 0) ↔
      (i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧ a = r n) ∧ x = 0 := by
  have hi_eq : i.val + 1 = n ↔ i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    rw [Fin.ext_iff]; simp only; omega
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  constructor
  · rintro ⟨hi, ha, hx⟩
    obtain rfl : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := hi_eq.mp hi
    exact ⟨⟨rfl, by simpa [hn_eq] using ha⟩, hx⟩
  · rintro ⟨⟨rfl, ha⟩, hx⟩
    exact ⟨hn_eq, by simpa [hn_eq] using ha, hx⟩

private def succBridgeToChain {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    bridgeAttach (cyclooctaneChainFromOffsets n r) (SimpleGraph.cycleGraph 8)
      (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) 0 ≃g cyclooctaneChainFromOffsets (n + 1) r where
  toFun
    | .inl v => prevChainVertex v
    | .inr x => terminalOctagonVertex n x
  invFun w := if h : w.1.val < n then .inl (⟨w.1.val, h⟩, w.2) else .inr w.2
  left_inv := by
    rintro (⟨i, a⟩ | x)
    · simp [prevChainVertex, i.isLt]
    · simp [terminalOctagonVertex]
  right_inv := by
    rintro ⟨i, x⟩
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte, prevChainVertex, Prod.mk.injEq, and_true]; exact Fin.ext rfl
    · have hin : i.val = n := by have := i.isLt; omega
      simp only [hi, ↓reduceDIte, terminalOctagonVertex, Prod.mk.injEq, and_true]
      exact Fin.ext hin.symm
  map_rel_iff' := by
    rintro (⟨i₁, a₁⟩ | x₁) (⟨i₂, a₂⟩ | x₂)
    · simp only [Equiv.coe_fn_mk, prevChainVertex, cyclooctaneChainFromOffsets_adj,
        bridgeAttach_adj_inl_inl, Fin.castSucc_inj, Fin.val_castSucc]
    · have hlt : ¬ n + 1 = i₁.val := by omega
      simp only [Equiv.coe_fn_mk, prevChainVertex, terminalOctagonVertex,
        cyclooctaneChainFromOffsets_adj, bridgeAttach_adj_inl_inr, Fin.val_castSucc, Fin.val_last,
        Fin.castSucc_ne_last, false_and, hlt, Prod.mk.injEq, false_or, or_false]
      exact succBridge_inl_inr_iff hn r i₁ a₁ x₂
    · have hlt : ¬ n + 1 = i₂.val := by omega
      simp only [Equiv.coe_fn_mk, terminalOctagonVertex, prevChainVertex,
        cyclooctaneChainFromOffsets_adj, bridgeAttach_adj_inr_inl, Fin.val_last, Fin.val_castSucc,
        (Fin.castSucc_ne_last i₂).symm, false_and, hlt, Prod.mk.injEq, false_or]
      exact succBridge_inl_inr_iff hn r i₂ a₂ x₁
    · have hne : ¬ n + 1 = n := by omega
      simp only [Equiv.coe_fn_mk, terminalOctagonVertex, cyclooctaneChainFromOffsets_adj,
        bridgeAttach_adj_inr_inr, Fin.val_last, hne, false_and, or_false, true_and]

/-- Inductive bridge-attachment isomorphism decomposing `cyclooctaneChainFromOffsets (n + 1) r`
as the disjoint union of `cyclooctaneChainFromOffsets n r` and `SimpleGraph.cycleGraph 8`
joined by a bridge between `(⟨n - 1, _⟩, r n)` and `0`. -/
def cyclooctaneChainFromOffsetsSuccIso {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    cyclooctaneChainFromOffsets (n + 1) r ≃g
      bridgeAttach (cyclooctaneChainFromOffsets n r) (SimpleGraph.cycleGraph 8)
        (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) 0 :=
  (succBridgeToChain hn r).symm

/-- Inverse evaluation on `.inl v` of `cyclooctaneChainFromOffsetsSuccIso`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsSuccIso_symm_inl {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8)
    (v : Fin n × Fin 8) :
    (cyclooctaneChainFromOffsetsSuccIso hn r).symm (.inl v) = prevChainVertex v := by rfl

/-- Inverse evaluation on `.inr x` of `cyclooctaneChainFromOffsetsSuccIso`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsSuccIso_symm_inr {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8)
    (x : Fin 8) :
    (cyclooctaneChainFromOffsetsSuccIso hn r).symm (.inr x) = terminalOctagonVertex n x := by rfl

/-- Forward evaluation on `prevChainVertex v` of `cyclooctaneChainFromOffsetsSuccIso`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsSuccIso_prevChainVertex {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8)
    (v : Fin n × Fin 8) :
    cyclooctaneChainFromOffsetsSuccIso hn r (prevChainVertex v) = .inl v :=
  (cyclooctaneChainFromOffsetsSuccIso hn r).apply_symm_apply (.inl v)

/-- Forward evaluation on `terminalOctagonVertex n x` of `cyclooctaneChainFromOffsetsSuccIso`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ → Fin 8) (x : Fin 8) :
    cyclooctaneChainFromOffsetsSuccIso hn r (terminalOctagonVertex n x) = .inr x :=
  (cyclooctaneChainFromOffsetsSuccIso hn r).apply_symm_apply (.inr x)

private def octagonFiberIso (r r' : ℕ → Fin 8) (i : ℕ) :
    SimpleGraph.cycleGraph 8 ≃g SimpleGraph.cycleGraph 8 :=
  if i = 0 then cycleGraphEightRotIso (r' 1 - r 1)
  else if r' (i + 1) = r (i + 1) then RelIso.refl _
  else cycleGraphEightNegIso

private lemma octagonFiberIso_zero_eq (r r' : ℕ → Fin 8) {i : ℕ} (hi : i ≠ 0) (x : Fin 8) :
    octagonFiberIso r r' i x = 0 ↔ x = 0 := by
  simp only [octagonFiberIso, hi, ↓reduceIte]
  split_ifs <;> simp

private lemma octagonFiberIso_attach_eq (r r' : ℕ → Fin 8)
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) (i : ℕ) (x : Fin 8) :
    octagonFiberIso r r' i x = r' (i + 1) ↔ x = r (i + 1) := by
  by_cases hi : i = 0
  · subst hi
    simp only [octagonFiberIso, ↓reduceIte, cycleGraphEightRotIso_apply, zero_add]
    constructor
    · intro h
      have h' : x + (r' 1 - r 1) - (r' 1 - r 1) = r' 1 - (r' 1 - r 1) :=
        congrArg (· - (r' 1 - r 1)) h
      simpa [add_sub_cancel_right, sub_sub_cancel] using h'
    · intro h; subst h; simp
  · have hk : 2 ≤ i + 1 := by omega
    simp only [octagonFiberIso, hi, ↓reduceIte]
    split_ifs with h
    · simp [h]
    · rcases hrr' (i + 1) hk with heq | hneg
      · exact absurd heq h
      · simp [hneg, neg_inj]

/-- Dihedral choice-symmetry isomorphism: `cyclooctaneChainFromOffsets n r` is isomorphic to
`cyclooctaneChainFromOffsets n r'` whenever `r' k = r k` or `r' k = -r k` for all `k ≥ 2`,
independently of `r 1` and `r' 1`. -/
def cyclooctaneChainFromOffsetsIso (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    cyclooctaneChainFromOffsets n r ≃g cyclooctaneChainFromOffsets n r' where
  toFun v := (v.1, octagonFiberIso r r' v.1.val v.2)
  invFun v := (v.1, (octagonFiberIso r r' v.1.val).symm v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [Equiv.coe_fn_mk, cyclooctaneChainFromOffsets_adj]
    refine or_congr ?_ (or_congr ?_ ?_)
    · refine and_congr_right fun hij ↦ ?_
      subst hij
      exact (octagonFiberIso r r' i.val).map_rel_iff
    · refine and_congr_right fun hij ↦ and_congr ?_ ?_
      · exact octagonFiberIso_attach_eq r r' hrr' i.val a
      · exact octagonFiberIso_zero_eq r r' (by omega) b
    · refine and_congr_right fun hij ↦ and_congr ?_ ?_
      · exact octagonFiberIso_attach_eq r r' hrr' j.val b
      · exact octagonFiberIso_zero_eq r r' (by omega) a

/-- First-coordinate preservation of `cyclooctaneChainFromOffsetsIso`. -/
@[simp, grind =]
theorem cyclooctaneChainFromOffsetsIso_fst (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) (v : Fin n × Fin 8) :
    (cyclooctaneChainFromOffsetsIso n hrr' v).1 = v.1 := by rfl

/-- `cyclooctaneChainFromOffsetsIso` maps the canonical `n`-th attachment vertex
`(⟨n - 1, _⟩, r n)` to `(⟨n - 1, _⟩, r' n)` whenever `1 ≤ n`. -/
theorem cyclooctaneChainFromOffsetsIso_attach {n : ℕ} (hn : 1 ≤ n) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    cyclooctaneChainFromOffsetsIso n hrr' (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) =
      (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r' n) := by
  refine Prod.ext rfl ?_
  change octagonFiberIso r r' (n - 1) (r n) = r' n
  have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  simpa [h1] using (octagonFiberIso_attach_eq r r' hrr' (n - 1) (r n)).mpr (by rw [h1])

/-- Dihedral choice-symmetry invariance of `gutmanIndex` for `cyclooctaneChainFromOffsets`. -/
theorem gutmanIndex_cyclooctaneChainFromOffsets_eq (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    gutmanIndex (cyclooctaneChainFromOffsets n r) =
      gutmanIndex (cyclooctaneChainFromOffsets n r') :=
  gutmanIndex_iso (cyclooctaneChainFromOffsetsIso n hrr')

/-- Dihedral choice-symmetry invariance of `schultzIndex` for `cyclooctaneChainFromOffsets`. -/
theorem schultzIndex_cyclooctaneChainFromOffsets_eq (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    schultzIndex (cyclooctaneChainFromOffsets n r) =
      schultzIndex (cyclooctaneChainFromOffsets n r') :=
  schultzIndex_iso (cyclooctaneChainFromOffsetsIso n hrr')

/-- Dihedral choice-symmetry invariance of `kirchhoffIndex` for `cyclooctaneChainFromOffsets`. -/
theorem kirchhoffIndex_cyclooctaneChainFromOffsets_eq (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    kirchhoffIndex (cyclooctaneChainFromOffsets n r) =
      kirchhoffIndex (cyclooctaneChainFromOffsets n r') :=
  kirchhoffIndex_iso (cyclooctaneChainFromOffsetsIso n hrr')

/-- Dihedral choice-symmetry invariance of `mulDegreeKirchhoffIndex` for
`cyclooctaneChainFromOffsets`. -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_eq (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets n r) =
      mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets n r') :=
  mulDegreeKirchhoffIndex_iso (cyclooctaneChainFromOffsetsIso n hrr')

/-- Dihedral choice-symmetry invariance of `addDegreeKirchhoffIndex` for
`cyclooctaneChainFromOffsets`. -/
theorem addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_eq (n : ℕ) {r r' : ℕ → Fin 8}
    (hrr' : ∀ k, 2 ≤ k → r' k = r k ∨ r' k = -r k) :
    addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets n r) =
      addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets n r') :=
  addDegreeKirchhoffIndex_iso (cyclooctaneChainFromOffsetsIso n hrr')

end FromOffsets

/-! ### 2. Canonical Random Cyclooctane Chain and Combinatorial Counts -/

section RandomChain

/-- Canonical attachment-vertex offset in `Fin 8` corresponding to attachment types
`1, 2, 3, 4` (`x_2, x_3, x_4, x_5` when `x_1 = 0`). -/
def choiceOffset : Fin 4 → Fin 8
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4

/-- Definitional unfolding of `choiceOffset`. -/
theorem choiceOffset_def (c : Fin 4) :
    choiceOffset c = match c with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 := by rfl

/-- Evaluation of `choiceOffset` at `0 : Fin 4`. -/
@[simp, grind =] theorem choiceOffset_zero : choiceOffset 0 = 1 := by rfl
/-- Evaluation of `choiceOffset` at `1 : Fin 4`. -/
@[simp, grind =] theorem choiceOffset_one : choiceOffset 1 = 2 := by rfl
/-- Evaluation of `choiceOffset` at `2 : Fin 4`. -/
@[simp, grind =] theorem choiceOffset_two : choiceOffset 2 = 3 := by rfl
/-- Evaluation of `choiceOffset` at `3 : Fin 4`. -/
@[simp, grind =] theorem choiceOffset_three : choiceOffset 3 = 4 := by rfl

/-- Shortest-path distance from `0` to `choiceOffset c` on `SimpleGraph.cycleGraph 8`. -/
@[grind =]
theorem dist_cycleGraph_eight_zero_choiceOffset (c : Fin 4) :
    (SimpleGraph.cycleGraph 8).dist 0 (choiceOffset c) = c.val + 1 := by
  rw [dist_cycleGraph_eight_zero]
  fin_cases c <;> decide

/-- Unit effective resistance from `0` to `choiceOffset c` on `SimpleGraph.cycleGraph 8`. -/
theorem effectiveResistance_cycleGraph_eight_zero_choiceOffset (c : Fin 4) :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset c) =
      match c with | 0 => 7 / 8 | 1 => 3 / 2 | 2 => 15 / 8 | 3 => 2 := by
  fin_cases c <;> simp [effectiveResistance_cycleGraph_eight_zero] <;> norm_num

/-- Unit effective resistance from `0` to `choiceOffset 0` on `SimpleGraph.cycleGraph 8`. -/
@[grind =]
theorem effectiveResistance_cycleGraph_eight_zero_choiceOffset_zero :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset 0) = 7 / 8 :=
  effectiveResistance_cycleGraph_eight_zero_choiceOffset 0

/-- Unit effective resistance from `0` to `choiceOffset 1` on `SimpleGraph.cycleGraph 8`. -/
@[grind =]
theorem effectiveResistance_cycleGraph_eight_zero_choiceOffset_one :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset 1) = 3 / 2 :=
  effectiveResistance_cycleGraph_eight_zero_choiceOffset 1

/-- Unit effective resistance from `0` to `choiceOffset 2` on `SimpleGraph.cycleGraph 8`. -/
@[grind =]
theorem effectiveResistance_cycleGraph_eight_zero_choiceOffset_two :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset 2) = 15 / 8 :=
  effectiveResistance_cycleGraph_eight_zero_choiceOffset 2

/-- Unit effective resistance from `0` to `choiceOffset 3` on `SimpleGraph.cycleGraph 8`. -/
@[grind =]
theorem effectiveResistance_cycleGraph_eight_zero_choiceOffset_three :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset 3) = 2 :=
  effectiveResistance_cycleGraph_eight_zero_choiceOffset 3

/-- Offset sequence `ℕ → Fin 8` induced by a random attachment-choice process `ξ : ℕ → Ω → Fin 4`
at sample `ω : Ω` (`r 0 = 1`, `r 1 = 1`, and `r k = choiceOffset (ξ k ω)` for `k ≥ 2`). -/
def chainOffsets {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) : ℕ → Fin 8
  | 0 => 1
  | 1 => 1
  | k + 2 => choiceOffset (ξ (k + 2) ω)

/-- Definitional unfolding of `chainOffsets`. -/
theorem chainOffsets_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) (k : ℕ) :
    chainOffsets ξ ω k =
      match k with | 0 => 1 | 1 => 1 | k + 2 => choiceOffset (ξ (k + 2) ω) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Value of `chainOffsets ξ ω` at `0`. -/
@[simp, grind =]
theorem chainOffsets_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    chainOffsets ξ ω 0 = 1 := by rfl

/-- Value of `chainOffsets ξ ω` at `1`. -/
@[simp, grind =]
theorem chainOffsets_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    chainOffsets ξ ω 1 = 1 := by rfl

/-- Value of `chainOffsets ξ ω` at any `k ≥ 2`. -/
@[simp, grind =]
theorem chainOffsets_of_two_le {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) {k : ℕ} (hk : 2 ≤ k) :
    chainOffsets ξ ω k = choiceOffset (ξ k ω) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rfl

/-- Canonical random cyclooctane chain `COC_n(ω)` on `Fin n × Fin 8` determined by step-choice
sequence `ξ : ℕ → Ω → Fin 4`. -/
def cyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    SimpleGraph (Fin n × Fin 8) :=
  cyclooctaneChainFromOffsets n (chainOffsets ξ ω)

/-- Definitional unfolding of `cyclooctaneChain`. -/
theorem cyclooctaneChain_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    cyclooctaneChain ξ n ω = cyclooctaneChainFromOffsets n (chainOffsets ξ ω) := by rfl

/-- Decidable adjacency instance for `cyclooctaneChain`. -/
instance instDecidableRelCyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    DecidableRel (cyclooctaneChain ξ n ω).Adj
  | (i, a), (j, b) =>
    decidable_of_iff ((cyclooctaneChainFromOffsets n (chainOffsets ξ ω)).Adj (i, a) (j, b))
      (by rw [cyclooctaneChain_def])

private def cyclooctaneChainEqvIso {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    cyclooctaneChain ξ n ω ≃g cyclooctaneChainFromOffsets n (chainOffsets ξ ω) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rw [cyclooctaneChain_def]; exact Iff.rfl

/-- Base isomorphism identifying `cyclooctaneChain ξ 1 ω` with `SimpleGraph.cycleGraph 8`. -/
def cyclooctaneChainOneIso {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    cyclooctaneChain ξ 1 ω ≃g SimpleGraph.cycleGraph 8 :=
  cyclooctaneChainFromOffsetsOneIso (chainOffsets ξ ω)

/-- Canonical attachment vertex `u_n` of `cyclooctaneChain ξ n ω` for `1 ≤ n`. -/
def attachVertex {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    Fin n × Fin 8 :=
  (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, chainOffsets ξ ω n)

/-- Definitional unfolding of `attachVertex`. -/
theorem attachVertex_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    attachVertex ξ n hn ω = (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, chainOffsets ξ ω n) := by rfl

/-- Inductive bridge-attachment isomorphism decomposing `cyclooctaneChain ξ (n + 1) ω` via
`attachVertex ξ n hn ω`. -/
def cyclooctaneChainSuccIso {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    cyclooctaneChain ξ (n + 1) ω ≃g
      bridgeAttach (cyclooctaneChain ξ n ω) (SimpleGraph.cycleGraph 8)
        (attachVertex ξ n hn ω) 0 :=
  cyclooctaneChainFromOffsetsSuccIso hn (chainOffsets ξ ω)

/-- Vertex count of `cyclooctaneChain`: `|V(COC_n)| = 8 * n`. -/
theorem card_verts_cyclooctaneChain (n : ℕ) : Fintype.card (Fin n × Fin 8) = 8 * n := by
  simp [Fintype.card_prod, Nat.mul_comm]

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.Connected) : G.Connected where
  preconnected x y := by
    simpa [e.symm_apply_apply] using (hH.preconnected (e x) (e y)).map e.symm.toHom
  nonempty := ⟨e.symm hH.nonempty.some⟩

/-- Connectivity of `cyclooctaneChainFromOffsets n r` for all `1 ≤ n`. -/
theorem connected_cyclooctaneChainFromOffsets {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    (cyclooctaneChainFromOffsets n r).Connected := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · exact connected_of_iso (cyclooctaneChainFromOffsetsOneIso r) connected_cycleGraph_eight
  · exact connected_of_iso (cyclooctaneChainFromOffsetsSuccIso hm r)
      (connected_bridgeAttach ih connected_cycleGraph_eight _ _)

/-- Connectivity of `cyclooctaneChain ξ n ω` for all `1 ≤ n`. -/
theorem connected_cyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) : (cyclooctaneChain ξ n ω).Connected :=
  connected_cyclooctaneChainFromOffsets hn (chainOffsets ξ ω)

private lemma degree_iso_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : G.degree v = H.degree (e v) := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  have heq : H.neighborSet (e v) = (e : V → W) '' G.neighborSet v := by
    ext y
    exact ⟨fun h ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa [SimpleGraph.mem_neighborSet] using h),
        e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_rel_iff.mpr hx⟩
  rw [heq, Set.ncard_image_of_injective _ e.injective]

private lemma card_edgeFinset_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = ∑ w : W, H.degree w :=
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ degree_iso_eq e v
  omega

/-- Edge count of `cyclooctaneChainFromOffsets n r` for `1 ≤ n`: `|E(COC_n)| = 9 * n - 1`. -/
theorem card_edgeFinset_cyclooctaneChainFromOffsets {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    (cyclooctaneChainFromOffsets n r).edgeFinset.card = 9 * n - 1 := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · rw [card_edgeFinset_iso (cyclooctaneChainFromOffsetsOneIso r),
      card_edgeFinset_cycleGraph_eight]
  · rw [card_edgeFinset_iso (cyclooctaneChainFromOffsetsSuccIso hm r),
      card_edgeFinset_bridgeAttach, card_edgeFinset_cycleGraph_eight, ih]
    omega

/-- Edge count of `cyclooctaneChain ξ n ω` for `1 ≤ n`: `|E(COC_n)| = 9 * n - 1`. -/
theorem card_edgeFinset_cyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) : (cyclooctaneChain ξ n ω).edgeFinset.card = 9 * n - 1 := by
  rw [card_edgeFinset_iso (cyclooctaneChainEqvIso ξ n ω)]
  exact card_edgeFinset_cyclooctaneChainFromOffsets hn (chainOffsets ξ ω)

/-- Total vertex degree sum of `cyclooctaneChainFromOffsets n r` (`1 ≤ n`) in `degree` form. -/
theorem sum_degree_cyclooctaneChainFromOffsets {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    (∑ v : Fin n × Fin 8, ((cyclooctaneChainFromOffsets n r).degree v : ℝ)) =
      18 * (n : ℝ) - 2 := by
  have hsum := (cyclooctaneChainFromOffsets n r).sum_degrees_eq_twice_card_edges
  rw [card_edgeFinset_cyclooctaneChainFromOffsets hn r] at hsum
  have hcast : ((∑ v : Fin n × Fin 8, (cyclooctaneChainFromOffsets n r).degree v : ℕ) : ℝ) =
      ((2 * (9 * n - 1) : ℕ) : ℝ) := congrArg Nat.cast hsum
  rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
  push_cast at hcast
  linarith

/-- Total vertex degree sum of `cyclooctaneChainFromOffsets n r` (`1 ≤ n`) in `ncard` form. -/
theorem sum_ncard_neighborSet_cyclooctaneChainFromOffsets {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    (∑ v : Fin n × Fin 8, (((cyclooctaneChainFromOffsets n r).neighborSet v).ncard : ℝ)) =
      18 * (n : ℝ) - 2 := by
  simp_rw [SimpleGraph.ncard_neighborSet]
  exact sum_degree_cyclooctaneChainFromOffsets hn r

/-- Total vertex degree sum of `cyclooctaneChain ξ n ω` (`1 ≤ n`) in `degree` form. -/
theorem sum_degree_cyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    (∑ v : Fin n × Fin 8, ((cyclooctaneChain ξ n ω).degree v : ℝ)) = 18 * (n : ℝ) - 2 := by
  have hdeg : ∀ v : Fin n × Fin 8,
      ((cyclooctaneChain ξ n ω).degree v : ℝ) =
        ((cyclooctaneChainFromOffsets n (chainOffsets ξ ω)).degree v : ℝ) := fun v ↦
    congrArg Nat.cast (degree_iso_eq (cyclooctaneChainEqvIso ξ n ω) v)
  simp_rw [hdeg]
  exact sum_degree_cyclooctaneChainFromOffsets hn (chainOffsets ξ ω)

/-- Total vertex degree sum of `cyclooctaneChain ξ n ω` (`1 ≤ n`) in `ncard` form. -/
theorem sum_ncard_neighborSet_cyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    (∑ v : Fin n × Fin 8, (((cyclooctaneChain ξ n ω).neighborSet v).ncard : ℝ)) =
      18 * (n : ℝ) - 2 := by
  simp_rw [SimpleGraph.ncard_neighborSet]
  exact sum_degree_cyclooctaneChain ξ hn ω

/-- Subgraph degree sum over `COC_n` inside `COC_{n+1}` for `1 ≤ n`:
`∑ v ∈ V_{COC_n}, deg_{COC_{n+1}}(prevChainVertex v) = 18 n - 1`. -/
theorem sum_degree_prevChainVertex_cyclooctaneChainFromOffsets {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ → Fin 8) :
    (∑ v : Fin n × Fin 8,
        ((cyclooctaneChainFromOffsets (n + 1) r).degree (prevChainVertex v) : ℝ)) =
      18 * (n : ℝ) - 1 := by
  have hdeg : ∀ v : Fin n × Fin 8,
      ((cyclooctaneChainFromOffsets (n + 1) r).degree (prevChainVertex v) : ℝ) =
        ((cyclooctaneChainFromOffsets n r).degree v : ℝ) +
          if v = (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) then (1 : ℝ) else 0 := by
    intro v
    rw [degree_iso_eq (cyclooctaneChainFromOffsetsSuccIso hn r) (prevChainVertex v),
      cyclooctaneChainFromOffsetsSuccIso_prevChainVertex, degree_bridgeAttach_inl]
    split_ifs <;> simp
  simp_rw [hdeg, Finset.sum_add_distrib, sum_degree_cyclooctaneChainFromOffsets hn r]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Subgraph degree sum over `COC_n` inside `cyclooctaneChain ξ (n + 1) ω` for `1 ≤ n`. -/
theorem sum_degree_prevChainVertex_cyclooctaneChain {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    (∑ v : Fin n × Fin 8, ((cyclooctaneChain ξ (n + 1) ω).degree (prevChainVertex v) : ℝ)) =
      18 * (n : ℝ) - 1 := by
  have hdeg : ∀ v : Fin n × Fin 8,
      ((cyclooctaneChain ξ (n + 1) ω).degree (prevChainVertex v) : ℝ) =
        ((cyclooctaneChainFromOffsets (n + 1) (chainOffsets ξ ω)).degree
          (prevChainVertex v) : ℝ) := fun v ↦
    congrArg Nat.cast (degree_iso_eq (cyclooctaneChainEqvIso ξ (n + 1) ω) (prevChainVertex v))
  simp_rw [hdeg]
  exact sum_degree_prevChainVertex_cyclooctaneChainFromOffsets hn (chainOffsets ξ ω)

/-- Subgraph degree sum over `COC_{n-1}` inside `COC_n` for `2 ≤ n`:
`∑ v ∈ V_{COC_{n-1}}, deg_{COC_n}(v) = 18 n - 19`. -/
theorem sum_degree_cast_cyclooctaneChainFromOffsets {n : ℕ} (hn : 2 ≤ n) (r : ℕ → Fin 8) :
    (∑ v : Fin (n - 1) × Fin 8,
        ((cyclooctaneChainFromOffsets n r).degree
          (Fin.cast (Nat.sub_add_cancel (le_trans one_le_two hn)) (Fin.castSucc v.1),
            v.2) : ℝ)) =
      18 * (n : ℝ) - 19 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (le_trans one_le_two hn)).symm⟩
  have hm : 1 ≤ m := by omega
  let e : Fin (m + 1 - 1) × Fin 8 ≃ Fin m × Fin 8 :=
    Equiv.prodCongr (finCongr (by simp)) (Equiv.refl (Fin 8))
  have hcast : ∀ v : Fin (m + 1 - 1) × Fin 8,
      ((cyclooctaneChainFromOffsets (m + 1) r).degree
        (Fin.cast (Nat.sub_add_cancel (le_trans one_le_two hn)) (Fin.castSucc v.1), v.2) : ℝ) =
        ((cyclooctaneChainFromOffsets (m + 1) r).degree (prevChainVertex (e v)) : ℝ) := by
    intro v
    have hpt : (Fin.cast (Nat.sub_add_cancel (le_trans one_le_two hn)) (Fin.castSucc v.1), v.2) =
        prevChainVertex (e v) :=
      Prod.ext (Fin.ext (by simp [e, prevChainVertex])) rfl
    rw [hpt]
  simp_rw [hcast]
  rw [Fintype.sum_equiv e _ (fun w ↦
      ((cyclooctaneChainFromOffsets (m + 1) r).degree (prevChainVertex w) : ℝ)) fun _ ↦ rfl]
  rw [sum_degree_prevChainVertex_cyclooctaneChainFromOffsets hm r]
  push_cast; ring

end RandomChain

/-! ### 3. Cross-Bridge Distances, Effective Resistances, and Rooted Sums -/

section RootedSums

/-- Shortest-path distance in `COC_{n+1}` between a vertex `prevChainVertex v` of `COC_n` and a
vertex `terminalOctagonVertex n x` of `O_{n+1}` (`1 ≤ n`). -/
theorem dist_prevChainVertex_terminalOctagonVertex {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8)
    (v : Fin n × Fin 8) (x : Fin 8) :
    (cyclooctaneChainFromOffsets (n + 1) r).dist
        (prevChainVertex v) (terminalOctagonVertex n x) =
      (cyclooctaneChainFromOffsets n r).dist v (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) + 1 +
        (SimpleGraph.cycleGraph 8).dist 0 x := by
  let e := cyclooctaneChainFromOffsetsSuccIso hn r
  rw [← e.dist_eq, cyclooctaneChainFromOffsetsSuccIso_prevChainVertex,
    cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
    dist_bridgeAttach_inl_inr (connected_cyclooctaneChainFromOffsets hn r)
      connected_cycleGraph_eight]

/-- Degree-weighted distance sum over the terminal octagon `O_{n+1}` in `COC_{n+1}` from
`terminalOctagonVertex n x` (`1 ≤ n`). -/
theorem sum_terminalOctagon_degree_mul_dist {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) (x : Fin 8) :
    (∑ y : Fin 8,
        ((cyclooctaneChainFromOffsets (n + 1) r).degree (terminalOctagonVertex n y) : ℝ) *
          ((cyclooctaneChainFromOffsets (n + 1) r).dist
            (terminalOctagonVertex n x) (terminalOctagonVertex n y) : ℝ)) =
      32 + ((SimpleGraph.cycleGraph 8).dist 0 x : ℝ) := by
  let e := cyclooctaneChainFromOffsetsSuccIso hn r
  have hterm : ∀ y : Fin 8,
      ((cyclooctaneChainFromOffsets (n + 1) r).degree (terminalOctagonVertex n y) : ℝ) *
        ((cyclooctaneChainFromOffsets (n + 1) r).dist
          (terminalOctagonVertex n x) (terminalOctagonVertex n y) : ℝ) =
        ((2 : ℝ) + if y = 0 then 1 else 0) * ((SimpleGraph.cycleGraph 8).dist x y : ℝ) := by
    intro y
    rw [degree_iso_eq e (terminalOctagonVertex n y),
      cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex, degree_bridgeAttach_inr,
      degree_cycleGraph_eight, ← e.dist_eq,
      cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
      cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
      dist_bridgeAttach_inr connected_cycleGraph_eight]
    split_ifs <;> norm_num
  simp_rw [hterm]
  exact sum_terminalOctagon_deg_mul_dist x

/-- Unit effective resistance in `COC_{n+1}` between a vertex `prevChainVertex v` of `COC_n` and a
vertex `terminalOctagonVertex n x` of `O_{n+1}` (`1 ≤ n`). -/
theorem effectiveResistance_prevChainVertex_terminalOctagonVertex {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ → Fin 8) (v : Fin n × Fin 8) (x : Fin 8) :
    (cyclooctaneChainFromOffsets (n + 1) r).effectiveResistance 1
        (prevChainVertex v) (terminalOctagonVertex n x) =
      (cyclooctaneChainFromOffsets n r).effectiveResistance 1
          v (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) + 1 +
        (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 x := by
  let e := cyclooctaneChainFromOffsetsSuccIso hn r
  rw [← SimpleGraph.effectiveResistance_map_iso e 1 (prevChainVertex v) (terminalOctagonVertex n x),
    cyclooctaneChainFromOffsetsSuccIso_prevChainVertex,
    cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
    effectiveResistance_bridgeAttach_inl_inr (connected_cyclooctaneChainFromOffsets hn r)
      connected_cycleGraph_eight]

/-- Degree-weighted effective-resistance sum over the terminal octagon `O_{n+1}` in `COC_{n+1}`
from `terminalOctagonVertex n x` (`1 ≤ n`). -/
theorem sum_terminalOctagon_degree_mul_effectiveResistance {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8)
    (x : Fin 8) :
    (∑ y : Fin 8,
        ((cyclooctaneChainFromOffsets (n + 1) r).degree (terminalOctagonVertex n y) : ℝ) *
          (cyclooctaneChainFromOffsets (n + 1) r).effectiveResistance 1
            (terminalOctagonVertex n x) (terminalOctagonVertex n y)) =
      21 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 x := by
  let e := cyclooctaneChainFromOffsetsSuccIso hn r
  have hterm : ∀ y : Fin 8,
      ((cyclooctaneChainFromOffsets (n + 1) r).degree (terminalOctagonVertex n y) : ℝ) *
        (cyclooctaneChainFromOffsets (n + 1) r).effectiveResistance 1
          (terminalOctagonVertex n x) (terminalOctagonVertex n y) =
        ((2 : ℝ) + if y = 0 then 1 else 0) *
          (SimpleGraph.cycleGraph 8).effectiveResistance 1 x y := by
    intro y
    rw [degree_iso_eq e (terminalOctagonVertex n y),
      cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex, degree_bridgeAttach_inr,
      degree_cycleGraph_eight,
      ← SimpleGraph.effectiveResistance_map_iso e 1 (terminalOctagonVertex n x)
        (terminalOctagonVertex n y),
      cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
      cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
      effectiveResistance_bridgeAttach_inr connected_cycleGraph_eight]
    split_ifs <;> norm_num
  simp_rw [hterm]
  exact sum_terminalOctagon_deg_mul_effectiveResistance x

/-- Rooted degree-weighted distance sum `∑ v, deg(v) * dist(v, u_n)` at the attachment vertex
`u_n = (⟨n - 1, _⟩, r n)` of `cyclooctaneChainFromOffsets n r` (`0` when `n = 0`). -/
noncomputable def rootedDegDistSum : ℕ → (ℕ → Fin 8) → ℝ
  | 0, _ => 0
  | m + 1, r =>
    ∑ v : Fin (m + 1) × Fin 8,
      (((cyclooctaneChainFromOffsets (m + 1) r).neighborSet v).ncard : ℝ) *
        ((cyclooctaneChainFromOffsets (m + 1) r).dist v (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) : ℝ)

/-- Definitional unfolding of `rootedDegDistSum`. -/
theorem rootedDegDistSum_def (n : ℕ) (r : ℕ → Fin 8) :
    rootedDegDistSum n r =
      match n with
      | 0 => 0
      | m + 1 =>
        ∑ v : Fin (m + 1) × Fin 8,
          (((cyclooctaneChainFromOffsets (m + 1) r).neighborSet v).ncard : ℝ) *
            ((cyclooctaneChainFromOffsets (m + 1) r).dist v
              (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) : ℝ) := by
  cases n <;> rfl

/-- `rootedDegDistSum 0 r = 0`. -/
@[simp, grind =]
theorem rootedDegDistSum_zero (r : ℕ → Fin 8) : rootedDegDistSum 0 r = 0 := by rfl

/-- Sum expression for `rootedDegDistSum n r` when `1 ≤ n` (`ncard` form). -/
theorem rootedDegDistSum_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    rootedDegDistSum n r =
      ∑ v : Fin n × Fin 8,
        (((cyclooctaneChainFromOffsets n r).neighborSet v).ncard : ℝ) *
          ((cyclooctaneChainFromOffsets n r).dist v
            (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rfl

/-- Sum expression for `rootedDegDistSum n r` when `1 ≤ n` (`degree` form). -/
theorem rootedDegDistSum_eq_sum_degree {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    rootedDegDistSum n r =
      ∑ v : Fin n × Fin 8,
        ((cyclooctaneChainFromOffsets n r).degree v : ℝ) *
          ((cyclooctaneChainFromOffsets n r).dist v
            (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) : ℝ) := by
  rw [rootedDegDistSum_eq_sum hn r]
  simp_rw [SimpleGraph.ncard_neighborSet]

/-- Rooted distance sum `dis(u_n | COC_n) = ∑ v, dist(v, u_n)` at the attachment vertex
`u_n = (⟨n - 1, _⟩, r n)` of `cyclooctaneChainFromOffsets n r` (`0` when `n = 0`). -/
noncomputable def rootedDistSum : ℕ → (ℕ → Fin 8) → ℝ
  | 0, _ => 0
  | m + 1, r =>
    ∑ v : Fin (m + 1) × Fin 8,
      ((cyclooctaneChainFromOffsets (m + 1) r).dist v (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) : ℝ)

/-- Definitional unfolding of `rootedDistSum`. -/
theorem rootedDistSum_def (n : ℕ) (r : ℕ → Fin 8) :
    rootedDistSum n r =
      match n with
      | 0 => 0
      | m + 1 =>
        ∑ v : Fin (m + 1) × Fin 8,
          ((cyclooctaneChainFromOffsets (m + 1) r).dist v
            (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) : ℝ) := by
  cases n <;> rfl

/-- `rootedDistSum 0 r = 0`. -/
@[simp, grind =]
theorem rootedDistSum_zero (r : ℕ → Fin 8) : rootedDistSum 0 r = 0 := by rfl

/-- Sum expression for `rootedDistSum n r` when `1 ≤ n`. -/
theorem rootedDistSum_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    rootedDistSum n r =
      ∑ v : Fin n × Fin 8,
        ((cyclooctaneChainFromOffsets n r).dist v
          (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rfl

/-- Rooted degree-weighted effective-resistance sum `∑ v, deg(v) * R_eff(v, u_n)` at the
attachment vertex `u_n = (⟨n - 1, _⟩, r n)` of `cyclooctaneChainFromOffsets n r` (`0` when `n = 0`).
-/
noncomputable def rootedDegResSum : ℕ → (ℕ → Fin 8) → ℝ
  | 0, _ => 0
  | m + 1, r =>
    ∑ v : Fin (m + 1) × Fin 8,
      (((cyclooctaneChainFromOffsets (m + 1) r).neighborSet v).ncard : ℝ) *
        (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 v
          (⟨m, Nat.lt_succ_self m⟩, r (m + 1))

/-- Definitional unfolding of `rootedDegResSum`. -/
theorem rootedDegResSum_def (n : ℕ) (r : ℕ → Fin 8) :
    rootedDegResSum n r =
      match n with
      | 0 => 0
      | m + 1 =>
        ∑ v : Fin (m + 1) × Fin 8,
          (((cyclooctaneChainFromOffsets (m + 1) r).neighborSet v).ncard : ℝ) *
            (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 v
              (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) := by
  cases n <;> rfl

/-- `rootedDegResSum 0 r = 0`. -/
@[simp, grind =]
theorem rootedDegResSum_zero (r : ℕ → Fin 8) : rootedDegResSum 0 r = 0 := by rfl

/-- Sum expression for `rootedDegResSum n r` when `1 ≤ n` (`ncard` form). -/
theorem rootedDegResSum_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    rootedDegResSum n r =
      ∑ v : Fin n × Fin 8,
        (((cyclooctaneChainFromOffsets n r).neighborSet v).ncard : ℝ) *
          (cyclooctaneChainFromOffsets n r).effectiveResistance 1 v
            (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rfl

/-- Sum expression for `rootedDegResSum n r` when `1 ≤ n` (`degree` form). -/
theorem rootedDegResSum_eq_sum_degree {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    rootedDegResSum n r =
      ∑ v : Fin n × Fin 8,
        ((cyclooctaneChainFromOffsets n r).degree v : ℝ) *
          (cyclooctaneChainFromOffsets n r).effectiveResistance 1 v
            (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) := by
  rw [rootedDegResSum_eq_sum hn r]
  simp_rw [SimpleGraph.ncard_neighborSet]

/-- Rooted effective-resistance sum `∑ v, R_eff(v, u_n)` at the attachment vertex
`u_n = (⟨n - 1, _⟩, r n)` of `cyclooctaneChainFromOffsets n r` (`0` when `n = 0`). -/
noncomputable def rootedResSum : ℕ → (ℕ → Fin 8) → ℝ
  | 0, _ => 0
  | m + 1, r =>
    ∑ v : Fin (m + 1) × Fin 8,
      (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 v
        (⟨m, Nat.lt_succ_self m⟩, r (m + 1))

/-- Definitional unfolding of `rootedResSum`. -/
theorem rootedResSum_def (n : ℕ) (r : ℕ → Fin 8) :
    rootedResSum n r =
      match n with
      | 0 => 0
      | m + 1 =>
        ∑ v : Fin (m + 1) × Fin 8,
          (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 v
            (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) := by
  cases n <;> rfl

/-- `rootedResSum 0 r = 0`. -/
@[simp, grind =]
theorem rootedResSum_zero (r : ℕ → Fin 8) : rootedResSum 0 r = 0 := by rfl

/-- Sum expression for `rootedResSum n r` when `1 ≤ n`. -/
theorem rootedResSum_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    rootedResSum n r =
      ∑ v : Fin n × Fin 8,
        (cyclooctaneChainFromOffsets n r).effectiveResistance 1 v
          (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, r n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rfl

private lemma sum_cyclooctaneChain_one_equiv (r : ℕ → Fin 8) (f : Fin 8 → ℝ) :
    (∑ v : Fin 1 × Fin 8, f (cyclooctaneChainFromOffsetsOneIso r v)) = ∑ x : Fin 8, f x :=
  Fintype.sum_equiv (cyclooctaneChainFromOffsetsOneIso r).toEquiv _ f fun _ ↦ rfl

/-- Base value `rootedDegDistSum 1 r = 32` for any offset sequence `r`. -/
theorem rootedDegDistSum_one (r : ℕ → Fin 8) : rootedDegDistSum 1 r = 32 := by
  rw [rootedDegDistSum_def]; dsimp only; simp_rw [SimpleGraph.ncard_neighborSet]
  let e := cyclooctaneChainFromOffsetsOneIso r
  have h0 : e (0, r 1) = r 1 := rfl
  have hterm : ∀ v : Fin 1 × Fin 8,
      ((cyclooctaneChainFromOffsets 1 r).degree v : ℝ) *
        ((cyclooctaneChainFromOffsets 1 r).dist v (⟨0, Nat.lt_succ_self 0⟩, r 1) : ℝ) =
        2 * ((SimpleGraph.cycleGraph 8).dist (r 1) (e v) : ℝ) := fun v ↦ by
    change ((cyclooctaneChainFromOffsets 1 r).degree v : ℝ) *
        ((cyclooctaneChainFromOffsets 1 r).dist v (0, r 1) : ℝ) = _
    rw [degree_iso_eq e v, degree_cycleGraph_eight, ← e.dist_eq, h0,
      (SimpleGraph.cycleGraph 8).dist_comm]
    norm_num
  simp_rw [hterm]
  rw [sum_cyclooctaneChain_one_equiv r
      (fun x : Fin 8 ↦ 2 * ((SimpleGraph.cycleGraph 8).dist (r 1) x : ℝ)),
    ← Finset.mul_sum, sum_dist_cycleGraph_eight]
  norm_num

/-- Base value `rootedDistSum 1 r = 16` for any offset sequence `r`. -/
theorem rootedDistSum_one (r : ℕ → Fin 8) : rootedDistSum 1 r = 16 := by
  rw [rootedDistSum_def]; dsimp only
  let e := cyclooctaneChainFromOffsetsOneIso r
  have h0 : e (0, r 1) = r 1 := rfl
  have hterm : ∀ v : Fin 1 × Fin 8,
      ((cyclooctaneChainFromOffsets 1 r).dist v (⟨0, Nat.lt_succ_self 0⟩, r 1) : ℝ) =
        ((SimpleGraph.cycleGraph 8).dist (r 1) (e v) : ℝ) := fun v ↦ by
    change ((cyclooctaneChainFromOffsets 1 r).dist v (0, r 1) : ℝ) = _
    rw [← e.dist_eq, h0, (SimpleGraph.cycleGraph 8).dist_comm]
  simp_rw [hterm]
  exact (sum_cyclooctaneChain_one_equiv r
    (fun x : Fin 8 ↦ ((SimpleGraph.cycleGraph 8).dist (r 1) x : ℝ))).trans
    (sum_dist_cycleGraph_eight (r 1))

/-- Base value `rootedDegResSum 1 r = 21` for any offset sequence `r`. -/
theorem rootedDegResSum_one (r : ℕ → Fin 8) : rootedDegResSum 1 r = 21 := by
  rw [rootedDegResSum_def]; dsimp only; simp_rw [SimpleGraph.ncard_neighborSet]
  let e := cyclooctaneChainFromOffsetsOneIso r
  have h0 : e (0, r 1) = r 1 := rfl
  have hterm : ∀ v : Fin 1 × Fin 8,
      ((cyclooctaneChainFromOffsets 1 r).degree v : ℝ) *
        (cyclooctaneChainFromOffsets 1 r).effectiveResistance 1 v
          (⟨0, Nat.lt_succ_self 0⟩, r 1) =
        2 * (SimpleGraph.cycleGraph 8).effectiveResistance 1 (r 1) (e v) := fun v ↦ by
    change ((cyclooctaneChainFromOffsets 1 r).degree v : ℝ) *
        (cyclooctaneChainFromOffsets 1 r).effectiveResistance 1 v (0, r 1) = _
    rw [degree_iso_eq e v, degree_cycleGraph_eight,
      ← SimpleGraph.effectiveResistance_map_iso e 1 v (0, r 1), h0,
      (SimpleGraph.cycleGraph 8).effectiveResistance_def,
      ((SimpleGraph.cycleGraph 8).resistorNetwork 1).effectiveResistance_symm,
      ← SimpleGraph.effectiveResistance_def]
    norm_num
  simp_rw [hterm]
  rw [sum_cyclooctaneChain_one_equiv r
    (fun x : Fin 8 ↦ 2 * (SimpleGraph.cycleGraph 8).effectiveResistance 1 (r 1) x),
    ← Finset.mul_sum, sum_effectiveResistance_cycleGraph_eight]
  norm_num

/-- Base value `rootedResSum 1 r = 21 / 2` for any offset sequence `r`. -/
theorem rootedResSum_one (r : ℕ → Fin 8) : rootedResSum 1 r = 21 / 2 := by
  rw [rootedResSum_def]; dsimp only
  let e := cyclooctaneChainFromOffsetsOneIso r
  have h0 : e (0, r 1) = r 1 := rfl
  have hterm : ∀ v : Fin 1 × Fin 8,
      (cyclooctaneChainFromOffsets 1 r).effectiveResistance 1 v
          (⟨0, Nat.lt_succ_self 0⟩, r 1) =
        (SimpleGraph.cycleGraph 8).effectiveResistance 1 (r 1) (e v) := fun v ↦ by
    change (cyclooctaneChainFromOffsets 1 r).effectiveResistance 1 v (0, r 1) = _
    rw [← SimpleGraph.effectiveResistance_map_iso e 1 v (0, r 1), h0,
      (SimpleGraph.cycleGraph 8).effectiveResistance_def,
      ((SimpleGraph.cycleGraph 8).resistorNetwork 1).effectiveResistance_symm,
      ← SimpleGraph.effectiveResistance_def]
  simp_rw [hterm]
  exact (sum_cyclooctaneChain_one_equiv r
    (fun x : Fin 8 ↦ (SimpleGraph.cycleGraph 8).effectiveResistance 1 (r 1) x)).trans
    (sum_effectiveResistance_cycleGraph_eight (r 1))

private lemma sum_cyclooctaneChain_succ {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8)
    (f : Fin (m + 1) × Fin 8 → ℝ) :
    (∑ w : Fin (m + 1) × Fin 8, f w) =
      (∑ v : Fin m × Fin 8, f (prevChainVertex v)) +
        ∑ y : Fin 8, f (terminalOctagonVertex m y) := by
  let e := cyclooctaneChainFromOffsetsSuccIso hm r
  rw [Fintype.sum_equiv e.toEquiv _ (fun z ↦ f (e.symm z)) fun w ↦ by simp,
    Fintype.sum_sum_type]
  rfl

private lemma rootedDegKernelSum_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8)
    (K : ∀ k : ℕ, (Fin k × Fin 8) → (Fin k × Fin 8) → ℝ)
    (K8 : Fin 8 → Fin 8 → ℝ)
    (hK_prev : ∀ v : Fin m × Fin 8,
      K (m + 1) (prevChainVertex v) (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
        K m v (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m) + (1 + K8 0 (r (m + 1))))
    (hK_self : K m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m)
      (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m) = 0)
    (hK_term : ∀ y : Fin 8,
      K (m + 1) (terminalOctagonVertex m y) (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
        K8 (r (m + 1)) y)
    (c8 : ℝ)
    (hc8 : (∑ y : Fin 8, ((cyclooctaneChainFromOffsets (m + 1) r).degree
        (terminalOctagonVertex m y) : ℝ) * K8 (r (m + 1)) y) = c8 + K8 0 (r (m + 1))) :
    (∑ w : Fin (m + 1) × Fin 8,
        ((cyclooctaneChainFromOffsets (m + 1) r).degree w : ℝ) *
          K (m + 1) w (⟨m, Nat.lt_succ_self m⟩, r (m + 1))) =
      (∑ v : Fin m × Fin 8,
          ((cyclooctaneChainFromOffsets m r).degree v : ℝ) *
            K m v (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m)) +
        (1 + K8 0 (r (m + 1))) * (18 * ((m + 1 : ℕ) : ℝ) - 19) +
        (c8 - 1 + (1 + K8 0 (r (m + 1)))) := by
  let u : Fin m × Fin 8 := (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m)
  let δ : ℝ := 1 + K8 0 (r (m + 1))
  let e := cyclooctaneChainFromOffsetsSuccIso hm r
  rw [sum_cyclooctaneChain_succ hm r]
  have hprev : ∀ v : Fin m × Fin 8,
      ((cyclooctaneChainFromOffsets (m + 1) r).degree (prevChainVertex v) : ℝ) *
        K (m + 1) (prevChainVertex v) (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
        ((cyclooctaneChainFromOffsets m r).degree v : ℝ) * K m v u +
          δ * ((cyclooctaneChainFromOffsets m r).degree v : ℝ) +
          if v = u then K m v u + δ else 0 := by
    intro v
    have hdeg : ((cyclooctaneChainFromOffsets (m + 1) r).degree (prevChainVertex v) : ℝ) =
        ((cyclooctaneChainFromOffsets m r).degree v : ℝ) + if v = u then 1 else 0 := by
      rw [degree_iso_eq e (prevChainVertex v), cyclooctaneChainFromOffsetsSuccIso_prevChainVertex,
        degree_bridgeAttach_inl]
      split_ifs <;> simp
    rw [hdeg, hK_prev v]
    split_ifs <;> ring
  simp_rw [hprev, hK_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hK_self, zero_add, sum_degree_cyclooctaneChainFromOffsets hm r, hc8]
  dsimp only [δ]
  push_cast; ring

private lemma rootedKernelSum_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8)
    (K : ∀ k : ℕ, (Fin k × Fin 8) → (Fin k × Fin 8) → ℝ)
    (K8 : Fin 8 → Fin 8 → ℝ)
    (hK_prev : ∀ v : Fin m × Fin 8,
      K (m + 1) (prevChainVertex v) (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
        K m v (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m) + (1 + K8 0 (r (m + 1))))
    (hK_term : ∀ y : Fin 8,
      K (m + 1) (terminalOctagonVertex m y) (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
        K8 (r (m + 1)) y)
    (S8 : ℝ) (hS8 : (∑ y : Fin 8, K8 (r (m + 1)) y) = S8) :
    (∑ w : Fin (m + 1) × Fin 8, K (m + 1) w (⟨m, Nat.lt_succ_self m⟩, r (m + 1))) =
      (∑ v : Fin m × Fin 8, K m v (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m)) +
        8 * (1 + K8 0 (r (m + 1))) * (((m + 1 : ℕ) : ℝ) - 1) + S8 := by
  rw [sum_cyclooctaneChain_succ hm r]
  simp_rw [hK_prev, hK_term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_verts_cyclooctaneChain, nsmul_eq_mul, hS8]
  push_cast; ring

private lemma dist_prev_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8) (v : Fin m × Fin 8) :
    ((cyclooctaneChainFromOffsets (m + 1) r).dist (prevChainVertex v)
        (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) : ℝ) =
      ((cyclooctaneChainFromOffsets m r).dist v (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m) : ℝ) +
        (1 + ((SimpleGraph.cycleGraph 8).dist 0 (r (m + 1)) : ℝ)) := by
  change ((cyclooctaneChainFromOffsets (m + 1) r).dist (prevChainVertex v)
      (terminalOctagonVertex m (r (m + 1))) : ℝ) = _
  rw [dist_prevChainVertex_terminalOctagonVertex hm r v (r (m + 1))]; push_cast; ring

private lemma dist_term_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8) (y : Fin 8) :
    ((cyclooctaneChainFromOffsets (m + 1) r).dist (terminalOctagonVertex m y)
        (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) : ℝ) =
      ((SimpleGraph.cycleGraph 8).dist (r (m + 1)) y : ℝ) := by
  let e := cyclooctaneChainFromOffsetsSuccIso hm r
  change ((cyclooctaneChainFromOffsets (m + 1) r).dist (terminalOctagonVertex m y)
      (terminalOctagonVertex m (r (m + 1))) : ℝ) = _
  rw [← e.dist_eq, cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
    cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
    dist_bridgeAttach_inr connected_cycleGraph_eight, (SimpleGraph.cycleGraph 8).dist_comm]

private lemma res_prev_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8) (v : Fin m × Fin 8) :
    (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 (prevChainVertex v)
        (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
      (cyclooctaneChainFromOffsets m r).effectiveResistance 1 v
          (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, r m) +
        (1 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (r (m + 1))) := by
  change (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 (prevChainVertex v)
      (terminalOctagonVertex m (r (m + 1))) = _
  rw [effectiveResistance_prevChainVertex_terminalOctagonVertex hm r v (r (m + 1))]; ring

private lemma res_term_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ → Fin 8) (y : Fin 8) :
    (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1 (terminalOctagonVertex m y)
        (⟨m, Nat.lt_succ_self m⟩, r (m + 1)) =
      (SimpleGraph.cycleGraph 8).effectiveResistance 1 (r (m + 1)) y := by
  let e := cyclooctaneChainFromOffsetsSuccIso hm r
  change (cyclooctaneChainFromOffsets (m + 1) r).effectiveResistance 1
      (terminalOctagonVertex m y) (terminalOctagonVertex m (r (m + 1))) = _
  rw [← SimpleGraph.effectiveResistance_map_iso e 1 (terminalOctagonVertex m y)
      (terminalOctagonVertex m (r (m + 1))),
    cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
    cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
    effectiveResistance_bridgeAttach_inr connected_cycleGraph_eight,
    (SimpleGraph.cycleGraph 8).effectiveResistance_def,
    ((SimpleGraph.cycleGraph 8).resistorNetwork 1).effectiveResistance_symm,
    ← SimpleGraph.effectiveResistance_def]

/-- One-step recurrence for `rootedDegDistSum n r` (`2 ≤ n`). -/
theorem rootedDegDistSum_step {n : ℕ} (hn : 2 ≤ n) (r : ℕ → Fin 8) :
    let d : ℝ := 1 + ((SimpleGraph.cycleGraph 8).dist 0 (r n) : ℝ)
    rootedDegDistSum n r =
      rootedDegDistSum (n - 1) r + d * (18 * (n : ℝ) - 19) + (31 + d) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (le_trans one_le_two hn)).symm⟩
  have hm : 1 ≤ m := by omega
  rw [rootedDegDistSum_def]; dsimp only; simp_rw [SimpleGraph.ncard_neighborSet]
  rw [rootedDegKernelSum_step hm r (fun k u v ↦ ((cyclooctaneChainFromOffsets k r).dist u v : ℝ))
    (fun a b ↦ ((SimpleGraph.cycleGraph 8).dist a b : ℝ)) (dist_prev_step hm r) (by simp)
    (dist_term_step hm r) 32 (by
      have h := sum_terminalOctagon_degree_mul_dist hm r (r (m + 1))
      simpa only [(cyclooctaneChainFromOffsets (m + 1) r).dist_comm,
        ← (cyclooctaneChainFromOffsetsSuccIso hm r).dist_eq,
        cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
        dist_bridgeAttach_inr connected_cycleGraph_eight,
        (SimpleGraph.cycleGraph 8).dist_comm] using h),
    ← rootedDegDistSum_eq_sum_degree hm r]
  simp only [Nat.add_sub_cancel]; ring

/-- One-step recurrence for `rootedDistSum n r` (`2 ≤ n`). -/
theorem rootedDistSum_step {n : ℕ} (hn : 2 ≤ n) (r : ℕ → Fin 8) :
    let d : ℝ := 1 + ((SimpleGraph.cycleGraph 8).dist 0 (r n) : ℝ)
    rootedDistSum n r =
      rootedDistSum (n - 1) r + 8 * d * ((n : ℝ) - 1) + 16 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (le_trans one_le_two hn)).symm⟩
  have hm : 1 ≤ m := by omega
  rw [rootedDistSum_def]; dsimp only
  rw [rootedKernelSum_step hm r (fun k u v ↦ ((cyclooctaneChainFromOffsets k r).dist u v : ℝ))
    (fun a b ↦ ((SimpleGraph.cycleGraph 8).dist a b : ℝ)) (dist_prev_step hm r)
    (dist_term_step hm r) 16 (sum_dist_cycleGraph_eight _), ← rootedDistSum_eq_sum hm r]
  simp only [Nat.add_sub_cancel]

/-- One-step recurrence for `rootedDegResSum n r` (`2 ≤ n`). -/
theorem rootedDegResSum_step {n : ℕ} (hn : 2 ≤ n) (r : ℕ → Fin 8) :
    let ρ : ℝ := 1 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (r n)
    rootedDegResSum n r =
      rootedDegResSum (n - 1) r + ρ * (18 * (n : ℝ) - 19) + (20 + ρ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (le_trans one_le_two hn)).symm⟩
  have hm : 1 ≤ m := by omega
  rw [rootedDegResSum_def]; dsimp only; simp_rw [SimpleGraph.ncard_neighborSet]
  rw [rootedDegKernelSum_step hm r
    (fun k u v ↦ (cyclooctaneChainFromOffsets k r).effectiveResistance 1 u v)
    ((SimpleGraph.cycleGraph 8).effectiveResistance 1) (res_prev_step hm r)
    (by rw [SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_self])
    (res_term_step hm r) 21 (by
      have h := sum_terminalOctagon_degree_mul_effectiveResistance hm r (r (m + 1))
      simpa only [← SimpleGraph.effectiveResistance_map_iso
          (cyclooctaneChainFromOffsetsSuccIso hm r) 1 _ _,
        cyclooctaneChainFromOffsetsSuccIso_terminalOctagonVertex,
        effectiveResistance_bridgeAttach_inr connected_cycleGraph_eight] using h),
    ← rootedDegResSum_eq_sum_degree hm r]
  simp only [Nat.add_sub_cancel]; ring

/-- One-step recurrence for `rootedResSum n r` (`2 ≤ n`). -/
theorem rootedResSum_step {n : ℕ} (hn : 2 ≤ n) (r : ℕ → Fin 8) :
    let ρ : ℝ := 1 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (r n)
    rootedResSum n r =
      rootedResSum (n - 1) r + 8 * ρ * ((n : ℝ) - 1) + 21 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (le_trans one_le_two hn)).symm⟩
  have hm : 1 ≤ m := by omega
  rw [rootedResSum_def]; dsimp only
  rw [rootedKernelSum_step hm r
    (fun k u v ↦ (cyclooctaneChainFromOffsets k r).effectiveResistance 1 u v)
    ((SimpleGraph.cycleGraph 8).effectiveResistance 1) (res_prev_step hm r)
    (res_term_step hm r) (21 / 2) (sum_effectiveResistance_cycleGraph_eight _),
    ← rootedResSum_eq_sum hm r]
  simp only [Nat.add_sub_cancel]

end RootedSums

/-! ### 4. One-Step Index Recurrences and Exact Base Values (`n = 0, 1, 2`) -/

section IndexRecurrences

/-- One-step Gutman index recurrence on `cyclooctaneChainFromOffsets` (`1 ≤ n`). -/
theorem gutmanIndex_cyclooctaneChainFromOffsets_succ {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    gutmanIndex (cyclooctaneChainFromOffsets (n + 1) r) =
      gutmanIndex (cyclooctaneChainFromOffsets n r) + 18 * rootedDegDistSum n r +
        882 * (n : ℝ) + 239 := by
  rw [gutmanIndex_iso (cyclooctaneChainFromOffsetsSuccIso hn r),
    gutmanIndex_bridgeAttach_cycleGraph_eight (connected_cyclooctaneChainFromOffsets hn r),
    ← rootedDegDistSum_eq_sum hn r, sum_ncard_neighborSet_cyclooctaneChainFromOffsets hn r]
  ring

/-- One-step Schultz index recurrence on `cyclooctaneChainFromOffsets` (`1 ≤ n`). -/
theorem schultzIndex_cyclooctaneChainFromOffsets_succ {n : ℕ} (hn : 1 ≤ n) (r : ℕ → Fin 8) :
    schultzIndex (cyclooctaneChainFromOffsets (n + 1) r) =
      schultzIndex (cyclooctaneChainFromOffsets n r) + 8 * rootedDegDistSum n r +
        18 * rootedDistSum n r + 824 * (n : ℝ) + 248 := by
  rw [schultzIndex_iso (cyclooctaneChainFromOffsetsSuccIso hn r),
    schultzIndex_bridgeAttach_cycleGraph_eight (connected_cyclooctaneChainFromOffsets hn r),
    ← rootedDegDistSum_eq_sum hn r, ← rootedDistSum_eq_sum hn r,
    sum_ncard_neighborSet_cyclooctaneChainFromOffsets hn r, card_verts_cyclooctaneChain]
  push_cast; ring

/-- One-step multiplicative degree-Kirchhoff index recurrence on `cyclooctaneChainFromOffsets`
(`1 ≤ n`). -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_succ {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ → Fin 8) :
    mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets (n + 1) r) =
      mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets n r) + 18 * rootedDegResSum n r +
        684 * (n : ℝ) + 151 := by
  rw [mulDegreeKirchhoffIndex_iso (cyclooctaneChainFromOffsetsSuccIso hn r),
    mulDegreeKirchhoffIndex_bridgeAttach_cycleGraph_eight
      (connected_cyclooctaneChainFromOffsets hn r),
    ← rootedDegResSum_eq_sum hn r, sum_ncard_neighborSet_cyclooctaneChainFromOffsets hn r]
  ring

/-- One-step additive degree-Kirchhoff index recurrence on `cyclooctaneChainFromOffsets`
(`1 ≤ n`). -/
theorem addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_succ {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ → Fin 8) :
    addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets (n + 1) r) =
      addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets n r) + 8 * rootedDegResSum n r +
        18 * rootedResSum n r + 637 * (n : ℝ) + 160 := by
  rw [addDegreeKirchhoffIndex_iso (cyclooctaneChainFromOffsetsSuccIso hn r),
    addDegreeKirchhoffIndex_bridgeAttach_cycleGraph_eight
      (connected_cyclooctaneChainFromOffsets hn r),
    ← rootedDegResSum_eq_sum hn r, ← rootedResSum_eq_sum hn r,
    sum_ncard_neighborSet_cyclooctaneChainFromOffsets hn r, card_verts_cyclooctaneChain]
  push_cast; ring

/-- One-step Gutman index recurrence on `cyclooctaneChain ξ n ω` (`1 ≤ n`). -/
theorem gutmanIndex_cyclooctaneChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    gutmanIndex (cyclooctaneChain ξ (n + 1) ω) =
      gutmanIndex (cyclooctaneChain ξ n ω) + 18 * rootedDegDistSum n (chainOffsets ξ ω) +
        882 * (n : ℝ) + 239 :=
  gutmanIndex_cyclooctaneChainFromOffsets_succ hn (chainOffsets ξ ω)

/-- One-step Schultz index recurrence on `cyclooctaneChain ξ n ω` (`1 ≤ n`). -/
theorem schultzIndex_cyclooctaneChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    schultzIndex (cyclooctaneChain ξ (n + 1) ω) =
      schultzIndex (cyclooctaneChain ξ n ω) + 8 * rootedDegDistSum n (chainOffsets ξ ω) +
        18 * rootedDistSum n (chainOffsets ξ ω) + 824 * (n : ℝ) + 248 :=
  schultzIndex_cyclooctaneChainFromOffsets_succ hn (chainOffsets ξ ω)

/-- One-step multiplicative degree-Kirchhoff index recurrence on `cyclooctaneChain ξ n ω`
(`1 ≤ n`). -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    mulDegreeKirchhoffIndex (cyclooctaneChain ξ (n + 1) ω) =
      mulDegreeKirchhoffIndex (cyclooctaneChain ξ n ω) +
        18 * rootedDegResSum n (chainOffsets ξ ω) + 684 * (n : ℝ) + 151 :=
  mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_succ hn (chainOffsets ξ ω)

/-- One-step additive degree-Kirchhoff index recurrence on `cyclooctaneChain ξ n ω` (`1 ≤ n`). -/
theorem addDegreeKirchhoffIndex_cyclooctaneChain_succ {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    addDegreeKirchhoffIndex (cyclooctaneChain ξ (n + 1) ω) =
      addDegreeKirchhoffIndex (cyclooctaneChain ξ n ω) +
        8 * rootedDegResSum n (chainOffsets ξ ω) + 18 * rootedResSum n (chainOffsets ξ ω) +
        637 * (n : ℝ) + 160 :=
  addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_succ hn (chainOffsets ξ ω)

/-- One-step recurrence for `rootedDegDistSum` along `chainOffsets ξ ω` (`2 ≤ n`). -/
theorem rootedDegDistSum_chainOffsets_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) :
    let d : ℝ := (ξ n ω).val + 2
    rootedDegDistSum n (chainOffsets ξ ω) =
      rootedDegDistSum (n - 1) (chainOffsets ξ ω) + d * (18 * (n : ℝ) - 19) + (31 + d) := by
  have h := rootedDegDistSum_step hn (chainOffsets ξ ω)
  dsimp only at h
  rw [chainOffsets_of_two_le ξ ω hn, dist_cycleGraph_eight_zero_choiceOffset] at h
  push_cast at h
  rw [h]; ring

/-- One-step recurrence for `rootedDistSum` along `chainOffsets ξ ω` (`2 ≤ n`). -/
theorem rootedDistSum_chainOffsets_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) :
    let d : ℝ := (ξ n ω).val + 2
    rootedDistSum n (chainOffsets ξ ω) =
      rootedDistSum (n - 1) (chainOffsets ξ ω) + 8 * d * ((n : ℝ) - 1) + 16 := by
  have h := rootedDistSum_step hn (chainOffsets ξ ω)
  dsimp only at h
  rw [chainOffsets_of_two_le ξ ω hn, dist_cycleGraph_eight_zero_choiceOffset] at h
  push_cast at h
  rw [h]; ring

/-- One-step recurrence for `rootedDegResSum` along `chainOffsets ξ ω` (`2 ≤ n`). -/
theorem rootedDegResSum_chainOffsets_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) :
    let ρ : ℝ := 1 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset (ξ n ω))
    rootedDegResSum n (chainOffsets ξ ω) =
      rootedDegResSum (n - 1) (chainOffsets ξ ω) + ρ * (18 * (n : ℝ) - 19) + (20 + ρ) := by
  have h := rootedDegResSum_step hn (chainOffsets ξ ω)
  dsimp only at h
  rwa [chainOffsets_of_two_le ξ ω hn] at h

/-- One-step recurrence for `rootedResSum` along `chainOffsets ξ ω` (`2 ≤ n`). -/
theorem rootedResSum_chainOffsets_step {Ω : Type*} (ξ : ℕ → Ω → Fin 4) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) :
    let ρ : ℝ := 1 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (choiceOffset (ξ n ω))
    rootedResSum n (chainOffsets ξ ω) =
      rootedResSum (n - 1) (chainOffsets ξ ω) + 8 * ρ * ((n : ℝ) - 1) + 21 / 2 := by
  have h := rootedResSum_step hn (chainOffsets ξ ω)
  dsimp only at h
  rwa [chainOffsets_of_two_le ξ ω hn] at h

/-- `gutmanIndex (cyclooctaneChainFromOffsets 0 r) = 0`. -/
@[simp, grind =] theorem gutmanIndex_cyclooctaneChainFromOffsets_zero (r : ℕ → Fin 8) :
    gutmanIndex (cyclooctaneChainFromOffsets 0 r) = 0 := by rw [gutmanIndex_def]; simp
/-- `schultzIndex (cyclooctaneChainFromOffsets 0 r) = 0`. -/
@[simp, grind =] theorem schultzIndex_cyclooctaneChainFromOffsets_zero (r : ℕ → Fin 8) :
    schultzIndex (cyclooctaneChainFromOffsets 0 r) = 0 := by rw [schultzIndex_def]; simp
/-- `kirchhoffIndex (cyclooctaneChainFromOffsets 0 r) = 0`. -/
@[simp, grind =] theorem kirchhoffIndex_cyclooctaneChainFromOffsets_zero (r : ℕ → Fin 8) :
    kirchhoffIndex (cyclooctaneChainFromOffsets 0 r) = 0 := by rw [kirchhoffIndex_def]; simp
/-- `mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 0 r) = 0`. -/
@[simp, grind =] theorem mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_zero (r : ℕ → Fin 8) :
    mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 0 r) = 0 := by
  rw [mulDegreeKirchhoffIndex_def]; simp
/-- `addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 0 r) = 0`. -/
@[simp, grind =] theorem addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_zero (r : ℕ → Fin 8) :
    addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 0 r) = 0 := by
  rw [addDegreeKirchhoffIndex_def]; simp

/-- Exact base value `gutmanIndex (cyclooctaneChainFromOffsets 1 r) = 256`. -/
theorem gutmanIndex_cyclooctaneChainFromOffsets_one (r : ℕ → Fin 8) :
    gutmanIndex (cyclooctaneChainFromOffsets 1 r) = 256 := by
  rw [gutmanIndex_iso (cyclooctaneChainFromOffsetsOneIso r), gutmanIndex_cycleGraph_eight]
/-- Exact base value `schultzIndex (cyclooctaneChainFromOffsets 1 r) = 256`. -/
theorem schultzIndex_cyclooctaneChainFromOffsets_one (r : ℕ → Fin 8) :
    schultzIndex (cyclooctaneChainFromOffsets 1 r) = 256 := by
  rw [schultzIndex_iso (cyclooctaneChainFromOffsetsOneIso r), schultzIndex_cycleGraph_eight]
/-- Exact base value `kirchhoffIndex (cyclooctaneChainFromOffsets 1 r) = 42`. -/
theorem kirchhoffIndex_cyclooctaneChainFromOffsets_one (r : ℕ → Fin 8) :
    kirchhoffIndex (cyclooctaneChainFromOffsets 1 r) = 42 := by
  rw [kirchhoffIndex_iso (cyclooctaneChainFromOffsetsOneIso r), kirchhoffIndex_cycleGraph_eight]
/-- Exact base value `mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 1 r) = 168`. -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_one (r : ℕ → Fin 8) :
    mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 1 r) = 168 := by
  rw [mulDegreeKirchhoffIndex_iso (cyclooctaneChainFromOffsetsOneIso r),
    mulDegreeKirchhoffIndex_cycleGraph_eight]
/-- Exact base value `addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 1 r) = 168`. -/
theorem addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_one (r : ℕ → Fin 8) :
    addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 1 r) = 168 := by
  rw [addDegreeKirchhoffIndex_iso (cyclooctaneChainFromOffsetsOneIso r),
    addDegreeKirchhoffIndex_cycleGraph_eight]

/-- Exact value `gutmanIndex (cyclooctaneChainFromOffsets 2 r) = 1953` for any `r`. -/
theorem gutmanIndex_cyclooctaneChainFromOffsets_two (r : ℕ → Fin 8) :
    gutmanIndex (cyclooctaneChainFromOffsets 2 r) = 1953 := by
  rw [gutmanIndex_cyclooctaneChainFromOffsets_succ le_rfl r,
    gutmanIndex_cyclooctaneChainFromOffsets_one r, rootedDegDistSum_one r]; norm_num
/-- Exact value `schultzIndex (cyclooctaneChainFromOffsets 2 r) = 1872` for any `r`. -/
theorem schultzIndex_cyclooctaneChainFromOffsets_two (r : ℕ → Fin 8) :
    schultzIndex (cyclooctaneChainFromOffsets 2 r) = 1872 := by
  rw [schultzIndex_cyclooctaneChainFromOffsets_succ le_rfl r,
    schultzIndex_cyclooctaneChainFromOffsets_one r, rootedDegDistSum_one r,
    rootedDistSum_one r]; norm_num
/-- Exact value `mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 2 r) = 1381` for any `r`. -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_two (r : ℕ → Fin 8) :
    mulDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 2 r) = 1381 := by
  rw [mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_succ le_rfl r,
    mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_one r, rootedDegResSum_one r]; norm_num
/-- Exact value `addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 2 r) = 1322` for any `r`. -/
theorem addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_two (r : ℕ → Fin 8) :
    addDegreeKirchhoffIndex (cyclooctaneChainFromOffsets 2 r) = 1322 := by
  rw [addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_succ le_rfl r,
    addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_one r, rootedDegResSum_one r,
    rootedResSum_one r]; norm_num

/-- `gutmanIndex (cyclooctaneChain ξ 0 ω) = 0`. -/
@[simp, grind =] theorem gutmanIndex_cyclooctaneChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4)
    (ω : Ω) : gutmanIndex (cyclooctaneChain ξ 0 ω) = 0 :=
  gutmanIndex_cyclooctaneChainFromOffsets_zero (chainOffsets ξ ω)
/-- `schultzIndex (cyclooctaneChain ξ 0 ω) = 0`. -/
@[simp, grind =] theorem schultzIndex_cyclooctaneChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4)
    (ω : Ω) : schultzIndex (cyclooctaneChain ξ 0 ω) = 0 :=
  schultzIndex_cyclooctaneChainFromOffsets_zero (chainOffsets ξ ω)
/-- `kirchhoffIndex (cyclooctaneChain ξ 0 ω) = 0`. -/
@[simp, grind =] theorem kirchhoffIndex_cyclooctaneChain_zero {Ω : Type*} (ξ : ℕ → Ω → Fin 4)
    (ω : Ω) : kirchhoffIndex (cyclooctaneChain ξ 0 ω) = 0 :=
  kirchhoffIndex_cyclooctaneChainFromOffsets_zero (chainOffsets ξ ω)
/-- `mulDegreeKirchhoffIndex (cyclooctaneChain ξ 0 ω) = 0`. -/
@[simp, grind =] theorem mulDegreeKirchhoffIndex_cyclooctaneChain_zero {Ω : Type*}
    (ξ : ℕ → Ω → Fin 4) (ω : Ω) : mulDegreeKirchhoffIndex (cyclooctaneChain ξ 0 ω) = 0 :=
  mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_zero (chainOffsets ξ ω)
/-- `addDegreeKirchhoffIndex (cyclooctaneChain ξ 0 ω) = 0`. -/
@[simp, grind =] theorem addDegreeKirchhoffIndex_cyclooctaneChain_zero {Ω : Type*}
    (ξ : ℕ → Ω → Fin 4) (ω : Ω) : addDegreeKirchhoffIndex (cyclooctaneChain ξ 0 ω) = 0 :=
  addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_zero (chainOffsets ξ ω)

/-- Exact base value `gutmanIndex (cyclooctaneChain ξ 1 ω) = 256`. -/
theorem gutmanIndex_cyclooctaneChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanIndex (cyclooctaneChain ξ 1 ω) = 256 :=
  gutmanIndex_cyclooctaneChainFromOffsets_one (chainOffsets ξ ω)
/-- Exact base value `schultzIndex (cyclooctaneChain ξ 1 ω) = 256`. -/
theorem schultzIndex_cyclooctaneChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzIndex (cyclooctaneChain ξ 1 ω) = 256 :=
  schultzIndex_cyclooctaneChainFromOffsets_one (chainOffsets ξ ω)
/-- Exact base value `kirchhoffIndex (cyclooctaneChain ξ 1 ω) = 42`. -/
theorem kirchhoffIndex_cyclooctaneChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    kirchhoffIndex (cyclooctaneChain ξ 1 ω) = 42 :=
  kirchhoffIndex_cyclooctaneChainFromOffsets_one (chainOffsets ξ ω)
/-- Exact base value `mulDegreeKirchhoffIndex (cyclooctaneChain ξ 1 ω) = 168`. -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulDegreeKirchhoffIndex (cyclooctaneChain ξ 1 ω) = 168 :=
  mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_one (chainOffsets ξ ω)
/-- Exact base value `addDegreeKirchhoffIndex (cyclooctaneChain ξ 1 ω) = 168`. -/
theorem addDegreeKirchhoffIndex_cyclooctaneChain_one {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addDegreeKirchhoffIndex (cyclooctaneChain ξ 1 ω) = 168 :=
  addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_one (chainOffsets ξ ω)

/-- Exact value `gutmanIndex (cyclooctaneChain ξ 2 ω) = 1953`. -/
theorem gutmanIndex_cyclooctaneChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    gutmanIndex (cyclooctaneChain ξ 2 ω) = 1953 :=
  gutmanIndex_cyclooctaneChainFromOffsets_two (chainOffsets ξ ω)
/-- Exact value `schultzIndex (cyclooctaneChain ξ 2 ω) = 1872`. -/
theorem schultzIndex_cyclooctaneChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    schultzIndex (cyclooctaneChain ξ 2 ω) = 1872 :=
  schultzIndex_cyclooctaneChainFromOffsets_two (chainOffsets ξ ω)
/-- Exact value `mulDegreeKirchhoffIndex (cyclooctaneChain ξ 2 ω) = 1381`. -/
theorem mulDegreeKirchhoffIndex_cyclooctaneChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    mulDegreeKirchhoffIndex (cyclooctaneChain ξ 2 ω) = 1381 :=
  mulDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_two (chainOffsets ξ ω)
/-- Exact value `addDegreeKirchhoffIndex (cyclooctaneChain ξ 2 ω) = 1322`. -/
theorem addDegreeKirchhoffIndex_cyclooctaneChain_two {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (ω : Ω) :
    addDegreeKirchhoffIndex (cyclooctaneChain ξ 2 ω) = 1322 :=
  addDegreeKirchhoffIndex_cyclooctaneChainFromOffsets_two (chainOffsets ξ ω)

end IndexRecurrences

end Papers.arxiv_2203_12923

end
