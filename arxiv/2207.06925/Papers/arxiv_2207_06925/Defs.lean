module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Defs.LinearOrder

/-!
# Shared Carrier Definitions for Cube and Semiorder Flow Networks

Shared network vertex types for Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering
polytopes and flow polytopes* (`arXiv:2207.06925v1`):

- `Papers.«arxiv-2207.06925».CubeNode`: nodes of the `d`-stage diamond-chain cube network (`§4`).
- `Papers.«arxiv-2207.06925».SONode`: nodes `(X, Y, L)` of the semiorder network
  $\mathcal{D}_{SO}^C$ (`§9.3`).
-/

public section

namespace Papers.arxiv_2207_06925

/-- Nodes of the `d`-stage diamond-chain network: source `s`, paired branch nodes `u_k, v_k`
(`k : Fin d`), intermediate join nodes `w_j` (`j : Fin (d - 1)`), and sink `t`. -/
inductive CubeNode (d : ℕ) : Type
  | source : CubeNode d
  | u : Fin d → CubeNode d
  | v : Fin d → CubeNode d
  | w : Fin (d - 1) → CubeNode d
  | sink : CubeNode d
  deriving DecidableEq

/-- Equivalence packaging `CubeNode d` into standard finite sums for `Fintype`. -/
def cubeNodeEquiv (d : ℕ) : CubeNode d ≃ Unit ⊕ Fin d ⊕ Fin d ⊕ Fin (d - 1) ⊕ Unit where
  toFun
    | .source => .inl ()
    | .u k => .inr (.inl k)
    | .v k => .inr (.inr (.inl k))
    | .w j => .inr (.inr (.inr (.inl j)))
    | .sink => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl () => .source
    | .inr (.inl k) => .u k
    | .inr (.inr (.inl k)) => .v k
    | .inr (.inr (.inr (.inl j))) => .w j
    | .inr (.inr (.inr (.inr ()))) => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | x | x | x | _ <;> rfl

instance (d : ℕ) : Fintype (CubeNode d) := Fintype.ofEquiv _ (cubeNodeEquiv d).symm

/-- Node `(X, Y, L)` of $\mathcal{D}_{SO}^C$: `Y ⊆ X ⊆ C` with linear order `rel` on `X \ Y`. -/
@[ext]
structure SONode (C : Type*) where
  /-- Alternatives inserted into or already popped from the semiorder queue. -/
  X : Finset C
  /-- Alternatives already removed from the front of the semiorder queue. -/
  Y : Finset C
  /-- Monotonicity invariant `Y ⊆ X`. -/
  sub : Y ⊆ X
  /-- Reflexive linear order on `X \ Y` (`False` outside `X \ Y`). -/
  rel : C → C → Prop
  /-- Support constraint ensuring `rel a b` holds only for `a, b ∈ X \ Y`. -/
  rel_mem : ∀ a b, rel a b → a ∈ X ∧ a ∉ Y ∧ b ∈ X ∧ b ∉ Y
  /-- Linear order structure induced by `rel` on `{a : C // a ∈ X ∧ a ∉ Y}`. -/
  isLinear : IsLinearOrder {a : C // a ∈ X ∧ a ∉ Y} (fun a b ↦ rel a.1 b.1)

end Papers.arxiv_2207_06925

end
