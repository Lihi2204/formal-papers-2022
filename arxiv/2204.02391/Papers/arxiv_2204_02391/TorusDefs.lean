module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.BoxProduct
public import PaperLib.Combinatorics.Digraph.CycleCover
public import PaperLib.Combinatorics.Digraph.VertexPush
public import Mathlib.Data.Int.ModEq

/-!
# Cartesian Products of Digraphs, Directed Tori, and Punctured Tori (`arXiv:2204.02391v1`)

This module recalls the canonical Cartesian product `Digraph.boxProd` of digraphs, specializes it to
`torus m n := Digraph.boxProd (Digraph.directedCycle m) (Digraph.directedCycle n)`, defines the
deleted rectangle `rectSet m n a b` and punctured torus `puncturedTorus m n a b`, and establishes
symmetry, orientation, vertex-transitivity, degree, cardinality, and modular arithmetic lemmas
used throughout the formalization. All declarations live in `namespace Papers.arxiv_2204_02391`.

## Main declarations

- **Cartesian products**: `boxProd` (recall of `Digraph.boxProd`), `boxProd_adj`,
  `boxProdSwapIso`, `IsVertexTransitive.boxProd`.
- **Directed tori**: `torus`, `torus_def`, `torus_adj`, `torus_adj_iff_add`,
  `torusSwapIso`, `torusTranslateIso`, `isVertexTransitive_torus`, `isLoopless_torus`,
  `isOriented_torus`, `hasDirectedHamiltonCycle_torus_pushed_iff`.
- **Rectangles and punctured tori**: `rectSet`, `rectSet_def`, `mem_rectSet_iff`,
  `card_compl_rectSet`, `puncturedTorus`, `puncturedTorus_def`, `puncturedTorus_adj`,
  `puncturedTorusCommIso`, `hasDirectedHamiltonCycle_puncturedTorus_comm`,
  `induce_pushVertex_zero_one_eq_puncturedTorus`.
- **Modular `Fin` bridges**: `zsmul_one_eq_iff`, `nsmul_one_val`, `nsmul_one_eq_self`,
  `fin_val_neg_one`, `fin_neg_one_not_lt`, `nsmul_one_neg_one`, `zsmul_one_neg_one`.

## Source correspondence

- Notation 0.2 and Definition 0.4 (`HCPushedVertex.tex`, lines 128–145): `torus`, `boxProd`,
  `isVertexTransitive_torus`, `hasDirectedHamiltonCycle_torus_pushed_iff`.
- Notation 2.1 (`HCPushedVertex.tex`, lines 224–232): `rectSet`, `puncturedTorus`,
  `induce_pushVertex_zero_one_eq_puncturedTorus`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2204_02391

/-! ### Cartesian product of digraphs -/

section BoxProd
variable {V W : Type*}

/-- Canonical Cartesian product `Digraph.boxProd X Y` on `V × W`: `(u₁, u₂)` is adjacent to
`(v₁, v₂)` iff either `X.Adj u₁ v₁` and `u₂ = v₂`, or `u₁ = v₁` and `Y.Adj u₂ v₂`. -/
abbrev boxProd (X : Digraph V) (Y : Digraph W) : Digraph (V × W) :=
  Digraph.boxProd X Y

/-- Adjacency characterization in `boxProd X Y`. -/
theorem boxProd_adj (X : Digraph V) (Y : Digraph W) (u v : V × W) :
    (boxProd X Y).Adj u v ↔ (u.1 = v.1 ∧ Y.Adj u.2 v.2) ∨ (u.2 = v.2 ∧ X.Adj u.1 v.1) := by
  rw [Digraph.boxProd_adj]
  tauto

/-- Swapping coordinates gives an isomorphism `(boxProd X Y).Iso (boxProd Y X)`. -/
abbrev boxProdSwapIso (X : Digraph V) (Y : Digraph W) : (boxProd X Y).Iso (boxProd Y X) :=
  Digraph.boxProdComm X Y

@[simp] theorem boxProdSwapIso_apply (X : Digraph V) (Y : Digraph W) (p : V × W) :
    boxProdSwapIso X Y p = p.swap := (rfl)

@[simp] theorem boxProdSwapIso_symm_apply (X : Digraph V) (Y : Digraph W) (q : W × V) :
    (boxProdSwapIso X Y).symm q = q.swap := (rfl)

/-- The Cartesian product of vertex-transitive digraphs is vertex-transitive. -/
theorem IsVertexTransitive.boxProd {X : Digraph V} {Y : Digraph W}
    (hX : X.IsVertexTransitive) (hY : Y.IsVertexTransitive) :
    (boxProd X Y).IsVertexTransitive := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  obtain ⟨φ, hφ⟩ := hX x₁ x₂
  obtain ⟨ψ, hψ⟩ := hY y₁ y₂
  exact ⟨Digraph.Iso.boxProd φ ψ, Prod.ext hφ hψ⟩

end BoxProd

/-! ### Modular `Fin` arithmetic helpers and directed torus `torus m n` -/

section FinBridge

/-- Two integer multiples of `1 : Fin m` (`[NeZero m]`) agree iff the integers are congruent
modulo `m`. -/
theorem zsmul_one_eq_iff {m : ℕ} [NeZero m] (a b : ℤ) :
    a • (1 : Fin m) = b • (1 : Fin m) ↔ a ≡ b [ZMOD (m : ℤ)] := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    change a • (1 : ZMod (k + 1)) = b • (1 : ZMod (k + 1)) ↔ a ≡ b [ZMOD ((k + 1 : ℕ) : ℤ)]
    rw [zsmul_one, zsmul_one, ZMod.intCast_eq_intCast_iff]

/-- For `[NeZero m]`, `(k • (1 : Fin m)).val = k % m`. -/
theorem nsmul_one_val {m : ℕ} [NeZero m] (k : ℕ) : (k • (1 : Fin m)).val = k % m := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    change (k • (1 : ZMod (r + 1))).val = k % (r + 1)
    rw [nsmul_one, ZMod.val_natCast]

/-- Every element `x : Fin m` (`[NeZero m]`) equals `x.val • (1 : Fin m)`. -/
@[simp] theorem nsmul_one_eq_self {m : ℕ} [NeZero m] (x : Fin m) :
    x.val • (1 : Fin m) = x :=
  Fin.ext (by rw [nsmul_one_val, Nat.mod_eq_of_lt x.isLt])

/-- In `Fin m` (`[NeZero m]`), `(-1 : Fin m).val = m - 1`. -/
theorem fin_val_neg_one {m : ℕ} [NeZero m] : (-1 : Fin m).val = m - 1 := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [Fin.val_neg' (1 : Fin m), Fin.val_one' m]
  rcases Nat.eq_or_lt_of_le hpos with rfl | hm2
  · simp
  · rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt (by omega)]

/-- For `a < m` (`[NeZero m]`), `(-1 : Fin m).val` is not less than `a`. -/
theorem fin_neg_one_not_lt {m a : ℕ} [NeZero m] (ham : a < m) :
    ¬ ((-1 : Fin m).val < a) := by
  rw [fin_val_neg_one]
  omega

/-- For `[NeZero m] [NeZero n]`, scalar multiplication of `(1, -1)` in `Fin m × Fin n`. -/
theorem nsmul_one_neg_one {m n : ℕ} [NeZero m] [NeZero n] (k : ℕ) :
    k • ((1 : Fin m), (-1 : Fin n)) = (k • (1 : Fin m), -(k • (1 : Fin n))) := by
  ext <;> simp

/-- For `[NeZero m] [NeZero n]`, integer scalar multiplication of `(1, -1)` in `Fin m × Fin n`. -/
theorem zsmul_one_neg_one {m n : ℕ} [NeZero m] [NeZero n] (k : ℤ) :
    k • ((1 : Fin m), (-1 : Fin n)) = (k • (1 : Fin m), -(k • (1 : Fin n))) := by
  ext <;> simp

/-- In `Fin m` (`[NeZero m]`), adjacency in `Digraph.directedCycle m` holds iff `j = i + 1`. -/
theorem directedCycle_adj_iff_add_one {m : ℕ} [NeZero m] (i j : Fin m) :
    (Digraph.directedCycle m).Adj i j ↔ j = i + 1 := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [Digraph.directedCycle_adj, Fin.ext_iff, Fin.val_add, Fin.val_one' m]
  rcases Nat.eq_or_lt_of_le hpos with hm1 | hm2
  · subst hm1; simp [Fin.eq_zero i, Fin.eq_zero j]
  · rw [Nat.mod_eq_of_lt hm2, eq_comm]

/-- Directed cycle step `i → i + 1` on `Fin m` (`[NeZero m]`). -/
theorem directedCycle_adj_add_one {m : ℕ} [NeZero m] (i : Fin m) :
    (Digraph.directedCycle m).Adj i (i + 1) :=
  (directedCycle_adj_iff_add_one i (i + 1)).mpr rfl

/-- Directed cycle step `i - 1 → i` on `Fin m` (`[NeZero m]`). -/
theorem directedCycle_adj_sub_one {m : ℕ} [NeZero m] (i : Fin m) :
    (Digraph.directedCycle m).Adj (i - 1) i :=
  (directedCycle_adj_iff_add_one (i - 1) i).mpr (sub_add_cancel i 1).symm

end FinBridge

section Torus

/-- The directed torus `torus m n := boxProd (Digraph.directedCycle m) (Digraph.directedCycle n)`
on vertex set `Fin m × Fin n`. -/
def torus (m n : ℕ) : Digraph (Fin m × Fin n) :=
  boxProd (Digraph.directedCycle m) (Digraph.directedCycle n)

/-- Definitional unfolding of `torus`. -/
lemma torus_def (m n : ℕ) :
    torus m n = boxProd (Digraph.directedCycle m) (Digraph.directedCycle n) := (rfl)

/-- Adjacency characterization in `torus m n`. -/
@[simp, grind =] theorem torus_adj (m n : ℕ) (u v : Fin m × Fin n) :
    (torus m n).Adj u v ↔
      (u.1 = v.1 ∧ (Digraph.directedCycle n).Adj u.2 v.2) ∨
        (u.2 = v.2 ∧ (Digraph.directedCycle m).Adj u.1 v.1) :=
  boxProd_adj (Digraph.directedCycle m) (Digraph.directedCycle n) u v

/-- Additive characterization of adjacency in `torus m n` for nonzero `m` and `n`. -/
theorem torus_adj_iff_add {m n : ℕ} [NeZero m] [NeZero n] (u v : Fin m × Fin n) :
    (torus m n).Adj u v ↔ v = u + (1, 0) ∨ v = u + (0, 1) := by
  rw [torus_adj, directedCycle_adj_iff_add_one, directedCycle_adj_iff_add_one]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inr (Prod.ext (by simp [h1]) h2)
    · exact .inl (Prod.ext h2 (by simp [h1]))
  · rintro (rfl | rfl)
    · exact .inr ⟨by simp, by simp⟩
    · exact .inl ⟨by simp, by simp⟩

/-- Right step `u → u + (1, 0)` in `torus m n`. -/
theorem torus_adj_add_right {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m × Fin n) :
    (torus m n).Adj u (u + (1, 0)) :=
  (torus_adj_iff_add u (u + (1, 0))).mpr (.inl rfl)

/-- Up step `u → u + (0, 1)` in `torus m n`. -/
theorem torus_adj_add_up {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m × Fin n) :
    (torus m n).Adj u (u + (0, 1)) :=
  (torus_adj_iff_add u (u + (0, 1))).mpr (.inr rfl)

/-- Incoming right step `u - (1, 0) → u` in `torus m n`. -/
theorem torus_adj_sub_right {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m × Fin n) :
    (torus m n).Adj (u - (1, 0)) u := by
  rw [torus_adj_iff_add]
  exact .inl (sub_add_cancel u (1, 0)).symm

/-- Incoming up step `u - (0, 1) → u` in `torus m n`. -/
theorem torus_adj_sub_up {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m × Fin n) :
    (torus m n).Adj (u - (0, 1)) u := by
  rw [torus_adj_iff_add]
  exact .inr (sub_add_cancel u (0, 1)).symm

/-- For `2 ≤ m`, `(1, 0) ≠ (0, 1)` in `Fin m × Fin n`, so `u + (1, 0) ≠ u + (0, 1)`. -/
theorem add_right_ne_add_up {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m)
    (u : Fin m × Fin n) : u + (1, 0) ≠ u + (0, 1) := by
  intro h
  have h1 : u.1 + 1 = u.1 + 0 := (Prod.ext_iff.mp h).1
  rw [add_zero] at h1
  have h01 : (1 : Fin m) = 0 := add_eq_left.mp h1
  have hv := congrArg Fin.val h01
  rw [Fin.val_one' m, Fin.val_zero, Nat.mod_eq_of_lt hm] at hv
  omega

/-- For `2 ≤ m`, `u - (1, 0) ≠ u - (0, 1)` in `Fin m × Fin n`. -/
theorem sub_right_ne_sub_up {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m)
    (u : Fin m × Fin n) : u - (1, 0) ≠ u - (0, 1) := by
  intro h
  have h1 : u.1 - 1 = u.1 - 0 := (Prod.ext_iff.mp h).1
  rw [sub_zero] at h1
  have h01 : (1 : Fin m) = 0 := sub_eq_self.mp h1
  have hv := congrArg Fin.val h01
  rw [Fin.val_one' m, Fin.val_zero, Nat.mod_eq_of_lt hm] at hv
  omega

/-- Coordinate-swap isomorphism `(torus m n).Iso (torus n m)`. -/
def torusSwapIso (m n : ℕ) : (torus m n).Iso (torus n m) :=
  boxProdSwapIso (Digraph.directedCycle m) (Digraph.directedCycle n)

@[simp] theorem torusSwapIso_apply (m n : ℕ) (p : Fin m × Fin n) :
    torusSwapIso m n p = p.swap := (rfl)

@[simp] theorem torusSwapIso_symm_apply (m n : ℕ) (q : Fin n × Fin m) :
    (torusSwapIso m n).symm q = q.swap := (rfl)

/-- Translation by `d` is an automorphism of `torus m n`. -/
def torusTranslateIso {m n : ℕ} [NeZero m] [NeZero n] (d : Fin m × Fin n) :
    (torus m n).Iso (torus m n) where
  toEquiv := Equiv.addRight d
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_addRight, torus_adj_iff_add]
    have h1 : v + d = u + d + (1, 0) ↔ v = u + (1, 0) := by
      rw [add_right_comm u d (1, 0), add_left_inj]
    have h2 : v + d = u + d + (0, 1) ↔ v = u + (0, 1) := by
      rw [add_right_comm u d (0, 1), add_left_inj]
    rw [h1, h2]

@[simp] theorem torusTranslateIso_apply {m n : ℕ} [NeZero m] [NeZero n]
    (d p : Fin m × Fin n) : torusTranslateIso d p = p + d := (rfl)

@[simp] theorem torusTranslateIso_symm_apply {m n : ℕ} [NeZero m] [NeZero n]
    (d p : Fin m × Fin n) : (torusTranslateIso d).symm p = p - d := by
  change (Equiv.addRight d).symm p = p - d
  rw [Equiv.addRight_symm, Equiv.coe_addRight, sub_eq_add_neg]

/-- Every torus `torus m n` is vertex-transitive. -/
theorem isVertexTransitive_torus (m n : ℕ) : (torus m n).IsVertexTransitive :=
  IsVertexTransitive.boxProd
    (Digraph.isVertexTransitive_directedCycle m)
    (Digraph.isVertexTransitive_directedCycle n)

/-- For `2 ≤ m` and `2 ≤ n`, `torus m n` is loopless. -/
theorem isLoopless_torus {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : (torus m n).IsLoopless :=
  Digraph.IsLoopless.boxProd
    (Digraph.isLoopless_directedCycle hm)
    (Digraph.isLoopless_directedCycle hn)

/-- For `3 ≤ m` and `3 ≤ n`, `torus m n` is oriented. -/
theorem isOriented_torus {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) : (torus m n).IsOriented :=
  Digraph.IsOriented.boxProd
    (Digraph.isOriented_directedCycle hm)
    (Digraph.isOriented_directedCycle hn)

/-- By vertex-transitivity of `torus m n`, `(torus m n).pushed` is Hamiltonian iff pushing at
any chosen vertex `v` yields a Hamiltonian digraph. -/
theorem hasDirectedHamiltonCycle_torus_pushed_iff (m n : ℕ) (v : Fin m × Fin n) :
    (torus m n).pushed.HasDirectedHamiltonCycle ↔
      ((torus m n).pushVertex v).HasDirectedHamiltonCycle :=
  (isVertexTransitive_torus m n).hasDirectedHamiltonCycle_pushed_iff v

end Torus

/-! ### Deleted rectangle `rectSet` and punctured torus `puncturedTorus` -/

section PuncturedTorus

/-- The rectangle `R_{a,b} = {0, ..., a-1} × {0, ..., b-1}` inside `Fin m × Fin n`. -/
def rectSet (m n a b : ℕ) : Set (Fin m × Fin n) :=
  {p | p.1.val < a ∧ p.2.val < b}

/-- Definitional unfolding of `rectSet`. -/
lemma rectSet_def (m n a b : ℕ) :
    rectSet m n a b = {p : Fin m × Fin n | p.1.val < a ∧ p.2.val < b} := (rfl)

/-- Membership characterization for `rectSet m n a b`. -/
@[simp, grind =] theorem mem_rectSet_iff {m n a b : ℕ} {p : Fin m × Fin n} :
    p ∈ rectSet m n a b ↔ p.1.val < a ∧ p.2.val < b := .rfl

/-- Decidability of membership in `rectSet m n a b`. -/
instance instDecidablePredMemRectSet (m n a b : ℕ) :
    DecidablePred (· ∈ rectSet m n a b) := fun p ↦
  decidable_of_iff (p.1.val < a ∧ p.2.val < b) (mem_rectSet_iff).symm

/-- For `a ≤ m` and `b ≤ n`, the complement of `rectSet m n a b` has `m * n - a * b` vertices. -/
theorem card_compl_rectSet {m n a b : ℕ} (ham : a ≤ m) (hbn : b ≤ n) :
    Fintype.card ↥((rectSet m n a b)ᶜ) = m * n - a * b := by
  classical
  change Fintype.card {x : Fin m × Fin n // ¬ (x ∈ rectSet m n a b)} = m * n - a * b
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hrect : Fintype.card {x : Fin m × Fin n // x ∈ rectSet m n a b} = a * b := by
    let e : {x : Fin m × Fin n // x ∈ rectSet m n a b} ≃ Fin a × Fin b :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ (⟨x.val, h.1⟩, ⟨y.val, h.2⟩)
        invFun := fun ⟨i, j⟩ ↦ ⟨(⟨i.val, lt_of_lt_of_le i.isLt ham⟩,
          ⟨j.val, lt_of_lt_of_le j.isLt hbn⟩), i.isLt, j.isLt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hrect]

/-- The punctured torus `(torus m n) \ R_{a,b}` obtained by deleting `rectSet m n a b`. -/
def puncturedTorus (m n a b : ℕ) : Digraph ↥((rectSet m n a b)ᶜ) :=
  (torus m n).induce (rectSet m n a b)ᶜ

/-- Definitional unfolding of `puncturedTorus`. -/
lemma puncturedTorus_def (m n a b : ℕ) :
    puncturedTorus m n a b = (torus m n).induce (rectSet m n a b)ᶜ := (rfl)

/-- Adjacency characterization in `puncturedTorus m n a b`. -/
@[simp, grind =] theorem puncturedTorus_adj (m n a b : ℕ)
    (u v : ↥((rectSet m n a b)ᶜ)) :
    (puncturedTorus m n a b).Adj u v ↔ (torus m n).Adj u.1 v.1 := Digraph.induce_adj

/-- Swapping `(m, a)` and `(n, b)` yields an isomorphism
`(puncturedTorus m n a b).Iso (puncturedTorus n m b a)`. -/
def puncturedTorusCommIso (m n a b : ℕ) :
    (puncturedTorus m n a b).Iso (puncturedTorus n m b a) :=
  (torusSwapIso m n).induce (by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_compl_iff, mem_rectSet_iff, torusSwapIso_apply,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a', b', hnot, rfl, rfl⟩; exact fun h ↦ hnot ⟨h.2, h.1⟩
    · intro hnot; exact ⟨y, x, fun h ↦ hnot ⟨h.2, h.1⟩, rfl, rfl⟩)

@[simp] theorem puncturedTorusCommIso_apply_val (m n a b : ℕ)
    (p : ↥((rectSet m n a b)ᶜ)) :
    ((puncturedTorusCommIso m n a b p : ↥((rectSet n m b a)ᶜ)) : Fin n × Fin m) = p.1.swap :=
  (rfl)

@[simp] theorem puncturedTorusCommIso_symm_apply_val (m n a b : ℕ)
    (q : ↥((rectSet n m b a)ᶜ)) :
    (((puncturedTorusCommIso m n a b).symm q : ↥((rectSet m n a b)ᶜ)) : Fin m × Fin n) =
      q.1.swap :=
  (rfl)

/-- Hamiltonicity of `puncturedTorus m n a b` is invariant under swapping `(m, a)` and `(n, b)`.
-/
theorem hasDirectedHamiltonCycle_puncturedTorus_comm (m n a b : ℕ) :
    (puncturedTorus m n a b).HasDirectedHamiltonCycle ↔
      (puncturedTorus n m b a).HasDirectedHamiltonCycle :=
  (puncturedTorusCommIso m n a b).hasDirectedHamiltonCycle_iff

/-- Deleting `R_{2,2}` from `(torus m n).pushVertex (0, 1)` yields identically
`puncturedTorus m n 2 2` when `2 ≤ n`. -/
theorem induce_pushVertex_zero_one_eq_puncturedTorus {m n : ℕ} [NeZero m] [NeZero n]
    (hn : 2 ≤ n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).induce (rectSet m n 2 2)ᶜ =
      puncturedTorus m n 2 2 := by
  have hmem : ((0 : Fin m), (1 : Fin n)) ∈ rectSet m n 2 2 := by
    rw [mem_rectSet_iff]
    refine ⟨?_, ?_⟩
    · rw [Fin.val_zero]; omega
    · rw [Fin.val_one' n, Nat.mod_eq_of_lt hn]; omega
  exact Digraph.induce_pushVertex_of_notMem (Set.notMem_compl_iff.mpr hmem)

end PuncturedTorus

end Papers.arxiv_2204_02391
