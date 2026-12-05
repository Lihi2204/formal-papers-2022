module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Section 5.1: CFI Construction and Non-Zero Determinant (Lemmas 20–23)

This module constructs the Cai–Fürer–Immerman bipartite graph `Γ̂` from a 3-regular bipartite
base graph `Γ` on `(m, m)` vertices and proves that its biadjacency matrix `M` has non-zero
determinant over any field of characteristic `0` whenever `Γ` has an odd number of perfect
matchings:

* `CubicBipartiteGraph m`: 3-regular simple bipartite graph on `Fin m ⊔ Fin m`.
* `gadgetAdj`, `gadgetFlipInner`, `gadgetFlipOuter`: the 10-vertex CFI gadget and its even
  bit-flipping automorphisms.
* `cfiAdj`, `cfiMatrix`, `cfiMatrixFin`: the `(10m, 10m)` bipartite CFI graph `Γ̂` and its
  biadjacency matrix.
* **Lemma 20** (`det_cfiMatrix_eq_sum_uniform`): non-uniform perfect matchings cancel in
  opposite-sign pairs via a 4-cycle involution in a single gadget.
* **Lemma 21** (`card_uniMatchFiber` & `sign_eq_of_mem_uniMatchFiber`): for each 2-factor `F`
  and bit-assignment `f`, the fiber `μ(F, f)` has size `2^(2m)` and constant sign.
* **Lemma 22** (`sign_eq_of_same_twoFactor`): the sign of a uniform matching depends only on `F`,
  not on `f` (proved via even gadget-automorphism conjugation).
* **Lemma 23** (`det_cfiMatrix_eq_mul_sum_twoFactors`, `det_cfiMatrix_ne_zero`):
  `det(M) = 2^(4m) ∑_F sgn(F)`, which is non-zero over any characteristic-0 field when `Γ` has an
  odd number of perfect matchings.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset Matrix

public section

/-! ### 3-regular bipartite graphs, 2-factors, and perfect matchings -/

/-- A simple 3-regular bipartite graph `Γ = (U, V, E)` with `|U| = |V| = m`. -/
structure CubicBipartiteGraph (m : ℕ) where
  /-- Biadjacency indicator `adj u v = true` iff `{u, v} ∈ E`. -/
  adj : Fin m → Fin m → Bool
  /-- Every left vertex has degree 3. -/
  deg_left : ∀ u : Fin m, (Finset.univ.filter (fun v => adj u v = true)).card = 3
  /-- Every right vertex has degree 3. -/
  deg_right : ∀ v : Fin m, (Finset.univ.filter (fun u => adj u v = true)).card = 3

/-- Canonical enumeration of the 3 neighbors of a left vertex `u` in `Γ`. -/
def CubicBipartiteGraph.leftNbr {m : ℕ} (Γ : CubicBipartiteGraph m) (u : Fin m) :
    Fin 3 ↪ Fin m :=
  ((Finset.univ.filter (fun v => Γ.adj u v = true)).orderEmbOfFin (Γ.deg_left u)).toEmbedding

/-- Canonical enumeration of the 3 neighbors of a right vertex `v` in `Γ`. -/
def CubicBipartiteGraph.rightNbr {m : ℕ} (Γ : CubicBipartiteGraph m) (v : Fin m) :
    Fin 3 ↪ Fin m :=
  ((Finset.univ.filter (fun u => Γ.adj u v = true)).orderEmbOfFin (Γ.deg_right v)).toEmbedding

theorem CubicBipartiteGraph.adj_leftNbr {m : ℕ} (Γ : CubicBipartiteGraph m)
    (u : Fin m) (j : Fin 3) : Γ.adj u (Γ.leftNbr u j) = true := by
  have hmem := (Finset.univ.filter (fun v => Γ.adj u v = true)).orderEmbOfFin_mem
    (Γ.deg_left u) j
  exact (Finset.mem_filter.mp hmem).2

theorem CubicBipartiteGraph.adj_rightNbr {m : ℕ} (Γ : CubicBipartiteGraph m)
    (v : Fin m) (j : Fin 3) : Γ.adj (Γ.rightNbr v j) v = true := by
  have hmem := (Finset.univ.filter (fun u => Γ.adj u v = true)).orderEmbOfFin_mem
    (Γ.deg_right v) j
  exact (Finset.mem_filter.mp hmem).2

theorem CubicBipartiteGraph.exists_leftSlot {m : ℕ} (Γ : CubicBipartiteGraph m)
    {u v : Fin m} (h : Γ.adj u v = true) : ∃! j : Fin 3, Γ.leftNbr u j = v := by
  have hv : v ∈ (Finset.univ.filter (fun w => Γ.adj u w = true) : Set (Fin m)) := by
    simp [h]
  rw [← Finset.range_orderEmbOfFin (Finset.univ.filter (fun w => Γ.adj u w = true))
    (Γ.deg_left u)] at hv
  obtain ⟨j, hj⟩ := hv
  exact ⟨j, hj, fun j' hj' => (Γ.leftNbr u).injective (hj'.trans hj.symm)⟩

theorem CubicBipartiteGraph.exists_rightSlot {m : ℕ} (Γ : CubicBipartiteGraph m)
    {u v : Fin m} (h : Γ.adj u v = true) : ∃! j : Fin 3, Γ.rightNbr v j = u := by
  have hu : u ∈ (Finset.univ.filter (fun w => Γ.adj w v = true) : Set (Fin m)) := by
    simp [h]
  rw [← Finset.range_orderEmbOfFin (Finset.univ.filter (fun w => Γ.adj w v = true))
    (Γ.deg_right v)] at hu
  obtain ⟨j, hj⟩ := hu
  exact ⟨j, hj, fun j' hj' => (Γ.rightNbr v).injective (hj'.trans hj.symm)⟩

/-- Given `Γ.adj u v = true`, the unique slot `j : Fin 3` with `Γ.leftNbr u j = v`. -/
def CubicBipartiteGraph.leftSlot {m : ℕ} (Γ : CubicBipartiteGraph m)
    (u v : Fin m) (_h : Γ.adj u v = true) : Fin 3 :=
  if Γ.leftNbr u 0 = v then 0
  else if Γ.leftNbr u 1 = v then 1
  else 2

theorem CubicBipartiteGraph.leftNbr_leftSlot {m : ℕ} (Γ : CubicBipartiteGraph m)
    {u v : Fin m} (h : Γ.adj u v = true) : Γ.leftNbr u (Γ.leftSlot u v h) = v := by
  obtain ⟨j, hj, _⟩ := Γ.exists_leftSlot h
  unfold CubicBipartiteGraph.leftSlot
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases j
    · exact absurd hj h0
    · exact absurd hj h1
    · exact hj

/-- Given `Γ.adj u v = true`, the unique slot `j : Fin 3` with `Γ.rightNbr v j = u`. -/
def CubicBipartiteGraph.rightSlot {m : ℕ} (Γ : CubicBipartiteGraph m)
    (u v : Fin m) (_h : Γ.adj u v = true) : Fin 3 :=
  if Γ.rightNbr v 0 = u then 0
  else if Γ.rightNbr v 1 = u then 1
  else 2

theorem CubicBipartiteGraph.rightNbr_rightSlot {m : ℕ} (Γ : CubicBipartiteGraph m)
    {u v : Fin m} (h : Γ.adj u v = true) : Γ.rightNbr v (Γ.rightSlot u v h) = u := by
  obtain ⟨j, hj, _⟩ := Γ.exists_rightSlot h
  unfold CubicBipartiteGraph.rightSlot
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases j
    · exact absurd hj h0
    · exact absurd hj h1
    · exact hj

/-- A subgraph `F : Fin m → Fin m → Bool` of `Γ` is a 2-factor if every vertex has degree 2. -/
@[expose] def CubicBipartiteGraph.IsTwoFactor {m : ℕ} (Γ : CubicBipartiteGraph m)
    (F : Fin m → Fin m → Bool) : Prop :=
  (∀ u v, F u v = true → Γ.adj u v = true) ∧
  (∀ u, (Finset.univ.filter (fun v => F u v = true)).card = 2) ∧
  (∀ v, (Finset.univ.filter (fun u => F u v = true)).card = 2)

/-- A subgraph `M : Fin m → Fin m → Bool` of `Γ` is a perfect matching if every vertex has
degree 1. -/
@[expose] def CubicBipartiteGraph.IsPerfectMatching {m : ℕ} (Γ : CubicBipartiteGraph m)
    (M : Fin m → Fin m → Bool) : Prop :=
  (∀ u v, M u v = true → Γ.adj u v = true) ∧
  (∀ u, (Finset.univ.filter (fun v => M u v = true)).card = 1) ∧
  (∀ v, (Finset.univ.filter (fun u => M u v = true)).card = 1)

/-- The finite set of all 2-factors of `Γ`. -/
@[expose] noncomputable def CubicBipartiteGraph.twoFactors {m : ℕ} (Γ : CubicBipartiteGraph m) :
    Finset (Fin m → Fin m → Bool) :=
  @Finset.filter _ (Γ.IsTwoFactor) (Classical.decPred _) Finset.univ

/-- The finite set of all perfect matchings of `Γ`. -/
@[expose] noncomputable def CubicBipartiteGraph.perfectMatchings {m : ℕ}
    (Γ : CubicBipartiteGraph m) : Finset (Fin m → Fin m → Bool) :=
  @Finset.filter _ (Γ.IsPerfectMatching) (Classical.decPred _) Finset.univ

/-- Membership characterization for `CubicBipartiteGraph.perfectMatchings`. -/
theorem CubicBipartiteGraph.mem_perfectMatchings {m : ℕ} (Γ : CubicBipartiteGraph m)
    {M : Fin m → Fin m → Bool} :
    M ∈ Γ.perfectMatchings ↔ Γ.IsPerfectMatching M := by
  simp [CubicBipartiteGraph.perfectMatchings]

/-- Complementing inside a 3-regular bipartite graph gives a bijection between 2-factors and
perfect matchings, so `(Γ.twoFactors).card = (Γ.perfectMatchings).card`. -/
theorem CubicBipartiteGraph.card_twoFactors_eq_card_perfectMatchings {m : ℕ}
    (Γ : CubicBipartiteGraph m) :
    Γ.twoFactors.card = Γ.perfectMatchings.card := by
  classical
  refine Finset.card_bij (fun F _ u v => Γ.adj u v && !F u v) ?_ ?_ ?_
  · intro F hF
    simp only [CubicBipartiteGraph.twoFactors, CubicBipartiteGraph.perfectMatchings,
      Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    obtain ⟨hsub, hl, hr⟩ := hF
    refine ⟨fun u v h => (Bool.and_eq_true _ _ |>.mp h).1, ?_, ?_⟩
    · intro u
      dsimp only
      have hdisj : Disjoint (Finset.univ.filter fun v => F u v = true)
          (Finset.univ.filter fun v => (Γ.adj u v && !F u v) = true) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Bool.not_eq_true'] at hv1 hv2
        rw [hv1] at hv2; exact Bool.false_ne_true hv2.2.symm
      have hunion : (Finset.univ.filter fun v => F u v = true) ∪
          (Finset.univ.filter fun v => (Γ.adj u v && !F u v) = true) =
          Finset.univ.filter fun v => Γ.adj u v = true := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro (h | ⟨ha, _⟩)
          · exact hsub u v h
          · exact ha
        · intro ha
          cases hfv : F u v
          · exact Or.inr ⟨ha, rfl⟩
          · exact Or.inl rfl
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Γ.deg_left u, hl u] at hcard
      omega
    · intro v
      dsimp only
      have hdisj : Disjoint (Finset.univ.filter fun u => F u v = true)
          (Finset.univ.filter fun u => (Γ.adj u v && !F u v) = true) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Bool.not_eq_true'] at hu1 hu2
        rw [hu1] at hu2; exact Bool.false_ne_true hu2.2.symm
      have hunion : (Finset.univ.filter fun u => F u v = true) ∪
          (Finset.univ.filter fun u => (Γ.adj u v && !F u v) = true) =
          Finset.univ.filter fun u => Γ.adj u v = true := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro (h | ⟨ha, _⟩)
          · exact hsub u v h
          · exact ha
        · intro ha
          cases hfv : F u v
          · exact Or.inr ⟨ha, rfl⟩
          · exact Or.inl rfl
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Γ.deg_right v, hr v] at hcard
      omega
  · intro F₁ hF₁ F₂ hF₂ heq
    simp only [CubicBipartiteGraph.twoFactors, Finset.mem_filter, Finset.mem_univ,
      true_and] at hF₁ hF₂
    funext u v
    have h := congrFun (congrFun heq u) v
    cases hadj : Γ.adj u v
    · have h1 : F₁ u v = false := by
        cases h1' : F₁ u v
        · rfl
        · exact absurd (hF₁.1 u v h1') (by rw [hadj]; decide)
      have h2 : F₂ u v = false := by
        cases h2' : F₂ u v
        · rfl
        · exact absurd (hF₂.1 u v h2') (by rw [hadj]; decide)
      rw [h1, h2]
    · simp only [hadj, Bool.true_and] at h
      exact Bool.not_inj h
  · intro M hM
    simp only [CubicBipartiteGraph.perfectMatchings, Finset.mem_filter, Finset.mem_univ,
      true_and] at hM
    refine ⟨fun u v => Γ.adj u v && !M u v, ?_, ?_⟩
    · simp only [CubicBipartiteGraph.twoFactors, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨hsub, hl, hr⟩ := hM
      refine ⟨fun u v h => (Bool.and_eq_true _ _ |>.mp h).1, ?_, ?_⟩
      · intro u
        dsimp only
        have hdisj : Disjoint (Finset.univ.filter fun v => M u v = true)
            (Finset.univ.filter fun v => (Γ.adj u v && !M u v) = true) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            Bool.not_eq_true'] at hv1 hv2
          rw [hv1] at hv2; exact Bool.false_ne_true hv2.2.symm
        have hunion : (Finset.univ.filter fun v => M u v = true) ∪
            (Finset.univ.filter fun v => (Γ.adj u v && !M u v) = true) =
            Finset.univ.filter fun v => Γ.adj u v = true := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro (h | ⟨ha, _⟩)
            · exact hsub u v h
            · exact ha
          · intro ha
            cases hmv : M u v
            · exact Or.inr ⟨ha, rfl⟩
            · exact Or.inl rfl
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Γ.deg_left u, hl u] at hcard
        omega
      · intro v
        dsimp only
        have hdisj : Disjoint (Finset.univ.filter fun u => M u v = true)
            (Finset.univ.filter fun u => (Γ.adj u v && !M u v) = true) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            Bool.not_eq_true'] at hu1 hu2
          rw [hu1] at hu2; exact Bool.false_ne_true hu2.2.symm
        have hunion : (Finset.univ.filter fun u => M u v = true) ∪
            (Finset.univ.filter fun u => (Γ.adj u v && !M u v) = true) =
            Finset.univ.filter fun u => Γ.adj u v = true := by
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro (h | ⟨ha, _⟩)
            · exact hsub u v h
            · exact ha
          · intro ha
            cases hmv : M u v
            · exact Or.inr ⟨ha, rfl⟩
            · exact Or.inl rfl
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Γ.deg_right v, hr v] at hcard
        omega
    · funext u v
      cases hadj : Γ.adj u v
      · cases hmv : M u v
        · simp [hadj]
        · exact absurd (hM.1 u v hmv) (by rw [hadj]; decide)
      · simp [hadj]

/-! ### The 10-vertex CFI Gadget and its Local Matching Properties -/

/-- The 4 even-parity subsets of `Fin 3`, indexed by `Fin 4`:
`0 ↦ ∅`, `1 ↦ {1, 2}`, `2 ↦ {0, 2}`, `3 ↦ {0, 1}`. -/
@[expose] def innerBit (s : Fin 4) (j : Fin 3) : Bool :=
  s.val != 0 && s.val != j.val + 1

/-- Adjacency between inner vertex `s : Fin 4` and outer vertex `(j, b) : Fin 3 × Bool`
inside a 10-vertex CFI gadget. -/
@[expose] def gadgetAdj (s : Fin 4) (o : Fin 3 × Bool) : Bool :=
  innerBit s o.1 == o.2

/-- The unique `Fin 4` mask whose true bits are `{j₁, j₂}` (when `j₁ ≠ j₂`), or `0` if `j₁ = j₂`. -/
@[expose] def flipMask (j₁ j₂ : Fin 3) : Fin 4 :=
  if h : j₁ = j₂ then 0 else ⟨4 - j₁.val - j₂.val, by have := Fin.val_ne_of_ne h; omega⟩

/-- Bitwise XOR on `Fin 4` (the Klein four-group action on the 4 inner vertices). -/
@[expose] def fin4Xor (s k : Fin 4) : Fin 4 :=
  ⟨s.val ^^^ k.val, by
    have hs := s.isLt
    have hk := k.isLt
    interval_cases s.val <;> interval_cases k.val <;> decide⟩

/-- The involution of `Fin 4` corresponding to flipping neighbor slots `j₁` and `j₂`. -/
@[expose] def gadgetFlipInner (j₁ j₂ : Fin 3) : Perm (Fin 4) where
  toFun s := fin4Xor s (flipMask j₁ j₂)
  invFun s := fin4Xor s (flipMask j₁ j₂)
  left_inv s := by
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases s <;> decide
  right_inv s := by
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases s <;> decide

/-- The involution of `Fin 3 × Bool` flipping the bit at slots `j₁` and `j₂`. -/
@[expose] def gadgetFlipOuter (j₁ j₂ : Fin 3) : Perm (Fin 3 × Bool) where
  toFun o := (o.1, if o.1 = j₁ ∨ o.1 = j₂ then !o.2 else o.2)
  invFun o := (o.1, if o.1 = j₁ ∨ o.1 = j₂ then !o.2 else o.2)
  left_inv o := by
    rcases o with ⟨j, b⟩
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j <;> cases b <;> decide
  right_inv o := by
    rcases o with ⟨j, b⟩
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j <;> cases b <;> decide

/-- `(gadgetFlipInner j₁ j₂, gadgetFlipOuter j₁ j₂)` preserves `gadgetAdj` whenever `j₁ ≠ j₂`. -/
theorem gadgetAdj_flip {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) (s : Fin 4) (o : Fin 3 × Bool) :
    gadgetAdj (gadgetFlipInner j₁ j₂ s) (gadgetFlipOuter j₁ j₂ o) = gadgetAdj s o := by
  rcases o with ⟨j, b⟩
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases s <;> fin_cases j <;> cases b <;>
    first | exact absurd rfl hne | decide

/-- `gadgetFlipInner j₁ j₂` is an even permutation on `Fin 4` for all `j₁, j₂ : Fin 3`. -/
theorem sign_gadgetFlipInner (j₁ j₂ : Fin 3) :
    Perm.sign (gadgetFlipInner j₁ j₂) = 1 := by
  fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- `gadgetFlipOuter j₁ j₂` is an even permutation on `Fin 3 × Bool` whenever `j₁ ≠ j₂`. -/
theorem sign_gadgetFlipOuter {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) :
    Perm.sign (gadgetFlipOuter j₁ j₂) = 1 := by
  fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide

/-- `gadgetFlipOuter j₁ j₂` flips the bit at `j₁` and `j₂`, and fixes the third slot. -/
theorem gadgetFlipOuter_apply {j₁ j₂ j : Fin 3} (b : Bool) :
    gadgetFlipOuter j₁ j₂ (j, b) = (j, if j = j₁ ∨ j = j₂ then !b else b) :=
  rfl

/-- Every neighbor of inner vertex `s : Fin 4` in a gadget has bit `innerBit s o.1`. -/
theorem gadgetAdj_eq_true_snd {s : Fin 4} {o : Fin 3 × Bool} (h : gadgetAdj s o = true) :
    o = (o.1, innerBit s o.1) := by
  rcases o with ⟨j, b⟩
  fin_cases s <;> fin_cases j <;> cases b <;> first | rfl | exact absurd h (by decide)

private def pairSlotsA : Fin 3 → Fin 3 × Fin 3 × Fin 3 × Fin 3
  | 0 => (1, 1, 2, 2)
  | 1 => (0, 2, 0, 2)
  | 2 => (0, 1, 1, 0)

private def pairSlotsB : Fin 3 → Fin 3 × Fin 3 × Fin 3 × Fin 3
  | 0 => (2, 2, 1, 1)
  | 1 => (2, 0, 2, 0)
  | 2 => (1, 0, 0, 1)

private def pairTau : Fin 3 → Perm (Fin 4)
  | 0 => Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2
  | 1 => Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1
  | 2 => Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1

private def mkGadgetMatch (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 4 → Fin 3 × Bool
  | 0 => (t.1, innerBit 0 t.1)
  | 1 => (t.2.1, innerBit 1 t.2.1)
  | 2 => (t.2.2.1, innerBit 2 t.2.2.1)
  | 3 => (t.2.2.2, innerBit 3 t.2.2.2)

private def pairSlotsOk (j₀ g0 g1 g2 g3 : Fin 3) : Bool :=
  let o0 := (g0, innerBit 0 g0)
  let o1 := (g1, innerBit 1 g1)
  let o2 := (g2, innerBit 2 g2)
  let o3 := (g3, innerBit 3 g3)
  let hyp := (g0 != j₀) && (g1 != j₀) && (g2 != j₀) && (g3 != j₀) &&
    (o0 != o1) && (o0 != o2) && (o0 != o3) && (o1 != o2) && (o1 != o3) && (o2 != o3)
  !hyp || ((g0, g1, g2, g3) == pairSlotsA j₀) || ((g0, g1, g2, g3) == pairSlotsB j₀)

private theorem pairSlotsOk_all :
    (List.finRange 3).all (fun j₀ =>
      (List.finRange 3).all (fun g0 =>
        (List.finRange 3).all (fun g1 =>
          (List.finRange 3).all (fun g2 =>
            (List.finRange 3).all (fun g3 => pairSlotsOk j₀ g0 g1 g2 g3))))) = true := by
  decide

private theorem pairSlots_decide (j₀ g0 g1 g2 g3 : Fin 3)
    (h1 : g0 ≠ j₀ ∧ g1 ≠ j₀ ∧ g2 ≠ j₀ ∧ g3 ≠ j₀)
    (h2 : (g0, innerBit 0 g0) ≠ (g1, innerBit 1 g1) ∧
          (g0, innerBit 0 g0) ≠ (g2, innerBit 2 g2) ∧
          (g0, innerBit 0 g0) ≠ (g3, innerBit 3 g3) ∧
          (g1, innerBit 1 g1) ≠ (g2, innerBit 2 g2) ∧
          (g1, innerBit 1 g1) ≠ (g3, innerBit 3 g3) ∧
          (g2, innerBit 2 g2) ≠ (g3, innerBit 3 g3)) :
    (g0, g1, g2, g3) = pairSlotsA j₀ ∨ (g0, g1, g2, g3) = pairSlotsB j₀ := by
  have h := pairSlotsOk_all
  simp only [List.all_eq_true] at h
  have hok := h j₀ (List.mem_finRange _) g0 (List.mem_finRange _) g1 (List.mem_finRange _)
    g2 (List.mem_finRange _) g3 (List.mem_finRange _)
  unfold pairSlotsOk at hok
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_iff_eq, bne_eq_false_iff_eq] at hok
  rcases hok with (hfalse | hA) | hB
  · exfalso
    rcases hfalse with (((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he)
    · exact h1.1 he
    · exact h1.2.1 he
    · exact h1.2.2.1 he
    · exact h1.2.2.2 he
    · exact h2.1 he
    · exact h2.2.1 he
    · exact h2.2.2.1 he
    · exact h2.2.2.2.1 he
    · exact h2.2.2.2.2.1 he
    · exact h2.2.2.2.2.2 he
  · exact Or.inl hA
  · exact Or.inr hB

private theorem localPair_char (j₀ : Fin 3) (f : Fin 4 → Fin 3 × Bool)
    (hfi : Function.Injective f) (hfne : ∀ s, (f s).1 ≠ j₀)
    (hfadj : ∀ s, gadgetAdj s (f s) = true) :
    f = mkGadgetMatch (pairSlotsA j₀) ∨ f = mkGadgetMatch (pairSlotsB j₀) := by
  have heq : ∀ s, f s = ((f s).1, innerBit s (f s).1) := fun s => gadgetAdj_eq_true_snd (hfadj s)
  have hne : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
      ((f s₁).1, innerBit s₁ (f s₁).1) ≠ ((f s₂).1, innerBit s₂ (f s₂).1) := fun s₁ s₂ hs h =>
    hs (hfi ((heq s₁).trans (h.trans (heq s₂).symm)))
  have hdec := pairSlots_decide j₀ (f 0).1 (f 1).1 (f 2).1 (f 3).1
    ⟨hfne 0, hfne 1, hfne 2, hfne 3⟩
    ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
     hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide)⟩
  rcases hdec with hA | hB
  · left
    funext s
    rw [heq s]
    have h0 : (f 0).1 = (pairSlotsA j₀).1 := congrArg Prod.fst hA
    have h1 : (f 1).1 = (pairSlotsA j₀).2.1 := congrArg (fun x => x.2.1) hA
    have h2 : (f 2).1 = (pairSlotsA j₀).2.2.1 := congrArg (fun x => x.2.2.1) hA
    have h3 : (f 3).1 = (pairSlotsA j₀).2.2.2 := congrArg (fun x => x.2.2.2) hA
    fin_cases s <;> simp [mkGadgetMatch, h0, h1, h2, h3]
  · right
    funext s
    rw [heq s]
    have h0 : (f 0).1 = (pairSlotsB j₀).1 := congrArg Prod.fst hB
    have h1 : (f 1).1 = (pairSlotsB j₀).2.1 := congrArg (fun x => x.2.1) hB
    have h2 : (f 2).1 = (pairSlotsB j₀).2.2.1 := congrArg (fun x => x.2.2.1) hB
    have h3 : (f 3).1 = (pairSlotsB j₀).2.2.2 := congrArg (fun x => x.2.2.2) hB
    fin_cases s <;> simp [mkGadgetMatch, h0, h1, h2, h3]

private theorem localPair_valid (j₀ : Fin 3) :
    (Function.Injective (mkGadgetMatch (pairSlotsA j₀)) ∧
      (∀ s, (mkGadgetMatch (pairSlotsA j₀) s).1 ≠ j₀) ∧
      (∀ s, gadgetAdj s (mkGadgetMatch (pairSlotsA j₀) s) = true)) ∧
    (Function.Injective (mkGadgetMatch (pairSlotsB j₀)) ∧
      (∀ s, (mkGadgetMatch (pairSlotsB j₀) s).1 ≠ j₀) ∧
      (∀ s, gadgetAdj s (mkGadgetMatch (pairSlotsB j₀) s) = true)) ∧
    mkGadgetMatch (pairSlotsA j₀) ≠ mkGadgetMatch (pairSlotsB j₀) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s₁ s₂ h
    revert j₀ s₁ s₂ h; decide
  · intro s
    revert j₀ s; decide
  · intro s
    revert j₀ s; decide
  · intro s₁ s₂ h
    revert j₀ s₁ s₂ h; decide
  · intro s
    revert j₀ s; decide
  · intro s
    revert j₀ s; decide
  · intro h
    have h0 := congrFun h 0
    revert j₀ h0; decide

/-- Local Fact 1 (for Lemma 20): deleting a single pair `{(j₀, false), (j₀, true)}` from the
gadget leaves an 8-cycle with exactly two valid local matchings of `Fin 4`. -/
private theorem localPairSwap_spec (j₀ : Fin 3) :
    ∀ φ : Fin 4 → Fin 3 × Bool,
      Function.Injective φ →
      (∀ s, (φ s).1 ≠ j₀) →
      (∀ s, gadgetAdj s (φ s) = true) →
      ∃! ψ : Fin 4 → Fin 3 × Bool,
        ψ ≠ φ ∧ Function.Injective ψ ∧ (∀ s, (ψ s).1 ≠ j₀) ∧
        (∀ s, gadgetAdj s (ψ s) = true) := by
  intro φ hinj hne hadj
  obtain ⟨hmA, hmB, hmAB⟩ := localPair_valid j₀
  rcases localPair_char j₀ φ hinj hne hadj with rfl | rfl
  · refine ⟨mkGadgetMatch (pairSlotsB j₀), ⟨hmAB.symm, hmB⟩, fun ψ ⟨hψne, hψi, hψn, hψa⟩ => ?_⟩
    rcases localPair_char j₀ ψ hψi hψn hψa with rfl | rfl
    · exact absurd rfl hψne
    · rfl
  · refine ⟨mkGadgetMatch (pairSlotsA j₀), ⟨hmAB, hmA⟩, fun ψ ⟨hψne, hψi, hψn, hψa⟩ => ?_⟩
    rcases localPair_char j₀ ψ hψi hψn hψa with rfl | rfl
    · rfl
    · exact absurd rfl hψne

private theorem pairTau_eq :
    ∀ (j₀ : Fin 3) (s : Fin 4),
      mkGadgetMatch (pairSlotsB j₀) s = mkGadgetMatch (pairSlotsA j₀) (pairTau j₀ s) := by
  decide

private theorem pairTau_sign : ∀ (j₀ : Fin 3), Perm.sign (pairTau j₀) = -1 := by
  decide

/-- Local Fact 1 (sign part): for any two distinct valid local matchings `φ, ψ` of `Fin 4` onto
`{o : Fin 3 × Bool | o.1 ≠ j₀}`, the unique permutation `σ : Perm (Fin 4)` with `ψ = φ ∘ σ`
has `Perm.sign σ = -1` (it is a 4-cycle). -/
private theorem localPair_sign_neg_one (j₀ : Fin 3) {φ ψ : Fin 4 → Fin 3 × Bool}
    (hφi : Function.Injective φ) (hφn : ∀ s, (φ s).1 ≠ j₀) (hφa : ∀ s, gadgetAdj s (φ s) = true)
    (hψi : Function.Injective ψ) (hψn : ∀ s, (ψ s).1 ≠ j₀) (hψa : ∀ s, gadgetAdj s (ψ s) = true)
    (hne : ψ ≠ φ) (σ : Perm (Fin 4)) (hσ : ∀ s, ψ s = φ (σ s)) :
    Perm.sign σ = -1 := by
  obtain ⟨hmA, hmB, _⟩ := localPair_valid j₀
  rcases localPair_char j₀ φ hφi hφn hφa with rfl | rfl <;>
    rcases localPair_char j₀ ψ hψi hψn hψa with rfl | rfl
  · exact absurd rfl hne
  · have hσeq : σ = pairTau j₀ :=
      Equiv.ext fun s => hmA.1 ((hσ s).symm.trans (pairTau_eq j₀ s))
    rw [hσeq, pairTau_sign j₀]
  · have hσeq : σ = (pairTau j₀)⁻¹ := Equiv.ext fun s => hmB.1 (by
      rw [← hσ s, pairTau_eq j₀]
      simp)
    rw [hσeq, map_inv, pairTau_sign j₀]; rfl
  · exact absurd rfl hne

/-- Local Fact 2 (for Lemma 21): deleting two outer vertices `(j₁, b₁)` and `(j₂, b₂)` from
DISTINCT pairs (`j₁ ≠ j₂`) leaves a 6-cycle + 2-path with EXACTLY 2 valid local matchings of
`Fin 4`, and their relative permutation is a 3-cycle (hence EVEN, sign `+1`). -/
@[expose] def validUniformLocal (j₁ j₂ : Fin 3) (b₁ b₂ : Bool) :
    Finset (Fin 4 → Fin 3 × Bool) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    (∀ s, f s ≠ (j₁, b₁) ∧ f s ≠ (j₂, b₂)) ∧
    (∀ s, gadgetAdj s (f s) = true)

private def uniSlotsA (a c : Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  match a, c with
  | 0, 1 => (2, 1, 2, 0)
  | 1, 0 => (2, 1, 2, 0)
  | 0, 2 => (1, 2, 0, 1)
  | 2, 0 => (1, 2, 0, 1)
  | 1, 2 => (0, 1, 2, 0)
  | 2, 1 => (0, 1, 2, 0)
  | _, _ => (0, 0, 0, 0)

private def uniSlotsB (a c : Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  match a, c with
  | 0, 1 => (2, 2, 0, 1)
  | 1, 0 => (2, 2, 0, 1)
  | 0, 2 => (1, 1, 2, 0)
  | 2, 0 => (1, 1, 2, 0)
  | 1, 2 => (0, 2, 0, 1)
  | 2, 1 => (0, 2, 0, 1)
  | _, _ => (0, 0, 0, 0)

private def uniSlotsOk (a c g0 g1 g2 g3 : Fin 3) : Bool :=
  let o0 := (g0, innerBit 0 g0)
  let o1 := (g1, innerBit 1 g1)
  let o2 := (g2, innerBit 2 g2)
  let o3 := (g3, innerBit 3 g3)
  let hyp := (a != c) &&
    (o0 != (a, false)) && (o0 != (c, false)) &&
    (o1 != (a, false)) && (o1 != (c, false)) &&
    (o2 != (a, false)) && (o2 != (c, false)) &&
    (o3 != (a, false)) && (o3 != (c, false)) &&
    (o0 != o1) && (o0 != o2) && (o0 != o3) && (o1 != o2) && (o1 != o3) && (o2 != o3)
  !hyp || ((g0, g1, g2, g3) == uniSlotsA a c) || ((g0, g1, g2, g3) == uniSlotsB a c)

private theorem uniSlotsOk_all :
    (List.finRange 3).all (fun a =>
      (List.finRange 3).all (fun c =>
        (List.finRange 3).all (fun g0 =>
          (List.finRange 3).all (fun g1 =>
            (List.finRange 3).all (fun g2 =>
              (List.finRange 3).all (fun g3 => uniSlotsOk a c g0 g1 g2 g3)))))) = true := by
  decide

private theorem uniSlots_decide (a c g0 g1 g2 g3 : Fin 3) (hac : a ≠ c)
    (h1 : (g0, innerBit 0 g0) ≠ (a, false) ∧ (g0, innerBit 0 g0) ≠ (c, false) ∧
          (g1, innerBit 1 g1) ≠ (a, false) ∧ (g1, innerBit 1 g1) ≠ (c, false) ∧
          (g2, innerBit 2 g2) ≠ (a, false) ∧ (g2, innerBit 2 g2) ≠ (c, false) ∧
          (g3, innerBit 3 g3) ≠ (a, false) ∧ (g3, innerBit 3 g3) ≠ (c, false))
    (h2 : (g0, innerBit 0 g0) ≠ (g1, innerBit 1 g1) ∧
          (g0, innerBit 0 g0) ≠ (g2, innerBit 2 g2) ∧
          (g0, innerBit 0 g0) ≠ (g3, innerBit 3 g3) ∧
          (g1, innerBit 1 g1) ≠ (g2, innerBit 2 g2) ∧
          (g1, innerBit 1 g1) ≠ (g3, innerBit 3 g3) ∧
          (g2, innerBit 2 g2) ≠ (g3, innerBit 3 g3)) :
    (g0, g1, g2, g3) = uniSlotsA a c ∨ (g0, g1, g2, g3) = uniSlotsB a c := by
  have h := uniSlotsOk_all
  simp only [List.all_eq_true] at h
  have hok := h a (List.mem_finRange _) c (List.mem_finRange _) g0 (List.mem_finRange _)
    g1 (List.mem_finRange _) g2 (List.mem_finRange _) g3 (List.mem_finRange _)
  unfold uniSlotsOk at hok
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_iff_eq, bne_eq_false_iff_eq] at hok
  rcases hok with (hfalse | hA) | hB
  · exfalso
    rcases hfalse with
      ((((((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he)
        | he) | he) | he) | he)
    · exact hac he
    · exact h1.1 he
    · exact h1.2.1 he
    · exact h1.2.2.1 he
    · exact h1.2.2.2.1 he
    · exact h1.2.2.2.2.1 he
    · exact h1.2.2.2.2.2.1 he
    · exact h1.2.2.2.2.2.2.1 he
    · exact h1.2.2.2.2.2.2.2 he
    · exact h2.1 he
    · exact h2.2.1 he
    · exact h2.2.2.1 he
    · exact h2.2.2.2.1 he
    · exact h2.2.2.2.2.1 he
    · exact h2.2.2.2.2.2 he
  · exact Or.inl hA
  · exact Or.inr hB

private theorem uniSlots_valid_decide :
    ∀ (a c : Fin 3), a ≠ c →
      ((∀ s₁ s₂, mkGadgetMatch (uniSlotsA a c) s₁ = mkGadgetMatch (uniSlotsA a c) s₂ → s₁ = s₂) ∧
       (∀ s, mkGadgetMatch (uniSlotsA a c) s ≠ (a, false) ∧
             mkGadgetMatch (uniSlotsA a c) s ≠ (c, false)) ∧
       (∀ s, gadgetAdj s (mkGadgetMatch (uniSlotsA a c) s) = true)) ∧
      ((∀ s₁ s₂, mkGadgetMatch (uniSlotsB a c) s₁ = mkGadgetMatch (uniSlotsB a c) s₂ → s₁ = s₂) ∧
       (∀ s, mkGadgetMatch (uniSlotsB a c) s ≠ (a, false) ∧
             mkGadgetMatch (uniSlotsB a c) s ≠ (c, false)) ∧
       (∀ s, gadgetAdj s (mkGadgetMatch (uniSlotsB a c) s) = true)) ∧
      mkGadgetMatch (uniSlotsA a c) 1 ≠ mkGadgetMatch (uniSlotsB a c) 1 := by
  decide

theorem localUniform_card_and_sign {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    ∃ f₁ f₂ : Fin 4 → Fin 3 × Bool,
      f₁ ≠ f₂ ∧
      (∀ f, f ∈ validUniformLocal j₁ j₂ b₁ b₂ ↔ f = f₁ ∨ f = f₂) ∧
      ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧ ∀ s, f₂ s = f₁ (σ s) := by
  suffices hbase : ∀ (a c : Fin 3), a ≠ c →
      ∃ f₁ f₂ : Fin 4 → Fin 3 × Bool,
        f₁ ≠ f₂ ∧
        (∀ f, f ∈ validUniformLocal a c false false ↔ f = f₁ ∨ f = f₂) ∧
        ∃ σ : Perm (Fin 4), Perm.sign σ = 1 ∧ ∀ s, f₂ s = f₁ (σ s) by
    let k : Fin 3 := ⟨3 - j₁.val - j₂.val, by have := Fin.val_ne_of_ne hne; omega⟩
    have hkj1 : k ≠ j₁ := fun h => by
      have h1 : 3 - j₁.val - j₂.val = j₁.val := congrArg Fin.val h
      have h2 := Fin.val_ne_of_ne hne
      omega
    have hkj2 : k ≠ j₂ := fun h => by
      have h1 : 3 - j₁.val - j₂.val = j₂.val := congrArg Fin.val h
      have h2 := Fin.val_ne_of_ne hne
      omega
    let αI : Perm (Fin 4) :=
      (if b₁ then gadgetFlipInner j₁ k else 1) * (if b₂ then gadgetFlipInner j₂ k else 1)
    let αO : Perm (Fin 3 × Bool) :=
      (if b₁ then gadgetFlipOuter j₁ k else 1) * (if b₂ then gadgetFlipOuter j₂ k else 1)
    have hα_adj : ∀ s o, gadgetAdj (αI s) (αO o) = gadgetAdj s o := by
      intro s o
      dsimp only [αI, αO]
      cases b₁ <;> cases b₂ <;>
        simp [gadgetAdj_flip hkj1.symm, gadgetAdj_flip hkj2.symm]
    have hα_j1 : αO (j₁, false) = (j₁, b₁) := by
      dsimp only [αO]
      cases b₁ <;> cases b₂ <;>
        simp [gadgetFlipOuter_apply, hne, hkj1.symm]
    have hα_j2 : αO (j₂, false) = (j₂, b₂) := by
      dsimp only [αO]
      cases b₁ <;> cases b₂ <;>
        simp [gadgetFlipOuter_apply, hne.symm, hkj2.symm]
    obtain ⟨g₁, g₂, hgne, hgmem, σ, hσsign, hσeq⟩ := hbase j₁ j₂ hne
    refine ⟨fun s => αO (g₁ (αI⁻¹ s)), fun s => αO (g₂ (αI⁻¹ s)), ?_, ?_,
      αI * σ * αI⁻¹, ?_, ?_⟩
    · intro heq
      apply hgne
      funext s
      have := congrFun heq (αI s)
      simp only [Perm.inv_def, Equiv.symm_apply_apply] at this
      exact αO.injective this
    · intro f
      let g : Fin 4 → Fin 3 × Bool := fun s => αO⁻¹ (f (αI s))
      have hfg : f = fun s => αO (g (αI⁻¹ s)) := by
        funext s; simp [g]
      have hmem_iff : f ∈ validUniformLocal j₁ j₂ b₁ b₂ ↔
          g ∈ validUniformLocal j₁ j₂ false false := by
        simp only [validUniformLocal, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hfi, hfn, hfa⟩
          refine ⟨fun s₁ s₂ h => αI.injective (hfi (αO⁻¹.injective h)), fun s => ?_, fun s => ?_⟩
          · constructor
            · intro h
              have h1 := congrArg αO h
              simp only [g, Perm.inv_def, Equiv.apply_symm_apply, hα_j1] at h1
              exact (hfn (αI s)).1 h1
            · intro h
              have h1 := congrArg αO h
              simp only [g, Perm.inv_def, Equiv.apply_symm_apply, hα_j2] at h1
              exact (hfn (αI s)).2 h1
          · have h1 := hα_adj s (g s)
            have h2 : αO (g s) = f (αI s) := by simp [g]
            rw [h2] at h1
            exact h1.symm.trans (hfa (αI s))
        · rintro ⟨hgi, hgn, hga⟩
          rw [hfg]
          refine ⟨fun s₁ s₂ h => αI⁻¹.injective (hgi (αO.injective h)), fun s => ?_, fun s => ?_⟩
          · constructor
            · intro h
              rw [← hα_j1] at h
              exact (hgn (αI⁻¹ s)).1 (αO.injective h)
            · intro h
              rw [← hα_j2] at h
              exact (hgn (αI⁻¹ s)).2 (αO.injective h)
          · have h1 := hα_adj (αI⁻¹ s) (g (αI⁻¹ s))
            have h2 : αI (αI⁻¹ s) = s := by simp
            rw [h2] at h1
            exact h1.trans (hga (αI⁻¹ s))
      rw [hmem_iff, hgmem g]
      constructor
      · rintro (rfl | rfl)
        · left; exact hfg
        · right; exact hfg
      · rintro (rfl | rfl)
        · left; funext s; simp [g]
        · right; funext s; simp [g]
    · rw [map_mul, map_mul, map_inv, hσsign]; simp
    · intro s
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      rw [hσeq]
  -- Base case: `b₁ = false`, `b₂ = false`, for any `a ≠ c : Fin 3`.
  intro a c hac
  obtain ⟨hvA, hvB, hne1⟩ := uniSlots_valid_decide a c hac
  let f₁ := mkGadgetMatch (uniSlotsA a c)
  let f₂ := mkGadgetMatch (uniSlotsB a c)
  have hchar : ∀ f : Fin 4 → Fin 3 × Bool,
      f ∈ validUniformLocal a c false false ↔ f = f₁ ∨ f = f₂ := by
    intro f
    simp only [validUniformLocal, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfi, hfn, hfa⟩
      have heq : ∀ s, f s = ((f s).1, innerBit s (f s).1) := fun s => gadgetAdj_eq_true_snd (hfa s)
      have hne' : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
          ((f s₁).1, innerBit s₁ (f s₁).1) ≠ ((f s₂).1, innerBit s₂ (f s₂).1) := fun s₁ s₂ hs h =>
        hs (hfi ((heq s₁).trans (h.trans (heq s₂).symm)))
      have hfn' : ∀ s, ((f s).1, innerBit s (f s).1) ≠ (a, false) ∧
          ((f s).1, innerBit s (f s).1) ≠ (c, false) := fun s => by rw [← heq s]; exact hfn s
      have hdec := uniSlots_decide a c (f 0).1 (f 1).1 (f 2).1 (f 3).1 hac
        ⟨(hfn' 0).1, (hfn' 0).2, (hfn' 1).1, (hfn' 1).2,
         (hfn' 2).1, (hfn' 2).2, (hfn' 3).1, (hfn' 3).2⟩
        ⟨hne' 0 1 (by decide), hne' 0 2 (by decide), hne' 0 3 (by decide),
         hne' 1 2 (by decide), hne' 1 3 (by decide), hne' 2 3 (by decide)⟩
      rcases hdec with hA | hB
      · left
        funext s; rw [heq s]
        have h0 : (f 0).1 = (uniSlotsA a c).1 := congrArg Prod.fst hA
        have h1 : (f 1).1 = (uniSlotsA a c).2.1 := congrArg (fun x => x.2.1) hA
        have h2 : (f 2).1 = (uniSlotsA a c).2.2.1 := congrArg (fun x => x.2.2.1) hA
        have h3 : (f 3).1 = (uniSlotsA a c).2.2.2 := congrArg (fun x => x.2.2.2) hA
        fin_cases s <;> simp [f₁, mkGadgetMatch, h0, h1, h2, h3]
      · right
        funext s; rw [heq s]
        have h0 : (f 0).1 = (uniSlotsB a c).1 := congrArg Prod.fst hB
        have h1 : (f 1).1 = (uniSlotsB a c).2.1 := congrArg (fun x => x.2.1) hB
        have h2 : (f 2).1 = (uniSlotsB a c).2.2.1 := congrArg (fun x => x.2.2.1) hB
        have h3 : (f 3).1 = (uniSlotsB a c).2.2.2 := congrArg (fun x => x.2.2.2) hB
        fin_cases s <;> simp [f₂, mkGadgetMatch, h0, h1, h2, h3]
    · rintro (rfl | rfl)
      · exact ⟨fun _ _ h => hvA.1 _ _ h, hvA.2.1, hvA.2.2⟩
      · exact ⟨fun _ _ h => hvB.1 _ _ h, hvB.2.1, hvB.2.2⟩
  have hfne : f₁ ≠ f₂ := fun h => hne1 (congrFun h 1)
  let σ : Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  refine ⟨f₁, f₂, hfne, hchar, ?_⟩
  have hcases : (∀ s, mkGadgetMatch (uniSlotsB a c) s =
          mkGadgetMatch (uniSlotsA a c) (σ s)) ∨
      (∀ s, mkGadgetMatch (uniSlotsB a c) s =
          mkGadgetMatch (uniSlotsA a c) (σ⁻¹ s)) := by
    dsimp only [σ]
    fin_cases a <;> fin_cases c <;>
      first | exact absurd rfl hac | (left; decide) | (right; decide)
  have hσ_sign : Perm.sign σ = 1 := by
    dsimp only [σ]
    rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    rfl
  rcases hcases with h1 | h2
  · exact ⟨σ, hσ_sign, h1⟩
  · exact ⟨σ⁻¹, by rw [map_inv, hσ_sign]; rfl, h2⟩

/-! ### The CFI Graph `Γ̂` and its Biadjacency Matrix -/

/-- The common vertex type for each bipartition class (`X` and `Y`) of `Γ̂`:
`Sum.inl (w, s)` is an inner vertex (`4m` vertices) and `Sum.inr (w, j, b)` is an outer vertex
(`6m` vertices), total `10m` vertices per side. -/
abbrev CfiV (m : ℕ) := (Fin m × Fin 4) ⊕ (Fin m × Fin 3 × Bool)

private def boolEquivFin2Local : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Explicit bijection `CfiV m ≃ Fin (10 * m)`. -/
def cfiVEquiv (m : ℕ) : CfiV m ≃ Fin (10 * m) :=
  ((Equiv.prodComm (Fin m) (Fin 4)).trans (finProdFinEquiv)).sumCongr
    ((Equiv.prodCongr (Equiv.refl (Fin m))
      ((Equiv.prodCongr (Equiv.refl (Fin 3)) boolEquivFin2Local).trans finProdFinEquiv)).trans
      ((Equiv.prodComm (Fin m) (Fin (3 * 2))).trans finProdFinEquiv))
  |>.trans (finSumFinEquiv.trans (finCongr (by ring)))

/-- Biadjacency predicate of `Γ̂` between `X = CfiV m` and `Y = CfiV m`:
* `inl (u, s) ∈ I_u ⊆ X` connects to `inr (u, j, b) ∈ O_u ⊆ Y` when `gadgetAdj s (j, b)`.
* `inr (v, j, b) ∈ O_v ⊆ X` connects to `inl (v, s) ∈ I_v ⊆ Y` when `gadgetAdj s (j, b)`.
* `inr (v, jv, bv) ∈ O_v ⊆ X` connects to `inr (u, ju, bu) ∈ O_u ⊆ Y` when `rightNbr Γ v jv = u`,
  `leftNbr Γ u ju = v`, and `bv = bu` (the inter-gadget edges `e_0, e_1`). -/
@[expose] def cfiAdj {m : ℕ} (Γ : CubicBipartiteGraph m) : CfiV m → CfiV m → Bool
  | Sum.inl (u, s), Sum.inr (u', j, b) => (u == u') && gadgetAdj s (j, b)
  | Sum.inr (v, j, b), Sum.inl (v', s) => (v == v') && gadgetAdj s (j, b)
  | Sum.inr (v, jv, bv), Sum.inr (u, ju, bu) =>
      (Γ.rightNbr v jv == u) && (Γ.leftNbr u ju == v) && (bv == bu)
  | Sum.inl _, Sum.inl _ => false

/-- The `CfiV m × CfiV m` `{0, 1}`-biadjacency matrix of `Γ̂` over any semiring `R`. -/
@[expose] def cfiMatrix (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m) :
    Matrix (CfiV m) (CfiV m) R :=
  Matrix.of fun x y => if cfiAdj Γ x y = true then 1 else 0

/-- The `Fin (10 * m) × Fin (10 * m)` `{0, 1}`-biadjacency matrix of `Γ̂`. -/
@[expose] def cfiMatrixFin (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m) :
    Matrix (Fin (10 * m)) (Fin (10 * m)) R :=
  (cfiMatrix R Γ).reindex (cfiVEquiv m) (cfiVEquiv m)

theorem det_cfiMatrixFin (R : Type*) [CommRing R] {m : ℕ} (Γ : CubicBipartiteGraph m) :
    (cfiMatrixFin R Γ).det = (cfiMatrix R Γ).det :=
  Matrix.det_reindex_self (cfiVEquiv m) (cfiMatrix R Γ)

/-- The finite set of perfect matchings of `Γ̂`, viewed as permutations `μ : Perm (CfiV m)`. -/
@[expose] def cfiMatchings {m : ℕ} (Γ : CubicBipartiteGraph m) : Finset (Perm (CfiV m)) :=
  Finset.univ.filter fun μ => ∀ x : CfiV m, cfiAdj Γ x (μ x) = true

/-- Leibniz expansion: `det(cfiMatrix R Γ) = ∑_{μ ∈ cfiMatchings Γ} sgn(μ)`. -/
theorem det_cfiMatrix_eq_sum_matchings (R : Type*) [CommRing R] {m : ℕ}
    (Γ : CubicBipartiteGraph m) :
    (cfiMatrix R Γ).det = ∑ μ ∈ cfiMatchings Γ, ((Perm.sign μ : ℤ) : R) := by
  rw [Matrix.det_apply]
  have hterm : ∀ μ : Perm (CfiV m),
      (∏ x : CfiV m, cfiMatrix R Γ (μ x) x) =
        if ∀ x, cfiAdj Γ (μ x) x = true then 1 else 0 := by
    intro μ
    split_ifs with hall
    · exact Finset.prod_eq_one fun x _ => by simp [cfiMatrix, hall x]
    · push Not at hall
      obtain ⟨x, hx⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      simp [cfiMatrix, hx]
  -- Reindex `μ ↦ μ⁻¹` so `cfiMatrix R Γ (μ x) x` becomes `cfiMatrix R Γ x (μ x)`.
  rw [← Equiv.sum_comp (Equiv.inv (Perm (CfiV m)))]
  simp only [Equiv.inv_apply, map_inv, hterm, Units.smul_def, zsmul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.univ.filter fun μ : Perm (CfiV m) => ∀ x, cfiAdj Γ (μ⁻¹ x) x = true) =
      cfiMatchings Γ := by
    ext μ
    simp only [cfiMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h x
      simpa using h (μ x)
    · intro h x
      simpa using h (μ⁻¹ x)
  rw [hfilt]
  refine Finset.sum_congr rfl fun μ _ => by simp

/-! ### Structure of Matchings and Lemma 20 (Non-Uniform Cancellation) -/

/-- Whether outer vertex `(u, j, b) ∈ O_u ⊆ Y` is matched by `μ` via an inter-gadget edge. -/
@[expose] def isInterEdgeLeft {m : ℕ} (μ : Perm (CfiV m)) (u : Fin m) (j : Fin 3) (b : Bool) :
    Bool :=
  match μ⁻¹ (Sum.inr (u, j, b)) with
  | Sum.inr _ => true
  | Sum.inl _ => false

/-- A matching `μ` of `Γ̂` is *uniform* if for every `u ∈ U` and slot `j : Fin 3`, at most one
of `e_0, e_1` is in `μ`. -/
@[expose] def isUniformMatching {m : ℕ} (μ : Perm (CfiV m)) : Bool :=
  decide (∀ p : Fin m × Fin 3,
    !(isInterEdgeLeft μ p.1 p.2 false && isInterEdgeLeft μ p.1 p.2 true) = true)

/-- The finite set of uniform perfect matchings of `Γ̂`. -/
@[expose] def cfiUniformMatchings {m : ℕ} (Γ : CubicBipartiteGraph m) : Finset (Perm (CfiV m)) :=
  (cfiMatchings Γ).filter fun μ => isUniformMatching μ = true

/-- Lift a permutation `σ : Perm (Fin 4)` on the inner gadget `I_{u₀} ⊆ X` to `Perm (CfiV m)`. -/
@[expose] def liftInnerX {m : ℕ} (u₀ : Fin m) (σ : Perm (Fin 4)) : Perm (CfiV m) where
  toFun
    | Sum.inl (u, s) => Sum.inl (u, if u = u₀ then σ s else s)
    | Sum.inr o => Sum.inr o
  invFun
    | Sum.inl (u, s) => Sum.inl (u, if u = u₀ then σ⁻¹ s else s)
    | Sum.inr o => Sum.inr o
  left_inv := by
    rintro (⟨u, s⟩ | o)
    · by_cases h : u = u₀ <;> simp [h]
    · rfl
  right_inv := by
    rintro (⟨u, s⟩ | o)
    · by_cases h : u = u₀ <;> simp [h]
    · rfl

theorem sign_liftInnerX {m : ℕ} (u₀ : Fin m) (σ : Perm (Fin 4)) :
    Perm.sign (liftInnerX u₀ σ) = Perm.sign σ := by
  let emb : Fin 4 ↪ CfiV m :=
    ⟨fun s => Sum.inl (u₀, s), fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').2⟩
  have hEq : liftInnerX u₀ σ = σ.extendDomain (Equiv.ofInjective emb emb.injective) := by
    ext x
    rcases x with ⟨u, s⟩ | o
    · by_cases h : u = u₀
      · subst h
        change Sum.inl (u, if u = u then σ s else s) =
          (σ.extendDomain (Equiv.ofInjective emb emb.injective))
            ((Equiv.ofInjective emb emb.injective) s)
        rw [Perm.extendDomain_apply_image]
        simp only [↓reduceIte]
        rfl
      · have hnot : Sum.inl (u, s) ∉ Set.range emb := by
          rintro ⟨t, ht⟩; injection ht with ht'; exact h (Prod.mk.inj ht').1.symm
        rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
        simp [liftInnerX, h]
    · have hnot : Sum.inr o ∉ Set.range emb := by rintro ⟨t, ht⟩; exact Sum.inl_ne_inr ht
      rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
      rfl
  rw [hEq, Perm.sign_extendDomain]

/-- Helper: in any matching `μ ∈ cfiMatchings Γ`, inner vertices `inl (u, s)` map to
`inr (u, ·)`. -/
theorem cfiMatch_inl_left {m : ℕ} {Γ : CubicBipartiteGraph m} {μ : Perm (CfiV m)}
    (hμ : μ ∈ cfiMatchings Γ) (u : Fin m) (s : Fin 4) :
    ∃ o : Fin 3 × Bool, μ (Sum.inl (u, s)) = Sum.inr (u, o) ∧ gadgetAdj s o = true := by
  have h := (Finset.mem_filter.mp hμ).2 (Sum.inl (u, s))
  cases hμx : μ (Sum.inl (u, s)) with
  | inl p => rw [hμx] at h; simp [cfiAdj] at h
  | inr p =>
    rcases p with ⟨u', j, b⟩
    rw [hμx] at h
    simp only [cfiAdj, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨(j, b), by rw [h.1], h.2⟩

/-- Helper: in any matching `μ ∈ cfiMatchings Γ`, `μ⁻¹ (inl (v, s))` is `inr (v, ·)`. -/
theorem cfiMatch_inl_right {m : ℕ} {Γ : CubicBipartiteGraph m} {μ : Perm (CfiV m)}
    (hμ : μ ∈ cfiMatchings Γ) (v : Fin m) (s : Fin 4) :
    ∃ o : Fin 3 × Bool, μ⁻¹ (Sum.inl (v, s)) = Sum.inr (v, o) ∧ gadgetAdj s o = true := by
  have h := (Finset.mem_filter.mp hμ).2 (μ⁻¹ (Sum.inl (v, s)))
  have h1 : μ (μ⁻¹ (Sum.inl (v, s))) = Sum.inl (v, s) := by simp
  rw [h1] at h
  cases hμx : μ⁻¹ (Sum.inl (v, s)) with
  | inl p => rw [hμx] at h; simp [cfiAdj] at h
  | inr p =>
    rcases p with ⟨v', j, b⟩
    rw [hμx] at h
    simp only [cfiAdj, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨(j, b), by rw [h.1], h.2⟩

/-- Helper: if `isInterEdgeLeft μ u j b = true`, then `μ⁻¹ (inr (u, j, b)) = inr (v, jv, b)`. -/
theorem cfiMatch_inter_right {m : ℕ} {Γ : CubicBipartiteGraph m} {μ : Perm (CfiV m)}
    (hμ : μ ∈ cfiMatchings Γ) {u : Fin m} {j : Fin 3} {b : Bool}
    (hi : isInterEdgeLeft μ u j b = true) :
    μ⁻¹ (Sum.inr (u, j, b)) =
      Sum.inr (Γ.leftNbr u j, Γ.rightSlot u (Γ.leftNbr u j) (Γ.adj_leftNbr u j), b) := by
  have h := (Finset.mem_filter.mp hμ).2 (μ⁻¹ (Sum.inr (u, j, b)))
  have h1 : μ (μ⁻¹ (Sum.inr (u, j, b))) = Sum.inr (u, j, b) := by simp
  rw [h1] at h
  unfold isInterEdgeLeft at hi
  cases hpre : μ⁻¹ (Sum.inr (u, j, b)) with
  | inl p => rw [hpre] at hi; simp at hi
  | inr p =>
    rcases p with ⟨v, jv, bv⟩
    rw [hpre] at h
    simp only [cfiAdj, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hr, hl⟩, hb⟩ := h
    subst hl hb
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (Γ.rightNbr (Γ.leftNbr u j)).injective
      (hr.trans (Γ.rightNbr_rightSlot (Γ.adj_leftNbr u j)).symm)

/-- **Lemma 20**: Non-uniform perfect matchings of `Γ̂` cancel in opposite-sign pairs, so
`det(M)` equals the signed sum over uniform matchings only. -/
theorem det_cfiMatrix_eq_sum_uniform (R : Type*) [CommRing R] {m : ℕ}
    (Γ : CubicBipartiteGraph m) :
    (cfiMatrix R Γ).det = ∑ μ ∈ cfiUniformMatchings Γ, ((Perm.sign μ : ℤ) : R) := by
  rw [det_cfiMatrix_eq_sum_matchings]
  let nonUni := (cfiMatchings Γ).filter fun μ => isUniformMatching μ = false
  have hpart : cfiMatchings Γ = cfiUniformMatchings Γ ∪ nonUni := by
    ext μ
    simp only [cfiUniformMatchings, nonUni, Finset.mem_union, Finset.mem_filter]
    cases isUniformMatching μ <;> simp
  have hdisj : Disjoint (cfiUniformMatchings Γ) nonUni := by
    rw [Finset.disjoint_left]
    intro μ h1 h2
    simp only [cfiUniformMatchings, nonUni, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2; exact Bool.false_ne_true h2.2.symm
  rw [hpart, Finset.sum_union hdisj]
  suffices hzero : ∑ μ ∈ nonUni, ((Perm.sign μ : ℤ) : R) = 0 by rw [hzero, add_zero]
  -- Construct a fixed-point-free sign-reversing involution `inv` on `nonUni`.
  -- For `μ ∈ nonUni`, find the smallest `(u₀, j₀)` (via `finProdFinEquiv`) with both bits
  -- inter-edge.
  have hex_pair : ∀ μ ∈ nonUni, ∃ p : Fin m × Fin 3,
      isInterEdgeLeft μ p.1 p.2 false = true ∧ isInterEdgeLeft μ p.1 p.2 true = true := by
    intro μ hμ
    have hnu := (Finset.mem_filter.mp hμ).2
    unfold isUniformMatching at hnu
    simp only [decide_eq_false_iff_not, not_forall] at hnu
    obtain ⟨p, hp⟩ := hnu
    refine ⟨p, ?_⟩
    revert hp
    cases isInterEdgeLeft μ p.1 p.2 false <;> cases isInterEdgeLeft μ p.1 p.2 true <;> simp
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : nonUni = ∅ := by
      ext μ
      simp only [nonUni, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro ⟨_, hnu⟩
      have : isUniformMatching μ = true := by
        unfold isUniformMatching
        simp only [decide_eq_true_eq]
        intro p; exact Fin.elim0 p.1
      rw [this] at hnu; exact Bool.false_ne_true hnu.symm
    rw [hemp, Finset.sum_empty]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  let getPair (μ : Perm (CfiV m)) : Fin m × Fin 3 :=
    let S := Finset.univ.filter fun p : Fin m × Fin 3 =>
      isInterEdgeLeft μ p.1 p.2 false = true ∧ isInterEdgeLeft μ p.1 p.2 true = true
    if hS : S.Nonempty then
      finProdFinEquiv.symm ((S.image finProdFinEquiv).min' (hS.image _))
    else (⟨0, hmpos⟩, 0)
  have hgetPair_spec : ∀ μ ∈ nonUni,
      let p := getPair μ
      isInterEdgeLeft μ p.1 p.2 false = true ∧ isInterEdgeLeft μ p.1 p.2 true = true := by
    intro μ hμ
    obtain ⟨q, hq⟩ := hex_pair μ hμ
    have hSne : (Finset.univ.filter fun p : Fin m × Fin 3 =>
        isInterEdgeLeft μ p.1 p.2 false = true ∧ isInterEdgeLeft μ p.1 p.2 true = true).Nonempty :=
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    dsimp only [getPair]
    rw [dite_eq_left_of_eq_true (eq_true hSne)]
    have hmin_mem := Finset.min'_mem _ (hSne.image finProdFinEquiv)
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmin_mem
    have : finProdFinEquiv.symm ((Finset.image finProdFinEquiv _).min' (hSne.image _)) = p := by
      rw [← hpeq]; exact finProdFinEquiv.symm_apply_apply p
    rw [this]
    exact (Finset.mem_filter.mp hp).2
  -- For `μ ∈ nonUni`, extract the unique partner `inv μ ∈ nonUni` by swapping the local matching
  -- at `u₀ = (getPair μ).1` (which avoids `j₀ = (getPair μ).2`).
  have hpartner : ∀ μ ∈ nonUni, ∃! ν : Perm (CfiV m),
      ν ∈ nonUni ∧
      (∀ x, (∀ s, x ≠ Sum.inl ((getPair μ).1, s)) → ν x = μ x) ∧
      ν ≠ μ ∧
      Perm.sign ν = - Perm.sign μ := by
    intro μ hμ
    have hμm : μ ∈ cfiMatchings Γ := (Finset.mem_filter.mp hμ).1
    set u₀ := (getPair μ).1
    set j₀ := (getPair μ).2
    have hpair := hgetPair_spec μ hμ
    let φ : Fin 4 → Fin 3 × Bool := fun s => (cfiMatch_inl_left hμm u₀ s).choose
    have hφ_eq : ∀ s, μ (Sum.inl (u₀, s)) = Sum.inr (u₀, φ s) := fun s =>
      (cfiMatch_inl_left hμm u₀ s).choose_spec.1
    have hφ_adj : ∀ s, gadgetAdj s (φ s) = true := fun s =>
      (cfiMatch_inl_left hμm u₀ s).choose_spec.2
    have hφ_inj : Function.Injective φ := by
      intro s₁ s₂ h
      have h1 : μ (Sum.inl (u₀, s₁)) = μ (Sum.inl (u₀, s₂)) := by rw [hφ_eq, hφ_eq, h]
      have h2 := μ.injective h1
      injection h2 with h3
      exact (Prod.mk.inj h3).2
    have hφ_ne : ∀ s, (φ s).1 ≠ j₀ := by
      intro s heq
      have hpre : μ⁻¹ (Sum.inr (u₀, φ s)) = Sum.inl (u₀, s) := by
        rw [← hφ_eq s]; simp
      have hnot : isInterEdgeLeft μ u₀ (φ s).1 (φ s).2 = false := by
        unfold isInterEdgeLeft; rw [hpre]
      rw [heq] at hnot
      cases hb : (φ s).2
      · rw [hb] at hnot; rw [hpair.1] at hnot; exact Bool.false_ne_true hnot.symm
      · rw [hb] at hnot; rw [hpair.2] at hnot; exact Bool.false_ne_true hnot.symm
    obtain ⟨ψ, ⟨hψne, hψi, hψn, hψa⟩, hψuniq⟩ := localPairSwap_spec j₀ φ hφ_inj hφ_ne hφ_adj
    -- Both `φ` and `ψ` map `Fin 4` bijectively onto `{o : Fin 3 × Bool | o.1 ≠ j₀}` (size 4).
    have him_eq : ∀ o : Fin 3 × Bool, o.1 ≠ j₀ → (∃ s, φ s = o) ∧ (∃ s, ψ s = o) := by
      have hcard_S : ∀ j : Fin 3,
          (Finset.univ.filter fun o : Fin 3 × Bool => o.1 ≠ j).card = 4 := by
        decide
      have him_f : ∀ f : Fin 4 → Fin 3 × Bool, Function.Injective f → (∀ s, (f s).1 ≠ j₀) →
          Finset.univ.image f = Finset.univ.filter fun o : Fin 3 × Bool => o.1 ≠ j₀ := by
        intro f hfi hfn
        apply Finset.eq_of_subset_of_card_le
        · intro o ho
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ho
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfn s⟩
        · rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin, hcard_S j₀]
      intro o ho
      have ho_mem : o ∈ Finset.univ.filter (fun o : Fin 3 × Bool => o.1 ≠ j₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
      have h1 := Finset.mem_image.mp (him_f φ hφ_inj hφ_ne ▸ ho_mem)
      have h2 := Finset.mem_image.mp (him_f ψ hψi hψn ▸ ho_mem)
      exact ⟨⟨h1.choose, h1.choose_spec.2⟩, ⟨h2.choose, h2.choose_spec.2⟩⟩
    -- Build `σ : Perm (Fin 4)` with `ψ s = φ (σ s)`.
    let σFun : Fin 4 → Fin 4 := fun s => (him_eq (ψ s) (hψn s)).1.choose
    have hσFun : ∀ s, φ (σFun s) = ψ s := fun s => (him_eq (ψ s) (hψn s)).1.choose_spec
    have hσ_inj : Function.Injective σFun := fun s₁ s₂ h =>
      hψi ((hσFun s₁).symm.trans ((congrArg φ h).trans (hσFun s₂)))
    let σ : Perm (Fin 4) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    have hσ_spec : ∀ s, ψ s = φ (σ s) := fun s => (hσFun s).symm
    have hσ_sign : Perm.sign σ = -1 :=
      localPair_sign_neg_one j₀ hφ_inj hφ_ne hφ_adj hψi hψn hψa hψne σ hσ_spec
    let ν : Perm (CfiV m) := μ * liftInnerX u₀ σ
    have hν_out : ∀ x, (∀ s, x ≠ Sum.inl (u₀, s)) → ν x = μ x := by
      intro x hx
      simp only [ν, Perm.mul_apply]
      rcases x with ⟨u, s⟩ | o
      · have hne : u ≠ u₀ := fun h => hx s (by rw [h])
        simp [liftInnerX, hne]
      · rfl
    have hν_in : ∀ s, ν (Sum.inl (u₀, s)) = Sum.inr (u₀, ψ s) := by
      intro s
      simp only [ν, Perm.mul_apply]
      change μ (Sum.inl (u₀, if u₀ = u₀ then σ s else s)) = _
      simp [hφ_eq, hσ_spec]
    have hν_match : ν ∈ cfiMatchings Γ := by
      rw [cfiMatchings, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x => ?_⟩
      rcases x with ⟨u, s⟩ | o
      · by_cases hu : u = u₀
        · subst hu
          rw [hν_in s]
          simp [cfiAdj, hψa s]
        · rw [hν_out _ (fun s' h => hu (Prod.mk.inj (Sum.inl.inj h)).1)]
          exact (Finset.mem_filter.mp hμm).2 _
      · rw [hν_out _ (fun _ h => Sum.inr_ne_inl h)]
        exact (Finset.mem_filter.mp hμm).2 _
    have hν_inter : ∀ u j b, isInterEdgeLeft ν u j b = isInterEdgeLeft μ u j b := by
      intro u j b
      unfold isInterEdgeLeft
      have hpre : ν⁻¹ (Sum.inr (u, j, b)) = (liftInnerX u₀ σ)⁻¹ (μ⁻¹ (Sum.inr (u, j, b))) := by
        simp [ν, mul_inv_rev]
      rw [hpre]
      cases μ⁻¹ (Sum.inr (u, j, b)) with
      | inl p => rcases p with ⟨u', s'⟩; rfl
      | inr o => rfl
    have hν_nonUni : ν ∈ nonUni := by
      rw [Finset.mem_filter]
      refine ⟨hν_match, ?_⟩
      have : isUniformMatching ν = isUniformMatching μ := by
        unfold isUniformMatching; simp [hν_inter]
      rw [this]; exact (Finset.mem_filter.mp hμ).2
    have hν_ne : ν ≠ μ := by
      intro heq
      apply hψne
      funext s
      have h1 := congrArg (fun π : Perm (CfiV m) => π (Sum.inl (u₀, s))) heq
      rw [hν_in s, hφ_eq s] at h1
      exact (Prod.mk.inj (Sum.inr.inj h1)).2
    have hν_sign : Perm.sign ν = - Perm.sign μ := by
      simp only [ν, map_mul, sign_liftInnerX, hσ_sign, mul_neg, mul_one]
    refine ⟨ν, ⟨hν_nonUni, hν_out, hν_ne, hν_sign⟩, ?_⟩
    intro ν' ⟨hν'nu, hν'out, hν'ne, _⟩
    have hν'm : ν' ∈ cfiMatchings Γ := (Finset.mem_filter.mp hν'nu).1
    let ψ' : Fin 4 → Fin 3 × Bool := fun s => (cfiMatch_inl_left hν'm u₀ s).choose
    have hψ'_eq : ∀ s, ν' (Sum.inl (u₀, s)) = Sum.inr (u₀, ψ' s) := fun s =>
      (cfiMatch_inl_left hν'm u₀ s).choose_spec.1
    have hψ'_adj : ∀ s, gadgetAdj s (ψ' s) = true := fun s =>
      (cfiMatch_inl_left hν'm u₀ s).choose_spec.2
    have hψ'_inj : Function.Injective ψ' := fun s₁ s₂ h => by
      have h1 : ν' (Sum.inl (u₀, s₁)) = ν' (Sum.inl (u₀, s₂)) := by rw [hψ'_eq, hψ'_eq, h]
      exact (Prod.mk.inj (Sum.inl.inj (ν'.injective h1))).2
    have hψ'_ne_j0 : ∀ s, (ψ' s).1 ≠ j₀ := by
      intro s heq
      have h1 : isInterEdgeLeft μ u₀ j₀ (ψ' s).2 = true := by
        cases hb : (ψ' s).2
        · exact hpair.1
        · exact hpair.2
      have hpre := cfiMatch_inter_right hμm h1
      set x_in : CfiV m :=
        Sum.inr (Γ.leftNbr u₀ j₀, Γ.rightSlot u₀ (Γ.leftNbr u₀ j₀) (Γ.adj_leftNbr u₀ j₀), (ψ' s).2)
      have hμ_xin : μ x_in = Sum.inr (u₀, j₀, (ψ' s).2) := by
        have := congrArg μ hpre
        simpa [x_in] using this.symm
      have hν'_xin : ν' x_in = Sum.inr (u₀, j₀, (ψ' s).2) := by
        rw [hν'out x_in (fun _ h => Sum.inr_ne_inl h), hμ_xin]
      have heq_y : ν' (Sum.inl (u₀, s)) = ν' x_in := by
        rw [hψ'_eq s, hν'_xin]; congr 2; exact Prod.ext heq rfl
      exact Sum.inl_ne_inr (ν'.injective heq_y)
    have hψ'_ne_φ : ψ' ≠ φ := by
      intro heq
      apply hν'ne
      ext x
      rcases x with ⟨u, s⟩ | o
      · by_cases hu : u = u₀
        · subst hu; rw [hψ'_eq s, hφ_eq s, heq]
        · exact hν'out _ (fun _ h => hu (Prod.mk.inj (Sum.inl.inj h)).1)
      · exact hν'out _ (fun _ h => Sum.inr_ne_inl h)
    have hψ'_eq_ψ : ψ' = ψ := hψuniq ψ' ⟨hψ'_ne_φ, hψ'_inj, hψ'_ne_j0, hψ'_adj⟩
    ext x
    rcases x with ⟨u, s⟩ | o
    · by_cases hu : u = u₀
      · subst hu; rw [hψ'_eq s, hν_in s, hψ'_eq_ψ]
      · rw [hν'out _ (fun _ h => hu (Prod.mk.inj (Sum.inl.inj h)).1),
          hν_out _ (fun _ h => hu (Prod.mk.inj (Sum.inl.inj h)).1)]
    · rw [hν'out _ (fun _ h => Sum.inr_ne_inl h), hν_out _ (fun _ h => Sum.inr_ne_inl h)]
  -- Use `Finset.sum_involution` with the unique partner `f μ`!
  let f : ∀ μ ∈ nonUni, Perm (CfiV m) := fun μ hμ => (hpartner μ hμ).choose
  refine Finset.sum_involution (fun μ hμ => f μ hμ) ?_ ?_ ?_ ?_
  · intro μ hμ
    have hspec := (hpartner μ hμ).choose_spec.1
    have hsign := hspec.2.2.2
    rw [hsign, Units.val_neg, Int.cast_neg, add_neg_cancel]
  · intro μ hμ _
    exact (hpartner μ hμ).choose_spec.1.2.2.1
  · intro μ hμ
    exact (hpartner μ hμ).choose_spec.1.1
  · intro μ hμ
    set ν := f μ hμ
    have hν : ν ∈ nonUni := (hpartner μ hμ).choose_spec.1.1
    have hνout := (hpartner μ hμ).choose_spec.1.2.1
    have hνne := (hpartner μ hμ).choose_spec.1.2.2.1
    have hνsign := (hpartner μ hμ).choose_spec.1.2.2.2
    -- `getPair ν = getPair μ` because `ν` and `μ` agree outside `I_{u₀}`!
    have hinter_eq : ∀ u j b, isInterEdgeLeft ν u j b = isInterEdgeLeft μ u j b := by
      intro u j b
      unfold isInterEdgeLeft
      cases hpre : μ⁻¹ (Sum.inr (u, j, b)) with
      | inr o =>
        have hνo : ν (Sum.inr o) = Sum.inr (u, j, b) := by
          rw [hνout _ (fun _ h => Sum.inr_ne_inl h)]
          have := congrArg μ hpre; simpa using this.symm
        have hνpre : ν⁻¹ (Sum.inr (u, j, b)) = Sum.inr o := by
          rw [← hνo]; simp
        rw [hνpre]
      | inl p =>
        -- `ν⁻¹ (inr (u, j, b))` cannot be `inr o` since `ν (inr o) = μ (inr o) ≠ inr (u, j, b)`.
        cases hνpre : ν⁻¹ (Sum.inr (u, j, b)) with
        | inl _ => rfl
        | inr o =>
          have h1 : ν (Sum.inr o) = Sum.inr (u, j, b) := by
            have := congrArg ν hνpre; simpa using this.symm
          rw [hνout _ (fun _ h => Sum.inr_ne_inl h)] at h1
          have h2 : μ⁻¹ (Sum.inr (u, j, b)) = Sum.inr o := by rw [← h1]; simp
          rw [hpre] at h2; exact absurd h2 Sum.inl_ne_inr
    have hgp : getPair ν = getPair μ := by
      simp only [getPair, hinter_eq]
    have hμ_valid : μ ∈ nonUni ∧
        (∀ x, (∀ s, x ≠ Sum.inl ((getPair ν).1, s)) → μ x = ν x) ∧
        μ ≠ ν ∧ Perm.sign μ = - Perm.sign ν := by
      refine ⟨hμ, ?_, hνne.symm, by rw [hνsign, neg_neg]⟩
      intro x hx
      rw [hgp] at hx
      exact (hνout x hx).symm
    exact ((hpartner ν hν).choose_spec.2 μ hμ_valid).symm


/-! ### Public API Lemmas for `CFIGadget` -/

/-- `cfiAdj` between an inner left vertex and an outer vertex. -/
theorem cfiAdj_inl_inr {m : ℕ} (Γ : CubicBipartiteGraph m) (u u' : Fin m) (s : Fin 4)
    (o : Fin 3 × Bool) :
    cfiAdj Γ (Sum.inl (u, s)) (Sum.inr (u', o)) = ((u == u') && gadgetAdj s o) := by
  cases o; rfl

/-- `cfiAdj` between an outer vertex and an inner right vertex. -/
theorem cfiAdj_inr_inl {m : ℕ} (Γ : CubicBipartiteGraph m) (v v' : Fin m) (o : Fin 3 × Bool)
    (s : Fin 4) :
    cfiAdj Γ (Sum.inr (v, o)) (Sum.inl (v', s)) = ((v == v') && gadgetAdj s o) := by
  cases o; rfl

/-- `cfiAdj` between two outer vertices (inter-gadget edge). -/
theorem cfiAdj_inr_inr {m : ℕ} (Γ : CubicBipartiteGraph m) (v u : Fin m) (jv ju : Fin 3)
    (bv bu : Bool) :
    cfiAdj Γ (Sum.inr (v, jv, bv)) (Sum.inr (u, ju, bu)) =
      ((Γ.rightNbr v jv == u) && (Γ.leftNbr u ju == v) && (bv == bu)) := rfl

/-- `cfiAdj` between two inner vertices is `false`. -/
theorem cfiAdj_inl_inl {m : ℕ} (Γ : CubicBipartiteGraph m) (p q : Fin m × Fin 4) :
    cfiAdj Γ (Sum.inl p) (Sum.inl q) = false := rfl

/-- Entry formula for `cfiMatrix`. -/
theorem cfiMatrix_apply (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m)
    (x y : CfiV m) :
    cfiMatrix R Γ x y = if cfiAdj Γ x y = true then 1 else 0 := rfl

/-- Entry formula for `cfiMatrixFin`. -/
theorem cfiMatrixFin_apply (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m)
    (i j : Fin (10 * m)) :
    cfiMatrixFin R Γ i j = cfiMatrix R Γ ((cfiVEquiv m).symm i) ((cfiVEquiv m).symm j) := rfl

/-- Membership characterization for `cfiMatchings`. -/
theorem mem_cfiMatchings {m : ℕ} {Γ : CubicBipartiteGraph m} {μ : Perm (CfiV m)} :
    μ ∈ cfiMatchings Γ ↔ ∀ x : CfiV m, cfiAdj Γ x (μ x) = true := by
  simp [cfiMatchings]

/-- Characterization of `isInterEdgeLeft`. -/
theorem isInterEdgeLeft_def {m : ℕ} (μ : Perm (CfiV m)) (u : Fin m) (j : Fin 3) (b : Bool) :
    isInterEdgeLeft μ u j b =
      match μ⁻¹ (Sum.inr (u, j, b)) with | Sum.inr _ => true | Sum.inl _ => false := rfl

/-- Characterization of `isUniformMatching`. -/
theorem isUniformMatching_def {m : ℕ} (μ : Perm (CfiV m)) :
    isUniformMatching μ =
      decide (∀ p : Fin m × Fin 3,
        !(isInterEdgeLeft μ p.1 p.2 false && isInterEdgeLeft μ p.1 p.2 true) = true) := rfl

/-- Membership characterization for `validUniformLocal`. -/
theorem mem_validUniformLocal {j₁ j₂ : Fin 3} {b₁ b₂ : Bool} {f : Fin 4 → Fin 3 × Bool} :
    f ∈ validUniformLocal j₁ j₂ b₁ b₂ ↔
      Function.Injective f ∧ (∀ s, f s ≠ (j₁, b₁) ∧ f s ≠ (j₂, b₂)) ∧
      (∀ s, gadgetAdj s (f s) = true) := by
  simp [validUniformLocal]

/-- Action of `liftInnerX` on inner vertices. -/
theorem liftInnerX_inl {m : ℕ} (u₀ u : Fin m) (σ : Perm (Fin 4)) (s : Fin 4) :
    liftInnerX u₀ σ (Sum.inl (u, s)) = Sum.inl (u, if u = u₀ then σ s else s) := rfl

/-- Action of `liftInnerX` on outer vertices. -/
theorem liftInnerX_inr {m : ℕ} (u₀ : Fin m) (σ : Perm (Fin 4)) (o : Fin m × Fin 3 × Bool) :
    liftInnerX u₀ σ (Sum.inr o) = Sum.inr o := rfl

/-- Inverse action of `liftInnerX` on inner vertices. -/
theorem liftInnerX_symm_inl {m : ℕ} (u₀ u : Fin m) (σ : Perm (Fin 4)) (s : Fin 4) :
    (liftInnerX u₀ σ)⁻¹ (Sum.inl (u, s)) = Sum.inl (u, if u = u₀ then σ⁻¹ s else s) := rfl

/-- Inverse action of `liftInnerX` on outer vertices. -/
theorem liftInnerX_symm_inr {m : ℕ} (u₀ : Fin m) (σ : Perm (Fin 4)) (o : Fin m × Fin 3 × Bool) :
    (liftInnerX u₀ σ)⁻¹ (Sum.inr o) = Sum.inr o := rfl

end

end Papers.lipics_itcs_2022_52
