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

public import Papers.lipics_itcs_2022_52.RandomCubicBipartite
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Section 6 (Part 1): Permanent CFI Gadget and Permanent Separation

This module formalizes the 4-regular `(8m, 8m)` bipartite CFI-type gadget `X(Γ)` and its
single-edge twisted counterpart `X̃(Γ)` from Section 6 of the paper, together with the exact
permanent separation identity:

* `PermL`, `PermR`, `permLEquiv`, `permREquiv`: explicit `8m`-vertex bipartition classes.
* `permAdj`, `permAdjTwist`, `permMatrixFin`, `permMatrixTwistFin`: biadjacency matrices of
  `X(Γ)` and `X̃(Γ)` over any commutative ring `K`.
* `perm_diff_eq_pow_two`: for any connected `Γ : CubicBipartiteGraph m` and any edge `e*`,
  `(permMatrixFin ℤ Γ).permanent - (permMatrixTwistFin ℤ Γ e*).permanent = (-1)^(3*m) * 2^(3*m+1)`.
* `perm_permMatrixFin_ne_permMatrixTwistFin`: over any commutative ring `K` without zero divisors
  in which `(2 : K) ≠ 0` (in particular any field of characteristic `≠ 2`), the two matrices have
  distinct permanents.
* `connected_of_isAlphaExpander`: every `α`-expander (`0 < α`) is connected.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv

public section

/-! ### Part 1: The 4-Regular Bipartite Graphs `X(Γ)` and `X̃(Γ)` -/

/-- Left bipartition class of `X(Γ)`: for each base vertex `w : Fin m ⊕ Fin m`, 4 inner vertices
`(w, s)` (`s : Fin 4`), total `8m` vertices. -/
abbrev PermL (m : ℕ) := (Fin m ⊕ Fin m) × Fin 4

/-- Right bipartition class of `X(Γ)`: `6m` edge-vertices `Sum.inl ((u, ju), b)` (two copies per
edge `e = (u, leftNbr u ju)` of `Γ`) plus `2m` cap vertices `Sum.inr w`, total `8m` vertices. -/
abbrev PermR (m : ℕ) := ((Fin m × Fin 3) × Bool) ⊕ (Fin m ⊕ Fin m)

private def boolEquivFin2Perm : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Explicit bijection `PermL m ≃ Fin (8 * m)`. -/
def permLEquiv (m : ℕ) : PermL m ≃ Fin (8 * m) :=
  ((finSumFinEquiv.trans (finCongr (by ring : m + m = 2 * m))).prodCongr (Equiv.refl (Fin 4))).trans
    (finProdFinEquiv.trans (finCongr (by ring : 2 * m * 4 = 8 * m)))

/-- Explicit bijection `PermR m ≃ Fin (8 * m)`. -/
def permREquiv (m : ℕ) : PermR m ≃ Fin (8 * m) :=
  ((((Equiv.prodComm (Fin m) (Fin 3)).trans finProdFinEquiv).prodCongr boolEquivFin2Perm).trans
      (finProdFinEquiv.trans (finCongr (by ring : 3 * m * 2 = 6 * m)))).sumCongr
    (finSumFinEquiv.trans (finCongr (by ring : m + m = 2 * m)))
  |>.trans (finSumFinEquiv.trans (finCongr (by ring : 6 * m + 2 * m = 8 * m)))

/-- Biadjacency predicate of the 4-regular `(8m, 8m)` bipartite graph `X(Γ)`. -/
@[expose] def permAdj {m : ℕ} (Γ : CubicBipartiteGraph m) : PermL m → PermR m → Bool
  | (w, _), Sum.inr w' => (w == w')
  | (Sum.inl u, s), Sum.inl ((u', ju), b) => (u == u') && gadgetAdj s (ju, b)
  | (Sum.inr v, s), Sum.inl ((u', ju), b) =>
      if h : Γ.leftNbr u' ju = v then
        gadgetAdj s (Γ.rightSlot u' v (h ▸ Γ.adj_leftNbr u' ju), b)
      else false

/-- Biadjacency predicate of the twisted graph `X_e(Γ)`: identical to `permAdj Γ`, except that
between `I_{inl e.1}` and the two edge-vertices `(e, false), (e, true)`, the bit is flipped. -/
@[expose] def permAdjTwist {m : ℕ} (Γ : CubicBipartiteGraph m) (e : Fin m × Fin 3) :
    PermL m → PermR m → Bool
  | (Sum.inl u, s), Sum.inl (e', b) =>
      if u = e.1 ∧ e' = e then gadgetAdj s (e.2, !b)
      else permAdj Γ (Sum.inl u, s) (Sum.inl (e', b))
  | x, y => permAdj Γ x y

/-- Biadjacency matrix of `X(Γ)` indexed by `Fin (8 * m)`. -/
@[expose] def permMatrixFin (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m) :
    Matrix (Fin (8 * m)) (Fin (8 * m)) R :=
  Matrix.of fun i j =>
    if permAdj Γ ((permLEquiv m).symm i) ((permREquiv m).symm j) = true then 1 else 0

/-- Biadjacency matrix of `X_e(Γ)` indexed by `Fin (8 * m)`. -/
@[expose] def permMatrixTwistFin (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m)
    (e : Fin m × Fin 3) : Matrix (Fin (8 * m)) (Fin (8 * m)) R :=
  Matrix.of fun i j =>
    if permAdjTwist Γ e ((permLEquiv m).symm i) ((permREquiv m).symm j) = true then 1 else 0

/-! ### Part 2: Local Gadget Matching Counts and Fourier Decomposition -/

/-- Flip the Boolean bit of every `(j₀, b)` element in `S : Finset (Fin 3 × Bool)`. -/
private def flipSlot (j₀ : Fin 3) (S : Finset (Fin 3 × Bool)) : Finset (Fin 3 × Bool) :=
  S.image fun o => (o.1, if o.1 = j₀ then !o.2 else o.2)

private lemma flipSlot_invol (j₀ : Fin 3) (S : Finset (Fin 3 × Bool)) :
    flipSlot j₀ (flipSlot j₀ S) = S := by
  ext ⟨j, b⟩
  simp only [flipSlot, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j1, b1⟩, ⟨⟨j2, b2⟩, h2, rfl, rfl⟩, rfl, hb⟩
    by_cases hj : j2 = j₀
    · subst hj; simp only [↓reduceIte, Bool.not_not] at hb; subst hb; exact h2
    · simp only [hj, ↓reduceIte] at hb; subst hb; exact h2
  · intro h
    refine ⟨(j, if j = j₀ then !b else b), ⟨(j, b), h, rfl⟩, rfl, ?_⟩
    by_cases hj : j = j₀ <;> simp [hj]

/-- Number of local matchings of a 4-vertex gadget `I_w` with 1 cap vertex and an assigned subset
`S ⊆ Fin 3 × Bool` of outer edge-vertices: count of injections `f : Fin 4 → Option (Fin 3 × Bool)`
hitting `none` once and mapping the other 3 vertices bijectively onto `S` via `gadgetAdj`. -/
private def localMatchFinset (S : Finset (Fin 3 × Bool)) :
    Finset (Fin 4 → Option (Fin 3 × Bool)) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧ (∃ s : Fin 4, f s = none) ∧
    (∀ s o, f s = some o → o ∈ S ∧ gadgetAdj s o = true) ∧
    (∀ o ∈ S, ∃ s : Fin 4, f s = some o)

/-- Even part of the local matching count `g(S)` (invariant under `flipSlot j₀`). -/
private def gEven (S : Finset (Fin 3 × Bool)) : ℤ :=
  if S.card = 3 then
    if ∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S then 4 else 3
  else 0

/-- Odd part of the local matching count `g(S)` (negates under `flipSlot j₀`). -/
private def gOdd (S : Finset (Fin 3 × Bool)) : ℤ :=
  if S.card = 3 then
    if ∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S then 0
    else
      let b0 : Bool := decide ((0, true) ∈ S)
      let b1 : Bool := decide ((1, true) ∈ S)
      let b2 : Bool := decide ((2, true) ∈ S)
      if xor (xor b0 b1) b2 then -1 else 1
  else 0

private lemma card_flipSlot (j₀ : Fin 3) (S : Finset (Fin 3 × Bool)) :
    (flipSlot j₀ S).card = S.card := by
  refine Finset.card_image_of_injective S fun ⟨j1, b1⟩ ⟨j2, b2⟩ h => ?_
  have hj : j1 = j2 := (Prod.mk.inj h).1
  subst hj
  have hb := (Prod.mk.inj h).2
  by_cases hc : j1 = j₀
  · simp only [hc, ↓reduceIte, Bool.not_inj_iff] at hb; subst hb; rfl
  · simp only [hc, ↓reduceIte] at hb; subst hb; rfl

private lemma mem_flipSlot_iff (j₀ : Fin 3) (S : Finset (Fin 3 × Bool)) (j : Fin 3) (b : Bool) :
    (j, b) ∈ flipSlot j₀ S ↔ (j, if j = j₀ then !b else b) ∈ S := by
  simp only [flipSlot, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j', b'⟩, hmem, rfl, hb⟩
    by_cases hj : j' = j₀
    · subst hj; simp only [↓reduceIte] at hb ⊢; rw [← hb, Bool.not_not]; exact hmem
    · simp only [hj, ↓reduceIte] at hb ⊢; rw [← hb]; exact hmem
  · intro hmem
    refine ⟨(j, if j = j₀ then !b else b), hmem, rfl, ?_⟩
    by_cases hj : j = j₀ <;> simp [hj]

private lemma gEven_flipSlot (j₀ : Fin 3) (S : Finset (Fin 3 × Bool)) :
    gEven (flipSlot j₀ S) = gEven S := by
  unfold gEven
  rw [card_flipSlot]
  have hpair : (∃ j : Fin 3, (j, false) ∈ flipSlot j₀ S ∧ (j, true) ∈ flipSlot j₀ S) ↔
      (∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S) := by
    constructor <;> rintro ⟨j, h0, h1⟩ <;>
      refine ⟨j, ?_, ?_⟩
    · rw [mem_flipSlot_iff] at h0 h1; by_cases hj : j = j₀ <;> simp_all
    · rw [mem_flipSlot_iff] at h0 h1; by_cases hj : j = j₀ <;> simp_all
    · rw [mem_flipSlot_iff]; by_cases hj : j = j₀ <;> simp_all
    · rw [mem_flipSlot_iff]; by_cases hj : j = j₀ <;> simp_all
  simp only [hpair]

private lemma gOdd_flipSlot (j₀ : Fin 3) (S : Finset (Fin 3 × Bool)) :
    gOdd (flipSlot j₀ S) = -gOdd S := by
  unfold gOdd
  rw [card_flipSlot]
  have hpair_iff : (∃ j : Fin 3, (j, false) ∈ flipSlot j₀ S ∧ (j, true) ∈ flipSlot j₀ S) ↔
      (∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S) := by
    constructor <;> rintro ⟨j, h0, h1⟩ <;> refine ⟨j, ?_, ?_⟩
    · rw [mem_flipSlot_iff] at h0 h1; by_cases hj : j = j₀ <;> simp_all
    · rw [mem_flipSlot_iff] at h0 h1; by_cases hj : j = j₀ <;> simp_all
    · rw [mem_flipSlot_iff]; by_cases hj : j = j₀ <;> simp_all
    · rw [mem_flipSlot_iff]; by_cases hj : j = j₀ <;> simp_all
  simp only [hpair_iff]
  by_cases hcard : S.card = 3
  · simp only [hcard, ↓reduceIte]
    by_cases hpair : ∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S
    · simp [hpair]
    · simp only [hpair, ↓reduceIte]
      have huniq : ∀ j : Fin 3, (j, true) ∈ S ↔ (j, false) ∉ S := by
        intro j
        constructor
        · intro ht hf; exact hpair ⟨j, hf, ht⟩
        · intro hf
          by_contra ht
          have hsub2 : S.image Prod.fst ⊆ Finset.univ.erase j := by
            intro j' hj'
            obtain ⟨⟨_, b'⟩, hmem, rfl⟩ := Finset.mem_image.mp hj'
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            rintro rfl; cases b' <;> [exact hf hmem; exact ht hmem]
          have hinj : Set.InjOn Prod.fst (S : Set (Fin 3 × Bool)) := by
            rintro ⟨j1, b1⟩ h1 ⟨j2, b2⟩ h2 (rfl : j1 = j2)
            cases b1 <;> cases b2
            · rfl
            · exact absurd ⟨j1, h1, h2⟩ hpair
            · exact absurd ⟨j1, h2, h1⟩ hpair
            · rfl
          have hcard_img : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hinj
          have hle2 : (S.image Prod.fst).card ≤ 2 :=
            (Finset.card_le_card hsub2).trans (by simp [Finset.card_erase_of_mem])
          omega
      have hbit : ∀ j : Fin 3, decide ((j, true) ∈ flipSlot j₀ S) =
          if j = j₀ then !decide ((j, true) ∈ S) else decide ((j, true) ∈ S) := by
        intro j
        simp only [mem_flipSlot_iff]
        by_cases hj : j = j₀
        · subst hj; simp only [↓reduceIte, Bool.not_true]
          by_cases ht : (j, true) ∈ S
          · have hf : (j, false) ∉ S := (huniq j).mp ht; simp [ht, hf]
          · have hf : (j, false) ∈ S := not_not.mp fun h => ht ((huniq j).mpr h); simp [ht, hf]
        · simp [hj]
      simp only [hbit]
      fin_cases j₀ <;>
        cases (decide ((0, true) ∈ S)) <;> cases (decide ((1, true) ∈ S)) <;>
        cases (decide ((2, true) ∈ S)) <;> decide
  · simp [hcard]

/-- Exact count of valid local matchings on an ordered triple of distinct outer vertices
`(o₁, o₂, o₃)` indexed by `Perm (Fin 4)` (`σ 0` is the cap vertex). -/
private def triplePermCount (o₁ o₂ o₃ : Fin 3 × Bool) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin 4) =>
    gadgetAdj (σ 1) o₁ = true ∧ gadgetAdj (σ 2) o₂ = true ∧ gadgetAdj (σ 3) o₃ = true).card

private lemma card_localMatchFinset_eq_triplePermCount {o₁ o₂ o₃ : Fin 3 × Bool}
    (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃) (h23 : o₂ ≠ o₃) :
    (localMatchFinset {o₁, o₂, o₃}).card = triplePermCount o₁ o₂ o₃ := by
  classical
  have hfin4 : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := fun y => by fin_cases y <;> simp
  let toF (σ : Perm (Fin 4)) : Fin 4 → Option (Fin 3 × Bool) := fun s =>
    if s = σ 0 then none
    else if s = σ 1 then some o₁
    else if s = σ 2 then some o₂
    else some o₃
  refine (Finset.card_bij (fun σ _ => toF σ) ?_ ?_ ?_).symm
  · intro σ hσ
    obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ⟨σ 0, by simp [toF]⟩, ?_, ?_⟩
    · intro a b hab
      have hcov : ∀ x : Fin 4, x = σ 0 ∨ x = σ 1 ∨ x = σ 2 ∨ x = σ 3 := fun x => by
        rcases hfin4 (σ.symm x) with h | h | h | h <;>
          [left; (right; left); (right; right; left); (right; right; right)] <;>
          exact (σ.apply_symm_apply x).symm.trans (congrArg σ h)
      rcases hcov a with rfl | rfl | rfl | rfl <;> rcases hcov b with rfl | rfl | rfl | rfl <;>
        simp [toF, σ.injective.eq_iff, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hab ⊢
    · intro s o hso
      have hcov : s = σ 0 ∨ s = σ 1 ∨ s = σ 2 ∨ s = σ 3 := by
        rcases hfin4 (σ.symm s) with h | h | h | h <;>
          [left; (right; left); (right; right; left); (right; right; right)] <;>
          exact (σ.apply_symm_apply s).symm.trans (congrArg σ h)
      rcases hcov with rfl | rfl | rfl | rfl
      · simp [toF] at hso
      · have h10 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        simp only [toF, h10, ↓reduceIte, Option.some.injEq] at hso
        subst hso; exact ⟨by simp, h1⟩
      · have h20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
        have h21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
        simp only [toF, h20, h21, ↓reduceIte, Option.some.injEq] at hso
        subst hso; exact ⟨by simp, h2⟩
      · have h30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
        have h31 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
        have h32 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
        simp only [toF, h30, h31, h32, ↓reduceIte, Option.some.injEq] at hso
        subst hso; exact ⟨by simp, h3⟩
    · intro o ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl | rfl
      · exact ⟨σ 1, by simp [toF, σ.injective.ne (by decide : (1 : Fin 4) ≠ 0)]⟩
      · exact ⟨σ 2, by simp [toF, σ.injective.ne (by decide : (2 : Fin 4) ≠ 0),
          σ.injective.ne (by decide : (2 : Fin 4) ≠ 1)]⟩
      · exact ⟨σ 3, by simp [toF, σ.injective.ne (by decide : (3 : Fin 4) ≠ 0),
          σ.injective.ne (by decide : (3 : Fin 4) ≠ 1),
          σ.injective.ne (by decide : (3 : Fin 4) ≠ 2)]⟩
  · intro σ₁ _ σ₂ _ heq
    have hval : ∀ i : Fin 4, σ₁ i = σ₂ i := by
      have h0 : toF σ₁ (σ₁ 0) = none := by simp [toF]
      have h0' : toF σ₂ (σ₁ 0) = none := by rw [← heq]; exact h0
      have e0 : σ₁ 0 = σ₂ 0 := by
        by_contra hne; simp only [toF, hne, ↓reduceIte] at h0'
        split_ifs at h0'
      have h1 : toF σ₁ (σ₁ 1) = some o₁ := by
        simp [toF, σ₁.injective.ne (by decide : (1 : Fin 4) ≠ 0)]
      have h1' : toF σ₂ (σ₁ 1) = some o₁ := by rw [← heq]; exact h1
      have e1 : σ₁ 1 = σ₂ 1 := by
        have h10 : σ₁ 1 ≠ σ₂ 0 := by rw [← e0]; exact σ₁.injective.ne (by decide)
        by_contra hne; simp only [toF, h10, hne, ↓reduceIte] at h1'
        split_ifs at h1' <;> simp [h12.symm, h13.symm] at h1'
      have h2 : toF σ₁ (σ₁ 2) = some o₂ := by
        simp [toF, σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 0),
          σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 1)]
      have h2' : toF σ₂ (σ₁ 2) = some o₂ := by rw [← heq]; exact h2
      have e2 : σ₁ 2 = σ₂ 2 := by
        have h20 : σ₁ 2 ≠ σ₂ 0 := by rw [← e0]; exact σ₁.injective.ne (by decide)
        have h21 : σ₁ 2 ≠ σ₂ 1 := by rw [← e1]; exact σ₁.injective.ne (by decide)
        by_contra hne; simp only [toF, h20, h21, hne, ↓reduceIte, Option.some.injEq] at h2'
        exact h23 h2'.symm
      have e3 : σ₁ 3 = σ₂ 3 := by
        have h30 : σ₁ 3 ≠ σ₂ 0 := by rw [← e0]; exact σ₁.injective.ne (by decide)
        have h31 : σ₁ 3 ≠ σ₂ 1 := by rw [← e1]; exact σ₁.injective.ne (by decide)
        have h32 : σ₁ 3 ≠ σ₂ 2 := by rw [← e2]; exact σ₁.injective.ne (by decide)
        have hcov : σ₁ 3 = σ₂ 0 ∨ σ₁ 3 = σ₂ 1 ∨ σ₁ 3 = σ₂ 2 ∨ σ₁ 3 = σ₂ 3 := by
          rcases hfin4 (σ₂.symm (σ₁ 3)) with h | h | h | h <;>
            [left; (right; left); (right; right; left); (right; right; right)] <;>
            exact (σ₂.apply_symm_apply _).symm.trans (congrArg σ₂ h)
        rcases hcov with h | h | h | h
        · exact absurd h h30
        · exact absurd h h31
        · exact absurd h h32
        · exact h
      intro i; fin_cases i <;> assumption
    exact Equiv.ext hval
  · intro f hf
    obtain ⟨_, hinj, ⟨s0, hs0⟩, hsub, hsurj⟩ := Finset.mem_filter.mp hf
    obtain ⟨s1, hs1⟩ := hsurj o₁ (by simp)
    obtain ⟨s2, hs2⟩ := hsurj o₂ (by simp)
    obtain ⟨s3, hs3⟩ := hsurj o₃ (by simp)
    let g : Fin 4 → Fin 4 := fun i => match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
    have hginj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [g] at hij ⊢ <;>
        (exfalso; have := congrArg f hij; simp [hs0, hs1, hs2, hs3, h12, h13, h23,
          h12.symm, h13.symm, h23.symm] at this)
    let σ : Perm (Fin 4) := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub s1 o₁ hs1).2, (hsub s2 o₂ hs2).2,
      (hsub s3 o₃ hs3).2⟩, ?_⟩
    funext s
    have h10 : s1 ≠ s0 := fun h => by rw [h, hs0] at hs1; simp at hs1
    have h20 : s2 ≠ s0 := fun h => by rw [h, hs0] at hs2; simp at hs2
    have h21 : s2 ≠ s1 := fun h => by rw [h, hs1] at hs2; exact h12 (Option.some.inj hs2)
    have h30 : s3 ≠ s0 := fun h => by rw [h, hs0] at hs3; simp at hs3
    have h31 : s3 ≠ s1 := fun h => by rw [h, hs1] at hs3; exact h13 (Option.some.inj hs3)
    have h32 : s3 ≠ s2 := fun h => by rw [h, hs2] at hs3; exact h23 (Option.some.inj hs3)
    have hcov : s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 := by
      rcases hfin4 (σ.symm s) with h | h | h | h <;>
        [left; (right; left); (right; right; left); (right; right; right)] <;>
        exact (σ.apply_symm_apply s).symm.trans (congrArg σ h)
    rcases hcov with rfl | rfl | rfl | rfl
    · simp [toF, σ, g, hs0]
    · simp [toF, σ, g, h10, hs1]
    · simp [toF, σ, g, h20, h21, hs2]
    · simp [toF, σ, g, h30, h31, h32, hs3]

private lemma triplePermCount_fullPair (j j' : Fin 3) (hne : j ≠ j') (b' : Bool) :
    triplePermCount (j, false) (j, true) (j', b') = 4 := by
  fin_cases j <;> fin_cases j' <;> cases b' <;> first | exact absurd rfl hne | decide

private lemma triplePermCount_onePerSlot (b0 b1 b2 : Bool) :
    triplePermCount (0, b0) (1, b1) (2, b2) = if xor (xor b0 b1) b2 then 2 else 4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Exact Fourier decomposition `|(localMatchFinset S)| = gEven S + gOdd S` for every
`S : Finset (Fin 3 × Bool)`. -/
private lemma card_localMatchFinset_eq (S : Finset (Fin 3 × Bool)) :
    ((localMatchFinset S).card : ℤ) = gEven S + gOdd S := by
  by_cases hcard : S.card = 3
  · by_cases hpair : ∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S
    · obtain ⟨j, hf, ht⟩ := hpair
      have hsub : ({(j, false), (j, true)} : Finset (Fin 3 × Bool)) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdiff_card : (S \ {(j, false), (j, true)}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard,
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      obtain ⟨⟨j', b'⟩, ho⟩ := Finset.card_eq_one.mp hdiff_card
      have hmem' : (j', b') ∈ S \ {(j, false), (j, true)} := by rw [ho]; simp
      obtain ⟨hS', hnot⟩ := Finset.mem_sdiff.mp hmem'
      have hne : j ≠ j' := by
        rintro rfl; cases b' <;> simp at hnot
      have hSeq : S = {(j, false), (j, true), (j', b')} := by
        ext x
        constructor
        · intro hx
          by_cases hx2 : x ∈ ({(j, false), (j, true)} : Finset (Fin 3 × Bool))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
          · have hx3 : x ∈ S \ {(j, false), (j, true)} := Finset.mem_sdiff.mpr ⟨hx, hx2⟩
            rw [ho, Finset.mem_singleton] at hx3; subst hx3; simp
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      rw [hSeq, card_localMatchFinset_eq_triplePermCount (by simp) (by simp [hne]) (by simp [hne]),
        triplePermCount_fullPair j j' hne b']
      have hSeq' : ({(j, false), (j, true), (j', b')} : Finset (Fin 3 × Bool)) = S := hSeq.symm
      rw [hSeq']
      have hp : ∃ j : Fin 3, (j, false) ∈ S ∧ (j, true) ∈ S := ⟨j, hf, ht⟩
      simp [gEven, gOdd, hcard, hp]
    · -- No full pair and `|S| = 3`: `S = {(0, b0), (1, b1), (2, b2)}`.
      have hslot : ∀ j : Fin 3, ∃ b : Bool, (j, b) ∈ S := by
        intro j
        by_contra hnone; push Not at hnone
        have hinj : Set.InjOn Prod.fst (S : Set (Fin 3 × Bool)) := by
          rintro ⟨j1, b1⟩ h1 ⟨j2, b2⟩ h2 (rfl : j1 = j2)
          cases b1 <;> cases b2
          · rfl
          · exact absurd ⟨j1, h1, h2⟩ hpair
          · exact absurd ⟨j1, h2, h1⟩ hpair
          · rfl
        have hsub : S.image Prod.fst ⊆ Finset.univ.erase j := by
          intro j' hj'
          obtain ⟨⟨_, b'⟩, hmem, rfl⟩ := Finset.mem_image.mp hj'
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rintro rfl; exact hnone b' hmem
        have h1 : (S.image Prod.fst).card = 3 := by rw [Finset.card_image_of_injOn hinj, hcard]
        have h2 : (S.image Prod.fst).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
        omega
      obtain ⟨b0, hb0⟩ := hslot 0
      obtain ⟨b1, hb1⟩ := hslot 1
      obtain ⟨b2, hb2⟩ := hslot 2
      have hSeq : S = {(0, b0), (1, b1), (2, b2)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [hcard, Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      rw [hSeq, card_localMatchFinset_eq_triplePermCount (by simp) (by simp) (by simp),
        triplePermCount_onePerSlot b0 b1 b2]
      have hSeq' : ({(0, b0), (1, b1), (2, b2)} : Finset (Fin 3 × Bool)) = S := hSeq.symm
      have hb_eq : ∀ j b, (j, b) ∈ S → decide ((j, true) ∈ S) = b := by
        intro j b hjb
        cases b
        · have ht : (j, true) ∉ S := fun ht => hpair ⟨j, hjb, ht⟩
          simp [ht]
        · simp [hjb]
      rw [hSeq']
      unfold gEven gOdd
      simp only [hcard, hpair, ↓reduceIte]
      rw [hb_eq 0 b0 hb0, hb_eq 1 b1 hb1, hb_eq 2 b2 hb2]
      cases xor (xor b0 b1) b2 <;> norm_num
  · -- `S.card ≠ 3`: `localMatchFinset S = ∅` and `gEven S = gOdd S = 0`.
    have hemp : localMatchFinset S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      obtain ⟨_, hinj, ⟨s0, hs0⟩, hsub, hsurj⟩ := Finset.mem_filter.mp hf
      have hbij : S.card = (Finset.univ.erase s0).card := by
        refine (Finset.card_bij (fun s hs => (f s).get ?_) ?_ ?_ ?_).symm
        · exact Option.isSome_iff_ne_none.mpr fun h =>
            (Finset.mem_erase.mp hs).1 (hinj (h.trans hs0.symm))
        · intro s hs
          have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr fun h =>
            (Finset.mem_erase.mp hs).1 (hinj (h.trans hs0.symm)))
          exact (hsub s _ h1.symm).1
        · intro s1 hs1 s2 hs2 heq
          have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr fun h =>
            (Finset.mem_erase.mp hs1).1 (hinj (h.trans hs0.symm)))
          have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr fun h =>
            (Finset.mem_erase.mp hs2).1 (hinj (h.trans hs0.symm)))
          exact hinj (by rw [← h1, ← h2, heq])
        · intro o ho
          obtain ⟨s, hs⟩ := hsurj o ho
          have hsne : s ≠ s0 := fun h => by rw [h, hs0] at hs; simp at hs
          refine ⟨s, Finset.mem_erase.mpr ⟨hsne, Finset.mem_univ s⟩, ?_⟩
          simp [hs]
      rw [Finset.card_erase_of_mem (Finset.mem_univ s0)] at hbij
      simp only [Finset.card_univ, Fintype.card_fin, Nat.add_one_sub_one] at hbij
      exact hcard hbij
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    unfold gEven gOdd; simp [hcard]

/-! ### Part 3: Global Permanent Difference `perm(X(Γ)) - perm(X̃(Γ)) = (-1)^{3m} * 2^{3m+1}` -/

/-- The subset of `Fin 3 × Bool` assigned to base vertex `w` by an edge-assignment
`c : (Fin m × Fin 3) × Bool → Bool` (`false` = left endpoint `Sum.inl u`, `true` = right endpoint
`Sum.inr v`). -/
private def assignSet {m : ℕ} (Γ : CubicBipartiteGraph m)
    (c : (Fin m × Fin 3) × Bool → Bool) : Fin m ⊕ Fin m → Finset (Fin 3 × Bool)
  | Sum.inl u => Finset.univ.filter fun o : Fin 3 × Bool => c ((u, o.1), o.2) = false
  | Sum.inr v => Finset.univ.filter fun o : Fin 3 × Bool =>
      let u := Γ.rightNbr v o.1
      let ju := Γ.leftSlot u v (Γ.adj_rightNbr v o.1)
      c ((u, ju), o.2) = true

private lemma permanent_permMatrixFin_eq_card_bijs {m : ℕ} (Γ : CubicBipartiteGraph m) :
    Matrix.permanent (permMatrixFin ℤ Γ) =
      ((Finset.univ.filter fun μ : PermL m ≃ PermR m =>
        ∀ x : PermL m, permAdj Γ x (μ x) = true).card : ℤ) := by
  classical
  rw [Matrix.permanent]
  have hterm : ∀ σ : Perm (Fin (8 * m)),
      (∏ i : Fin (8 * m), permMatrixFin ℤ Γ (σ i) i) =
        if ∀ i : Fin (8 * m),
            permAdj Γ ((permLEquiv m).symm (σ i)) ((permREquiv m).symm i) = true
        then (1 : ℤ) else 0 := fun σ => by
    by_cases h : ∀ i : Fin (8 * m),
        permAdj Γ ((permLEquiv m).symm (σ i)) ((permREquiv m).symm i) = true
    · simp only [h, implies_true, ↓reduceIte]
      exact Finset.prod_eq_one fun i _ => by simp [permMatrixFin, h i]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [permMatrixFin, hi])
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun σ _ => (permLEquiv m).trans (σ.symm.trans (permREquiv m).symm))
    ?_ ?_ ?_
  · intro σ hσ
    have hadj := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
    have h1 := hadj (σ.symm (permLEquiv m x))
    simpa using h1
  · intro σ₁ _ σ₂ _ heq
    apply Equiv.ext; intro i
    have h1 := Equiv.ext_iff.mp heq ((permLEquiv m).symm (σ₁ i))
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
    have h2 := (permREquiv m).symm.injective h1
    exact ((congrArg σ₂ h2).trans (σ₂.apply_symm_apply _)).symm
  · intro μ hμ
    have hadj := (Finset.mem_filter.mp hμ).2
    let σ : Perm (Fin (8 * m)) := (permREquiv m).symm.trans (μ.symm.trans (permLEquiv m))
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
    · have h1 := hadj (μ.symm ((permREquiv m).symm i))
      simpa [σ] using h1
    · ext x; simp [σ]

private lemma permanent_permMatrixTwistFin_eq_card_bijs {m : ℕ} (Γ : CubicBipartiteGraph m)
    (eStar : Fin m × Fin 3) :
    Matrix.permanent (permMatrixTwistFin ℤ Γ eStar) =
      ((Finset.univ.filter fun μ : PermL m ≃ PermR m =>
        ∀ x : PermL m, permAdjTwist Γ eStar x (μ x) = true).card : ℤ) := by
  classical
  rw [Matrix.permanent]
  have hterm : ∀ σ : Perm (Fin (8 * m)),
      (∏ i : Fin (8 * m), permMatrixTwistFin ℤ Γ eStar (σ i) i) =
        if ∀ i : Fin (8 * m),
            permAdjTwist Γ eStar ((permLEquiv m).symm (σ i)) ((permREquiv m).symm i) = true
        then (1 : ℤ) else 0 := fun σ => by
    by_cases h : ∀ i : Fin (8 * m),
        permAdjTwist Γ eStar ((permLEquiv m).symm (σ i)) ((permREquiv m).symm i) = true
    · simp only [h, implies_true, ↓reduceIte]
      exact Finset.prod_eq_one fun i _ => by simp [permMatrixTwistFin, h i]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [permMatrixTwistFin, hi])
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun σ _ => (permLEquiv m).trans (σ.symm.trans (permREquiv m).symm))
    ?_ ?_ ?_
  · intro σ hσ
    have hadj := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
    simpa using hadj (σ.symm (permLEquiv m x))
  · intro σ₁ _ σ₂ _ heq
    apply Equiv.ext; intro i
    have h1 := Equiv.ext_iff.mp heq ((permLEquiv m).symm (σ₁ i))
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
    have h2 := (permREquiv m).symm.injective h1
    exact ((congrArg σ₂ h2).trans (σ₂.apply_symm_apply _)).symm
  · intro μ hμ
    have hadj := (Finset.mem_filter.mp hμ).2
    let σ : Perm (Fin (8 * m)) := (permREquiv m).symm.trans (μ.symm.trans (permLEquiv m))
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
    · simpa [σ] using hadj (μ.symm ((permREquiv m).symm i))
    · ext x; simp [σ]

/-- Map a valid bijection `μ : PermL m ≃ PermR m` to its edge-assignment
`c : (Fin m × Fin 3) × Bool → Bool`. -/
private def bijToAssign {m : ℕ} (μ : PermL m ≃ PermR m) : (Fin m × Fin 3) × Bool → Bool :=
  fun eb => match (μ.symm (Sum.inl eb)).1 with | Sum.inl _ => false | Sum.inr _ => true

/-- Fiber decomposition of valid bijections of `X(Γ)` (or `X_{e*}(Γ)`) over edge assignments `c`:
each fiber has size `∏ w, (localMatchFinset (S_w c)).card`. -/
private lemma card_validBijs_eq_sum_prod {m : ℕ} (Γ : CubicBipartiteGraph m)
    (twist : Option (Fin m × Fin 3)) :
    ((Finset.univ.filter fun μ : PermL m ≃ PermR m =>
        ∀ x : PermL m,
          (match twist with | none => permAdj Γ | some e => permAdjTwist Γ e) x (μ x) = true).card
        : ℤ) =
      ∑ c : (Fin m × Fin 3) × Bool → Bool,
        ∏ w : Fin m ⊕ Fin m,
          ((localMatchFinset
            (match twist with
             | none => assignSet Γ c w
             | some e => if w = Sum.inl e.1 then flipSlot e.2 (assignSet Γ c w)
                         else assignSet Γ c w)).card : ℤ) := by
  classical
  let adj : PermL m → PermR m → Bool :=
    match twist with | none => permAdj Γ | some e => permAdjTwist Γ e
  let Sw (c : (Fin m × Fin 3) × Bool → Bool) (w : Fin m ⊕ Fin m) : Finset (Fin 3 × Bool) :=
    match twist with
    | none => assignSet Γ c w
    | some e => if w = Sum.inl e.1 then flipSlot e.2 (assignSet Γ c w) else assignSet Γ c w
  let Valid := Finset.univ.filter fun μ : PermL m ≃ PermR m => ∀ x, adj x (μ x) = true
  have hpart : Valid.card = ∑ c : (Fin m × Fin 3) × Bool → Bool,
      (Valid.filter fun μ => bijToAssign μ = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext μ; simp
    · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro μ h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [show (Valid.card : ℤ) = ∑ c : (Fin m × Fin 3) × Bool → Bool,
      ((Valid.filter fun μ => bijToAssign μ = c).card : ℤ) by exact_mod_cast hpart]
  refine Finset.sum_congr rfl fun c _ => ?_
  -- Helper: local-to-global slot conversion for `(w, o)` with twist awareness.
  let toEdge (w : Fin m ⊕ Fin m) (o : Fin 3 × Bool) : (Fin m × Fin 3) × Bool :=
    let b' : Bool :=
      match twist with
      | none => o.2
      | some e => if w = Sum.inl e.1 ∧ o.1 = e.2 then !o.2 else o.2
    match w with
    | Sum.inl u => ((u, o.1), b')
    | Sum.inr v => ((Γ.rightNbr v o.1, Γ.leftSlot (Γ.rightNbr v o.1) v (Γ.adj_rightNbr v o.1)), b')
  have hadj_iff : ∀ (w : Fin m ⊕ Fin m) (s : Fin 4) (y : PermR m),
      adj (w, s) y = true ↔
        y = Sum.inr w ∨ ∃ o : Fin 3 × Bool, y = Sum.inl (toEdge w o) ∧ gadgetAdj s o = true := by
    intro w s y
    rcases y with ⟨⟨u', ju'⟩, b⟩ | w'
    · rcases w with u | v
      · cases twist with
        | none =>
          simp only [adj, permAdj, toEdge, Bool.and_eq_true, beq_iff_eq, Sum.inl.injEq,
            Prod.mk.injEq, Sum.inl_ne_inr, false_or]
          constructor
          · rintro ⟨rfl, hg⟩; exact ⟨(ju', b), ⟨⟨rfl, rfl⟩, rfl⟩, hg⟩
          · rintro ⟨⟨j, bj⟩, ⟨⟨rfl, rfl⟩, rfl⟩, hg⟩; exact ⟨rfl, hg⟩
        | some e =>
          simp only [adj, permAdjTwist, permAdj, toEdge, Sum.inl.injEq, Prod.mk.injEq,
            Sum.inl_ne_inr, false_or]
          by_cases he : u = e.1 ∧ (u', ju') = e
          · rcases e with ⟨eu, ej⟩
            obtain ⟨rfl, hpair⟩ := he
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            simp only [and_self, ↓reduceIte]
            constructor
            · intro hg; refine ⟨(ju', !b), ⟨⟨trivial, rfl⟩, ?_⟩, hg⟩; simp
            · rintro ⟨⟨j, bj⟩, ⟨⟨_, hj⟩, hb⟩, hg⟩
              have hj' : j = ju' := hj.symm
              subst hj'
              simp only [true_and, ↓reduceIte] at hb
              rw [hb, Bool.not_not]; exact hg
          · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨rfl, hg⟩
              have hne : ¬ (u = e.1 ∧ ju' = e.2) := fun ⟨h1, h2⟩ =>
                he ⟨h1, Prod.ext h1 h2⟩
              exact ⟨(ju', b), ⟨⟨rfl, rfl⟩, by simp [hne]⟩, hg⟩
            · rintro ⟨⟨j, bj⟩, ⟨⟨rfl, rfl⟩, hb⟩, hg⟩
              have hne : ¬ (u' = e.1 ∧ ju' = e.2) := fun ⟨h1, h2⟩ =>
                he ⟨h1, Prod.ext h1 h2⟩
              simp only [hne, ↓reduceIte] at hb; subst hb; exact ⟨rfl, hg⟩
      · have hadj_v : adj (Sum.inr v, s) (Sum.inl ((u', ju'), b)) =
            permAdj Γ (Sum.inr v, s) (Sum.inl ((u', ju'), b)) := by cases twist <;> rfl
        rw [hadj_v]
        simp only [permAdj, toEdge, Sum.inl.injEq, Prod.mk.injEq, Sum.inl_ne_inr, false_or]
        split_ifs with hln
        · constructor
          · intro hg
            let jv := Γ.rightSlot u' v (hln ▸ Γ.adj_leftNbr u' ju')
            have hrn : Γ.rightNbr v jv = u' :=
              Γ.rightNbr_rightSlot (hln ▸ Γ.adj_leftNbr u' ju')
            have hls : Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv) = ju' :=
              (Γ.leftNbr _).injective (by rw [Γ.leftNbr_leftSlot, hrn, hln])
            refine ⟨(jv, b), ⟨⟨hrn.symm, hls.symm⟩, ?_⟩, hg⟩
            cases twist <;> simp
          · rintro ⟨⟨jv, bj⟩, ⟨⟨hrn, hls⟩, hb⟩, hg⟩
            have hbj : bj = b := by cases twist <;> simpa using hb.symm
            subst hbj
            have hjv : jv = Γ.rightSlot u' v (hln ▸ Γ.adj_leftNbr u' ju') :=
              (Γ.rightNbr v).injective
                (hrn.symm.trans (Γ.rightNbr_rightSlot (hln ▸ Γ.adj_leftNbr u' ju')).symm)
            rwa [← hjv]
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨⟨jv, bj⟩, ⟨⟨rfl, rfl⟩, _⟩, _⟩
            exact absurd (Γ.leftNbr_leftSlot (Γ.adj_rightNbr v jv)) hln
    · have hadj_cap : adj (w, s) (Sum.inr w') = (w == w') := by
        cases twist <;> rcases w with u | v <;> rfl
      rw [hadj_cap]
      simp only [beq_iff_eq, Sum.inr.injEq, Sum.inr_ne_inl, false_and, exists_false, or_false]
      exact eq_comm
  -- Biject `Valid.filter (bijToAssign · = c)` with `Fintype.piFinset (localMatchFinset (Sw c ·))`.
  have hcard_eq : (Valid.filter fun μ => bijToAssign μ = c).card =
      (Fintype.piFinset fun w : Fin m ⊕ Fin m => localMatchFinset (Sw c w)).card := by
    have htoEdge_mem : ∀ w o, o ∈ Sw c w ↔
        c (toEdge w o) = (match w with | Sum.inl _ => false | Sum.inr _ => true) := by
      intro w ⟨j, b⟩
      rcases w with u | v
      · cases twist with
        | none => simp [Sw, assignSet, toEdge]
        | some e =>
          dsimp only [Sw, toEdge]
          by_cases hu : u = e.1
          · subst hu
            simp only [↓reduceIte, mem_flipSlot_iff, assignSet, Finset.mem_filter,
              Finset.mem_univ, true_and, true_and]
          · simp [hu, assignSet]
      · cases twist <;> simp [Sw, assignSet, toEdge]
    have htoEdge_inj : ∀ w, Function.Injective (toEdge w) := by
      intro w ⟨j1, b1⟩ ⟨j2, b2⟩ heq
      rcases w with u | v
      · simp only [toEdge, Prod.mk.injEq] at heq
        obtain ⟨⟨_, rfl⟩, hb⟩ := heq
        cases twist with
        | none => simp only at hb; subst hb; rfl
        | some e =>
          by_cases hc : (Sum.inl u : Fin m ⊕ Fin m) = Sum.inl e.1 ∧ j1 = e.2
          · simp only [hc, and_self, ↓reduceIte, Bool.not_inj_iff] at hb; subst hb; rfl
          · simp only [hc, ↓reduceIte] at hb; subst hb; rfl
      · simp only [toEdge, Prod.mk.injEq] at heq
        have hj : j1 = j2 := (Γ.rightNbr v).injective heq.1.1
        subst hj
        have hb : b1 = b2 := by cases twist <;> simpa using heq.2
        subst hb; rfl
    refine Finset.card_bij
      (fun μ hμ w s =>
        match μ (w, s) with
        | Sum.inr _ => none
        | Sum.inl eb =>
            if h : ∃ o : Fin 3 × Bool, toEdge w o = eb then some h.choose else none)
      ?_ ?_ ?_
    · intro μ hμ
      obtain ⟨hV, hassign⟩ := Finset.mem_filter.mp hμ
      have hadjμ := (Finset.mem_filter.mp hV).2
      rw [Fintype.mem_piFinset]
      intro w
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · -- Injectivity on `Fin 4`.
        intro s1 s2 heq
        rcases h1 : μ (w, s1) with eb1 | w1 <;> rcases h2 : μ (w, s2) with eb2 | w2
        · have hex1 : ∃ o, toEdge w o = eb1 := by
            rcases (hadj_iff w s1 (μ (w, s1))).mp (hadjμ (w, s1)) with hcap | ⟨o, ho, _⟩
            · rw [h1] at hcap; exact absurd hcap Sum.inl_ne_inr
            · rw [h1] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
          have hex2 : ∃ o, toEdge w o = eb2 := by
            rcases (hadj_iff w s2 (μ (w, s2))).mp (hadjμ (w, s2)) with hcap | ⟨o, ho, _⟩
            · rw [h2] at hcap; exact absurd hcap Sum.inl_ne_inr
            · rw [h2] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
          simp only [h1, h2, hex1, hex2, ↓reduceDIte, Option.some.injEq] at heq
          have heb : eb1 = eb2 :=
            hex1.choose_spec.symm.trans ((congrArg (toEdge w) heq).trans hex2.choose_spec)
          exact (Prod.mk.inj (μ.injective (h1.trans ((congrArg Sum.inl heb).trans h2.symm)))).2
        · have hex1 : ∃ o, toEdge w o = eb1 := by
            rcases (hadj_iff w s1 (μ (w, s1))).mp (hadjμ (w, s1)) with hcap | ⟨o, ho, _⟩
            · rw [h1] at hcap; exact absurd hcap Sum.inl_ne_inr
            · rw [h1] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
          simp [h1, h2, hex1] at heq
        · have hex2 : ∃ o, toEdge w o = eb2 := by
            rcases (hadj_iff w s2 (μ (w, s2))).mp (hadjμ (w, s2)) with hcap | ⟨o, ho, _⟩
            · rw [h2] at hcap; exact absurd hcap Sum.inl_ne_inr
            · rw [h2] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
          simp [h1, h2, hex2] at heq
        · have hw1 : w1 = w := by
            rcases (hadj_iff w s1 (μ (w, s1))).mp (hadjμ (w, s1)) with hcap | ⟨o, ho, _⟩
            · rw [h1] at hcap; exact Sum.inr.inj hcap
            · rw [h1] at ho; exact absurd ho Sum.inr_ne_inl
          have hw2 : w2 = w := by
            rcases (hadj_iff w s2 (μ (w, s2))).mp (hadjμ (w, s2)) with hcap | ⟨o, ho, _⟩
            · rw [h2] at hcap; exact Sum.inr.inj hcap
            · rw [h2] at ho; exact absurd ho Sum.inr_ne_inl
          subst hw1 hw2
          exact (Prod.mk.inj (μ.injective (h1.trans h2.symm))).2
      · -- Cap preimage `∃ s, f s = none`.
        rcases hp : μ.symm (Sum.inr w) with ⟨w', s'⟩
        have hμp : μ (w', s') = Sum.inr w := by rw [← hp, μ.apply_symm_apply]
        have hw' : w' = w := by
          rcases (hadj_iff w' s' (μ (w', s'))).mp (hadjμ (w', s')) with hcap | ⟨o, ho, _⟩
          · rw [hμp] at hcap; exact (Sum.inr.inj hcap).symm
          · rw [hμp] at ho; exact absurd ho Sum.inr_ne_inl
        subst hw'
        exact ⟨s', by simp [hμp]⟩
      · -- Every `some o` lies in `Sw c w` and satisfies `gadgetAdj s o = true`.
        intro s o hso
        rcases hμs : μ (w, s) with eb | w'
        · simp only [hμs] at hso
          split_ifs at hso with hex
          have ho_eq : hex.choose = o := Option.some.inj hso
          have heb : toEdge w o = eb := ho_eq ▸ hex.choose_spec
          have hg : gadgetAdj s o = true := by
            rcases (hadj_iff w s (μ (w, s))).mp (hadjμ (w, s)) with hcap | ⟨o', ho', hg'⟩
            · rw [hμs] at hcap; exact absurd hcap Sum.inl_ne_inr
            · rw [hμs] at ho'
              have : o' = o := htoEdge_inj w ((Sum.inl.inj ho').symm.trans heb.symm)
              rwa [← this]
          have hmem : o ∈ Sw c w := by
            rw [htoEdge_mem, heb, ← hassign]
            have hinv : μ.symm (Sum.inl eb) = (w, s) := by rw [← hμs, μ.symm_apply_apply]
            simp [bijToAssign, hinv]
          exact ⟨hmem, hg⟩
        · simp [hμs] at hso
      · -- Surjectivity onto `Sw c w`.
        intro o ho
        have hc_eq := (htoEdge_mem w o).mp ho
        let eb := toEdge w o
        rcases hp : μ.symm (Sum.inl eb) with ⟨w', s'⟩
        have hμp : μ (w', s') = Sum.inl eb := by rw [← hp, μ.apply_symm_apply]
        have hside : (match w' with | Sum.inl _ => false | Sum.inr _ => true) =
            (match w with | Sum.inl _ => false | Sum.inr _ => true) := by
          have h1 := congrFun hassign eb
          simp only [bijToAssign, hp] at h1
          have h2 : c eb = (match w with | Sum.inl _ => false | Sum.inr _ => true) := by
            rcases w with u | v <;> exact hc_eq
          exact h1.trans h2
        have hw' : w' = w := by
          rcases (hadj_iff w' s' (μ (w', s'))).mp (hadjμ (w', s')) with hcap | ⟨o', ho', _⟩
          · rw [hμp] at hcap; exact absurd hcap Sum.inl_ne_inr
          · rw [hμp] at ho'
            have heb' : toEdge w' o' = toEdge w o := (Sum.inl.inj ho').symm
            rcases w with u | v <;> rcases w' with u' | v'
            · simp only [toEdge, Prod.mk.injEq] at heb'; exact congrArg Sum.inl heb'.1.1
            · simp at hside
            · simp at hside
            · simp only [toEdge, Prod.mk.injEq] at heb'
              have h1 := Γ.leftNbr_leftSlot (Γ.adj_rightNbr v' o'.1)
              have h2 := Γ.leftNbr_leftSlot (Γ.adj_rightNbr v o.1)
              have h3 := congrArg₂ (fun a b => Γ.leftNbr a b) heb'.1.1 heb'.1.2
              exact congrArg Sum.inr (h1.symm.trans (h3.trans h2))
        rw [hw'] at hμp
        have hex : ∃ o' : Fin 3 × Bool, toEdge w o' = eb := ⟨o, rfl⟩
        have hch : hex.choose = o := htoEdge_inj w hex.choose_spec
        exact ⟨s', by simp [hμp, hex, hch]⟩
    · -- Injectivity of the fiber map.
      intro μ₁ hμ₁ μ₂ hμ₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ₂).1).2
      ext ⟨w, s⟩
      have hws := congrFun (congrFun heq w) s
      rcases hm1 : μ₁ (w, s) with eb1 | w1 <;> rcases hm2 : μ₂ (w, s) with eb2 | w2
      · have hex1 : ∃ o, toEdge w o = eb1 := by
          rcases (hadj_iff w s (μ₁ (w, s))).mp (h1 (w, s)) with hc | ⟨o, ho, _⟩
          · rw [hm1] at hc; exact absurd hc Sum.inl_ne_inr
          · rw [hm1] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
        have hex2 : ∃ o, toEdge w o = eb2 := by
          rcases (hadj_iff w s (μ₂ (w, s))).mp (h2 (w, s)) with hc | ⟨o, ho, _⟩
          · rw [hm2] at hc; exact absurd hc Sum.inl_ne_inr
          · rw [hm2] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
        simp only [hm1, hm2, hex1, hex2, ↓reduceDIte, Option.some.injEq] at hws
        exact congrArg Sum.inl
          (hex1.choose_spec.symm.trans ((congrArg (toEdge w) hws).trans hex2.choose_spec))
      · have hex1 : ∃ o, toEdge w o = eb1 := by
          rcases (hadj_iff w s (μ₁ (w, s))).mp (h1 (w, s)) with hc | ⟨o, ho, _⟩
          · rw [hm1] at hc; exact absurd hc Sum.inl_ne_inr
          · rw [hm1] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
        simp [hm1, hm2, hex1] at hws
      · have hex2 : ∃ o, toEdge w o = eb2 := by
          rcases (hadj_iff w s (μ₂ (w, s))).mp (h2 (w, s)) with hc | ⟨o, ho, _⟩
          · rw [hm2] at hc; exact absurd hc Sum.inl_ne_inr
          · rw [hm2] at ho; exact ⟨o, (Sum.inl.inj ho).symm⟩
        simp [hm1, hm2, hex2] at hws
      · have hw1 : w1 = w := by
          rcases (hadj_iff w s (μ₁ (w, s))).mp (h1 (w, s)) with hc | ⟨o, ho, _⟩
          · rw [hm1] at hc; exact Sum.inr.inj hc
          · rw [hm1] at ho; exact absurd ho Sum.inr_ne_inl
        have hw2 : w2 = w := by
          rcases (hadj_iff w s (μ₂ (w, s))).mp (h2 (w, s)) with hc | ⟨o, ho, _⟩
          · rw [hm2] at hc; exact Sum.inr.inj hc
          · rw [hm2] at ho; exact absurd ho Sum.inr_ne_inl
        rw [hw1, hw2]
    · -- Surjectivity onto `Fintype.piFinset`.
      intro F hF
      rw [Fintype.mem_piFinset] at hF
      let toR : PermL m → PermR m := fun ⟨w, s⟩ =>
        match F w s with
        | none => Sum.inr w
        | some o => Sum.inl (toEdge w o)
      have htoR_inj : Function.Injective toR := by
        rintro ⟨w1, s1⟩ ⟨w2, s2⟩ heq
        have hF1 := (Finset.mem_filter.mp (hF w1)).2
        have hF2 := (Finset.mem_filter.mp (hF w2)).2
        rcases hf1 : F w1 s1 with _ | o1 <;> rcases hf2 : F w2 s2 with _ | o2
        · simp only [toR, hf1, hf2, Sum.inr.injEq] at heq
          subst heq
          exact Prod.ext rfl (hF1.1 (hf1.trans hf2.symm))
        · simp [toR, hf1, hf2] at heq
        · simp [toR, hf1, hf2] at heq
        · simp only [toR, hf1, hf2, Sum.inl.injEq] at heq
          have hm1 : o1 ∈ Sw c w1 := (hF1.2.2.1 s1 o1 hf1).1
          have hm2 : o2 ∈ Sw c w2 := (hF2.2.2.1 s2 o2 hf2).1
          have hc1 := (htoEdge_mem w1 o1).mp hm1
          have hc2 := (htoEdge_mem w2 o2).mp hm2
          rw [heq] at hc1
          have hw : w1 = w2 := by
            rcases w1 with u1 | v1 <;> rcases w2 with u2 | v2
            · simp only [toEdge, Prod.mk.injEq] at heq; exact congrArg Sum.inl heq.1.1
            · simp only at hc1 hc2; rw [hc1] at hc2; exact absurd hc2 Bool.false_ne_true
            · simp only at hc1 hc2; rw [hc1] at hc2; exact absurd hc2.symm Bool.false_ne_true
            · simp only [toEdge, Prod.mk.injEq] at heq
              have h1 := Γ.leftNbr_leftSlot (Γ.adj_rightNbr v1 o1.1)
              have h2 := Γ.leftNbr_leftSlot (Γ.adj_rightNbr v2 o2.1)
              have h3 := congrArg₂ (fun a b => Γ.leftNbr a b) heq.1.1 heq.1.2
              exact congrArg Sum.inr (h1.symm.trans (h3.trans h2))
          subst hw
          have ho : o1 = o2 := htoEdge_inj w1 heq
          subst ho
          exact Prod.ext rfl (hF1.1 (hf1.trans hf2.symm))
      have hcard_LR : Fintype.card (PermL m) = Fintype.card (PermR m) := by
        rw [Fintype.card_congr (permLEquiv m), Fintype.card_congr (permREquiv m)]
      let μ : PermL m ≃ PermR m := Equiv.ofBijective toR
        ((Fintype.bijective_iff_injective_and_card toR).mpr ⟨htoR_inj, hcard_LR⟩)
      refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨w, s⟩ => ?_⟩,
        ?_⟩, ?_⟩
      · rw [hadj_iff]
        have hFw := (Finset.mem_filter.mp (hF w)).2
        rcases hf : F w s with _ | o
        · left; simp [μ, toR, hf]
        · right; exact ⟨o, by simp [μ, toR, hf], (hFw.2.2.1 s o hf).2⟩
      · ext eb
        rcases hp : μ.symm (Sum.inl eb) with ⟨w, s⟩
        have hμp : toR (w, s) = Sum.inl eb := by
          change μ (w, s) = Sum.inl eb; rw [← hp, μ.apply_symm_apply]
        have hFw := (Finset.mem_filter.mp (hF w)).2
        rcases hf : F w s with _ | o
        · simp [toR, hf] at hμp
        · simp only [toR, hf, Sum.inl.injEq] at hμp
          have hc_eq := (htoEdge_mem w o).mp (hFw.2.2.1 s o hf).1
          rw [hμp] at hc_eq
          simp only [bijToAssign, hp]; exact hc_eq.symm
      · funext w s
        change (match toR (w, s) with
          | Sum.inr _ => none
          | Sum.inl eb => if h : ∃ o, toEdge w o = eb then some h.choose else none) = F w s
        rcases hf : F w s with _ | o
        · simp [toR, hf]
        · have hex : ∃ o', toEdge w o' = toEdge w o := ⟨o, rfl⟩
          have hch : hex.choose = o := htoEdge_inj w hex.choose_spec
          simp [toR, hf, hex, hch]
  rw [hcard_eq, Fintype.card_piFinset]
  push_cast; rfl

/-- **Permanent Separation Lemma (Section 6)**: For any connected 3-regular bipartite graph `Γ` on
`(m, m)` vertices and any edge `eStar : Fin m × Fin 3`,
`perm(X(Γ)) - perm(X_{e*}(Γ)) = (-1)^(3*m) * 2^(3*m+1)` over `ℤ`. -/
theorem perm_diff_eq_pow_two {m : ℕ} (Γ : CubicBipartiteGraph m)
    (hconn : ∀ x y : Fin m ⊕ Fin m, Γ.ReachableIn Finset.univ x y)
    (eStar : Fin m × Fin 3) :
    Matrix.permanent (permMatrixFin ℤ Γ) - Matrix.permanent (permMatrixTwistFin ℤ Γ eStar) =
      (-1 : ℤ) ^ (3 * m) * (2 : ℤ) ^ (3 * m + 1) := by
  classical
  rw [permanent_permMatrixFin_eq_card_bijs, permanent_permMatrixTwistFin_eq_card_bijs,
    card_validBijs_eq_sum_prod Γ none, card_validBijs_eq_sum_prod Γ (some eStar)]
  -- Rewrite each local factor using `gEven + gOdd` (and `gEven - gOdd` at `Sum.inl eStar.1`).
  have h1 : ∀ c : (Fin m × Fin 3) × Bool → Bool,
      (∏ w : Fin m ⊕ Fin m, ((localMatchFinset (assignSet Γ c w)).card : ℤ)) =
        ∑ T ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)).powerset,
          (∏ w ∈ T, gOdd (assignSet Γ c w)) *
          (∏ w ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)) \ T, gEven (assignSet Γ c w)) := fun c => by
    have heq : (∏ w : Fin m ⊕ Fin m, ((localMatchFinset (assignSet Γ c w)).card : ℤ)) =
        ∏ w : Fin m ⊕ Fin m, (gOdd (assignSet Γ c w) + gEven (assignSet Γ c w)) :=
      Finset.prod_congr rfl fun w _ => by rw [card_localMatchFinset_eq, add_comm]
    rw [heq, Finset.prod_add]
  have h2 : ∀ c : (Fin m × Fin 3) × Bool → Bool,
      (∏ w : Fin m ⊕ Fin m,
        ((localMatchFinset (if w = Sum.inl eStar.1 then flipSlot eStar.2 (assignSet Γ c w)
          else assignSet Γ c w)).card : ℤ)) =
        ∑ T ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)).powerset,
          (if Sum.inl eStar.1 ∈ T then (-1 : ℤ) else 1) *
          ((∏ w ∈ T, gOdd (assignSet Γ c w)) *
           (∏ w ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)) \ T, gEven (assignSet Γ c w))) := by
    intro c
    have heq : (∏ w : Fin m ⊕ Fin m,
        ((localMatchFinset (if w = Sum.inl eStar.1 then flipSlot eStar.2 (assignSet Γ c w)
          else assignSet Γ c w)).card : ℤ)) =
        ∏ w : Fin m ⊕ Fin m,
          ((if w = Sum.inl eStar.1 then -gOdd (assignSet Γ c w) else gOdd (assignSet Γ c w)) +
            gEven (assignSet Γ c w)) := by
      refine Finset.prod_congr rfl fun w _ => ?_
      split_ifs with hw
      · rw [card_localMatchFinset_eq, gEven_flipSlot, gOdd_flipSlot, add_comm]
      · rw [card_localMatchFinset_eq, add_comm]
    rw [heq, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hprod_neg : (∏ w ∈ T, if w = Sum.inl eStar.1 then -gOdd (assignSet Γ c w)
        else gOdd (assignSet Γ c w)) =
        (if Sum.inl eStar.1 ∈ T then (-1 : ℤ) else 1) * ∏ w ∈ T, gOdd (assignSet Γ c w) := by
      by_cases hmem : Sum.inl eStar.1 ∈ T
      · simp only [hmem, ↓reduceIte]
        rw [← Finset.mul_prod_erase T _ hmem, ← Finset.mul_prod_erase T _ hmem]
        have hrest : (∏ w ∈ T.erase (Sum.inl eStar.1),
            if w = Sum.inl eStar.1 then -gOdd (assignSet Γ c w) else gOdd (assignSet Γ c w)) =
            ∏ w ∈ T.erase (Sum.inl eStar.1), gOdd (assignSet Γ c w) :=
          Finset.prod_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
        simp only [↓reduceIte]; rw [hrest]; ring
      · simp only [hmem, ↓reduceIte, one_mul]
        exact Finset.prod_congr rfl fun w hw => by
          have hne : w ≠ Sum.inl eStar.1 := fun h => hmem (h ▸ hw)
          simp [hne]
    rw [hprod_neg, mul_assoc]
  -- Swap sums over `c` and `T`.
  let F (T : Finset (Fin m ⊕ Fin m)) (c : (Fin m × Fin 3) × Bool → Bool) : ℤ :=
    (∏ w ∈ T, gOdd (assignSet Γ c w)) *
    (∏ w ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)) \ T, gEven (assignSet Γ c w))
  have hdiff : (∑ c, ∏ w, ((localMatchFinset (assignSet Γ c w)).card : ℤ)) -
      (∑ c, ∏ w, ((localMatchFinset (if w = Sum.inl eStar.1 then
        flipSlot eStar.2 (assignSet Γ c w) else assignSet Γ c w)).card : ℤ)) =
      ∑ T ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)).powerset,
        (if Sum.inl eStar.1 ∈ T then (2 : ℤ) else 0) * ∑ c, F T c := by
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_congr rfl fun c _ => h2 c,
      ← Finset.sum_sub_distrib]
    calc (∑ c, ((∑ T ∈ Finset.univ.powerset, F T c) -
            (∑ T ∈ Finset.univ.powerset, (if Sum.inl eStar.1 ∈ T then (-1 : ℤ) else 1) * F T c)))
        = ∑ c, ∑ T ∈ Finset.univ.powerset,
            ((if Sum.inl eStar.1 ∈ T then (2 : ℤ) else 0) * F T c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          split_ifs <;> ring
      _ = ∑ T ∈ Finset.univ.powerset, ∑ c,
            (if Sum.inl eStar.1 ∈ T then (2 : ℤ) else 0) * F T c :=
          Finset.sum_comm
      _ = ∑ T ∈ Finset.univ.powerset,
            (if Sum.inl eStar.1 ∈ T then (2 : ℤ) else 0) * ∑ c, F T c :=
          Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
  rw [hdiff]
  -- Every proper nonempty `T` has a cut edge `e` in connected `Γ`, so `∑ c, F T c = 0`.
  have hvanish : ∀ T : Finset (Fin m ⊕ Fin m), T.Nonempty → T ≠ Finset.univ →
      ∑ c, F T c = 0 := by
    intro T hTne hTuniv
    obtain ⟨x0, hx0⟩ := hTne
    have hex_out : ∃ y0 : Fin m ⊕ Fin m, y0 ∉ T := by
      by_contra hall; push Not at hall
      exact hTuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨y0, hy0⟩ := hex_out
    -- Walk from `x0 ∈ T` to `y0 ∉ T` to find a cut edge `a ∈ T, b ∉ T`.
    have hcut : ∃ a b : Fin m ⊕ Fin m, a ∈ T ∧ b ∉ T ∧ Γ.bipAdj a b = true := by
      have hwalk := hconn x0 y0
      induction hwalk with
      | refl => exact absurd hx0 hy0
      | @tail a b hxa hab ih =>
        by_cases ha : a ∈ T
        · exact ⟨a, b, ha, hy0, hab.2.2⟩
        · exact ih ha
    obtain ⟨a, b, haT, hbT, hab⟩ := hcut
    -- Extract the underlying edge `(u0, j0)` with endpoints `{Sum.inl u0, Sum.inr v0} = {a, b}`.
    have hex_e : ∃ (u0 : Fin m) (j0 : Fin 3),
        (Sum.inl u0 ∈ T ∧ Sum.inr (Γ.leftNbr u0 j0) ∉ T) ∨
        (Sum.inl u0 ∉ T ∧ Sum.inr (Γ.leftNbr u0 j0) ∈ T) := by
      rcases a with u | v <;> rcases b with u' | v'
      · simp at hab
      · have huv : Γ.adj u v' = true := by simpa using hab
        exact ⟨u, Γ.leftSlot u v' huv, Or.inl ⟨haT, by rwa [Γ.leftNbr_leftSlot]⟩⟩
      · have huv : Γ.adj u' v = true := by simpa using hab
        exact ⟨u', Γ.leftSlot u' v huv, Or.inr ⟨hbT, by rwa [Γ.leftNbr_leftSlot]⟩⟩
      · simp at hab
    obtain ⟨u0, j0, hcut_e⟩ := hex_e
    set v0 := Γ.leftNbr u0 j0
    have huv0 : Γ.adj u0 v0 = true := Γ.adj_leftNbr u0 j0
    set jv0 := Γ.rightSlot u0 v0 huv0
    -- Define the involution `φ` swapping `c((u0, j0), false) ↔ c((u0, j0), true)`.
    let φ : ((Fin m × Fin 3) × Bool → Bool) ≃ ((Fin m × Fin 3) × Bool → Bool) :=
      { toFun := fun c eb => if eb.1 = (u0, j0) then c ((u0, j0), !eb.2) else c eb
        invFun := fun c eb => if eb.1 = (u0, j0) then c ((u0, j0), !eb.2) else c eb
        left_inv := fun c => by ext ⟨e, b⟩; by_cases he : e = (u0, j0) <;> simp [he]
        right_inv := fun c => by ext ⟨e, b⟩; by_cases he : e = (u0, j0) <;> simp [he] }
    have hassign_φ : ∀ c w, assignSet Γ (φ c) w =
        if w = Sum.inl u0 then flipSlot j0 (assignSet Γ c w)
        else if w = Sum.inr v0 then flipSlot jv0 (assignSet Γ c w)
        else assignSet Γ c w := by
      intro c w
      rcases w with u | v
      · by_cases hu : u = u0
        · subst hu
          ext ⟨j, b⟩
          simp only [↓reduceIte, mem_flipSlot_iff, assignSet, Finset.mem_filter, Finset.mem_univ,
            true_and, φ, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
          by_cases hj : j = j0 <;> simp [hj]
        · ext ⟨j, b⟩
          simp [hu, assignSet, φ]
      · by_cases hv : v = v0
        · subst hv
          ext ⟨j, b⟩
          simp only [Sum.inr_ne_inl, ↓reduceIte, mem_flipSlot_iff, assignSet, Finset.mem_filter,
            Finset.mem_univ, true_and, φ, Equiv.coe_fn_mk, Prod.mk.injEq]
          by_cases hj : j = jv0
          · subst hj
            have hrn : Γ.rightNbr v0 jv0 = u0 := Γ.rightNbr_rightSlot huv0
            have hls : Γ.leftSlot (Γ.rightNbr v0 jv0) v0 (Γ.adj_rightNbr v0 jv0) = j0 :=
              (Γ.leftNbr _).injective (by rw [Γ.leftNbr_leftSlot, hrn])
            rw [hls, hrn]; simp
          · have hne : ¬ (Γ.rightNbr v0 j = u0 ∧
                Γ.leftSlot (Γ.rightNbr v0 j) v0 (Γ.adj_rightNbr v0 j) = j0) := by
              rintro ⟨hrn, _⟩
              exact hj ((Γ.rightNbr v0).injective (hrn.trans (Γ.rightNbr_rightSlot huv0).symm))
            simp [hj, hne]
        · ext ⟨j, b⟩
          have hne : ¬ (Γ.rightNbr v j = u0 ∧
              Γ.leftSlot (Γ.rightNbr v j) v (Γ.adj_rightNbr v j) = j0) := by
            rintro ⟨hrn, hls⟩
            have h1 := Γ.leftNbr_leftSlot (Γ.adj_rightNbr v j)
            have h2 := congrArg₂ (fun a b => Γ.leftNbr a b) hrn hls
            exact hv (h1.symm.trans h2)
          simp [Sum.inr_ne_inl, hv, assignSet, φ, hne]
    have hF_neg : ∀ c, F T (φ c) = -F T c := by
      intro c
      have hodd_prod :
          (∏ w ∈ T, gOdd (assignSet Γ (φ c) w)) = -(∏ w ∈ T, gOdd (assignSet Γ c w)) := by
        rcases hcut_e with ⟨huT, hvT⟩ | ⟨huT, hvT⟩
        · rw [← Finset.mul_prod_erase T _ huT, ← Finset.mul_prod_erase T _ huT,
            hassign_φ c (Sum.inl u0)]
          simp only [↓reduceIte, gOdd_flipSlot]
          have hrest : (∏ w ∈ T.erase (Sum.inl u0), gOdd (assignSet Γ (φ c) w)) =
              ∏ w ∈ T.erase (Sum.inl u0), gOdd (assignSet Γ c w) :=
            Finset.prod_congr rfl fun w hw => by
              have h1 : w ≠ Sum.inl u0 := (Finset.mem_erase.mp hw).1
              have h2 : w ≠ Sum.inr v0 := fun h => hvT (h ▸ (Finset.mem_erase.mp hw).2)
              rw [hassign_φ c w]; simp only [h1, h2, ↓reduceIte]
          rw [hrest]; ring
        · rw [← Finset.mul_prod_erase T _ hvT, ← Finset.mul_prod_erase T _ hvT,
            hassign_φ c (Sum.inr v0)]
          simp only [Sum.inr_ne_inl, ↓reduceIte, gOdd_flipSlot]
          have hrest : (∏ w ∈ T.erase (Sum.inr v0), gOdd (assignSet Γ (φ c) w)) =
              ∏ w ∈ T.erase (Sum.inr v0), gOdd (assignSet Γ c w) :=
            Finset.prod_congr rfl fun w hw => by
              have h1 : w ≠ Sum.inr v0 := (Finset.mem_erase.mp hw).1
              have h2 : w ≠ Sum.inl u0 := fun h => huT (h ▸ (Finset.mem_erase.mp hw).2)
              rw [hassign_φ c w]; simp only [h2, h1, ↓reduceIte]
          rw [hrest]; ring
      have heven_prod : (∏ w ∈ Finset.univ \ T, gEven (assignSet Γ (φ c) w)) =
          ∏ w ∈ Finset.univ \ T, gEven (assignSet Γ c w) :=
        Finset.prod_congr rfl fun w _ => by
          rw [hassign_φ c w]; split_ifs <;> simp [gEven_flipSlot]
      dsimp only [F]; rw [hodd_prod, heven_prod]; ring
    have hsum_neg : (∑ c, F T c) = -(∑ c, F T c) := by
      calc (∑ c, F T c) = ∑ c, F T (φ c) := (Equiv.sum_comp φ (F T)).symm
        _ = ∑ c, (-F T c) := Finset.sum_congr rfl fun c _ => hF_neg c
        _ = -(∑ c, F T c) := Finset.sum_neg_distrib (f := F T)
    linarith
  -- Isolate `T = univ` in the sum over `Finset.univ.powerset`.
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin m ⊕ Fin m))]
  · simp only [Finset.mem_univ, ↓reduceIte, Finset.sdiff_self, Finset.prod_empty, mul_one, F]
    -- Evaluate `∑ c, ∏ w, gOdd (assignSet Γ c w)` = `(-1)^(3*m) * 2^(3*m)`.
    let Split := Finset.univ.filter fun c : (Fin m × Fin 3) × Bool → Bool =>
      ∀ e : Fin m × Fin 3, c (e, false) ≠ c (e, true)
    have hzero_nonSplit : ∀ c ∉ Split, (∏ w : Fin m ⊕ Fin m, gOdd (assignSet Γ c w)) = 0 := by
      intro c hc
      simp only [Split, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      push Not at hc
      obtain ⟨⟨u, ju⟩, heq⟩ := hc
      cases hb : c ((u, ju), false)
      · -- Both `(u, ju, false)` and `(u, ju, true)` are assigned to `Sum.inl u`: full pair!
        have hb' : c ((u, ju), true) = false := heq.symm.trans hb
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl u)) ?_
        have hpair : ∃ j : Fin 3, (j, false) ∈ assignSet Γ c (Sum.inl u) ∧
            (j, true) ∈ assignSet Γ c (Sum.inl u) :=
          ⟨ju, by simp [assignSet, hb], by simp [assignSet, hb']⟩
        unfold gOdd; simp [hpair]
      · -- Both assigned to `Sum.inr (Γ.leftNbr u ju)`: full pair!
        have hb' : c ((u, ju), true) = true := heq.symm.trans hb
        set v := Γ.leftNbr u ju
        have huv : Γ.adj u v = true := Γ.adj_leftNbr u ju
        set jv := Γ.rightSlot u v huv
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr v)) ?_
        have hrn : Γ.rightNbr v jv = u := Γ.rightNbr_rightSlot huv
        have hls : Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv) = ju :=
          (Γ.leftNbr _).injective (by rw [Γ.leftNbr_leftSlot, hrn])
        have hm0 : (jv, false) ∈ assignSet Γ c (Sum.inr v) := by
          simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hls, hrn]; exact hb
        have hm1 : (jv, true) ∈ assignSet Γ c (Sum.inr v) := by
          simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hls, hrn]; exact hb'
        have hpair : ∃ j : Fin 3, (j, false) ∈ assignSet Γ c (Sum.inr v) ∧
            (j, true) ∈ assignSet Γ c (Sum.inr v) := ⟨jv, hm0, hm1⟩
        unfold gOdd; simp [hpair]
    have hval_split :
        ∀ c ∈ Split, (∏ w : Fin m ⊕ Fin m, gOdd (assignSet Γ c w)) = (-1 : ℤ) ^ (3 * m) := by
      intro c hc
      have hsp := (Finset.mem_filter.mp hc).2
      have hw_val : ∀ w : Fin m ⊕ Fin m, gOdd (assignSet Γ c w) =
          (-1 : ℤ) ^ (∑ j : Fin 3, if (j, true) ∈ assignSet Γ c w then (1 : ℕ) else 0) := by
        intro w
        have hslot_uniq :
            ∀ j : Fin 3, ((j, true) ∈ assignSet Γ c w) ↔ ((j, false) ∉ assignSet Γ c w) := by
          intro j
          rcases w with u | v
          · have hne := hsp (u, j)
            simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and]
            cases h0 : c ((u, j), false) <;> cases h1 : c ((u, j), true)
            · rw [h0, h1] at hne; exact absurd rfl hne
            · simp
            · simp
            · rw [h0, h1] at hne; exact absurd rfl hne
          · have hne := hsp (Γ.rightNbr v j, Γ.leftSlot (Γ.rightNbr v j) v (Γ.adj_rightNbr v j))
            simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and]
            cases h0 :
                c ((Γ.rightNbr v j, Γ.leftSlot (Γ.rightNbr v j) v (Γ.adj_rightNbr v j)), false) <;>
              cases h1 :
                c ((Γ.rightNbr v j, Γ.leftSlot (Γ.rightNbr v j) v (Γ.adj_rightNbr v j)), true)
            · rw [h0, h1] at hne; exact absurd rfl hne
            · simp
            · simp
            · rw [h0, h1] at hne; exact absurd rfl hne
        have hnopair : ¬ ∃ j : Fin 3, (j, false) ∈ assignSet Γ c w ∧ (j, true) ∈ assignSet Γ c w :=
          fun ⟨j, hf, ht⟩ => (hslot_uniq j).mp ht hf
        have hcard3 : (assignSet Γ c w).card = 3 := by
          have hbij : (assignSet Γ c w).card = (Finset.univ : Finset (Fin 3)).card := by
            refine Finset.card_bij (fun o _ => o.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · rintro ⟨j1, b1⟩ h1 ⟨j2, b2⟩ h2 (rfl : j1 = j2)
              cases b1 <;> cases b2
              · rfl
              · exact absurd ⟨j1, h1, h2⟩ hnopair
              · exact absurd ⟨j1, h2, h1⟩ hnopair
              · rfl
            · intro j _
              by_cases ht : (j, true) ∈ assignSet Γ c w
              · exact ⟨(j, true), ht, rfl⟩
              · exact ⟨(j, false), not_not.mp fun hf => ht ((hslot_uniq j).mpr hf), rfl⟩
          simpa using hbij
        unfold gOdd
        simp only [hcard3, ↓reduceIte, hnopair, Fin.sum_univ_three]
        by_cases h0 : (0, true) ∈ assignSet Γ c w <;>
          by_cases h1 : (1, true) ∈ assignSet Γ c w <;>
          by_cases h2 : (2, true) ∈ assignSet Γ c w <;>
          simp [h0, h1, h2]
      rw [Finset.prod_congr rfl fun w _ => hw_val w, Finset.prod_pow_eq_pow_sum]
      congr 1
      -- Count total `(w, j)` with `(j, true) ∈ assignSet Γ c w`: each edge `e` contributes `1`!
      rw [Fintype.sum_sum_type]
      have hR_sum : (∑ v : Fin m, ∑ j : Fin 3,
          if (j, true) ∈ assignSet Γ c (Sum.inr v) then (1 : ℕ) else 0) =
          ∑ u : Fin m, ∑ ju : Fin 3, if c ((u, ju), true) = true then (1 : ℕ) else 0 := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let eEquiv : (Fin m × Fin 3) ≃ (Fin m × Fin 3) :=
          { toFun := fun ⟨v, jv⟩ =>
              (Γ.rightNbr v jv, Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv))
            invFun := fun ⟨u, ju⟩ =>
              (Γ.leftNbr u ju, Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju))
            left_inv := fun ⟨v, jv⟩ => by
              refine Prod.ext (Γ.leftNbr_leftSlot (Γ.adj_rightNbr v jv)) ?_
              dsimp only
              let u := Γ.rightNbr v jv
              let ju := Γ.leftSlot u v (Γ.adj_rightNbr v jv)
              have hv : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot (Γ.adj_rightNbr v jv)
              apply (Γ.rightNbr (Γ.leftNbr u ju)).injective
              exact (Γ.rightNbr_rightSlot (Γ.adj_leftNbr u ju)).trans
                (congrArg (fun x => Γ.rightNbr x jv) hv).symm
            right_inv := fun ⟨u, ju⟩ => by
              refine Prod.ext (Γ.rightNbr_rightSlot (Γ.adj_leftNbr u ju)) ?_
              dsimp only
              let v := Γ.leftNbr u ju
              let jv := Γ.rightSlot u v (Γ.adj_leftNbr u ju)
              have hu : Γ.rightNbr v jv = u := Γ.rightNbr_rightSlot (Γ.adj_leftNbr u ju)
              apply (Γ.leftNbr (Γ.rightNbr v jv)).injective
              exact (Γ.leftNbr_leftSlot (Γ.adj_rightNbr v jv)).trans
                (congrArg (fun x => Γ.leftNbr x ju) hu).symm }
        simpa [assignSet, eEquiv] using
          Equiv.sum_comp eEquiv (fun p => if c (p, true) = true then (1 : ℕ) else 0)
      rw [hR_sum, ← Finset.sum_add_distrib]
      calc (∑ u : Fin m, ((∑ j : Fin 3, if (j, true) ∈ assignSet Γ c (Sum.inl u) then 1 else 0) +
              (∑ ju : Fin 3, if c ((u, ju), true) = true then 1 else 0)))
          = ∑ u : Fin m, ∑ ju : Fin 3, 1 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ju _ => ?_
            simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and]
            cases c ((u, ju), true) <;> simp
        _ = 3 * m := by simp [mul_comm]
    have hcard_split : Split.card = 2 ^ (3 * m) := by
      have hbij : Split.card = (Finset.univ : Finset (Fin m × Fin 3 → Bool)).card := by
        refine Finset.card_bij (fun c _ e => c (e, false)) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro c1 h1 c2 h2 heq
          have hs1 := (Finset.mem_filter.mp h1).2
          have hs2 := (Finset.mem_filter.mp h2).2
          ext ⟨e, b⟩
          cases b
          · exact congrFun heq e
          · have h0 : c1 (e, false) = c2 (e, false) := congrFun heq e
            have a1 := hs1 e
            have a2 := hs2 e
            rw [h0] at a1
            cases hc2f : c2 (e, false) <;> cases hc1t : c1 (e, true) <;>
              cases hc2t : c2 (e, true) <;>
              first | rfl | (rw [hc2f, hc1t] at a1; exact absurd rfl a1) |
                (rw [hc2f, hc2t] at a2; exact absurd rfl a2)
        · intro f _
          refine ⟨fun eb => if eb.2 then !f eb.1 else f eb.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by cases f e <;> simp⟩, ?_⟩
          ext e; simp
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_bool]
      congr 1; ring
    have hsum_split : (∑ c, ∏ w : Fin m ⊕ Fin m, gOdd (assignSet Γ c w)) =
        (-1 : ℤ) ^ (3 * m) * (2 : ℤ) ^ (3 * m) := by
      rw [← Finset.sum_subset (Finset.subset_univ Split) (fun c _ hc => hzero_nonSplit c hc),
        Finset.sum_congr rfl fun c hc => hval_split c hc, Finset.sum_const, hcard_split,
        nsmul_eq_mul]
      push_cast; ring
    rw [hsum_split, pow_succ]; ring
  · intro T hT hne
    by_cases hmem : Sum.inl eStar.1 ∈ T
    · simp only [hmem, ↓reduceIte, hvanish T ⟨Sum.inl eStar.1, hmem⟩ hne, mul_zero]
    · simp [hmem]
  · simp

/-- Over any commutative ring `K` without zero divisors in which `(2 : K) ≠ 0` (in particular, any
field of characteristic `≠ 2`), the permanents of `X(Γ)` and `X̃(Γ)` differ whenever `Γ` is
connected. -/
theorem perm_permMatrixFin_ne_permMatrixTwistFin {m : ℕ} {K : Type*} [CommRing K]
    [NoZeroDivisors K] (h2 : (2 : K) ≠ 0) (Γ : CubicBipartiteGraph m)
    (hconn : ∀ x y : Fin m ⊕ Fin m, Γ.ReachableIn Finset.univ x y) (eStar : Fin m × Fin 3) :
    Matrix.permanent (permMatrixFin K Γ) ≠ Matrix.permanent (permMatrixTwistFin K Γ eStar) := by
  have hcast : ∀ M : Matrix (Fin (8 * m)) (Fin (8 * m)) ℤ,
      Matrix.permanent (M.map (Int.castRingHom K)) = ((Matrix.permanent M : ℤ) : K) := fun M => by
    simp only [Matrix.permanent, Matrix.map_apply, Int.cast_sum, Int.cast_prod, eq_intCast]
  have hM1 : permMatrixFin K Γ = (permMatrixFin ℤ Γ).map (Int.castRingHom K) := by
    ext i j
    simp only [permMatrixFin, Matrix.map_apply, Matrix.of_apply, eq_intCast]
    split_ifs <;> simp
  have hM2 : permMatrixTwistFin K Γ eStar =
      (permMatrixTwistFin ℤ Γ eStar).map (Int.castRingHom K) := by
    ext i j
    simp only [permMatrixTwistFin, Matrix.map_apply, Matrix.of_apply, eq_intCast]
    split_ifs <;> simp
  intro heq
  have hdiff0 :
      ((Matrix.permanent (permMatrixFin ℤ Γ) : ℤ) : K) -
        ((Matrix.permanent (permMatrixTwistFin ℤ Γ eStar) : ℤ) : K) = 0 := by
    rw [← hcast (permMatrixFin ℤ Γ), ← hcast (permMatrixTwistFin ℤ Γ eStar),
      ← hM1, ← hM2, heq, sub_self]
  have hval := congrArg (Int.cast : ℤ → K) (perm_diff_eq_pow_two Γ hconn eStar)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat] at hval
  rw [hdiff0] at hval
  have hne : ((-1 : K) ^ (3 * m) * (2 : K) ^ (3 * m + 1)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ h2)
    intro hneg1
    have h1 : (1 : K) = 0 := by
      have := congrArg Neg.neg hneg1
      simpa using this
    exact h2 (by rw [show (2 : K) = 1 + 1 by norm_num, h1, add_zero])
  exact hne hval.symm

/-- Every `α`-expander (`0 < α`) is connected (`∀ x y, Γ.ReachableIn univ x y`). -/
theorem connected_of_isAlphaExpander {m : ℕ} {α : ℝ} (hα : 0 < α)
    (Γ : CubicBipartiteGraph m) (hexp : IsAlphaExpander Γ α) :
    ∀ x y : Fin m ⊕ Fin m, Γ.ReachableIn Finset.univ x y := by
  classical
  intro x y
  let C : Finset (Fin m ⊕ Fin m) := Finset.univ.filter fun z => Γ.ReachableIn Finset.univ x z
  have hC_bd : Γ.edgeBoundary C = ∅ := by
    ext ⟨a, b⟩
    simp only [CubicBipartiteGraph.mem_edgeBoundary, Finset.notMem_empty, iff_false, not_and]
    intro ha hb hadj
    have hxa : Γ.ReachableIn Finset.univ x a := (Finset.mem_filter.mp ha).2
    have hxb : Γ.ReachableIn Finset.univ x b :=
      Relation.ReflTransGen.tail hxa ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩)
  have hC_ne : 0 < C.card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Γ.reachableIn_refl _ _⟩⟩
  by_cases hle : C.card ≤ m
  · have h1 := hexp C hle
    rw [hC_bd, Finset.card_empty, Nat.cast_zero] at h1
    have hpos : (0 : ℝ) < α * (C.card : ℝ) := mul_pos hα (Nat.cast_pos.mpr hC_ne)
    linarith
  · -- `C.card > m`, so `Cᶜ.card < m` and `edgeBoundary Cᶜ = ∅`, forcing `Cᶜ = ∅`.
    have hCc_le : Cᶜ.card ≤ m := by
      have := Finset.card_compl C
      rw [Fintype.card_sum, Fintype.card_fin] at this
      omega
    have hCc_bd : Γ.edgeBoundary Cᶜ = ∅ := by
      ext ⟨a, b⟩
      simp only [CubicBipartiteGraph.mem_edgeBoundary, Finset.mem_compl, not_not,
        Finset.notMem_empty, iff_false, not_and]
      intro ha hb hadj
      have hxb : Γ.ReachableIn Finset.univ x b := (Finset.mem_filter.mp hb).2
      have hba : Γ.bipAdj b a = true := by rw [Γ.bipAdj_symm]; exact hadj
      have hxa : Γ.ReachableIn Finset.univ x a :=
        Relation.ReflTransGen.tail hxb ⟨Finset.mem_univ _, Finset.mem_univ _, hba⟩
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩)
    have h1 := hexp Cᶜ hCc_le
    rw [hCc_bd, Finset.card_empty, Nat.cast_zero] at h1
    have hCc0 : Cᶜ.card = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < α * (Cᶜ.card : ℝ) :=
        mul_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
      linarith
    have hyC : y ∈ C := by
      by_contra hyNot
      have : 0 < Cᶜ.card := Finset.card_pos.mpr ⟨y, Finset.mem_compl.mpr hyNot⟩
      omega
    exact (Finset.mem_filter.mp hyC).2

/-! ### Public API Lemmas for `PermanentGadget` -/

theorem permAdj_cap {m : ℕ} (Γ : CubicBipartiteGraph m) (w w' : Fin m ⊕ Fin m) (s : Fin 4) :
    permAdj Γ (w, s) (Sum.inr w') = (w == w') := rfl

theorem permAdj_inl_edge {m : ℕ} (Γ : CubicBipartiteGraph m) (u u' : Fin m) (s : Fin 4)
    (ju : Fin 3) (b : Bool) :
    permAdj Γ (Sum.inl u, s) (Sum.inl ((u', ju), b)) = ((u == u') && gadgetAdj s (ju, b)) := rfl

theorem permAdj_inr_edge {m : ℕ} (Γ : CubicBipartiteGraph m) (v u' : Fin m) (s : Fin 4)
    (ju : Fin 3) (b : Bool) :
    permAdj Γ (Sum.inr v, s) (Sum.inl ((u', ju), b)) =
      if h : Γ.leftNbr u' ju = v then
        gadgetAdj s (Γ.rightSlot u' v (h ▸ Γ.adj_leftNbr u' ju), b)
      else false := rfl

theorem permAdjTwist_inl_edge {m : ℕ} (Γ : CubicBipartiteGraph m) (e e' : Fin m × Fin 3)
    (u : Fin m) (s : Fin 4) (b : Bool) :
    permAdjTwist Γ e (Sum.inl u, s) (Sum.inl (e', b)) =
      if u = e.1 ∧ e' = e then gadgetAdj s (e.2, !b)
      else permAdj Γ (Sum.inl u, s) (Sum.inl (e', b)) := rfl

theorem permAdjTwist_inr_edge {m : ℕ} (Γ : CubicBipartiteGraph m) (e e' : Fin m × Fin 3)
    (v : Fin m) (s : Fin 4) (b : Bool) :
    permAdjTwist Γ e (Sum.inr v, s) (Sum.inl (e', b)) =
      permAdj Γ (Sum.inr v, s) (Sum.inl (e', b)) := rfl

theorem permAdjTwist_cap {m : ℕ} (Γ : CubicBipartiteGraph m) (e : Fin m × Fin 3)
    (w w' : Fin m ⊕ Fin m) (s : Fin 4) :
    permAdjTwist Γ e (w, s) (Sum.inr w') = permAdj Γ (w, s) (Sum.inr w') := by
  cases w <;> rfl

theorem permMatrixFin_apply (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m)
    (i j : Fin (8 * m)) :
    permMatrixFin R Γ i j =
      if permAdj Γ ((permLEquiv m).symm i) ((permREquiv m).symm j) = true then 1 else 0 := rfl

theorem permMatrixTwistFin_apply (R : Type*) [Semiring R] {m : ℕ} (Γ : CubicBipartiteGraph m)
    (e : Fin m × Fin 3) (i j : Fin (8 * m)) :
    permMatrixTwistFin R Γ e i j =
      if permAdjTwist Γ e ((permLEquiv m).symm i) ((permREquiv m).symm j) = true then 1 else 0 :=
  rfl

end

end Papers.lipics_itcs_2022_52
