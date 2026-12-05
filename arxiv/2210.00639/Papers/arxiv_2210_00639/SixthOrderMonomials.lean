module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00639.SixthOrderCoefficients

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unrestricted Sixth-Order Orthogonal Monomial Integrals

This module defines the fifteen six-index pairing weights (`pairWeight6`) and proves the
unrestricted sixth-order orthogonal monomial formulas on $\mathbb{O}_{n-1}$ for arbitrary lower
indices $(a, b, c, d_1, e, f)$ in all three upper-index regimes: six identical upper indices,
four-and-two upper indices, and three distinct pairs of upper indices, proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2210_00639.kroneckerDelta`,
  `Papers.arxiv_2210_00639.pair6`,
  `Papers.arxiv_2210_00639.groupB6`,
  `Papers.arxiv_2210_00639.groupC6`,
  `Papers.arxiv_2210_00639.pairWeight6`,
  `Papers.arxiv_2210_00639.pairWeight6Two`: Kronecker delta and 15-pairing weights on
  6-tuples.
- `Papers.arxiv_2210_00639.orthHaarIntegral_six_same_upper`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_two_upper_of_ne`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_six_distinct_upper`: unrestricted sixth-order
  orthogonal monomial formulas.

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.5 & Appendix (, Proof of Lemma 3 /
    , lines 872--973, displays , , and
    ): `orthHaarIntegral_six_same_upper`, `orthHaarIntegral_six_two_upper_of_ne`,
    `orthHaarIntegral_six_distinct_upper`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. Six-Tuple Pairing Weights -/

section PairingWeights6

/-- Real-valued Kronecker delta $\delta_{xy}$. -/
def kroneckerDelta {α : Type*} [DecidableEq α] (x y : α) : ℝ :=
  if x = y then 1 else 0

/-- Definitional unfolding for `kroneckerDelta`. -/
theorem kroneckerDelta_def {α : Type*} [DecidableEq α] (x y : α) :
    kroneckerDelta x y = if x = y then 1 else 0 :=
  rfl

/-- Entrywise formula for `kroneckerDelta`. -/
@[simp, grind =]
theorem kroneckerDelta_apply {α : Type*} [DecidableEq α] (x y : α) :
    kroneckerDelta x y = if x = y then 1 else 0 :=
  rfl

/-- Diagonal evaluation `kroneckerDelta x x = 1`. -/
theorem kroneckerDelta_self {α : Type*} [DecidableEq α] (x : α) :
    kroneckerDelta x x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Off-diagonal evaluation `kroneckerDelta x y = 0` when `x ≠ y`. -/
theorem kroneckerDelta_of_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    kroneckerDelta x y = 0 :=
  ite_eq_right_iff.mpr fun hxy ↦ (h hxy).elim

private lemma kroneckerDelta_of_ne_symm {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    kroneckerDelta y x = 0 :=
  kroneckerDelta_of_ne h.symm

/-- Symmetry `kroneckerDelta x y = kroneckerDelta y x`. -/
theorem kroneckerDelta_comm {α : Type*} [DecidableEq α] (x y : α) :
    kroneckerDelta x y = kroneckerDelta y x := by
  by_cases h : x = y
  · subst h; rfl
  · simp [kroneckerDelta_apply, h, Ne.symm h]

/-- Idempotence `kroneckerDelta x y * kroneckerDelta x y = kroneckerDelta x y`. -/
theorem kroneckerDelta_mul_self {α : Type*} [DecidableEq α] (x y : α) :
    kroneckerDelta x y * kroneckerDelta x y = kroneckerDelta x y := by
  by_cases h : x = y <;> simp [kroneckerDelta_apply, h]

/-- Transitive collapse `kroneckerDelta x y * kroneckerDelta x z * kroneckerDelta y z =
kroneckerDelta x y * kroneckerDelta x z`. -/
theorem kroneckerDelta_triple_mul {α : Type*} [DecidableEq α] (x y z : α) :
    kroneckerDelta x y * kroneckerDelta x z * kroneckerDelta y z =
      kroneckerDelta x y * kroneckerDelta x z := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z <;> simp [kroneckerDelta_apply, hxz]
  · simp [kroneckerDelta_apply, hxy]

/-- Three-pair Kronecker product $\delta_{x_1 y_1}\delta_{x_2 y_2}\delta_{x_3 y_3}$. -/
def pair6 {α : Type*} [DecidableEq α] (x₁ y₁ x₂ y₂ x₃ y₃ : α) : ℝ :=
  kroneckerDelta x₁ y₁ * kroneckerDelta x₂ y₂ * kroneckerDelta x₃ y₃

/-- Definitional unfolding for `pair6`. -/
theorem pair6_def {α : Type*} [DecidableEq α] (x₁ y₁ x₂ y₂ x₃ y₃ : α) :
    pair6 x₁ y₁ x₂ y₂ x₃ y₃ =
      kroneckerDelta x₁ y₁ * kroneckerDelta x₂ y₂ * kroneckerDelta x₃ y₃ :=
  rfl

/-- Sum of the six single-pair-preserving matchings relative to `(ab|cd|ef)`. -/
def groupB6 {α : Type*} [DecidableEq α] (a b c d₁ e f : α) : ℝ :=
  pair6 a c b d₁ e f + pair6 a d₁ b c e f + pair6 a e c d₁ b f +
  pair6 a f c d₁ b e + pair6 a b c e d₁ f + pair6 a b c f d₁ e

/-- Definitional unfolding for `groupB6`. -/
theorem groupB6_def {α : Type*} [DecidableEq α] (a b c d₁ e f : α) :
    groupB6 a b c d₁ e f =
      pair6 a c b d₁ e f + pair6 a d₁ b c e f + pair6 a e c d₁ b f +
      pair6 a f c d₁ b e + pair6 a b c e d₁ f + pair6 a b c f d₁ e :=
  rfl

/-- Sum of the eight completely mixed matchings relative to `(ab|cd|ef)`. -/
def groupC6 {α : Type*} [DecidableEq α] (a b c d₁ e f : α) : ℝ :=
  pair6 a c b e d₁ f + pair6 a c b f d₁ e + pair6 a d₁ c e b f + pair6 a d₁ c f b e +
  pair6 a e b c d₁ f + pair6 a e b d₁ c f + pair6 a f b c d₁ e + pair6 a f b d₁ c e

/-- Definitional unfolding for `groupC6`. -/
theorem groupC6_def {α : Type*} [DecidableEq α] (a b c d₁ e f : α) :
    groupC6 a b c d₁ e f =
      pair6 a c b e d₁ f + pair6 a c b f d₁ e + pair6 a d₁ c e b f + pair6 a d₁ c f b e +
      pair6 a e b c d₁ f + pair6 a e b d₁ c f + pair6 a f b c d₁ e + pair6 a f b d₁ c e :=
  rfl

/-- Weighted sum over all fifteen perfect matchings of `(a, b, c, d₁, e, f)` stratified by
orbit size `(1, 6, 8)` relative to `(ab|cd|ef)`. -/
def pairWeight6 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ) (a b c d₁ e f : α) : ℝ :=
  w0 * pair6 a b c d₁ e f + w1 * groupB6 a b c d₁ e f + w2 * groupC6 a b c d₁ e f

/-- Definitional unfolding for `pairWeight6`. -/
theorem pairWeight6_def {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ) (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 a b c d₁ e f =
      w0 * pair6 a b c d₁ e f + w1 * groupB6 a b c d₁ e f + w2 * groupC6 a b c d₁ e f :=
  rfl

private lemma pairWeight6_swap01 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 b a c d₁ e f = pairWeight6 w0 w1 w2 a b c d₁ e f := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_swap23 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 a b d₁ c e f = pairWeight6 w0 w1 w2 a b c d₁ e f := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_swap45 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 a b c d₁ f e = pairWeight6 w0 w1 w2 a b c d₁ e f := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_swap01_23 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 c d₁ a b e f = pairWeight6 w0 w1 w2 a b c d₁ e f := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_swap23_45 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 a b e f c d₁ = pairWeight6 w0 w1 w2 a b c d₁ e f := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_swap01_45 {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6 w0 w1 w2 e f c d₁ a b = pairWeight6 w0 w1 w2 a b c d₁ e f := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_const_shape1 {α : Type*} [DecidableEq α] (c : ℝ) (x y z : α) :
    pairWeight6 c c c x y x y z z = pairWeight6 c c c x x y y z z := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_const_shape2 {α : Type*} [DecidableEq α] (c : ℝ) (x y z : α) :
    pairWeight6 c c c x y z z x y = pairWeight6 c c c x x y y z z := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

private lemma pairWeight6_const_shape3 {α : Type*} [DecidableEq α] (c : ℝ) (x y z : α) :
    pairWeight6 c c c x y z x y z = pairWeight6 c c c x x y y z z := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]; simp only [kroneckerDelta_comm]; ring

end PairingWeights6

/-! ### 2. Unrestricted Sixth-Order Monomial Formulas -/

section UnrestrictedMonomials6

private lemma secondDistinct_exists {n : ℕ} (hn : 4 ≤ n) (x : Fin (n - 1)) :
    ∃ y : Fin (n - 1), x ≠ y := by
  refine ⟨if x = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  by_cases h : x = ⟨0, by omega⟩
  · subst h; simp [Fin.ext_iff]
  · simp [h]

private lemma thirdDistinct_exists {n : ℕ} (hn : 4 ≤ n) (x y : Fin (n - 1)) :
    ∃ z : Fin (n - 1), x ≠ z ∧ y ≠ z := by
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  let z1 : Fin (n - 1) := ⟨1, by omega⟩
  let z2 : Fin (n - 1) := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  have h02 : z0 ≠ z2 := by simp [z0, z2, Fin.ext_iff]
  have h12 : z1 ≠ z2 := by simp [z1, z2, Fin.ext_iff]
  by_cases hx0 : x = z0
  · subst hx0
    by_cases hy1 : y = z1
    · exact ⟨z2, h02, hy1 ▸ h12⟩
    · exact ⟨z1, h01, hy1⟩
  · by_cases hy0 : y = z0
    · subst hy0
      by_cases hx1 : x = z1
      · exact ⟨z2, hx1 ▸ h12, h02⟩
      · exact ⟨z1, hx1, h01⟩
    · exact ⟨z0, hx0, hy0⟩

private def permPair {d : ℕ} (x₁ x₂ y₁ y₂ : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap (Equiv.swap x₁ y₁ x₂) y₂ * Equiv.swap x₁ y₁

private lemma permPair_left {d : ℕ} {x₁ x₂ y₁ y₂ : Fin d} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    permPair x₁ x₂ y₁ y₂ x₁ = y₁ := by
  simp only [permPair, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hx ((Equiv.swap x₁ y₁).injective (by simpa using h))) hy

private lemma permPair_right {d : ℕ} {x₁ x₂ y₁ y₂ : Fin d} :
    permPair x₁ x₂ y₁ y₂ x₂ = y₂ := by
  simp [permPair]

private lemma permPair_swap_of_ne {d : ℕ} {a b x : Fin d} (hxa : x ≠ a) (hxb : x ≠ b) :
    permPair a b b a x = x := by
  simp only [permPair, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_self, Equiv.refl_apply]
  exact Equiv.swap_apply_of_ne_of_ne hxa hxb

private def permTriple {d : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap (permPair x₁ x₂ y₁ y₂ x₃) y₃ * permPair x₁ x₂ y₁ y₂

private lemma permTriple_one {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₁ = y₁ := by
  have h1 : permPair x₁ x₂ y₁ y₂ x₁ = y₁ := permPair_left hx12 hy12
  rw [permTriple, Equiv.Perm.coe_mul, Function.comp_apply, h1]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h : y₁ = permPair x₁ x₂ y₁ y₂ x₃ ↦
      hx13 ((permPair x₁ x₂ y₁ y₂).injective (h.symm.trans h1.symm)).symm) hy13

private lemma permTriple_two {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d}
    (hx23 : x₂ ≠ x₃) (hy23 : y₂ ≠ y₃) :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₂ = y₂ := by
  have h2 : permPair x₁ x₂ y₁ y₂ x₂ = y₂ := permPair_right
  rw [permTriple, Equiv.Perm.coe_mul, Function.comp_apply, h2]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h : y₂ = permPair x₁ x₂ y₁ y₂ x₃ ↦
      hx23 ((permPair x₁ x₂ y₁ y₂).injective (h.symm.trans h2.symm)).symm) hy23

private lemma permTriple_three {d : ℕ} {x₁ x₂ x₃ y₁ y₂ y₃ : Fin d} :
    permTriple x₁ x₂ x₃ y₁ y₂ y₃ x₃ = y₃ := by
  simp [permTriple]

private lemma comp_vec6 {α β : Type*} (f : α → β) (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    f ∘ ![x₀, x₁, x₂, x₃, x₄, x₅] = ![f x₀, f x₁, f x₂, f x₃, f x₄, f x₅] := by
  funext i; fin_cases i <;> rfl

private lemma orth6_comp {d : ℕ} (π : Equiv.Perm (Fin 6))
    (u₁ u₂ v₁ v₂ : Fin 6 → Fin d)
    (hu : u₁ ∘ π = u₂) (hv : v₁ ∘ π = v₂) :
    orthHaarIntegral d 6 u₁ v₁ = orthHaarIntegral d 6 u₂ v₂ := by
  rw [← orthHaarIntegral_comp_perm π u₁ v₁, hu, hv]

private lemma orth6_map_left {d : ℕ} (σ : Equiv.Perm (Fin d))
    {u₁ u₂ : Fin 6 → Fin d} (v : Fin 6 → Fin d) (hu : σ ∘ u₁ = u₂) :
    orthHaarIntegral d 6 u₁ v = orthHaarIntegral d 6 u₂ v := by
  rw [← hu]
  exact (orthHaarIntegral_perm_left σ u₁ v).symm

private lemma orth6_map_right {d : ℕ} (τ : Equiv.Perm (Fin d))
    (u : Fin 6 → Fin d) {v₁ v₂ : Fin 6 → Fin d} (hv : τ ∘ v₁ = v₂) :
    orthHaarIntegral d 6 u v₁ = orthHaarIntegral d 6 u v₂ := by
  rw [← hv]
  exact (orthHaarIntegral_perm_right τ u v₁).symm

private lemma card_filter_fin4 {d : ℕ} (a b c d₁ x : Fin d) :
    (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = x).card =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) +
      (if c = x then 1 else 0) + (if d₁ = x then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  rfl

private lemma odd_fin4_or_pairing {d : ℕ} (a b c d₁ : Fin d) :
    (∃ x : Fin d, Odd (Finset.univ.filter fun r : Fin 4 ↦ ![a, b, c, d₁] r = x).card) ∨
    (a = b ∧ c = d₁) ∨ (a = c ∧ b = d₁) ∨ (a = d₁ ∧ b = c) := by
  by_cases h1 : a = b ∧ c = d₁
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : a = c ∧ b = d₁
    · exact Or.inr (Or.inr (Or.inl h2))
    · by_cases h3 : a = d₁ ∧ b = c
      · exact Or.inr (Or.inr (Or.inr h3))
      · refine Or.inl ?_
        by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d₁
        · exact (h1 ⟨hab, hac.symm.trans had⟩).elim
        · exact ⟨d₁, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩
        · exact ⟨c, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩
        · have hcd : c ≠ d₁ := fun h ↦ h1 ⟨hab, h⟩
          exact ⟨c, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩
        · exact ⟨b, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩
        · have hbd : b ≠ d₁ := fun h ↦ h2 ⟨hac, h⟩
          exact ⟨b, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩
        · have hbc : b ≠ c := fun h ↦ h3 ⟨had, h⟩
          exact ⟨b, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩
        · exact ⟨a, by rw [card_filter_fin4]; split_ifs <;> simp_all⟩

private lemma odd_fin4_perm {d : ℕ} (π : Equiv.Perm (Fin 4)) (v : Fin 4 → Fin d) (x : Fin d) :
    (Finset.univ.filter fun r : Fin 4 ↦ (v ∘ π) r = x).card =
      (Finset.univ.filter fun r : Fin 4 ↦ v r = x).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv π _ _ fun r ↦ rfl

private lemma odd_fin6_prepend {d : ℕ} (u : Fin d) (v : Fin 4 → Fin d) (x : Fin d)
    (hx : Odd (Finset.univ.filter fun r : Fin 4 ↦ v r = x).card) :
    Odd (Finset.univ.filter fun r : Fin 6 ↦
      Fin.cases u (Fin.cases u v) r = x).card := by
  have hcard : (Finset.univ.filter fun r : Fin 6 ↦ Fin.cases u (Fin.cases u v) r = x).card =
      (if u = x then 2 else 0) + (Finset.univ.filter fun r : Fin 4 ↦ v r = x).card := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    by_cases hu : u = x <;> simp only [hu, ↓reduceIte] <;> (rw [← add_assoc]; rfl)
  rw [hcard]
  split_ifs
  · rcases hx with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  · simpa using hx

private lemma odd_fin6_perm {d : ℕ} (π : Equiv.Perm (Fin 6)) (v : Fin 6 → Fin d) (x : Fin d) :
    (Finset.univ.filter fun r : Fin 6 ↦ (v ∘ π) r = x).card =
      (Finset.univ.filter fun r : Fin 6 ↦ v r = x).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv π _ _ fun r ↦ rfl

private lemma exists_odd_or_pairing6 {d : ℕ} (a b c d₁ e f : Fin d) :
    (∃ x : Fin d, Odd (Finset.univ.filter fun r : Fin 6 ↦ ![a, b, c, d₁, e, f] r = x).card) ∨
    (a = b ∧ c = d₁ ∧ e = f) ∨ (a = c ∧ b = d₁ ∧ e = f) ∨ (a = d₁ ∧ b = c ∧ e = f) ∨
    (a = e ∧ c = d₁ ∧ b = f) ∨ (a = f ∧ c = d₁ ∧ b = e) ∨ (a = b ∧ c = e ∧ d₁ = f) ∨
    (a = b ∧ c = f ∧ d₁ = e) ∨ (a = c ∧ b = e ∧ d₁ = f) ∨ (a = c ∧ b = f ∧ d₁ = e) ∨
    (a = d₁ ∧ c = e ∧ b = f) ∨ (a = d₁ ∧ c = f ∧ b = e) ∨ (a = e ∧ b = c ∧ d₁ = f) ∨
    (a = e ∧ b = d₁ ∧ c = f) ∨ (a = f ∧ b = c ∧ d₁ = e) ∨ (a = f ∧ b = d₁ ∧ c = e) := by
  by_cases hab : a = b
  · subst hab
    rcases odd_fin4_or_pairing c d₁ e f with ⟨x, hx⟩ | h | h | h
    · exact Or.inl ⟨x, odd_fin6_prepend a ![c, d₁, e, f] x hx⟩
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))))
  · by_cases hac : a = c
    · subst hac
      rcases odd_fin4_or_pairing b d₁ e f with ⟨x, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨x, ?_⟩
        have hcomp : ![a, b, a, d₁, e, f] ∘ Equiv.swap 1 2 = ![a, a, b, d₁, e, f] := by
          funext i; fin_cases i <;> rfl
        rw [← odd_fin6_perm (Equiv.swap 1 2), hcomp]
        exact odd_fin6_prepend a ![b, d₁, e, f] x hx
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, h1, h2⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, h1, h2⟩)))))))))
    · by_cases had : a = d₁
      · subst had
        rcases odd_fin4_or_pairing b c e f with ⟨x, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨x, ?_⟩
          have hcomp : ![a, b, c, a, e, f] ∘ Equiv.swap 1 3 = ![a, a, c, b, e, f] := by
            funext i; fin_cases i <;> rfl
          let π4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
          have h4 : ![b, c, e, f] ∘ π4 = ![c, b, e, f] := by funext i; fin_cases i <;> rfl
          rw [← odd_fin4_perm π4, h4] at hx
          rw [← odd_fin6_perm (Equiv.swap 1 3), hcomp]
          exact odd_fin6_prepend a ![c, b, e, f] x hx
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨rfl, h2, h1⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨rfl, h2, h1⟩))))))))))
      · by_cases hae : a = e
        · subst hae
          rcases odd_fin4_or_pairing b c d₁ f with ⟨x, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Or.inl ⟨x, ?_⟩
            have hcomp : ![a, b, c, d₁, a, f] ∘ Equiv.swap 1 4 = ![a, a, c, d₁, b, f] := by
              funext i; fin_cases i <;> rfl
            let π4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
            have h4 : ![b, c, d₁, f] ∘ π4 = ![c, d₁, b, f] := by funext i; fin_cases i <;> rfl
            rw [← odd_fin4_perm π4, h4] at hx
            rw [← odd_fin6_perm (Equiv.swap 1 4), hcomp]
            exact odd_fin6_prepend a ![c, d₁, b, f] x hx
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2, h1⟩))))
        · by_cases haf : a = f
          · subst haf
            rcases odd_fin4_or_pairing b c d₁ e with ⟨x, hx⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine Or.inl ⟨x, ?_⟩
              have hcomp : ![a, b, c, d₁, e, a] ∘ Equiv.swap 1 5 = ![a, a, c, d₁, e, b] := by
                funext i; fin_cases i <;> rfl
              let π4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
              have h4 : ![b, c, d₁, e] ∘ π4 = ![c, d₁, e, b] := by funext i; fin_cases i <;> rfl
              rw [← odd_fin4_perm π4, h4] at hx
              rw [← odd_fin6_perm (Equiv.swap 1 5), hcomp]
              exact odd_fin6_prepend a ![c, d₁, e, b] x hx
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))))))))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))))))))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2, h1⟩)))))
          · refine Or.inl ⟨a, ?_⟩
            have hcard :
                (Finset.univ.filter fun r : Fin 6 ↦ ![a, b, c, d₁, e, f] r = a).card = 1 :=
              Finset.card_eq_one.mpr ⟨0, Finset.ext fun r ↦ by
                fin_cases r <;>
                  simp [Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hae, Ne.symm haf]⟩
            rw [hcard]
            exact odd_one

private lemma pair6_eq_zero_of_odd {d : ℕ} (π : Equiv.Perm (Fin 6))
    {a b c d₁ e f x₁ y₁ x₂ y₂ x₃ y₃ : Fin d}
    (hπ : ![a, b, c, d₁, e, f] ∘ π = ![x₁, y₁, x₂, y₂, x₃, y₃])
    {w : Fin d}
    (hw : Odd (Finset.univ.filter fun r : Fin 6 ↦ ![a, b, c, d₁, e, f] r = w).card) :
    pair6 x₁ y₁ x₂ y₂ x₃ y₃ = 0 := by
  by_cases h : x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃
  · exfalso
    rcases h with ⟨rfl, rfl, rfl⟩
    rw [← odd_fin6_perm π, hπ] at hw
    have hcard : (Finset.univ.filter fun r : Fin 6 ↦ ![x₁, x₁, x₂, x₂, x₃, x₃] r = w).card =
        (if x₁ = w then 2 else 0) + (if x₂ = w then 2 else 0) +
        (if x₃ = w then 2 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_six]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      by_cases h1 : x₁ = w <;> by_cases h2 : x₂ = w <;> by_cases h3 : x₃ = w <;>
        simp [h1, h2, h3]
    rw [hcard] at hw
    rcases hw with ⟨k, hk⟩
    split_ifs at hk <;> omega
  · rcases eq_or_ne x₁ y₁ with rfl | h1 <;> rcases eq_or_ne x₂ y₂ with rfl | h2 <;>
      rcases eq_or_ne x₃ y₃ with rfl | h3
    · exact (h ⟨rfl, rfl, rfl⟩).elim
    all_goals simp [pair6, kroneckerDelta_apply, *]

private lemma pairWeight6_eq_zero_of_odd {d : ℕ} (w0 w1 w2 : ℝ) (a b c d₁ e f : Fin d)
    {w : Fin d}
    (hw : Odd (Finset.univ.filter fun r : Fin 6 ↦ ![a, b, c, d₁, e, f] r = w).card) :
    pairWeight6 w0 w1 w2 a b c d₁ e f = 0 := by
  have h0 : pair6 a b c d₁ e f = 0 := pair6_eq_zero_of_odd (Equiv.refl _) rfl hw
  have h1 : pair6 a c b d₁ e f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 2) (by funext i; fin_cases i <;> rfl) hw
  have h2 : pair6 a d₁ b c e f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 3 * Equiv.swap 2 3) (by funext i; fin_cases i <;> rfl) hw
  have h3 : pair6 a e c d₁ b f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 4) (by funext i; fin_cases i <;> rfl) hw
  have h4 : pair6 a f c d₁ b e = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 5 * Equiv.swap 4 5) (by funext i; fin_cases i <;> rfl) hw
  have h5 : pair6 a b c e d₁ f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 3 4) (by funext i; fin_cases i <;> rfl) hw
  have h6 : pair6 a b c f d₁ e = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 3 5 * Equiv.swap 4 5) (by funext i; fin_cases i <;> rfl) hw
  have h7 : pair6 a c b e d₁ f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 2 * Equiv.swap 3 4) (by funext i; fin_cases i <;> rfl) hw
  have h8 : pair6 a c b f d₁ e = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 2 * Equiv.swap 3 5 * Equiv.swap 4 5)
      (by funext i; fin_cases i <;> rfl) hw
  have h9 : pair6 a d₁ c e b f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 3 * Equiv.swap 3 4)
      (by funext i; fin_cases i <;> rfl) hw
  have h10 : pair6 a d₁ c f b e = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 3 * Equiv.swap 4 5 * Equiv.swap 3 4)
      (by funext i; fin_cases i <;> rfl) hw
  have h11 : pair6 a e b c d₁ f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4)
      (by funext i; fin_cases i <;> rfl) hw
  have h12 : pair6 a e b d₁ c f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 4 * Equiv.swap 2 4) (by funext i; fin_cases i <;> rfl) hw
  have h13 : pair6 a f b c d₁ e = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 5 * Equiv.swap 2 5 * Equiv.swap 3 5 * Equiv.swap 4 5)
      (by funext i; fin_cases i <;> rfl) hw
  have h14 : pair6 a f b d₁ c e = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 5 * Equiv.swap 2 5 * Equiv.swap 4 5)
      (by funext i; fin_cases i <;> rfl) hw
  dsimp only [pairWeight6, groupB6, groupC6]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  ring

private lemma orth6_eq_weight_of_shapes {d : ℕ}
    (W : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℝ)
    (u : Fin 6 → Fin d)
    (hu01 : u ∘ Equiv.swap (0 : Fin 6) 1 = u)
    (hu23 : u ∘ Equiv.swap (2 : Fin 6) 3 = u)
    (hu45 : u ∘ Equiv.swap (4 : Fin 6) 5 = u)
    (hu01_23 : ∀ v : Fin 6 → Fin d,
      orthHaarIntegral d 6
        (v ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6)))) u =
        orthHaarIntegral d 6 v u)
    (hodd : ∀ (a b c d₁ e f w : Fin d),
      Odd (Finset.univ.filter fun r : Fin 6 ↦ ![a, b, c, d₁, e, f] r = w).card →
      W a b c d₁ e f = 0)
    (hswap01 : ∀ a b c d₁ e f, W b a c d₁ e f = W a b c d₁ e f)
    (hswap23 : ∀ a b c d₁ e f, W a b d₁ c e f = W a b c d₁ e f)
    (hswap45 : ∀ a b c d₁ e f, W a b c d₁ f e = W a b c d₁ e f)
    (hswap01_23 : ∀ a b c d₁ e f, W c d₁ a b e f = W a b c d₁ e f)
    (hshape0 : ∀ x y z : Fin d,
      orthHaarIntegral d 6 ![x, x, y, y, z, z] u = W x x y y z z)
    (hshape1 : ∀ x y z : Fin d,
      orthHaarIntegral d 6 ![x, y, x, y, z, z] u = W x y x y z z)
    (hshape2 : ∀ x y z : Fin d,
      orthHaarIntegral d 6 ![x, y, z, z, x, y] u = W x y z z x y)
    (hshape3 : ∀ x y z : Fin d,
      orthHaarIntegral d 6 ![x, y, z, x, y, z] u = W x y z x y z)
    (a b c d₁ e f : Fin d) :
    orthHaarIntegral d 6 ![a, b, c, d₁, e, f] u = W a b c d₁ e f := by
  rcases exists_odd_or_pairing6 a b c d₁ e f with
    ⟨w, hw⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inl ⟨w, hw⟩), hodd a b c d₁ e f w hw]
  · exact hshape0 a c e
  · exact hshape1 a b e
  · rw [orth6_comp (Equiv.swap 2 3) ![a, b, b, a, e, e] ![a, b, a, b, e, e] u u
      (by funext i; fin_cases i <;> rfl) hu23]
    rw [hshape1 a b e, hswap23]
  · exact hshape2 a b c
  · rw [orth6_comp (Equiv.swap 4 5) ![a, b, c, c, b, a] ![a, b, c, c, a, b] u u
      (by funext i; fin_cases i <;> rfl) hu45]
    rw [hshape2 a b c, hswap45]
  · have hcomp : ![a, a, c, d₁, c, d₁] ∘
        ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6))) =
        ![c, d₁, a, a, c, d₁] := by funext i; fin_cases i <;> rfl
    rw [← hu01_23 ![a, a, c, d₁, c, d₁], hcomp, hshape2 c d₁ a, hswap01_23]
  · rw [orth6_comp (Equiv.swap 4 5) ![a, a, c, d₁, d₁, c] ![a, a, c, d₁, c, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu45]
    have hcomp : ![a, a, c, d₁, c, d₁] ∘
        ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6))) =
        ![c, d₁, a, a, c, d₁] := by funext i; fin_cases i <;> rfl
    rw [← hu01_23 ![a, a, c, d₁, c, d₁], hcomp, hshape2 c d₁ a,
      hswap45 a a c d₁ c d₁, hswap01_23]
  · rw [orth6_comp (Equiv.swap 2 3) ![a, b, a, d₁, b, d₁] ![a, b, d₁, a, b, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu23]
    rw [hshape3 a b d₁, hswap23]
  · rw [orth6_comp (Equiv.swap 2 3) ![a, b, a, d₁, d₁, b] ![a, b, d₁, a, d₁, b] u u
      (by funext i; fin_cases i <;> rfl) hu23]
    rw [orth6_comp (Equiv.swap 4 5) ![a, b, d₁, a, d₁, b] ![a, b, d₁, a, b, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu45]
    rw [hshape3 a b d₁, hswap23, hswap45]
  · rw [orth6_comp (Equiv.swap 4 5) ![a, b, c, a, c, b] ![a, b, c, a, b, c] u u
      (by funext i; fin_cases i <;> rfl) hu45]
    rw [hshape3 a b c, hswap45]
  · exact hshape3 a b c
  · rw [orth6_comp (Equiv.swap 2 3) ![a, b, b, d₁, a, d₁] ![a, b, d₁, b, a, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu23]
    rw [orth6_comp (Equiv.swap 0 1) ![a, b, d₁, b, a, d₁] ![b, a, d₁, b, a, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu01]
    rw [hshape3 b a d₁, hswap01, hswap23]
  · rw [orth6_comp (Equiv.swap 0 1) ![a, b, c, b, a, c] ![b, a, c, b, a, c] u u
      (by funext i; fin_cases i <;> rfl) hu01]
    rw [hshape3 b a c, hswap01]
  · rw [orth6_comp (Equiv.swap 4 5) ![a, b, b, d₁, d₁, a] ![a, b, b, d₁, a, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu45]
    rw [orth6_comp (Equiv.swap 2 3) ![a, b, b, d₁, a, d₁] ![a, b, d₁, b, a, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu23]
    rw [orth6_comp (Equiv.swap 0 1) ![a, b, d₁, b, a, d₁] ![b, a, d₁, b, a, d₁] u u
      (by funext i; fin_cases i <;> rfl) hu01]
    rw [hshape3 b a d₁, hswap01, hswap23, hswap45]
  · rw [orth6_comp (Equiv.swap 4 5) ![a, b, c, b, c, a] ![a, b, c, b, a, c] u u
      (by funext i; fin_cases i <;> rfl) hu45]
    rw [orth6_comp (Equiv.swap 0 1) ![a, b, c, b, a, c] ![b, a, c, b, a, c] u u
      (by funext i; fin_cases i <;> rfl) hu01]
    rw [hshape3 b a c, hswap01, hswap45]

private lemma pairWeight6_all_eq {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ) (x : α) :
    pairWeight6 w0 w1 w2 x x x x x x = w0 + 6 * w1 + 8 * w2 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self]
  ring

private lemma pairWeight6_four_two_of_ne {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    {x z : α} (hxz : x ≠ z) :
    pairWeight6 w0 w1 w2 x x x x z z = w0 + 2 * w1 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxz]
  ring

private lemma pairWeight6_alt_four_two_of_ne {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6 w0 w1 w2 x y x y x x = w1 + 2 * w2 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6_alt_four_two_shape3_of_ne {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    {x z : α} (hxz : x ≠ z) :
    pairWeight6 w0 w1 w2 x x z x x z = w1 + 2 * w2 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne_symm hxz]
  ring

private lemma pairWeight6_shape0_of_ne {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6 w0 w1 w2 x x y y z z = w0 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne hxz,
    kroneckerDelta_of_ne hyz]
  ring

private lemma pairWeight6_shape1_of_ne {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6 w0 w1 w2 x y x y z z = w1 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy,
    kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne hyz]
  ring

private lemma pairWeight6_shape3_of_ne {α : Type*} [DecidableEq α] (w0 w1 w2 : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6 w0 w1 w2 x y z x y z = w2 := by
  dsimp only [pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy,
    kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne_symm hxz,
    kroneckerDelta_of_ne hyz, kroneckerDelta_of_ne_symm hyz]
  ring

/-- Six-index pairing weight for the `(4, 2)` upper-index case `α = γ ≠ ε`, where the three
pairings preserving the `(e, f)` block carry weight `wS` and the remaining twelve carry `wT`. -/
def pairWeight6Two {α : Type*} [DecidableEq α] (wS wT : ℝ) (a b c d₁ e f : α) : ℝ :=
  pairWeight6 wS wT wT a b c d₁ e f +
    (wS - wT) * (pair6 a c b d₁ e f + pair6 a d₁ b c e f)

/-- Definitional unfolding for `pairWeight6Two`. -/
theorem pairWeight6Two_def {α : Type*} [DecidableEq α] (wS wT : ℝ) (a b c d₁ e f : α) :
    pairWeight6Two wS wT a b c d₁ e f =
      pairWeight6 wS wT wT a b c d₁ e f +
        (wS - wT) * (pair6 a c b d₁ e f + pair6 a d₁ b c e f) :=
  rfl

private lemma pairWeight6Two_swap01 {α : Type*} [DecidableEq α] (wS wT : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6Two wS wT b a c d₁ e f = pairWeight6Two wS wT a b c d₁ e f := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_comm]
  ring

private lemma pairWeight6Two_swap23 {α : Type*} [DecidableEq α] (wS wT : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6Two wS wT a b d₁ c e f = pairWeight6Two wS wT a b c d₁ e f := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_comm]
  ring

private lemma pairWeight6Two_swap45 {α : Type*} [DecidableEq α] (wS wT : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6Two wS wT a b c d₁ f e = pairWeight6Two wS wT a b c d₁ e f := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_comm]
  ring

private lemma pairWeight6Two_swap01_23 {α : Type*} [DecidableEq α] (wS wT : ℝ)
    (a b c d₁ e f : α) :
    pairWeight6Two wS wT c d₁ a b e f = pairWeight6Two wS wT a b c d₁ e f := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_comm]
  ring

private lemma pairWeight6Two_eq_zero_of_odd {d : ℕ} (wS wT : ℝ) (a b c d₁ e f : Fin d)
    {w : Fin d}
    (hw : Odd (Finset.univ.filter fun r : Fin 6 ↦ ![a, b, c, d₁, e, f] r = w).card) :
    pairWeight6Two wS wT a b c d₁ e f = 0 := by
  have h1 : pair6 a c b d₁ e f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 2) (by funext i; fin_cases i <;> rfl) hw
  have h2 : pair6 a d₁ b c e f = 0 :=
    pair6_eq_zero_of_odd (Equiv.swap 1 3 * Equiv.swap 2 3)
      (by funext i; fin_cases i <;> rfl) hw
  rw [pairWeight6Two_def, pairWeight6_eq_zero_of_odd wS wT wT a b c d₁ e f hw, h1, h2]
  ring

private lemma pairWeight6Two_all_eq {α : Type*} [DecidableEq α] (wS wT : ℝ) (x : α) :
    pairWeight6Two wS wT x x x x x x = 3 * wS + 12 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self]
  ring

private lemma pairWeight6Two_four_two_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x z : α} (hxz : x ≠ z) :
    pairWeight6Two wS wT x x x x z z = 3 * wS := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxz]
  ring

private lemma pairWeight6Two_q_shape_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x x y y x x = wS + 2 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_q_alt_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x y x y x x = wS + 2 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_q_right_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x x y y y y = wS + 2 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy]
  ring

private lemma pairWeight6Two_q_alt_right_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x y x y y y = wS + 2 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_r_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x x x y x y = 3 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_r_shape2_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x y x x x y = 3 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_r_shape2_alt_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x y y y x y = 3 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_r_shape3_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x z : α} (hxz : x ≠ z) :
    pairWeight6Two wS wT x x z x x z = 3 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne_symm hxz]
  ring

private lemma pairWeight6Two_r_shape3_alt_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x y x x y x = 3 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_q_shape3_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y : α} (hxy : x ≠ y) :
    pairWeight6Two wS wT x y y x y y = wS + 2 * wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy]
  ring

private lemma pairWeight6Two_shape0_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6Two wS wT x x y y z z = wS := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne hxz,
    kroneckerDelta_of_ne hyz]
  ring

private lemma pairWeight6Two_shape1_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6Two wS wT x y x y z z = wS := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy,
    kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne hyz]
  ring

private lemma pairWeight6Two_shape2_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6Two wS wT x y z z x y = wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy,
    kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne_symm hxz,
    kroneckerDelta_of_ne hyz, kroneckerDelta_of_ne_symm hyz]
  ring

private lemma pairWeight6Two_shape3_of_ne {α : Type*} [DecidableEq α] (wS wT : ℝ)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairWeight6Two wS wT x y z x y z = wT := by
  dsimp only [pairWeight6Two, pairWeight6, groupB6, groupC6, pair6]
  simp only [kroneckerDelta_self, kroneckerDelta_of_ne hxy, kroneckerDelta_of_ne_symm hxy,
    kroneckerDelta_of_ne hxz, kroneckerDelta_of_ne_symm hxz,
    kroneckerDelta_of_ne hyz, kroneckerDelta_of_ne_symm hyz]
  ring

private lemma orth6_same_shape0 {n : ℕ} (hn : 4 ≤ n) (x y z α : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, x, y, y, z, z] ![α, α, α, α, α, α] =
      pairWeight6
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n)
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n)
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n) x x y y z z := by
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orthHaarIntegral_six_L hn x α, pairWeight6_all_eq]
      ring
    · rw [orthHaarIntegral_six_M hn hxz, pairWeight6_four_two_of_ne _ _ _ hxz]
      ring
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_comp (Equiv.swap 2 4 * Equiv.swap 3 5) ![x, x, y, y, x, x] ![x, x, x, x, y, y]
        ![α, α, α, α, α, α] ![α, α, α, α, α, α]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orthHaarIntegral_six_M hn hxy, ← pairWeight6_swap23_45,
        pairWeight6_four_two_of_ne _ _ _ hxy]
      ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp (Equiv.swap 0 4 * Equiv.swap 1 5) ![x, x, y, y, y, y] ![y, y, y, y, x, x]
          ![α, α, α, α, α, α] ![α, α, α, α, α, α]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_M hn hxy.symm, ← pairWeight6_swap01_23, ← pairWeight6_swap23_45,
          pairWeight6_four_two_of_ne _ _ _ hxy.symm]
        ring
      · rw [orthHaarIntegral_six_N hn hxy hxz hyz, pairWeight6_shape0_of_ne _ _ _ hxy hxz hyz]

/-- Unrestricted sixth-order orthogonal monomial integral with six identical upper indices:
$\mathcal{I}_{abcdef}^{\alpha\alpha\alpha\alpha\alpha\alpha} =
N (\delta_{ab}\delta_{cd}\delta_{ef} + \text{other } 14\text{ matchings})$. -/
theorem orthHaarIntegral_six_same_upper {n : ℕ} (hn : 4 ≤ n)
    (a b c d₁ e f α : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![a, b, c, d₁, e, f] ![α, α, α, α, α, α] =
      pairWeight6
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n)
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n)
        (((n : ℝ) - 2) / ((n : ℝ) + 3) * kappa2 n) a b c d₁ e f := by
  refine orth6_eq_weight_of_shapes _ ![α, α, α, α, α, α]
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (fun v ↦ orth6_comp ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6)))
      (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6))) v
      ![α, α, α, α, α, α] ![α, α, α, α, α, α]
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl))
    (fun a b c d₁ e f w hw ↦ pairWeight6_eq_zero_of_odd _ _ _ a b c d₁ e f hw)
    (pairWeight6_swap01 _ _ _) (pairWeight6_swap23 _ _ _)
    (pairWeight6_swap45 _ _ _) (pairWeight6_swap01_23 _ _ _)
    (fun x y z ↦ orth6_same_shape0 hn x y z α)
    (fun x y z ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_) a b c d₁ e f
  · rw [orth6_comp (Equiv.swap 1 2) ![x, y, x, y, z, z] ![x, x, y, y, z, z]
      ![α, α, α, α, α, α] ![α, α, α, α, α, α]
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
    rw [orth6_same_shape0 hn x y z α, pairWeight6_const_shape1]
  · rw [orth6_comp ((Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)))
      ![x, y, z, z, x, y] ![x, x, y, y, z, z] ![α, α, α, α, α, α] ![α, α, α, α, α, α]
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
    rw [orth6_same_shape0 hn x y z α, pairWeight6_const_shape2]
  · rw [orth6_comp ((Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4 : Equiv.Perm (Fin 6)))
      ![x, y, z, x, y, z] ![x, x, y, y, z, z] ![α, α, α, α, α, α] ![α, α, α, α, α, α]
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
    rw [orth6_same_shape0 hn x y z α, pairWeight6_const_shape3]

private lemma orth6_all_same_two_upper {n : ℕ} (hn : 4 ≤ n) {α ε : Fin (n - 1)} (hαε : α ≠ ε)
    (x : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, x, x, x, x, x] ![α, α, α, α, ε, ε] =
      (3 * ((n : ℝ) - 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨y, hxy⟩ := secondDistinct_exists hn x
  rw [orthHaarIntegral_symm]
  have hσ : permPair α ε x y ∘ ![α, α, α, α, ε, ε] = ![x, x, x, x, y, y] := by
    rw [comp_vec6, permPair_left hαε hxy, permPair_right]
  have hτ : Equiv.swap x α ∘ ![x, x, x, x, x, x] = ![α, α, α, α, α, α] := by
    rw [comp_vec6]; simp
  rw [orth6_map_left (permPair α ε x y) _ hσ, orth6_map_right (Equiv.swap x α) _ hτ]
  exact orthHaarIntegral_six_M hn hxy

private lemma orth6_two_shape0 {n : ℕ} (hn : 4 ≤ n) {α ε : Fin (n - 1)} (hαε : α ≠ ε)
    (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, x, y, y, z, z] ![α, α, α, α, ε, ε] =
      pairWeight6Two
        (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n)
        ((-1 / ((n : ℝ) + 3)) * kappa2 n) x x y y z z := by
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_two_upper hn hαε x, pairWeight6Two_all_eq]
      ring
    · obtain ⟨w, hxw, hzw⟩ := thirdDistinct_exists hn x z
      rw [orthHaarIntegral_six_P hn hxz hxw hzw hαε, pairWeight6Two_four_two_of_ne _ _ hxz]
      ring
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orthHaarIntegral_six_Q hn hxy hαε, pairWeight6Two_q_shape_of_ne _ _ hxy]
      ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp (Equiv.swap 0 2 * Equiv.swap 1 3) ![x, x, y, y, y, y] ![y, y, x, x, y, y]
          ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_Q hn hxy.symm hαε, pairWeight6Two_q_right_of_ne _ _ hxy]
        ring
      · rw [orthHaarIntegral_six_S hn hxy hxz hyz hαε,
          pairWeight6Two_shape0_of_ne _ _ hxy hxz hyz]

private lemma orth6_two_shape1 {n : ℕ} (hn : 4 ≤ n) {α ε : Fin (n - 1)} (hαε : α ≠ ε)
    (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, y, x, y, z, z] ![α, α, α, α, ε, ε] =
      pairWeight6Two
        (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n)
        ((-1 / ((n : ℝ) + 3)) * kappa2 n) x y x y z z := by
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_two_upper hn hαε x, pairWeight6Two_all_eq]
      ring
    · obtain ⟨w, hxw, hzw⟩ := thirdDistinct_exists hn x z
      rw [orthHaarIntegral_six_P hn hxz hxw hzw hαε, pairWeight6Two_four_two_of_ne _ _ hxz]
      ring
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_comp (Equiv.swap 1 2) ![x, y, x, y, x, x] ![x, x, y, y, x, x]
        ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orthHaarIntegral_six_Q hn hxy hαε, pairWeight6Two_q_alt_of_ne _ _ hxy]
      ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp (Equiv.swap 0 3) ![x, y, x, y, y, y] ![y, y, x, x, y, y]
          ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_Q hn hxy.symm hαε, pairWeight6Two_q_alt_right_of_ne _ _ hxy]
        ring
      · rw [orth6_comp (Equiv.swap 1 2) ![x, y, x, y, z, z] ![x, x, y, y, z, z]
          ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_S hn hxy hxz hyz hαε,
          pairWeight6Two_shape1_of_ne _ _ hxy hxz hyz]

private lemma orth6_two_shape2 {n : ℕ} (hn : 4 ≤ n) {α ε : Fin (n - 1)} (hαε : α ≠ ε)
    (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, y, z, z, x, y] ![α, α, α, α, ε, ε] =
      pairWeight6Two
        (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n)
        ((-1 / ((n : ℝ) + 3)) * kappa2 n) x y z z x y := by
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_two_upper hn hαε x, pairWeight6Two_all_eq]
      ring
    · rw [orthHaarIntegral_six_Q hn hxz hαε, pairWeight6Two_q_shape_of_ne _ _ hxz]
      ring
  · rcases eq_or_ne x z with rfl | hxz
    · obtain ⟨w, hxw, hyw⟩ := thirdDistinct_exists hn x y
      rw [orth6_comp (Equiv.swap 1 3) ![x, y, x, x, x, y] ![x, x, x, y, x, y]
        ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orthHaarIntegral_six_R hn hxy hxw hyw hαε, pairWeight6Two_r_shape2_of_ne _ _ hxy]
      ring
    · rcases eq_or_ne y z with rfl | hyz
      · obtain ⟨w, hxw, hyw⟩ := thirdDistinct_exists hn x y
        rw [orth6_comp ((Equiv.swap 0 3 * Equiv.swap 4 5 : Equiv.Perm (Fin 6)))
          ![x, y, y, y, x, y] ![y, y, y, x, y, x] ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_R hn hxy.symm hyw hxw hαε,
          pairWeight6Two_r_shape2_alt_of_ne _ _ hxy]
        ring
      · rw [orthHaarIntegral_six_T hn hxy hxz hyz hαε,
          pairWeight6Two_shape2_of_ne _ _ hxy hxz hyz]

private lemma orth6_two_shape3 {n : ℕ} (hn : 4 ≤ n) {α ε : Fin (n - 1)} (hαε : α ≠ ε)
    (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, y, z, x, y, z] ![α, α, α, α, ε, ε] =
      pairWeight6Two
        (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n)
        ((-1 / ((n : ℝ) + 3)) * kappa2 n) x y z x y z := by
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_two_upper hn hαε x, pairWeight6Two_all_eq]
      ring
    · obtain ⟨w, hxw, hzw⟩ := thirdDistinct_exists hn x z
      rw [orth6_comp (Equiv.swap 2 3) ![x, x, z, x, x, z] ![x, x, x, z, x, z]
        ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orthHaarIntegral_six_R hn hxz hxw hzw hαε, pairWeight6Two_r_shape3_of_ne _ _ hxz]
      ring
  · rcases eq_or_ne x z with rfl | hxz
    · obtain ⟨w, hxw, hyw⟩ := thirdDistinct_exists hn x y
      rw [orth6_comp ((Equiv.swap 1 3 * Equiv.swap 4 5 : Equiv.Perm (Fin 6)))
        ![x, y, x, x, y, x] ![x, x, x, y, x, y] ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orthHaarIntegral_six_R hn hxy hxw hyw hαε, pairWeight6Two_r_shape3_alt_of_ne _ _ hxy]
      ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp (Equiv.swap 0 2) ![x, y, y, x, y, y] ![y, y, x, x, y, y]
          ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_Q hn hxy.symm hαε, pairWeight6Two_q_shape3_of_ne _ _ hxy]
        ring
      · rw [orth6_comp ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 6)))
          ![x, y, z, x, y, z] ![y, z, x, x, y, z] ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_T hn hyz hxy.symm hxz.symm hαε,
          pairWeight6Two_shape3_of_ne _ _ hxy hxz hyz]

/-- Unrestricted sixth-order orthogonal monomial integral with four `α` and two `ε` upper
indices (`α ≠ ε`). -/
theorem orthHaarIntegral_six_two_upper_of_ne {n : ℕ} (hn : 4 ≤ n)
    (a b c d₁ e f : Fin (n - 1)) {α ε : Fin (n - 1)} (hαε : α ≠ ε) :
    orthHaarIntegral (n - 1) 6 ![a, b, c, d₁, e, f] ![α, α, α, α, ε, ε] =
      pairWeight6Two
        (((n : ℝ) + 2) / ((n : ℝ) + 3) * kappa2 n)
        ((-1 / ((n : ℝ) + 3)) * kappa2 n) a b c d₁ e f :=
  orth6_eq_weight_of_shapes _ ![α, α, α, α, ε, ε]
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (fun v ↦ orth6_comp ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6)))
      (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6))) v
      ![α, α, α, α, ε, ε] ![α, α, α, α, ε, ε]
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl))
    (fun a b c d₁ e f w hw ↦ pairWeight6Two_eq_zero_of_odd _ _ a b c d₁ e f hw)
    (pairWeight6Two_swap01 _ _) (pairWeight6Two_swap23 _ _)
    (pairWeight6Two_swap45 _ _) (pairWeight6Two_swap01_23 _ _)
    (orth6_two_shape0 hn hαε)
    (orth6_two_shape1 hn hαε)
    (orth6_two_shape2 hn hαε)
    (orth6_two_shape3 hn hαε) a b c d₁ e f

private lemma orth6_all_same_dist_upper {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) (x : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, x, x, x, x, x] ![α, α, γ, γ, ε, ε] =
      (((n : ℝ) - 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨y, hxy⟩ := secondDistinct_exists hn x
  obtain ⟨z, hxz, hyz⟩ := thirdDistinct_exists hn x y
  rw [orthHaarIntegral_symm]
  have hσ : permTriple α γ ε x y z ∘ ![α, α, γ, γ, ε, ε] = ![x, x, y, y, z, z] := by
    rw [comp_vec6, permTriple_one hαγ hαε hxy hxz, permTriple_two hγε hyz, permTriple_three]
  have hτ : Equiv.swap x α ∘ ![x, x, x, x, x, x] = ![α, α, α, α, α, α] := by
    rw [comp_vec6]; simp
  rw [orth6_map_left (permTriple α γ ε x y z) _ hσ, orth6_map_right (Equiv.swap x α) _ hτ]
  exact orthHaarIntegral_six_N hn hxy hxz hyz

private lemma orth6_pair4_dist_upper {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) {x z : Fin (n - 1)} (hxz : x ≠ z) :
    orthHaarIntegral (n - 1) 6 ![x, x, x, x, z, z] ![α, α, γ, γ, ε, ε] =
      (((n : ℝ) + 2) / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨y, hxy, hzy⟩ := thirdDistinct_exists hn x z
  rw [orthHaarIntegral_symm]
  have hσ : permTriple α γ ε x z y ∘ ![α, α, γ, γ, ε, ε] = ![x, x, z, z, y, y] := by
    rw [comp_vec6, permTriple_one hαγ hαε hxz hxy, permTriple_two hγε hzy, permTriple_three]
  have hτ : permPair x z α γ ∘ ![x, x, x, x, z, z] = ![α, α, α, α, γ, γ] := by
    rw [comp_vec6, permPair_left hxz hαγ, permPair_right]
  rw [orth6_map_left (permTriple α γ ε x z y) _ hσ, orth6_map_right (permPair x z α γ) _ hτ]
  exact orthHaarIntegral_six_S hn hxz hxy hzy hαγ

private lemma orth6_alt4_dist_upper {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) {x y : Fin (n - 1)} (hxy : x ≠ y) :
    orthHaarIntegral (n - 1) 6 ![x, y, x, y, x, x] ![α, α, γ, γ, ε, ε] =
      (-1 / ((n : ℝ) + 3)) * kappa2 n := by
  obtain ⟨z, hxz, hyz⟩ := thirdDistinct_exists hn x y
  rw [orthHaarIntegral_symm]
  have hσ : permTriple α γ ε z y x ∘ ![α, α, γ, γ, ε, ε] = ![z, z, y, y, x, x] := by
    rw [comp_vec6, permTriple_one hαγ hαε hyz.symm hxz.symm, permTriple_two hγε hxy.symm,
      permTriple_three]
  have hτ : permPair x y α γ ∘ ![x, y, x, y, x, x] = ![α, γ, α, γ, α, α] := by
    rw [comp_vec6, permPair_left hxy hαγ, permPair_right]
  rw [orth6_map_left (permTriple α γ ε z y x) _ hσ, orth6_map_right (permPair x y α γ) _ hτ]
  rw [orth6_comp ((Equiv.swap 1 4 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)))
    ![z, z, y, y, x, x] ![z, x, y, x, z, y] ![α, γ, α, γ, α, α] ![α, α, α, α, γ, γ]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  rw [orth6_comp (Equiv.swap 0 1) ![z, x, y, x, z, y] ![x, z, y, x, z, y]
    ![α, α, α, α, γ, γ] ![α, α, α, α, γ, γ]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  have hσ' : permPair z y y z ∘ ![x, z, y, x, z, y] = ![x, y, z, x, y, z] := by
    rw [comp_vec6, permPair_swap_of_ne hxz hxy,
      permPair_left hyz.symm hyz, permPair_right]
  rw [orth6_map_left (permPair z y y z) _ hσ']
  rw [orth6_comp ((Equiv.swap 0 2 * Equiv.swap 4 5 : Equiv.Perm (Fin 6)))
    ![x, y, z, x, y, z] ![z, y, x, x, z, y] ![α, α, α, α, γ, γ] ![α, α, α, α, γ, γ]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  exact orthHaarIntegral_six_T hn hyz.symm hxz.symm hxy.symm hαγ

private lemma orth6_dist_shape0 {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, x, y, y, z, z] ![α, α, γ, γ, ε, ε] =
      pairWeight6
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) x x y y z z := by
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_dist_upper hn hαγ hαε hγε x, pairWeight6_all_eq]
      field_simp; ring
    · rw [orth6_pair4_dist_upper hn hαγ hαε hγε hxz, pairWeight6_four_two_of_ne _ _ _ hxz]
      field_simp; ring
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_comp ((Equiv.swap 2 4 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)))
        ![x, x, y, y, x, x] ![x, x, x, x, y, y] ![α, α, γ, γ, ε, ε] ![α, α, ε, ε, γ, γ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      have hτ : permPair γ ε ε γ ∘ ![α, α, ε, ε, γ, γ] = ![α, α, γ, γ, ε, ε] := by
        rw [comp_vec6, permPair_swap_of_ne hαγ hαε, permPair_left hγε hγε.symm, permPair_right]
      rw [orth6_map_right (permPair γ ε ε γ) _ hτ, orth6_pair4_dist_upper hn hαγ hαε hγε hxy,
        ← pairWeight6_swap23_45, pairWeight6_four_two_of_ne _ _ _ hxy]
      field_simp; ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp ((Equiv.swap 0 4 * Equiv.swap 1 5 : Equiv.Perm (Fin 6)))
          ![x, x, y, y, y, y] ![y, y, y, y, x, x] ![α, α, γ, γ, ε, ε] ![ε, ε, γ, γ, α, α]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        have hτ : permPair ε α α ε ∘ ![ε, ε, γ, γ, α, α] = ![α, α, γ, γ, ε, ε] := by
          rw [comp_vec6, permPair_left hαε.symm hαε,
            permPair_swap_of_ne hγε hαγ.symm, permPair_right]
        rw [orth6_map_right (permPair ε α α ε) _ hτ,
          orth6_pair4_dist_upper hn hαγ hαε hγε hxy.symm,
          ← pairWeight6_swap01_23, ← pairWeight6_swap23_45,
          pairWeight6_four_two_of_ne _ _ _ hxy.symm]
        field_simp; ring
      · rw [orthHaarIntegral_six_U hn hxy hxz hyz hαγ hαε hγε,
          pairWeight6_shape0_of_ne _ _ _ hxy hxz hyz]

private lemma orth6_dist_shape1 {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, y, x, y, z, z] ![α, α, γ, γ, ε, ε] =
      pairWeight6
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) x y x y z z := by
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_dist_upper hn hαγ hαε hγε x, pairWeight6_all_eq]
      field_simp; ring
    · rw [orth6_pair4_dist_upper hn hαγ hαε hγε hxz, pairWeight6_four_two_of_ne _ _ _ hxz]
      field_simp; ring
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_alt4_dist_upper hn hαγ hαε hγε hxy, pairWeight6_alt_four_two_of_ne _ _ _ hxy]
      field_simp; ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 6)))
          ![x, y, x, y, y, y] ![y, x, y, x, y, y] ![α, α, γ, γ, ε, ε] ![α, α, γ, γ, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orth6_alt4_dist_upper hn hαγ hαε hγε hxy.symm, ← pairWeight6_swap01,
          ← pairWeight6_swap23, pairWeight6_alt_four_two_of_ne _ _ _ hxy.symm]
        field_simp; ring
      · rw [orthHaarIntegral_six_V hn hxy hxz hyz hαγ hαε hγε,
          pairWeight6_shape1_of_ne _ _ _ hxy hxz hyz]

private lemma orth6_dist_shape2 {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, y, z, z, x, y] ![α, α, γ, γ, ε, ε] =
      pairWeight6
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) x y z z x y := by
  rw [orth6_comp ((Equiv.swap 2 4 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)))
    ![x, y, z, z, x, y] ![x, y, x, y, z, z] ![α, α, γ, γ, ε, ε] ![α, α, ε, ε, γ, γ]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  have hτ : permPair γ ε ε γ ∘ ![α, α, ε, ε, γ, γ] = ![α, α, γ, γ, ε, ε] := by
    rw [comp_vec6, permPair_swap_of_ne hαγ hαε, permPair_left hγε hγε.symm, permPair_right]
  rw [orth6_map_right (permPair γ ε ε γ) _ hτ, orth6_dist_shape1 hn hαγ hαε hγε x y z,
    pairWeight6_swap23_45]

private lemma orth6_dist_shape3 {n : ℕ} (hn : 4 ≤ n) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) (x y z : Fin (n - 1)) :
    orthHaarIntegral (n - 1) 6 ![x, y, z, x, y, z] ![α, α, γ, γ, ε, ε] =
      pairWeight6
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) x y z x y z := by
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_all_same_dist_upper hn hαγ hαε hγε x, pairWeight6_all_eq]
      field_simp; ring
    · rw [orth6_comp ((Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 3 : Equiv.Perm (Fin 6)))
        ![x, x, z, x, x, z] ![x, z, x, z, x, x] ![α, α, γ, γ, ε, ε] ![ε, ε, γ, γ, α, α]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      have hτ : permPair ε α α ε ∘ ![ε, ε, γ, γ, α, α] = ![α, α, γ, γ, ε, ε] := by
        rw [comp_vec6, permPair_left hαε.symm hαε,
          permPair_swap_of_ne hγε hαγ.symm, permPair_right]
      rw [orth6_map_right (permPair ε α α ε) _ hτ, orth6_alt4_dist_upper hn hαγ hαε hγε hxz,
        pairWeight6_alt_four_two_shape3_of_ne _ _ _ hxz]
      field_simp; ring
  · rcases eq_or_ne x z with rfl | hxz
    · rw [orth6_comp ((Equiv.swap 2 4 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)))
        ![x, y, x, x, y, x] ![x, y, y, x, x, x] ![α, α, γ, γ, ε, ε] ![α, α, ε, ε, γ, γ]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      have hτ : permPair γ ε ε γ ∘ ![α, α, ε, ε, γ, γ] = ![α, α, γ, γ, ε, ε] := by
        rw [comp_vec6, permPair_swap_of_ne hαγ hαε, permPair_left hγε hγε.symm, permPair_right]
      rw [orth6_map_right (permPair γ ε ε γ) _ hτ]
      rw [orth6_comp (Equiv.swap 2 3)
        ![x, y, y, x, x, x] ![x, y, x, y, x, x] ![α, α, γ, γ, ε, ε] ![α, α, γ, γ, ε, ε]
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
      rw [orth6_alt4_dist_upper hn hαγ hαε hγε hxy,
        ← pairWeight6_swap23_45, ← pairWeight6_swap23, pairWeight6_alt_four_two_of_ne _ _ _ hxy]
      field_simp; ring
    · rcases eq_or_ne y z with rfl | hyz
      · rw [orth6_comp (Equiv.swap 0 1)
          ![x, y, y, x, y, y] ![y, x, y, x, y, y] ![α, α, γ, γ, ε, ε] ![α, α, γ, γ, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orth6_alt4_dist_upper hn hαγ hαε hγε hxy.symm, ← pairWeight6_swap01,
          pairWeight6_alt_four_two_of_ne _ _ _ hxy.symm]
        field_simp; ring
      · rw [orth6_comp (Equiv.swap 0 1) ![x, y, z, x, y, z] ![y, x, z, x, y, z]
          ![α, α, γ, γ, ε, ε] ![α, α, γ, γ, ε, ε]
          (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
        rw [orthHaarIntegral_six_W hn hyz hxy.symm hxz.symm hαγ hαε hγε,
          pairWeight6_shape3_of_ne _ _ _ hxy hxz hyz]

/-- Unrestricted sixth-order orthogonal monomial integral with three distinct upper index pairs
(`α ≠ γ`, `α ≠ ε`, `γ ≠ ε`). -/
theorem orthHaarIntegral_six_distinct_upper {n : ℕ} (hn : 4 ≤ n)
    (a b c d₁ e f : Fin (n - 1)) {α γ ε : Fin (n - 1)}
    (hαγ : α ≠ γ) (hαε : α ≠ ε) (hγε : γ ≠ ε) :
    orthHaarIntegral (n - 1) 6 ![a, b, c, d₁, e, f] ![α, α, γ, γ, ε, ε] =
      pairWeight6
        (((n : ℝ) ^ 2 + (n : ℝ) - 4) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (-((n : ℝ) + 1) / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n)
        (2 / (((n : ℝ) - 3) * ((n : ℝ) + 3)) * kappa2 n) a b c d₁ e f := by
  refine orth6_eq_weight_of_shapes _ ![α, α, γ, γ, ε, ε]
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (fun v ↦ ?_)
    (fun a b c d₁ e f w hw ↦ pairWeight6_eq_zero_of_odd _ _ _ a b c d₁ e f hw)
    (pairWeight6_swap01 _ _ _) (pairWeight6_swap23 _ _ _)
    (pairWeight6_swap45 _ _ _) (pairWeight6_swap01_23 _ _ _)
    (orth6_dist_shape0 hn hαγ hαε hγε)
    (orth6_dist_shape1 hn hαγ hαε hγε)
    (orth6_dist_shape2 hn hαγ hαε hγε)
    (orth6_dist_shape3 hn hαγ hαε hγε) a b c d₁ e f
  rw [orth6_comp ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6)))
    (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 6))) v
    ![α, α, γ, γ, ε, ε] ![γ, γ, α, α, ε, ε]
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)]
  have hτ : permPair γ α α γ ∘ ![γ, γ, α, α, ε, ε] = ![α, α, γ, γ, ε, ε] := by
    rw [comp_vec6, permPair_left hαγ.symm hαγ, permPair_right,
      permPair_swap_of_ne hγε.symm hαε.symm]
  exact orth6_map_right (permPair γ α α γ) _ hτ

end UnrestrictedMonomials6

end Papers.arxiv_2210_00639
