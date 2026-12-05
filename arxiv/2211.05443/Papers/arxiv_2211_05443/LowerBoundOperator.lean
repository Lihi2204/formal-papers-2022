module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05443.Defs
public import Papers.arxiv_2211_05443.LowerBoundFiltration

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Collision-Permutation Adversary Operator for Promised Element Distinctness

This module defines the canonical indexing `collEquiv : CollIndex N ≃ {x // HasUniqueCollision x}`
and `permEquiv : Equiv.Perm (Fin N) ≃ {y // IsAllDistinct y}` for alphabet size `M = N`, the
sparse Rosmanis collision-permutation operator `A` (`magicOp`, `magicMat`), the composite
adversary operator `B = A ∘ M_K` (`bOp`, `bEntry`), its coordinate-masked restriction `bDiffOp`,
its `S_N`-equivariance (`bEntry_collPerm`), and its exact coordinate-masking decomposition
(`bDiffOp_eq_decomp`).

## Main definitions

* `Papers.arxiv_2211_05443.OrderedPair`, `Papers.arxiv_2211_05443.CollIndex`,
  `Papers.arxiv_2211_05443.CollSpace`: index set and Hilbert space for unique-collision inputs.
* `Papers.arxiv_2211_05443.collInput`, `Papers.arxiv_2211_05443.collEquiv`,
  `Papers.arxiv_2211_05443.permEquiv`: bijections onto unique-collision and all-distinct inputs.
* `Papers.arxiv_2211_05443.magicMat`, `Papers.arxiv_2211_05443.magicOp`,
  `Papers.arxiv_2211_05443.bOp`, `Papers.arxiv_2211_05443.bEntry`,
  `Papers.arxiv_2211_05443.bDiffOp`: Rosmanis sparse adversary matrix and operators.

## Main results

* `Papers.arxiv_2211_05443.norm_magicOp_le`: `‖A f‖ ≤ 5 N ‖f‖` for `N ≥ 4`.
* `Papers.arxiv_2211_05443.bEntry_collPerm`: `S_N`-equivariance of `B = A ∘ M_K`.
* `Papers.arxiv_2211_05443.bDiffOp_eq_decomp`: exact decomposition of `(B ∘ Δ_i) f`.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset
open scoped RealInnerProductSpace

/-! ### Elementary Permutation and Cauchy–Schwarz Helpers -/

theorem perm_apply_inv {N : ℕ} (τ : Equiv.Perm (Fin N)) (x : Fin N) : τ (τ⁻¹ x) = x :=
  τ.apply_symm_apply x

theorem perm_inv_apply {N : ℕ} (τ : Equiv.Perm (Fin N)) (x : Fin N) : τ⁻¹ (τ x) = x :=
  τ.symm_apply_apply x

theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa [one_mul, one_pow, sum_const, nsmul_eq_mul] using h

/-! ### Canonical Indexing of Unique-Collision and All-Distinct Inputs for `M = N` -/

/-- Ordered pairs `(a, b)` of indices in `Fin N` with `a < b`. -/
abbrev OrderedPair (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

/-- Parameterization of unique-collision inputs in `[N]^N` by an ordered colliding pair and a
permutation in `S_N`. -/
abbrev CollIndex (N : ℕ) := OrderedPair N × Equiv.Perm (Fin N)

/-- Real Hilbert space on `CollIndex N`. -/
abbrev CollSpace (N : ℕ) := EuclideanSpace ℝ (CollIndex N)

theorem two_mul_card_orderedPair (N : ℕ) :
    2 * Fintype.card (OrderedPair N) = N * (N - 1) := by
  have hlt : Fintype.card (OrderedPair N) =
      (univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card := Fintype.card_subtype _
  have hgt : (univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1).card =
      (univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
  have hne : (univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card =
      (univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card +
        (univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [mem_filter, mem_union, mem_univ, true_and]
      exact ne_iff_lt_or_gt
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
  have heq : (univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card = N := by
    calc (univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card
        = (univ : Finset (Fin N)).card := by
          refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
          · intro a _
            exact ⟨(a, a), by simp, rfl⟩
      _ = N := by simp
  have htot : (univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card +
      (univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card = N * N := by
    have hcf := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N × Fin N)))
      (p := fun p : Fin N × Fin N ↦ p.1 = p.2)
    simpa [card_univ, Fintype.card_prod, Fintype.card_fin] using hcf
  have hmul : N * (N - 1) + N = N * N := by
    cases N with
    | zero => simp
    | succ m => simp [Nat.mul_succ, Nat.add_comm]
  omega

/-- Unique-collision string `x = collInput (a, b, y) : Fin N → Fin N` obtained from a permutation
`y ∈ S_N` by overwriting coordinate `a` with `y b` (for `a < b`). -/
@[expose] def collInput {N : ℕ} (q : CollIndex N) : Fin N → Fin N :=
  fun k ↦ if k = q.1.1.1 then q.2 q.1.1.2 else q.2 k

/-- Coordinate evaluation of `collInput`. -/
theorem collInput_apply {N : ℕ} (q : CollIndex N) (k : Fin N) :
    collInput q k = if k = q.1.1.1 then q.2 q.1.1.2 else q.2 k := by
  simp [collInput]

theorem collInput_isUniqueCollidingPair {N : ℕ} (q : CollIndex N) :
    IsUniqueCollidingPair (collInput q) q.1.1.1 q.1.1.2 := by
  refine ⟨q.1.2, ?_, ?_⟩
  · simp [collInput, q.1.2.ne']
  · intro i j hij heq
    simp only [collInput] at heq
    by_cases hi : i = q.1.1.1
    · have hj : j ≠ q.1.1.1 := (hi ▸ hij).ne'
      simp only [hi, ↓reduceIte, hj] at heq
      exact ⟨hi, (q.2.injective heq).symm⟩
    · by_cases hj : j = q.1.1.1
      · simp only [hi, ↓reduceIte, hj] at heq
        have hib : i = q.1.1.2 := q.2.injective heq
        have : q.1.1.2 < q.1.1.1 := hib ▸ hj ▸ hij
        exact (lt_asymm q.1.2 this).elim
      · simp only [hi, hj, ↓reduceIte] at heq
        exact (hij.ne (q.2.injective heq)).elim

theorem collInput_hasUniqueCollision {N : ℕ} (q : CollIndex N) :
    HasUniqueCollision (collInput q) :=
  ⟨q.1.1.1, q.1.1.2, collInput_isUniqueCollidingPair q⟩

theorem collInput_injective (N : ℕ) : Function.Injective (collInput (N := N)) := by
  intro q₁ q₂ h
  have h1 := collInput_isUniqueCollidingPair q₁
  have h2 := collInput_isUniqueCollidingPair q₂
  rw [h] at h1
  obtain ⟨ha, hb⟩ := h2.2.2 q₁.1.1.1 q₁.1.1.2 h1.1 h1.2.1
  have hp : q₁.1 = q₂.1 := Subtype.ext (Prod.ext ha hb)
  have hy_ne : ∀ k : Fin N, k ≠ q₁.1.1.1 → q₁.2 k = q₂.2 k := by
    intro k hk
    have hk2 : k ≠ q₂.1.1.1 := ha ▸ hk
    have := congrFun h k
    simpa [collInput, hk, hk2] using this
  have hy_eq : q₁.2 = q₂.2 := by
    refine Equiv.ext fun k ↦ ?_
    by_cases hk : k = q₁.1.1.1
    · subst hk
      by_contra hne
      let j : Fin N := q₁.2.symm (q₂.2 q₁.1.1.1)
      have hj_ne : j ≠ q₁.1.1.1 := by
        intro hj
        have hval : q₁.2 j = q₂.2 q₁.1.1.1 := q₁.2.apply_symm_apply _
        rw [hj] at hval
        exact hne hval
      have h2j : q₂.2 j = q₂.2 q₁.1.1.1 := by
        rw [← hy_ne j hj_ne]; exact q₁.2.apply_symm_apply _
      exact hj_ne (q₂.2.injective h2j)
    · exact hy_ne k hk
  exact Prod.ext hp hy_eq

/-- Bijection between `CollIndex N` and `{x : Fin N → Fin N // HasUniqueCollision x}`. -/
noncomputable def collEquiv (N : ℕ) :
    CollIndex N ≃ { x : Fin N → Fin N // HasUniqueCollision x } :=
  Equiv.ofBijective (fun q ↦ ⟨collInput q, collInput_hasUniqueCollision q⟩) <| by
    refine ⟨fun q₁ q₂ h ↦ collInput_injective N (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, a, b, hab, hxab, huniq⟩
    have hx_inj_erase : Set.InjOn x ((univ.erase a : Finset (Fin N)) : Set (Fin N)) := by
      intro i hi j hj hij
      rw [mem_coe, mem_erase] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hi.1 (huniq i j hlt hij).1
      · exact hj.1 (huniq j i hgt hij.symm).1
    have hcard_lt : ((univ.erase a).image x).card < (univ : Finset (Fin N)).card := by
      rw [card_image_of_injOn hx_inj_erase, card_erase_of_mem (mem_univ a), card_univ,
        Fintype.card_fin]
      exact Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le a.val) a.isLt) Nat.one_pos
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    let f : Fin N → Fin N := fun k ↦ if k = a then w else x k
    have hf_inj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      by_cases hi : i = a <;> by_cases hj : j = a
      · exact hi.trans hj.symm
      · simp only [hi, ↓reduceIte, hj] at hij
        exact (hw (mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hij.symm⟩)).elim
      · simp only [hi, ↓reduceIte, hj] at hij
        exact (hw (mem_image.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, hij⟩)).elim
      · simp only [hi, hj, ↓reduceIte] at hij
        exact hx_inj_erase (mem_coe.mpr (mem_erase.mpr ⟨hi, mem_univ _⟩))
          (mem_coe.mpr (mem_erase.mpr ⟨hj, mem_univ _⟩)) hij
    let y : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨(⟨(a, b), hab⟩, y), Subtype.ext ?_⟩
    funext k
    simp only [collInput, y, Equiv.ofBijective_apply, f]
    by_cases hk : k = a
    · subst hk; simp [hab.ne', hxab]
    · simp [hk]

theorem collEquiv_apply {N : ℕ} (q : CollIndex N) :
    (collEquiv N q).val = collInput q := by
  simp only [collEquiv]
  rfl

/-- Bijection between `Equiv.Perm (Fin N)` and `{y : Fin N → Fin N // IsAllDistinct y}`. -/
noncomputable def permEquiv (N : ℕ) :
    Equiv.Perm (Fin N) ≃ { y : Fin N → Fin N // IsAllDistinct y } :=
  Equiv.ofBijective (fun y ↦ ⟨y, y.injective⟩) <| by
    refine ⟨fun y₁ y₂ h ↦ DFunLike.ext' (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    exact ⟨Equiv.ofBijective y (Finite.injective_iff_bijective.mp hy),
      Subtype.ext (funext fun _ ↦ rfl)⟩

theorem permEquiv_apply {N : ℕ} (y : Equiv.Perm (Fin N)) :
    (permEquiv N y).val = y := by
  simp only [permEquiv]
  rfl

/-! ### Sparse Collision-Permutation Operator `A` and Adversary Operator `B = A ∘ M_K` -/

theorem card_filter_ne_two {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (univ.filter fun c : Fin N ↦ c ≠ a ∧ c ≠ b).card = N - 2 := by
  have heq : (univ.filter fun c : Fin N ↦ c ≠ a ∧ c ≠ b) = (univ.erase a).erase b := by
    ext c; simp [and_comm]
  rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  omega

/-- Matrix entry `A[(a, b, y), z]` of the sparse Rosmanis collision-permutation operator. -/
noncomputable def magicMat (N : ℕ) (q : CollIndex N) (z : Equiv.Perm (Fin N)) : ℝ :=
  let a := q.1.1.1
  let b := q.1.1.2
  let y := q.2
  (if z = y then (1 : ℝ) else 0) +
  (if z = y * Equiv.swap a b then 1 else 0) +
  ((N : ℝ) - 2)⁻¹ * ∑ c : Fin N with c ≠ a ∧ c ≠ b,
    ((if z = y * Equiv.swap a c then (1 : ℝ) else 0) +
     (if z = y * Equiv.swap a b * Equiv.swap b c then 1 else 0) -
     (if z = y * Equiv.swap b c then 1 else 0) -
     (if z = y * Equiv.swap a b * Equiv.swap a c then 1 else 0))

/-- Evaluation of `∑ z, magicMat N q z * g z` as an explicit 6-term linear combination. -/
theorem sum_magicMat_mul {N : ℕ} (q : CollIndex N) (g : Equiv.Perm (Fin N) → ℝ) :
    ∑ z : Equiv.Perm (Fin N), magicMat N q z * g z =
      g q.2 + g (q.2 * Equiv.swap q.1.1.1 q.1.1.2) +
      ((N : ℝ) - 2)⁻¹ * ∑ c : Fin N with c ≠ q.1.1.1 ∧ c ≠ q.1.1.2,
        (g (q.2 * Equiv.swap q.1.1.1 c) +
         g (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 c) -
         g (q.2 * Equiv.swap q.1.1.2 c) -
         g (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 c)) := by
  have h1 : ∀ t : Equiv.Perm (Fin N),
      ∑ z : Equiv.Perm (Fin N), (if z = t then (1 : ℝ) else 0) * g z = g t := fun t ↦ by
    simp
  simp only [magicMat, add_mul, sum_add_distrib, h1, mul_assoc, ← mul_sum]
  congr 2
  simp only [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, h1]

/-- Sparse Rosmanis linear operator `A : ℝ^{S_N} → ℝ^{CollIndex N}`. -/
noncomputable def magicOp (N : ℕ) : PermSpace N →ₗ[ℝ] CollSpace N where
  toFun f := WithLp.toLp 2 fun q ↦ ∑ z : Equiv.Perm (Fin N), magicMat N q z * f.ofLp z
  map_add' f g := by
    ext q
    simp [mul_add, sum_add_distrib]
  map_smul' c f := by
    ext q
    simp [mul_left_comm, ← mul_sum]

theorem magicOp_apply {N : ℕ} (f : PermSpace N) (q : CollIndex N) :
    (magicOp N f).ofLp q = ∑ z : Equiv.Perm (Fin N), magicMat N q z * f.ofLp z := by
  simp [magicOp]

theorem magicOp_constOnePerm {N : ℕ} (q : CollIndex N) :
    (magicOp N (constOnePerm N)).ofLp q = 2 := by
  rw [magicOp_apply, sum_magicMat_mul]
  simp only [constOnePerm_apply]
  norm_num

/-- Operator-norm upper bound `‖A f‖ ≤ 5 N ‖f‖` for `N ≥ 4`. -/
theorem norm_magicOp_le {N : ℕ} (hN : 4 ≤ N) (f : PermSpace N) :
    ‖magicOp N f‖ ≤ 5 * (N : ℝ) * ‖f‖ := by
  have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hrow : ∀ p : OrderedPair N,
      ∑ y : Equiv.Perm (Fin N), (magicOp N f).ofLp (p, y) ^ 2 ≤ 36 * ‖f‖ ^ 2 := by
    intro p
    set a := p.1.1
    set b := p.1.2
    let S : Finset (Fin N) := univ.filter fun c ↦ c ≠ a ∧ c ≠ b
    have hScard : S.card = N - 2 := card_filter_ne_two p.2.ne
    let tail : PermSpace N := ((N : ℝ) - 2)⁻¹ • ∑ c ∈ S,
      (rightPerm (Equiv.swap a c) f +
       rightPerm (Equiv.swap a b * Equiv.swap b c) f -
       rightPerm (Equiv.swap b c) f -
       rightPerm (Equiv.swap a b * Equiv.swap a c) f)
    let v : PermSpace N := f + rightPerm (Equiv.swap a b) f + tail
    have hv_eq : ∀ y : Equiv.Perm (Fin N), (magicOp N f).ofLp (p, y) = v.ofLp y := by
      intro y
      rw [magicOp_apply, sum_magicMat_mul]
      dsimp only [v, tail, S, a, b]
      simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sub, Pi.sub_apply, rightPerm_apply,
        mul_assoc]
    have hv_norm : ‖v‖ ≤ 6 * ‖f‖ := by
      have hterm : ∀ c ∈ S,
          ‖rightPerm (Equiv.swap a c) f +
            rightPerm (Equiv.swap a b * Equiv.swap b c) f -
            rightPerm (Equiv.swap b c) f -
            rightPerm (Equiv.swap a b * Equiv.swap a c) f‖ ≤ 4 * ‖f‖ := by
        intro c _
        have h1 := norm_sub_le
          (rightPerm (Equiv.swap a c) f + rightPerm (Equiv.swap a b * Equiv.swap b c) f -
            rightPerm (Equiv.swap b c) f)
          (rightPerm (Equiv.swap a b * Equiv.swap a c) f)
        have h2 := norm_sub_le
          (rightPerm (Equiv.swap a c) f + rightPerm (Equiv.swap a b * Equiv.swap b c) f)
          (rightPerm (Equiv.swap b c) f)
        have h3 := norm_add_le
          (rightPerm (Equiv.swap a c) f)
          (rightPerm (Equiv.swap a b * Equiv.swap b c) f)
        simp only [(rightPerm _).norm_map] at h1 h2 h3
        linarith
      have hsum_le : ‖∑ c ∈ S,
          (rightPerm (Equiv.swap a c) f +
            rightPerm (Equiv.swap a b * Equiv.swap b c) f -
            rightPerm (Equiv.swap b c) f -
            rightPerm (Equiv.swap a b * Equiv.swap a c) f)‖ ≤ ((N : ℝ) - 2) * (4 * ‖f‖) := by
        calc ‖∑ c ∈ S, _‖
            ≤ ∑ c ∈ S, ‖rightPerm (Equiv.swap a c) f +
                rightPerm (Equiv.swap a b * Equiv.swap b c) f -
                rightPerm (Equiv.swap b c) f -
                rightPerm (Equiv.swap a b * Equiv.swap a c) f‖ := norm_sum_le _ _
          _ ≤ ∑ _c ∈ S, (4 * ‖f‖) := sum_le_sum hterm
          _ = (S.card : ℝ) * (4 * ‖f‖) := by simp
          _ = ((N : ℝ) - 2) * (4 * ‖f‖) := by
              rw [hScard, Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
      have hsmul : ‖tail‖ ≤ 4 * ‖f‖ := by
        dsimp only [tail]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN2pos)]
        calc ((N : ℝ) - 2)⁻¹ * ‖∑ c ∈ S, _‖
            ≤ ((N : ℝ) - 2)⁻¹ * (((N : ℝ) - 2) * (4 * ‖f‖)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hN2pos).le
          _ = 4 * ‖f‖ := inv_mul_cancel_left₀ hN2pos.ne' _
      have hadd1 := norm_add_le (f + rightPerm (Equiv.swap a b) f) tail
      have hadd2 := norm_add_le f (rightPerm (Equiv.swap a b) f)
      rw [(rightPerm _).norm_map] at hadd2
      dsimp only [v]
      linarith
    have hsq : ‖v‖ ^ 2 ≤ (6 * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv_norm
    rw [EuclideanSpace.norm_sq_eq] at hsq
    calc ∑ y : Equiv.Perm (Fin N), (magicOp N f).ofLp (p, y) ^ 2
        = ∑ y : Equiv.Perm (Fin N), ‖v.ofLp y‖ ^ 2 :=
          sum_congr rfl fun y _ ↦ by rw [hv_eq y, Real.norm_eq_abs, sq_abs]
      _ ≤ (6 * ‖f‖) ^ 2 := hsq
      _ = 36 * ‖f‖ ^ 2 := by ring
  have hsq_all : ‖magicOp N f‖ ^ 2 ≤ (5 * (N : ℝ) * ‖f‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcard_real : (Fintype.card (OrderedPair N) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
      have hnat := two_mul_card_orderedPair N
      have hcast : ((2 * Fintype.card (OrderedPair N) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
      linarith
    calc ∑ p : OrderedPair N, ∑ y : Equiv.Perm (Fin N), ‖(magicOp N f).ofLp (p, y)‖ ^ 2
        = ∑ p : OrderedPair N, ∑ y : Equiv.Perm (Fin N), (magicOp N f).ofLp (p, y) ^ 2 :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _p : OrderedPair N, 36 * ‖f‖ ^ 2 := sum_le_sum fun p _ ↦ hrow p
      _ = (Fintype.card (OrderedPair N) : ℝ) * (36 * ‖f‖ ^ 2) := by simp
      _ = 18 * ((Fintype.card (OrderedPair N) : ℝ) * 2) * ‖f‖ ^ 2 := by ring
      _ = 18 * ((N : ℝ) * ((N : ℝ) - 1)) * ‖f‖ ^ 2 := by rw [hcard_real]
      _ ≤ 25 * (N : ℝ) ^ 2 * ‖f‖ ^ 2 := by
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have h1 : 18 * ((N : ℝ) * ((N : ℝ) - 1)) ≤ 25 * (N : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (5 * (N : ℝ) * ‖f‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_all

/-! ### `S_N`-Equivariance of `A` and `B = A ∘ M_K` -/

private theorem perm_conj_swap {N : ℕ} (τ : Equiv.Perm (Fin N)) (u v : Fin N) :
    τ * Equiv.swap u v * τ⁻¹ = Equiv.swap (τ u) (τ v) := by
  refine Equiv.ext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : k = τ u
  · subst h1
    rw [perm_inv_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases h2 : k = τ v
    · subst h2
      rw [perm_inv_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have h1' : τ⁻¹ k ≠ u := fun h ↦ h1 (by rw [← h, perm_apply_inv])
      have h2' : τ⁻¹ k ≠ v := fun h ↦ h2 (by rw [← h, perm_apply_inv])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2, perm_apply_inv]

/-- Action of a coordinate permutation `τ ∈ S_N` on `CollIndex N` preserving `collInput`. -/
def collPerm {N : ℕ} (τ : Equiv.Perm (Fin N)) (q : CollIndex N) : CollIndex N :=
  if h : τ q.1.1.1 < τ q.1.1.2 then
    (⟨(τ q.1.1.1, τ q.1.1.2), h⟩, q.2 * τ⁻¹)
  else
    (⟨(τ q.1.1.2, τ q.1.1.1),
      lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ q.1.2.ne' (τ.injective heq))⟩,
      q.2 * Equiv.swap q.1.1.1 q.1.1.2 * τ⁻¹)

theorem collInput_collPerm {N : ℕ} (τ : Equiv.Perm (Fin N)) (q : CollIndex N) (k : Fin N) :
    collInput (collPerm τ q) (τ k) = collInput q k := by
  dsimp only [collPerm]
  split_ifs with h
  · simp only [collInput, Equiv.Perm.mul_apply, perm_inv_apply, τ.injective.eq_iff]
  · simp only [collInput, Equiv.Perm.mul_apply, perm_inv_apply, τ.injective.eq_iff]
    by_cases hkb : k = q.1.1.2
    · rw [hkb]
      have hba : q.1.1.2 ≠ q.1.1.1 := q.1.2.ne'
      simp [hba, Equiv.swap_apply_left]
    · by_cases hka : k = q.1.1.1
      · rw [hka]
        simp [Equiv.swap_apply_left]
      · simp [hkb, hka, Equiv.swap_apply_of_ne_of_ne hka hkb]

private theorem collPerm_inv {N : ℕ} (τ : Equiv.Perm (Fin N)) (q : CollIndex N) :
    collPerm τ⁻¹ (collPerm τ q) = q := by
  apply collInput_injective N
  funext k
  have h1 := collInput_collPerm τ⁻¹ (collPerm τ q) (τ k)
  have h2 := collInput_collPerm τ q k
  simpa only [perm_inv_apply] using h1.trans h2

/-- Bijection `CollIndex N ≃ CollIndex N` induced by `collPerm τ`. -/
def collPermEquiv {N : ℕ} (τ : Equiv.Perm (Fin N)) : CollIndex N ≃ CollIndex N where
  toFun := collPerm τ
  invFun := collPerm τ⁻¹
  left_inv := collPerm_inv τ
  right_inv q := by
    have := collPerm_inv τ⁻¹ q
    simpa only [inv_inv] using this

theorem collPermEquiv_apply {N : ℕ} (τ : Equiv.Perm (Fin N)) (q : CollIndex N) :
    collPermEquiv τ q = collPerm τ q := by
  simp [collPermEquiv]

theorem magicMat_collPerm {N : ℕ} (τ : Equiv.Perm (Fin N)) (q : CollIndex N)
    (z : Equiv.Perm (Fin N)) :
    magicMat N (collPerm τ q) (z * τ⁻¹) = magicMat N q z := by
  set a := q.1.1.1
  set b := q.1.1.2
  set y := q.2
  have hmul_eq : ∀ σ₁ σ₂ : Equiv.Perm (Fin N), (σ₁ * τ⁻¹ = σ₂ * τ⁻¹) ↔ (σ₁ = σ₂) :=
    fun _ _ ↦ mul_left_inj τ⁻¹
  have hconj : ∀ u v : Fin N, τ⁻¹ * Equiv.swap (τ u) (τ v) = Equiv.swap u v * τ⁻¹ := by
    intro u v
    rw [← perm_conj_swap τ u v]
    group
  dsimp only [collPerm]
  split_ifs with h
  · dsimp only [magicMat]
    have hsum :
        (∑ c' : Fin N with c' ≠ τ a ∧ c' ≠ τ b,
          ((if z * τ⁻¹ = y * τ⁻¹ * Equiv.swap (τ a) c' then (1 : ℝ) else 0) +
           (if z * τ⁻¹ = y * τ⁻¹ * Equiv.swap (τ a) (τ b) * Equiv.swap (τ b) c'
             then 1 else 0) -
           (if z * τ⁻¹ = y * τ⁻¹ * Equiv.swap (τ b) c' then 1 else 0) -
           (if z * τ⁻¹ = y * τ⁻¹ * Equiv.swap (τ a) (τ b) * Equiv.swap (τ a) c'
             then 1 else 0))) =
        ∑ c : Fin N with c ≠ a ∧ c ≠ b,
          ((if z = y * Equiv.swap a c then (1 : ℝ) else 0) +
           (if z = y * Equiv.swap a b * Equiv.swap b c then 1 else 0) -
           (if z = y * Equiv.swap b c then 1 else 0) -
           (if z = y * Equiv.swap a b * Equiv.swap a c then 1 else 0)) := by
      symm
      refine Finset.sum_bij (fun c _ ↦ τ c) ?_ (fun _ _ _ _ heq ↦ τ.injective heq) ?_ ?_
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        exact ⟨fun heq ↦ hc.1 (τ.injective heq), fun heq ↦ hc.2 (τ.injective heq)⟩
      · intro c' hc'
        simp only [mem_filter, mem_univ, true_and] at hc'
        refine ⟨τ⁻¹ c', ?_, perm_apply_inv τ c'⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun heq ↦ hc'.1 (by rw [← heq, perm_apply_inv]),
          fun heq ↦ hc'.2 (by rw [← heq, perm_apply_inv])⟩
      · intro c _
        have h1 : y * τ⁻¹ * Equiv.swap (τ a) (τ c) = y * Equiv.swap a c * τ⁻¹ := by
          rw [mul_assoc, hconj, ← mul_assoc]
        have h2 : y * τ⁻¹ * Equiv.swap (τ a) (τ b) * Equiv.swap (τ b) (τ c) =
            y * Equiv.swap a b * Equiv.swap b c * τ⁻¹ := by
          calc y * τ⁻¹ * Equiv.swap (τ a) (τ b) * Equiv.swap (τ b) (τ c)
              = y * (τ⁻¹ * Equiv.swap (τ a) (τ b)) * Equiv.swap (τ b) (τ c) := by group
            _ = y * Equiv.swap a b * (τ⁻¹ * Equiv.swap (τ b) (τ c)) := by
                rw [hconj]; group
            _ = y * Equiv.swap a b * Equiv.swap b c * τ⁻¹ := by
                rw [hconj]; group
        have h3 : y * τ⁻¹ * Equiv.swap (τ b) (τ c) = y * Equiv.swap b c * τ⁻¹ := by
          rw [mul_assoc, hconj, ← mul_assoc]
        have h4 : y * τ⁻¹ * Equiv.swap (τ a) (τ b) * Equiv.swap (τ a) (τ c) =
            y * Equiv.swap a b * Equiv.swap a c * τ⁻¹ := by
          calc y * τ⁻¹ * Equiv.swap (τ a) (τ b) * Equiv.swap (τ a) (τ c)
              = y * (τ⁻¹ * Equiv.swap (τ a) (τ b)) * Equiv.swap (τ a) (τ c) := by group
            _ = y * Equiv.swap a b * (τ⁻¹ * Equiv.swap (τ a) (τ c)) := by
                rw [hconj]; group
            _ = y * Equiv.swap a b * Equiv.swap a c * τ⁻¹ := by
                rw [hconj]; group
        simp only [h1, h2, h3, h4, hmul_eq]
    have hab' : y * τ⁻¹ * Equiv.swap (τ a) (τ b) = y * Equiv.swap a b * τ⁻¹ := by
      rw [mul_assoc, hconj, ← mul_assoc]
    change ((if z * τ⁻¹ = y * τ⁻¹ then (1 : ℝ) else 0) +
        (if z * τ⁻¹ = y * τ⁻¹ * Equiv.swap (τ a) (τ b) then 1 else 0)) +
        ((N : ℝ) - 2)⁻¹ * _ = _
    rw [hsum, hab']
    simp only [hmul_eq]
    rfl
  · dsimp only [magicMat]
    have hsw : Equiv.swap a b * Equiv.swap b a = 1 := by
      rw [Equiv.swap_comm b a]; exact Equiv.swap_mul_self a b
    have hbase2 : y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a) = y * τ⁻¹ := by
      calc y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a)
          = y * Equiv.swap a b * (τ⁻¹ * Equiv.swap (τ b) (τ a)) := by group
        _ = y * (Equiv.swap a b * Equiv.swap b a) * τ⁻¹ := by rw [hconj]; group
        _ = y * τ⁻¹ := by rw [hsw, mul_one]
    have hsum :
        (∑ c' : Fin N with c' ≠ τ b ∧ c' ≠ τ a,
          ((if z * τ⁻¹ = y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) c' then (1 : ℝ) else 0) +
           (if z * τ⁻¹ = y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a) * Equiv.swap (τ a) c'
             then 1 else 0) -
           (if z * τ⁻¹ = y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ a) c' then 1 else 0) -
           (if z * τ⁻¹ = y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a) * Equiv.swap (τ b) c'
             then 1 else 0))) =
        ∑ c : Fin N with c ≠ a ∧ c ≠ b,
          ((if z = y * Equiv.swap a c then (1 : ℝ) else 0) +
           (if z = y * Equiv.swap a b * Equiv.swap b c then 1 else 0) -
           (if z = y * Equiv.swap b c then 1 else 0) -
           (if z = y * Equiv.swap a b * Equiv.swap a c then 1 else 0)) := by
      symm
      refine Finset.sum_bij (fun c _ ↦ τ c) ?_ (fun _ _ _ _ heq ↦ τ.injective heq) ?_ ?_
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        exact ⟨fun heq ↦ hc.2 (τ.injective heq), fun heq ↦ hc.1 (τ.injective heq)⟩
      · intro c' hc'
        simp only [mem_filter, mem_univ, true_and] at hc'
        refine ⟨τ⁻¹ c', ?_, perm_apply_inv τ c'⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun heq ↦ hc'.2 (by rw [← heq, perm_apply_inv]),
          fun heq ↦ hc'.1 (by rw [← heq, perm_apply_inv])⟩
      · intro c _
        have h1 : y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ c) =
            y * Equiv.swap a b * Equiv.swap b c * τ⁻¹ := by
          calc y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ c)
              = y * Equiv.swap a b * (τ⁻¹ * Equiv.swap (τ b) (τ c)) := by group
            _ = y * Equiv.swap a b * Equiv.swap b c * τ⁻¹ := by rw [hconj]; group
        have h2 : y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a) * Equiv.swap (τ a) (τ c) =
            y * Equiv.swap a c * τ⁻¹ := by
          rw [hbase2, mul_assoc, hconj, ← mul_assoc]
        have h3 : y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ a) (τ c) =
            y * Equiv.swap a b * Equiv.swap a c * τ⁻¹ := by
          calc y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ a) (τ c)
              = y * Equiv.swap a b * (τ⁻¹ * Equiv.swap (τ a) (τ c)) := by group
            _ = y * Equiv.swap a b * Equiv.swap a c * τ⁻¹ := by rw [hconj]; group
        have h4 : y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a) * Equiv.swap (τ b) (τ c) =
            y * Equiv.swap b c * τ⁻¹ := by
          rw [hbase2, mul_assoc, hconj, ← mul_assoc]
        simp only [h1, h2, h3, h4, hmul_eq]
        ring
    change ((if z * τ⁻¹ = y * Equiv.swap a b * τ⁻¹ then (1 : ℝ) else 0) +
        (if z * τ⁻¹ = y * Equiv.swap a b * τ⁻¹ * Equiv.swap (τ b) (τ a) then 1 else 0)) +
        ((N : ℝ) - 2)⁻¹ * _ = _
    rw [hsum, hbase2]
    simp only [hmul_eq]
    ring

/-- Standard basis vector `e_y ∈ ℝ^{S_N}` for `y ∈ S_N`. -/
private noncomputable def ePerm {N : ℕ} (y : Equiv.Perm (Fin N)) : PermSpace N :=
  WithLp.toLp 2 fun z ↦ if z = y then (1 : ℝ) else 0

private theorem permSpace_eq_sum_ePerm {N : ℕ} (f : PermSpace N) :
    f = ∑ y : Equiv.Perm (Fin N), f.ofLp y • ePerm y := by
  ext z
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [ePerm]

private theorem rightPerm_ePerm {N : ℕ} (τ y : Equiv.Perm (Fin N)) :
    rightPerm τ (ePerm y) = ePerm (y * τ⁻¹) := by
  ext z
  rw [rightPerm_apply]
  simp only [ePerm, eq_mul_inv_iff_mul_eq]

/-- Composite adversary operator `B = A ∘ M_K : ℝ^{S_N} → ℝ^{CollIndex N}`. -/
noncomputable def bOp (N K : ℕ) : PermSpace N →ₗ[ℝ] CollSpace N :=
  (magicOp N).comp (filtAvg N K).toLinearMap

/-- Matrix entry `B[q, y]` of the adversary operator `B = A ∘ M_K`. -/
noncomputable def bEntry (N K : ℕ) (q : CollIndex N) (y : Equiv.Perm (Fin N)) : ℝ :=
  (bOp N K (ePerm y)).ofLp q

theorem bOp_apply_eq_sum {N K : ℕ} (f : PermSpace N) (q : CollIndex N) :
    (bOp N K f).ofLp q = ∑ y : Equiv.Perm (Fin N), bEntry N K q y * f.ofLp y := by
  conv_lhs => rw [permSpace_eq_sum_ePerm f]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem bOp_apply_magicOp {N K : ℕ} (f : PermSpace N) :
    bOp N K f = magicOp N (filtAvg N K f) := by
  simp [bOp]

theorem bEntry_collPerm {N K : ℕ} (τ : Equiv.Perm (Fin N)) (q : CollIndex N)
    (y : Equiv.Perm (Fin N)) :
    bEntry N K (collPerm τ q) (y * τ⁻¹) = bEntry N K q y := by
  simp only [bEntry, bOp, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, magicOp_apply]
  rw [← rightPerm_ePerm τ y, filtAvg_rightPerm]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun z ↦ ?_
  simp only [Equiv.coe_mulRight, magicMat_collPerm, rightPerm_apply, inv_mul_cancel_right]

/-- Coordinate-masked adversary operator `(B ∘ Δ_i) f`. -/
noncomputable def bDiffOp (N K : ℕ) (i : Fin N) : PermSpace N →ₗ[ℝ] CollSpace N where
  toFun f := WithLp.toLp 2 fun q ↦
    ∑ y : Equiv.Perm (Fin N), (if collInput q i ≠ y i then bEntry N K q y else 0) * f.ofLp y
  map_add' f g := by
    ext q
    simp only [WithLp.ofLp_add, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ by ring
  map_smul' c f := by
    ext q
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun y _ ↦ by ring

theorem bDiffOp_apply {N K : ℕ} (i : Fin N) (f : PermSpace N) (q : CollIndex N) :
    (bDiffOp N K i f).ofLp q =
      ∑ y : Equiv.Perm (Fin N),
        (if collInput q i ≠ y i then bEntry N K q y else 0) * f.ofLp y := by
  simp [bDiffOp]

/-- Exact coordinate-masking decomposition:
`(B ∘ Δ_i f)(q) = (A (M_K f - ∑_u D_{i, u} h_u))(q) + ∑_z A[q, z] (h_{z i}(z) - h_{x_i}(z))`
where `h_u = M_K (D_{i, u} f)`. -/
theorem bDiffOp_eq_decomp {N K : ℕ} (i : Fin N) (f : PermSpace N) (q : CollIndex N) :
    let h : Fin N → PermSpace N := fun u ↦ filtAvg N K (coordDiag i u f)
    (bDiffOp N K i f).ofLp q =
      (magicOp N (filtAvg N K f - ∑ u : Fin N, coordDiag i u (h u))).ofLp q +
      ∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z i)).ofLp z - (h (collInput q i)).ofLp z) := by
  intro h
  have h1 : (bDiffOp N K i f).ofLp q =
      (bOp N K f).ofLp q - (bOp N K (coordDiag i (collInput q i) f)).ofLp q := by
    rw [bDiffOp_apply, bOp_apply_eq_sum, bOp_apply_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [coordDiag_apply]
    by_cases hxy : collInput q i = y i
    · simp [hxy]
    · have hne : y i ≠ collInput q i := Ne.symm hxy
      simp [hxy, hne]
  have hsum_eval : ∀ z : Equiv.Perm (Fin N),
      (∑ u : Fin N, coordDiag i u (h u)).ofLp z = (h (z i)).ofLp z := fun z ↦ by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [coordDiag_apply, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [h1]
  change (magicOp N (filtAvg N K f)).ofLp q - (magicOp N (h (collInput q i))).ofLp q = _
  simp only [magicOp_apply, WithLp.ofLp_sub, Pi.sub_apply, hsum_eval]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ by ring

end Papers.arxiv_2211_05443
