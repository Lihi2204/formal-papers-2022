module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.ALRConstructions
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Circle, Arc, and Unit Disc ALR-Map Examples (Examples 3.12 and 3.13)

This module formalizes the geometric ALR-map examples on circles, closed arcs, the closed
complex unit disc, and topological closed balls from Subsection 3.1 (Examples 3.12 and 3.13) of
Magdalena Nowak, *Pointwise attractors which are not strict* (`arXiv:2206.03244v3`), in Lean with
standard axioms:

1. **Arcs and the circle** (Example 3.12 `\label{pfarc}`):
   - `arcSet α β`, `arcHomeomorphIcc` (`Icc α β ≃ₜ arcSet α β` for `β - α < 2π`), `arcQuadALR`,
     `isALRMap_arcQuadALR`, and `circleArcQuadALR` (gluing `arcQuadALR` with the identity on the
     complementary closed arc of `Circle`).
   - `circleFullALR α` for the degenerate full-circle case `α = β` (`L = 2π`), sending
     `Circle.exp (α + u)` (`u ∈ [0, 2π)`) to `Circle.exp (α + u^2 / (2π))`, together with
     `fixedPoints_circleFullALR` and `isALRMap_circleFullALR`.
   - `not_isHomeomorph_circleExp_Ico`: formal counterexample showing `θ ↦ Circle.exp θ` from
     `Set.Ico 0 (2 * π)` to `Circle` is a continuous bijection that is not a homeomorphism.
2. **Closed unit disc and topological closed balls** (Example 3.13 `\label{ex:circ}`):
   - `discLower` (`a(x + iy) = x - i √(1 - x^2)`), `discUpper` (`b(x + iy) = x + i √(1 - x^2)`),
     `unitDiscALR` on `Metric.closedBall (0 : ℂ) 1`, `unitDiscALRHomeomorph`,
     `unitDiscALR_fixedPoints`, `norm_unitDiscALR_sub_discLower_lt`, `isLocalRepellor_discUpper`,
     and `isALRMap_unitDiscALR`.
   - `unitDiscALR_iterate_apply` proving the exact exponent `2 ^ n - 1` (and
     `unitDiscALR_iterate_three_zero_ne` exhibiting the discrepancy with `2 * n - 1` at
     `z = 0, n = 3`).
   - `exists_isALRMap_of_homeomorph_closedBall`: ALR-map existence on any topological space
     homeomorphic to `Metric.closedBall (0 : ℂ) 1`.

## Main declarations

- `Papers.arxiv_2206_03244.arcSet`, `Papers.arxiv_2206_03244.arcHomeomorphIcc`,
  `Papers.arxiv_2206_03244.arcQuadALR`, `Papers.arxiv_2206_03244.circleArcQuadALR`,
  `Papers.arxiv_2206_03244.circleFullALR`,
  `Papers.arxiv_2206_03244.not_isHomeomorph_circleExp_Ico`
- `Papers.arxiv_2206_03244.discLower`, `Papers.arxiv_2206_03244.discUpper`,
  `Papers.arxiv_2206_03244.unitDiscALR`, `Papers.arxiv_2206_03244.unitDiscALRHomeomorph`,
  `Papers.arxiv_2206_03244.unitDiscALR_iterate_apply`,
  `Papers.arxiv_2206_03244.unitDiscALR_iterate_three_zero_ne`,
  `Papers.arxiv_2206_03244.isALRMap_unitDiscALR`,
  `Papers.arxiv_2206_03244.exists_isALRMap_of_homeomorph_closedBall`

## Source correspondence

- `arXiv:2206.03244v3`, Subsection 3.1:
  - Example 3.12: `arcSet`, `arcHomeomorphIcc`, `arcQuadALR`,
    `isALRMap_arcQuadALR`, `circleArcQuadALR`, `isALRMap_circleArcQuadALR`, `circleFullALR`,
    `isALRMap_circleFullALR`, `not_isHomeomorph_circleExp_Ico`.
  - Example 3.13: `discLower`, `discUpper`, `unitDiscALR`,
    `unitDiscALRHomeomorph`, `unitDiscALR_fixedPoints`, `unitDiscALR_iterate_apply`,
    `unitDiscALR_iterate_three_zero_ne`, `isALRMap_unitDiscALR`,
    `exists_isALRMap_of_homeomorph_closedBall`.

## Formalization Notes

1. **Example 3.12**: `θ ↦ Circle.exp θ` from `[0, 2π)` to `Circle` is not a
   homeomorphism (`not_isHomeomorph_circleExp_Ico`); closed arcs `[α, β]` (`0 < β - α < 2π`) give
   `arcHomeomorphIcc`, while `α = β` (`L = 2π`) gives `circleFullALR`.
2. **Example 3.13**: the iterate formula lists exponent `2n - 1` instead of
   `2 ^ n - 1` (`unitDiscALR_iterate_three_zero_ne` at `z = 0, n = 3`).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2206_03244

/-! ### Example 3.12: Arcs, the Full Circle, and the Non-Homeomorphism `[0, 2π) → S^1` -/

section CircleArcALR

/-- The closed arc on `Circle` parametrized by `Circle.exp` over `Set.Icc α β`. -/
noncomputable def arcSet (α β : ℝ) : Set Circle :=
  Circle.exp '' Icc α β

@[simp, grind =]
lemma mem_arcSet_iff {α β : ℝ} {z : Circle} :
    z ∈ arcSet α β ↔ ∃ t ∈ Icc α β, Circle.exp t = z :=
  Iff.rfl

/-- For `β - α < 2π` (so the interval is strictly shorter than a full turn), `Circle.exp`
induces a homeomorphism from `Set.Icc α β` onto `arcSet α β`. -/
noncomputable def arcHomeomorphIcc (α β : ℝ) (h2pi : β - α < 2 * Real.pi) :
    Icc α β ≃ₜ arcSet α β :=
  let : CompactSpace (Icc α β) := isCompact_iff_compactSpace.mp isCompact_Icc
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun t : Icc α β ↦ (⟨Circle.exp t.1, t.1, t.2, rfl⟩ : arcSet α β))
    ⟨fun t₁ t₂ heq ↦ Subtype.ext (Circle.exp_injOn_Ico (a := α) (b := α + 2 * Real.pi)
        (by simp) ⟨t₁.2.1, by linarith [t₁.2.2]⟩ ⟨t₂.2.1, by linarith [t₂.2.2]⟩
        (congrArg Subtype.val heq)),
      fun ⟨_, t, ht, rfl⟩ ↦ ⟨⟨t, ht⟩, rfl⟩⟩)
    (Circle.exp.continuous.comp continuous_subtype_val |>.subtype_mk _)

/-- The quadratic ALR-map on a closed arc `arcSet α β` (`α < β`, `β - α < 2π`), obtained by
conjugating `intervalQuadALR α β h0` by `arcHomeomorphIcc`. -/
noncomputable def arcQuadALR (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi) :
    arcSet α β → arcSet α β :=
  let h := arcHomeomorphIcc α β h2pi
  h ∘ intervalQuadALR α β h0 ∘ h.symm

lemma arcQuadALR_def (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi) :
    arcQuadALR α β h0 h2pi =
      arcHomeomorphIcc α β h2pi ∘ intervalQuadALR α β h0 ∘
        (arcHomeomorphIcc α β h2pi).symm :=
  rfl

@[simp]
lemma arcQuadALR_apply (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi)
    (z : arcSet α β) :
    arcQuadALR α β h0 h2pi z =
      arcHomeomorphIcc α β h2pi
        (intervalQuadALR α β h0 ((arcHomeomorphIcc α β h2pi).symm z)) :=
  rfl

/-- `arcQuadALR α β` is an `IsALRMap` on `arcSet α β`. -/
theorem isALRMap_arcQuadALR (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi) :
    IsALRMap (arcQuadALR α β h0 h2pi) :=
  (isALRMap_conj_iff (arcHomeomorphIcc α β h2pi)).mpr (isALRMap_intervalQuadALR α β h0)

theorem fixedPoints_arcQuadALR (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi) :
    fixedPoints (arcQuadALR α β h0 h2pi) =
      {⟨Circle.exp α, α, left_mem_Icc.mpr h0.le, rfl⟩,
       ⟨Circle.exp β, β, right_mem_Icc.mpr h0.le, rfl⟩} := by
  dsimp only [arcQuadALR]
  rw [fixedPoints_conj, fixedPoints_intervalQuadALR α β h0]
  ext y
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, rfl⟩ <;> [left; right] <;> rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨α, left_mem_Icc.mpr h0.le⟩, Or.inl rfl, rfl⟩
    · exact ⟨⟨β, right_mem_Icc.mpr h0.le⟩, Or.inr rfl, rfl⟩

/-- Gluing `arcQuadALR α β` on `arcSet α β` with the identity on the complementary closed arc
`arcSet β (α + 2 * π)` gives an ALR-map on all of `Circle`. -/
noncomputable def circleArcQuadALR (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi) :
    Circle → Circle :=
  let X_fam : Fin 2 → Set Circle := ![arcSet α β, arcSet β (α + 2 * Real.pi)]
  let φ_fam : ∀ i : Fin 2, X_fam i → X_fam i := fun
    | 0 => arcQuadALR α β h0 h2pi
    | 1 => id
  have hcov : (⋃ i, X_fam i) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    let m : ℤ := ⌊(θ - α) / (2 * Real.pi)⌋
    have hm1 : 0 ≤ θ - α - (m : ℝ) * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - α) / (2 * Real.pi)))
      linarith
    have hm2 : θ - α - (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - α) / (2 * Real.pi)))
      linarith
    have hθ' : Circle.exp (θ - m * (2 * Real.pi)) = Circle.exp θ := by
      rw [Circle.exp_eq_exp]
      exact ⟨-m, by push_cast; ring⟩
    rcases le_or_gt (θ - m * (2 * Real.pi)) β with hle | hgt
    · exact ⟨0, θ - m * (2 * Real.pi), ⟨by linarith, hle⟩, hθ'⟩
    · exact ⟨1, θ - m * (2 * Real.pi), ⟨hgt.le, by linarith⟩, hθ'⟩
  let e : (⋃ i, X_fam i) ≃ₜ Circle :=
    (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle)
  e ∘ gluedMap X_fam φ_fam ∘ e.symm

/-- `circleArcQuadALR α β` is an `IsALRMap` on `Circle`. -/
theorem isALRMap_circleArcQuadALR (α β : ℝ) (h0 : α < β) (h2pi : β - α < 2 * Real.pi) :
    IsALRMap (circleArcQuadALR α β h0 h2pi) := by
  dsimp only [circleArcQuadALR]
  let X_fam : Fin 2 → Set Circle := ![arcSet α β, arcSet β (α + 2 * Real.pi)]
  let φ_fam : ∀ i : Fin 2, X_fam i → X_fam i := fun
    | 0 => arcQuadALR α β h0 h2pi
    | 1 => id
  have hcov : (⋃ i, X_fam i) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    let m : ℤ := ⌊(θ - α) / (2 * Real.pi)⌋
    have hm1 : 0 ≤ θ - α - (m : ℝ) * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - α) / (2 * Real.pi)))
      linarith
    have hm2 : θ - α - (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - α) / (2 * Real.pi)))
      linarith
    have hθ' : Circle.exp (θ - m * (2 * Real.pi)) = Circle.exp θ := by
      rw [Circle.exp_eq_exp]
      exact ⟨-m, by push_cast; ring⟩
    rcases le_or_gt (θ - m * (2 * Real.pi)) β with hle | hgt
    · exact ⟨0, θ - m * (2 * Real.pi), ⟨by linarith, hle⟩, hθ'⟩
    · exact ⟨1, θ - m * (2 * Real.pi), ⟨hgt.le, by linarith⟩, hθ'⟩
  have hcl : ∀ i : Fin 2, IsClosed (((↑) : ⋃ k, X_fam k → Circle) ⁻¹' X_fam i) := by
    intro i
    fin_cases i <;> exact (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
      continuous_subtype_val
  have hatt : ∀ i : Fin 2, IsAttractingMap (φ_fam i) := by
    intro i
    fin_cases i
    · exact (isALRMap_arcQuadALR α β h0 h2pi).isAttractingMap
    · exact isAttractingMap_id
  have hinter : ∀ i j : Fin 2, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := by
    have hmem_end : ∀ x, x ∈ arcSet α β → x ∈ arcSet β (α + 2 * Real.pi) →
        x = Circle.exp α ∨ x = Circle.exp β := by
      rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, ht₂_eq⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ht₂_eq.symm
      have hk_gt : -2 < (k : ℝ) := by
        have hdiff : -(2 * Real.pi) ≤ t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
        have hmul : -(2 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          linarith [Real.two_pi_pos]
        exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hmul
      have hk_lt : (k : ℝ) < 1 := by
        have hdiff : t₁ - t₂ ≤ 0 := by linarith [ht₁.2, ht₂.1]
        have hmul : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          linarith [Real.two_pi_pos]
        exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hmul
      have hk01 : k = 0 ∨ k = -1 := by
        have h1 : (-2 : ℤ) < k := by exact_mod_cast hk_gt
        have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
        omega
      rcases hk01 with rfl | rfl
      · have ht_eq : t₁ = β := by
          have : t₁ = t₂ := by simpa using hk
          linarith [ht₁.2, ht₂.1]
        right; rw [ht_eq]
      · have ht_eq : t₁ = α := by
          have : t₁ = t₂ - 2 * Real.pi := by
            rw [Int.cast_neg, Int.cast_one] at hk
            linarith
          linarith [ht₁.1, ht₂.2]
        left; rw [ht_eq]
    intro i j hij x hi hj
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · refine ⟨?_, rfl⟩
      change (⟨x, hi⟩ : arcSet α β) ∈ fixedPoints (arcQuadALR α β h0 h2pi)
      rw [fixedPoints_arcQuadALR]
      rcases hmem_end x hi hj with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · refine ⟨rfl, ?_⟩
      change (⟨x, hj⟩ : arcSet α β) ∈ fixedPoints (arcQuadALR α β h0 h2pi)
      rw [fixedPoints_arcQuadALR]
      rcases hmem_end x hj hi with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · exact False.elim (hij rfl)
  have halr := isALRMap_gluedMap_of_finite_isClosed X_fam φ_fam hcl hatt hinter (i₀ := 0)
    (isALRMap_arcQuadALR α β h0 h2pi).hasLocalRepellor
  let e : (⋃ i, X_fam i) ≃ₜ Circle :=
    (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle)
  exact (isALRMap_conj_iff e).mpr halr

/-- The full-circle ALR-map corresponding to the degenerate endpoint case `α = β` (`L = 2π`),
mapping `Circle.exp (α + u)` (`u ∈ [0, 2π)`) to `Circle.exp (α + u^2 / (2π))` and fixing only
`Circle.exp α`. -/
noncomputable def circleFullALR (α : ℝ) : Circle → Circle :=
  fun z ↦
    let u := Circle.angleDiff (Circle.exp α) z
    Circle.exp (α + u ^ 2 / (2 * Real.pi))

lemma circleFullALR_exp_add (α u : ℝ) (hu0 : 0 ≤ u) (hu2 : u < 2 * Real.pi) :
    circleFullALR α (Circle.exp (α + u)) = Circle.exp (α + u ^ 2 / (2 * Real.pi)) := by
  have had : Circle.angleDiff (Circle.exp α) (Circle.exp (α + u)) = u := by
    have hmul : Circle.exp u * Circle.exp α = Circle.exp (α + u) := by
      rw [← Circle.exp_add, add_comm u α]
    have heq : Circle.exp (Circle.angleDiff (Circle.exp α) (Circle.exp (α + u))) = Circle.exp u :=
      mul_right_cancel (Circle.exp_angleDiff_mul.trans hmul.symm)
    exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩ ⟨hu0, hu2⟩ heq
  dsimp only [circleFullALR]
  rw [had]

@[simp]
lemma circleFullALR_self (α : ℝ) : circleFullALR α (Circle.exp α) = Circle.exp α := by
  have := circleFullALR_exp_add α 0 le_rfl Real.two_pi_pos
  simpa using this

private lemma continuous_circleFullALR (α : ℝ) : Continuous (circleFullALR α) := by
  let q : Icc (0 : ℝ) (2 * Real.pi) → Circle :=
    fun u ↦ Circle.exp (α + u.1)
  have hq_cont : Continuous q :=
    Circle.exp.continuous.comp (continuous_const.add continuous_subtype_val)
  have hq_surj : Surjective q := by
    intro z
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
    let m : ℤ := ⌊(θ - α) / (2 * Real.pi)⌋
    have hm1 : 0 ≤ θ - α - (m : ℝ) * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - α) / (2 * Real.pi)))
      linarith
    have hm2 : θ - α - (m : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - α) / (2 * Real.pi)))
      linarith
    refine ⟨⟨θ - α - m * (2 * Real.pi), hm1, hm2⟩, ?_⟩
    rw [← hθ, Circle.exp_eq_exp]
    exact ⟨-m, by push_cast; ring⟩
  have hcomp_space : CompactSpace (Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hquot : IsQuotientMap q := Topology.IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  rw [hquot.continuous_iff]
  have heq : circleFullALR α ∘ q = fun u : Icc (0 : ℝ) (2 * Real.pi) ↦
      Circle.exp (α + u.1 ^ 2 / (2 * Real.pi)) := by
    ext1 u
    rcases lt_or_eq_of_le u.2.2 with hu2 | hu2
    · exact circleFullALR_exp_add α u.1 u.2.1 hu2
    · have hq_eq : q u = Circle.exp α := by
        simp only [q, hu2, Circle.exp_add, Circle.exp_two_pi, mul_one]
      have h2pi_ne : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
      simp only [comp_apply, hq_eq, circleFullALR_self, hu2, sq, mul_div_cancel_right₀ _ h2pi_ne,
        Circle.exp_add, Circle.exp_two_pi, mul_one]
  rw [heq]
  exact Circle.exp.continuous.comp
    (continuous_const.add ((continuous_subtype_val.pow 2).div_const _))

private lemma circleFullALR_iterate_exp_add (α u : ℝ) (hu0 : 0 ≤ u) (hu2 : u < 2 * Real.pi)
    (n : ℕ) :
    (circleFullALR α)^[n] (Circle.exp (α + u)) =
      Circle.exp (α + 2 * Real.pi * (u / (2 * Real.pi)) ^ (2 ^ n)) := by
  induction n with
  | zero =>
    simp only [iterate_zero, id_eq, pow_zero, pow_one]
    have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    congr 1; field_simp [h2pi]
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    have hpow_nonneg : 0 ≤ (u / (2 * Real.pi)) ^ (2 ^ n) :=
      pow_nonneg (div_nonneg hu0 Real.two_pi_pos.le) _
    have hpow_lt_one : (u / (2 * Real.pi)) ^ (2 ^ n) < 1 :=
      pow_lt_one₀ (div_nonneg hu0 Real.two_pi_pos.le) ((div_lt_one Real.two_pi_pos).mpr hu2)
        (by positivity)
    rw [circleFullALR_exp_add α _ (mul_nonneg Real.two_pi_pos.le hpow_nonneg)
      (mul_lt_of_lt_one_right Real.two_pi_pos hpow_lt_one)]
    have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    congr 1
    calc
      α + (2 * Real.pi * (u / (2 * Real.pi)) ^ 2 ^ n) ^ 2 / (2 * Real.pi) =
          α + 2 * Real.pi * ((u / (2 * Real.pi)) ^ 2 ^ n) ^ 2 := by field_simp [h2pi]
      _ = α + 2 * Real.pi * (u / (2 * Real.pi)) ^ (2 ^ n * 2) := by rw [← pow_mul]
      _ = α + 2 * Real.pi * (u / (2 * Real.pi)) ^ 2 ^ (n + 1) := by rw [pow_succ]

/-- The fixed-point set of `circleFullALR α` is `{Circle.exp α}`. -/
theorem fixedPoints_circleFullALR (α : ℝ) :
    fixedPoints (circleFullALR α) = {Circle.exp α} := by
  ext z
  simp only [mem_fixedPoints_iff, mem_singleton_iff]
  constructor
  · intro hz
    let u := Circle.angleDiff (Circle.exp α) z
    have hu0 : 0 ≤ u := Circle.angleDiff_nonneg _ _
    have hu2 : u < 2 * Real.pi := Circle.angleDiff_lt_two_pi _ _
    have hz_eq : Circle.exp (α + u) = z := by
      rw [Circle.exp_add, mul_comm (Circle.exp α)]
      exact Circle.exp_angleDiff_mul
    have hfix : Circle.exp (α + u ^ 2 / (2 * Real.pi)) = Circle.exp (α + u) := by
      calc
        Circle.exp (α + u ^ 2 / (2 * Real.pi)) = circleFullALR α (Circle.exp (α + u)) :=
          (circleFullALR_exp_add α u hu0 hu2).symm
        _ = z := by rw [hz_eq, hz]
        _ = Circle.exp (α + u) := hz_eq.symm
    have h0' : 0 ≤ u ^ 2 / (2 * Real.pi) := div_nonneg (sq_nonneg u) Real.two_pi_pos.le
    have h2' : u ^ 2 / (2 * Real.pi) < 2 * Real.pi := by
      rw [div_lt_iff₀ Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    have hinj := Circle.exp_injOn_Ico (a := α) (b := α + 2 * Real.pi) (by simp)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hfix
    have hsq : u ^ 2 = u * (2 * Real.pi) := (div_eq_iff Real.two_pi_pos.ne').mp (by linarith)
    have hu0_eq : u = 0 := by nlinarith
    rw [← hz_eq, hu0_eq, add_zero]
  · rintro rfl
    exact circleFullALR_self α

/-- `circleFullALR α` is an `IsALRMap` on `Circle`. -/
theorem isALRMap_circleFullALR (α : ℝ) : IsALRMap (circleFullALR α) := by
  refine ⟨⟨continuous_circleFullALR α, fun z ↦ ⟨Circle.exp α, ?_, ?_⟩⟩, ?_⟩
  · rw [fixedPoints_circleFullALR]; exact rfl
  · let u := Circle.angleDiff (Circle.exp α) z
    have hu0 : 0 ≤ u := Circle.angleDiff_nonneg _ _
    have hu2 : u < 2 * Real.pi := Circle.angleDiff_lt_two_pi _ _
    have hz_eq : Circle.exp (α + u) = z := by
      rw [Circle.exp_add, mul_comm (Circle.exp α)]
      exact Circle.exp_angleDiff_mul
    rw [← hz_eq]
    simp_rw [circleFullALR_iterate_exp_add α u hu0 hu2]
    have hlim_pow : Tendsto (fun n : ℕ ↦ (u / (2 * Real.pi)) ^ (2 ^ n)) atTop (𝓝 0) := by
      have hr0 : 0 ≤ u / (2 * Real.pi) := div_nonneg hu0 Real.two_pi_pos.le
      have hr1 : u / (2 * Real.pi) < 1 := (div_lt_one Real.two_pi_pos).mpr hu2
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have harg_tend : Tendsto (fun n : ℕ ↦ α + 2 * Real.pi * (u / (2 * Real.pi)) ^ (2 ^ n))
        atTop (𝓝 (α + 2 * Real.pi * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_pow)
    have hcomp := (Circle.exp.continuous.tendsto (α + 2 * Real.pi * 0)).comp harg_tend
    change Tendsto (fun n ↦ Circle.exp (α + 2 * Real.pi * (u / (2 * Real.pi)) ^ 2 ^ n)) atTop
      (𝓝 (Circle.exp (α + 2 * Real.pi * 0))) at hcomp
    simpa only [mul_zero, add_zero] using hcomp
  · let u_seq : ℕ → ℝ := fun n ↦ (2 * Real.pi) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n)
    have hu_bounds : ∀ n : ℕ, 0 < u_seq n ∧ u_seq n < 2 * Real.pi := by
      intro n
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      have h12_lt_1 : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n) < 1 :=
        Real.rpow_lt_one (by positivity) (by norm_num) hpow_pos
      have h12_pos : 0 < (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n) := Real.rpow_pos_of_pos (by norm_num) _
      exact ⟨mul_pos Real.two_pi_pos h12_pos, mul_lt_of_lt_one_right Real.two_pi_pos h12_lt_1⟩
    let x : ℕ → Circle := fun n ↦ Circle.exp (α + u_seq n)
    refine ⟨Circle.exp α, x, ?_, ?_, ?_, ?_⟩
    · rw [fixedPoints_circleFullALR]; exact rfl
    · have hexp_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hrpow_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 1) := by
        have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) ^ t) :=
          Real.continuous_const_rpow (by norm_num)
        have h1 := (hcont.tendsto 0).comp hexp_tend
        change Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n)) atTop
          (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ))) at h1
        simpa only [Real.rpow_zero] using h1
      have hu_tend : Tendsto u_seq atTop (𝓝 (2 * Real.pi)) := by
        have h1 := (tendsto_const_nhds (x := (2 * Real.pi))).mul hrpow_tend
        simpa only [mul_one] using h1
      have hx_tend : Tendsto x atTop (𝓝 (Circle.exp (α + 2 * Real.pi))) :=
        (Circle.exp.continuous.tendsto _).comp (tendsto_const_nhds.add hu_tend)
      simpa [Circle.exp_add_two_pi] using hx_tend
    · intro hfix
      rw [fixedPoints_circleFullALR, mem_singleton_iff] at hfix
      have h0 : u_seq 0 = 0 := by
        have hinj := Circle.exp_injOn_Ico (a := α) (b := α + 2 * Real.pi) (by simp)
          ⟨by linarith [(hu_bounds 0).1], by linarith [(hu_bounds 0).2]⟩
          ⟨le_rfl, by linarith [Real.two_pi_pos]⟩ hfix
        linarith
      linarith [(hu_bounds 0).1]
    · intro n
      dsimp only [x]
      rw [circleFullALR_exp_add α (u_seq (n + 1)) (hu_bounds (n + 1)).1.le (hu_bounds (n + 1)).2]
      congr 2
      have hsq : (u_seq (n + 1)) ^ 2 = (2 * Real.pi) * u_seq n := by
        dsimp only [u_seq]
        have h12 : ((1 / 2 : ℝ) ^ (n + 1) : ℝ) * 2 = (1 / 2 : ℝ) ^ n := by
          rw [pow_succ]; ring
        have hrpow2 : ((1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (n + 1))) ^ 2 =
            (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ)) := by
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (n + 1))) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        calc
          (2 * Real.pi * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (n + 1))) ^ 2 =
              (2 * Real.pi) ^ 2 * ((1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (n + 1))) ^ 2 := by ring
          _ = (2 * Real.pi) ^ 2 * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ)) := by
            rw [hrpow2]
          _ = (2 * Real.pi) ^ 2 * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n) := by rw [h12]
          _ = 2 * Real.pi * (2 * Real.pi * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ n)) := by ring
      rw [hsq, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- The continuous bijection `θ ↦ Circle.exp θ` from `Set.Ico 0 (2 * π)` onto `Circle` is NOT a
homeomorphism (`Set.Ico 0 (2 * π)` is non-compact whereas `Circle` is compact). -/
theorem not_isHomeomorph_circleExp_Ico :
    ∃ h : Ico (0 : ℝ) (2 * Real.pi) → Circle,
      Continuous h ∧ Bijective h ∧
        ¬ ∃ g : Circle → Ico (0 : ℝ) (2 * Real.pi),
            Continuous g ∧ LeftInverse g h ∧ RightInverse g h := by
  let h : Ico (0 : ℝ) (2 * Real.pi) → Circle := fun θ ↦ Circle.exp θ.1
  have hc : Continuous h := Circle.exp.continuous.comp continuous_subtype_val
  have hinj : Injective h := fun θ₁ θ₂ heq ↦
    Subtype.ext (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) θ₁.2 θ₂.2 heq)
  have hsurj : Surjective h := by
    intro z
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
    let m : ℤ := ⌊θ / (2 * Real.pi)⌋
    refine ⟨⟨θ - m * (2 * Real.pi), ?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
      linarith
    · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      linarith
    · rw [← hθ, Circle.exp_eq_exp]
      exact ⟨-m, by push_cast; ring⟩
  refine ⟨h, hc, ⟨hinj, hsurj⟩, ?_⟩
  rintro ⟨g, hg_cont, hleft, _⟩
  have himg : range g = univ := by
    ext x
    simp only [mem_range, mem_univ, iff_true]
    exact ⟨h x, hleft x⟩
  have hcomp_range : IsCompact (range g) := by
    rw [← image_univ]
    exact isCompact_univ.image hg_cont
  rw [himg] at hcomp_range
  have hcomp_Ico : IsCompact (Ico (0 : ℝ) (2 * Real.pi)) := by
    have : (Subtype.val '' (univ : Set (Ico (0 : ℝ) (2 * Real.pi)))) = Ico 0 (2 * Real.pi) := by
      simp only [image_univ, Subtype.range_coe_subtype]
      rfl
    rw [← this]
    exact hcomp_range.image continuous_subtype_val
  exact not_lt.mpr (isClosed_Ico_iff.mp hcomp_Ico.isClosed) Real.two_pi_pos

end CircleArcALR

/-! ### Example 3.13: Closed Unit Disc `B(0, 1) ⊂ ℂ` and Topological Closed Balls -/

section UnitDiscALR

/-- Lower semicircle boundary point `a(x + iy) = x - i √(1 - x^2)` on `ℂ`. -/
noncomputable def discLower (z : ℂ) : ℂ :=
  ⟨z.re, -Real.sqrt (1 - z.re ^ 2)⟩

/-- Upper semicircle boundary point `b(x + iy) = x + i √(1 - x^2)` on `ℂ`. -/
noncomputable def discUpper (z : ℂ) : ℂ :=
  ⟨z.re, Real.sqrt (1 - z.re ^ 2)⟩

@[simp] lemma discLower_re (z : ℂ) : (discLower z).re = z.re := rfl
@[simp] lemma discLower_im (z : ℂ) : (discLower z).im = -Real.sqrt (1 - z.re ^ 2) := rfl
@[simp] lemma discUpper_re (z : ℂ) : (discUpper z).re = z.re := rfl
@[simp] lemma discUpper_im (z : ℂ) : (discUpper z).im = Real.sqrt (1 - z.re ^ 2) := rfl

/-- `discLower` is continuous on `ℂ`. -/
theorem continuous_discLower : Continuous discLower :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk
      (Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_re.pow 2))).neg)).congr
    fun _ ↦ Complex.ext rfl rfl

/-- `discUpper` is continuous on `ℂ`. -/
theorem continuous_discUpper : Continuous discUpper :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk
      (Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_re.pow 2))))).congr
    fun _ ↦ Complex.ext rfl rfl

lemma re_sq_add_im_sq_le_one {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hz
  have hsq : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  simpa [Complex.normSq_apply, sq] using hsq

lemma re_sq_add_im_sq_eq_one_iff (z : ℂ) :
    z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hz
    have hsq : Complex.normSq z = 1 := by
      rw [← Complex.sq_norm, hz, one_pow]
    simpa [Complex.normSq_apply, sq] using hsq
  · intro hz
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      simpa [Complex.normSq_apply, sq] using hz
    nlinarith [norm_nonneg z]

lemma im_bounds_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    -Real.sqrt (1 - z.re ^ 2) ≤ z.im ∧ z.im ≤ Real.sqrt (1 - z.re ^ 2) := by
  have hsq := re_sq_add_im_sq_le_one hz
  have him : z.im ^ 2 ≤ 1 - z.re ^ 2 := by linarith
  exact abs_le.mp (Real.abs_le_sqrt him)

/-- For `z ∈ closedBall 0 1`, `discLower z` lies on the unit circle `sphere 0 1`. -/
theorem discLower_mem_sphere {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    discLower z ∈ sphere (0 : ℂ) 1 := by
  rw [re_sq_add_im_sq_eq_one_iff]
  have h1 : 0 ≤ 1 - z.re ^ 2 := by linarith [re_sq_add_im_sq_le_one hz, sq_nonneg z.im]
  simp [Real.sq_sqrt h1]

/-- For `z ∈ closedBall 0 1`, `discUpper z` lies on the unit circle `sphere 0 1`. -/
theorem discUpper_mem_sphere {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    discUpper z ∈ sphere (0 : ℂ) 1 := by
  rw [re_sq_add_im_sq_eq_one_iff]
  have h1 : 0 ≤ 1 - z.re ^ 2 := by linarith [re_sq_add_im_sq_le_one hz, sq_nonneg z.im]
  simp [Real.sq_sqrt h1]

lemma discLower_sub_eq (z : ℂ) :
    z - discLower z = Complex.ofReal (z.im + Real.sqrt (1 - z.re ^ 2)) * Complex.I := by
  apply Complex.ext <;> simp

lemma discUpper_sub_discLower (z : ℂ) :
    discUpper z - discLower z = Complex.ofReal (2 * Real.sqrt (1 - z.re ^ 2)) * Complex.I := by
  apply Complex.ext <;> simp; ring

lemma norm_sub_discLower {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖z - discLower z‖ = z.im + Real.sqrt (1 - z.re ^ 2) := by
  rw [discLower_sub_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  linarith [(im_bounds_of_mem_closedBall hz).1]

lemma norm_discUpper_sub_discLower (z : ℂ) :
    ‖discUpper z - discLower z‖ = 2 * Real.sqrt (1 - z.re ^ 2) := by
  rw [discUpper_sub_discLower, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma norm_sub_div_le_one {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖(z - discLower z) / (discUpper z - discLower z)‖ ≤ 1 := by
  rw [norm_div, norm_sub_discLower hz, norm_discUpper_sub_discLower]
  have hb := im_bounds_of_mem_closedBall hz
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.re ^ 2)) with hs0 | hspos
  · rw [← hs0]; simp
  · rw [div_le_one (by linarith)]
    linarith [hb.2]

/-- The raw complex formula `φ(z) = ‖(z - a(z)) / (b(z) - a(z))‖ • (z - a(z)) + a(z)` for
Example 3.13 on `ℂ` (extended by `0 / 0 = 0` at `Re z = ±1`, where `φ(±1) = ±1`). -/
noncomputable def unitDiscALRRaw (z : ℂ) : ℂ :=
  ‖(z - discLower z) / (discUpper z - discLower z)‖ • (z - discLower z) + discLower z

lemma unitDiscALRRaw_re (z : ℂ) : (unitDiscALRRaw z).re = z.re := by
  simp [unitDiscALRRaw, Complex.real_smul]

lemma unitDiscALRRaw_im {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (unitDiscALRRaw z).im =
      ((z.im + Real.sqrt (1 - z.re ^ 2)) ^ 2 / (2 * Real.sqrt (1 - z.re ^ 2))) -
        Real.sqrt (1 - z.re ^ 2) := by
  simp only [unitDiscALRRaw, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, discLower_im,
    norm_div, norm_sub_discLower hz, norm_discUpper_sub_discLower]
  ring

lemma unitDiscALRRaw_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscALRRaw z ∈ closedBall (0 : ℂ) 1 := by
  have hre : (unitDiscALRRaw z).re = z.re := unitDiscALRRaw_re z
  have hb := im_bounds_of_mem_closedBall hz
  have him_lo : -Real.sqrt (1 - z.re ^ 2) ≤ (unitDiscALRRaw z).im := by
    rw [unitDiscALRRaw_im hz]
    have hnn : 0 ≤ (z.im + Real.sqrt (1 - z.re ^ 2)) ^ 2 / (2 * Real.sqrt (1 - z.re ^ 2)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have him_hi : (unitDiscALRRaw z).im ≤ Real.sqrt (1 - z.re ^ 2) := by
    rw [unitDiscALRRaw_im hz]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.re ^ 2)) with hs0 | hspos
    · rw [← hs0]; simp
    · have h1 : 0 ≤ z.im + Real.sqrt (1 - z.re ^ 2) := by linarith [hb.1]
      have h2 : z.im + Real.sqrt (1 - z.re ^ 2) ≤ 2 * Real.sqrt (1 - z.re ^ 2) := by linarith [hb.2]
      have hsq : (z.im + Real.sqrt (1 - z.re ^ 2)) ^ 2 ≤
          (2 * Real.sqrt (1 - z.re ^ 2)) ^ 2 := by nlinarith
      have hdiv : (z.im + Real.sqrt (1 - z.re ^ 2)) ^ 2 / (2 * Real.sqrt (1 - z.re ^ 2)) ≤
          2 * Real.sqrt (1 - z.re ^ 2) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  have him_sq : (unitDiscALRRaw z).im ^ 2 ≤ 1 - z.re ^ 2 := by
    have habs : |(unitDiscALRRaw z).im| ≤ Real.sqrt (1 - z.re ^ 2) := abs_le.mpr ⟨him_lo, him_hi⟩
    have h1 : 0 ≤ 1 - z.re ^ 2 := by linarith [re_sq_add_im_sq_le_one hz, sq_nonneg z.im]
    calc
      (unitDiscALRRaw z).im ^ 2 = |(unitDiscALRRaw z).im| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (1 - z.re ^ 2)) ^ 2 := by nlinarith [abs_nonneg (unitDiscALRRaw z).im]
      _ = 1 - z.re ^ 2 := Real.sq_sqrt h1
  rw [mem_closedBall_zero_iff]
  have hnorm_sq : ‖unitDiscALRRaw z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre]
    linarith
  nlinarith [norm_nonneg (unitDiscALRRaw z)]

lemma continuous_unitDiscALRRaw_on_closedBall :
    Continuous (fun z : closedBall (0 : ℂ) 1 ↦ unitDiscALRRaw z.1) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hne : discUpper z₀.1 - discLower z₀.1 ≠ 0
  · have hcont : ContinuousAt (fun z : ℂ ↦
        ‖(z - discLower z) / (discUpper z - discLower z)‖ • (z - discLower z) + discLower z)
        z₀.1 := by
      have hsub1 : Continuous (fun z : ℂ ↦ z - discLower z) :=
        continuous_id.sub continuous_discLower
      have hsub2 : Continuous (fun z : ℂ ↦ discUpper z - discLower z) :=
        continuous_discUpper.sub continuous_discLower
      have hdiv : ContinuousAt (fun z : ℂ ↦ (z - discLower z) / (discUpper z - discLower z)) z₀.1 :=
        hsub1.continuousAt.div hsub2.continuousAt hne
      exact ((hdiv.norm.smul hsub1.continuousAt).add continuous_discLower.continuousAt)
    exact hcont.comp continuous_subtype_val.continuousAt
  · push Not at hne
    have hs0 : Real.sqrt (1 - z₀.1.re ^ 2) = 0 := by
      have h0 : Complex.im (discUpper z₀.1 - discLower z₀.1) = Complex.im 0 :=
        congrArg Complex.im hne
      simp only [Complex.sub_im, discUpper_im, discLower_im, Complex.zero_im] at h0
      linarith
    have hz₀_eq_lower : z₀.1 = discLower z₀.1 := by
      have hb := im_bounds_of_mem_closedBall z₀.2
      have him0 : z₀.1.im = 0 := by linarith [hb.1, hb.2, hs0]
      apply Complex.ext
      · simp
      · simp [him0, hs0]
    have hval0 : unitDiscALRRaw z₀.1 = z₀.1 := by
      simp [unitDiscALRRaw, ← hz₀_eq_lower]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((continuous_id.sub continuous_discLower).continuousAt (x := z₀.1)) (ε / 2) (by linarith)
    obtain ⟨δ', hδ', hball'⟩ := Metric.continuousAt_iff.mp
      (continuous_discLower.continuousAt (x := z₀.1)) (ε / 2) (by linarith)
    refine ⟨min δ δ', lt_min hδ hδ', fun z hz ↦ ?_⟩
    have hz1 : dist z.1 z₀.1 < δ := lt_of_lt_of_le hz (min_le_left _ _)
    have hz2 : dist z.1 z₀.1 < δ' := lt_of_lt_of_le hz (min_le_right _ _)
    have hsub_lt : ‖z.1 - discLower z.1‖ < ε / 2 := by
      have := hball hz1
      simpa [dist_eq_norm, ← hz₀_eq_lower] using this
    have hlow_lt : ‖discLower z.1 - z₀.1‖ < ε / 2 := by
      have := hball' hz2
      simpa [dist_eq_norm, ← hz₀_eq_lower] using this
    have hratio : ‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ ≤ 1 :=
      norm_sub_div_le_one z.2
    rw [hval0, dist_eq_norm]
    calc
      ‖unitDiscALRRaw z.1 - z₀.1‖ =
          ‖‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ • (z.1 - discLower z.1) +
            (discLower z.1 - z₀.1)‖ := by
        simp only [unitDiscALRRaw]; congr 1; ring
      _ ≤ ‖‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ • (z.1 - discLower z.1)‖ +
            ‖discLower z.1 - z₀.1‖ := norm_add_le _ _
      _ = ‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ * ‖z.1 - discLower z.1‖ +
            ‖discLower z.1 - z₀.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ 1 * ‖z.1 - discLower z.1‖ + ‖discLower z.1 - z₀.1‖ := by
        gcongr
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

/-- The Example 3.13 ALR-map `φ : B(0, 1) → B(0, 1)` on the closed complex unit disc
`Metric.closedBall (0 : ℂ) 1`. -/
noncomputable def unitDiscALR : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨unitDiscALRRaw z.1, unitDiscALRRaw_mem_closedBall z.2⟩
  continuous_toFun := continuous_unitDiscALRRaw_on_closedBall.subtype_mk _

@[simp, grind =]
lemma unitDiscALR_apply_coe (z : closedBall (0 : ℂ) 1) :
    (unitDiscALR z : ℂ) = unitDiscALRRaw z.1 :=
  rfl

/-- `discLower` and `discUpper` are invariant under `unitDiscALR`. -/
theorem discLower_unitDiscALR (z : closedBall (0 : ℂ) 1) :
    discLower (unitDiscALR z : ℂ) = discLower z.1 := by
  have hre : (unitDiscALR z : ℂ).re = z.1.re := unitDiscALRRaw_re z.1
  apply Complex.ext
  · exact hre
  · simp only [discLower_im, hre]

theorem discUpper_unitDiscALR (z : closedBall (0 : ℂ) 1) :
    discUpper (unitDiscALR z : ℂ) = discUpper z.1 := by
  have hre : (unitDiscALR z : ℂ).re = z.1.re := unitDiscALRRaw_re z.1
  apply Complex.ext
  · exact hre
  · simp only [discUpper_im, hre]

/-- The fixed-point set of `unitDiscALR` is the unit circle `Metric.sphere (0 : ℂ) 1` inside
`Metric.closedBall (0 : ℂ) 1`. -/
theorem unitDiscALR_fixedPoints :
    fixedPoints (⇑unitDiscALR) = {z : closedBall (0 : ℂ) 1 | z.1 ∈ sphere (0 : ℂ) 1} := by
  ext z
  simp only [mem_fixedPoints_iff, Subtype.ext_iff, unitDiscALR_apply_coe, mem_ofPred_eq,
    re_sq_add_im_sq_eq_one_iff]
  have hb := im_bounds_of_mem_closedBall z.2
  have h1 : 0 ≤ 1 - z.1.re ^ 2 := by linarith [re_sq_add_im_sq_le_one z.2, sq_nonneg z.1.im]
  constructor
  · intro hz
    have him : (unitDiscALRRaw z.1).im = z.1.im := congrArg Complex.im hz
    rw [unitDiscALRRaw_im z.2] at him
    set s := Real.sqrt (1 - z.1.re ^ 2)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.1.re ^ 2)) with hs0 | hspos
    · have him0 : z.1.im = 0 := by linarith [hb.1, hb.2, hs0]
      have hs_sq : 1 - z.1.re ^ 2 = 0 := by
        calc
          1 - z.1.re ^ 2 = s ^ 2 := (Real.sq_sqrt h1).symm
          _ = 0 := by dsimp only [s]; rw [← hs0]; norm_num
      rw [him0, zero_pow two_ne_zero, add_zero]
      linarith
    · have hfac : (z.1.im + s) * (z.1.im - s) = 0 := by
        have hmul : (z.1.im + s) ^ 2 = (z.1.im + s) * (2 * s) :=
          (div_eq_iff (by linarith)).mp (by linarith)
        nlinarith
      rcases mul_eq_zero.mp hfac with h | h
      · have him_eq : z.1.im = -s := by linarith
        rw [him_eq, neg_sq, Real.sq_sqrt h1]; ring
      · have him_eq : z.1.im = s := by linarith
        rw [him_eq, Real.sq_sqrt h1]; ring
  · intro hz
    have hs_eq : Real.sqrt (1 - z.1.re ^ 2) = |z.1.im| := by
      have : 1 - z.1.re ^ 2 = z.1.im ^ 2 := by linarith
      rw [this, Real.sqrt_sq_eq_abs]
    apply Complex.ext
    · exact unitDiscALRRaw_re z.1
    · rw [unitDiscALRRaw_im z.2, hs_eq]
      rcases le_or_gt 0 z.1.im with him | him
      · rw [abs_of_nonneg him]
        rcases eq_or_lt_of_le him with h0 | hpos
        · simp [← h0]
        · field_simp [hpos.ne']; ring
      · rw [abs_of_neg him]
        have hneg : z.1.im + -z.1.im = 0 := add_neg_cancel _
        rw [hneg, zero_pow two_ne_zero, zero_div, zero_sub, neg_neg]

/-- For `‖z‖ < 1`, every step strictly decreases `‖z - discLower z‖`. -/
theorem norm_unitDiscALR_sub_discLower_lt {z : closedBall (0 : ℂ) 1} (hz : z.1 ∈ ball (0 : ℂ) 1) :
    ‖(unitDiscALR z : ℂ) - discLower z.1‖ < ‖z.1 - discLower z.1‖ := by
  rw [mem_ball_zero_iff] at hz
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 < 1 := by
    have hns : Complex.normSq z.1 < 1 := by
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg z.1]
    simpa [Complex.normSq_apply, sq] using hns
  have hs_pos : 0 < Real.sqrt (1 - z.1.re ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [sq_nonneg z.1.im])
  have habs_lt : |z.1.im| < Real.sqrt (1 - z.1.re ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have hb_lt := abs_lt.mp habs_lt
  have hnum_pos : 0 < ‖z.1 - discLower z.1‖ := by
    rw [norm_sub_discLower z.2]; linarith [hb_lt.1]
  have hrat_lt : ‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ < 1 := by
    rw [norm_div, norm_sub_discLower z.2, norm_discUpper_sub_discLower, div_lt_one (by linarith)]
    linarith [hb_lt.2]
  have heq : (unitDiscALR z : ℂ) - discLower z.1 =
      ‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ • (z.1 - discLower z.1) := by
    simp [unitDiscALR, unitDiscALRRaw]
  rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith

/-- Exact iterate formula for `unitDiscALR` on `closedBall (0 : ℂ) 1`: for every `n : ℕ`,
`unitDiscALR^[n] z = |(z - a(z))/(b(z) - a(z))|^(2^n - 1) • (z - a(z)) + a(z)`. -/
theorem unitDiscALR_iterate_apply (z : closedBall (0 : ℂ) 1) (n : ℕ) :
    ((⇑unitDiscALR)^[n] z : ℂ) =
      (‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖ ^ (2 ^ n - 1)) •
        (z.1 - discLower z.1) + discLower z.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', unitDiscALR_apply_coe]
    let w := (⇑unitDiscALR)^[n] z
    have hre : w.1.re = z.1.re := by
      have hre_eq := congrArg Complex.re ih
      rw [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_re, discLower_re] at hre_eq
      linarith
    have hlow : discLower w.1 = discLower z.1 := by
      apply Complex.ext <;> simp [hre]
    have hup : discUpper w.1 = discUpper z.1 := by
      apply Complex.ext <;> simp [hre]
    set r : ℝ := ‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hw_sub : w.1 - discLower z.1 = (r ^ (2 ^ n - 1)) • (z.1 - discLower z.1) := by
      rw [ih]; ring
    have hw_rat : ‖(w.1 - discLower w.1) / (discUpper w.1 - discLower w.1)‖ =
        r ^ (2 ^ n) := by
      rw [hlow, hup, hw_sub, Complex.real_smul, mul_div_assoc, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_nn _)]
      have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      calc
        r ^ (2 ^ n - 1) * r = r ^ (2 ^ n - 1 + 1) := (pow_succ _ _).symm
        _ = r ^ (2 ^ n) := by rw [Nat.sub_add_cancel hpow_ge]
    change ‖(w.1 - discLower w.1) / (discUpper w.1 - discLower w.1)‖ • (w.1 - discLower w.1) +
        discLower w.1 =
      (r ^ (2 ^ (n + 1) - 1)) • (z.1 - discLower z.1) + discLower z.1
    rw [hw_rat, hlow, hw_sub, smul_smul, ← pow_add]
    have hpow_eq : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [hpow_eq]

/-- Discrepancy counterexample for the paper's line-339 exponent `2 * n - 1`: at `z = 0` and
`n = 3`, `(unitDiscALR^[3] 0 : ℂ) = -127/128 * I`, whereas using exponent `2 * 3 - 1 = 5` gives
`-31/32 * I ≠ -127/128 * I`. -/
theorem unitDiscALR_iterate_three_zero_ne :
    let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    ((⇑unitDiscALR)^[3] z₀ : ℂ) ≠
      (‖(z₀.1 - discLower z₀.1) / (discUpper z₀.1 - discLower z₀.1)‖ ^ (2 * 3 - 1)) •
        (z₀.1 - discLower z₀.1) + discLower z₀.1 := by
  intro z₀
  rw [unitDiscALR_iterate_apply]
  have hlow : discLower (0 : ℂ) = -Complex.I := by apply Complex.ext <;> simp
  have hup : discUpper (0 : ℂ) = Complex.I := by apply Complex.ext <;> simp
  have hrat : ‖((0 : ℂ) - discLower 0) / (discUpper 0 - discLower 0)‖ = 1 / 2 := by
    rw [hlow, hup, zero_sub, neg_neg]
    have hsub : Complex.I - (-Complex.I) = (2 : ℂ) * Complex.I := by ring
    rw [hsub, norm_div, Complex.norm_I, norm_mul, Complex.norm_I, mul_one]
    norm_num
  dsimp only [z₀]
  rw [hrat, hlow]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

/-- The backward inverse map on `closedBall (0 : ℂ) 1` used to show `unitDiscALR` is a
homeomorphism and to construct witnessing sequences for `discUpper z`. -/
noncomputable def unitDiscALRInvRaw (z : ℂ) : ℂ :=
  Real.sqrt ‖(z - discLower z) * (discUpper z - discLower z)‖ •
    (if discUpper z = discLower z then 0 else
      (discUpper z - discLower z) / ‖discUpper z - discLower z‖) + discLower z

lemma unitDiscALRInvRaw_re (z : ℂ) : (unitDiscALRInvRaw z).re = z.re := by
  dsimp only [unitDiscALRInvRaw]
  split_ifs <;> simp [Complex.real_smul]

lemma unitDiscALRInvRaw_im {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (unitDiscALRInvRaw z).im =
      Real.sqrt ((z.im + Real.sqrt (1 - z.re ^ 2)) * (2 * Real.sqrt (1 - z.re ^ 2))) -
        Real.sqrt (1 - z.re ^ 2) := by
  dsimp only [unitDiscALRInvRaw]
  have hb := im_bounds_of_mem_closedBall hz
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.re ^ 2)) with hs0 | hspos
  · have him0 : z.im = 0 := by linarith [hb.1, hb.2, hs0]
    have hEq : discUpper z = discLower z := by
      apply Complex.ext
      · simp
      · simp [← hs0]
    split_ifs
    · rw [smul_zero, zero_add, discLower_im, ← hs0, him0]; simp
  · have hne : discUpper z ≠ discLower z := by
      intro h
      have := congrArg Complex.im h
      simp only [discUpper_im, discLower_im] at this
      linarith
    split_ifs with heq
    · exact False.elim (hne heq)
    have hprod_norm : ‖(z - discLower z) * (discUpper z - discLower z)‖ =
        (z.im + Real.sqrt (1 - z.re ^ 2)) * (2 * Real.sqrt (1 - z.re ^ 2)) := by
      rw [norm_mul, norm_sub_discLower hz, norm_discUpper_sub_discLower]
    rw [hprod_norm, norm_discUpper_sub_discLower]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.div_ofReal_im, Complex.sub_im, discUpper_im,
      discLower_im]
    have h2s : 2 * Real.sqrt (1 - z.re ^ 2) ≠ 0 := by linarith
    have heq : (Real.sqrt (1 - z.re ^ 2) - -Real.sqrt (1 - z.re ^ 2)) /
        (2 * Real.sqrt (1 - z.re ^ 2)) = 1 := by field_simp [h2s]; ring
    rw [heq, mul_one]; ring

lemma unitDiscALRInvRaw_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscALRInvRaw z ∈ closedBall (0 : ℂ) 1 := by
  have hre : (unitDiscALRInvRaw z).re = z.re := unitDiscALRInvRaw_re z
  have hb := im_bounds_of_mem_closedBall hz
  have him_lo : -Real.sqrt (1 - z.re ^ 2) ≤ (unitDiscALRInvRaw z).im := by
    rw [unitDiscALRInvRaw_im hz]
    linarith [Real.sqrt_nonneg ((z.im + Real.sqrt (1 - z.re ^ 2)) * (2 * Real.sqrt (1 - z.re ^ 2)))]
  have him_hi : (unitDiscALRInvRaw z).im ≤ Real.sqrt (1 - z.re ^ 2) := by
    rw [unitDiscALRInvRaw_im hz]
    have h1 : 0 ≤ z.im + Real.sqrt (1 - z.re ^ 2) := by linarith [hb.1]
    have h2 : z.im + Real.sqrt (1 - z.re ^ 2) ≤ 2 * Real.sqrt (1 - z.re ^ 2) := by linarith [hb.2]
    have hprod : (z.im + Real.sqrt (1 - z.re ^ 2)) * (2 * Real.sqrt (1 - z.re ^ 2)) ≤
        (2 * Real.sqrt (1 - z.re ^ 2)) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt ((z.im + Real.sqrt (1 - z.re ^ 2)) * (2 * Real.sqrt (1 - z.re ^ 2))) ≤
        2 * Real.sqrt (1 - z.re ^ 2) :=
      (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have him_sq : (unitDiscALRInvRaw z).im ^ 2 ≤ 1 - z.re ^ 2 := by
    have habs : |(unitDiscALRInvRaw z).im| ≤ Real.sqrt (1 - z.re ^ 2) := abs_le.mpr ⟨him_lo, him_hi⟩
    have h1 : 0 ≤ 1 - z.re ^ 2 := by linarith [re_sq_add_im_sq_le_one hz, sq_nonneg z.im]
    calc
      (unitDiscALRInvRaw z).im ^ 2 = |(unitDiscALRInvRaw z).im| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (1 - z.re ^ 2)) ^ 2 := by nlinarith [abs_nonneg (unitDiscALRInvRaw z).im]
      _ = 1 - z.re ^ 2 := Real.sq_sqrt h1
  rw [mem_closedBall_zero_iff]
  have hnorm_sq : ‖unitDiscALRInvRaw z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre]
    linarith
  nlinarith [norm_nonneg (unitDiscALRInvRaw z)]

/-- The inverse function of `unitDiscALR` on `closedBall (0 : ℂ) 1`. -/
noncomputable def unitDiscALRInv (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨unitDiscALRInvRaw z.1, unitDiscALRInvRaw_mem_closedBall z.2⟩

lemma unitDiscALR_leftInverse : LeftInverse unitDiscALRInv unitDiscALR := by
  intro z
  apply Subtype.ext
  apply Complex.ext
  · change (unitDiscALRInvRaw (unitDiscALRRaw z.1)).re = z.1.re
    rw [unitDiscALRInvRaw_re, unitDiscALRRaw_re]
  · change (unitDiscALRInvRaw (unitDiscALRRaw z.1)).im = z.1.im
    have hmem : unitDiscALRRaw z.1 ∈ closedBall (0 : ℂ) 1 := (unitDiscALR z).2
    rw [unitDiscALRInvRaw_im hmem, unitDiscALRRaw_re, unitDiscALRRaw_im z.2]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.1.re ^ 2)) with hs0 | hspos
    · have hb := im_bounds_of_mem_closedBall z.2
      have him0 : z.1.im = 0 := by linarith [hb.1, hb.2, hs0]
      simp [← hs0, him0]
    · set s := Real.sqrt (1 - z.1.re ^ 2)
      have hb := im_bounds_of_mem_closedBall z.2
      have hnn : 0 ≤ z.1.im + s := by linarith [hb.1]
      have h2s : 2 * s ≠ 0 := by linarith
      have hsimp : (z.1.im + s) ^ 2 / (2 * s) - s + s = (z.1.im + s) ^ 2 / (2 * s) := by ring
      rw [hsimp, div_mul_cancel₀ _ h2s, Real.sqrt_sq hnn]
      ring

lemma unitDiscALR_rightInverse : RightInverse unitDiscALRInv unitDiscALR := by
  intro z
  apply Subtype.ext
  apply Complex.ext
  · change (unitDiscALRRaw (unitDiscALRInvRaw z.1)).re = z.1.re
    rw [unitDiscALRRaw_re, unitDiscALRInvRaw_re]
  · change (unitDiscALRRaw (unitDiscALRInvRaw z.1)).im = z.1.im
    rw [unitDiscALRRaw_im (unitDiscALRInvRaw_mem_closedBall z.2), unitDiscALRInvRaw_re,
      unitDiscALRInvRaw_im z.2]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.1.re ^ 2)) with hs0 | hspos
    · have hb := im_bounds_of_mem_closedBall z.2
      have him0 : z.1.im = 0 := by linarith [hb.1, hb.2, hs0]
      simp [← hs0, him0]
    · set s := Real.sqrt (1 - z.1.re ^ 2)
      have hb := im_bounds_of_mem_closedBall z.2
      have hnn : 0 ≤ (z.1.im + s) * (2 * s) := mul_nonneg (by linarith [hb.1]) (by linarith)
      have h2s : 2 * s ≠ 0 := by linarith
      have hsimp : Real.sqrt ((z.1.im + s) * (2 * s)) - s + s =
          Real.sqrt ((z.1.im + s) * (2 * s)) := by ring
      rw [hsimp, Real.sq_sqrt hnn, mul_div_cancel_right₀ _ h2s]
      ring

/-- `unitDiscALR` is a homeomorphism from `Metric.closedBall (0 : ℂ) 1` onto itself. -/
noncomputable def unitDiscALRHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  let : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  unitDiscALR.continuous.homeoOfEquivCompactToT2
    (f := ⟨⇑unitDiscALR, unitDiscALRInv, unitDiscALR_leftInverse, unitDiscALR_rightInverse⟩)

theorem bijective_unitDiscALR : Bijective (⇑unitDiscALR) :=
  unitDiscALRHomeomorph.bijective

/-- For every interior point `z` of the unit disc (`z.1 ∈ ball 0 1`), `discUpper z.1` is a local
repellor of `unitDiscALR` witnessed by the backward orbit `n ↦ unitDiscALRInv^[n] z`. -/
theorem isLocalRepellor_discUpper {z : closedBall (0 : ℂ) 1} (hz : z.1 ∈ ball (0 : ℂ) 1) :
    IsLocalRepellor (⇑unitDiscALR)
      ⟨discUpper z.1, sphere_subset_closedBall (discUpper_mem_sphere z.2)⟩ := by
  let b_pt : closedBall (0 : ℂ) 1 :=
    ⟨discUpper z.1, sphere_subset_closedBall (discUpper_mem_sphere z.2)⟩
  let seq : ℕ → closedBall (0 : ℂ) 1 := fun n ↦ unitDiscALRInv^[n] z
  have hre_seq : ∀ n : ℕ, (seq n).1.re = z.1.re := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [seq]
      rw [iterate_succ_apply']
      exact (unitDiscALRInvRaw_re (unitDiscALRInv^[n] z).1).trans ih
  have hz_norm : z.1.re ^ 2 + z.1.im ^ 2 < 1 := by
    rw [mem_ball_zero_iff] at hz
    have hns : Complex.normSq z.1 < 1 := by
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg z.1]
    simpa [Complex.normSq_apply, sq] using hns
  have hs_pos : 0 < Real.sqrt (1 - z.1.re ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [sq_nonneg z.1.im])
  have habs_lt : |z.1.im| < Real.sqrt (1 - z.1.re ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have hb_lt := abs_lt.mp habs_lt
  set s := Real.sqrt (1 - z.1.re ^ 2)
  have hstep : ∀ n : ℕ, ((seq (n + 1)).1.im + s) / (2 * s) =
      Real.sqrt (((seq n).1.im + s) / (2 * s)) := by
    intro n
    dsimp only [seq]
    rw [iterate_succ_apply']
    have hre_n : (unitDiscALRInv^[n] z).1.re = z.1.re := hre_seq n
    change ((unitDiscALRInvRaw (unitDiscALRInv^[n] z).1).im + s) / (2 * s) = _
    rw [unitDiscALRInvRaw_im (unitDiscALRInv^[n] z).2, hre_n]
    have h2s : 2 * s ≠ 0 := by linarith
    have hrhs : Real.sqrt (((unitDiscALRInv^[n] z).1.im + s) * (2 * s)) - s + s =
        Real.sqrt (((unitDiscALRInv^[n] z).1.im + s) * (2 * s)) := by ring
    rw [hrhs]
    have hsq : (Real.sqrt (((unitDiscALRInv^[n] z).1.im + s) * (2 * s)) / (2 * s)) ^ 2 =
        ((unitDiscALRInv^[n] z).1.im + s) / (2 * s) := by
      have hnn : 0 ≤ ((unitDiscALRInv^[n] z).1.im + s) * (2 * s) := by
        have hlo := (im_bounds_of_mem_closedBall (unitDiscALRInv^[n] z).2).1
        rw [hre_n] at hlo
        exact mul_nonneg (by linarith) (by linarith)
      rw [div_pow, Real.sq_sqrt hnn, sq]
      field_simp [h2s]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hratio_eq : ∀ n : ℕ, ((seq n).1.im + s) / (2 * s) =
      ((z.1.im + s) / (2 * s)) ^ ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hr_pos : 0 < (z.1.im + s) / (2 * s) := div_pos (by linarith [hb_lt.1]) (by linarith)
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      rw [hstep n, ih, Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le, pow_succ]
  refine ⟨seq, ?_, ?_, ?_, ?_⟩
  · rw [unitDiscALR_fixedPoints]
    exact discUpper_mem_sphere z.2
  · have htend_re : Tendsto (fun n : ℕ ↦ (seq n).1.re) atTop (𝓝 b_pt.1.re) := by
      simp_rw [hre_seq]
      exact tendsto_const_nhds
    have hexp_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hr_pos : 0 < (z.1.im + s) / (2 * s) := div_pos (by linarith [hb_lt.1]) (by linarith)
    have hcont : Continuous (fun t : ℝ ↦ ((z.1.im + s) / (2 * s)) ^ t) :=
      Real.continuous_const_rpow hr_pos.ne'
    have hrpow_tend : Tendsto (fun n : ℕ ↦ ((seq n).1.im + s) / (2 * s)) atTop (𝓝 1) := by
      simp_rw [hratio_eq]
      have h1 := (hcont.tendsto 0).comp hexp_tend
      change Tendsto (fun n : ℕ ↦ ((z.1.im + s) / (2 * s)) ^ ((1 / 2 : ℝ) ^ n)) atTop
        (𝓝 (((z.1.im + s) / (2 * s)) ^ (0 : ℝ))) at h1
      simpa only [Real.rpow_zero] using h1
    have htend_im : Tendsto (fun n : ℕ ↦ (seq n).1.im) atTop (𝓝 b_pt.1.im) := by
      have hmul := hrpow_tend.const_mul (2 * s)
      have heq : (fun n : ℕ ↦ (2 * s) * (((seq n).1.im + s) / (2 * s)) - s) =
          fun n ↦ (seq n).1.im := by
        ext1 n
        have h2s : 2 * s ≠ 0 := by linarith
        field_simp [h2s]
        ring
      have hsub := (hmul.sub_const s).congr (fun n ↦ congrFun heq n)
      change Tendsto (fun n : ℕ ↦ (seq n).1.im) atTop (𝓝 (2 * s * 1 - s)) at hsub
      have hlim : 2 * s * 1 - s = b_pt.1.im := by dsimp [b_pt]; ring
      rwa [hlim] at hsub
    have htend_pair : Tendsto (fun n : ℕ ↦ ((seq n).1.re, (seq n).1.im)) atTop
        (𝓝 (b_pt.1.re, b_pt.1.im)) :=
      htend_re.prodMk_nhds htend_im
    have htend_C : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝 b_pt.1) := by
      have hcomp := (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp htend_pair
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      apply Complex.ext <;> simp
    have htend_C' : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝 b_pt.1) := htend_C
    have hgoal : Tendsto seq atTop (𝓝 b_pt) := tendsto_subtype_rng.mpr htend_C'
    exact hgoal
  · intro hfix
    rw [unitDiscALR_fixedPoints, mem_ofPred_eq, mem_sphere_zero_iff_norm] at hfix
    change ‖z.1‖ = 1 at hfix
    rw [mem_ball_zero_iff] at hz
    linarith
  · intro n
    dsimp only [seq]
    rw [iterate_succ_apply']
    exact unitDiscALR_rightInverse (unitDiscALRInv^[n] z)

/-- `unitDiscALR` is an ALR-map on `Metric.closedBall (0 : ℂ) 1`. -/
theorem isALRMap_unitDiscALR : IsALRMap (⇑unitDiscALR) := by
  refine ⟨⟨unitDiscALR.continuous, fun z ↦ ?_⟩, ?_⟩
  · let a_pt : closedBall (0 : ℂ) 1 :=
      ⟨discLower z.1, sphere_subset_closedBall (discLower_mem_sphere z.2)⟩
    set r : ℝ := ‖(z.1 - discLower z.1) / (discUpper z.1 - discLower z.1)‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_le : r ≤ 1 := norm_sub_div_le_one z.2
    rcases eq_or_lt_of_le hr_le with hr1 | hr_lt
    · have hnorm_eq : ‖z.1 - discLower z.1‖ = ‖discUpper z.1 - discLower z.1‖ := by
        rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.1.re ^ 2)) with hs0 | hspos
        · have hb := im_bounds_of_mem_closedBall z.2
          have him0 : z.1.im = 0 := by linarith [hb.1, hb.2, hs0]
          rw [norm_sub_discLower z.2, norm_discUpper_sub_discLower, ← hs0, him0]; norm_num
        · have hden_pos : 0 < ‖discUpper z.1 - discLower z.1‖ := by
            rw [norm_discUpper_sub_discLower]; linarith
          have hr1' : ‖z.1 - discLower z.1‖ / ‖discUpper z.1 - discLower z.1‖ = 1 := by
            simpa only [r, norm_div] using hr1
          exact (div_eq_one_iff_eq hden_pos.ne').mp hr1'
      have hz_eq_up : z.1 = discUpper z.1 := by
        have him_eq : z.1.im = Real.sqrt (1 - z.1.re ^ 2) := by
          rw [norm_sub_discLower z.2, norm_discUpper_sub_discLower] at hnorm_eq
          linarith
        apply Complex.ext <;> simp [him_eq]
      have hz_fix : z ∈ fixedPoints (⇑unitDiscALR) := by
        rw [unitDiscALR_fixedPoints]
        change z.1 ∈ sphere (0 : ℂ) 1
        rw [hz_eq_up]
        exact discUpper_mem_sphere z.2
      refine ⟨z, hz_fix, ?_⟩
      have hconst : (fun n ↦ (⇑unitDiscALR)^[n] z) = fun _ ↦ z :=
        funext fun n ↦ (IsFixedPt.iterate hz_fix n).eq
      rw [hconst]
      exact tendsto_const_nhds
    · refine ⟨a_pt, ?_, ?_⟩
      · rw [unitDiscALR_fixedPoints]
        exact discLower_mem_sphere z.2
      · have hpow0 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
        have hexp_tend : Tendsto (fun n : ℕ ↦ 2 ^ n - 1) atTop atTop :=
          (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
        have hpow : Tendsto (fun n : ℕ ↦ r ^ (2 ^ n - 1)) atTop (𝓝 0) :=
          hpow0.comp hexp_tend
        have hsmul_tend : Tendsto (fun n : ℕ ↦
            (r ^ (2 ^ n - 1)) • (z.1 - discLower z.1) + discLower z.1) atTop
            (𝓝 ((0 : ℝ) • (z.1 - discLower z.1) + discLower z.1)) :=
          (hpow.smul tendsto_const_nhds).add tendsto_const_nhds
        have hC_tend : Tendsto (fun n : ℕ ↦ ((⇑unitDiscALR)^[n] z : ℂ)) atTop (𝓝 a_pt.1) := by
          simp_rw [unitDiscALR_iterate_apply]
          simpa only [zero_smul, zero_add] using hsmul_tend
        exact tendsto_subtype_rng.mpr hC_tend
  · let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hz₀ : z₀.1 ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    exact ⟨_, isLocalRepellor_discUpper hz₀⟩

/-- Every topological space homeomorphic to the closed unit disc `Metric.closedBall (0 : ℂ) 1`
admits an `IsALRMap` obtained by conjugating `unitDiscALR` (last remark of Example 3.13). -/
theorem exists_isALRMap_of_homeomorph_closedBall {Y : Type*} [TopologicalSpace Y]
    (h : closedBall (0 : ℂ) 1 ≃ₜ Y) :
    ∃ ψ : Y → Y, IsALRMap ψ :=
  ⟨h ∘ (⇑unitDiscALR) ∘ h.symm, (isALRMap_conj_iff h).mpr isALRMap_unitDiscALR⟩

end UnitDiscALR

end Papers.arxiv_2206_03244
