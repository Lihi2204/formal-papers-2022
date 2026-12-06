module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Note on the pinned distance
   problem over finite fields", arXiv:2208.07781, https://arxiv.org/abs/2208.07781v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.PinnedPillars

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.CharTwoSharpness
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Pinned Distance Counting, Averaging, and Main Proportion Bounds (`arXiv:2208.07781`)

This module formalizes the pinned distance counting arguments, finite-field Fourier bisector
calculation, averaging and pigeonhole lemmas, main pinned distance proportion theorem, and
single-pin insertion corollaries from Doowon Koh, *Note on the pinned distance problem over finite
fields* (`arXiv:2208.07781`), under standard Lean axioms.

## Main declarations

- **Paper distance sets and pinned counting function**:
  - `Papers.arxiv_2208_07781.distanceSet`, `Papers.arxiv_2208_07781.distanceSet_def`,
    `Papers.arxiv_2208_07781.mem_distanceSet_iff`,
    `Papers.arxiv_2208_07781.distanceSet_empty`,
    `Papers.arxiv_2208_07781.card_distanceSet_le_card`: algebraic distance set `Δ(E)`.
  - `Papers.arxiv_2208_07781.pinnedDistanceSet`,
    `Papers.arxiv_2208_07781.pinnedDistanceSet_def`,
    `Papers.arxiv_2208_07781.mem_pinnedDistanceSet_iff`,
    `Papers.arxiv_2208_07781.pinnedDistanceSet_empty`,
    `Papers.arxiv_2208_07781.pinnedDistanceSet_subset_distanceSet_insert`,
    `Papers.arxiv_2208_07781.card_pinnedDistanceSet_le_card_distanceSet_insert`,
    `Papers.arxiv_2208_07781.card_pinnedDistanceSet_le_card`: `y`-pinned distance set `Δ_y(E)`.
  - `Papers.arxiv_2208_07781.pinnedCount`, `Papers.arxiv_2208_07781.pinnedCount_def`,
    `Papers.arxiv_2208_07781.pinnedCount_empty`,
    `Papers.arxiv_2208_07781.pinnedCount_eq_card_filter`,
    `Papers.arxiv_2208_07781.pinnedCount_pos_iff`,
    `Papers.arxiv_2208_07781.sum_pinnedCount_pinnedDistanceSet_eq_card`,
    `Papers.arxiv_2208_07781.sum_pinnedCount_eq_card`: `y`-pinned multiplicity `ν_y(t)`.
- **Cauchy–Schwarz lower bounds and second-moment decomposition**:
  - `Papers.arxiv_2208_07781.sum_pinnedCount_sq_ge_card_nat`,
    `Papers.arxiv_2208_07781.sum_pinnedCount_sq_ge_card`,
    `Papers.arxiv_2208_07781.card_sq_le_card_pinnedDistanceSet_mul_sum_pinnedCount_sq`,
    `Papers.arxiv_2208_07781.card_pinnedDistanceSet_ge_div_sum_pinnedCount_sq`.
  - `Papers.arxiv_2208_07781.sum_pinnedCount_sq_eq_card_filter`,
    `Papers.arxiv_2208_07781.avg_sum_pinnedCount_sq_eq_add_offDiag`.
- **Bisector hyperplane Fourier orthogonality and key lemmas**:
  - `Papers.arxiv_2208_07781.addChar_mul_quadNormSq_sub_eq`,
    `Papers.arxiv_2208_07781.sum_addChar_bisector_ne_zero_eq_zero`,
    `Papers.arxiv_2208_07781.bisectorHyperplane_card_eq_addChar_sum`,
    `Papers.arxiv_2208_07781.card_bisectorHyperplane_eq`.
  - `Papers.arxiv_2208_07781.lemma_2_1_avg_sum_pinnedCount_sq`,
    `Papers.arxiv_2208_07781.lemma_2_2_exists_pins_sum_pinnedCount_sq_le`.
- **Main pinned distance theorem, insert-pin corollary, and abstract specialization**:
  - `Papers.arxiv_2208_07781.theorem_1_7_main_sharper`,
    `Papers.arxiv_2208_07781.theorem_1_7_main`,
    `Papers.arxiv_2208_07781.corollary_1_8_insert_pin`,
    `Papers.arxiv_2208_07781.exists_proper_subset_insert_pin`,
    `Papers.arxiv_2208_07781.abstract_pinned_and_insert_proportion`.
- **Odd-characteristic sharpness and concrete non-vacuity witnesses**:
  - `Papers.arxiv_2208_07781.bisectorHyperplane_char_two_counterexample`,
    `Papers.arxiv_2208_07781.lemma_2_1_char_two_counterexample`,
    `Papers.arxiv_2208_07781.not_theorem_1_7_of_char_two_card_ge_four`,
    `Papers.arxiv_2208_07781.exists_char_two_field_four_not_theorem_1_7`,
    `Papers.arxiv_2208_07781.not_corollary_1_8_of_char_two_card_ge_eight`,
    `Papers.arxiv_2208_07781.exists_char_two_field_eight_not_corollary_1_8`.
  - `Papers.arxiv_2208_07781.witness_zmod_five_dim_two`,
    `Papers.arxiv_2208_07781.witness_zmod_five_dim_three`.

## Source correspondence

- `main.tex` (`arXiv:2208.07781`):
  - Abstract (lines 82–84): `abstract_pinned_and_insert_proportion`.
  - Section 1 definitions (lines 92–93, 124–125) and Section 2 counting function (lines 175–176):
    `distanceSet`, `pinnedDistanceSet`, `pinnedCount`, `sum_pinnedCount_pinnedDistanceSet_eq_card`,
    `card_pinnedDistanceSet_le_card_distanceSet_insert`.
  - Section 1.1 `\label{main}` (Theorem 1.7, lines 154–156) and proof chain (Section 2.2, lines
    234–237): `theorem_1_7_main_sharper`, `theorem_1_7_main`.
  - Section 1.1 Corollary 1.8 (lines 160–168): `corollary_1_8_insert_pin`,
    `exists_proper_subset_insert_pin`.
  - Section 2 `\eqref{PinForm}` (Eq. (2.1), line 179) and `\eqref{Pige2}` (Eq. (2.6), line 217):
    `card_sq_le_card_pinnedDistanceSet_mul_sum_pinnedCount_sq`,
    `card_pinnedDistanceSet_ge_div_sum_pinnedCount_sq`, `sum_pinnedCount_sq_ge_card`.
  - Section 2.1 `\label{AVPin}` (Lemma 2.1, lines 183–185), `\eqref{Sib}` (Eq. (2.2), lines
    190–191), and `\eqref{HPEq}` (Eq. (2.3) and Fourier proof, lines 194–200):
    `sum_pinnedCount_sq_eq_card_filter`, `avg_sum_pinnedCount_sq_eq_add_offDiag`,
    `addChar_mul_quadNormSq_sub_eq`, `sum_addChar_bisector_ne_zero_eq_zero`,
    `bisectorHyperplane_card_eq_addChar_sum`, `card_bisectorHyperplane_eq`,
    `lemma_2_1_avg_sum_pinnedCount_sq`.
  - Section 2.1 `\label{CorPinForm}` (Lemma 2.2 and pigeonhole proof, lines 204–232):
    `lemma_2_2_exists_pins_sum_pinnedCount_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07781

open PaperLib
open scoped Matrix

/-! ### Paper definitions and bridges to `FiniteFieldDistance` -/

section Definitions

variable {F : Type*} [CommRing F] [DecidableEq F] {d : ℕ}

/-- The algebraic distance set `Δ(E) = {‖x - y‖ : x, y ∈ E}` of a finite point set
`E : Finset (Fin d → F)`, where `‖α‖ = ∑ j, α j ^ 2` is `FiniteFieldDistance.quadNormSq`. -/
def distanceSet (E : Finset (Fin d → F)) : Finset F :=
  FiniteFieldDistance.quadDistSet E

/-- The `y`-pinned algebraic distance set `Δ_y(E) = {‖x - y‖ : x ∈ E}` of a finite point set
`E : Finset (Fin d → F)` with pin `y : Fin d → F`. -/
def pinnedDistanceSet (y : Fin d → F) (E : Finset (Fin d → F)) : Finset F :=
  FiniteFieldDistance.pinnedDistSet y E

/-- The `y`-pinned counting function `ν_y(t) = |{x ∈ E : ‖x - y‖ = t}|` for a finite point set
`E : Finset (Fin d → F)`, pin `y : Fin d → F`, and quadratic distance `t : F`. -/
def pinnedCount (E : Finset (Fin d → F)) (y : Fin d → F) (t : F) : ℕ :=
  FiniteFieldDistance.pinnedDistCount y t E

theorem distanceSet_def (E : Finset (Fin d → F)) :
    distanceSet E = FiniteFieldDistance.quadDistSet E := by rfl

theorem pinnedDistanceSet_def (y : Fin d → F) (E : Finset (Fin d → F)) :
    pinnedDistanceSet y E = FiniteFieldDistance.pinnedDistSet y E := by rfl

theorem pinnedCount_def (E : Finset (Fin d → F)) (y : Fin d → F) (t : F) :
    pinnedCount E y t = FiniteFieldDistance.pinnedDistCount y t E := by rfl

@[simp, grind =]
theorem mem_distanceSet_iff {E : Finset (Fin d → F)} {t : F} :
    t ∈ distanceSet E ↔ ∃ x ∈ E, ∃ y ∈ E, FiniteFieldDistance.quadNormSq (x - y) = t := by
  rw [distanceSet_def, FiniteFieldDistance.mem_quadDistSet_iff]

@[simp, grind =]
theorem mem_pinnedDistanceSet_iff {y : Fin d → F} {E : Finset (Fin d → F)} {t : F} :
    t ∈ pinnedDistanceSet y E ↔ ∃ x ∈ E, FiniteFieldDistance.quadNormSq (x - y) = t := by
  rw [pinnedDistanceSet_def, FiniteFieldDistance.mem_pinnedDistSet_iff]

@[simp]
theorem distanceSet_empty : distanceSet (∅ : Finset (Fin d → F)) = ∅ := by
  rw [distanceSet_def, FiniteFieldDistance.quadDistSet_empty]

@[simp]
theorem pinnedDistanceSet_empty (y : Fin d → F) :
    pinnedDistanceSet y (∅ : Finset (Fin d → F)) = ∅ := by
  rw [pinnedDistanceSet_def, FiniteFieldDistance.pinnedDistSet_empty]

@[simp]
theorem pinnedCount_empty (y : Fin d → F) (t : F) :
    pinnedCount (∅ : Finset (Fin d → F)) y t = 0 := by
  rw [pinnedCount_def, FiniteFieldDistance.pinnedDistCount_empty]

/-- Explicit filter-cardinality expression for `pinnedCount E y t`. -/
theorem pinnedCount_eq_card_filter (E : Finset (Fin d → F)) (y : Fin d → F) (t : F) :
    pinnedCount E y t =
      (E.filter (fun x ↦ FiniteFieldDistance.quadNormSq (x - y) = t)).card := by
  rw [pinnedCount_def, FiniteFieldDistance.pinnedDistCount_def]

/-- `pinnedCount E y t` is positive if and only if `t ∈ pinnedDistanceSet y E`. -/
theorem pinnedCount_pos_iff {E : Finset (Fin d → F)} {y : Fin d → F} {t : F} :
    0 < pinnedCount E y t ↔ t ∈ pinnedDistanceSet y E := by
  rw [pinnedCount_def, pinnedDistanceSet_def, FiniteFieldDistance.pinnedDistCount_pos_iff]

/-- Summing `pinnedCount E y t` over `t ∈ pinnedDistanceSet y E` equals `E.card`. -/
theorem sum_pinnedCount_pinnedDistanceSet_eq_card (E : Finset (Fin d → F)) (y : Fin d → F) :
    ∑ t ∈ pinnedDistanceSet y E, pinnedCount E y t = E.card := by
  rw [pinnedDistanceSet_def]
  simp_rw [pinnedCount_def]
  exact FiniteFieldDistance.sum_pinnedDistCount_pinnedDistSet y E

/-- Over a finite commutative ring `F`, summing `pinnedCount E y t` over all `t : F` equals
`E.card`. -/
theorem sum_pinnedCount_eq_card [Fintype F] (E : Finset (Fin d → F)) (y : Fin d → F) :
    ∑ t : F, pinnedCount E y t = E.card := by
  simp_rw [pinnedCount_def]
  exact FiniteFieldDistance.sum_pinnedDistCount_eq_card y E

/-- For any point `y : Fin d → F`, `pinnedDistanceSet y E` is contained in
`distanceSet (insert y E)`. -/
theorem pinnedDistanceSet_subset_distanceSet_insert (y : Fin d → F) (E : Finset (Fin d → F)) :
    pinnedDistanceSet y E ⊆ distanceSet (insert y E) := by
  rw [pinnedDistanceSet_def, distanceSet_def]
  exact FiniteFieldDistance.pinnedDistSet_subset_quadDistSet_insert y E

/-- Adjoining `y` to `E` produces at least as many distances as the `y`-pinned distance set:
`|pinnedDistanceSet y E| ≤ |distanceSet (insert y E)|`. -/
theorem card_pinnedDistanceSet_le_card_distanceSet_insert (y : Fin d → F)
    (E : Finset (Fin d → F)) :
    (pinnedDistanceSet y E).card ≤ (distanceSet (insert y E)).card := by
  rw [pinnedDistanceSet_def, distanceSet_def]
  exact FiniteFieldDistance.card_pinnedDistSet_le_card_quadDistSet_insert y E

/-- Over a finite commutative ring `F`, `|pinnedDistanceSet y E| ≤ |F|`. -/
theorem card_pinnedDistanceSet_le_card [Fintype F] (y : Fin d → F) (E : Finset (Fin d → F)) :
    (pinnedDistanceSet y E).card ≤ Fintype.card F :=
  Finset.card_le_univ (pinnedDistanceSet y E)

/-- Over a finite commutative ring `F`, `|distanceSet E| ≤ |F|`. -/
theorem card_distanceSet_le_card [Fintype F] (E : Finset (Fin d → F)) :
    (distanceSet E).card ≤ Fintype.card F :=
  Finset.card_le_univ (distanceSet E)

end Definitions

/-! ### Cauchy–Schwarz inequality and equal-distance pair decomposition -/

section CountingIdentities

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Natural-number lower bound `E.card ≤ ∑ t : F, pinnedCount E y t ^ 2` holding for every finite
point set `E` and pin `y`. -/
theorem sum_pinnedCount_sq_ge_card_nat (E : Finset (Fin d → F)) (y : Fin d → F) :
    E.card ≤ ∑ t : F, pinnedCount E y t ^ 2 := by
  rw [← sum_pinnedCount_eq_card E y]
  exact Finset.sum_le_sum fun t _ ↦ Nat.le_self_pow two_ne_zero (pinnedCount E y t)

/-- Real-cast lower bound `(E.card : ℝ) ≤ ∑ t : F, (pinnedCount E y t : ℝ) ^ 2` holding for every
finite point set `E` and pin `y`. -/
theorem sum_pinnedCount_sq_ge_card (E : Finset (Fin d → F)) (y : Fin d → F) :
    (E.card : ℝ) ≤ ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 := by
  exact_mod_cast sum_pinnedCount_sq_ge_card_nat E y

/-- Multiplicative Cauchy–Schwarz lower bound for `pinnedDistanceSet`:
`|E|² ≤ |pinnedDistanceSet y E| * ∑ t : F, (pinnedCount E y t)²`, valid for every `E` (including
`E = ∅`). -/
theorem card_sq_le_card_pinnedDistanceSet_mul_sum_pinnedCount_sq (E : Finset (Fin d → F))
    (y : Fin d → F) :
    (E.card : ℝ) ^ 2 ≤
      ((pinnedDistanceSet y E).card : ℝ) * ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 := by
  rw [pinnedDistanceSet_def]
  simp_rw [pinnedCount_def]
  exact FiniteFieldDistance.card_sq_le_card_pinnedDistSet_mul_sum_sq y E

/-- Quotient Cauchy–Schwarz lower bound for `pinnedDistanceSet` on any nonempty point set `E`:
`|E|² / ∑ t : F, (pinnedCount E y t)² ≤ |pinnedDistanceSet y E|`, where `E.Nonempty` ensures a
strictly positive denominator. -/
theorem card_pinnedDistanceSet_ge_div_sum_pinnedCount_sq {E : Finset (Fin d → F)}
    (hE : E.Nonempty) (y : Fin d → F) :
    (E.card : ℝ) ^ 2 / (∑ t : F, (pinnedCount E y t : ℝ) ^ 2) ≤
      ((pinnedDistanceSet y E).card : ℝ) := by
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hden_pos : 0 < ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 :=
    lt_of_lt_of_le hE_pos (sum_pinnedCount_sq_ge_card E y)
  rw [div_le_iff₀ hden_pos]
  exact card_sq_le_card_pinnedDistanceSet_mul_sum_pinnedCount_sq E y

/-- Combinatorial identity expressing `∑ t : F, pinnedCount E y t ^ 2` as the number of ordered
pairs `(x, z) ∈ E × E` equidistant from `y`. -/
theorem sum_pinnedCount_sq_eq_card_filter (E : Finset (Fin d → F)) (y : Fin d → F) :
    ∑ t : F, pinnedCount E y t ^ 2 =
      ((E ×ˢ E).filter (fun p ↦
        FiniteFieldDistance.quadNormSq (p.1 - y) =
          FiniteFieldDistance.quadNormSq (p.2 - y))).card := by
  let S := (E ×ˢ E).filter (fun p ↦
    FiniteFieldDistance.quadNormSq (p.1 - y) = FiniteFieldDistance.quadNormSq (p.2 - y))
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun p : (Fin d → F) × (Fin d → F) ↦ FiniteFieldDistance.quadNormSq (p.1 - y))
    (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pinnedCount_eq_card_filter, sq, ← Finset.card_product]
  congr 1
  ext ⟨x, z⟩
  simp only [Finset.mem_product, Finset.mem_filter, S]
  constructor
  · rintro ⟨⟨hx, hxt⟩, hz, hzt⟩
    exact ⟨⟨⟨hx, hz⟩, hxt.trans hzt.symm⟩, hxt⟩
  · rintro ⟨⟨⟨hx, hz⟩, hxz⟩, hxt⟩
    exact ⟨⟨hx, hxt⟩, hz, hxz.symm.trans hxt⟩

omit [CommRing F] [Fintype F] [DecidableEq F] in
private lemma card_diag_eq_card (E : Finset (Fin d → F)) : E.diag.card = E.card := by
  symm
  refine Finset.card_nbij (fun x ↦ (x, x))
    (fun x hx ↦ Finset.mem_diag.mpr ⟨hx, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
  intro p hp
  obtain ⟨hp1, hp_eq⟩ := Finset.mem_diag.mp hp
  exact ⟨p.1, hp1, Prod.ext rfl hp_eq⟩

/-- Diagonal / off-diagonal decomposition of the space-wide average of
`∑ t : F, (pinnedCount E y t)²`, separating `x = z` (contributing `|E|`) from `x ≠ z`
(`p ∈ E.offDiag`). -/
theorem avg_sum_pinnedCount_sq_eq_add_offDiag (E : Finset (Fin d → F)) :
    ((Fintype.card F : ℝ) ^ d)⁻¹ *
        ∑ y : Fin d → F, ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 =
      (E.card : ℝ) +
        ((Fintype.card F : ℝ) ^ d)⁻¹ *
          ∑ p ∈ E.offDiag,
            ((Finset.univ.filter (fun y : Fin d → F ↦
              FiniteFieldDistance.quadNormSq (p.1 - y) =
                FiniteFieldDistance.quadNormSq (p.2 - y))).card : ℝ) := by
  have hF_ne : (Fintype.card F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero F _ ⟨0⟩)
  have hqd_ne : ((Fintype.card F : ℝ) ^ d) ≠ 0 := pow_ne_zero d hF_ne
  have hnat :
      ∑ y : Fin d → F, ∑ t : F, pinnedCount E y t ^ 2 =
        E.card * Fintype.card F ^ d +
          ∑ p ∈ E.offDiag,
            (Finset.univ.filter (fun y : Fin d → F ↦
              FiniteFieldDistance.quadNormSq (p.1 - y) =
                FiniteFieldDistance.quadNormSq (p.2 - y))).card := by
    simp_rw [sum_pinnedCount_sq_eq_card_filter, Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag E)]
    congr 1
    have hdiag : ∀ p ∈ E.diag,
        (∑ y : Fin d → F,
          if FiniteFieldDistance.quadNormSq (p.1 - y) =
              FiniteFieldDistance.quadNormSq (p.2 - y) then 1 else 0) =
          Fintype.card F ^ d := by
      intro p hp
      rw [(Finset.mem_diag.mp hp).2]
      simp [Fintype.card_fin]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, card_diag_eq_card E, smul_eq_mul]
  have hreal :
      ∑ y : Fin d → F, ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 =
        (E.card : ℝ) * (Fintype.card F : ℝ) ^ d +
          ∑ p ∈ E.offDiag,
            ((Finset.univ.filter (fun y : Fin d → F ↦
              FiniteFieldDistance.quadNormSq (p.1 - y) =
                FiniteFieldDistance.quadNormSq (p.2 - y))).card : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, mul_add, mul_comm (E.card : ℝ), ← mul_assoc, inv_mul_cancel₀ hqd_ne, one_mul]

end CountingIdentities

/-! ### Bisector hyperplane character-orthogonality and key averaging / pigeonhole lemmas -/

section AddCharFactorization

variable {F : Type*} [CommRing F] {d : ℕ}

/-- Additive-character factorization of `s * (‖x - y‖ - ‖z - y‖)` into a linear phase in `y`
times an `y`-independent phase:
`χ (s * (‖x - y‖ - ‖z - y‖)) = χ (-(2 * s) * ((x - z) ⬝ᵥ y)) * χ (s * (‖x‖ - ‖z‖))`. -/
theorem addChar_mul_quadNormSq_sub_eq (χ : AddChar F ℂ) (s : F) (x z y : Fin d → F) :
    χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
        FiniteFieldDistance.quadNormSq (z - y))) =
      χ (-(2 * s) * ((x - z) ⬝ᵥ y)) *
        χ (s * (FiniteFieldDistance.quadNormSq x - FiniteFieldDistance.quadNormSq z)) := by
  have hpol :
      s * (FiniteFieldDistance.quadNormSq (x - y) -
          FiniteFieldDistance.quadNormSq (z - y)) =
        -(2 * s) * ((x - z) ⬝ᵥ y) +
          s * (FiniteFieldDistance.quadNormSq x - FiniteFieldDistance.quadNormSq z) := by
    rw [FiniteFieldDistance.quadNormSq_sub x y, FiniteFieldDistance.quadNormSq_sub z y,
      sub_dotProduct]
    ring
  rw [hpol, χ.map_add_eq_mul]

end AddCharFactorization

section KeyLemmas

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [DecidableEq F] in
/-- Character-orthogonality cancellation along the bisector phase: over a finite field `F` with
`ringChar F ≠ 2`, for any primitive additive character `χ : AddChar F ℂ`, distinct points `x ≠ z`,
and nonzero frequency `s ≠ 0`, summing `χ (s * (‖x - y‖ - ‖z - y‖))` over `y : Fin d → F` yields
`0`. -/
theorem sum_addChar_bisector_ne_zero_eq_zero (hF : ringChar F ≠ 2) {χ : AddChar F ℂ}
    (hχ : χ.IsPrimitive) {x z : Fin d → F} (hxz : x ≠ z) {s : F} (hs : s ≠ 0) :
    ∑ y : Fin d → F,
      χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
        FiniteFieldDistance.quadNormSq (z - y))) = 0 := by
  classical
  simp_rw [addChar_mul_quadNormSq_sub_eq χ s x z, ← Finset.sum_mul]
  have hdot (y : Fin d → F) : -(2 * s) * ((x - z) ⬝ᵥ y) = y ⬝ᵥ (-(2 * s) • (x - z)) := by
    rw [dotProduct_comm, dotProduct_smul, smul_eq_mul]
  simp_rw [hdot]
  rw [FiniteFieldDistance.sum_addChar_dotProduct_eq_ite hχ (-(2 * s) • (x - z))]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hsc : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2 hs)
  have hvec : -(2 * s) • (x - z) ≠ 0 := smul_ne_zero hsc (sub_ne_zero.mpr hxz)
  simp only [hvec, ↓reduceIte, zero_mul]

/-- Discrete Fourier expansion of the bisector set `{y : Fin d → F | ‖x - y‖ = ‖z - y‖}` for
distinct points `x ≠ z` with respect to a primitive additive character `χ : AddChar F ℂ`,
separating the `s = 0` main term `|F| ^ (d - 1)` from the `s ≠ 0` oscillatory sum. -/
theorem bisectorHyperplane_card_eq_addChar_sum {χ : AddChar F ℂ} (hχ : χ.IsPrimitive)
    {x z : Fin d → F} (hxz : x ≠ z) :
    (((Finset.univ.filter (fun y : Fin d → F ↦
        FiniteFieldDistance.quadNormSq (x - y) =
          FiniteFieldDistance.quadNormSq (z - y))).card : ℕ) : ℂ) =
      (Fintype.card F : ℂ) ^ (d - 1) +
        (Fintype.card F : ℂ)⁻¹ *
          ∑ y : Fin d → F, ∑ s ∈ Finset.univ.erase (0 : F),
            χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
              FiniteFieldDistance.quadNormSq (z - y))) := by
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    exact hxz (Subsingleton.elim x z)
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horth (y : Fin d → F) :
      ∑ s : F, χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
          FiniteFieldDistance.quadNormSq (z - y))) =
        if FiniteFieldDistance.quadNormSq (x - y) =
            FiniteFieldDistance.quadNormSq (z - y) then
          (Fintype.card F : ℂ)
        else 0 := by
    have hshift := AddChar.sum_mulShift
      (FiniteFieldDistance.quadNormSq (x - y) - FiniteFieldDistance.quadNormSq (z - y)) hχ
    simpa [AddChar.mulShift_apply, mul_comm, sub_eq_zero] using hshift
  have hcard :
      (((Finset.univ.filter (fun y : Fin d → F ↦
          FiniteFieldDistance.quadNormSq (x - y) =
            FiniteFieldDistance.quadNormSq (z - y))).card : ℕ) : ℂ) =
        (Fintype.card F : ℂ)⁻¹ *
          ∑ y : Fin d → F, ∑ s : F,
            χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
              FiniteFieldDistance.quadNormSq (z - y))) := by
    simp_rw [horth, Finset.card_filter, Nat.cast_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy :
        FiniteFieldDistance.quadNormSq (x - y) = FiniteFieldDistance.quadNormSq (z - y) <;>
      simp [hy, hq_ne]
  rw [hcard]
  have hsplit (y : Fin d → F) :
      ∑ s : F, χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
          FiniteFieldDistance.quadNormSq (z - y))) =
        1 + ∑ s ∈ Finset.univ.erase (0 : F),
          χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
            FiniteFieldDistance.quadNormSq (z - y))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_mul, χ.map_zero_eq_one]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow]
  have hd_eq : d = d - 1 + 1 := (Nat.sub_add_cancel hd_pos).symm
  nth_rw 1 [hd_eq]
  rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]

/-- Bisector hyperplane cardinality identity over a finite field `F` of odd characteristic: for any
distinct points `x ≠ z` in `Fin d → F`, the set `{y : Fin d → F | ‖x - y‖ = ‖z - y‖}` has
cardinality `|F| ^ (d - 1)`. -/
theorem card_bisectorHyperplane_eq (hF : ringChar F ≠ 2) {x z : Fin d → F} (hxz : x ≠ z) :
    (Finset.univ.filter (fun y : Fin d → F ↦
      FiniteFieldDistance.quadNormSq (x - y) =
        FiniteFieldDistance.quadNormSq (z - y))).card =
      Fintype.card F ^ (d - 1) := by
  let χ := AddChar.FiniteField.stdAddChar F
  have hχ : χ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hfour := bisectorHyperplane_card_eq_addChar_sum hχ hxz
  rw [Finset.sum_comm] at hfour
  have hzero :
      ∑ s ∈ Finset.univ.erase (0 : F), ∑ y : Fin d → F,
        χ (s * (FiniteFieldDistance.quadNormSq (x - y) -
          FiniteFieldDistance.quadNormSq (z - y))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    exact sum_addChar_bisector_ne_zero_eq_zero hF hχ hxz (Finset.ne_of_mem_erase hs)
  rw [hzero, mul_zero, add_zero] at hfour
  exact_mod_cast hfour

/-- Exact space-wide average of `∑ t : F, (pinnedCount E y t)²` over `y : Fin d → F` when
`ringChar F ≠ 2`, proved directly by combining the diagonal / off-diagonal split with the bisector
hyperplane cardinality `|F| ^ (d - 1)`. -/
theorem lemma_2_1_avg_sum_pinnedCount_sq (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) :
    ((Fintype.card F : ℝ) ^ d)⁻¹ *
        ∑ y : Fin d → F, ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 =
      (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (E.card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg_sum_pinnedCount_sq_eq_add_offDiag E]
  have hoff_card : (E.offDiag.card : ℝ) = (E.card : ℝ) ^ 2 - (E.card : ℝ) := by
    have hunion : E.diag.card + E.offDiag.card = E.card * E.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_diag_offDiag E),
        Finset.diag_union_offDiag, Finset.card_product]
    rw [card_diag_eq_card E] at hunion
    have hcast : (E.card : ℝ) + (E.offDiag.card : ℝ) = (E.card : ℝ) * (E.card : ℝ) := by
      exact_mod_cast hunion
    linarith [sq (E.card : ℝ)]
  by_cases hd0 : d = 0
  · subst hd0
    have hoff_empty : E.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact (Finset.mem_offDiag.mp hp).2.2 (Subsingleton.elim p.1 p.2)
    have hE_le : E.card ≤ 1 := by
      have hle := Finset.card_le_univ E
      simpa [Fintype.card_fun, Fintype.card_fin] using hle
    have hE_sq : (E.card : ℝ) ^ 2 = (E.card : ℝ) := by
      interval_cases E.card <;> norm_num
    rw [hoff_empty, Finset.sum_empty, mul_zero, add_zero, hE_sq]
    change (E.card : ℝ) = (E.card : ℝ) / q + (q - 1) / q * (E.card : ℝ)
    field_simp [hq_ne]
    ring
  · have hd_pos : 1 ≤ d := by omega
    have hqd_ne : q ^ d ≠ 0 := pow_ne_zero d hq_ne
    have hbis : ∀ p ∈ E.offDiag,
        ((Finset.univ.filter (fun y : Fin d → F ↦
          FiniteFieldDistance.quadNormSq (p.1 - y) =
            FiniteFieldDistance.quadNormSq (p.2 - y))).card : ℝ) = q ^ (d - 1) := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [card_bisectorHyperplane_eq hF hp_ne, Nat.cast_pow]
    rw [Finset.sum_congr rfl hbis, Finset.sum_const, nsmul_eq_mul, hoff_card]
    have hd_eq : q ^ d = q * q ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos]
      rw [pow_succ']
    change (E.card : ℝ) + (q ^ d)⁻¹ * (((E.card : ℝ) ^ 2 - (E.card : ℝ)) * q ^ (d - 1)) =
      (E.card : ℝ) ^ 2 / q + (q - 1) / q * (E.card : ℝ)
    have hqd1_ne : q ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hq_ne
    rw [hd_eq]
    field_simp [hq_ne, hqd1_ne]
    ring

/-- Pigeonhole upper bound on `∑ t : F, (pinnedCount E y t)²` across a dense set of pins: over a
finite field `F` with `ringChar F ≠ 2`, for every `E : Finset (Fin d → F)` and every `a > 1`,
there exists `Y : Finset (Fin d → F)` of cardinality at least `((a - 1) / a) * |F| ^ d` on which
`∑ t : F, (pinnedCount E y t)² ≤ (a / |F|) * |E|² + (a * (|F| - 1) / |F|) * |E|`. -/
theorem lemma_2_2_exists_pins_sum_pinnedCount_sq_le (hF : ringChar F ≠ 2)
    (E : Finset (Fin d → F)) {a : ℝ} (ha : 1 < a) :
    ∃ Y : Finset (Fin d → F),
      ((a - 1) / a) * (Fintype.card F : ℝ) ^ d ≤ (Y.card : ℝ) ∧
      ∀ y ∈ Y,
        ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 ≤
          (a / (Fintype.card F : ℝ)) * (E.card : ℝ) ^ 2 +
            (a * ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) * (E.card : ℝ) := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  let m : ℝ := (E.card : ℝ)
  let f : (Fin d → F) → ℝ := fun y ↦ ∑ t : F, (pinnedCount E y t : ℝ) ^ 2
  let B : ℝ := (a / q) * m ^ 2 + (a * (q - 1) / q) * m
  let Y : Finset (Fin d → F) := Finset.univ.filter (fun y ↦ f y ≤ B)
  have ha_pos : 0 < a := by linarith
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqd_pos : 0 < q ^ d := pow_pos hq_pos d
  refine ⟨Y, ?_, fun y hy ↦ (Finset.mem_filter.mp hy).2⟩
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have hY_univ : Y = Finset.univ := by
      ext y
      simp [Y, f, B, m]
    rw [hY_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hfrac : (a - 1) / a ≤ 1 := by
      rw [div_le_one ha_pos]
      linarith
    calc ((a - 1) / a) * q ^ d ≤ 1 * q ^ d := by gcongr
      _ = q ^ d := one_mul _
  · by_contra hlt
    push Not at hlt
    let Yc : Finset (Fin d → F) := Finset.univ \ Y
    have hpart_nat : Y.card + Yc.card = Fintype.card F ^ d := by
      rw [add_comm, ← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ Y), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    have hpart : (Y.card : ℝ) + (Yc.card : ℝ) = q ^ d := by
      dsimp only [q]
      exact_mod_cast hpart_nat
    have hYc_card_pos : 0 < (Yc.card : ℝ) := by
      have hfrac_lt : (a - 1) / a < 1 := by
        rw [div_lt_one ha_pos]
        linarith
      have hY_lt_qd : (Y.card : ℝ) < q ^ d :=
        hlt.trans (by simpa using mul_lt_mul_of_pos_right hfrac_lt hqd_pos)
      linarith
    have hYc_nonempty : Yc.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYc_card_pos)
    have hY_ge : (Y.card : ℝ) * m ≤ ∑ y ∈ Y, f y := by
      calc (Y.card : ℝ) * m
          = ∑ _ ∈ Y, m := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ Y, f y := Finset.sum_le_sum fun y _ ↦ sum_pinnedCount_sq_ge_card E y
    have hYc_gt : (Yc.card : ℝ) * B < ∑ y ∈ Yc, f y := by
      calc (Yc.card : ℝ) * B
          = ∑ _ ∈ Yc, B := by simp [nsmul_eq_mul]
        _ < ∑ y ∈ Yc, f y := Finset.sum_lt_sum_of_nonempty hYc_nonempty fun y hy ↦ by
            have hy_not : y ∉ Y := (Finset.mem_sdiff.mp hy).2
            have hnot_le : ¬ f y ≤ B := fun hle ↦
              hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle⟩)
            exact lt_of_not_ge hnot_le
    have hsum_split : ∑ y : Fin d → F, f y = (∑ y ∈ Y, f y) + ∑ y ∈ Yc, f y := by
      rw [add_comm, ← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ Y)]
    have hm_ge_one : 1 ≤ m := Nat.one_le_cast.mpr hE.card_pos
    have hm_pos : 0 < m := by linarith
    have hBm_eq : B - m = (a / q) * m * (m - 1) + (a - 1) * m := by
      dsimp only [B]
      field_simp [hq_pos.ne']
      ring
    have hBm_pos : 0 < B - m := by
      rw [hBm_eq]
      have hterm1 : 0 ≤ (a / q) * m * (m - 1) :=
        mul_nonneg (mul_nonneg (div_nonneg ha_pos.le hq_pos.le) hm_pos.le) (by linarith)
      have hterm2 : 0 < (a - 1) * m := mul_pos (by linarith) hm_pos
      linarith
    have htot_gt :
        q ^ d * (m ^ 2 / q + (q - 1) / q * m + ((a - 1) / a) * m) <
          ∑ y : Fin d → F, f y := by
      have h1 : (Y.card : ℝ) * m + (q ^ d - (Y.card : ℝ)) * B < ∑ y : Fin d → F, f y := by
        rw [hsum_split]
        have hYc_eq : (Yc.card : ℝ) = q ^ d - (Y.card : ℝ) := by linarith
        rw [← hYc_eq]
        linarith
      have h2 :
          (B - m) * (Y.card : ℝ) < (B - m) * (((a - 1) / a) * q ^ d) :=
        mul_lt_mul_of_pos_left hlt hBm_pos
      have halg :
          q ^ d * B - (B - m) * (((a - 1) / a) * q ^ d) =
            q ^ d * (m ^ 2 / q + (q - 1) / q * m + ((a - 1) / a) * m) := by
        dsimp only [B]
        field_simp [hq_pos.ne', ha_pos.ne']
        ring
      linarith
    have havg := lemma_2_1_avg_sum_pinnedCount_sq hF E
    change (q ^ d)⁻¹ * ∑ y : Fin d → F, f y = m ^ 2 / q + (q - 1) / q * m at havg
    have htot_eq : ∑ y : Fin d → F, f y = q ^ d * (m ^ 2 / q + (q - 1) / q * m) := by
      calc ∑ y : Fin d → F, f y
          = q ^ d * ((q ^ d)⁻¹ * ∑ y : Fin d → F, f y) := by
            rw [← mul_assoc, mul_inv_cancel₀ hqd_pos.ne', one_mul]
        _ = q ^ d * (m ^ 2 / q + (q - 1) / q * m) := by rw [havg]
    have hpos_extra : 0 < q ^ d * (((a - 1) / a) * m) :=
      mul_pos hqd_pos (mul_pos (div_pos (by linarith) ha_pos) hm_pos)
    linarith

end KeyLemmas

/-! ### Main pinned distance theorem, insert-pin corollary, and abstract specialization -/

section MainResults

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [DecidableEq F] in
private lemma three_le_card_of_char_ne_two (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Sharper intermediate pinned distance lower bound over a finite field `F` of odd characteristic:
for every `E : Finset (Fin d → F)` and `a > 1`, there exists `Y : Finset (Fin d → F)` of
cardinality at least `((a - 1) / a) * |F| ^ d` such that every `y ∈ Y` satisfies
`min (|F| / (2 * a)) (|F| * |E| / (2 * a * (|F| - 1))) ≤ |pinnedDistanceSet y E|`. -/
theorem theorem_1_7_main_sharper (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) {a : ℝ}
    (ha : 1 < a) :
    ∃ Y : Finset (Fin d → F),
      ((a - 1) / a) * (Fintype.card F : ℝ) ^ d ≤ (Y.card : ℝ) ∧
      ∀ y ∈ Y,
        min ((Fintype.card F : ℝ) / (2 * a))
            ((Fintype.card F : ℝ) * (E.card : ℝ) / (2 * a * ((Fintype.card F : ℝ) - 1))) ≤
          ((pinnedDistanceSet y E).card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  let m : ℝ := (E.card : ℝ)
  have ha_pos : 0 < a := by linarith
  have hq3 : (3 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (three_le_card_of_char_ne_two hF)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  obtain ⟨Y, hY_card, hY_sum⟩ := lemma_2_2_exists_pins_sum_pinnedCount_sq_le hF E ha
  refine ⟨Y, hY_card, fun y hy ↦ ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  · have hm_pos : 0 < m := Nat.cast_pos.mpr hE.card_pos
    have hcs := card_pinnedDistanceSet_ge_div_sum_pinnedCount_sq hE y
    have hden_pos : 0 < ∑ t : F, (pinnedCount E y t : ℝ) ^ 2 :=
      lt_of_lt_of_le hm_pos (sum_pinnedCount_sq_ge_card E y)
    have hB_ge :
        m ^ 2 / ((a / q) * m ^ 2 + (a * (q - 1) / q) * m) ≤
          m ^ 2 / (∑ t : F, (pinnedCount E y t : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg m) hden_pos (hY_sum y hy)
    refine ( ?_ : min (q / (2 * a)) (q * m / (2 * a * (q - 1))) ≤
        m ^ 2 / ((a / q) * m ^ 2 + (a * (q - 1) / q) * m) ).trans (hB_ge.trans hcs)
    by_cases hcmp : (a * (q - 1) / q) * m ≤ (a / q) * m ^ 2
    · refine (min_le_left _ _).trans ?_
      have h1_pos : 0 < (a / q) * m ^ 2 + (a * (q - 1) / q) * m := by positivity
      have hle : (a / q) * m ^ 2 + (a * (q - 1) / q) * m ≤ 2 * ((a / q) * m ^ 2) := by linarith
      calc q / (2 * a)
          = m ^ 2 / (2 * ((a / q) * m ^ 2)) := by
            field_simp [ha_pos.ne', hq_pos.ne', hm_pos.ne']
        _ ≤ m ^ 2 / ((a / q) * m ^ 2 + (a * (q - 1) / q) * m) :=
            div_le_div_of_nonneg_left (sq_nonneg m) h1_pos hle
    · push Not at hcmp
      refine (min_le_right _ _).trans ?_
      have h1_pos : 0 < (a / q) * m ^ 2 + (a * (q - 1) / q) * m := by positivity
      have hle : (a / q) * m ^ 2 + (a * (q - 1) / q) * m ≤ 2 * ((a * (q - 1) / q) * m) := by
        linarith
      calc q * m / (2 * a * (q - 1))
          = m ^ 2 / (2 * ((a * (q - 1) / q) * m)) := by
            field_simp [ha_pos.ne', hq_pos.ne', hq1_pos.ne', hm_pos.ne']
        _ ≤ m ^ 2 / ((a / q) * m ^ 2 + (a * (q - 1) / q) * m) :=
            div_le_div_of_nonneg_left (sq_nonneg m) h1_pos hle

/-- **Main pinned distance proportion theorem**: over a finite field `F` of odd characteristic,
for every finite point set `E : Finset (Fin d → F)` and every `a > 1`, there exists a subset of
pins `Y : Finset (Fin d → F)` with `((a - 1) / a) * |F| ^ d ≤ |Y|` such that
`min (|F| / (2 * a)) (|E| / (2 * a)) ≤ |pinnedDistanceSet y E|` for every `y ∈ Y`. -/
theorem theorem_1_7_main (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) {a : ℝ} (ha : 1 < a) :
    ∃ Y : Finset (Fin d → F),
      ((a - 1) / a) * (Fintype.card F : ℝ) ^ d ≤ (Y.card : ℝ) ∧
      ∀ y ∈ Y,
        min ((Fintype.card F : ℝ) / (2 * a)) ((E.card : ℝ) / (2 * a)) ≤
          ((pinnedDistanceSet y E).card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have ha_pos : 0 < a := by linarith
  have hq3 : (3 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (three_le_card_of_char_ne_two hF)
  have hq1_pos : 0 < q - 1 := by linarith
  obtain ⟨Y, hY_card, hY_pin⟩ := theorem_1_7_main_sharper hF E ha
  refine ⟨Y, hY_card, fun y hy ↦ ?_⟩
  have hstep : (E.card : ℝ) / (2 * a) ≤ q * (E.card : ℝ) / (2 * a * (q - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (q - 1) * (E.card : ℝ) ≤ q * (E.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 * a by positivity)
    linarith
  exact (min_le_min_left _ hstep).trans (hY_pin y hy)

/-- **Single-pin insertion corollary**: over a finite field `F` of odd characteristic, for every
point set `E : Finset (Fin d → F)` with `|F| ≤ |E|` and every `a > 1`, there exists a subset of
pins `Y : Finset (Fin d → F)` with `((a - 1) / a) * |F| ^ d ≤ |Y|` such that
`|F| / (2 * a) ≤ |distanceSet (insert y E)|` for every `y ∈ Y`. -/
theorem corollary_1_8_insert_pin (hF : ringChar F ≠ 2) (E : Finset (Fin d → F))
    (hE : Fintype.card F ≤ E.card) {a : ℝ} (ha : 1 < a) :
    ∃ Y : Finset (Fin d → F),
      ((a - 1) / a) * (Fintype.card F : ℝ) ^ d ≤ (Y.card : ℝ) ∧
      ∀ y ∈ Y,
        (Fintype.card F : ℝ) / (2 * a) ≤ ((distanceSet (insert y E)).card : ℝ) := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨Y, hY_card, hY_pin⟩ := theorem_1_7_main hF E ha
  refine ⟨Y, hY_card, fun y hy ↦ ?_⟩
  have hmin :
      (Fintype.card F : ℝ) / (2 * a) ≤
        min ((Fintype.card F : ℝ) / (2 * a)) ((E.card : ℝ) / (2 * a)) := by
    refine le_min le_rfl ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hE) (by positivity)
  have hins : ((pinnedDistanceSet y E).card : ℝ) ≤ ((distanceSet (insert y E)).card : ℝ) :=
    Nat.cast_le.mpr (card_pinnedDistanceSet_le_card_distanceSet_insert y E)
  exact (hmin.trans (hY_pin y hy)).trans hins

/-- In dimension `d ≥ 2` over any finite field `F` of odd characteristic, `|F| < |F| ^ d`, so
there exists a strict proper subset `E ⊂ Finset.univ` of cardinality `|E| = |F|` to which
`corollary_1_8_insert_pin` applies for every `a > 1`. -/
theorem exists_proper_subset_insert_pin (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : 1 < a) :
    ∃ E : Finset (Fin d → F),
      E ⊂ Finset.univ ∧
      E.card = Fintype.card F ∧
      ∃ Y : Finset (Fin d → F),
        ((a - 1) / a) * (Fintype.card F : ℝ) ^ d ≤ (Y.card : ℝ) ∧
        ∀ y ∈ Y,
          (Fintype.card F : ℝ) / (2 * a) ≤ ((distanceSet (insert y E)).card : ℝ) := by
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_char_ne_two hF
  have hlt : Fintype.card F < (Finset.univ : Finset (Fin d → F)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
      _ < Fintype.card F ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨E, -, hE_card⟩ := Finset.exists_subset_card_eq hlt.le
  have hssub : E ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ E, fun heq ↦ ?_⟩
    rw [heq] at hE_card
    omega
  exact ⟨E, hssub, hE_card, corollary_1_8_insert_pin hF E hE_card.symm.le ha⟩

/-- Quantitative instantiation (`a = 2`) realizing the two-sided proportion claims of the
Abstract: over a finite field `F` of odd characteristic, for every `E : Finset (Fin d → F)` with
`|F| ≤ |E|`, there exists `Y : Finset (Fin d → F)` with `|F| ^ d / 2 ≤ |Y| ≤ |F| ^ d` such that
every `y ∈ Y` satisfies `|F| / 4 ≤ |pinnedDistanceSet y E| ≤ |F|` and
`|F| / 4 ≤ |distanceSet (insert y E)| ≤ |F|`. -/
theorem abstract_pinned_and_insert_proportion (hF : ringChar F ≠ 2) (E : Finset (Fin d → F))
    (hE : Fintype.card F ≤ E.card) :
    ∃ Y : Finset (Fin d → F),
      (Fintype.card F : ℝ) ^ d / 2 ≤ (Y.card : ℝ) ∧
      (Y.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d ∧
      ∀ y ∈ Y,
        (Fintype.card F : ℝ) / 4 ≤ ((pinnedDistanceSet y E).card : ℝ) ∧
        ((pinnedDistanceSet y E).card : ℝ) ≤ (Fintype.card F : ℝ) ∧
        (Fintype.card F : ℝ) / 4 ≤ ((distanceSet (insert y E)).card : ℝ) ∧
        ((distanceSet (insert y E)).card : ℝ) ≤ (Fintype.card F : ℝ) := by
  have ha : (1 : ℝ) < 2 := by norm_num
  obtain ⟨Y, hY_card, hY_pin⟩ := theorem_1_7_main hF E ha
  have hY_le : (Y.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
    have hle := Finset.card_le_univ Y
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  refine ⟨Y, by linarith, hY_le, fun y hy ↦ ?_⟩
  have hmin :
      (Fintype.card F : ℝ) / 4 ≤
        min ((Fintype.card F : ℝ) / (2 * 2)) ((E.card : ℝ) / (2 * 2)) := by
    refine le_min (by norm_num) ?_
    have hE_real : (Fintype.card F : ℝ) ≤ (E.card : ℝ) := Nat.cast_le.mpr hE
    linarith
  have hpin_ge : (Fintype.card F : ℝ) / 4 ≤ ((pinnedDistanceSet y E).card : ℝ) :=
    hmin.trans (hY_pin y hy)
  have hins : ((pinnedDistanceSet y E).card : ℝ) ≤ ((distanceSet (insert y E)).card : ℝ) :=
    Nat.cast_le.mpr (card_pinnedDistanceSet_le_card_distanceSet_insert y E)
  exact ⟨hpin_ge, Nat.cast_le.mpr (card_pinnedDistanceSet_le_card y E), hpin_ge.trans hins,
    Nat.cast_le.mpr (card_distanceSet_le_card (insert y E))⟩

end MainResults

/-! ### Odd-characteristic sharpness and intended-domain non-vacuity witnesses -/

section SharpnessAndWitnesses

/-- Characteristic-`2` sharpness for the bisector hyperplane cardinality identity: over `ZMod 2`
in dimension `3`, the distinct points `x = 0` and `z = ![1, 1, 0]` have all `8 = 2 ^ 3` vectors
`y : Fin 3 → ZMod 2` in `{y | ‖x - y‖ = ‖z - y‖}`, strictly exceeding `|ZMod 2| ^ (3 - 1) = 4`. -/
theorem bisectorHyperplane_char_two_counterexample :
    let x : Fin 3 → ZMod 2 := 0
    let z : Fin 3 → ZMod 2 := ![1, 1, 0]
    x ≠ z ∧
      (Finset.univ.filter (fun y : Fin 3 → ZMod 2 ↦
        FiniteFieldDistance.quadNormSq (x - y) =
          FiniteFieldDistance.quadNormSq (z - y))).card = 8 ∧
      (Finset.univ.filter (fun y : Fin 3 → ZMod 2 ↦
        FiniteFieldDistance.quadNormSq (x - y) =
          FiniteFieldDistance.quadNormSq (z - y))).card ≠
        Fintype.card (ZMod 2) ^ (3 - 1) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [ZMod.card 2]
  decide

/-- Characteristic-`2` sharpness for the space-wide pinned second-moment average: over `ZMod 2` in
dimension `3`, the even-parity hyperplane `E = {x | ∑ i, x i = 0}` of cardinality `4` satisfies
`(|ZMod 2| ^ 3)⁻¹ * ∑ y, ∑ t, ν_y(t)² = 16`, whereas `|E|² / 2 + (1 / 2) * |E| = 10`. -/
theorem lemma_2_1_char_two_counterexample :
    let E : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun x ↦ ∑ i : Fin 3, x i = 0)
    E.card = 4 ∧
      ((Fintype.card (ZMod 2) : ℝ) ^ 3)⁻¹ *
          ∑ y : Fin 3 → ZMod 2, ∑ t : ZMod 2, (pinnedCount E y t : ℝ) ^ 2 = 16 ∧
      ((Fintype.card (ZMod 2) : ℝ) ^ 3)⁻¹ *
          ∑ y : Fin 3 → ZMod 2, ∑ t : ZMod 2, (pinnedCount E y t : ℝ) ^ 2 ≠
        (E.card : ℝ) ^ 2 / (Fintype.card (ZMod 2) : ℝ) +
          ((Fintype.card (ZMod 2) : ℝ) - 1) / (Fintype.card (ZMod 2) : ℝ) * (E.card : ℝ) := by
  intro E
  have hE_card : E.card = 4 := by decide
  have hsum_nat : ∑ y : Fin 3 → ZMod 2, ∑ t : ZMod 2, pinnedCount E y t ^ 2 = 128 := by decide
  have hsum_real : ∑ y : Fin 3 → ZMod 2, ∑ t : ZMod 2, (pinnedCount E y t : ℝ) ^ 2 = 128 := by
    exact_mod_cast hsum_nat
  have havg :
      ((Fintype.card (ZMod 2) : ℝ) ^ 3)⁻¹ *
          ∑ y : Fin 3 → ZMod 2, ∑ t : ZMod 2, (pinnedCount E y t : ℝ) ^ 2 = 16 := by
    rw [ZMod.card 2, hsum_real]
    norm_num
  refine ⟨hE_card, havg, ?_⟩
  rw [havg, hE_card, ZMod.card 2]
  norm_num

private lemma char_two_hyperplane_insert_card_le_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F = 2) {d : ℕ} (hd : 1 ≤ d) :
    let H : Finset (Fin d → F) := Finset.univ.filter (fun x ↦ ∑ i : Fin d, x i = 0)
    H.card = Fintype.card F ^ (d - 1) ∧
      (∀ y : Fin d → F, (pinnedDistanceSet y H).card = 1) ∧
      (∀ y : Fin d → F, (distanceSet (insert y H)).card ≤ 2) := by
  intro H
  obtain ⟨hH_card, hH_quad, hH_pin⟩ :=
    FiniteFieldDistance.pinnedDistSet_card_eq_one_char_two_hyperplane (F := F) hchar hd
  have h0H : (0 : Fin d → F) ∈ H := by simp [H]
  have h0_mem : (0 : F) ∈ FiniteFieldDistance.quadDistSet H :=
    FiniteFieldDistance.zero_mem_quadDistSet_of_nonempty ⟨0, h0H⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hH_quad
  have hc0 : c = 0 := by
    rw [hc] at h0_mem
    exact (Finset.mem_singleton.mp h0_mem).symm
  have hH_quad_eq : distanceSet H = {0} := by
    rw [distanceSet_def, hc, hc0]
  refine ⟨hH_card, fun y ↦ by rw [pinnedDistanceSet_def]; exact hH_pin y, fun y ↦ ?_⟩
  have hsub : distanceSet (insert y H) ⊆ insert (0 : F) (pinnedDistanceSet y H) := by
    intro t ht
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_distanceSet_iff.mp ht
    rcases Finset.mem_insert.mp hu with rfl | huH <;>
      rcases Finset.mem_insert.mp hv with rfl | hvH
    · simp
    · refine Finset.mem_insert_of_mem ?_
      rw [FiniteFieldDistance.quadNormSq_sub_comm]
      exact mem_pinnedDistanceSet_iff.mpr ⟨v, hvH, rfl⟩
    · exact Finset.mem_insert_of_mem (mem_pinnedDistanceSet_iff.mpr ⟨u, huH, rfl⟩)
    · have htH : FiniteFieldDistance.quadNormSq (u - v) ∈ distanceSet H :=
        mem_distanceSet_iff.mpr ⟨u, huH, v, hvH, rfl⟩
      rw [hH_quad_eq, Finset.mem_singleton] at htH
      exact Finset.mem_insert.mpr (Or.inl htH)
  calc (distanceSet (insert y H)).card
      ≤ (insert (0 : F) (pinnedDistanceSet y H)).card := Finset.card_le_card hsub
    _ ≤ (pinnedDistanceSet y H).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by rw [pinnedDistanceSet_def, hH_pin y]

/-- Characteristic-`2` failure of the main pinned distance theorem on any finite field `F` with
`ringChar F = 2` and `4 ≤ |F|`: for the planar diagonal `E = {x : Fin 2 → F | x 0 + x 1 = 0}` of
cardinality `|E| = |F|` and `a = 3 / 2 > 1`, every pin `y : Fin 2 → F` has
`|pinnedDistanceSet y E| = 1 < |F| / 3 = min (|F| / (2 * a)) (|E| / (2 * a))`, so no set `Y` of
cardinality at least `((a - 1) / a) * |F|²` satisfies the lower bound. -/
theorem not_theorem_1_7_of_char_two_card_ge_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F = 2) (hcard : 4 ≤ Fintype.card F) :
    let E : Finset (Fin 2 → F) := Finset.univ.filter (fun x ↦ ∑ i : Fin 2, x i = 0)
    let a : ℝ := 3 / 2
    E.card = Fintype.card F ∧
      1 < a ∧
      ¬ ∃ Y : Finset (Fin 2 → F),
          ((a - 1) / a) * (Fintype.card F : ℝ) ^ 2 ≤ (Y.card : ℝ) ∧
          ∀ y ∈ Y,
            min ((Fintype.card F : ℝ) / (2 * a)) ((E.card : ℝ) / (2 * a)) ≤
              ((pinnedDistanceSet y E).card : ℝ) := by
  intro E a
  obtain ⟨hE_card, hE_pin, -⟩ := char_two_hyperplane_insert_card_le_two hchar (d := 2) (by omega)
  simp only [Nat.reduceSub, pow_one] at hE_card
  refine ⟨hE_card, by norm_num [a], ?_⟩
  rintro ⟨Y, hY_card, hY_pin⟩
  have hq4 : (4 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hY_pos : 0 < (Y.card : ℝ) := by
    have hpos : (0 : ℝ) < ((a - 1) / a) * (Fintype.card F : ℝ) ^ 2 := by
      dsimp only [a]
      nlinarith
    exact lt_of_lt_of_le hpos hY_card
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by exact_mod_cast hY_pos)
  have hbound := hY_pin y hy
  rw [hE_card, min_self, hE_pin y, Nat.cast_one] at hbound
  dsimp only [a] at hbound
  linarith

/-- Concrete instantiation over `GaloisField 2 2` (`|F| = 4`, `ringChar F = 2`) refuting the main
pinned distance theorem when the odd-characteristic hypothesis `ringChar F ≠ 2` is omitted. -/
theorem exists_char_two_field_four_not_theorem_1_7 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      ringChar F = 2 ∧ Fintype.card F = 4 ∧
      ∃ E : Finset (Fin 2 → F),
        E.card = Fintype.card F ∧
        ¬ ∃ Y : Finset (Fin 2 → F),
            (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ 2 ≤ (Y.card : ℝ) ∧
            ∀ y ∈ Y,
              min ((Fintype.card F : ℝ) / (2 * (3 / 2 : ℝ)))
                  ((E.card : ℝ) / (2 * (3 / 2 : ℝ))) ≤
                ((pinnedDistanceSet y E).card : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Type := GaloisField 2 2
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 2 := by
    have : Algebra (ZMod 2) F := inferInstance
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
    exact ringChar.eq F 2
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  obtain ⟨hE_card, -, hnot⟩ :=
    not_theorem_1_7_of_char_two_card_ge_four (F := F) hchar (by omega)
  exact ⟨F, inferInstance, inferInstance, inferInstance, hchar, hcard, _, hE_card, hnot⟩

/-- Characteristic-`2` failure of the single-pin insertion corollary on any finite field `F` with
`ringChar F = 2` and `8 ≤ |F|`: for `E = {x : Fin 2 → F | x 0 + x 1 = 0}` of cardinality
`|E| = |F|` and `a = 3 / 2 > 1`, every `y : Fin 2 → F` has
`|distanceSet (insert y E)| ≤ 2 < 8 / 3 ≤ |F| / (2 * a)`. -/
theorem not_corollary_1_8_of_char_two_card_ge_eight {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F = 2) (hcard : 8 ≤ Fintype.card F) :
    let E : Finset (Fin 2 → F) := Finset.univ.filter (fun x ↦ ∑ i : Fin 2, x i = 0)
    let a : ℝ := 3 / 2
    E.card = Fintype.card F ∧
      1 < a ∧
      ¬ ∃ Y : Finset (Fin 2 → F),
          ((a - 1) / a) * (Fintype.card F : ℝ) ^ 2 ≤ (Y.card : ℝ) ∧
          ∀ y ∈ Y,
            (Fintype.card F : ℝ) / (2 * a) ≤ ((distanceSet (insert y E)).card : ℝ) := by
  intro E a
  obtain ⟨hE_card, -, hE_ins⟩ :=
    char_two_hyperplane_insert_card_le_two hchar (d := 2) (by omega)
  simp only [Nat.reduceSub, pow_one] at hE_card
  refine ⟨hE_card, by norm_num [a], ?_⟩
  rintro ⟨Y, hY_card, hY_ins⟩
  have hq8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hY_pos : 0 < (Y.card : ℝ) := by
    have hpos : (0 : ℝ) < ((a - 1) / a) * (Fintype.card F : ℝ) ^ 2 := by
      dsimp only [a]
      nlinarith
    exact lt_of_lt_of_le hpos hY_card
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by exact_mod_cast hY_pos)
  have hbound := hY_ins y hy
  have hins2 : ((distanceSet (insert y E)).card : ℝ) ≤ 2 := by exact_mod_cast hE_ins y
  dsimp only [a] at hbound
  linarith

/-- Concrete instantiation over `GaloisField 2 3` (`|F| = 8`, `ringChar F = 2`) refuting the
single-pin insertion corollary when the odd-characteristic hypothesis `ringChar F ≠ 2` is
omitted. -/
theorem exists_char_two_field_eight_not_corollary_1_8 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      ringChar F = 2 ∧ Fintype.card F = 8 ∧
      ∃ E : Finset (Fin 2 → F),
        Fintype.card F ≤ E.card ∧
        ¬ ∃ Y : Finset (Fin 2 → F),
            (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ 2 ≤ (Y.card : ℝ) ∧
            ∀ y ∈ Y,
              (Fintype.card F : ℝ) / (2 * (3 / 2 : ℝ)) ≤
                ((distanceSet (insert y E)).card : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Type := GaloisField 2 3
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 2 := by
    have : Algebra (ZMod 2) F := inferInstance
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
    exact ringChar.eq F 2
  have hcard : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by norm_num)]
    norm_num
  obtain ⟨hE_card, -, hnot⟩ :=
    not_corollary_1_8_of_char_two_card_ge_eight (F := F) hchar (by omega)
  exact ⟨F, inferInstance, inferInstance, inferInstance, hchar, hcard, _, hE_card.symm.le, hnot⟩

/-- Concrete intended-domain non-vacuity witness over `ZMod 5` in dimension `2`: the horizontal
axis `E = {x : Fin 2 → ZMod 5 | x 1 = 0}` is a strict proper subset of `(ZMod 5)²` of cardinality
`5 = |ZMod 5|`, and instantiating `abstract_pinned_and_insert_proportion` (`a = 2`) yields a set
`Y` of at least `13` pins `y ∈ (ZMod 5)²` with `2 ≤ |pinnedDistanceSet y E|` and
`2 ≤ |distanceSet (insert y E)|`. -/
theorem witness_zmod_five_dim_two :
    let E : Finset (Fin 2 → ZMod 5) := Finset.univ.filter (fun x ↦ x 1 = 0)
    E ⊂ Finset.univ ∧
      E.card = Fintype.card (ZMod 5) ∧
      ∃ Y : Finset (Fin 2 → ZMod 5),
        13 ≤ Y.card ∧
        ∀ y ∈ Y,
          2 ≤ (pinnedDistanceSet y E).card ∧
          2 ≤ (distanceSet (insert y E)).card := by
  intro E
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 5]
    decide
  have hE_card : E.card = 5 := by decide
  have hssub : E ⊂ Finset.univ := by decide
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  obtain ⟨Y, hY_ge, -, hY_pins⟩ :=
    abstract_pinned_and_insert_proportion hchar E (by omega : Fintype.card (ZMod 5) ≤ E.card)
  rw [hcard5] at hY_ge
  have hY13 : 13 ≤ Y.card := by
    by_contra hlt
    have hle12 : (Y.card : ℝ) ≤ 12 := by exact_mod_cast (show Y.card ≤ 12 by omega)
    linarith
  refine ⟨hssub, hE_card.trans hcard5.symm, Y, hY13, fun y hy ↦ ?_⟩
  obtain ⟨hpin, -, hins, -⟩ := hY_pins y hy
  rw [hcard5] at hpin hins
  have hpin2 : 2 ≤ (pinnedDistanceSet y E).card := by
    by_contra hlt
    have hle1 : ((pinnedDistanceSet y E).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (pinnedDistanceSet y E).card ≤ 1 by omega)
    linarith
  have hins2 : 2 ≤ (distanceSet (insert y E)).card := by
    by_contra hlt
    have hle1 : ((distanceSet (insert y E)).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (distanceSet (insert y E)).card ≤ 1 by omega)
    linarith
  exact ⟨hpin2, hins2⟩

/-- Concrete intended-domain non-vacuity witness over `ZMod 5` in dimension `3`: the coordinate
line `E = {x : Fin 3 → ZMod 5 | x 1 = 0 ∧ x 2 = 0}` is a strict proper subset of `(ZMod 5)³` of
cardinality `5 = |ZMod 5|`, and instantiating `abstract_pinned_and_insert_proportion` (`a = 2`)
yields a set `Y` of at least `63` pins `y ∈ (ZMod 5)³` with `2 ≤ |pinnedDistanceSet y E|` and
`2 ≤ |distanceSet (insert y E)|`. -/
theorem witness_zmod_five_dim_three :
    let E : Finset (Fin 3 → ZMod 5) := Finset.univ.filter (fun x ↦ x 1 = 0 ∧ x 2 = 0)
    E ⊂ Finset.univ ∧
      E.card = Fintype.card (ZMod 5) ∧
      ∃ Y : Finset (Fin 3 → ZMod 5),
        63 ≤ Y.card ∧
        ∀ y ∈ Y,
          2 ≤ (pinnedDistanceSet y E).card ∧
          2 ≤ (distanceSet (insert y E)).card := by
  intro E
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 5]
    decide
  let emb : ZMod 5 → (Fin 3 → ZMod 5) := fun a ↦ ![a, 0, 0]
  have hemb_inj : Function.Injective emb := fun a b h ↦ congrFun h 0
  have hE_eq : E = (Finset.univ : Finset (ZMod 5)).image emb := by
    ext x
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i <;> simp [emb, hx1, hx2]
    · rintro ⟨a, rfl⟩
      simp [emb]
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hE_card : E.card = 5 := by
    rw [hE_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, hcard5]
  have hssub : E ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ E, fun heq ↦ ?_⟩
    have huniv : (Finset.univ : Finset (Fin 3 → ZMod 5)).card = 125 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard5]
      norm_num
    rw [heq, huniv] at hE_card
    omega
  obtain ⟨Y, hY_ge, -, hY_pins⟩ :=
    abstract_pinned_and_insert_proportion hchar E (by omega : Fintype.card (ZMod 5) ≤ E.card)
  rw [hcard5] at hY_ge
  have hY63 : 63 ≤ Y.card := by
    by_contra hlt
    have hle62 : (Y.card : ℝ) ≤ 62 := by exact_mod_cast (show Y.card ≤ 62 by omega)
    norm_num at hY_ge
    linarith
  refine ⟨hssub, hE_card.trans hcard5.symm, Y, hY63, fun y hy ↦ ?_⟩
  obtain ⟨hpin, -, hins, -⟩ := hY_pins y hy
  rw [hcard5] at hpin hins
  have hpin2 : 2 ≤ (pinnedDistanceSet y E).card := by
    by_contra hlt
    have hle1 : ((pinnedDistanceSet y E).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (pinnedDistanceSet y E).card ≤ 1 by omega)
    linarith
  have hins2 : 2 ≤ (distanceSet (insert y E)).card := by
    by_contra hlt
    have hle1 : ((distanceSet (insert y E)).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (distanceSet (insert y E)).card ≤ 1 by omega)
    linarith
  exact ⟨hpin2, hins2⟩

end SharpnessAndWitnesses

end Papers.arxiv_2208_07781

end
