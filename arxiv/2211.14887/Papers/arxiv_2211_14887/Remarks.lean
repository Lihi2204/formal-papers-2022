module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Noah Kravitz, "Cats in cubes",
   arXiv:2211.14887, https://arxiv.org/abs/2211.14887. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_14887.Defs
public import Papers.arxiv_2211_14887.Spectral

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14887.CatsInCubes

/-!
# Remaining remarks: asymmetric tori, cycle spectrum, and 2-dimensional grid gluing

Formalizes the remaining remarks from `main.tex`:
- the asymmetric discrete torus `zmodStepVectors` form of Theorem `thm:multi` and the existence
  criterion `∃ i, 4 ∣ n i` (`main.tex:125-126`);
- the spectral upper bound `torusEig n y ≤ 3^d - 1` (`main.tex:145`) and the cycle-graph
  eigenvector/eigenvalue formula `cycleAdjZMod_mulVec_stdAddChar` (`main.tex:147-151`);
- the 2-dimensional grid gluing remark (`main.tex:82`), bounding the difference between
  toroidal and non-toroidal `CAT` counts by `O(n)` (`≤ 24 * n ≤ 32 * n`).

## Main declarations

- `Papers.arxiv_2211_14887.thm_multi_asymm_zmod`,
  `Papers.arxiv_2211_14887.exists_isGenPatchellSpiroCATAsymm_iff`,
  `Papers.arxiv_2211_14887.exists_thm_multi_asymm_zmod_eq_iff`: asymmetric torus remarks.
- `Papers.arxiv_2211_14887.torusEig_le`,
  `Papers.arxiv_2211_14887.cycleAdjZMod_mulVec_stdAddChar`: spectral remarks.
- `Papers.arxiv_2211_14887.IsGridCatAt`, `gridCatOccurrences`, `countGridCat`,
  `torusExtension`, `countGridCat_le_countCat_torusExtension`,
  `countCat_torusExtension_sub_countGridCat_le`, `countGridCat_le`,
  `zmodCat_torusExtension_sub_countGridCat_le`: 2D grid gluing bounds.

## Source correspondence

Formalizes `main.tex` (lines 82, 125--126, and 145--151), proved
under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the minor factor-of-2 proof-step discrepancy at
`main.tex:163`.
-/

public section

namespace Papers.arxiv_2211_14887

open scoped Matrix

/-! ### Asymmetric discrete torus remarks (`main.tex:125-126`) -/

/-- `zmodStepVectors` form of Theorem `thm:multi` on an asymmetric discrete torus
`(i : Fin d) → ZMod (n i)` when `∀ i, 3 ≤ n i`. -/
theorem thm_multi_asymm_zmod {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    let cats : ℕ :=
      (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ zmodStepVectors n).filter
        fun p ↦ L p.1 = Letter.C ∧ L (p.1 + p.2) = Letter.A ∧
          L (p.1 + (2 : ℤ) • p.2) = Letter.T).card
    (cats : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) ∧
      ((cats : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) ↔
        IsGenPatchellSpiroCATAsymm L) := by
  dsimp only
  rw [← countCat_eq_zmod hn L]
  exact ⟨thm_multi_asymm_le L, thm_multi_asymm_eq_iff L⟩

/-- An extremal generalized Patchell--Spiro labeling on `(i : Fin d) → ZMod (n i)` exists if and
only if some side length `n i` is a multiple of `4` (`main.tex:126`). -/
theorem exists_isGenPatchellSpiroCATAsymm_iff {d : ℕ} (n : Fin d → ℕ) :
    (∃ L : ((i : Fin d) → ZMod (n i)) → Letter, IsGenPatchellSpiroCATAsymm L) ↔
      ∃ i : Fin d, 4 ∣ n i := by
  constructor
  · rintro ⟨L, hL⟩
    rw [isGenPatchellSpiroCATAsymm_iff] at hL
    rcases hL with ⟨r, hn, -⟩
    exact ⟨r, hn⟩
  · rintro ⟨r, hr4⟩
    let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hr4) (ZMod 2)
    let mod4 := ZMod.castHom hr4 (ZMod 4)
    let L : ((i : Fin d) → ZMod (n i)) → Letter := fun x ↦
      if mod2 (x r) = 0 then Letter.A
      else if mod4 (x r) = 1 then Letter.C
      else Letter.T
    refine ⟨L, (isGenPatchellSpiroCATAsymm_iff L).2
      ⟨r, hr4, 0, fun _ ↦ true, fun _ _ ↦ rfl, fun x ↦ ?_⟩⟩
    simp only [L, mod2, mod4, ZMod.val_zero, Nat.cast_zero, sub_zero, decide_eq_true_eq]

/-- `zmodStepVectors` existence characterization for extremal asymmetric torus labelings when
`∀ i, 3 ≤ n i`. -/
theorem exists_thm_multi_asymm_zmod_eq_iff {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) :
    (∃ L : ((i : Fin d) → ZMod (n i)) → Letter,
      let cats : ℕ :=
        (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ zmodStepVectors n).filter
          fun p ↦ L p.1 = Letter.C ∧ L (p.1 + p.2) = Letter.A ∧
            L (p.1 + (2 : ℤ) • p.2) = Letter.T).card
      (cats : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ)) ↔
      ∃ i : Fin d, 4 ∣ n i := by
  simp_rw [(thm_multi_asymm_zmod hn _).2]
  exact exists_isGenPatchellSpiroCATAsymm_iff n

/-! ### Spectral remarks (`main.tex:145, 147-151`) -/

/-- Upper bound on all eigenvalues `torusEig n y ≤ 3^d - 1 = torusEig n 0` (`main.tex:145`). -/
theorem torusEig_le {d : ℕ} (n : Fin d → ℕ) (y : (i : Fin d) → ZMod (n i)) :
    torusEig n y ≤ (3 : ℝ) ^ d - 1 := by
  rw [torusEig_def]
  have hprod :
      ∏ i : Fin d, (1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))) ≤
        (3 : ℝ) ^ d := by
    refine le_trans (le_abs_self _) ?_
    rw [Finset.abs_prod]
    have hle :
        ∏ i : Fin d, |1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))| ≤
          ∏ _i : Fin d, (3 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_le.2 ⟨?_, ?_⟩
      · linarith [Real.neg_one_le_cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))]
      · linarith [Real.cos_le_one (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))]
    simpa [Finset.prod_const, Finset.card_fin] using hle
  linarith

/-- Character eigenvectors and eigenvalues `2 cos (2π k / m)` of the `m`-cycle adjacency matrix
`cycleAdjZMod m` for `3 ≤ m` (`main.tex:147-151`). -/
theorem cycleAdjZMod_mulVec_stdAddChar {m : ℕ} [NeZero m] (hm : 3 ≤ m) (k : ZMod m) :
    cycleAdjZMod m *ᵥ (fun x : ZMod m ↦ (ZMod.stdAddChar (k * x) : ℂ)) =
      ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) •
        (fun x : ZMod m ↦ (ZMod.stdAddChar (k * x) : ℂ)) := by
  have hne : (-1 : ZMod m) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod m) = 0 by
      rw [Nat.cast_ofNat]; linear_combination -h)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hval1 (x : ZMod m) : ((ZMod.finEquiv m).symm x).val = 1 ↔ x = 1 := by
    rw [← (ZMod.finEquiv m).symm.injective.eq_iff, map_one, Fin.ext_iff, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hadj (a b : ZMod m) : (SimpleGraph.cycleGraph m).Adj ((ZMod.finEquiv m).symm a)
      ((ZMod.finEquiv m).symm b) ↔ b = a + (-1 : ZMod m) ∨ b = a + 1 := by
    rw [SimpleGraph.cycleGraph_adj', ← map_sub, ← map_sub, hval1, hval1]
    constructor <;> exact Or.imp (fun h' ↦ by linear_combination -h')
      (fun h' ↦ by linear_combination h')
  have hsum_pm1 : (ZMod.stdAddChar (-k) : ℂ) + (ZMod.stdAddChar k : ℂ) =
      ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
    have hexp (s : ℤ) : (ZMod.stdAddChar (k * (s : ZMod m)) : ℂ) =
        Complex.exp ((s : ℂ) * ((2 * Real.pi * (k.val : ℝ) / (m : ℝ) : ℝ) * Complex.I)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val k, ← Int.cast_natCast k.val, ← Int.cast_mul]
      rw [ZMod.stdAddChar_coe]
      push_cast
      congr 1
      ring
    have hcos := Complex.two_cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ) : ℝ)
    rw [← Complex.ofReal_cos] at hcos
    have hm1 := hexp (-1)
    have hp1 := hexp 1
    simp only [Int.cast_neg, Int.cast_one, mul_neg_one, mul_one, one_mul, neg_one_mul,
      ← neg_mul] at hm1 hp1
    rw [← hm1, ← hp1] at hcos
    simpa [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat] using hcos.symm
  ext a
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  have hne_a : a + (-1 : ZMod m) ≠ a + 1 := fun h ↦ hne (add_left_cancel h)
  have hsplit (b : ZMod m) :
      cycleAdjZMod m a b * (ZMod.stdAddChar (k * b) : ℂ) =
        (if b = a + (-1 : ZMod m) then (ZMod.stdAddChar (k * b) : ℂ) else 0) +
          (if b = a + 1 then (ZMod.stdAddChar (k * b) : ℂ) else 0) := by
    rw [cycleAdjZMod_apply]
    simp only [hadj]
    by_cases h1 : b = a + (-1 : ZMod m)
    · have h2 : b ≠ a + 1 := fun h ↦ hne_a (h1.symm.trans h)
      rw [ite_eq_left_iff.2 (fun h ↦ absurd (Or.inl h1) h), one_mul,
        ite_eq_left_iff.2 (fun h ↦ absurd h1 h),
        ite_eq_right_iff.2 (fun h ↦ absurd h h2), add_zero]
    · by_cases h2 : b = a + 1
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd (Or.inr h2) h), one_mul,
          ite_eq_right_iff.2 (fun h ↦ absurd h h1),
          ite_eq_left_iff.2 (fun h ↦ absurd h2 h), zero_add]
      · have hnot : ¬ (b = a + (-1 : ZMod m) ∨ b = a + 1) := not_or.2 ⟨h1, h2⟩
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot), zero_mul,
          ite_eq_right_iff.2 (fun h ↦ absurd h h1),
          ite_eq_right_iff.2 (fun h ↦ absurd h h2), add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [mul_add, mul_neg_one, mul_one]
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← mul_add, hsum_pm1, mul_comm]

/-! ### Two-dimensional grid gluing remark (`main.tex:82`) -/

/-- Non-toroidal occurrence of `CAT` in an `n × n` grid labeling `L : (Fin n × Fin n) → Letter`:
the step `y` lies in `stepVectors 2` and all three points `x, x + y, x + 2y` stay in `[0, n)^2`
without wrap-around. -/
def IsGridCatAt {n : ℕ} (L : (Fin n × Fin n) → Letter)
    (x : Fin n × Fin n) (y : Fin 2 → ℤ) : Prop :=
  y ∈ stepVectors 2 ∧
    ∃ x₁ x₂ : Fin n × Fin n,
      (x₁.1 : ℤ) = (x.1 : ℤ) + y 0 ∧ (x₁.2 : ℤ) = (x.2 : ℤ) + y 1 ∧
      (x₂.1 : ℤ) = (x.1 : ℤ) + 2 * y 0 ∧ (x₂.2 : ℤ) = (x.2 : ℤ) + 2 * y 1 ∧
      L x = Letter.C ∧ L x₁ = Letter.A ∧ L x₂ = Letter.T

theorem isGridCatAt_def {n : ℕ} (L : (Fin n × Fin n) → Letter)
    (x : Fin n × Fin n) (y : Fin 2 → ℤ) :
    IsGridCatAt L x y ↔
      y ∈ stepVectors 2 ∧
        ∃ x₁ x₂ : Fin n × Fin n,
          (x₁.1 : ℤ) = (x.1 : ℤ) + y 0 ∧ (x₁.2 : ℤ) = (x.2 : ℤ) + y 1 ∧
          (x₂.1 : ℤ) = (x.1 : ℤ) + 2 * y 0 ∧ (x₂.2 : ℤ) = (x.2 : ℤ) + 2 * y 1 ∧
          L x = Letter.C ∧ L x₁ = Letter.A ∧ L x₂ = Letter.T :=
  Iff.rfl

/-- Decidability of non-toroidal grid occurrence `IsGridCatAt L x y`. -/
instance instDecidableIsGridCatAt {n : ℕ} (L : (Fin n × Fin n) → Letter)
    (x : Fin n × Fin n) (y : Fin 2 → ℤ) : Decidable (IsGridCatAt L x y) := by
  rw [isGridCatAt_def]
  exact inferInstance

/-- Finset of all non-toroidal `CAT` occurrences `(x, y)` in an `n × n` grid labeling `L`. -/
def gridCatOccurrences {n : ℕ} (L : (Fin n × Fin n) → Letter) :
    Finset ((Fin n × Fin n) × (Fin 2 → ℤ)) :=
  ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ stepVectors 2).filter
    fun p ↦ IsGridCatAt L p.1 p.2

@[simp]
theorem mem_gridCatOccurrences {n : ℕ} {L : (Fin n × Fin n) → Letter}
    {p : (Fin n × Fin n) × (Fin 2 → ℤ)} :
    p ∈ gridCatOccurrences L ↔ IsGridCatAt L p.1 p.2 := by
  simp only [gridCatOccurrences, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isGridCatAt_def L p.1 p.2).1 h |>.1, h⟩⟩

/-- Number of non-toroidal `CAT` occurrences in an `n × n` grid labeling `L`. -/
def countGridCat {n : ℕ} (L : (Fin n × Fin n) → Letter) : ℕ :=
  (gridCatOccurrences L).card

theorem countGridCat_def {n : ℕ} (L : (Fin n × Fin n) → Letter) :
    countGridCat L = (gridCatOccurrences L).card := by
  rw [countGridCat]

/-- Canonical identification of a non-toroidal `n × n` grid labeling `L` with a labeling of the
2-dimensional discrete torus `(Fin 2 → ZMod n)`. -/
def torusExtension {n : ℕ} [NeZero n] (L : (Fin n × Fin n) → Letter) :
    (Fin 2 → ZMod n) → Letter :=
  fun z ↦ L (⟨(z 0).val, ZMod.val_lt (z 0)⟩, ⟨(z 1).val, ZMod.val_lt (z 1)⟩)

theorem torusExtension_def {n : ℕ} [NeZero n] (L : (Fin n × Fin n) → Letter) :
    torusExtension L =
      fun z ↦ L (⟨(z 0).val, ZMod.val_lt (z 0)⟩, ⟨(z 1).val, ZMod.val_lt (z 1)⟩) := by
  funext z
  rw [torusExtension]

@[simp]
theorem torusExtension_apply {n : ℕ} [NeZero n] (L : (Fin n × Fin n) → Letter)
    (z : Fin 2 → ZMod n) :
    torusExtension L z =
      L (⟨(z 0).val, ZMod.val_lt (z 0)⟩, ⟨(z 1).val, ZMod.val_lt (z 1)⟩) := by
  rw [torusExtension_def]

private def toTorus2 {n : ℕ} (x : Fin n × Fin n) : Fin 2 → ZMod n :=
  fun i ↦ if i = 0 then (x.1.1 : ZMod n) else (x.2.1 : ZMod n)

private def fromTorus2 {n : ℕ} [NeZero n] (z : Fin 2 → ZMod n) : Fin n × Fin n :=
  (⟨(z 0).val, ZMod.val_lt (z 0)⟩, ⟨(z 1).val, ZMod.val_lt (z 1)⟩)

private lemma fromTorus2_toTorus2 {n : ℕ} [NeZero n] (x : Fin n × Fin n) :
    fromTorus2 (toTorus2 x) = x := by
  apply Prod.ext <;> apply Fin.ext
  · simp [fromTorus2, toTorus2, ZMod.val_natCast_of_lt x.1.isLt]
  · simp [fromTorus2, toTorus2, ZMod.val_natCast_of_lt x.2.isLt]

private lemma toTorus2_fromTorus2 {n : ℕ} [NeZero n] (z : Fin 2 → ZMod n) :
    toTorus2 (fromTorus2 z) = z := by
  ext i
  fin_cases i <;> simp [toTorus2, fromTorus2]

private lemma toTorus2_injective {n : ℕ} [NeZero n] :
    Function.Injective (toTorus2 (n := n)) :=
  fun x₁ x₂ h ↦ by simpa [fromTorus2_toTorus2] using congrArg fromTorus2 h

private lemma torusExtension_toTorus2 {n : ℕ} [NeZero n] (L : (Fin n × Fin n) → Letter)
    (x : Fin n × Fin n) : torusExtension L (toTorus2 x) = L x := by
  rw [torusExtension_apply]
  change L (fromTorus2 (toTorus2 x)) = L x
  rw [fromTorus2_toTorus2]

private lemma toTorus2_add_step {n : ℕ} (x x' : Fin n × Fin n) (y : Fin 2 → ℤ) (k : ℤ)
    (hx0 : (x'.1 : ℤ) = (x.1 : ℤ) + k * y 0)
    (hx1 : (x'.2 : ℤ) = (x.2 : ℤ) + k * y 1) :
    toTorus2 x + k • castStep (fun _ ↦ n) y = toTorus2 x' := by
  ext i
  fin_cases i
  · have h := congrArg (Int.cast (R := ZMod n)) hx0
    simpa [toTorus2, castStep_apply, add_comm, mul_comm] using h.symm
  · have h := congrArg (Int.cast (R := ZMod n)) hx1
    simpa [toTorus2, castStep_apply, add_comm, mul_comm] using h.symm

private lemma gridCat_image_subset_torus {n : ℕ} [NeZero n] (L : (Fin n × Fin n) → Letter) :
    (gridCatOccurrences L).image (fun p ↦ (toTorus2 p.1, p.2)) ⊆
      wordOccurrences [Letter.C, Letter.A, Letter.T] (torusExtension L) := by
  intro q hq
  rcases Finset.mem_image.1 hq with ⟨⟨x, y⟩, hmem, rfl⟩
  rw [mem_gridCatOccurrences, isGridCatAt_def] at hmem
  rcases hmem with ⟨hy, x₁, x₂, hx10, hx11, hx20, hx21, hC, hA, hT⟩
  rw [mem_wordOccurrences, isWordAt_cat_iff]
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [torusExtension_toTorus2]
    exact hC
  · have hs : toTorus2 x + castStep (fun _ ↦ n) y = toTorus2 x₁ := by
      simpa [one_zsmul] using toTorus2_add_step x x₁ y 1 (by simpa using hx10) (by simpa using hx11)
    rw [hs, torusExtension_toTorus2]
    exact hA
  · have hs : toTorus2 x + (2 : ℤ) • castStep (fun _ ↦ n) y = toTorus2 x₂ :=
      toTorus2_add_step x x₂ y 2 hx20 hx21
    rw [hs, torusExtension_toTorus2]
    exact hT

/-- Gluing the opposite edges of an `n × n` grid can only preserve or increase the number of
`CAT` occurrences (`main.tex:82`). -/
theorem countGridCat_le_countCat_torusExtension {n : ℕ} [NeZero n]
    (L : (Fin n × Fin n) → Letter) :
    countGridCat L ≤ countCat (torusExtension L) := by
  rw [countGridCat_def, countCat_def, countWord_def]
  calc (gridCatOccurrences L).card
      = ((gridCatOccurrences L).image (fun p ↦ (toTorus2 p.1, p.2))).card := by
        symm
        exact Finset.card_image_of_injective _ fun p₁ p₂ h ↦
          Prod.ext (toTorus2_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    _ ≤ (wordOccurrences [Letter.C, Letter.A, Letter.T] (torusExtension L)).card :=
        Finset.card_le_card (gridCat_image_subset_torus L)

private lemma coord_mid_in_bounds {n : ℕ} {a : Fin n} {t : ℤ}
    (ht : t = -1 ∨ t = 0 ∨ t = 1) (hlo : 0 ≤ (a : ℤ) + 2 * t) (hhi : (a : ℤ) + 2 * t < n) :
    0 ≤ (a : ℤ) + t ∧ (a : ℤ) + t < n := by
  have ha := a.isLt
  rcases ht with rfl | rfl | rfl <;> omega

private lemma card_filter_lt_two_le (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun a : Fin n ↦ a.1 < 2).card ≤ 2 := by
  conv_rhs => rw [← Finset.card_range 2]
  refine Finset.card_le_card_of_injOn (fun a ↦ a.1) ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    exact Fin.ext h

private lemma card_filter_add_two_ge_le (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun a : Fin n ↦ n ≤ a.1 + 2).card ≤ 2 := by
  conv_rhs => rw [← Finset.card_range 2]
  refine Finset.card_le_card_of_injOn (fun a ↦ n - 1 - a.1) ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at ha ⊢
    have := a.isLt
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    dsimp only at h
    have h1 := a₁.isLt
    have h2 := a₂.isLt
    exact Fin.ext (by omega)

private lemma card_stepVectors2_coord_eq_le (j : Fin 2) (c : ℤ) :
    ((stepVectors 2).filter fun y ↦ y j = c).card ≤ 3 := by
  rw [show (3 : ℕ) = ({-1, 0, 1} : Finset ℤ).card by decide]
  let k : Fin 2 := if j = 0 then 1 else 0
  have hjk : k ≠ j := by fin_cases j <;> decide
  refine Finset.card_le_card_of_injOn (fun y ↦ y k) ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_stepVectors, Finset.mem_insert,
      Finset.mem_singleton] at hy ⊢
    exact hy.1.1 k
  · intro y₁ hy₁ y₂ hy₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    ext i
    by_cases hij : i = j
    · subst hij; exact hy₁.2.trans hy₂.2.symm
    · have hik : i = k := by fin_cases j <;> fin_cases i <;> first | rfl | contradiction
      subst hik; exact h

/-- Explicit `O(n)` bound (`≤ 24 * n`, hence `≤ 32 * n`) on the number of wrap-around `CAT`s added
by gluing an `n × n` grid into the discrete torus `(Z/nZ)^2` (`main.tex:82`). -/
theorem countCat_torusExtension_sub_countGridCat_le {n : ℕ} [NeZero n]
    (L : (Fin n × Fin n) → Letter) :
    countCat (torusExtension L) - countGridCat L ≤ 32 * n := by
  let W := wordOccurrences [Letter.C, Letter.A, Letter.T] (torusExtension L)
  let G := (gridCatOccurrences L).image (fun p ↦ (toTorus2 p.1, p.2))
  have hsub := gridCat_image_subset_torus L
  have hG_card : G.card = countGridCat L := by
    rw [countGridCat_def]
    exact Finset.card_image_of_injective _ fun p₁ p₂ h ↦
      Prod.ext (toTorus2_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have hdiff : countCat (torusExtension L) - countGridCat L = (W \ G).card := by
    rw [countCat_def, countWord_def, ← hG_card, Finset.card_sdiff_of_subset hsub]
  let A₁ := ((Finset.univ.filter fun a : Fin n ↦ a.1 < 2) ×ˢ (Finset.univ : Finset (Fin n))) ×ˢ
    ((stepVectors 2).filter fun y ↦ y 0 = -1)
  let A₂ := ((Finset.univ.filter fun a : Fin n ↦ n ≤ a.1 + 2) ×ˢ
    (Finset.univ : Finset (Fin n))) ×ˢ ((stepVectors 2).filter fun y ↦ y 0 = 1)
  let A₃ := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter fun b : Fin n ↦ b.1 < 2)) ×ˢ
    ((stepVectors 2).filter fun y ↦ y 1 = -1)
  let A₄ := ((Finset.univ : Finset (Fin n)) ×ˢ
    (Finset.univ.filter fun b : Fin n ↦ n ≤ b.1 + 2)) ×ˢ ((stepVectors 2).filter fun y ↦ y 1 = 1)
  have hcover : (W \ G).image (fun q ↦ (fromTorus2 q.1, q.2)) ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨z, y⟩, hzq, rfl⟩
    rw [Finset.mem_sdiff, mem_wordOccurrences, isWordAt_cat_iff] at hzq
    rcases hzq with ⟨⟨hy, hC, hA, hT⟩, hnotG⟩
    let x := fromTorus2 z
    have hx_eq : toTorus2 x = z := toTorus2_fromTorus2 z
    have hnot_grid : ¬ IsGridCatAt L x y := fun hgrid ↦
      hnotG (Finset.mem_image.2 ⟨(x, y), mem_gridCatOccurrences.2 hgrid, Prod.ext hx_eq rfl⟩)
    by_cases hb1 : y 0 = -1 ∧ x.1.1 < 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by
        simp only [A₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨hb1.2, hy, hb1.1⟩)))
    · by_cases hb2 : y 0 = 1 ∧ n ≤ x.1.1 + 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by
          simp only [A₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact ⟨hb2.2, hy, hb2.1⟩)))
      · by_cases hb3 : y 1 = -1 ∧ x.2.1 < 2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
            simp only [A₃, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hb3.2, hy, hb3.1⟩))
        · by_cases hb4 : y 1 = 1 ∧ n ≤ x.2.1 + 2
          · exact Finset.mem_union_right _ (by
              simp only [A₄, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hb4.2, hy, hb4.1⟩)
          · exfalso
            apply hnot_grid
            have hy0 : y 0 = -1 ∨ y 0 = 0 ∨ y 0 = 1 := (mem_stepVectors.1 hy).1 0
            have hy1 : y 1 = -1 ∨ y 1 = 0 ∨ y 1 = 1 := (mem_stepVectors.1 hy).1 1
            have hx1lt := x.1.isLt
            have hx2lt := x.2.isLt
            have h0_lo : 0 ≤ (x.1 : ℤ) + 2 * y 0 := by
              rcases hy0 with h | h | h
              · have : 2 ≤ x.1.1 := not_lt.1 fun hlt ↦ hb1 ⟨h, hlt⟩
                rw [h]; omega
              · rw [h]; omega
              · rw [h]; omega
            have h0_hi : (x.1 : ℤ) + 2 * y 0 < n := by
              rcases hy0 with h | h | h
              · rw [h]; omega
              · rw [h]; omega
              · have : x.1.1 + 2 < n := not_le.1 fun hle ↦ hb2 ⟨h, hle⟩
                rw [h]; omega
            have h1_lo : 0 ≤ (x.2 : ℤ) + 2 * y 1 := by
              rcases hy1 with h | h | h
              · have : 2 ≤ x.2.1 := not_lt.1 fun hlt ↦ hb3 ⟨h, hlt⟩
                rw [h]; omega
              · rw [h]; omega
              · rw [h]; omega
            have h1_hi : (x.2 : ℤ) + 2 * y 1 < n := by
              rcases hy1 with h | h | h
              · rw [h]; omega
              · rw [h]; omega
              · have : x.2.1 + 2 < n := not_le.1 fun hle ↦ hb4 ⟨h, hle⟩
                rw [h]; omega
            obtain ⟨hm0_lo, hm0_hi⟩ := coord_mid_in_bounds hy0 h0_lo h0_hi
            obtain ⟨hm1_lo, hm1_hi⟩ := coord_mid_in_bounds hy1 h1_lo h1_hi
            let x₁ : Fin n × Fin n :=
              (⟨((x.1 : ℤ) + y 0).toNat, by omega⟩, ⟨((x.2 : ℤ) + y 1).toNat, by omega⟩)
            let x₂ : Fin n × Fin n :=
              (⟨((x.1 : ℤ) + 2 * y 0).toNat, by omega⟩, ⟨((x.2 : ℤ) + 2 * y 1).toNat, by omega⟩)
            have hx10 : (x₁.1 : ℤ) = (x.1 : ℤ) + y 0 := by dsimp [x₁]; omega
            have hx11 : (x₁.2 : ℤ) = (x.2 : ℤ) + y 1 := by dsimp [x₁]; omega
            have hx20 : (x₂.1 : ℤ) = (x.1 : ℤ) + 2 * y 0 := by dsimp [x₂]; omega
            have hx21 : (x₂.2 : ℤ) = (x.2 : ℤ) + 2 * y 1 := by dsimp [x₂]; omega
            refine (isGridCatAt_def L x y).2 ⟨hy, x₁, x₂, hx10, hx11, hx20, hx21, ?_, ?_, ?_⟩
            · rwa [← torusExtension_toTorus2 L x, hx_eq]
            · have hs : toTorus2 x₁ = z + castStep (fun _ ↦ n) y := by
                rw [← hx_eq]
                have hadd : toTorus2 x + castStep (fun _ ↦ n) y = toTorus2 x₁ := by
                  simpa [one_zsmul] using
                    toTorus2_add_step x x₁ y 1 (by simpa using hx10) (by simpa using hx11)
                exact hadd.symm
              rwa [← torusExtension_toTorus2 L x₁, hs]
            · have hs : toTorus2 x₂ = z + (2 : ℤ) • castStep (fun _ ↦ n) y := by
                rw [← hx_eq]
                exact (toTorus2_add_step x x₂ y 2 hx20 hx21).symm
              rwa [← torusExtension_toTorus2 L x₂, hs]
  have hA1 : A₁.card ≤ 6 * n := by
    simp only [A₁, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc ((Finset.univ.filter fun a : Fin n ↦ a.1 < 2).card * n) *
          ((stepVectors 2).filter fun y ↦ y 0 = -1).card
        ≤ (2 * n) * 3 := Nat.mul_le_mul (Nat.mul_le_mul_right n (card_filter_lt_two_le n))
          (card_stepVectors2_coord_eq_le 0 (-1))
      _ = 6 * n := by ring
  have hA2 : A₂.card ≤ 6 * n := by
    simp only [A₂, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc ((Finset.univ.filter fun a : Fin n ↦ n ≤ a.1 + 2).card * n) *
          ((stepVectors 2).filter fun y ↦ y 0 = 1).card
        ≤ (2 * n) * 3 := Nat.mul_le_mul (Nat.mul_le_mul_right n (card_filter_add_two_ge_le n))
          (card_stepVectors2_coord_eq_le 0 1)
      _ = 6 * n := by ring
  have hA3 : A₃.card ≤ 6 * n := by
    simp only [A₃, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc (n * (Finset.univ.filter fun b : Fin n ↦ b.1 < 2).card) *
          ((stepVectors 2).filter fun y ↦ y 1 = -1).card
        ≤ (n * 2) * 3 := Nat.mul_le_mul (Nat.mul_le_mul_left n (card_filter_lt_two_le n))
          (card_stepVectors2_coord_eq_le 1 (-1))
      _ = 6 * n := by ring
  have hA4 : A₄.card ≤ 6 * n := by
    simp only [A₄, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc (n * (Finset.univ.filter fun b : Fin n ↦ n ≤ b.1 + 2).card) *
          ((stepVectors 2).filter fun y ↦ y 1 = 1).card
        ≤ (n * 2) * 3 := Nat.mul_le_mul (Nat.mul_le_mul_left n (card_filter_add_two_ge_le n))
          (card_stepVectors2_coord_eq_le 1 1)
      _ = 6 * n := by ring
  have hfrom_inj : Function.Injective (fun q : (Fin 2 → ZMod n) × (Fin 2 → ℤ) ↦
      (fromTorus2 q.1, q.2)) := fun q₁ q₂ h ↦ by
    have h1 := congrArg toTorus2 (Prod.ext_iff.1 h).1
    rw [toTorus2_fromTorus2, toTorus2_fromTorus2] at h1
    exact Prod.ext h1 (Prod.ext_iff.1 h).2
  calc countCat (torusExtension L) - countGridCat L
      = (W \ G).card := hdiff
    _ = ((W \ G).image (fun q ↦ (fromTorus2 q.1, q.2))).card :=
        (Finset.card_image_of_injective _ hfrom_inj).symm
    _ ≤ (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card := Finset.card_le_card hcover
    _ ≤ (A₁ ∪ A₂ ∪ A₃).card + A₄.card := Finset.card_union_le _ _
    _ ≤ ((A₁ ∪ A₂).card + A₃.card) + A₄.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (A₁.card + A₂.card + A₃.card) + A₄.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ 32 * n := by omega

/-- Sharp asymptotic upper bound `(3/2) n^2` for non-toroidal `CAT`s in an `n × n` grid. -/
theorem countGridCat_le {n : ℕ} [NeZero n] (L : (Fin n × Fin n) → Letter) :
    (countGridCat L : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  have h1 : (countGridCat L : ℝ) ≤ (countCat (torusExtension L) : ℝ) :=
    Nat.cast_le.2 (countGridCat_le_countCat_torusExtension L)
  have h2 := thm_multi_le (torusExtension L)
  norm_num at h2
  exact le_trans h1 h2

/-- `zmodStepVectors` form of the 2-dimensional grid gluing bound for `3 ≤ n` (`main.tex:82`). -/
theorem zmodCat_torusExtension_sub_countGridCat_le {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (L : (Fin n × Fin n) → Letter) :
    let zmodCats : ℕ :=
      (((Finset.univ : Finset (Fin 2 → ZMod n)) ×ˢ zmodStepVectors (fun _ ↦ n)).filter
        fun p ↦ torusExtension L p.1 = Letter.C ∧ torusExtension L (p.1 + p.2) = Letter.A ∧
          torusExtension L (p.1 + (2 : ℤ) • p.2) = Letter.T).card
    zmodCats - countGridCat L ≤ 32 * n := by
  dsimp only
  rw [← countCat_eq_zmod (fun _ ↦ hn) (torusExtension L)]
  exact countCat_torusExtension_sub_countGridCat_le L

end Papers.arxiv_2211_14887
