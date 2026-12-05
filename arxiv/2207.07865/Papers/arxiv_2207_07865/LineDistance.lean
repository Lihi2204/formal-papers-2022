module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.ConeAndPlane
public import Papers.arxiv_2207_07865.SumAbs
import Mathlib.Tactic.FinCases

/-!
# Sections 3.4.2–3.5: Distance to a Line, Wedges, Line Parameter Spaces, and Reference Lines

This module formalizes Sections 3.4.2–3.4.4 and Section 3.5 (lines, wedges, and active reference
lines) of *A new perspective on taxicab conic sections* (`arXiv:2207.07865`).

## Main declarations

* `wedgePlane`, `lineDoubleWedge`: the planes `P^i` containing
  the `i`-th coordinate axis and `ℓ_a`, and the double-wedges `W^i` bounded by `P^j` and `P^k`.
* `mem_lineDoubleWedge_iff_middleOfThree`: Lemma `\label{middlevaluelemma}`,
  characterized geometrically (`W^i`) and on `R = {y | y 0 + y 1 + y 2 = 1}`.
* `partialDist2_taxicabLine_of_ne_zero`,
  `infDist_taxicabLine_of_dominates_or_transitionallyDominates`,
  `infDist_taxicabLine_of_mem_doubleWedge`: Theorem `\label{disttolinethm}`
  (Equation `\eqref{disttolineeq}`) and minimal partial-distance decomposition.
* `IsSteepLine`, `IsShallowLine`,
  `IsTransitionalLine`, `IsIntermediateLine`,
  `IsHorizontalLine`: defining-line classifications (see `LineParamSpace` for `ℒ` and `ℒ'`).
* `refLine`, `HasActiveDistCoord`,
  `IsActiveRefLine`: reference lines `ρ^i = P^i ∩ S` and active reference lines.

## Source correspondence

* Section 3.4.2: `wedgePlane`, `lineDoubleWedge`,
  `mem_lineDoubleWedge_iff_middleOfThree`, `middlevaluelemma_ref_points`.
* Section 3.4.2:
  `partialDist2_taxicabLine_of_ne_zero`,
  `infDist_taxicabLine_of_dominates_or_transitionallyDominates`,
  `infDist_taxicabLine_of_mem_doubleWedge`, `infEDist_taxicabLine_eq_min_partialDist2`.
* Section 3.4.3–3.4.4 (`ℒ`, `ℒ'`): `IsSteepLine`, `IsShallowLine`, `IsTransitionalLine`,
  `IsIntermediateLine`, `IsHorizontalLine` (parameter spaces in `LineParamSpace`).
* Section 3.5 (`ρ^i`): `refLine`, `HasActiveDistCoord`, `IsActiveRefLine`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Metric Set
open scoped ENNReal

section Wedges

/-- Complementary coordinate pair `(j, k)` with `j < k` distinct from `i : Fin 3`. -/
def otherCoords (i : Fin 3) : Fin 3 × Fin 3 :=
  match i with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

theorem otherCoords_def (i : Fin 3) :
    otherCoords i = match i with | 0 => (1, 2) | 1 => (0, 2) | 2 => (0, 1) := rfl

@[simp]
theorem otherCoords_zero : otherCoords 0 = (1, 2) := rfl

@[simp]
theorem otherCoords_one : otherCoords 1 = (0, 2) := rfl

@[simp]
theorem otherCoords_two : otherCoords 2 = (0, 1) := rfl

theorem otherCoords_ne (i : Fin 3) :
    let p := otherCoords i
    i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 ≠ p.2 := by
  fin_cases i <;> decide

/-- The plane `P^i = {x ∈ ℝ³ | a_k x_j = a_j x_k}` containing the `i`-th coordinate axis and
`ℓ_a`. -/
def wedgePlane (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  let j := (otherCoords i).1
  let k := (otherCoords i).2
  {x | a k * x j = a j * x k}

theorem wedgePlane_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    wedgePlane a i = {x | a (otherCoords i).2 * x (otherCoords i).1 =
      a (otherCoords i).1 * x (otherCoords i).2} := rfl

@[simp]
theorem mem_wedgePlane_zero_iff {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ wedgePlane a 0 ↔ a 2 * x 1 = a 1 * x 2 := Iff.rfl

@[simp]
theorem mem_wedgePlane_one_iff {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ wedgePlane a 1 ↔ a 2 * x 0 = a 0 * x 2 := Iff.rfl

@[simp]
theorem mem_wedgePlane_two_iff {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ wedgePlane a 2 ↔ a 1 * x 0 = a 0 * x 1 := Iff.rfl

theorem taxicabLine_subset_wedgePlane (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    taxicabLine a ⊆ wedgePlane a i := by
  rintro x ⟨t, rfl⟩
  fin_cases i <;> dsimp only <;>
    simp [wedgePlane_def, otherCoords_zero, otherCoords_one, otherCoords_two] <;> ring

theorem axis_mem_wedgePlane (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) (c : ℝ) :
    (c • PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈ wedgePlane a i := by
  fin_cases i <;> dsimp only <;>
    simp [wedgePlane_def, otherCoords_zero, otherCoords_one, otherCoords_two]

/-- The double-wedge `W^i` formed by the two closed dihedral cones bounded by `P^j` and `P^k`
(`(j, k) = otherCoords i`) that do not have `P^i` as a boundary plane. -/
def lineDoubleWedge (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  let j := (otherCoords i).1
  let k := (otherCoords i).2
  {x | ∃ t u v : ℝ, (0 ≤ u ∧ 0 ≤ v ∨ u ≤ 0 ∧ v ≤ 0) ∧
    x = t • a +
      (u * a j) • (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) -
      (v * a k) • (PiLp.single 1 k (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))}

theorem lineDoubleWedge_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    lineDoubleWedge a i =
      let j := (otherCoords i).1
      let k := (otherCoords i).2
      {x | ∃ t u v : ℝ, (0 ≤ u ∧ 0 ≤ v ∨ u ≤ 0 ∧ v ≤ 0) ∧
        x = t • a +
          (u * a j) • (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) -
          (v * a k) • (PiLp.single 1 k (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} := rfl

/-- Explicit inequality characterization of the double-wedge `W^i` when all coordinates of `a`
are nonzero. -/
theorem mem_lineDoubleWedge_iff_between {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : ∀ m : Fin 3, a m ≠ 0) (i : Fin 3) :
    x ∈ lineDoubleWedge a i ↔
      (x (otherCoords i).1 / a (otherCoords i).1 ≤ x i / a i ∧
          x i / a i ≤ x (otherCoords i).2 / a (otherCoords i).2) ∨
        (x (otherCoords i).2 / a (otherCoords i).2 ≤ x i / a i ∧
          x i / a i ≤ x (otherCoords i).1 / a (otherCoords i).1) := by
  let j := (otherCoords i).1
  let k := (otherCoords i).2
  obtain ⟨hij, hik, hjk⟩ := otherCoords_ne i
  change i ≠ j at hij
  change i ≠ k at hik
  change j ≠ k at hjk
  rw [lineDoubleWedge_def, Set.mem_ofPred_eq]
  change (∃ t u v : ℝ, (0 ≤ u ∧ 0 ≤ v ∨ u ≤ 0 ∧ v ≤ 0) ∧
      x = t • a +
        (u * a j) • (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) -
        (v * a k) • (PiLp.single 1 k (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) ↔
    (x j / a j ≤ x i / a i ∧ x i / a i ≤ x k / a k) ∨
      (x k / a k ≤ x i / a i ∧ x i / a i ≤ x j / a j)
  constructor
  · rintro ⟨t, u, v, huv, rfl⟩
    have hxi : (t • a +
        (u * a j) • (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) -
        (v * a k) • (PiLp.single 1 k (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) i = t * a i := by
      simp [hij, hik]
    have hxj : (t • a +
        (u * a j) • (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) -
        (v * a k) • (PiLp.single 1 k (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) j =
        t * a j + u * a j := by
      simp [hjk]
    have hxk : (t • a +
        (u * a j) • (PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) -
        (v * a k) • (PiLp.single 1 k (1 : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) k =
        t * a k - v * a k := by
      simp [hjk.symm]
    rw [hxi, hxj, hxk, mul_div_cancel_right₀ _ (ha i)]
    have hdj : (t * a j + u * a j) / a j = t + u := by field_simp [ha j]
    have hdk : (t * a k - v * a k) / a k = t - v := by field_simp [ha k]
    rw [hdj, hdk]
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · intro hord
    let t := x i / a i
    let u := x j / a j - t
    let v := t - x k / a k
    refine ⟨t, u, v, ?_, ?_⟩
    · rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩
      · exact Or.inl ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩
    · ext m
      have hcov : m = i ∨ m = j ∨ m = k := by
        dsimp [j, k]
        fin_cases i <;> fin_cases m <;> decide
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      rcases hcov with hm | hm | hm
      · rw [hm]
        simp only [hij, hik, ↓reduceIte, mul_zero, add_zero, sub_zero]
        dsimp [t]; field_simp [ha i]
      · rw [hm]
        simp only [hjk, ↓reduceIte, mul_zero, sub_zero, mul_one]
        dsimp [u, t]; field_simp [ha j]; ring
      · rw [hm]
        simp only [hjk.symm, ↓reduceIte, mul_zero, add_zero, mul_one]
        dsimp [v, t]; field_simp [ha k]; ring

/-- Coordinate normalization `φ(x)_i = x_i / a_i` used in the proof of Lemma
`\label{middlevaluelemma}` to map `ℓ_a` to `ℓ_{(1,1,1)}` and `P^i` to `Q^i`. -/
noncomputable def lineCoordNormalize (a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 (x 0 / a 0) (x 1 / a 1) (x 2 / a 2)

theorem lineCoordNormalize_def (a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    lineCoordNormalize a x = mkVec3 (x 0 / a 0) (x 1 / a 1) (x 2 / a 2) := rfl

@[simp]
theorem lineCoordNormalize_apply (a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    lineCoordNormalize a x i = x i / a i := by
  fin_cases i <;> rfl

theorem lineCoordNormalize_wedgePlane {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : ∀ m : Fin 3, a m ≠ 0) (i : Fin 3) :
    x ∈ wedgePlane a i ↔ lineCoordNormalize a x ∈ wedgePlane (mkVec3 1 1 1) i := by
  fin_cases i
  · change x ∈ wedgePlane a 0 ↔ lineCoordNormalize a x ∈ wedgePlane (mkVec3 1 1 1) 0
    simp only [mem_wedgePlane_zero_iff, mkVec3_one, mkVec3_two, lineCoordNormalize_apply, one_mul]
    rw [div_eq_div_iff (ha 1) (ha 2)]; constructor <;> intro h <;> linarith
  · change x ∈ wedgePlane a 1 ↔ lineCoordNormalize a x ∈ wedgePlane (mkVec3 1 1 1) 1
    simp only [mem_wedgePlane_one_iff, mkVec3_zero, mkVec3_two, lineCoordNormalize_apply, one_mul]
    rw [div_eq_div_iff (ha 0) (ha 2)]; constructor <;> intro h <;> linarith
  · change x ∈ wedgePlane a 2 ↔ lineCoordNormalize a x ∈ wedgePlane (mkVec3 1 1 1) 2
    simp only [mem_wedgePlane_two_iff, mkVec3_zero, mkVec3_one, lineCoordNormalize_apply, one_mul]
    rw [div_eq_div_iff (ha 0) (ha 1)]; constructor <;> intro h <;> linarith

theorem lineCoordNormalize_doubleWedge {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : ∀ m : Fin 3, a m ≠ 0) (i : Fin 3) :
    x ∈ lineDoubleWedge a i ↔ lineCoordNormalize a x ∈ lineDoubleWedge (mkVec3 1 1 1) i := by
  have h1 : ∀ m : Fin 3, (mkVec3 1 1 1) m ≠ 0 := by
    intro m; fin_cases m <;> simp [mkVec3_def]
  rw [mem_lineDoubleWedge_iff_between ha i, mem_lineDoubleWedge_iff_between h1 i]
  fin_cases i <;> dsimp only <;>
    simp [otherCoords_zero, otherCoords_one, otherCoords_two]

/-- Lemma `\label{middlevaluelemma}`: when all three components of `a` are nonzero, `x ∈ W^i`
if and only if `x i / a i` is the middle (or a duplicated) value of
`{x 0 / a 0, x 1 / a 1, x 2 / a 2}`. -/
theorem mem_lineDoubleWedge_iff_middleOfThree {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : ∀ m : Fin 3, a m ≠ 0) (i : Fin 3) :
    x ∈ lineDoubleWedge a i ↔
      x i / a i = middleOfThree (x 0 / a 0) (x 1 / a 1) (x 2 / a 2) := by
  rw [mem_lineDoubleWedge_iff_between ha i]
  let y₀ := x 0 / a 0
  let y₁ := x 1 / a 1
  let y₂ := x 2 / a 2
  have hm : ∀ u v w : ℝ, u = middleOfThree u v w ↔ (v ≤ u ∧ u ≤ w) ∨ (w ≤ u ∧ u ≤ v) := by
    intro u v w
    rcases le_total u v with huv | hvu <;> rcases le_total v w with hvw | hwv <;>
      rcases le_total u w with huw | hwu
    · rw [middleOfThree_eq_of_le huv hvw]
      exact ⟨fun h ↦ Or.inl ⟨h.symm.le, huw⟩, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · rw [middleOfThree_eq_of_le huv hvw]
      exact ⟨fun h ↦ Or.inl ⟨h.symm.le, by linarith⟩,
        fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · rw [middleOfThree_comm₂₃, middleOfThree_eq_of_le huw hwv]
      exact ⟨fun h ↦ Or.inr ⟨h.symm.le, huv⟩, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · rw [middleOfThree_comm₂₃, middleOfThree_comm₁₂, middleOfThree_eq_of_le hwu huv]
      exact ⟨fun _ ↦ Or.inr ⟨hwu, huv⟩, fun _ ↦ rfl⟩
    · rw [middleOfThree_comm₁₂, middleOfThree_eq_of_le hvu huw]
      exact ⟨fun _ ↦ Or.inl ⟨hvu, huw⟩, fun _ ↦ rfl⟩
    · rw [middleOfThree_comm₁₂, middleOfThree_comm₂₃, middleOfThree_eq_of_le hvw hwu]
      exact ⟨fun h ↦ Or.inl ⟨hvu, h.le⟩, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · have hvw : v ≤ w := by linarith
      have hwu : w ≤ u := by linarith
      rw [middleOfThree_comm₁₂, middleOfThree_comm₂₃, middleOfThree_eq_of_le hvw hwu]
      exact ⟨fun h ↦ Or.inl ⟨hvu, huw⟩, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · rw [middleOfThree_comm₂₃, middleOfThree_comm₁₂, middleOfThree_comm₂₃,
        middleOfThree_eq_of_le hwv hvu]
      exact ⟨fun h ↦ Or.inr ⟨hwu, h.le⟩, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  fin_cases i
  · dsimp only [Fin.zero_eta]; rw [otherCoords_zero]; exact (hm y₀ y₁ y₂).symm
  · dsimp only [Fin.mk_one]; rw [otherCoords_one, middleOfThree_comm₁₂ y₀ y₁ y₂]
    exact (hm y₁ y₀ y₂).symm
  · dsimp only [Fin.reduceFinMk]
    rw [otherCoords_two, middleOfThree_comm₂₃ y₀ y₁ y₂, middleOfThree_comm₁₂ y₀ y₂ y₁]
    exact (hm y₂ y₀ y₁).symm

/-- Every `x ∈ P^i` lies in the intersection `W^j ∩ W^k` of the two adjacent double-wedges. -/
theorem wedgePlane_subset_doubleWedges {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : ∀ m : Fin 3, a m ≠ 0) (i : Fin 3) :
    wedgePlane a i =
      lineDoubleWedge a (otherCoords i).1 ∩ lineDoubleWedge a (otherCoords i).2 := by
  have heq_iff : ∀ u v w : ℝ, u = v ↔
      ((w ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ w)) ∧ ((w ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ w)) := by
    intro u v w
    constructor
    · rintro rfl
      exact ⟨(le_total w u).imp (fun h ↦ ⟨h, le_rfl⟩) (fun h ↦ ⟨le_rfl, h⟩),
        (le_total w u).imp (fun h ↦ ⟨h, le_rfl⟩) (fun h ↦ ⟨le_rfl, h⟩)⟩
    · rintro ⟨⟨_, _⟩ | ⟨_, _⟩, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> linarith
  fin_cases i
  · dsimp only [Fin.zero_eta]; ext x
    rw [mem_wedgePlane_zero_iff, mem_inter_iff, otherCoords_zero,
      mem_lineDoubleWedge_iff_between ha 1, mem_lineDoubleWedge_iff_between ha 2,
      otherCoords_one, otherCoords_two, ← mul_comm (x 1) (a 2), ← mul_comm (x 2) (a 1),
      ← div_eq_div_iff (ha 1) (ha 2)]
    dsimp only
    exact heq_iff (x 1 / a 1) (x 2 / a 2) (x 0 / a 0)
  · dsimp only [Fin.mk_one]; ext x
    rw [mem_wedgePlane_one_iff, mem_inter_iff, otherCoords_one,
      mem_lineDoubleWedge_iff_between ha 0, mem_lineDoubleWedge_iff_between ha 2,
      otherCoords_zero, otherCoords_two, ← mul_comm (x 0) (a 2), ← mul_comm (x 2) (a 0),
      ← div_eq_div_iff (ha 0) (ha 2)]
    dsimp only
    simpa [or_comm] using heq_iff (x 0 / a 0) (x 2 / a 2) (x 1 / a 1)
  · dsimp only [Fin.reduceFinMk]; ext x
    rw [mem_wedgePlane_two_iff, mem_inter_iff, otherCoords_two,
      mem_lineDoubleWedge_iff_between ha 0, mem_lineDoubleWedge_iff_between ha 1,
      otherCoords_zero, otherCoords_one, ← mul_comm (x 0) (a 1), ← mul_comm (x 1) (a 0),
      ← div_eq_div_iff (ha 0) (ha 1)]
    dsimp only
    simpa [or_comm] using heq_iff (x 0 / a 0) (x 1 / a 1) (x 2 / a 2)

/-- Explicit representative points on the reference plane `R = {y | y 0 + y 1 + y 2 = 1}`
(permutations of `(0, 1/4, 3/4)`) checking each of the six wedges in Lemma
`\label{middlevaluelemma}`. -/
theorem middlevaluelemma_ref_points :
    let u₁ := mkVec3 (1 / 4) 0 (3 / 4)
    let u₂ := mkVec3 (1 / 4) (3 / 4) 0
    let u₃ := mkVec3 0 (1 / 4) (3 / 4)
    let u₄ := mkVec3 (3 / 4) (1 / 4) 0
    let u₅ := mkVec3 0 (3 / 4) (1 / 4)
    let u₆ := mkVec3 (3 / 4) 0 (1 / 4)
    u₁ ∈ unitSumPlane ∩ lineDoubleWedge (mkVec3 1 1 1) 0 ∧
    u₂ ∈ unitSumPlane ∩ lineDoubleWedge (mkVec3 1 1 1) 0 ∧
    u₃ ∈ unitSumPlane ∩ lineDoubleWedge (mkVec3 1 1 1) 1 ∧
    u₄ ∈ unitSumPlane ∩ lineDoubleWedge (mkVec3 1 1 1) 1 ∧
    u₅ ∈ unitSumPlane ∩ lineDoubleWedge (mkVec3 1 1 1) 2 ∧
    u₆ ∈ unitSumPlane ∩ lineDoubleWedge (mkVec3 1 1 1) 2 := by
  have h1 : ∀ m : Fin 3, (mkVec3 1 1 1) m ≠ 0 := by
    intro m; fin_cases m <;> simp [mkVec3_def]
  simp only [mem_inter_iff, mem_unitSumPlane_iff, mem_lineDoubleWedge_iff_between h1,
    otherCoords_zero, otherCoords_one, otherCoords_two, mkVec3_zero, mkVec3_one, mkVec3_two]
  norm_num

end Wedges

section LineDistance

private lemma dist_linePoint_eq_sumAbsFn (a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    dist x (linePoint a t) = sumAbsFn x a t := by
  rw [dist_taxicab_fin3, sumAbsFn_apply, Fin.sum_univ_three]
  simp only [linePoint_apply, mul_comm t]

private lemma fin3_mem_triple {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  have hcard : ({i, j, k} : Finset (Fin 3)).card = Fintype.card (Fin 3) := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton, Fintype.card_fin]
  have huniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hm : m ∈ ({i, j, k} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ m
  simpa using hm

private lemma fin3_erase_eq_pair {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Finset.univ.erase i = {j, k} := by
  ext m
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hmi
    rcases fin3_mem_triple hij hik hjk m with rfl | rfl | rfl
    · exact absurd rfl hmi
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> [exact hij.symm; exact hik.symm]

private lemma line_partial_formula_eq {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hai : a i ≠ 0) :
    dist x (linePoint a (x i / a i)) =
      |x j - (a j / a i) * x i| + |x k - (a k / a i) * x i| := by
  rw [dist_taxicab_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun m ↦ |x m - linePoint a (x i / a i) m|)
    (Finset.mem_univ i)]
  have hi0 : |x i - linePoint a (x i / a i) i| = 0 := by
    simp only [linePoint_apply]
    have : x i - x i / a i * a i = 0 := by field_simp [hai]; ring
    rw [this, abs_zero]
  rw [hi0, zero_add, fin3_erase_eq_pair hij hik hjk, Finset.sum_pair hjk]
  simp only [linePoint_apply]
  rw [show x i / a i * a j = a j / a i * x i by ring,
    show x i / a i * a k = a k / a i * x i by ring]

/-- For distinct coordinates `i, j, k : Fin 3` with `a i ≠ 0`, the partial distance
`d_{j,k}(x, ℓ_a)` equals `|x j - (a j / a i) * x i| + |x k - (a k / a i) * x i|`. -/
theorem partialDist2_taxicabLine_of_ne_zero {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hai : a i ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    partialDist2 j k x (taxicabLine a) =
      ENNReal.ofReal (|x j - (a j / a i) * x i| + |x k - (a k / a i) * x i|) := by
  let t₀ := x i / a i
  have hslice : coordPlane x j k (taxicabLine a) = {linePoint a t₀} := by
    ext y
    simp only [mem_coordPlane_iff, mem_taxicabLine_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, hy⟩
      have hyi := hy i hij hik
      rw [linePoint_apply] at hyi
      have ht : t = t₀ := by
        dsimp [t₀]
        exact (eq_div_iff hai).mpr hyi
      rw [ht]
    · rintro rfl
      refine ⟨⟨t₀, rfl⟩, fun m hmj hmk ↦ ?_⟩
      have hmi : m = i := by
        rcases fin3_mem_triple hij hik hjk m with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hmj
        · exact absurd rfl hmk
      subst hmi
      simp only [linePoint_apply]
      dsimp [t₀]
      field_simp [hai]
  rw [partialDist2_def, hslice, Metric.infEDist_singleton, edist_dist,
    line_partial_formula_eq hij hik hjk hai]

private lemma infDist_taxicabLine_eq_of_isMinOn {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {t₀ : ℝ}
    (hmin : IsMinOn (sumAbsFn x a) Set.univ t₀) :
    Metric.infDist x (taxicabLine a) = dist x (linePoint a t₀) := by
  have hed : Metric.infEDist x (taxicabLine a) = edist x (linePoint a t₀) := by
    refine le_antisymm ?_ ?_
    · exact Metric.infEDist_le_edist_of_mem (linePoint_mem_taxicabLine a t₀)
    · rw [Metric.le_infEDist]
      rintro y ⟨t, rfl⟩
      rw [edist_dist, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [dist_linePoint_eq_sumAbsFn, dist_linePoint_eq_sumAbsFn]
      exact (isMinOn_univ_iff.mp hmin) t
  rw [Metric.infDist, hed, dist_edist]

/-- Theorem `\label{disttolinethm}` (dominant or transitionally dominant case): if `a i`
dominates or transitionally dominates the remaining coordinates (`a ≠ 0`), then `d(x, ℓ_a)` equals
`d_{j,k}(x, ℓ_a) = |x j - (a j / a i) x i| + |x k - (a k / a i) x i|`. -/
theorem infDist_taxicabLine_of_dominates_or_transitionallyDominates
    {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha : a ≠ 0) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdom : Dominates a i ∨ TransitionallyDominates a i)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    a i ≠ 0 ∧
      Metric.infDist x (taxicabLine a) = (partialDist2 j k x (taxicabLine a)).toReal ∧
      Metric.infDist x (taxicabLine a) =
        |x j - (a j / a i) * x i| + |x k - (a k / a i) * x i| ∧
      Metric.infDist x (taxicabLine a) = dist x (linePoint a (x i / a i)) := by
  have hai : a i ≠ 0 := by
    rcases hdom with hd | htd
    · exact ne_zero_of_dominates hd
    · have ha' : (fun m : Fin 3 ↦ a m) ≠ 0 := fun hfun ↦ ha (by ext m; exact congrFun hfun m)
      exact ne_zero_of_transitionallyDominates ha' htd
  have hmin : IsMinOn (sumAbsFn x a) Set.univ (x i / a i) := by
    rcases hdom with hd | htd
    · exact (sumAbsFn_isMinOn_of_dominates x a hd).1
    · exact sumAbsFn_isMinOn_of_transitionallyDominates x a hai htd
  have hdist := infDist_taxicabLine_eq_of_isMinOn hmin
  have hform := line_partial_formula_eq hij hik hjk hai (x := x)
  have hpd := partialDist2_taxicabLine_of_ne_zero hij hik hjk hai x
  refine ⟨hai, ?_, ?_, hdist⟩
  · rw [hdist, hform, hpd, ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  · rw [hdist, hform]

/-- Theorem `\label{disttolinethm}` (intermediate case): if `a` has no dominant or transitionally
dominant coordinate and `x ∈ W^i`, then `d(x, ℓ_a) = d_{j,k}(x, ℓ_a) = |x j - (a j / a i) x i| +
|x k - (a k / a i) x i|`. -/
theorem infDist_taxicabLine_of_mem_doubleWedge
    {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hnd : ∀ m : Fin 3, ¬ Dominates a m) (hntd : ∀ m : Fin 3, ¬ TransitionallyDominates a m)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ lineDoubleWedge a i) :
    (∀ m : Fin 3, a m ≠ 0) ∧
      Metric.infDist x (taxicabLine a) = (partialDist2 j k x (taxicabLine a)).toReal ∧
      Metric.infDist x (taxicabLine a) =
        |x j - (a j / a i) * x i| + |x k - (a k / a i) * x i| ∧
      Metric.infDist x (taxicabLine a) = dist x (linePoint a (x i / a i)) := by
  have ha_ne : ∀ m : Fin 3, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hnd hntd
  have hmid := (mem_lineDoubleWedge_iff_middleOfThree ha_ne i).mp hx
  have hmin_mid := sumAbsFn_fin3_isMinOn_middle x a ha_ne hnd
  rw [← hmid] at hmin_mid
  have hdist := infDist_taxicabLine_eq_of_isMinOn hmin_mid
  have hform := line_partial_formula_eq hij hik hjk (ha_ne i) (x := x)
  have hpd := partialDist2_taxicabLine_of_ne_zero hij hik hjk (ha_ne i) x
  refine ⟨ha_ne, ?_, ?_, hdist⟩
  · rw [hdist, hform, hpd, ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  · rw [hdist, hform]

/-- Every point `x` lies in at least one of the three double-wedges `W^0`, `W^1`, `W^2`
whenever `∀ m, a m ≠ 0`. -/
theorem exists_mem_lineDoubleWedge {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : ∀ m : Fin 3, a m ≠ 0) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    ∃ i : Fin 3, x ∈ lineDoubleWedge a i := by
  let y₀ := x 0 / a 0
  let y₁ := x 1 / a 1
  let y₂ := x 2 / a 2
  rcases le_total y₀ y₁ with h01 | h10 <;> rcases le_total y₁ y₂ with h12 | h21 <;>
    rcases le_total y₀ y₂ with h02 | h20
  · exact ⟨1, (mem_lineDoubleWedge_iff_between ha 1).mpr (Or.inl ⟨h01, h12⟩)⟩
  · exact ⟨1, (mem_lineDoubleWedge_iff_between ha 1).mpr (Or.inl ⟨h01, h12⟩)⟩
  · exact ⟨2, (mem_lineDoubleWedge_iff_between ha 2).mpr (Or.inl ⟨h02, h21⟩)⟩
  · exact ⟨0, (mem_lineDoubleWedge_iff_between ha 0).mpr (Or.inr ⟨h20, h01⟩)⟩
  · exact ⟨0, (mem_lineDoubleWedge_iff_between ha 0).mpr (Or.inl ⟨h10, h02⟩)⟩
  · exact ⟨2, (mem_lineDoubleWedge_iff_between ha 2).mpr (Or.inr ⟨h12, h20⟩)⟩
  · exact ⟨1, (mem_lineDoubleWedge_iff_between ha 1).mpr (Or.inr ⟨h21, h10⟩)⟩
  · exact ⟨1, (mem_lineDoubleWedge_iff_between ha 1).mpr (Or.inr ⟨h21, h10⟩)⟩

private lemma min_partialDist2_le_of_eq {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (i : Fin 3) (hai : a i ≠ 0)
    (hed : Metric.infEDist x (taxicabLine a) =
      ENNReal.ofReal (dist x (linePoint a (x i / a i)))) :
    min (partialDist2 0 1 x (taxicabLine a))
        (min (partialDist2 0 2 x (taxicabLine a)) (partialDist2 1 2 x (taxicabLine a))) ≤
      Metric.infEDist x (taxicabLine a) := by
  fin_cases i
  · dsimp only [Fin.zero_eta] at hai hed
    have hp := partialDist2_taxicabLine_of_ne_zero (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) hai x
    have hf := line_partial_formula_eq (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) hai (x := x)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans_eq (by rw [hp, ← hf, ← hed]))
  · dsimp only [Fin.mk_one] at hai hed
    have hp := partialDist2_taxicabLine_of_ne_zero (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) hai x
    have hf := line_partial_formula_eq (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) hai (x := x)
    exact (min_le_right _ _).trans ((min_le_left _ _).trans_eq (by rw [hp, ← hf, ← hed]))
  · dsimp only [Fin.reduceFinMk] at hai hed
    have hp := partialDist2_taxicabLine_of_ne_zero (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1) hai x
    have hf := line_partial_formula_eq (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1) hai (x := x)
    exact (min_le_left _ _).trans_eq (by rw [hp, ← hf, ← hed])

/-- Distance to a line `ℓ_a` equals `min {d_{0,1}(x, ℓ_a), d_{0,2}(x, ℓ_a), d_{1,2}(x, ℓ_a)}`.
-/
theorem infEDist_taxicabLine_eq_min_partialDist2 {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha : a ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist x (taxicabLine a) =
      min (partialDist2 0 1 x (taxicabLine a))
        (min (partialDist2 0 2 x (taxicabLine a)) (partialDist2 1 2 x (taxicabLine a))) := by
  refine le_antisymm ?_ ?_
  · exact le_min (infEDist_le_partialDist2 0 1 x _)
      (le_min (infEDist_le_partialDist2 0 2 x _) (infEDist_le_partialDist2 1 2 x _))
  · by_cases hex : ∃ i : Fin 3, Dominates a i ∨ TransitionallyDominates a i
    · obtain ⟨i, hi⟩ := hex
      have hai : a i ≠ 0 := by
        rcases hi with hd | htd
        · exact ne_zero_of_dominates hd
        · exact ne_zero_of_transitionallyDominates (fun hf ↦ ha (by ext m; exact congrFun hf m)) htd
      have hmin : IsMinOn (sumAbsFn x a) Set.univ (x i / a i) := by
        rcases hi with hd | htd
        · exact (sumAbsFn_isMinOn_of_dominates x a hd).1
        · exact sumAbsFn_isMinOn_of_transitionallyDominates x a hai htd
      have hdist := infDist_taxicabLine_eq_of_isMinOn hmin
      have hed : Metric.infEDist x (taxicabLine a) =
          ENNReal.ofReal (dist x (linePoint a (x i / a i))) := by
        rw [← hdist, Metric.infDist,
          ENNReal.ofReal_toReal (Metric.infEDist_ne_top (taxicabLine_nonempty a))]
      exact min_partialDist2_le_of_eq i hai hed
    · push Not at hex
      have hnd : ∀ m, ¬ Dominates a m := fun m ↦ (hex m).1
      have hntd : ∀ m, ¬ TransitionallyDominates a m := fun m ↦ (hex m).2
      have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hnd hntd
      obtain ⟨i, hi⟩ := exists_mem_lineDoubleWedge ha_ne x
      have hmin_mid := sumAbsFn_fin3_isMinOn_middle x a ha_ne hnd
      have hmid := (mem_lineDoubleWedge_iff_middleOfThree ha_ne i).mp hi
      rw [← hmid] at hmin_mid
      have hdist := infDist_taxicabLine_eq_of_isMinOn hmin_mid
      have hed : Metric.infEDist x (taxicabLine a) =
          ENNReal.ofReal (dist x (linePoint a (x i / a i))) := by
        rw [← hdist, Metric.infDist,
          ENNReal.ofReal_toReal (Metric.infEDist_ne_top (taxicabLine_nonempty a))]
      exact min_partialDist2_le_of_eq i (ha_ne i) hed

end LineDistance

section LineParameterSpaces

/-- A defining line `ℓ_a` is steep if `a 2` strictly dominates `a 0` and `a 1`. -/
def IsSteepLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  Dominates a 2

theorem isSteepLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsSteepLine a ↔ Dominates a 2 := Iff.rfl

/-- A defining line `ℓ_a` is shallow if `a 0` or `a 1` strictly dominates the other coordinates. -/
def IsShallowLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  Dominates a 0 ∨ Dominates a 1

theorem isShallowLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsShallowLine a ↔ Dominates a 0 ∨ Dominates a 1 := Iff.rfl

/-- A defining line `ℓ_a` (`a ≠ 0`) is transitional if some coordinate transitionally dominates
the other two. -/
def IsTransitionalLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  a ≠ 0 ∧ ∃ i : Fin 3, TransitionallyDominates a i

theorem isTransitionalLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsTransitionalLine a ↔ a ≠ 0 ∧ ∃ i : Fin 3, TransitionallyDominates a i := Iff.rfl

/-- A defining line `ℓ_a` (`a ≠ 0`) is intermediate if no coordinate dominates or transitionally
dominates the other two. -/
def IsIntermediateLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  a ≠ 0 ∧ (∀ i : Fin 3, ¬ Dominates a i) ∧ (∀ i : Fin 3, ¬ TransitionallyDominates a i)

theorem isIntermediateLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsIntermediateLine a ↔
      a ≠ 0 ∧ (∀ i : Fin 3, ¬ Dominates a i) ∧ (∀ i : Fin 3, ¬ TransitionallyDominates a i) :=
  Iff.rfl

/-- A defining line `ℓ_a` (`a ≠ 0`) is horizontal if `a 2 = 0`. -/
def IsHorizontalLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  a ≠ 0 ∧ a 2 = 0

theorem isHorizontalLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsHorizontalLine a ↔ a ≠ 0 ∧ a 2 = 0 := Iff.rfl

theorem isSteepLine_iff_of_z_eq_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    IsSteepLine a ↔ |a 0| + |a 1| < 1 := by
  have hf : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [isSteepLine_def, dominates_def, hf, Finset.sum_pair (by decide), ha2, abs_one]

theorem isShallowLine_iff_of_z_eq_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    IsShallowLine a ↔ |a 1| + 1 < |a 0| ∨ |a 0| + 1 < |a 1| := by
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext i; fin_cases i <;> simp
  rw [isShallowLine_def, dominates_def, dominates_def, hf0, hf1, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), ha2, abs_one]

theorem isTransitionalLine_iff_of_z_eq_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    IsTransitionalLine a ↔
      |a 0| + |a 1| = 1 ∨ |a 0| = |a 1| + 1 ∨ |a 1| = |a 0| + 1 := by
  have hne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext i; fin_cases i <;> simp
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [isTransitionalLine_def, and_iff_right hne]
  constructor
  · rintro ⟨i, hi⟩
    rw [transitionallyDominates_def] at hi
    fin_cases i
    · dsimp only [Fin.zero_eta] at hi
      rw [hf0, Finset.sum_pair (by decide), ha2, abs_one] at hi; exact Or.inr (Or.inl hi)
    · dsimp only [Fin.mk_one] at hi
      rw [hf1, Finset.sum_pair (by decide), ha2, abs_one] at hi; exact Or.inr (Or.inr hi)
    · dsimp only [Fin.reduceFinMk] at hi
      rw [hf2, Finset.sum_pair (by decide), ha2, abs_one] at hi; exact Or.inl hi.symm
  · rintro (h | h | h)
    · exact ⟨2, by rw [transitionallyDominates_def, hf2, Finset.sum_pair (by decide), ha2,
        abs_one, h]⟩
    · exact ⟨0, by rw [transitionallyDominates_def, hf0, Finset.sum_pair (by decide), ha2,
        abs_one, h]⟩
    · exact ⟨1, by rw [transitionallyDominates_def, hf1, Finset.sum_pair (by decide), ha2,
        abs_one, h]⟩

theorem isIntermediateLine_iff_of_z_eq_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    IsIntermediateLine a ↔
      1 < |a 0| + |a 1| ∧ |a 0| < |a 1| + 1 ∧ |a 1| < |a 0| + 1 := by
  have hne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext i; fin_cases i <;> simp
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [isIntermediateLine_def, and_iff_right hne]
  constructor
  · rintro ⟨hnd, hntd⟩
    have h0 := lt_of_le_of_ne (not_lt.mp (hnd 0)) (fun heq ↦ hntd 0 heq)
    have h1 := lt_of_le_of_ne (not_lt.mp (hnd 1)) (fun heq ↦ hntd 1 heq)
    have h2 := lt_of_le_of_ne (not_lt.mp (hnd 2)) (fun heq ↦ hntd 2 heq)
    rw [hf0, Finset.sum_pair (by decide), ha2, abs_one] at h0
    rw [hf1, Finset.sum_pair (by decide), ha2, abs_one] at h1
    rw [hf2, Finset.sum_pair (by decide), ha2, abs_one] at h2
    exact ⟨h2, h0, h1⟩
  · rintro ⟨h2, h0, h1⟩
    constructor <;> intro i <;> fin_cases i
    · dsimp only [Fin.zero_eta]; rw [dominates_def, hf0, Finset.sum_pair (by decide), ha2, abs_one]
      linarith
    · dsimp only [Fin.mk_one]; rw [dominates_def, hf1, Finset.sum_pair (by decide), ha2, abs_one]
      linarith
    · dsimp only [Fin.reduceFinMk]
      rw [dominates_def, hf2, Finset.sum_pair (by decide), ha2, abs_one]; linarith
    · dsimp only [Fin.zero_eta]
      rw [transitionallyDominates_def, hf0, Finset.sum_pair (by decide), ha2, abs_one]; linarith
    · dsimp only [Fin.mk_one]
      rw [transitionallyDominates_def, hf1, Finset.sum_pair (by decide), ha2, abs_one]; linarith
    · dsimp only [Fin.reduceFinMk]
      rw [transitionallyDominates_def, hf2, Finset.sum_pair (by decide), ha2, abs_one]; linarith

/-- Every nonzero defining line `ℓ_a` is steep, shallow, transitional, or intermediate. -/
theorem line_classification_quadrichotomy {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha : a ≠ 0) :
    IsSteepLine a ∨ IsShallowLine a ∨ IsTransitionalLine a ∨ IsIntermediateLine a := by
  by_cases hd2 : Dominates a 2
  · exact Or.inl hd2
  · by_cases hd01 : Dominates a 0 ∨ Dominates a 1
    · exact Or.inr (Or.inl hd01)
    · by_cases htd : ∃ i : Fin 3, TransitionallyDominates a i
      · exact Or.inr (Or.inr (Or.inl ⟨ha, htd⟩))
      · push Not at hd01 htd
        refine Or.inr (Or.inr (Or.inr ⟨ha, fun i ↦ ?_, htd⟩))
        fin_cases i
        · exact hd01.1
        · exact hd01.2
        · exact hd2

theorem isShallowOrTransitional_of_isHorizontalLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) : IsShallowLine a ∨ IsTransitionalLine a := by
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext i; fin_cases i <;> simp
  rcases lt_trichotomy (|a 0|) (|a 1|) with hlt | heq | hgt
  · refine Or.inl (Or.inr ?_)
    rw [dominates_def, hf1, Finset.sum_pair (by decide), hh.2, abs_zero, add_zero]
    exact hlt
  · refine Or.inr ⟨hh.1, 0, ?_⟩
    rw [transitionallyDominates_def, hf0, Finset.sum_pair (by decide), hh.2, abs_zero, add_zero]
    exact heq
  · refine Or.inl (Or.inl ?_)
    rw [dominates_def, hf0, Finset.sum_pair (by decide), hh.2, abs_zero, add_zero]
    exact hgt

end LineParameterSpaces

section ReferenceLines

/-- Reference line `ρ^i = P^i ∩ S` in the slicing plane `S = {x | x 2 = 1}`. -/
def refLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  wedgePlane a i ∩ slicingPlane

theorem refLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    refLine a i = wedgePlane a i ∩ slicingPlane := rfl

@[simp]
theorem mem_refLine_iff {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i : Fin 3} :
    x ∈ refLine a i ↔ x ∈ wedgePlane a i ∧ x ∈ slicingPlane := Iff.rfl

theorem mem_refLine_zero_iff_of_z_eq_one {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    x ∈ refLine a 0 ↔ x 1 = a 1 ∧ x 2 = 1 := by
  simp only [mem_refLine_iff, mem_wedgePlane_zero_iff, mem_slicingPlane_iff, ha2, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simpa [h2] using h1, h2⟩

theorem mem_refLine_one_iff_of_z_eq_one {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    x ∈ refLine a 1 ↔ x 0 = a 0 ∧ x 2 = 1 := by
  simp only [mem_refLine_iff, mem_wedgePlane_one_iff, mem_slicingPlane_iff, ha2, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simpa [h2] using h1, h2⟩

theorem mem_refLine_two_iff {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ refLine a 2 ↔ a 1 * x 0 = a 0 * x 1 ∧ x 2 = 1 := by
  simp only [mem_refLine_iff, mem_wedgePlane_two_iff, mem_slicingPlane_iff]

/-- Canonical dominant or transitionally dominant coordinate index predicate (`2` prioritized
for transitionally steep lines; false for all `k` iff `ℓ_a` is intermediate). -/
def HasActiveDistCoord (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (k : Fin 3) : Prop :=
  match k with
  | 2 => Dominates a 2 ∨ TransitionallyDominates a 2
  | 0 => ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) ∧
      (Dominates a 0 ∨ TransitionallyDominates a 0)
  | 1 => ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) ∧
      ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) ∧
      (Dominates a 1 ∨ TransitionallyDominates a 1)

theorem hasActiveDistCoord_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (k : Fin 3) :
    HasActiveDistCoord a k ↔
      match k with
      | 2 => Dominates a 2 ∨ TransitionallyDominates a 2
      | 0 => ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) ∧
          (Dominates a 0 ∨ TransitionallyDominates a 0)
      | 1 => ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) ∧
          ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) ∧
          (Dominates a 1 ∨ TransitionallyDominates a 1) := Iff.rfl

theorem dominates_or_transitionallyDominates_of_hasActiveDistCoord
    {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {k : Fin 3} (hk : HasActiveDistCoord a k) :
    Dominates a k ∨ TransitionallyDominates a k := by
  fin_cases k
  · exact hk.2
  · exact hk.2.2
  · exact hk

theorem not_hasActiveDistCoord_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha : a ≠ 0) :
    (∀ k : Fin 3, ¬ HasActiveDistCoord a k) ↔ IsIntermediateLine a := by
  rw [isIntermediateLine_def, and_iff_right ha]
  constructor
  · intro hno
    have h2 : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := hno 2
    have h0 : ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) :=
      fun hd0 ↦ hno 0 ⟨h2, hd0⟩
    have h1 : ¬ (Dominates a 1 ∨ TransitionallyDominates a 1) :=
      fun hd1 ↦ hno 1 ⟨h2, h0, hd1⟩
    push Not at h2 h0 h1
    constructor <;> intro i <;> fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h0.2
    · exact h1.2
    · exact h2.2
  · rintro ⟨hnd, hntd⟩ k
    intro hk
    rcases dominates_or_transitionallyDominates_of_hasActiveDistCoord hk with hd | htd
    · exact hnd k hd
    · exact hntd k htd

theorem hasActiveDistCoord_two_of_steep {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hs : IsSteepLine a) : HasActiveDistCoord a 2 :=
  Or.inl hs

theorem hasActiveDistCoord_two_of_transitionallySteep {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (ht : |a 0| + |a 1| = 1) : HasActiveDistCoord a 2 := by
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
  exact Or.inr (by rw [transitionallyDominates_def, hf2, Finset.sum_pair (by decide), ha2,
    abs_one, ht])

theorem hasActiveDistCoord_horizontal {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hh : IsHorizontalLine a) :
    ∃ k : Fin 3, HasActiveDistCoord a k ∧ k ≠ 2 := by
  have h2not : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := by
    have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
    rw [dominates_def, transitionallyDominates_def, hf2, Finset.sum_pair (by decide), hh.2,
      abs_zero]
    have hpos : 0 < |a 0| + |a 1| := by
      by_contra hle
      push Not at hle
      apply hh.1
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta]; exact abs_nonpos_iff.mp (by linarith [abs_nonneg (a 1)])
      · dsimp only [Fin.mk_one]; exact abs_nonpos_iff.mp (by linarith [abs_nonneg (a 0)])
      · exact hh.2
    rintro (h | h) <;> linarith
  rcases isShallowOrTransitional_of_isHorizontalLine hh with (h0 | h1) | ⟨_, k, htd⟩
  · exact ⟨0, ⟨h2not, Or.inl h0⟩, by decide⟩
  · have hnot0 : ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) := by
      rintro (hd0 | htd0)
      · exact not_dominates_of_dominates_ne h1 (by decide : (0 : Fin 3) ≠ 1) hd0
      · exact not_transitionallyDominates_of_dominates h1 htd0
    exact ⟨1, ⟨h2not, hnot0, Or.inl h1⟩, by decide⟩
  · have hk2 : k ≠ 2 := by
      rintro rfl
      exact h2not (Or.inr htd)
    fin_cases k
    · exact ⟨0, ⟨h2not, Or.inr htd⟩, by decide⟩
    · by_cases h0 : Dominates a 0 ∨ TransitionallyDominates a 0
      · exact ⟨0, ⟨h2not, h0⟩, by decide⟩
      · exact ⟨1, ⟨h2not, h0, Or.inr htd⟩, by decide⟩
    · exact absurd rfl hk2

/-- Active reference lines for `ℓ_a`: all three `ρ^0, ρ^1, ρ^2` when `ℓ_a` is intermediate
(and non-horizontal), `ρ^i` (`i ≠ k`) when non-intermediate non-horizontal with active distance
coordinate `k`, and `ρ^2` alone when `ℓ_a` is horizontal. -/
def IsActiveRefLine (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) : Prop :=
  (a 2 = 0 ∧ i = 2) ∨ (a 2 ≠ 0 ∧ ∀ k : Fin 3, HasActiveDistCoord a k → i ≠ k)

theorem isActiveRefLine_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    IsActiveRefLine a i ↔
      (a 2 = 0 ∧ i = 2) ∨ (a 2 ≠ 0 ∧ ∀ k : Fin 3, HasActiveDistCoord a k → i ≠ k) := Iff.rfl

theorem isActiveRefLine_of_intermediate {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 ≠ 0)
    (hi : IsIntermediateLine a) (i : Fin 3) : IsActiveRefLine a i := by
  rw [isActiveRefLine_def]
  exact Or.inr ⟨ha2, fun k hk ↦ absurd hk ((not_hasActiveDistCoord_iff hi.1).mpr hi k)⟩

theorem isActiveRefLine_of_horizontal {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hh : IsHorizontalLine a)
    (i : Fin 3) : IsActiveRefLine a i ↔ i = 2 := by
  rw [isActiveRefLine_def]
  constructor
  · rintro (⟨_, hi⟩ | ⟨hne, _⟩)
    · exact hi
    · exact absurd hh.2 hne
  · intro hi
    exact Or.inl ⟨hh.2, hi⟩

theorem isActiveRefLine_of_z_eq_one_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (i : Fin 3) :
    IsActiveRefLine a i ↔ ∀ k : Fin 3, HasActiveDistCoord a k → i ≠ k := by
  rw [isActiveRefLine_def, ha2]
  simp

private lemma active_coord_or_intermediate {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha : a ≠ 0) :
    IsIntermediateLine a ∨ ∃ k : Fin 3, HasActiveDistCoord a k := by
  by_cases hex : ∃ k : Fin 3, HasActiveDistCoord a k
  · exact Or.inr hex
  · push Not at hex
    exact Or.inl ((not_hasActiveDistCoord_iff ha).mp hex)

/-- Distance to `ℓ_a` along an active reference line `ρ^0` (`a 2 = 1`) reduces to `|x 0 - a 0|`.
-/
theorem infDist_taxicabLine_on_refLine_zero {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hact : IsActiveRefLine a 0) (hx : x ∈ refLine a 0) :
    Metric.infDist x (taxicabLine a) = |x 0 - a 0| := by
  have hx' := (mem_refLine_zero_iff_of_z_eq_one ha2).mp hx
  have hne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hact' := (isActiveRefLine_of_z_eq_one_iff ha2 0).mp hact
  rcases active_coord_or_intermediate hne with hi | ⟨k, hk⟩
  · have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
    have hW : x ∈ lineDoubleWedge a 1 := by
      rw [mem_lineDoubleWedge_iff_between ha_ne 1]
      dsimp only [otherCoords_one]
      have hx2 : x 2 / a 2 = 1 := by rw [hx'.2, ha2, div_one]
      have hx1 : x 1 / a 1 = 1 := by rw [hx'.1, div_self (ha_ne 1)]
      rw [hx1, hx2]
      exact (le_total (x 0 / a 0) 1).imp (fun h ↦ ⟨h, le_rfl⟩) (fun h ↦ ⟨le_rfl, h⟩)
    have hdist := (infDist_taxicabLine_of_mem_doubleWedge hi.2.1 hi.2.2
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
      hW).2.2.1
    rw [hdist, hx'.1, hx'.2, ha2, div_mul_cancel₀ _ (ha_ne 1), div_mul_cancel₀ _ (ha_ne 1),
      sub_self, abs_zero, add_zero]
  · have hne0 := hact' k hk
    have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
    fin_cases k
    · exact absurd rfl hne0
    · have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hne
        (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
        hdom x
      have ha1 : a 1 ≠ 0 := hres.1
      rw [hres.2.2.1, hx'.1, hx'.2, ha2, div_mul_cancel₀ _ ha1, div_mul_cancel₀ _ ha1,
        sub_self, abs_zero, add_zero]
    · have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hne
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
        hdom x
      rw [hres.2.2.1, hx'.1, hx'.2, ha2, div_one, mul_one, div_one, mul_one, sub_self, abs_zero,
        add_zero]

/-- Distance to `ℓ_a` along active `ρ^1` (`a 2 = 1`) reduces to `|x 1 - a 1|`. -/
theorem infDist_taxicabLine_on_refLine_one {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hact : IsActiveRefLine a 1) (hx : x ∈ refLine a 1) :
    Metric.infDist x (taxicabLine a) = |x 1 - a 1| := by
  have hx' := (mem_refLine_one_iff_of_z_eq_one ha2).mp hx
  have hne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hact' := (isActiveRefLine_of_z_eq_one_iff ha2 1).mp hact
  rcases active_coord_or_intermediate hne with hi | ⟨k, hk⟩
  · have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
    have hW : x ∈ lineDoubleWedge a 0 := by
      rw [mem_lineDoubleWedge_iff_between ha_ne 0]
      dsimp only [otherCoords_zero]
      have hx2 : x 2 / a 2 = 1 := by rw [hx'.2, ha2, div_one]
      have hx0 : x 0 / a 0 = 1 := by rw [hx'.1, div_self (ha_ne 0)]
      rw [hx0, hx2]
      exact (le_total (x 1 / a 1) 1).imp (fun h ↦ ⟨h, le_rfl⟩) (fun h ↦ ⟨le_rfl, h⟩)
    have hdist := (infDist_taxicabLine_of_mem_doubleWedge hi.2.1 hi.2.2
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      hW).2.2.1
    rw [hdist, hx'.1, hx'.2, ha2, div_mul_cancel₀ _ (ha_ne 0), div_mul_cancel₀ _ (ha_ne 0),
      sub_self, abs_zero, add_zero]
  · have hne1 := hact' k hk
    have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
    fin_cases k
    · have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hne
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
        hdom x
      have ha0 : a 0 ≠ 0 := hres.1
      rw [hres.2.2.1, hx'.1, hx'.2, ha2, div_mul_cancel₀ _ ha0, div_mul_cancel₀ _ ha0,
        sub_self, abs_zero, add_zero]
    · exact absurd rfl hne1
    · have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hne
        (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
        hdom x
      rw [hres.2.2.1, hx'.1, hx'.2, ha2, div_one, mul_one, div_one, mul_one, sub_self, abs_zero,
        zero_add]

/-- Distance to `ℓ_a` along active `ρ^2` (`a 2 = 1`) reduces to `|1 - x 0 / a 0|` (when
`|a 0| ≥ |a 1|`, `a 0 ≠ 0`) or `|1 - x 1 / a 1|` (when `|a 1| ≥ |a 0|`, `a 1 ≠ 0`). -/
theorem infDist_taxicabLine_on_refLine_two_of_le {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hact : IsActiveRefLine a 2) (hx : x ∈ refLine a 2) :
    (|a 1| ≤ |a 0| → a 0 ≠ 0 → Metric.infDist x (taxicabLine a) = |1 - x 0 / a 0|) ∧
    (|a 0| ≤ |a 1| → a 1 ≠ 0 → Metric.infDist x (taxicabLine a) = |1 - x 1 / a 1|) := by
  have hx' := mem_refLine_two_iff.mp hx
  have hne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hact' := (isActiveRefLine_of_z_eq_one_iff ha2 2).mp hact
  have hrel0 : ∀ (ha0 : a 0 ≠ 0), x 1 = (a 1 / a 0) * x 0 := by
    intro ha0
    have hmul : a 0 * x 1 = a 1 * x 0 := hx'.1.symm
    field_simp [ha0]
    linarith
  have hrel1 : ∀ (ha1 : a 1 ≠ 0), x 0 = (a 0 / a 1) * x 1 := by
    intro ha1
    have hmul : a 1 * x 0 = a 0 * x 1 := hx'.1
    field_simp [ha1]
    linarith
  have h0_eq : ∀ ha0 : a 0 ≠ 0,
      |x 1 - a 1 / a 0 * x 0| + |x 2 - a 2 / a 0 * x 0| = |1 - x 0 / a 0| := by
    intro ha0
    rw [hrel0 ha0, sub_self, abs_zero, zero_add, hx'.2, ha2]
    congr 1
    field_simp [ha0]
  have h1_eq : ∀ ha1 : a 1 ≠ 0,
      |x 0 - a 0 / a 1 * x 1| + |x 2 - a 2 / a 1 * x 1| = |1 - x 1 / a 1| := by
    intro ha1
    rw [hrel1 ha1, sub_self, abs_zero, zero_add, hx'.2, ha2]
    congr 1
    field_simp [ha1]
  have h1_from_0 : ∀ ha0 : a 0 ≠ 0, ∀ ha1 : a 1 ≠ 0, |1 - x 0 / a 0| = |1 - x 1 / a 1| := by
    intro ha0 ha1
    rw [hrel0 ha0]
    congr 1
    field_simp [ha0, ha1]
  rcases active_coord_or_intermediate hne with hi | ⟨k, hk⟩
  · have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
    have hW0 : x ∈ lineDoubleWedge a 0 := by
      rw [mem_lineDoubleWedge_iff_between ha_ne 0]
      dsimp only [otherCoords_zero]
      have h01 : x 0 / a 0 = x 1 / a 1 := by
        rw [hrel0 (ha_ne 0)]
        field_simp [ha_ne 0, ha_ne 1]
      rw [h01, hx'.2, ha2, div_one]
      exact (le_total (x 1 / a 1) 1).imp (fun h ↦ ⟨le_rfl, h⟩) (fun h ↦ ⟨h, le_rfl⟩)
    have hdist := (infDist_taxicabLine_of_mem_doubleWedge hi.2.1 hi.2.2
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      hW0).2.2.1
    constructor
    · intro _ ha0
      rw [hdist, h0_eq ha0]
    · intro _ ha1
      rw [hdist, h0_eq (ha_ne 0), h1_from_0 (ha_ne 0) ha1]
  · have hne2 := hact' k hk
    have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
    fin_cases k
    · have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hne
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
        hdom x
      have ha0 : a 0 ≠ 0 := hres.1
      constructor
      · intro _ _; rw [hres.2.2.1, h0_eq ha0]
      · intro _ ha1; rw [hres.2.2.1, h0_eq ha0, h1_from_0 ha0 ha1]
    · have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hne
        (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
        hdom x
      have ha1 : a 1 ≠ 0 := hres.1
      constructor
      · intro _ ha0; rw [hres.2.2.1, h1_eq ha1, ← h1_from_0 ha0 ha1]
      · intro _ _; rw [hres.2.2.1, h1_eq ha1]
    · exact absurd rfl hne2

end ReferenceLines

end Papers.arxiv_2207_07865
