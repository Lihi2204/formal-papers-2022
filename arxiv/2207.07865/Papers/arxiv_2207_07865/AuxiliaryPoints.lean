module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.SectionConstruction
import Mathlib.Tactic.FinCases

/-!
# Section 4.3 (Part 1): Auxiliary Points on `P^S`

This module formalizes the auxiliary points on `P^S` in Section 4.3 of *A new perspective on
taxicab conic sections* (`arXiv:2207.07865`, Theorem `\label{auxpointthm}`, `\kappa`-independence,
active auxiliary points, auxiliary points at infinity, and ray-alignment lemmas). The ray-based
construction is in `AuxiliaryConstruction`.

## Main declarations

* `auxPoint01`, `auxPoint02`, `auxPoint12`, `auxPoint`, `auxPointDenom`, `IsFiniteAuxPoint`,
  `IsInfiniteAuxPoint`: the six auxiliary points on `P^S` and their denominators (independent of
  `\kappa`).
* `vertexLine`: the line `\gamma^{i s_i j s_j}` defined by vertices `v^{i s_i}` and `v^{j s_j}`.
* `vertexLine_inter_eq_singleton_auxPoint`: Theorem `\label{auxpointthm}`.
* `isInfiniteAuxPoint_iff_disjoint_vertexLine_planeSliceLine`: characterization of auxiliary
  points at infinity via parallel vertex lines.
* `IsActiveAuxPoint`, `activeAuxPoints_card_of_isIntermediateLine`,
  `activeAuxPoints_card_of_not_isIntermediateLine`: active auxiliary points and their count
  (`3` if intermediate, `2` otherwise).
* `sub_auxPoint_eq_ratio_smul`, `sameRay_auxPoint_of_adjacentVertices`,
  `complementaryRays_eq_union_auxPoint_rays`, `closedRay_auxPoint_eq_of_adjacentToInfVertex`:
  collinearity and ray-alignment lemmas relative to `auxPoint a A i j s`.

## Source correspondence

* Section 4.3: `auxPoint01`, `auxPoint02`, `auxPoint12`, `auxPoint`,
  `vertexLine`, `auxPoint_mem_planeSliceLine`, `auxPoint_mem_vertexLine`,
  `vertexLine_inter_eq_singleton_auxPoint`.
* Section 4.3 (active auxiliary points and ray alignment):
  `IsActiveAuxPoint`, `activeAuxPoints_card_of_isIntermediateLine`,
  `activeAuxPoints_card_of_not_isIntermediateLine`, `sub_auxPoint_eq_ratio_smul`,
  `sameRay_auxPoint_of_adjacentVertices`, `complementaryRays_eq_union_auxPoint_rays`,
  `closedRay_auxPoint_eq_of_adjacentToInfVertex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section AuxPointDefinitions

private lemma signReal_beq (a b : Bool) : signReal (a == b) = signReal a * signReal b := by
  cases a <;> cases b <;> norm_num

private lemma signReal_sq (s : Bool) : signReal s ^ 2 = 1 := by rw [sq, signReal_mul_self]

private lemma eq_of_signReal_mul_pos {a b : Bool} (h : 0 < signReal a * signReal b) : a = b := by
  cases a <;> cases b <;> simp only [signReal_true, signReal_false] at h <;>
    first | rfl | linarith

private lemma fin3_eq_of {x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext m; fin_cases m <;> assumption

private lemma signReal_mul_cancel_zero {s₁ s₂ : Bool} {c d : ℝ}
    (h : c = -(signReal s₁ * signReal s₂) * d) : signReal s₁ * c + signReal s₂ * d = 0 := by
  rw [h]; cases s₁ <;> cases s₂ <;> simp

/-- Denominator `signReal s * A 0 - A 1` for the auxiliary points `w^{1,2±}`. -/
def auxPoint01Denom (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : ℝ := signReal s * A 0 - A 1

theorem auxPoint01Denom_def (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint01Denom A s = signReal s * A 0 - A 1 := by rfl

private lemma neg_add_signReal_eq_auxPoint01Denom (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    -A 0 + signReal s * A 1 = -signReal s * auxPoint01Denom A s := by
  rw [auxPoint01Denom_def]; cases s <;> simp <;> ring

/-- Auxiliary point `w^{1,2±}` (`s = true` for `+`, `s = false` for `-`) associated to
reference lines `ρ^0` and `ρ^1`. Totalized when `auxPoint01Denom A s = 0`. -/
noncomputable def auxPoint01 (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 ((signReal s * A 1 * a 0 + A 1 * a 1 + planeDelta A) / (-A 0 + signReal s * A 1))
    ((A 0 * a 0 + signReal s * A 0 * a 1 + planeDelta A) / auxPoint01Denom A s) 1

theorem auxPoint01_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint01 a A s = mkVec3
      ((signReal s * A 1 * a 0 + A 1 * a 1 + planeDelta A) / (-A 0 + signReal s * A 1))
      ((A 0 * a 0 + signReal s * A 0 * a 1 + planeDelta A) / auxPoint01Denom A s) 1 := by rfl

@[simp] theorem auxPoint01_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : auxPoint01 a A s 0 =
    (signReal s * A 1 * a 0 + A 1 * a 1 + planeDelta A) / (-A 0 + signReal s * A 1) := by rfl

@[simp] theorem auxPoint01_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : auxPoint01 a A s 1 =
    (A 0 * a 0 + signReal s * A 0 * a 1 + planeDelta A) / auxPoint01Denom A s := by rfl

@[simp] theorem auxPoint01_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint01 a A s 2 = 1 := by rfl

/-- Denominator `A 0 * a 0 + A 1 * a 1 + signReal s * A 0` for `w^{1,3±}`. -/
def auxPoint02Denom (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : ℝ :=
  A 0 * a 0 + A 1 * a 1 + signReal s * A 0

theorem auxPoint02Denom_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint02Denom a A s = A 0 * a 0 + A 1 * a 1 + signReal s * A 0 := by rfl

/-- Auxiliary point `w^{1,3±}` (`s = true` for `+`, `s = false` for `-`) associated to
reference lines `ρ^0` and `ρ^2`. Totalized when `auxPoint02Denom a A s = 0`. -/
noncomputable def auxPoint02 (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 (-(planeDelta A * a 0 + signReal s * A 1 * a 1 + signReal s * planeDelta A) /
      auxPoint02Denom a A s)
    ((signReal s * A 0 * a 1 - planeDelta A * a 1) / auxPoint02Denom a A s) 1

theorem auxPoint02_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint02 a A s = mkVec3 (-(planeDelta A * a 0 + signReal s * A 1 * a 1 +
      signReal s * planeDelta A) / auxPoint02Denom a A s)
      ((signReal s * A 0 * a 1 - planeDelta A * a 1) / auxPoint02Denom a A s) 1 := by rfl

@[simp] theorem auxPoint02_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : auxPoint02 a A s 0 =
    -(planeDelta A * a 0 + signReal s * A 1 * a 1 + signReal s * planeDelta A) /
      auxPoint02Denom a A s := by rfl

@[simp] theorem auxPoint02_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : auxPoint02 a A s 1 =
    (signReal s * A 0 * a 1 - planeDelta A * a 1) / auxPoint02Denom a A s := by rfl

@[simp] theorem auxPoint02_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint02 a A s 2 = 1 := by rfl

/-- Denominator `A 0 * a 0 + A 1 * a 1 + signReal s * A 1` for `w^{2,3±}`. -/
def auxPoint12Denom (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : ℝ :=
  A 0 * a 0 + A 1 * a 1 + signReal s * A 1

theorem auxPoint12Denom_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint12Denom a A s = A 0 * a 0 + A 1 * a 1 + signReal s * A 1 := by rfl

/-- Auxiliary point `w^{2,3±}` (`s = true` for `+`, `s = false` for `-`) associated to
reference lines `ρ^1` and `ρ^2`. Totalized when `auxPoint12Denom a A s = 0`. -/
noncomputable def auxPoint12 (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 ((signReal s * A 1 * a 0 - planeDelta A * a 0) / auxPoint12Denom a A s)
    (-(signReal s * A 0 * a 0 + planeDelta A * a 1 + signReal s * planeDelta A) /
      auxPoint12Denom a A s) 1

theorem auxPoint12_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint12 a A s = mkVec3 ((signReal s * A 1 * a 0 - planeDelta A * a 0) /
      auxPoint12Denom a A s) (-(signReal s * A 0 * a 0 + planeDelta A * a 1 +
        signReal s * planeDelta A) / auxPoint12Denom a A s) 1 := by rfl

@[simp] theorem auxPoint12_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : auxPoint12 a A s 0 =
    (signReal s * A 1 * a 0 - planeDelta A * a 0) / auxPoint12Denom a A s := by rfl

@[simp] theorem auxPoint12_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) : auxPoint12 a A s 1 =
    -(signReal s * A 0 * a 0 + planeDelta A * a 1 + signReal s * planeDelta A) /
      auxPoint12Denom a A s := by rfl

@[simp] theorem auxPoint12_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint12 a A s 2 = 1 := by rfl

/-- Sign-parity map matching `(s₁ == s₂)` for the two vertex lines passing through
`auxPoint a A i j s`: `s` for `{i, j} = {0, 1}`, and `!s` for `{i, j} ∈ {{0, 2}, {1, 2}}`. -/
def auxSameParity (i j : Fin 3) (s : Bool) : Bool :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then s else !s

theorem auxSameParity_def (i j : Fin 3) (s : Bool) :
    auxSameParity i j s = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then s else !s := by rfl

@[simp] theorem auxSameParity_zero_one (s : Bool) : auxSameParity 0 1 s = s := by rfl
@[simp] theorem auxSameParity_zero_two (s : Bool) : auxSameParity 0 2 s = !s := by rfl
@[simp] theorem auxSameParity_one_two (s : Bool) : auxSameParity 1 2 s = !s := by rfl

theorem auxSameParity_comm (i j : Fin 3) (s : Bool) :
    auxSameParity i j s = auxSameParity j i s := by fin_cases i <;> fin_cases j <;> rfl

theorem auxSameParity_involutive (i j : Fin 3) (s : Bool) :
    auxSameParity i j (auxSameParity i j s) = s := by
  fin_cases i <;> fin_cases j <;> cases s <;> rfl

/-- Unified denominator for `auxPoint a A i j s` (`0` when `i = j`). -/
def auxPointDenom (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) : ℝ :=
  match i, j with
  | 0, 1 | 1, 0 => auxPoint01Denom A s | 0, 2 | 2, 0 => auxPoint02Denom a A s
  | 1, 2 | 2, 1 => auxPoint12Denom a A s | _, _ => 0

theorem auxPointDenom_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    auxPointDenom a A i j s = match i, j with
      | 0, 1 | 1, 0 => auxPoint01Denom A s | 0, 2 | 2, 0 => auxPoint02Denom a A s
      | 1, 2 | 2, 1 => auxPoint12Denom a A s | _, _ => 0 := by rfl

@[simp] theorem auxPointDenom_zero_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPointDenom a A 0 1 s = auxPoint01Denom A s := by rfl

@[simp] theorem auxPointDenom_zero_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPointDenom a A 0 2 s = auxPoint02Denom a A s := by rfl

@[simp] theorem auxPointDenom_one_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPointDenom a A 1 2 s = auxPoint12Denom a A s := by rfl

theorem auxPointDenom_comm (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    auxPointDenom a A i j s = auxPointDenom a A j i s := by fin_cases i <;> fin_cases j <;> rfl

/-- Unified auxiliary point `w^{i,j±}` for distinct `i, j : Fin 3` (totalized to `a` if `i = j`
or if `auxPointDenom a A i j s = 0`). Independent of `κ`. -/
noncomputable def auxPoint (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  match i, j with
  | 0, 1 | 1, 0 => auxPoint01 a A s | 0, 2 | 2, 0 => auxPoint02 a A s
  | 1, 2 | 2, 1 => auxPoint12 a A s | _, _ => a

theorem auxPoint_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    auxPoint a A i j s = match i, j with
      | 0, 1 | 1, 0 => auxPoint01 a A s | 0, 2 | 2, 0 => auxPoint02 a A s
      | 1, 2 | 2, 1 => auxPoint12 a A s | _, _ => a := by rfl

@[simp] theorem auxPoint_zero_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint a A 0 1 s = auxPoint01 a A s := by rfl

@[simp] theorem auxPoint_zero_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint a A 0 2 s = auxPoint02 a A s := by rfl

@[simp] theorem auxPoint_one_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    auxPoint a A 1 2 s = auxPoint12 a A s := by rfl

theorem auxPoint_comm (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    auxPoint a A i j s = auxPoint a A j i s := by fin_cases i <;> fin_cases j <;> rfl

theorem auxPoint_mem_slicingPlane {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i j : Fin 3} (hij : i ≠ j)
    (s : Bool) : auxPoint a A i j s ∈ slicingPlane := by
  fin_cases i <;> fin_cases j <;> simp_all [auxPoint_def, mem_slicingPlane_iff]

/-- Predicate expressing that `auxPoint a A i j s` is finite (nonzero denominator). -/
def IsFiniteAuxPoint (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) : Prop :=
  auxPointDenom a A i j s ≠ 0

theorem isFiniteAuxPoint_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    IsFiniteAuxPoint a A i j s ↔ auxPointDenom a A i j s ≠ 0 := by rfl

@[simp] theorem isFiniteAuxPoint_iff (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    IsFiniteAuxPoint a A i j s ↔ auxPointDenom a A i j s ≠ 0 := by rfl

/-- Predicate expressing that `auxPoint a A i j s` lies at infinity (zero denominator). -/
def IsInfiniteAuxPoint (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) : Prop :=
  auxPointDenom a A i j s = 0

theorem isInfiniteAuxPoint_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    IsInfiniteAuxPoint a A i j s ↔ auxPointDenom a A i j s = 0 := by rfl

@[simp] theorem isInfiniteAuxPoint_iff (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3)
    (s : Bool) : IsInfiniteAuxPoint a A i j s ↔ auxPointDenom a A i j s = 0 := by rfl

end AuxPointDefinitions

section VertexLines

/-- The line `γ^{i s₁ j s₂}` in `S` passing through vertices `v^{i s₁}` and `v^{j s₂}` (or
parallel to a reference line when one vertex lies at infinity). -/
def vertexLine (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s₁ : Bool) (j : Fin 3) (s₂ : Bool) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ slicingPlane | ∃ u₁ u₂ : ℝ, x = a + u₁ • refDirection a i + u₂ • refDirection a j ∧
    vertexDenom a A κ i s₁ * u₁ + vertexDenom a A κ j s₂ * u₂ = coneLinearVal A a}

theorem vertexLine_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s₁ : Bool) (j : Fin 3) (s₂ : Bool) :
    vertexLine a A κ i s₁ j s₂ = {x ∈ slicingPlane | ∃ u₁ u₂ : ℝ,
      x = a + u₁ • refDirection a i + u₂ • refDirection a j ∧
        vertexDenom a A κ i s₁ * u₁ + vertexDenom a A κ j s₂ * u₂ = coneLinearVal A a} := by rfl

@[simp] theorem mem_vertexLine_iff {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    {i : Fin 3} {s₁ : Bool} {j : Fin 3} {s₂ : Bool} :
    x ∈ vertexLine a A κ i s₁ j s₂ ↔ x ∈ slicingPlane ∧ ∃ u₁ u₂ : ℝ,
      x = a + u₁ • refDirection a i + u₂ • refDirection a j ∧
        vertexDenom a A κ i s₁ * u₁ + vertexDenom a A κ j s₂ * u₂ = coneLinearVal A a := by rfl

theorem vertexLine_symm (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s₁ : Bool) (j : Fin 3) (s₂ : Bool) :
    vertexLine a A κ i s₁ j s₂ = vertexLine a A κ j s₂ i s₁ := by
  ext x; simp only [mem_vertexLine_iff, and_congr_right_iff]; intro _
  constructor <;> rintro ⟨u₁, u₂, rfl, h⟩ <;> exact ⟨u₂, u₁, by rw [add_right_comm], by linarith⟩

theorem nonhorizontalVertex_mem_vertexLine_left {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (κ : ℝ) {i : Fin 3} {s₁ : Bool} (j : Fin 3) (s₂ : Bool)
    (hfin : IsFiniteVertex a A κ i s₁) :
    nonhorizontalVertex a A κ i s₁ ∈ vertexLine a A κ i s₁ j s₂ := by
  refine ⟨nonhorizontalVertex_mem_slicingPlane ha2 κ i s₁,
    coneLinearVal A a / vertexDenom a A κ i s₁, 0, by simp [nonhorizontalVertex_def], ?_⟩
  rw [mul_zero, add_zero, mul_div_cancel₀ _ hfin]

theorem nonhorizontalVertex_mem_vertexLine_right {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (κ : ℝ) (i : Fin 3) (s₁ : Bool) {j : Fin 3} {s₂ : Bool}
    (hfin : IsFiniteVertex a A κ j s₂) :
    nonhorizontalVertex a A κ j s₂ ∈ vertexLine a A κ i s₁ j s₂ := by
  rw [vertexLine_symm]; exact nonhorizontalVertex_mem_vertexLine_left ha2 κ i s₁ hfin

private lemma ne_zero_of_isActiveRefLine_two_pair {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (h2 : IsActiveRefLine a 2) :
    (IsActiveRefLine a 0 → a 1 ≠ 0) ∧ (IsActiveRefLine a 1 → a 0 ≠ 0) := by
  have hnot2 : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := fun hc ↦
    (isActiveRefLine_of_z_eq_one_iff ha2 2).mp h2 2 hc rfl
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have hgt : 1 < |a 0| + |a 1| := by
    have h := hnot2
    rw [dominates_def, transitionallyDominates_def, hf2, Finset.sum_pair (by decide), ha2,
      abs_one] at h
    push Not at h; exact lt_of_le_of_ne h.1 h.2
  refine ⟨fun h0 ha1 ↦ ?_, fun h1 ha0 ↦ ?_⟩
  · have hgt0 : 1 < |a 0| := by rw [ha1, abs_zero, add_zero] at hgt; exact hgt
    exact (isActiveRefLine_of_z_eq_one_iff ha2 0).mp h0 0 ⟨hnot2, Or.inl (by
      rw [dominates_def, hf0, Finset.sum_pair (by decide), ha1, abs_zero, zero_add, ha2, abs_one]
      linarith)⟩ rfl
  · have hnot0 : ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) := by
      rw [dominates_def, transitionallyDominates_def, hf0, Finset.sum_pair (by decide), ha0,
        abs_zero, ha2, abs_one]; rintro (h | h) <;> linarith [abs_nonneg (a 1)]
    have hgt1 : 1 < |a 1| := by rw [ha0, abs_zero, zero_add] at hgt; exact hgt
    exact (isActiveRefLine_of_z_eq_one_iff ha2 1).mp h1 1 ⟨hnot2, hnot0, Or.inl (by
      rw [dominates_def, hf1, Finset.sum_pair (by decide), ha0, abs_zero, zero_add, ha2, abs_one]
      linarith)⟩ rfl

private lemma refDirection_linearIndependent_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {i j : Fin 3} (hij : i ≠ j) :
    LinearIndependent ℝ ![refDirection a i, refDirection a j] ↔
      ((i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 → a 1 ≠ 0) ∧
        (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 → a 0 ≠ 0)) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli
    refine ⟨?_, ?_⟩ <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ha0
    · have hzero : (∑ k : Fin 2, (![a 0, -1] k) • ![refDirection a 0, refDirection a 2] k) = 0 := by
        ext m; fin_cases m <;> simp [Fin.sum_univ_two, ha0]
      have h0 := hli ![a 0, -1] hzero 1
      simp at h0
    · have hzero : (∑ k : Fin 2, (![-1, a 0] k) • ![refDirection a 2, refDirection a 0] k) = 0 := by
        ext m; fin_cases m <;> simp [Fin.sum_univ_two, ha0]
      have h0 := hli ![-1, a 0] hzero 0
      simp at h0
    · have hzero : (∑ k : Fin 2, (![a 1, -1] k) • ![refDirection a 1, refDirection a 2] k) = 0 := by
        ext m; fin_cases m <;> simp [Fin.sum_univ_two, ha0]
      have h0 := hli ![a 1, -1] hzero 1
      simp at h0
    · have hzero : (∑ k : Fin 2, (![-1, a 1] k) • ![refDirection a 2, refDirection a 1] k) = 0 := by
        ext m; fin_cases m <;> simp [Fin.sum_univ_two, ha0]
      have h0 := hli ![-1, a 1] hzero 0
      simp at h0
  · intro hcond c hsum
    rw [Fin.forall_fin_two]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have h0 : c 0 * (refDirection a i) 0 + c 1 * (refDirection a j) 0 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (· 0) hsum
    have h1 : c 0 * (refDirection a i) 1 + c 1 * (refDirection a j) 1 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (· 1) hsum
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · simp only [refDirection_zero, refDirection_one, mkVec3_zero, mkVec3_one,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · have ha1 := hcond.1 (Or.inl ⟨rfl, rfl⟩)
      simp only [refDirection_zero, refDirection_two, mkVec3_zero, mkVec3_one,
        mul_one, mul_zero, zero_add] at h0 h1
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right ha1
      exact ⟨by simpa [hc1] using h0, hc1⟩
    · simp only [refDirection_one, refDirection_zero, mkVec3_zero, mkVec3_one,
        mul_zero, mul_one, zero_add, add_zero] at h0 h1
      exact ⟨h1, h0⟩
    · exact absurd rfl hij
    · have ha0 := hcond.2 (Or.inl ⟨rfl, rfl⟩)
      simp only [refDirection_one, refDirection_two, mkVec3_zero, mkVec3_one,
        mul_zero, mul_one, zero_add] at h0 h1
      have hc1 : c 1 = 0 := (mul_eq_zero.mp h0).resolve_right ha0
      exact ⟨by simpa [hc1] using h1, hc1⟩
    · have ha1 := hcond.1 (Or.inr ⟨rfl, rfl⟩)
      simp only [refDirection_two, refDirection_zero, mkVec3_zero, mkVec3_one,
        mul_one, mul_zero, add_zero] at h0 h1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right ha1
      exact ⟨hc0, by simpa [hc0] using h0⟩
    · have ha0 := hcond.2 (Or.inr ⟨rfl, rfl⟩)
      simp only [refDirection_two, refDirection_one, mkVec3_zero, mkVec3_one,
        mul_zero, mul_one, add_zero] at h0 h1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right ha0
      exact ⟨hc0, by simpa [hc0] using h1⟩
    · exact absurd rfl hij

theorem refDirection_linearIndependent_of_isActiveRefLine
    {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) {i j : Fin 3}
    (hi : IsActiveRefLine a i) (hj : IsActiveRefLine a j) (hij : i ≠ j) :
    LinearIndependent ℝ ![refDirection a i, refDirection a j] := by
  rw [refDirection_linearIndependent_iff hij]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (ne_zero_of_isActiveRefLine_two_pair ha2 hj).1 hi
    · exact (ne_zero_of_isActiveRefLine_two_pair ha2 hi).1 hj
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (ne_zero_of_isActiveRefLine_two_pair ha2 hj).2 hi
    · exact (ne_zero_of_isActiveRefLine_two_pair ha2 hi).2 hj

private lemma refDirection_combo_eq_zero {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i j : Fin 3}
    (hli : LinearIndependent ℝ ![refDirection a i, refDirection a j])
    {u₁ u₂ : ℝ} (hsum : u₁ • refDirection a i + u₂ • refDirection a j = 0) :
    u₁ = 0 ∧ u₂ = 0 := by
  rw [Fintype.linearIndependent_iff] at hli
  have hsum' : (∑ k : Fin 2, (![u₁, u₂] k) • ![refDirection a i, refDirection a j] k) = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  have hc := hli ![u₁, u₂] hsum'
  exact ⟨by simpa using hc 0, by simpa using hc 1⟩

private lemma refDirection_combo_inj {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i j : Fin 3}
    (hli : LinearIndependent ℝ ![refDirection a i, refDirection a j])
    {u₁ u₂ v₁ v₂ : ℝ} (heq : a + u₁ • refDirection a i + u₂ • refDirection a j =
      a + v₁ • refDirection a i + v₂ • refDirection a j) : u₁ = v₁ ∧ u₂ = v₂ := by
  have hz : (u₁ - v₁) • refDirection a i + (u₂ - v₂) • refDirection a j = 0 := by
    calc (u₁ - v₁) • refDirection a i + (u₂ - v₂) • refDirection a j
      _ = (a + u₁ • refDirection a i + u₂ • refDirection a j) -
            (a + v₁ • refDirection a i + v₂ • refDirection a j) := by module
      _ = 0 := sub_eq_zero.mpr heq
  obtain ⟨h1, h2⟩ := refDirection_combo_eq_zero hli hz
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

theorem nonhorizontalVertex_ne_of_isActiveRefLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hdeg : IsNondegenerateCone A a) {κ : ℝ} {i j : Fin 3}
    (hi : IsActiveRefLine a i) (hj : IsActiveRefLine a j) (hij : i ≠ j) {s₁ s₂ : Bool}
    (hfin1 : IsFiniteVertex a A κ i s₁) :
    nonhorizontalVertex a A κ i s₁ ≠ nonhorizontalVertex a A κ j s₂ := by
  intro heq; have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hz : (coneLinearVal A a / vertexDenom a A κ i s₁) • refDirection a i +
      (-(coneLinearVal A a / vertexDenom a A κ j s₂)) • refDirection a j = 0 := by
    rw [nonhorizontalVertex_def, nonhorizontalVertex_def] at heq
    calc _ = (a + (coneLinearVal A a / vertexDenom a A κ i s₁) • refDirection a i) -
              (a + (coneLinearVal A a / vertexDenom a A κ j s₂) • refDirection a j) := by module
      _ = 0 := sub_eq_zero.mpr heq
  exact div_ne_zero hD hfin1
    (refDirection_combo_eq_zero (refDirection_linearIndependent_of_isActiveRefLine ha2 hi hj hij)
      hz).1

/-- When both vertices `v₁ = v^{i s₁}` and `v₂ = v^{j s₂}` are finite (for a nondegenerate cone),
`vertexLine a A κ i s₁ j s₂` equals their affine span `affineSpan ℝ {v₁, v₂}`. -/
theorem vertexLine_eq_affineSpan {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hdeg : IsNondegenerateCone A a) (κ : ℝ) {i j : Fin 3} {s₁ s₂ : Bool}
    (hfin1 : IsFiniteVertex a A κ i s₁) (hfin2 : IsFiniteVertex a A κ j s₂) :
    vertexLine a A κ i s₁ j s₂ =
      (affineSpan ℝ {nonhorizontalVertex a A κ i s₁, nonhorizontalVertex a A κ j s₂} :
        Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := by
  let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
  have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  ext x; rw [mem_vertexLine_iff, SetLike.mem_coe]; constructor
  · rintro ⟨_, u₁, u₂, rfl, heq⟩
    let θ := vertexDenom a A κ j s₂ * u₂ / coneLinearVal A a
    have hu1 : (1 - θ) * (coneLinearVal A a / vertexDenom a A κ i s₁) = u₁ := by
      have h1θ : (1 - θ) * coneLinearVal A a = vertexDenom a A κ i s₁ * u₁ := by
        dsimp [θ]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hD]; linarith
      rw [← mul_div_assoc, h1θ, mul_div_cancel_left₀ u₁ hfin1]
    have hu2 : θ * (coneLinearVal A a / vertexDenom a A κ j s₂) = u₂ := by
      dsimp [θ]; rw [← mul_div_assoc, div_mul_cancel₀ _ hD, mul_div_cancel_left₀ u₂ hfin2]
    rw [show a + u₁ • refDirection a i + u₂ • refDirection a j = AffineMap.lineMap v₁ v₂ θ by
      rw [AffineMap.lineMap_apply_module, ← hu1, ← hu2]; change _ =
        (1 - θ) • (a + (coneLinearVal A a / vertexDenom a A κ i s₁) • refDirection a i) +
        θ • (a + (coneLinearVal A a / vertexDenom a A κ j s₂) • refDirection a j); module]
    exact AffineMap.lineMap_mem_affineSpan_pair θ v₁ v₂
  · intro hx; rw [← vsub_vadd x v₁, vadd_left_mem_affineSpan_pair] at hx; obtain ⟨θ, hθ⟩ := hx
    have hx_eq : x = (1 - θ) • v₁ + θ • v₂ := by
      rw [sub_eq_iff_eq_add.mp hθ.symm, vsub_eq_sub]; module
    refine ⟨?_, (1 - θ) * (coneLinearVal A a / vertexDenom a A κ i s₁),
      θ * (coneLinearVal A a / vertexDenom a A κ j s₂), ?_, ?_⟩
    · rw [hx_eq, mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul,
        mem_slicingPlane_iff.mp (nonhorizontalVertex_mem_slicingPlane ha2 κ i s₁),
        mem_slicingPlane_iff.mp (nonhorizontalVertex_mem_slicingPlane ha2 κ j s₂)]; ring
    · rw [hx_eq]; change (1 - θ) • (a + (coneLinearVal A a / vertexDenom a A κ i s₁) •
        refDirection a i) + θ • (a + (coneLinearVal A a / vertexDenom a A κ j s₂) •
        refDirection a j) = _; module
    · rw [mul_left_comm, mul_div_cancel₀ _ hfin1, mul_left_comm, mul_div_cancel₀ _ hfin2]; ring

/-- When `v₁ = v^{i s₁}` is finite and `v₂ = v^{j s₂}` is infinite, `vertexLine a A κ i s₁ j s₂`
is the line through `v₁` parallel to `ρ^j`. -/
theorem vertexLine_eq_parallel_right {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (κ : ℝ)
    {i j : Fin 3} {s₁ s₂ : Bool} (hfin1 : IsFiniteVertex a A κ i s₁)
    (hinf2 : IsInfiniteVertex a A κ j s₂) :
    vertexLine a A κ i s₁ j s₂ =
      {x | ∃ t : ℝ, x = nonhorizontalVertex a A κ i s₁ + t • refDirection a j} := by
  have hinf2' : vertexDenom a A κ j s₂ = 0 := (isInfiniteVertex_def _ _ _ _ _).mp hinf2
  ext x; rw [mem_vertexLine_iff, mem_ofPred_eq]; constructor
  · rintro ⟨_, u₁, u₂, rfl, heq⟩; rw [hinf2', zero_mul, add_zero] at heq
    have hu1 : u₁ = coneLinearVal A a / vertexDenom a A κ i s₁ :=
      eq_div_of_mul_eq hfin1 (by linarith)
    exact ⟨u₂, by rw [nonhorizontalVertex_def, hu1]⟩
  · rintro ⟨t, rfl⟩
    have hv1S := mem_slicingPlane_iff.mp (nonhorizontalVertex_mem_slicingPlane (A := A) ha2 κ i s₁)
    refine ⟨?_, coneLinearVal A a / vertexDenom a A κ i s₁, t, by rw [nonhorizontalVertex_def], ?_⟩
    · change (nonhorizontalVertex a A κ i s₁ + t • refDirection a j) ∈ slicingPlane
      rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_apply_two, mul_zero, add_zero]; exact hv1S
    · rw [hinf2', zero_mul, add_zero, mul_div_cancel₀ _ hfin1]

/-- When `v₁ = v^{i s₁}` is infinite and `v₂ = v^{j s₂}` is finite, `vertexLine a A κ i s₁ j s₂`
is the line through `v₂` parallel to `ρ^i`. -/
theorem vertexLine_eq_parallel_left {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (κ : ℝ)
    {i j : Fin 3} {s₁ s₂ : Bool} (hinf1 : IsInfiniteVertex a A κ i s₁)
    (hfin2 : IsFiniteVertex a A κ j s₂) :
    vertexLine a A κ i s₁ j s₂ =
      {x | ∃ t : ℝ, x = nonhorizontalVertex a A κ j s₂ + t • refDirection a i} := by
  rw [vertexLine_symm]; exact vertexLine_eq_parallel_right ha2 κ hfin2 hinf1

theorem vertexLine_eq_empty_of_both_inf {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hdeg : IsNondegenerateCone A a) (κ : ℝ) {i j : Fin 3} {s₁ s₂ : Bool}
    (hinf1 : IsInfiniteVertex a A κ i s₁) (hinf2 : IsInfiniteVertex a A κ j s₂) :
    vertexLine a A κ i s₁ j s₂ = ∅ := by
  have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  rw [eq_empty_iff_forall_notMem]; rintro x ⟨_, _, _, _, heq⟩
  rw [(isInfiniteVertex_def _ _ _ _ _).mp hinf1, (isInfiniteVertex_def _ _ _ _ _).mp hinf2,
    zero_mul, zero_mul, add_zero] at heq; exact hD heq.symm

end VertexLines

section AuxPointTheorem

private lemma auxPoint_decomp {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) (hfin : IsFiniteAuxPoint a A i j s) :
    ∃ u₁ u₂ : ℝ, auxPoint a A i j s = a + u₁ • refDirection a i + u₂ • refDirection a j ∧
      signReal s₁ * u₁ + signReal s₂ * u₂ = 0 ∧
      coneLinearVal A (refDirection a i) * u₁ + coneLinearVal A (refDirection a j) * u₂ =
        -coneLinearVal A a := by
  wlog hlt : i < j generalizing i j s₁ s₂
  · have hs' : auxSameParity j i s = (s₂ == s₁) := by rw [auxSameParity_comm, hs, Bool.beq_comm]
    obtain ⟨u₁, u₂, hpt, hsig, hlin⟩ := this hij.symm hs'
      (by rwa [isFiniteAuxPoint_iff, auxPointDenom_comm]) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    exact ⟨u₂, u₁, by rw [auxPoint_comm, hpt, add_right_comm], by linarith, by linarith⟩
  have hδ := planeDelta_eq_of_mem_altParamSpace hA
  have hα : coneLinearVal A a = A 0 * a 0 + A 1 * a 1 + A 2 := by
    rw [coneLinearVal_def, ha2, mul_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt hs hfin ⊢
  all_goals try exact absurd hlt (by decide)
  · have hden : auxPoint01Denom A s ≠ 0 := hfin
    have hden' : -A 0 + signReal s * A 1 ≠ 0 := by
      rw [neg_add_signReal_eq_auxPoint01Denom]
      exact mul_ne_zero (neg_ne_zero.mpr (signReal_ne_zero s)) hden
    have hu1 : coneLinearVal A a / (-A 0 + signReal s * A 1) =
        -signReal s * (coneLinearVal A a / auxPoint01Denom A s) := by
      rw [neg_add_signReal_eq_auxPoint01Denom]; field_simp [hden, signReal_ne_zero s]
      rw [signReal_sq]; ring
    refine ⟨coneLinearVal A a / (-A 0 + signReal s * A 1),
      coneLinearVal A a / auxPoint01Denom A s, fin3_eq_of ?_ ?_ (by simp [ha2]),
      signReal_mul_cancel_zero (by rw [hu1, ← auxSameParity_zero_one s, hs, signReal_beq]), ?_⟩
    · simp only [auxPoint_zero_one, auxPoint01_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_zero, refDirection_one, mkVec3_zero, mul_one, mul_zero, add_zero, hδ, hα]
      rw [add_div' _ _ _ hden']; congr 1; ring
    · simp only [auxPoint_zero_one, auxPoint01_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_zero, refDirection_one, mkVec3_one, mul_zero, add_zero, mul_one, hδ, hα]
      rw [auxPoint01Denom_def] at hden ⊢; rw [add_div' _ _ _ hden]; congr 1; ring
    · rw [coneLinearVal_refDirection, coneLinearVal_refDirection, hu1]
      field_simp [hden]; rw [auxPoint01Denom_def]; ring
  · have hden : auxPoint02Denom a A s ≠ 0 := hfin
    refine ⟨-signReal s * coneLinearVal A a / auxPoint02Denom a A s,
      -coneLinearVal A a / auxPoint02Denom a A s, fin3_eq_of ?_ ?_ (by simp [ha2]),
      signReal_mul_cancel_zero (by rw [show -signReal s * coneLinearVal A a /
        auxPoint02Denom a A s = -signReal s * (coneLinearVal A a / auxPoint02Denom a A s) by ring,
        show -coneLinearVal A a / auxPoint02Denom a A s =
        -(coneLinearVal A a / auxPoint02Denom a A s) by ring, ← signReal_not,
        ← auxSameParity_zero_two s, hs, signReal_beq]; ring), ?_⟩
    · simp only [auxPoint_zero_two, auxPoint02_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_zero, refDirection_two, mkVec3_zero, mul_one, hδ, hα]
      field_simp [hden]; rw [auxPoint02Denom_def]; ring
    · simp only [auxPoint_zero_two, auxPoint02_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_zero, refDirection_two, mkVec3_one, mul_zero, add_zero, hδ, hα]
      field_simp [hden]; rw [auxPoint02Denom_def]; ring
    · rw [coneLinearVal_refDirection, coneLinearVal_refDirection]
      field_simp [hden]; rw [auxPoint02Denom_def]; ring
  · have hden : auxPoint12Denom a A s ≠ 0 := hfin
    refine ⟨-signReal s * coneLinearVal A a / auxPoint12Denom a A s,
      -coneLinearVal A a / auxPoint12Denom a A s, fin3_eq_of ?_ ?_ (by simp [ha2]),
      signReal_mul_cancel_zero (by rw [show -signReal s * coneLinearVal A a /
        auxPoint12Denom a A s = -signReal s * (coneLinearVal A a / auxPoint12Denom a A s) by ring,
        show -coneLinearVal A a / auxPoint12Denom a A s =
        -(coneLinearVal A a / auxPoint12Denom a A s) by ring, ← signReal_not,
        ← auxSameParity_one_two s, hs, signReal_beq]; ring), ?_⟩
    · simp only [auxPoint_one_two, auxPoint12_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_one, refDirection_two, mkVec3_zero, mul_zero, add_zero, hδ, hα]
      field_simp [hden]; rw [auxPoint12Denom_def]; ring
    · simp only [auxPoint_one_two, auxPoint12_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_one, refDirection_two, mkVec3_one, mul_one, hδ, hα]
      field_simp [hden]; rw [auxPoint12Denom_def]; ring
    · rw [coneLinearVal_refDirection, coneLinearVal_refDirection]
      field_simp [hden]; rw [auxPoint12Denom_def]; ring

theorem auxPoint_mem_planeSliceLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) {i j : Fin 3} (hij : i ≠ j) {s : Bool}
    (hfin : IsFiniteAuxPoint a A i j s) : auxPoint a A i j s ∈ planeSliceLine A := by
  wlog hlt : i < j generalizing i j
  · rw [auxPoint_comm]; exact this hij.symm (by rwa [isFiniteAuxPoint_iff, auxPointDenom_comm])
      (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hδ := planeDelta_eq_of_mem_altParamSpace hA
  have hS := @auxPoint_mem_slicingPlane a A i j hij s
  rw [← coneLinearVal_eq_zero_iff_mem_planeSliceLine hS, coneLinearVal_def,
    mem_slicingPlane_iff.mp hS, mul_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt hfin ⊢
  all_goals try exact absurd hlt (by decide)
  · simp only [auxPoint_zero_one, auxPoint01_zero, auxPoint01_one, hδ,
      neg_add_signReal_eq_auxPoint01Denom]
    simp only [isFiniteAuxPoint_iff, auxPointDenom_zero_one, auxPoint01Denom_def] at hfin ⊢
    cases s <;> simp only [signReal_true, signReal_false, one_mul, neg_one_mul] at hfin ⊢ <;>
      field_simp [hfin] <;> ring
  · simp only [auxPoint_zero_two, auxPoint02_zero, auxPoint02_one, hδ]
    simp only [isFiniteAuxPoint_iff, auxPointDenom_zero_two] at hfin ⊢
    field_simp [hfin]; rw [auxPoint02Denom_def]; ring
  · simp only [auxPoint_one_two, auxPoint12_zero, auxPoint12_one, hδ]
    simp only [isFiniteAuxPoint_iff, auxPointDenom_one_two] at hfin ⊢
    field_simp [hfin]; rw [auxPoint12Denom_def]; ring

theorem auxPoint_mem_vertexLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) (hfin : IsFiniteAuxPoint a A i j s) :
    auxPoint a A i j s ∈ vertexLine a A κ i s₁ j s₂ := by
  obtain ⟨u₁, u₂, hpt, hsig, hlin⟩ := auxPoint_decomp ha2 hA hij hs hfin
  refine ⟨auxPoint_mem_slicingPlane hij s, u₁, u₂, hpt, ?_⟩
  rw [vertexDenom_def, vertexDenom_def]
  linear_combination (planeMaxNorm A / κ) * hsig - hlin

/-- Sign convention for `w^{1,2±}`: `auxPoint01 a A true` lies on `γ^{0+1+}` and `γ^{0-1-}`, while
`auxPoint01 a A false` lies on `γ^{0+1-}` and `γ^{0-1+}`. -/
theorem auxPoint01_mem_vertexLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) {s : Bool} (hfin : auxPoint01Denom A s ≠ 0) :
    auxPoint01 a A s ∈ vertexLine a A κ 0 true 1 s ∩ vertexLine a A κ 0 false 1 (!s) :=
  ⟨auxPoint_mem_vertexLine ha2 hA κ (by decide) (by cases s <;> rfl) hfin,
    auxPoint_mem_vertexLine ha2 hA κ (by decide) (by cases s <;> rfl) hfin⟩

/-- Sign convention for `w^{1,3±}`: `auxPoint02 a A true` lies on `γ^{0+2-}` and `γ^{0-2+}`, while
`auxPoint02 a A false` lies on `γ^{0+2+}` and `γ^{0-2-}`. -/
theorem auxPoint02_mem_vertexLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) {s : Bool} (hfin : auxPoint02Denom a A s ≠ 0) :
    auxPoint02 a A s ∈ vertexLine a A κ 0 true 2 (!s) ∩ vertexLine a A κ 0 false 2 s :=
  ⟨auxPoint_mem_vertexLine ha2 hA κ (by decide) (by cases s <;> rfl) hfin,
    auxPoint_mem_vertexLine ha2 hA κ (by decide) (by cases s <;> rfl) hfin⟩

/-- Sign convention for `w^{2,3±}`: `auxPoint12 a A true` lies on `γ^{1+2-}` and `γ^{1-2+}`, while
`auxPoint12 a A false` lies on `γ^{1+2+}` and `γ^{1-2-}`. -/
theorem auxPoint12_mem_vertexLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) {s : Bool} (hfin : auxPoint12Denom a A s ≠ 0) :
    auxPoint12 a A s ∈ vertexLine a A κ 1 true 2 (!s) ∩ vertexLine a A κ 1 false 2 s :=
  ⟨auxPoint_mem_vertexLine ha2 hA κ (by decide) (by cases s <;> rfl) hfin,
    auxPoint_mem_vertexLine ha2 hA κ (by decide) (by cases s <;> rfl) hfin⟩

private lemma auxPointDenom_zero_iff_signed_lin_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂)) :
    auxPointDenom a A i j s = 0 ↔
      signReal s₁ * coneLinearVal A (refDirection a i) =
        signReal s₂ * coneLinearVal A (refDirection a j) := by
  wlog hlt : i < j generalizing i j s₁ s₂
  · have hs' : auxSameParity j i s = (s₂ == s₁) := by rw [auxSameParity_comm, hs, Bool.beq_comm]
    rw [auxPointDenom_comm, this hij.symm hs' (lt_of_le_of_ne (not_lt.mp hlt) hij.symm), eq_comm]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt hs ⊢
  all_goals try exact absurd hlt (by decide)
  all_goals
    simp only [auxSameParity_zero_one, auxSameParity_zero_two, auxSameParity_one_two] at hs
    simp only [auxPointDenom_zero_one, auxPointDenom_zero_two, auxPointDenom_one_two,
      auxPoint01Denom_def, auxPoint02Denom_def, auxPoint12Denom_def, coneLinearVal_refDirection]
    cases s₁ <;> cases s₂ <;> cases s <;> first | exact absurd hs (by decide) |
      (simp only [signReal_true, signReal_false]; constructor <;> intro h <;> linarith)

private lemma coeff_eq_auxPoint_coeff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i j : Fin 3}
    (hij : i ≠ j) {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) {u₁ u₂ v₁ v₂ α : ℝ}
    (hsig1 : signReal s₁ * u₁ + signReal s₂ * u₂ = 0)
    (hsig2 : signReal s₁ * v₁ + signReal s₂ * v₂ = 0)
    (hlin1 : coneLinearVal A (refDirection a i) * u₁ +
      coneLinearVal A (refDirection a j) * u₂ = -α)
    (hlin2 : coneLinearVal A (refDirection a i) * v₁ +
      coneLinearVal A (refDirection a j) * v₂ = -α) : u₁ = v₁ ∧ u₂ = v₂ := by
  have hc_ne : signReal s₁ * coneLinearVal A (refDirection a j) -
      signReal s₂ * coneLinearVal A (refDirection a i) ≠ 0 := fun hz ↦ hfin <| by
    rw [auxPointDenom_zero_iff_signed_lin_eq hij hs]
    have hmul := congrArg (fun t ↦ signReal s₁ * signReal s₂ * t) hz
    linear_combination -hmul - (signReal s₁ * coneLinearVal A (refDirection a i)) * signReal_sq s₂ +
      (signReal s₂ * coneLinearVal A (refDirection a j)) * signReal_sq s₁
  have hm1 : (signReal s₁ * coneLinearVal A (refDirection a j) -
      signReal s₂ * coneLinearVal A (refDirection a i)) * (u₁ - v₁) = 0 := by
    linear_combination coneLinearVal A (refDirection a j) * (hsig1 - hsig2) -
      signReal s₂ * (hlin1 - hlin2)
  have hu1 : u₁ = v₁ := sub_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_left hc_ne)
  subst hu1; have hm2 : signReal s₂ * (u₂ - v₂) = 0 := by linarith
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hm2).resolve_left (signReal_ne_zero s₂))⟩

/-- Theorem `\label{auxpointthm}`: for distinct reference lines `ρ^i, ρ^j` with linearly
independent directions `refDirection a i, refDirection a j` (which holds for all active distinct
reference lines, and for all three pairs whenever `a 0 ≠ 0 ∧ a 1 ≠ 0`) and a finite auxiliary
point `auxPoint a A i j s`, the point lies on `P^S` and is the unique intersection of the two
complementary vertex lines `γ^{i s₁ j s₂}` and `γ^{i (!s₁) j (!s₂)}`, independent of `κ > 0`. -/
theorem vertexLine_inter_eq_singleton_auxPoint {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    {i j : Fin 3} (hij : i ≠ j)
    (hli : LinearIndependent ℝ ![refDirection a i, refDirection a j])
    {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) :
    auxPoint a A i j s ∈ planeSliceLine A ∧
      vertexLine a A κ i s₁ j s₂ ∩ vertexLine a A κ i (!s₁) j (!s₂) =
        {auxPoint a A i j s} := by
  have hq : 0 < planeMaxNorm A / κ :=
    div_pos ((planeMaxNorm_pos_iff A).mpr (ne_zero_of_mem_planeAltParamSpace hA)) hκ
  refine ⟨auxPoint_mem_planeSliceLine hA hij hfin, ?_⟩
  ext x; simp only [mem_inter_iff, mem_singleton_iff]; constructor
  · rintro ⟨⟨_, u₁, u₂, rfl, h1⟩, ⟨_, v₁, v₂, hv, h2⟩⟩
    obtain ⟨rfl, rfl⟩ := refDirection_combo_inj hli hv
    rw [vertexDenom_def, vertexDenom_def] at h1 h2; simp only [signReal_not] at h2
    have hsig : signReal s₁ * u₁ + signReal s₂ * u₂ = 0 := (mul_eq_zero.mp (by
      linear_combination h1 - h2 :
        2 * (planeMaxNorm A / κ) * (signReal s₁ * u₁ + signReal s₂ * u₂) = 0)).resolve_left
      (mul_ne_zero two_ne_zero hq.ne')
    obtain ⟨w₁, w₂, hpt, hwsig, hwlin⟩ := auxPoint_decomp ha2 hA hij hs hfin
    obtain ⟨rfl, rfl⟩ := coeff_eq_auxPoint_coeff hij hs hfin hsig hwsig
      (by linear_combination -(1 / 2 : ℝ) * (h1 + h2)) hwlin
    exact hpt.symm
  · rintro rfl
    have hs' : auxSameParity i j s = ((!s₁) == (!s₂)) := by cases s₁ <;> cases s₂ <;> simpa using hs
    exact ⟨auxPoint_mem_vertexLine ha2 hA κ hij hs hfin,
      auxPoint_mem_vertexLine ha2 hA κ hij hs' hfin⟩

/-- Active-reference-line specialization of `vertexLine_inter_eq_singleton_auxPoint`. -/
theorem vertexLine_inter_eq_singleton_auxPoint_of_active {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    {i j : Fin 3} (hi : IsActiveRefLine a i) (hj : IsActiveRefLine a j) (hij : i ≠ j)
    {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) :
    auxPoint a A i j s ∈ planeSliceLine A ∧
      vertexLine a A κ i s₁ j s₂ ∩ vertexLine a A κ i (!s₁) j (!s₂) =
        {auxPoint a A i j s} :=
  vertexLine_inter_eq_singleton_auxPoint ha2 hA hκ hij
    (refDirection_linearIndependent_of_isActiveRefLine ha2 hi hj hij) hs hfin

/-- When `a 0 ≠ 0` and `a 1 ≠ 0` (so all three reference lines `ρ^0, ρ^1, ρ^2` are distinct,
matching Section 3.5), `vertexLine_inter_eq_singleton_auxPoint` applies to every pair `i ≠ j`
(whether active or inactive), covering all six auxiliary points on `P^S`. -/
theorem vertexLine_inter_eq_singleton_auxPoint_of_nonzero_coords
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) {i j : Fin 3} (hij : i ≠ j)
    {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) :
    auxPoint a A i j s ∈ planeSliceLine A ∧
      vertexLine a A κ i s₁ j s₂ ∩ vertexLine a A κ i (!s₁) j (!s₂) =
        {auxPoint a A i j s} :=
  vertexLine_inter_eq_singleton_auxPoint ha2 hA hκ hij
    ((refDirection_linearIndependent_iff hij).mpr ⟨fun _ ↦ ha1, fun _ ↦ ha0⟩) hs hfin

/-- Concrete non-vacuity witness for `vertexLine_inter_eq_singleton_auxPoint` on Figure 11's
shallow cone `A = (1/2, 1/4, 1)`, `a = (2, -1/2, 1)`, `κ = 1/2`, verifying all six finite
auxiliary points (`i < j`, `s : Bool`, including the inactive pair `(0, 1)`) satisfy unique
vertex-line intersection on `P^S`. -/
theorem auxpointthm_fig11_all_six_witness :
    let A := mkVec3 (1 / 2 : ℝ) (1 / 4) 1
    let a := mkVec3 (2 : ℝ) (-1 / 2) 1
    let κ : ℝ := 1 / 2
    a 2 = 1 ∧ A ∈ planeAltParamSpace ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      (∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![refDirection a i, refDirection a j]) ∧
      (∀ (i j : Fin 3) (s : Bool), i < j → IsFiniteAuxPoint a A i j s) ∧
      (∀ (i j : Fin 3) (s s₁ s₂ : Bool), i ≠ j →
        auxSameParity i j s = (s₁ == s₂) →
        auxPoint a A i j s ∈ planeSliceLine A ∧
          vertexLine a A κ i s₁ j s₂ ∩ vertexLine a A κ i (!s₁) j (!s₂) =
            {auxPoint a A i j s}) := by
  intro A a κ
  have ha2 : a 2 = 1 := rfl
  have ha0 : a 0 ≠ 0 := by simp [a]
  have ha1 : a 1 ≠ 0 := by simp [a]
  have hA : A ∈ planeAltParamSpace := Or.inl rfl
  have hκ : 0 < κ := by dsimp [κ]; norm_num
  have hdeg : IsNondegenerateCone A a := by rw [isNondegenerateCone_def]; simp [A, a]; norm_num
  have hli : ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![refDirection a i, refDirection a j] :=
    fun i j hij ↦ (refDirection_linearIndependent_iff hij).mpr ⟨fun _ ↦ ha1, fun _ ↦ ha0⟩
  have hfin : ∀ (i j : Fin 3) (s : Bool), i < j → IsFiniteAuxPoint a A i j s := by
    intro i j s hij
    rw [isFiniteAuxPoint_iff]
    fin_cases i <;> fin_cases j <;> cases s
    all_goals first
      | exact absurd hij (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, auxPointDenom_zero_one,
          auxPointDenom_zero_two, auxPointDenom_one_two, auxPoint01Denom_def, auxPoint02Denom_def,
          auxPoint12Denom_def, A, a, mkVec3_zero, mkVec3_one, signReal_true, signReal_false];
         norm_num)
  refine ⟨ha2, hA, hκ, hdeg, hli, hfin, fun i j s s₁ s₂ hij hs ↦ ?_⟩
  have hfin_ij : IsFiniteAuxPoint a A i j s := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hfin i j s hlt
    · rw [isFiniteAuxPoint_iff, auxPointDenom_comm]; exact hfin j i s hgt
  exact vertexLine_inter_eq_singleton_auxPoint ha2 hA hκ hij (hli i j hij) hs hfin_ij

/-- When an auxiliary point lies at infinity (`auxPointDenom a A i j s = 0`), its corresponding
vertex lines `γ^{i s₁ j s₂}` are parallel to `P^S` (disjoint from `planeSliceLine A`). -/
theorem disjoint_vertexLine_planeSliceLine_of_isInfiniteAuxPoint
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) (hinf : IsInfiniteAuxPoint a A i j s) :
    Disjoint (vertexLine a A κ i s₁ j s₂) (planeSliceLine A) := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hce := (auxPointDenom_zero_iff_signed_lin_eq hij hs).mp hinf
  rw [Set.disjoint_left]; rintro x ⟨hxS, u₁, u₂, rfl, heq⟩ hxP
  have hx0 := (coneLinearVal_eq_zero_iff_mem_planeSliceLine hxS).mpr hxP
  rw [coneLinearVal_add, coneLinearVal_add, coneLinearVal_smul, coneLinearVal_smul] at hx0
  rw [vertexDenom_def, vertexDenom_def] at heq
  let D := planeMaxNorm A / κ - signReal s₁ * coneLinearVal A (refDirection a i)
  have hD_sig : D * (signReal s₁ * u₁ + signReal s₂ * u₂) = coneLinearVal A a := by
    have h1 : signReal s₁ * (planeMaxNorm A / κ) - coneLinearVal A (refDirection a i) =
        signReal s₁ * D := by dsimp [D]; rw [mul_sub, ← mul_assoc, signReal_mul_self, one_mul]
    have h2 : signReal s₂ * (planeMaxNorm A / κ) - coneLinearVal A (refDirection a j) =
        signReal s₂ * D := by dsimp [D]; rw [hce, mul_sub, ← mul_assoc, signReal_mul_self, one_mul]
    rw [h1, h2] at heq; linear_combination heq
  have hq_sig : (planeMaxNorm A / κ) * (signReal s₁ * u₁ + signReal s₂ * u₂) = 0 := by
    linear_combination hx0 + heq
  rw [(mul_eq_zero.mp hq_sig).resolve_left hq.ne', mul_zero] at hD_sig; exact hD hD_sig.symm

theorem isInfiniteAuxPoint_iff_disjoint_vertexLine_planeSliceLine
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i j : Fin 3} (hij : i ≠ j)
    {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂)) :
    IsInfiniteAuxPoint a A i j s ↔ Disjoint (vertexLine a A κ i s₁ j s₂) (planeSliceLine A) := by
  refine ⟨disjoint_vertexLine_planeSliceLine_of_isInfiniteAuxPoint
    (ne_zero_of_mem_planeAltParamSpace hA) hκ hdeg hij hs, fun hdisj ↦ ?_⟩
  by_contra hfin
  exact Set.disjoint_left.mp hdisj (auxPoint_mem_vertexLine ha2 hA κ hij hs hfin)
    (auxPoint_mem_planeSliceLine hA hij hfin)

end AuxPointTheorem

section ActiveAuxPointsAndConstruction

/-- An auxiliary point `(i, j, s)` (`i < j`) is active if `ρ^i` and `ρ^j` are active reference
lines and `(s₁, s₂)` matches the sign parity of some pair of adjacent rays along `ρ^i, ρ^j`. -/
def IsActiveAuxPoint (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) : Prop :=
  i < j ∧ IsActiveRefLine a i ∧ IsActiveRefLine a j ∧
    ∃ d₁ d₂ : Bool, AreAdjacentRays a i d₁ j d₂ ∧ auxSameParity i j s = (d₁ == d₂)

theorem isActiveAuxPoint_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    IsActiveAuxPoint a i j s ↔ i < j ∧ IsActiveRefLine a i ∧ IsActiveRefLine a j ∧
      ∃ d₁ d₂ : Bool, AreAdjacentRays a i d₁ j d₂ ∧ auxSameParity i j s = (d₁ == d₂) := by rfl

@[simp] theorem isActiveAuxPoint_iff (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i j : Fin 3) (s : Bool) :
    IsActiveAuxPoint a i j s ↔ i < j ∧ IsActiveRefLine a i ∧ IsActiveRefLine a j ∧
      ∃ d₁ d₂ : Bool, AreAdjacentRays a i d₁ j d₂ ∧ auxSameParity i j s = (d₁ == d₂) := by rfl

private lemma intermediate_unique_aux_parity {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) {i j : Fin 3} (hij : i < j) :
    ∃! s : Bool, IsActiveAuxPoint a i j s := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have hex : ∃ b : Bool, ∀ d₁ d₂ : Bool, AreAdjacentRays a i d₁ j d₂ ↔ (d₁ == d₂) = b := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    all_goals try exact absurd hij (by decide)
    · refine ⟨decide (a 0 * a 1 < 0), fun d₁ d₂ ↦ ?_⟩
      rw [areAdjacentRays_intermediate_zero_one ha2 hi]
      rcases lt_or_gt_of_ne (mul_ne_zero (ha_ne 0) (ha_ne 1)) with h | h <;>
        cases d₁ <;> cases d₂ <;> simp_all <;> nlinarith
    · refine ⟨decide (0 < a 0), fun d₁ d₂ ↦ ?_⟩
      rw [areAdjacentRays_intermediate_zero_two ha2 hi]
      rcases lt_or_gt_of_ne (ha_ne 0) with h | h <;> cases d₁ <;> cases d₂ <;> simp_all <;> linarith
    · refine ⟨decide (0 < a 1), fun d₁ d₂ ↦ ?_⟩
      rw [areAdjacentRays_intermediate_one_two ha2 hi]
      rcases lt_or_gt_of_ne (ha_ne 1) with h | h <;> cases d₁ <;> cases d₂ <;> simp_all <;> linarith
  obtain ⟨b, hb⟩ := hex
  refine ⟨auxSameParity i j b, ⟨hij, isActiveRefLine_of_intermediate (ha_ne 2) hi i,
      isActiveRefLine_of_intermediate (ha_ne 2) hi j, true, b,
      (hb true b).mpr (by cases b <;> rfl), by rw [auxSameParity_involutive]; cases b <;> rfl⟩, ?_⟩
  rintro s ⟨_, _, _, d₁, d₂, hadj, hs⟩; rw [← (hb d₁ d₂).mp hadj, ← hs, auxSameParity_involutive]

/-- When `ℓ_a` is non-horizontal and intermediate, there are exactly `3` active auxiliary points.
-/
theorem activeAuxPoints_card_of_isIntermediateLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hi : IsIntermediateLine a) :
    Nat.card {p : Fin 3 × Fin 3 × Bool // IsActiveAuxPoint a p.1 p.2.1 p.2.2} = 3 := by
  classical
  have h01 := intermediate_unique_aux_parity ha2 hi (by decide : (0 : Fin 3) < 1)
  have h02 := intermediate_unique_aux_parity ha2 hi (by decide : (0 : Fin 3) < 2)
  have h12 := intermediate_unique_aux_parity ha2 hi (by decide : (1 : Fin 3) < 2)
  let e : {p : Fin 3 × Fin 3 × Bool // IsActiveAuxPoint a p.1 p.2.1 p.2.2} ≃ Fin 3 :=
    { toFun := fun ⟨⟨i, j, _⟩, _⟩ ↦ if i = 0 ∧ j = 1 then 0 else if i = 0 ∧ j = 2 then 1 else 2
      invFun := fun
        | 0 => ⟨(0, 1, Classical.choose h01), (Classical.choose_spec h01).1⟩
        | 1 => ⟨(0, 2, Classical.choose h02), (Classical.choose_spec h02).1⟩
        | 2 => ⟨(1, 2, Classical.choose h12), (Classical.choose_spec h12).1⟩
      left_inv := by
        rintro ⟨⟨i, j, s⟩, hs⟩; have hij := hs.1
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hs ⊢
        · exact absurd hij (by decide)
        · exact Subtype.ext (Prod.ext rfl (Prod.ext rfl ((Classical.choose_spec h01).2 s hs).symm))
        · simp only [↓reduceIte, and_self]
          exact Subtype.ext (Prod.ext rfl (Prod.ext rfl ((Classical.choose_spec h02).2 s hs).symm))
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · simp only [show ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) by decide, ↓reduceIte]
          exact Subtype.ext (Prod.ext rfl (Prod.ext rfl ((Classical.choose_spec h12).2 s hs).symm))
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [Nat.card_congr e, Nat.card_fin]

/-- When `ℓ_a` is non-horizontal and not intermediate, there are exactly `2` active auxiliary
points. -/
theorem activeAuxPoints_card_of_not_isIntermediateLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hni : ¬ IsIntermediateLine a) :
    Nat.card {p : Fin 3 × Fin 3 × Bool // IsActiveAuxPoint a p.1 p.2.1 p.2.2} = 2 := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, HasActiveDistCoord a k := by
    by_contra hno; exact hni ((not_hasActiveDistCoord_iff ha_ne).mp (by push Not at hno; exact hno))
  let i₀ := (otherCoords k).1; let j₀ := (otherCoords k).2
  have hij0 : i₀ < j₀ := by fin_cases k <;> decide
  let e : {p : Fin 3 × Fin 3 × Bool // IsActiveAuxPoint a p.1 p.2.1 p.2.2} ≃ Bool :=
    { toFun := fun ⟨⟨_, _, s⟩, _⟩ ↦ s
      invFun := fun s ↦ ⟨(i₀, j₀, s), ⟨hij0,
        (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₀).mpr (otherCoords_ne k).1.symm,
        (isActiveRefLine_of_hasActiveDistCoord ha2 hk j₀).mpr (otherCoords_ne k).2.1.symm,
        true, auxSameParity i₀ j₀ s, areAdjacentRays_of_nonintermediate ha2 hk _ _,
        by cases auxSameParity i₀ j₀ s <;> rfl⟩⟩
      left_inv := by
        rintro ⟨⟨i, j, s⟩, hs⟩
        have hik := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i).mp hs.2.1
        have hjk := (isActiveRefLine_of_hasActiveDistCoord ha2 hk j).mp hs.2.2.1
        have hij := hs.1
        fin_cases k <;> fin_cases i <;> fin_cases j <;>
          simp_all [i₀, j₀, otherCoords_zero, otherCoords_one, otherCoords_two]
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma auxPoint_affine_combo {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hdeg : IsNondegenerateCone A a) {i j : Fin 3}
    (hij : i ≠ j) {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) (hfin1 : IsFiniteVertex a A κ i s₁)
    (hfin2 : IsFiniteVertex a A κ j s₂) :
    ∃ θ : ℝ, auxPoint a A i j s =
        (1 - θ) • nonhorizontalVertex a A κ i s₁ + θ • nonhorizontalVertex a A κ j s₂ ∧
      (1 - θ) * coneLinearVal A (nonhorizontalVertex a A κ i s₁) +
        θ * coneLinearVal A (nonhorizontalVertex a A κ j s₂) = 0 := by
  let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
  have hω : auxPoint a A i j s ∈ (affineSpan ℝ {v₁, v₂} : Set _) := by
    rw [← vertexLine_eq_affineSpan ha2 hdeg κ hfin1 hfin2]
    exact auxPoint_mem_vertexLine ha2 hA κ hij hs hfin
  rw [SetLike.mem_coe, ← vsub_vadd (auxPoint a A i j s) v₁, vadd_left_mem_affineSpan_pair] at hω
  obtain ⟨θ, hθ⟩ := hω
  have hω_eq : auxPoint a A i j s = (1 - θ) • v₁ + θ • v₂ := by
    rw [sub_eq_iff_eq_add.mp hθ.symm, vsub_eq_sub]; module
  have h0 := (coneLinearVal_eq_zero_iff_mem_planeSliceLine
    (auxPoint_mem_slicingPlane hij s)).mpr (auxPoint_mem_planeSliceLine hA hij hfin)
  change coneLinearVal A (auxPoint a A i j s) = 0 at h0
  rw [hω_eq, coneLinearVal_add, coneLinearVal_smul, coneLinearVal_smul] at h0; exact ⟨θ, hω_eq, h0⟩

theorem sub_auxPoint_eq_ratio_smul {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) (hfin1 : IsFiniteVertex a A κ i s₁)
    (hfin2 : IsFiniteVertex a A κ j s₂) :
    let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
    let ω := auxPoint a A i j s
    v₂ - ω = (coneLinearVal A v₂ / coneLinearVal A v₁) • (v₁ - ω) := by
  intro v₁ v₂ ω
  have hq : 0 < planeMaxNorm A / κ :=
    div_pos ((planeMaxNorm_pos_iff A).mpr (ne_zero_of_mem_planeAltParamSpace hA)) hκ
  have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hLv1 : coneLinearVal A v₁ ≠ 0 := by
    rw [show v₁ = nonhorizontalVertex a A κ i s₁ from rfl,
      coneLinearVal_nonhorizontalVertex κ i s₁ hfin1]
    exact div_ne_zero (mul_ne_zero hD (mul_ne_zero (signReal_ne_zero s₁) hq.ne')) hfin1
  obtain ⟨θ, hω_eq, hLω⟩ := auxPoint_affine_combo ha2 hA hdeg hij hs hfin hfin1 hfin2
  have hv1ω : v₁ - ω = θ • (v₁ - v₂) := by dsimp [ω]; rw [hω_eq]; module
  have hv2ω : v₂ - ω = (-(1 - θ)) • (v₁ - v₂) := by dsimp [ω]; rw [hω_eq]; module
  have hcoef : coneLinearVal A v₂ / coneLinearVal A v₁ * θ = -(1 - θ) := by
    have hmul : θ * coneLinearVal A v₂ = -(1 - θ) * coneLinearVal A v₁ := by linarith
    rw [div_mul_eq_mul_div, mul_comm (coneLinearVal A v₂) θ, hmul, mul_div_cancel_right₀ _ hLv1]
  rw [hv1ω, hv2ω, smul_smul, hcoef]

theorem sameRay_auxPoint_of_adjacentVertices {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) (hadj : AreAdjacentVertices a A κ i s₁ j s₂) :
    let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
    let ω := auxPoint a A i j s
    closedRay ω (v₁ - ω) = closedRay ω (v₂ - ω) ∧
      v₁ ∈ closedRay ω (v₂ - ω) ∧ v₂ ∈ closedRay ω (v₁ - ω) := by
  intro v₁ v₂ ω
  have hsub := sub_auxPoint_eq_ratio_smul ha2 hA hκ hdeg hij hs hfin hadj.1 hadj.2.1
  have hc_pos : 0 < coneLinearVal A v₂ / coneLinearVal A v₁ := by
    rcases mul_pos_iff.mp hadj.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h2 h1
    · exact div_pos_of_neg_of_neg h2 h1
  have hray : closedRay ω (v₁ - ω) = closedRay ω (v₂ - ω) := by
    dsimp only [v₁, v₂, ω]; rw [hsub, closedRay_smul_pos hc_pos]
  exact ⟨hray, by rw [← hray]; exact ⟨1, zero_le_one, by simp⟩,
    by rw [hray]; exact ⟨1, zero_le_one, by simp⟩⟩

theorem complementaryRays_eq_union_auxPoint_rays {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) (hdeg : IsNondegenerateCone A a) {κ : ℝ}
    {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) (hanti : AreAntiAdjacentVertices a A κ i s₁ j s₂) :
    let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
    let ω := auxPoint a A i j s
    ω ∈ openSegment ℝ v₁ v₂ ∧
      closedRay v₁ (v₁ - ω) ∪ closedRay v₂ (v₂ - ω) = complementaryRays v₁ v₂ := by
  intro v₁ v₂ ω; have hopp : coneLinearVal A v₁ * coneLinearVal A v₂ < 0 := hanti.2.2.1
  obtain ⟨θ, hω_eq, hLω⟩ := auxPoint_affine_combo ha2 hA hdeg hij hs hfin hanti.1 hanti.2.1
  have hdiff : coneLinearVal A v₁ - coneLinearVal A v₂ ≠ 0 := fun hd ↦ by
    rw [sub_eq_zero.mp hd] at hopp; linarith [sq_nonneg (coneLinearVal A v₂)]
  have hθ : θ = coneLinearVal A v₁ / (coneLinearVal A v₁ - coneLinearVal A v₂) :=
    eq_div_of_mul_eq hdiff (by linarith)
  have hθp : 0 < θ := by
    rw [hθ]; rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 (by linarith)
    · exact div_pos_of_neg_of_neg h1 (by linarith)
  have h1θp : 0 < 1 - θ := by
    rw [hθ, show 1 - coneLinearVal A v₁ / (coneLinearVal A v₁ - coneLinearVal A v₂) =
      (-coneLinearVal A v₂) / (coneLinearVal A v₁ - coneLinearVal A v₂) by field_simp [hdiff]; ring]
    rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (neg_pos.mpr h2) (by linarith)
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h2) (by linarith)
  refine ⟨by rw [openSegment_eq_image]; exact ⟨θ, ⟨hθp, by linarith⟩, hω_eq.symm⟩, ?_⟩
  rw [complementaryRays_def, show v₁ - ω = θ • (v₁ - v₂) by dsimp [ω]; rw [hω_eq]; module,
    show v₂ - ω = (1 - θ) • (v₂ - v₁) by dsimp [ω]; rw [hω_eq]; module,
    closedRay_smul_pos hθp, closedRay_smul_pos h1θp]

private lemma coneLinearVal_vertex_pos_mul_sign {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hdeg : IsNondegenerateCone A a) (κ : ℝ) {i : Fin 3} (hact : IsActiveRefLine a i)
    {s₁ d₁ : Bool} (hfin : IsFiniteVertex a A κ i s₁)
    (hray : nonhorizontalVertex a A κ i s₁ ∈ activeRay a i d₁) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ coneLinearVal A a / vertexDenom a A κ i s₁ = t₁ * signReal d₁ ∧
      coneLinearVal A (nonhorizontalVertex a A κ i s₁) =
        (planeMaxNorm A / κ) * t₁ * (signReal s₁ * signReal d₁) := by
  have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  refine ⟨(coneLinearVal A a / vertexDenom a A κ i s₁) * signReal d₁,
    (mem_activeRay_iff_param_pos ha2 hact d₁ (div_ne_zero hD hfin)).mp hray,
    by rw [mul_assoc, signReal_mul_self, mul_one], ?_⟩
  rw [coneLinearVal_nonhorizontalVertex κ i s₁ hfin,
    show coneLinearVal A a * (signReal s₁ * (planeMaxNorm A / κ)) / vertexDenom a A κ i s₁ =
      (coneLinearVal A a / vertexDenom a A κ i s₁) * (signReal d₁ * signReal d₁) *
        (signReal s₁ * (planeMaxNorm A / κ)) by rw [signReal_mul_self, mul_one]; ring]
  ring

private lemma coneLinearVal_inf_dir {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ} {j : Fin 3}
    {s₂ d₂ : Bool} (hinf2 : IsInfiniteVertex a A κ j s₂) :
    coneLinearVal A (signReal d₂ • refDirection a j) =
      (planeMaxNorm A / κ) * (signReal s₂ * signReal d₂) := by
  have hvd := vertexDenom_def a A κ j s₂; rw [(isInfiniteVertex_def _ _ _ _ _).mp hinf2] at hvd
  rw [coneLinearVal_smul, show coneLinearVal A (refDirection a j) =
    signReal s₂ * (planeMaxNorm A / κ) by linarith]; ring

private lemma beq_eq_of_scaled_prod_pos {q t₁ t₂ : ℝ} {s₁ s₂ d₁ d₂ : Bool} (hq : 0 < q)
    (ht1 : 0 < t₁) (ht2 : 0 < t₂)
    (h : 0 < q * t₁ * (signReal s₁ * signReal d₁) * (q * t₂ * (signReal s₂ * signReal d₂))) :
    (s₁ == s₂) = (d₁ == d₂) := by
  have hp := mul_pos (sq_pos_of_ne_zero hq.ne') (mul_pos ht1 ht2)
  have h12 : 0 < q ^ 2 * (t₁ * t₂) * (signReal (s₁ == s₂) * signReal (d₁ == d₂)) := by
    rw [signReal_beq, signReal_beq]; convert h using 1; ring
  refine eq_of_signReal_mul_pos ?_
  by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hle]

private lemma beq_eq_not_of_scaled_prod_neg {q t₁ t₂ : ℝ} {s₁ s₂ d₁ d₂ : Bool} (hq : 0 < q)
    (ht1 : 0 < t₁) (ht2 : 0 < t₂)
    (h : q * t₁ * (signReal s₁ * signReal d₁) * (q * t₂ * (signReal s₂ * signReal d₂)) < 0) :
    (s₁ == s₂) = (d₁ == !d₂) := by
  have hp := mul_pos (sq_pos_of_ne_zero hq.ne') (mul_pos ht1 ht2)
  have h12 : q ^ 2 * (t₁ * t₂) * -(signReal (s₁ == s₂) * signReal (d₁ == !d₂)) < 0 := by
    rw [signReal_beq, signReal_beq, signReal_not]; convert h using 1; ring
  refine eq_of_signReal_mul_pos ?_
  by_contra hle; push Not at hle; linarith [mul_nonneg hp.le (neg_nonneg.mpr hle)]

private lemma signReal_prod_eq_one_of_beq {s₁ s₂ d₁ d₂ : Bool} (h : (s₁ == s₂) = (d₁ == d₂)) :
    signReal s₁ * signReal d₁ * (signReal s₂ * signReal d₂) = 1 := by
  rw [show signReal s₁ * signReal d₁ * (signReal s₂ * signReal d₂) =
    signReal (s₁ == s₂) * signReal (d₁ == d₂) by rw [signReal_beq, signReal_beq]; ring, h]
  exact signReal_mul_self _

private lemma disjoint_closedRay_planeSliceLine_iff {A v u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hvS : v ∈ slicingPlane) (hu2 : u 2 = 0)
    (hLv : coneLinearVal A v ≠ 0) (hLu : coneLinearVal A u ≠ 0) :
    Disjoint (closedRay v u) (planeSliceLine A) ↔ 0 < coneLinearVal A v * coneLinearVal A u := by
  have hS : ∀ t : ℝ, v + t • u ∈ slicingPlane := fun t ↦ by
    rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu2, mul_zero,
      add_zero]; exact mem_slicingPlane_iff.mp hvS
  rw [Set.disjoint_left]; constructor
  · intro hdisj; by_contra hle; push Not at hle
    have hneg : coneLinearVal A v * coneLinearVal A u < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero hLv hLu)
    let t0 := -coneLinearVal A v / coneLinearVal A u
    have ht0 : 0 ≤ t0 := by
      dsimp [t0]; rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg_of_nonpos (neg_nonpos.mpr h1.le) h2.le
      · exact div_nonneg (neg_nonneg.mpr h1.le) h2.le
    exact hdisj ⟨t0, ht0, rfl⟩ ((coneLinearVal_eq_zero_iff_mem_planeSliceLine (hS t0)).mp (by
      rw [coneLinearVal_add, coneLinearVal_smul]; dsimp [t0]; field_simp [hLu]; ring))
  · rintro hpos z ⟨t, ht, rfl⟩ hzP
    have hz0 := (coneLinearVal_eq_zero_iff_mem_planeSliceLine (hS t)).mpr hzP
    rw [coneLinearVal_add, coneLinearVal_smul] at hz0
    rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

private lemma sign_product_of_inf_adj {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i₁ j₂ : Fin 3}
    {s₁ s₂ d₁ d₂ : Bool} (hadj : AreAdjacentToInfVertex a A κ i₁ s₁ d₁ j₂ d₂)
    (hinf2 : IsInfiniteVertex a A κ j₂ s₂) : (s₁ == s₂) = (d₁ == d₂) := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  obtain ⟨t₁, ht1, _, hLv1⟩ :=
    coneLinearVal_vertex_pos_mul_sign ha2 hdeg κ hadj.2.2.1.1 hadj.1 hadj.2.2.2.1
  have hLu2 := coneLinearVal_inf_dir (d₂ := d₂) hinf2
  have hL1 : coneLinearVal A (nonhorizontalVertex a A κ i₁ s₁) ≠ 0 := by
    rw [hLv1]; exact mul_ne_zero (mul_ne_zero hq.ne' ht1.ne')
      (mul_ne_zero (signReal_ne_zero s₁) (signReal_ne_zero d₁))
  have hL2 : coneLinearVal A (signReal d₂ • refDirection a j₂) ≠ 0 := by
    rw [hLu2]; exact mul_ne_zero hq.ne' (mul_ne_zero (signReal_ne_zero s₂) (signReal_ne_zero d₂))
  have hprod := (disjoint_closedRay_planeSliceLine_iff (A := A)
    (u := signReal d₂ • refDirection a j₂) (nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁)
    (by simp [refDirection_apply_two]) hL1 hL2).mp hadj.2.2.2.2
  rw [hLv1, hLu2] at hprod
  exact beq_eq_of_scaled_prod_pos hq ht1 zero_lt_one (by simpa [mul_one] using hprod)

theorem closedRay_auxPoint_eq_of_adjacentToInfVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i j : Fin 3} {s s₁ s₂ d₁ d₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) (hfin : IsFiniteAuxPoint a A i j s)
    (hadj : AreAdjacentToInfVertex a A κ i s₁ d₁ j d₂) (hinf2 : IsInfiniteVertex a A κ j s₂) :
    closedRay (nonhorizontalVertex a A κ i s₁)
        (nonhorizontalVertex a A κ i s₁ - auxPoint a A i j s) =
      closedRay (nonhorizontalVertex a A κ i s₁) (signReal d₂ • refDirection a j) := by
  have hAne := ne_zero_of_mem_planeAltParamSpace hA; have hij := hadj.2.2.1.2.2.1
  obtain ⟨u₁, u₂, hω, hsig, _⟩ := auxPoint_decomp ha2 hA hij hs hfin
  have hu1 : u₁ = coneLinearVal A a / vertexDenom a A κ i s₁ := by
    obtain ⟨_, v₁, v₂, hv, hv_eq⟩ := auxPoint_mem_vertexLine ha2 hA κ hij hs hfin
    obtain ⟨rfl, rfl⟩ := refDirection_combo_inj
      (refDirection_linearIndependent_of_isActiveRefLine ha2 hadj.2.2.1.1 hadj.2.2.1.2.1 hij)
      (hω.symm.trans hv)
    rw [(isInfiniteVertex_def _ _ _ _ _).mp hinf2, zero_mul, add_zero] at hv_eq
    exact eq_div_of_mul_eq hadj.1 (by linarith)
  obtain ⟨t₁, ht1, hdiv1, _⟩ :=
    coneLinearVal_vertex_pos_mul_sign ha2 hdeg κ hadj.2.2.1.1 hadj.1 hadj.2.2.2.1
  have hsign := signReal_prod_eq_one_of_beq (sign_product_of_inf_adj ha2 hAne hκ hdeg hadj hinf2)
  have hu2_neg : -u₂ = t₁ * signReal d₂ := by
    have hu2 : u₂ = -(signReal s₁ * signReal s₂) * u₁ := by
      linear_combination congrArg (fun z ↦ signReal s₂ * z) hsig - u₂ * signReal_mul_self s₂
    rw [hu2, hu1, hdiv1]; calc -(-(signReal s₁ * signReal s₂) * (t₁ * signReal d₁))
      _ = t₁ * (signReal s₁ * signReal d₁ * (signReal s₂ * signReal d₂)) * signReal d₂ := by
          linear_combination -(t₁ * signReal s₁ * signReal d₁ * signReal s₂) *
            signReal_mul_self d₂
      _ = t₁ * signReal d₂ := by rw [hsign, mul_one]
  rw [show nonhorizontalVertex a A κ i s₁ - auxPoint a A i j s =
    t₁ • (signReal d₂ • refDirection a j) by
      rw [nonhorizontalVertex_def, ← hu1, hω, show (a + u₁ • refDirection a i) -
        (a + u₁ • refDirection a i + u₂ • refDirection a j) = (-u₂) • refDirection a j by module,
        hu2_neg, smul_smul], closedRay_smul_pos ht1]

end ActiveAuxPointsAndConstruction

end Papers.arxiv_2207_07865

