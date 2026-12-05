module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.LineDistance
import Mathlib.Tactic.FinCases

/-!
# Section 4.1: Vertices of Non-Horizontal Taxicab Conic Sections

This module formalizes Section 4.1 of *A new perspective on taxicab conic sections*
(`arXiv:2207.07865`, Section `\ref{conicsectionswhenellisnonhorizontalsection}`).

## Main declarations

* `coneLinearVal`, `signReal`, `refDirection`,
  `vertexDenom`, `IsFiniteVertex`,
  `IsInfiniteVertex`: linear functionals, reference directions, and denominator
  predicates along the reference lines `ρ^0, ρ^1, ρ^2`.
* `nonhorizontalVertex`, `nonhorizontalVertex_zero_eq`,
  `nonhorizontalVertex_one_eq`, `nonhorizontalVertex_two_eq`:
  explicit vertex formulas (`\label{v1formulaeqn}`–`\label{v3altformulaeq}`).
* `mem_taxicabCone_inter_refLine_iff`: Theorem `\label{nonhorizontalverticesthm}`,
  identifying `taxicabCone a A κ ∩ refLine a i` on active reference lines.

## Source correspondence

* Section 4.1 (`\label{nonhorizontalverticesthm}`, `\label{v1formulaeqn}`–
  `\label{v3altformulaeq}`): `vertexDenom`, `nonhorizontalVertex`,
  `nonhorizontalVertex_zero_eq`, `nonhorizontalVertex_one_eq`, `nonhorizontalVertex_two_eq`,
  `mem_taxicabCone_inter_refLine_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Metric Set

section NonhorizontalVertices

/-- The defining linear functional `A 0 * x 0 + A 1 * x 1 + A 2 * x 2` of `P_A`. -/
def coneLinearVal (A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : ℝ :=
  A 0 * x 0 + A 1 * x 1 + A 2 * x 2

theorem coneLinearVal_def (A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    coneLinearVal A x = A 0 * x 0 + A 1 * x 1 + A 2 * x 2 := rfl

theorem coneLinearVal_add (A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    coneLinearVal A (x + y) = coneLinearVal A x + coneLinearVal A y := by
  simp only [coneLinearVal_def, PiLp.add_apply]
  ring

theorem coneLinearVal_smul (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    coneLinearVal A (r • x) = r * coneLinearVal A x := by
  simp only [coneLinearVal_def, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coneLinearVal_eq_zero_iff_mem_planeSliceLine {A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ slicingPlane) :
    coneLinearVal A x = 0 ↔ x ∈ planeSliceLine A := by
  rw [coneLinearVal_def, mem_planeSliceLine_iff, and_iff_left (mem_slicingPlane_iff.mp hx)]

theorem isNondegenerateCone_iff_coneLinearVal_ne_zero (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsNondegenerateCone A a ↔ coneLinearVal A a ≠ 0 := by
  rw [isNondegenerateCone_def, coneLinearVal_def]

theorem infDist_taxicabPlane_eq_div_planeMaxNorm {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist x (taxicabPlane A) = |coneLinearVal A x| / planeMaxNorm A := by
  rw [infDist_taxicabPlane_eq hA, coneLinearVal_def]

/-- Sign factor `1` (`true`) or `-1` (`false`) indexing `±` vertex and ray branches. -/
def signReal (s : Bool) : ℝ :=
  if s then 1 else -1

theorem signReal_def (s : Bool) : signReal s = if s then 1 else -1 := rfl

@[simp]
theorem signReal_true : signReal true = 1 := rfl

@[simp]
theorem signReal_false : signReal false = -1 := rfl

theorem signReal_ne_zero (s : Bool) : signReal s ≠ 0 := by
  cases s <;> norm_num

theorem abs_signReal (s : Bool) : |signReal s| = 1 := by
  cases s <;> norm_num

theorem signReal_mul_self (s : Bool) : signReal s * signReal s = 1 := by
  cases s <;> norm_num

theorem signReal_not (s : Bool) : signReal (!s) = -signReal s := by
  cases s <;> simp

/-- Direction vector along reference line `ρ^i` parallel to `S`, normalized so that moving by
`t` from `a` gives distance `|t|` to `ℓ_a`. -/
def refDirection (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  match i with
  | 0 => mkVec3 1 0 0
  | 1 => mkVec3 0 1 0
  | 2 => mkVec3 (a 0) (a 1) 0

theorem refDirection_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    refDirection a i = match i with
      | 0 => mkVec3 1 0 0
      | 1 => mkVec3 0 1 0
      | 2 => mkVec3 (a 0) (a 1) 0 := rfl

@[simp]
theorem refDirection_zero (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    refDirection a 0 = mkVec3 1 0 0 := rfl

@[simp]
theorem refDirection_one (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    refDirection a 1 = mkVec3 0 1 0 := rfl

@[simp]
theorem refDirection_two (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    refDirection a 2 = mkVec3 (a 0) (a 1) 0 := rfl

theorem refDirection_apply_two (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    refDirection a i 2 = 0 := by
  fin_cases i <;> rfl

theorem coneLinearVal_refDirection (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    coneLinearVal A (refDirection a i) =
      match i with
      | 0 => A 0
      | 1 => A 1
      | 2 => A 0 * a 0 + A 1 * a 1 := by
  fin_cases i <;> simp [coneLinearVal_def]

/-- Denominator `±(M / κ) - coneLinearVal A (refDirection a i)` in the vertex formulas of
Theorem `\label{nonhorizontalverticesthm}`. -/
noncomputable def vertexDenom (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s : Bool) : ℝ :=
  signReal s * (planeMaxNorm A / κ) - coneLinearVal A (refDirection a i)

theorem vertexDenom_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s : Bool) :
    vertexDenom a A κ i s =
      signReal s * (planeMaxNorm A / κ) - coneLinearVal A (refDirection a i) := rfl

theorem vertexDenom_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    vertexDenom a A κ 0 s = signReal s * (planeMaxNorm A / κ) - A 0 := by
  rw [vertexDenom_def, coneLinearVal_refDirection]

theorem vertexDenom_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    vertexDenom a A κ 1 s = signReal s * (planeMaxNorm A / κ) - A 1 := by
  rw [vertexDenom_def, coneLinearVal_refDirection]

theorem vertexDenom_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    vertexDenom a A κ 2 s =
      signReal s * (planeMaxNorm A / κ) - (A 0 * a 0 + A 1 * a 1) := by
  rw [vertexDenom_def, coneLinearVal_refDirection]

/-- Predicate expressing that the `(i, s)` vertex `v^{i s}` is finite (nonzero denominator). -/
def IsFiniteVertex (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s : Bool) : Prop :=
  vertexDenom a A κ i s ≠ 0

theorem isFiniteVertex_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s : Bool) :
    IsFiniteVertex a A κ i s ↔ vertexDenom a A κ i s ≠ 0 := Iff.rfl

/-- Predicate expressing that the `(i, s)` vertex `v^{i s}` lies at infinity (zero denominator).
-/
def IsInfiniteVertex (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s : Bool) : Prop :=
  vertexDenom a A κ i s = 0

theorem isInfiniteVertex_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s : Bool) :
    IsInfiniteVertex a A κ i s ↔ vertexDenom a A κ i s = 0 := Iff.rfl

theorem isInfiniteVertex_not_opp {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) {i : Fin 3} {s : Bool} (hinf : IsInfiniteVertex a A κ i s) :
    IsFiniteVertex a A κ i (!s) := by
  rw [isInfiniteVertex_def, vertexDenom_def] at hinf
  rw [isFiniteVertex_def, vertexDenom_def]
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  cases s <;> simp only [Bool.not_false, Bool.not_true, signReal_true, signReal_false] at hinf ⊢ <;>
    linarith [div_pos hM hκ]

/-- The vertex `v^{i s}` (`s = true` for `+`, `s = false` for `-`) on reference line `ρ^i`
for a non-horizontal defining line (`a 2 = 1`). Totalized to `a` when `vertexDenom = 0`, so callers
must guard with `IsFiniteVertex a A κ i s`. -/
noncomputable def nonhorizontalVertex (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s : Bool) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  a + (coneLinearVal A a / vertexDenom a A κ i s) • refDirection a i

theorem nonhorizontalVertex_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s : Bool) :
    nonhorizontalVertex a A κ i s =
      a + (coneLinearVal A a / vertexDenom a A κ i s) • refDirection a i := rfl

theorem nonhorizontalVertex_zero_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) (s : Bool)
    (hfin : IsFiniteVertex a A κ 0 s) :
    let δ := planeDelta A
    let M := planeMaxNorm A
    let d := signReal s * (M / κ) - A 0
    nonhorizontalVertex a A κ 0 s =
      mkVec3 (a 0 + (A 0 * a 0 + A 1 * a 1 + δ) / d) (a 1) 1 ∧
    nonhorizontalVertex a A κ 0 s =
      mkVec3 ((signReal s * (M / κ) * a 0 + A 1 * a 1 + δ) / d) (a 1) 1 := by
  have hδ : planeDelta A = A 2 := planeDelta_eq_of_mem_altParamSpace hA
  have hD : coneLinearVal A a = A 0 * a 0 + A 1 * a 1 + planeDelta A := by
    rw [coneLinearVal_def, ha2, mul_one, hδ]
  have hd_ne : signReal s * (planeMaxNorm A / κ) - A 0 ≠ 0 := by
    simpa [isFiniteVertex_def, vertexDenom_zero] using hfin
  have hfirst : nonhorizontalVertex a A κ 0 s =
      mkVec3 (a 0 + (A 0 * a 0 + A 1 * a 1 + planeDelta A) /
        (signReal s * (planeMaxNorm A / κ) - A 0)) (a 1) 1 := by
    rw [nonhorizontalVertex_def, vertexDenom_zero, hD]
    ext m
    fin_cases m <;> simp [ha2]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, mkVec3_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  rw [add_div' _ _ _ hd_ne]
  congr 1
  ring

theorem nonhorizontalVertex_one_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) (s : Bool)
    (hfin : IsFiniteVertex a A κ 1 s) :
    let δ := planeDelta A
    let M := planeMaxNorm A
    let d := signReal s * (M / κ) - A 1
    nonhorizontalVertex a A κ 1 s =
      mkVec3 (a 0) (a 1 + (A 0 * a 0 + A 1 * a 1 + δ) / d) 1 ∧
    nonhorizontalVertex a A κ 1 s =
      mkVec3 (a 0) ((signReal s * (M / κ) * a 1 + A 0 * a 0 + δ) / d) 1 := by
  have hδ : planeDelta A = A 2 := planeDelta_eq_of_mem_altParamSpace hA
  have hD : coneLinearVal A a = A 0 * a 0 + A 1 * a 1 + planeDelta A := by
    rw [coneLinearVal_def, ha2, mul_one, hδ]
  have hd_ne : signReal s * (planeMaxNorm A / κ) - A 1 ≠ 0 := by
    simpa [isFiniteVertex_def, vertexDenom_one] using hfin
  have hfirst : nonhorizontalVertex a A κ 1 s =
      mkVec3 (a 0) (a 1 + (A 0 * a 0 + A 1 * a 1 + planeDelta A) /
        (signReal s * (planeMaxNorm A / κ) - A 1)) 1 := by
    rw [nonhorizontalVertex_def, vertexDenom_one, hD]
    ext m
    fin_cases m <;> simp [ha2]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, mkVec3_eq_iff]
  refine ⟨rfl, ?_, rfl⟩
  rw [add_div' _ _ _ hd_ne]
  congr 1
  ring

theorem nonhorizontalVertex_two_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) (s : Bool)
    (hfin : IsFiniteVertex a A κ 2 s) :
    let δ := planeDelta A
    let M := planeMaxNorm A
    let d := signReal s * (M / κ) - (A 0 * a 0 + A 1 * a 1)
    let rtilde := (A 0 * a 0 + A 1 * a 1 + δ) / d
    let r := (signReal s * (M / κ) + δ) / d
    nonhorizontalVertex a A κ 2 s =
      mkVec3 ((1 + rtilde) * a 0) ((1 + rtilde) * a 1) 1 ∧
    nonhorizontalVertex a A κ 2 s = mkVec3 (r * a 0) (r * a 1) 1 := by
  have hδ : planeDelta A = A 2 := planeDelta_eq_of_mem_altParamSpace hA
  have hD : coneLinearVal A a = A 0 * a 0 + A 1 * a 1 + planeDelta A := by
    rw [coneLinearVal_def, ha2, mul_one, hδ]
  have hd_ne : signReal s * (planeMaxNorm A / κ) - (A 0 * a 0 + A 1 * a 1) ≠ 0 := by
    simpa [isFiniteVertex_def, vertexDenom_two] using hfin
  have hfirst : nonhorizontalVertex a A κ 2 s =
      mkVec3 ((1 + (A 0 * a 0 + A 1 * a 1 + planeDelta A) /
          (signReal s * (planeMaxNorm A / κ) - (A 0 * a 0 + A 1 * a 1))) * a 0)
        ((1 + (A 0 * a 0 + A 1 * a 1 + planeDelta A) /
          (signReal s * (planeMaxNorm A / κ) - (A 0 * a 0 + A 1 * a 1))) * a 1) 1 := by
    rw [nonhorizontalVertex_def, vertexDenom_two, hD]
    ext m
    fin_cases m <;> simp [ha2] <;> ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hr : 1 + (A 0 * a 0 + A 1 * a 1 + planeDelta A) /
        (signReal s * (planeMaxNorm A / κ) - (A 0 * a 0 + A 1 * a 1)) =
      (signReal s * (planeMaxNorm A / κ) + planeDelta A) /
        (signReal s * (planeMaxNorm A / κ) - (A 0 * a 0 + A 1 * a 1)) := by
    rw [one_add_div hd_ne]
    congr 1
    ring
  rw [hr]

theorem nonhorizontalVertex_mem_slicingPlane {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) (i : Fin 3) (s : Bool) :
    nonhorizontalVertex a A κ i s ∈ slicingPlane := by
  rw [mem_slicingPlane_iff, nonhorizontalVertex_def, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, refDirection_apply_two, mul_zero, add_zero, ha2]

theorem add_smul_refDirection_mem_refLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (i : Fin 3) (t : ℝ) :
    a + t • refDirection a i ∈ refLine a i := by
  rw [mem_refLine_iff, mem_slicingPlane_iff]
  refine ⟨?_, ?_⟩
  · fin_cases i
    · simp [ha2]
    · simp [ha2]
    · simp; ring
  · simp [refDirection_apply_two, ha2]

theorem nonhorizontalVertex_mem_refLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) (i : Fin 3) (s : Bool) :
    nonhorizontalVertex a A κ i s ∈ refLine a i :=
  add_smul_refDirection_mem_refLine ha2 i _

theorem coneLinearVal_nonhorizontalVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (κ : ℝ) (i : Fin 3) (s : Bool) (hfin : IsFiniteVertex a A κ i s) :
    coneLinearVal A (nonhorizontalVertex a A κ i s) =
      coneLinearVal A a * (signReal s * (planeMaxNorm A / κ)) / vertexDenom a A κ i s := by
  rw [nonhorizontalVertex_def, coneLinearVal_add, coneLinearVal_smul, div_mul_eq_mul_div,
    add_div' _ _ _ hfin]
  congr 1
  rw [vertexDenom_def]
  ring

theorem ne_zero_of_isActiveRefLine_two {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hact : IsActiveRefLine a 2) : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have h2 : ¬ HasActiveDistCoord a 2 := fun hk2 ↦
    (isActiveRefLine_of_z_eq_one_iff ha2 2).mp hact 2 hk2 rfl
  have hdom2 : Dominates a 2 := by
    have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
    rw [dominates_def, hf2, Finset.sum_pair (by decide), hzero.1, hzero.2, ha2]
    norm_num
  exact h2 (hasActiveDistCoord_two_of_steep hdom2)

theorem exists_param_of_mem_refLine {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {i : Fin 3} (hact : IsActiveRefLine a i) (hx : x ∈ refLine a i) :
    ∃ t : ℝ, x = a + t • refDirection a i := by
  fin_cases i
  · have hx' := (mem_refLine_zero_iff_of_z_eq_one ha2).mp hx
    refine ⟨x 0 - a 0, ?_⟩
    ext m
    fin_cases m <;> simp [hx'.1, hx'.2, ha2]
  · have hx' := (mem_refLine_one_iff_of_z_eq_one ha2).mp hx
    refine ⟨x 1 - a 1, ?_⟩
    ext m
    fin_cases m <;> simp [hx'.1, hx'.2, ha2]
  · dsimp only [Fin.reduceFinMk] at hact hx ⊢
    have hx' := mem_refLine_two_iff.mp hx
    have ha01 := ne_zero_of_isActiveRefLine_two ha2 hact
    rcases le_total (|a 1|) (|a 0|) with h10 | h01
    · have ha0 : a 0 ≠ 0 := fun h0 ↦
        ha01.elim (fun h ↦ h h0) (fun h ↦ h (abs_nonpos_iff.mp (by rwa [h0, abs_zero] at h10)))
      refine ⟨x 0 / a 0 - 1, ?_⟩
      ext m
      fin_cases m
      · dsimp only [Fin.zero_eta]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_two, mkVec3_zero]
        field_simp [ha0]; ring
      · dsimp only [Fin.mk_one]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_two, mkVec3_one]
        have hx1 : x 1 = a 1 * x 0 / a 0 := by field_simp [ha0]; linarith [hx'.1]
        rw [hx1]; field_simp [ha0]; ring
      · dsimp only [Fin.reduceFinMk]
        simp [ha2, hx'.2]
    · have ha1 : a 1 ≠ 0 := fun h1 ↦
        ha01.elim (fun h ↦ h (abs_nonpos_iff.mp (by rwa [h1, abs_zero] at h01))) (fun h ↦ h h1)
      refine ⟨x 1 / a 1 - 1, ?_⟩
      ext m
      fin_cases m
      · dsimp only [Fin.zero_eta]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_two, mkVec3_zero]
        have hx0 : x 0 = a 0 * x 1 / a 1 := by field_simp [ha1]; linarith [hx'.1]
        rw [hx0]; field_simp [ha1]; ring
      · dsimp only [Fin.mk_one]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_two, mkVec3_one]
        field_simp [ha1]; ring
      · dsimp only [Fin.reduceFinMk]
        simp [ha2, hx'.2]

theorem infDist_taxicabLine_add_smul_refDirection {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {i : Fin 3} (hact : IsActiveRefLine a i) (t : ℝ) :
    Metric.infDist (a + t • refDirection a i) (taxicabLine a) = |t| := by
  have hx := add_smul_refDirection_mem_refLine ha2 i t
  fin_cases i
  · have h := infDist_taxicabLine_on_refLine_zero ha2 hact hx
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  · have h := infDist_taxicabLine_on_refLine_one ha2 hact hx
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  · dsimp only [Fin.reduceFinMk] at hact hx ⊢
    have hpair := infDist_taxicabLine_on_refLine_two_of_le ha2 hact hx
    have ha01 := ne_zero_of_isActiveRefLine_two ha2 hact
    rcases le_total (|a 1|) (|a 0|) with h10 | h01
    · have ha0 : a 0 ≠ 0 := fun h0 ↦
        ha01.elim (fun h ↦ h h0) (fun h ↦ h (abs_nonpos_iff.mp (by rwa [h0, abs_zero] at h10)))
      have h := hpair.1 h10 ha0
      have hcoord : (a + t • refDirection a 2) 0 / a 0 = 1 + t := by
        simp only [PiLp.add_apply, refDirection_two, mkVec3_smul, mkVec3_zero]
        field_simp [ha0]
      rw [h, hcoord, show (1 : ℝ) - (1 + t) = -t by ring, abs_neg]
    · have ha1 : a 1 ≠ 0 := fun h1 ↦
        ha01.elim (fun h ↦ h (abs_nonpos_iff.mp (by rwa [h1, abs_zero] at h01))) (fun h ↦ h h1)
      have h := hpair.2 h01 ha1
      have hcoord : (a + t • refDirection a 2) 1 / a 1 = 1 + t := by
        simp only [PiLp.add_apply, refDirection_two, mkVec3_smul, mkVec3_one]
        field_simp [ha1]
      rw [h, hcoord, show (1 : ℝ) - (1 + t) = -t by ring, abs_neg]

private lemma abs_eq_iff_vertex_param {q D c t : ℝ} (hq : 0 < q) (hD : D ≠ 0) :
    q * |t| = |D + t * c| ↔
      ∃ s : Bool, signReal s * q - c ≠ 0 ∧ t = D / (signReal s * q - c) := by
  constructor
  · intro heq
    rcases le_total 0 t with ht | ht <;> rcases le_total 0 (D + t * c) with hL | hL
    · rw [abs_of_nonneg ht, abs_of_nonneg hL] at heq
      have hmul : t * (signReal true * q - c) = D := by simp only [signReal_true]; linarith
      have hden : signReal true * q - c ≠ 0 := fun hz ↦
        hD (by rw [hz, mul_zero] at hmul; exact hmul.symm)
      exact ⟨true, hden, eq_div_of_mul_eq hden hmul⟩
    · rw [abs_of_nonneg ht, abs_of_nonpos hL] at heq
      have hmul : t * (signReal false * q - c) = D := by simp only [signReal_false]; linarith
      have hden : signReal false * q - c ≠ 0 := fun hz ↦
        hD (by rw [hz, mul_zero] at hmul; exact hmul.symm)
      exact ⟨false, hden, eq_div_of_mul_eq hden hmul⟩
    · rw [abs_of_nonpos ht, abs_of_nonneg hL] at heq
      have hmul : t * (signReal false * q - c) = D := by simp only [signReal_false]; linarith
      have hden : signReal false * q - c ≠ 0 := fun hz ↦
        hD (by rw [hz, mul_zero] at hmul; exact hmul.symm)
      exact ⟨false, hden, eq_div_of_mul_eq hden hmul⟩
    · rw [abs_of_nonpos ht, abs_of_nonpos hL] at heq
      have hmul : t * (signReal true * q - c) = D := by simp only [signReal_true]; linarith
      have hden : signReal true * q - c ≠ 0 := fun hz ↦
        hD (by rw [hz, mul_zero] at hmul; exact hmul.symm)
      exact ⟨true, hden, eq_div_of_mul_eq hden hmul⟩
  · rintro ⟨s, hden, rfl⟩
    have hmul : signReal s * q * (D / (signReal s * q - c)) =
        D + D / (signReal s * q - c) * c := by
      field_simp [hden]
      ring
    have habs := congrArg abs hmul
    rw [abs_mul, abs_mul, abs_signReal, one_mul, abs_of_pos hq] at habs
    exact habs

theorem nonhorizontalVertex_mem_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) {i : Fin 3} (hact : IsActiveRefLine a i)
    (hdeg : IsNondegenerateCone A a) {s : Bool} (hfin : IsFiniteVertex a A κ i s) :
    nonhorizontalVertex a A κ i s ∈ taxicabCone a A κ := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  let t := coneLinearVal A a / vertexDenom a A κ i s
  have heq : (planeMaxNorm A / κ) * |t| =
      |coneLinearVal A a + t * coneLinearVal A (refDirection a i)| :=
    (abs_eq_iff_vertex_param hq hD).mpr ⟨s, hfin, rfl⟩
  rw [mem_taxicabCone_iff, nonhorizontalVertex_def,
    infDist_taxicabLine_add_smul_refDirection ha2 hact t,
    infDist_taxicabPlane_eq_div_planeMaxNorm hA, coneLinearVal_add, coneLinearVal_smul]
  calc |t|
    _ = (κ / planeMaxNorm A) * ((planeMaxNorm A / κ) * |t|) := by field_simp [hM.ne', hκ.ne']
    _ = (κ / planeMaxNorm A) * |coneLinearVal A a + t * coneLinearVal A (refDirection a i)| := by
        rw [heq]
    _ = κ * (|coneLinearVal A a + t * coneLinearVal A (refDirection a i)| / planeMaxNorm A) := by
        ring

/-- Theorem `\label{nonhorizontalverticesthm}`: for a nondegenerate cone with non-horizontal
defining line (`a 2 = 1`), the intersection of the cone with each active reference line `ρ^i`
consists precisely of the finite vertices `v^{i ±}` (`nonhorizontalVertex a A κ i s`). -/
theorem mem_taxicabCone_inter_refLine_iff {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i : Fin 3} (hact : IsActiveRefLine a i) {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ refLine a i) :
    x ∈ taxicabCone a A κ ↔
      ∃ s : Bool, IsFiniteVertex a A κ i s ∧ x = nonhorizontalVertex a A κ i s := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  constructor
  · intro hxcone
    obtain ⟨t, rfl⟩ := exists_param_of_mem_refLine ha2 hact hx
    rw [mem_taxicabCone_iff, infDist_taxicabLine_add_smul_refDirection ha2 hact t,
      infDist_taxicabPlane_eq_div_planeMaxNorm hA, coneLinearVal_add, coneLinearVal_smul] at hxcone
    have hmul : (planeMaxNorm A / κ) * |t| =
        |coneLinearVal A a + t * coneLinearVal A (refDirection a i)| := by
      calc (planeMaxNorm A / κ) * |t|
        _ = (planeMaxNorm A / κ) *
              (κ * (|coneLinearVal A a + t * coneLinearVal A (refDirection a i)| /
                planeMaxNorm A)) := by rw [hxcone]
        _ = |coneLinearVal A a + t * coneLinearVal A (refDirection a i)| := by
            field_simp [hM.ne', hκ.ne']
    obtain ⟨s, hsden, rfl⟩ := (abs_eq_iff_vertex_param hq hD).mp hmul
    exact ⟨s, hsden, rfl⟩
  · rintro ⟨s, hfin, rfl⟩
    exact nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hact hdeg hfin

end NonhorizontalVertices

end Papers.arxiv_2207_07865
