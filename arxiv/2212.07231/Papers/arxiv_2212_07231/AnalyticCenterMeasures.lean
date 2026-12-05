module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Timo Berthold, Mathieu
   Besançon, Thorsten Koch, "Cutting Plane Selection with Analytic Centers and Multiregression",
   arXiv:2212.07231, https://arxiv.org/abs/2212.07231. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07231.Dominance

/-!
# Analytic Center-Based Cut Quality Measures

Formalization of Section 3.1 and the non-dual-degenerate coincidence and
dominance-consistency results (`main.tex`, Section 3.3) of Turner, Berthold, Besançon, and Koch
(`arXiv:2212.07231`): analytic centers of the LP relaxation polytope and optimal face, analytic
efficacy, analytic directed cutoff distance, approximate analytic directed cutoff distance,
relative-interior containment, extreme-point separation, uniqueness and dual-degeneracy behavior,
invariance under positive row scaling, affine equivariance, redundant-inequality shift, strict
interior behavior, and dominance consistency.

## Main declarations

- `polyCenter`, `optFaceCenter`, `lpOptFaceCenter`, `optFaceCenter_eq_lpOptFaceCenter`:
  analytic centers $\mathbf{x}^C$ and $\mathbf{x}^F$ of the LP relaxation and optimal face.
- `aEff`, `analyticEff`, `aDcd`, `analyticDcd`, `approxADcd`: analytic efficacy, analytic
  directed cutoff distance, approximate analytic directed cutoff distance, and positive cut
  scaling invariance (`aEff_smul`, `analyticEff_smul`, `aDcd_smul`, `analyticDcd_smul`,
  `approxADcd_smul`).
- `existsUnique_isIntrinsicAnalyticCenter_lpRelax`, `isIntrinsicAnalyticCenter_polyCenter`,
  `polyCenter_mem_intrinsicInterior`, `polyCenter_mem_lpRelaxSet`,
  `existsUnique_isIntrinsicAnalyticCenter_lpOptFace`, `isIntrinsicAnalyticCenter_lpOptFaceCenter`,
  `lpOptFaceCenter_mem_intrinsicInterior`, `lpOptFaceCenter_mem_lpOptimalFace`: existence,
  uniqueness, and relative-interior containment.
- `polyCenter_notMem_extremePoints`, `lpOptFaceCenter_eq_of_unique`,
  `lpOptFaceCenter_ne_of_dualDegenerate`, `eff_measures_eq_of_unique_optimal`: extreme-point
  separation, non-dual-degenerate coincidence with classical/multiple-LP efficacy, and
  dual-degenerate separation.
- `logBarrierPotential_fullLP`, `polyCenter_eq_analyticCenter`, `polyCenter_rowScale_eq`,
  `intrinsicAnalyticCenter_fullLP_affineMap`, `polyCenter_affineMap`,
  `exists_lpRelax_redundant_ineq_polyCenter_shift`: explicit barrier expansion, positive row
  scaling invariance, affine equivariance, and redundant-inequality center shift.
- `polyhedronStrictInterior_optFace_eq_empty`, `exists_strictInterior_slack_relaxation`,
  `dominanceConsistent_analyticEff`, `dominanceConsistent_aEff`,
  `dominanceConsistent_analyticDcd`, `dominanceConsistent_approxADcd_of_mem`,
  `dominanceConsistent_approxADcd_of_notMem`: emptiness of the strict interior on equality-defined
  faces, strict feasibility under $\varepsilon$-slack relaxation, and dominance consistency of
  analytic efficacy and analytic directed cutoff measures.

## Source correspondence

Corresponds to `main.tex`:

- Section 3.1 (`\label{subsec:ae}`, lines 231–274): `polyCenter`, `optFaceCenter`,
  `lpOptFaceCenter`, `optFaceCenter_eq_lpOptFaceCenter`, `aEff`, `analyticEff`, `aDcd`,
  `analyticDcd`, `approxADcd`, `existsUnique_isIntrinsicAnalyticCenter_lpRelax`,
  `polyCenter_mem_intrinsicInterior`, `existsUnique_isIntrinsicAnalyticCenter_lpOptFace`,
  `lpOptFaceCenter_mem_intrinsicInterior`, `polyCenter_notMem_extremePoints`,
  `lpOptFaceCenter_ne_of_dualDegenerate`, `logBarrierPotential_fullLP`, `polyCenter_rowScale_eq`,
  `intrinsicAnalyticCenter_fullLP_affineMap`, `polyCenter_affineMap`,
  `exists_lpRelax_redundant_ineq_polyCenter_shift`, `polyhedronStrictInterior_optFace_eq_empty`,
  `exists_strictInterior_slack_relaxation`.
- Section 3.3 (lines 550, 578–628): `lpOptFaceCenter_eq_of_unique`,
  `eff_measures_eq_of_unique_optimal`, `dominanceConsistent_analyticEff`,
  `dominanceConsistent_aEff`, `dominanceConsistent_analyticDcd`,
  `dominanceConsistent_approxADcd_of_mem`, `dominanceConsistent_approxADcd_of_notMem`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter PaperLib
open scoped Matrix BigOperators

namespace Papers.arxiv_2212_07231

/-! ### Analytic centers of the LP relaxation and optimal face -/

section Centers

variable {m n : Type*} [Finite m] [Fintype n]

/-- Analytic center $\mathbf{x}^C$ of the continuous LP relaxation polytope
`lpRelaxSet A b l u`. -/
noncomputable def polyCenter (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) : n → ℝ :=
  Optimization.intrinsicAnalyticCenter (fullLPMatrix A) (fullLPRhs b l u)

/-- Definitional equality for `polyCenter`. -/
lemma polyCenter_def (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → ℝ) :
    polyCenter A b l u =
      Optimization.intrinsicAnalyticCenter (fullLPMatrix A) (fullLPRhs b l u) := rfl

/-- Analytic center $\mathbf{x}^F$ of the optimal face defined by fixing the objective value
`c ⬝ᵥ x = c ⬝ᵥ xLP` over `lpRelaxSet A b l u`. -/
noncomputable def optFaceCenter (A : Matrix m n ℝ) (b : m → ℝ) (c l u xLP : n → ℝ) : n → ℝ :=
  Optimization.intrinsicAnalyticCenter (optFaceMatrix A c) (optFaceRhs b l u (c ⬝ᵥ xLP))

/-- Definitional equality for `optFaceCenter`. -/
lemma optFaceCenter_def (A : Matrix m n ℝ) (b : m → ℝ) (c l u xLP : n → ℝ) :
    optFaceCenter A b c l u xLP =
      Optimization.intrinsicAnalyticCenter (optFaceMatrix A c) (optFaceRhs b l u (c ⬝ᵥ xLP)) := rfl

/-- Canonical analytic center $\mathbf{x}^F$ of the LP optimal face `lpOptimalFace A b c l u`,
independent of the choice of optimal vertex. -/
noncomputable def lpOptFaceCenter (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) : n → ℝ :=
  Optimization.intrinsicAnalyticCenter (optFaceMatrix A c)
    (optFaceRhs b l u (lpOptimalValue A b c l u))

/-- Definitional equality for `lpOptFaceCenter`. -/
lemma lpOptFaceCenter_def (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    lpOptFaceCenter A b c l u =
      Optimization.intrinsicAnalyticCenter (optFaceMatrix A c)
        (optFaceRhs b l u (lpOptimalValue A b c l u)) := rfl

/-- For every optimal LP solution `xLP ∈ lpOptimalFace A b c l u`, `optFaceCenter A b c l u xLP`
coincides with `lpOptFaceCenter A b c l u`. -/
theorem optFaceCenter_eq_lpOptFaceCenter {A : Matrix m n ℝ} {b : m → ℝ} {c l u xLP : n → ℝ}
    (hxLP : xLP ∈ lpOptimalFace A b c l u) :
    optFaceCenter A b c l u xLP = lpOptFaceCenter A b c l u := by
  rw [optFaceCenter_def, lpOptFaceCenter_def,
    dotProduct_eq_lpOptimalValue_of_mem_lpOptimalFace hxLP]

end Centers

/-! ### Analytic efficacy, analytic DCD, and approximate analytic DCD -/

section AnalyticMeasures

variable {m n : Type*} [Finite m] [Fintype n]

/-- Analytic efficacy (`a-eff`) using `optFaceCenter A b c l u xLP`. -/
noncomputable def aEff (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (c l u xLP : n → ℝ) : ℝ :=
  eff α β (optFaceCenter A b c l u xLP)

/-- Definitional equality for `aEff`. -/
lemma aEff_def (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (c l u xLP : n → ℝ) :
    aEff α β A b c l u xLP = eff α β (optFaceCenter A b c l u xLP) := rfl

/-- Canonical analytic efficacy (`a-eff`) using `lpOptFaceCenter A b c l u`. -/
noncomputable def analyticEff (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (c l u : n → ℝ) : ℝ :=
  eff α β (lpOptFaceCenter A b c l u)

/-- Definitional equality for `analyticEff`. -/
lemma analyticEff_def (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) :
    analyticEff α β A b c l u = eff α β (lpOptFaceCenter A b c l u) := rfl

/-- Whenever `xLP ∈ lpOptimalFace A b c l u`, `aEff` and `analyticEff` coincide. -/
theorem aEff_eq_analyticEff {α : n → ℝ} {β : ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u xLP : n → ℝ} (hxLP : xLP ∈ lpOptimalFace A b c l u) :
    aEff α β A b c l u xLP = analyticEff α β A b c l u := by
  rw [aEff_def, analyticEff_def, optFaceCenter_eq_lpOptFaceCenter hxLP]

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `aEff` invariant. -/
theorem aEff_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (c l u xLP : n → ℝ) :
    aEff (k • α) (k * β) A b c l u xLP = aEff α β A b c l u xLP :=
  eff_smul hk α β (optFaceCenter A b c l u xLP)

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `analyticEff` invariant. -/
theorem analyticEff_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (c l u : n → ℝ) :
    analyticEff (k • α) (k * β) A b c l u = analyticEff α β A b c l u :=
  eff_smul hk α β (lpOptFaceCenter A b c l u)

/-- Analytic directed cutoff distance (`a-dcd`) from `xLP` toward `polyCenter A b l u`. -/
noncomputable def aDcd (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (l u xLP : n → ℝ) : ℝ :=
  dcd α β xLP (polyCenter A b l u)

/-- Definitional equality for `aDcd`. -/
lemma aDcd_def (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (l u xLP : n → ℝ) :
    aDcd α β A b l u xLP = dcd α β xLP (polyCenter A b l u) := rfl

/-- Analytic directed cutoff distance (`analyticDcd`) from `xLP` toward `polyCenter A b l u`. -/
noncomputable def analyticDcd (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (l u xLP : n → ℝ) : ℝ :=
  dcd α β xLP (polyCenter A b l u)

/-- Definitional equality for `analyticDcd`. -/
lemma analyticDcd_def (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (l u xLP : n → ℝ) :
    analyticDcd α β A b l u xLP = dcd α β xLP (polyCenter A b l u) := rfl

/-- `analyticDcd` and `aDcd` coincide definitionally. -/
lemma analyticDcd_eq_aDcd (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (l u xLP : n → ℝ) :
    analyticDcd α β A b l u xLP = aDcd α β A b l u xLP := rfl

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `aDcd` invariant. -/
theorem aDcd_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (l u xLP : n → ℝ) :
    aDcd (k • α) (k * β) A b l u xLP = aDcd α β A b l u xLP :=
  dcd_smul hk α β xLP (polyCenter A b l u)

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `analyticDcd` invariant. -/
theorem analyticDcd_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (l u xLP : n → ℝ) :
    analyticDcd (k • α) (k * β) A b l u xLP = analyticDcd α β A b l u xLP :=
  dcd_smul hk α β xLP (polyCenter A b l u)

/-- Approximate analytic directed cutoff distance (`app-a-dcd`), reusing a previous analytic
center `xPrev` whenever `xPrev ∈ lpRelaxSet A b l u`, and falling back to `polyCenter A b l u`
otherwise. -/
noncomputable def approxADcd (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (l u xPrev xLP : n → ℝ) : ℝ := by
  classical
  exact if xPrev ∈ lpRelaxSet A b l u then dcd α β xLP xPrev
    else dcd α β xLP (polyCenter A b l u)

/-- When the previous center `xPrev` remains LP-feasible, `approxADcd` reuses `xPrev`. -/
theorem approxADcd_of_mem {α : n → ℝ} {β : ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {l u xPrev xLP : n → ℝ} (hmem : xPrev ∈ lpRelaxSet A b l u) :
    approxADcd α β A b l u xPrev xLP = dcd α β xLP xPrev := by
  rw [approxADcd]; split_ifs; rfl

/-- When the previous center `xPrev` is no longer LP-feasible, `approxADcd` recomputes
`analyticDcd` using `polyCenter A b l u`. -/
theorem approxADcd_of_notMem {α : n → ℝ} {β : ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {l u xPrev xLP : n → ℝ} (hnot : xPrev ∉ lpRelaxSet A b l u) :
    approxADcd α β A b l u xPrev xLP = analyticDcd α β A b l u xLP := by
  rw [approxADcd, analyticDcd_def]; split_ifs; rfl

/-- Positive scaling `(k • α, k * β)` (`k > 0`) leaves `approxADcd` invariant. -/
theorem approxADcd_smul {k : ℝ} (hk : 0 < k) (α : n → ℝ) (β : ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (l u xPrev xLP : n → ℝ) :
    approxADcd (k • α) (k * β) A b l u xPrev xLP = approxADcd α β A b l u xPrev xLP := by
  by_cases hmem : xPrev ∈ lpRelaxSet A b l u
  · rw [approxADcd_of_mem hmem, approxADcd_of_mem hmem, dcd_smul hk]
  · rw [approxADcd_of_notMem hmem, approxADcd_of_notMem hmem, analyticDcd_smul hk]

end AnalyticMeasures

/-! ### Existence, uniqueness, relative-interior containment, and extreme-point separation -/

section ExistenceAndGeometry

variable {m n : Type*} [Finite m] [Fintype n]

private lemma isBounded_fullLP_polyhedron {m' : Type*} (A : Matrix m' n ℝ) (b : m' → ℝ)
    (l u : n → ℝ) :
    Bornology.IsBounded ((fullLPMatrix A).halfspacePolyhedron (fullLPRhs b l u)) := by
  rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet A b l u

private lemma isBounded_optFace_polyhedron {m' : Type*} (A : Matrix m' n ℝ) (b : m' → ℝ)
    (c l u : n → ℝ) :
    Bornology.IsBounded
      ((optFaceMatrix A c).halfspacePolyhedron (optFaceRhs b l u (lpOptimalValue A b c l u))) := by
  rw [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace]; exact isBounded_lpOptimalFace A b c l u

/-- Existence and uniqueness of the intrinsic analytic center of `lpRelaxSet A b l u` whenever
the LP relaxation is nonempty. -/
theorem existsUnique_isIntrinsicAnalyticCenter_lpRelax {A : Matrix m n ℝ} {b : m → ℝ}
    {l u : n → ℝ} (hne : (lpRelaxSet A b l u).Nonempty) :
    ∃! x : n → ℝ,
      Optimization.IsIntrinsicAnalyticCenter (fullLPMatrix A) (fullLPRhs b l u) x :=
  Optimization.existsUnique_isIntrinsicAnalyticCenter
    (by rwa [fullLPMatrix_halfspacePolyhedron]) (isBounded_fullLP_polyhedron A b l u)

/-- `polyCenter A b l u` satisfies `IsIntrinsicAnalyticCenter` on `lpRelaxSet A b l u`. -/
theorem isIntrinsicAnalyticCenter_polyCenter {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    (hne : (lpRelaxSet A b l u).Nonempty) :
    Optimization.IsIntrinsicAnalyticCenter (fullLPMatrix A) (fullLPRhs b l u)
      (polyCenter A b l u) :=
  Optimization.intrinsicAnalyticCenter_spec
    (by rwa [fullLPMatrix_halfspacePolyhedron]) (isBounded_fullLP_polyhedron A b l u)

/-- `polyCenter A b l u` lies in the relative interior of `lpRelaxSet A b l u`. -/
theorem polyCenter_mem_intrinsicInterior {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    (hne : (lpRelaxSet A b l u).Nonempty) :
    polyCenter A b l u ∈ intrinsicInterior ℝ (lpRelaxSet A b l u) := by
  have hc := (isIntrinsicAnalyticCenter_polyCenter hne).1
  rwa [fullLPMatrix_halfspacePolyhedron] at hc

/-- `polyCenter A b l u` belongs to `lpRelaxSet A b l u`. -/
theorem polyCenter_mem_lpRelaxSet {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    (hne : (lpRelaxSet A b l u).Nonempty) :
    polyCenter A b l u ∈ lpRelaxSet A b l u :=
  intrinsicInterior_subset (polyCenter_mem_intrinsicInterior hne)

/-- Existence and uniqueness of the intrinsic analytic center of `lpOptimalFace A b c l u`
whenever `lpRelaxSet A b l u` is nonempty. -/
theorem existsUnique_isIntrinsicAnalyticCenter_lpOptFace {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} (hne : (lpRelaxSet A b l u).Nonempty) :
    ∃! x : n → ℝ,
      Optimization.IsIntrinsicAnalyticCenter (optFaceMatrix A c)
        (optFaceRhs b l u (lpOptimalValue A b c l u)) x := by
  have hne' : ((optFaceMatrix A c).halfspacePolyhedron
      (optFaceRhs b l u (lpOptimalValue A b c l u))).Nonempty := by
    rw [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace]; exact exists_mem_lpOptimalFace hne
  exact Optimization.existsUnique_isIntrinsicAnalyticCenter hne'
    (isBounded_optFace_polyhedron A b c l u)

/-- `lpOptFaceCenter A b c l u` satisfies `IsIntrinsicAnalyticCenter` on
`lpOptimalFace A b c l u`. -/
theorem isIntrinsicAnalyticCenter_lpOptFaceCenter {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} (hne : (lpRelaxSet A b l u).Nonempty) :
    Optimization.IsIntrinsicAnalyticCenter (optFaceMatrix A c)
      (optFaceRhs b l u (lpOptimalValue A b c l u)) (lpOptFaceCenter A b c l u) := by
  have hne' : ((optFaceMatrix A c).halfspacePolyhedron
      (optFaceRhs b l u (lpOptimalValue A b c l u))).Nonempty := by
    rw [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace]; exact exists_mem_lpOptimalFace hne
  exact Optimization.intrinsicAnalyticCenter_spec hne' (isBounded_optFace_polyhedron A b c l u)

/-- `lpOptFaceCenter A b c l u` lies in the relative interior of `lpOptimalFace A b c l u`. -/
theorem lpOptFaceCenter_mem_intrinsicInterior {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} (hne : (lpRelaxSet A b l u).Nonempty) :
    lpOptFaceCenter A b c l u ∈ intrinsicInterior ℝ (lpOptimalFace A b c l u) := by
  have hc := (isIntrinsicAnalyticCenter_lpOptFaceCenter (c := c) hne).1
  rwa [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace] at hc

/-- `lpOptFaceCenter A b c l u` belongs to `lpOptimalFace A b c l u`. -/
theorem lpOptFaceCenter_mem_lpOptimalFace {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} (hne : (lpRelaxSet A b l u).Nonempty) :
    lpOptFaceCenter A b c l u ∈ lpOptimalFace A b c l u :=
  intrinsicInterior_subset (lpOptFaceCenter_mem_intrinsicInterior hne)

/-- `lpOptFaceCenter A b c l u` belongs to `lpRelaxSet A b l u`. -/
theorem lpOptFaceCenter_mem_lpRelaxSet {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u : n → ℝ} (hne : (lpRelaxSet A b l u).Nonempty) :
    lpOptFaceCenter A b c l u ∈ lpRelaxSet A b l u :=
  lpOptimalFace_subset_lpRelaxSet A b c l u (lpOptFaceCenter_mem_lpOptimalFace hne)

/-- Whenever `lpRelaxSet A b l u` contains two distinct points, `polyCenter A b l u` is not an
extreme point of `lpRelaxSet A b l u`. -/
theorem polyCenter_notMem_extremePoints {A : Matrix m n ℝ} {b : m → ℝ} {l u x₁ x₂ : n → ℝ}
    (hx₁ : x₁ ∈ lpRelaxSet A b l u) (hx₂ : x₂ ∈ lpRelaxSet A b l u) (hne : x₁ ≠ x₂) :
    polyCenter A b l u ∉ (lpRelaxSet A b l u).extremePoints ℝ := by
  have h := Optimization.intrinsicAnalyticCenter_notMem_extremePoints
    (A := fullLPMatrix A) (b := fullLPRhs b l u)
    (by rwa [fullLPMatrix_halfspacePolyhedron]) (by rwa [fullLPMatrix_halfspacePolyhedron])
    hne (isBounded_fullLP_polyhedron A b l u)
  rwa [fullLPMatrix_halfspacePolyhedron] at h

/-- Whenever `lpOptimalFace A b c l u` contains two distinct points, `lpOptFaceCenter A b c l u`
is not an extreme point of `lpOptimalFace A b c l u`. -/
theorem lpOptFaceCenter_notMem_extremePoints {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u x₁ x₂ : n → ℝ}
    (hx₁ : x₁ ∈ lpOptimalFace A b c l u) (hx₂ : x₂ ∈ lpOptimalFace A b c l u) (hne : x₁ ≠ x₂) :
    lpOptFaceCenter A b c l u ∉ (lpOptimalFace A b c l u).extremePoints ℝ := by
  have h := Optimization.intrinsicAnalyticCenter_notMem_extremePoints
    (A := optFaceMatrix A c) (b := optFaceRhs b l u (lpOptimalValue A b c l u))
    (by rwa [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace])
    (by rwa [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace])
    hne (isBounded_optFace_polyhedron A b c l u)
  rwa [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace] at h

/-- When `xLP` is the unique optimal solution on `lpOptimalFace A b c l u` (no dual degeneracy),
`lpOptFaceCenter A b c l u` equals `xLP`. -/
theorem lpOptFaceCenter_eq_of_unique {A : Matrix m n ℝ} {b : m → ℝ} {c l u xLP : n → ℝ}
    (hxLP : xLP ∈ lpOptimalFace A b c l u)
    (huniq : ∀ y ∈ lpOptimalFace A b c l u, y = xLP) :
    lpOptFaceCenter A b c l u = xLP := by
  refine Optimization.intrinsicAnalyticCenter_eq_of_subsingleton ?_
  rw [optFaceMatrix_halfspacePolyhedron_eq_lpOptimalFace]
  ext y
  exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr (huniq y hy),
    fun hy ↦ Set.mem_singleton_iff.mp hy ▸ hxLP⟩

/-- In the presence of dual degeneracy (the optimal face contains at least two distinct points),
`lpOptFaceCenter A b c l u` differs from any optimal extreme point `xLP`. -/
theorem lpOptFaceCenter_ne_of_dualDegenerate {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u x₁ x₂ xLP : n → ℝ}
    (hx₁ : x₁ ∈ lpOptimalFace A b c l u) (hx₂ : x₂ ∈ lpOptimalFace A b c l u) (hne : x₁ ≠ x₂)
    (hext : xLP ∈ (lpOptimalFace A b c l u).extremePoints ℝ) :
    lpOptFaceCenter A b c l u ≠ xLP :=
  fun heq ↦ lpOptFaceCenter_notMem_extremePoints hx₁ hx₂ hne (heq ▸ hext)

/-- When the LP relaxation has a unique optimal solution `xLP`, analytic efficacy (`aEff` and
`analyticEff`), average efficacy (`avgEff`), and minimum efficacy (`minEff`) over any nonempty
finite subset `S` of optimal solutions all reduce to classical efficacy `eff α β xLP`. -/
theorem eff_measures_eq_of_unique_optimal {α : n → ℝ} {β : ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {c l u xLP : n → ℝ}
    (hxLP : xLP ∈ lpOptimalFace A b c l u)
    (huniq : ∀ y ∈ lpOptimalFace A b c l u, y = xLP)
    {S : Finset (n → ℝ)} (hS : S.Nonempty)
    (hS_opt : ∀ y ∈ S, y ∈ lpOptimalFace A b c l u) :
    aEff α β A b c l u xLP = eff α β xLP ∧
      analyticEff α β A b c l u = eff α β xLP ∧
      avgEff α β S = eff α β xLP ∧
      minEff α β S hS = eff α β xLP := by
  have hcenter : lpOptFaceCenter A b c l u = xLP := lpOptFaceCenter_eq_of_unique hxLP huniq
  have hS_eq : S = {xLP} := by
    ext y; simp only [Finset.mem_singleton]
    refine ⟨fun hy ↦ huniq y (hS_opt y hy), ?_⟩
    rintro rfl; obtain ⟨z, hz⟩ := hS; rwa [← huniq z (hS_opt z hz)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aEff_eq_analyticEff hxLP, analyticEff_def, hcenter]
  · rw [analyticEff_def, hcenter]
  · subst hS_eq; exact avgEff_singleton α β xLP
  · subst hS_eq; exact minEff_singleton α β xLP

end ExistenceAndGeometry

/-! ### Barrier expansion, invariances, and redundant-inequality shift -/

section BarrierAndInvariance

/-- Explicit logarithmic barrier expansion on `(fullLPMatrix A, fullLPRhs b l u)`:
$-\sum_{i \in m} \log(b_i - (Ax)_i) - \sum_{j \in n} (\log(x_j - l_j) + \log(u_j - x_j))$. -/
theorem logBarrierPotential_fullLP {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x : n → ℝ) :
    Optimization.logBarrierPotential (fullLPMatrix A) (fullLPRhs b l u) x =
      -∑ i : m, Real.log (b i - (A *ᵥ x) i) -
        ∑ j : n, (Real.log (x j - l j) + Real.log (u j - x j)) := by
  rw [Optimization.logBarrierPotential_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fullLPRhs_inl, fullLPRhs_inr_inl, fullLPRhs_inr_inr, fullLPMatrix_mulVec_inl,
    fullLPMatrix_mulVec_inr_inl, fullLPMatrix_mulVec_inr_inr, sub_neg_eq_add,
    Finset.sum_add_distrib]
  have hcomm : ∀ j : n, -l j + x j = x j - l j := fun j ↦ by ring
  simp_rw [hcomm]; ring

/-- Whenever `(fullLPMatrix A, fullLPRhs b l u)` has nonempty strict interior, `polyCenter A b l u`
coincides with `Optimization.analyticCenter (fullLPMatrix A) (fullLPRhs b l u)`. -/
theorem polyCenter_eq_analyticCenter {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    (hne : (Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u)).Nonempty) :
    polyCenter A b l u = Optimization.analyticCenter (fullLPMatrix A) (fullLPRhs b l u) :=
  Optimization.intrinsicAnalyticCenter_eq_analyticCenter hne
    (by rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet A b l u)

/-- Positive row scaling of the constraints `A *ᵥ x ≤ b` by `w : m → ℝ` (`∀ i, 0 < w i`) leaves
`polyCenter` invariant on strictly feasible LP relaxations. -/
theorem polyCenter_rowScale_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} {b w : m → ℝ} {l u : n → ℝ}
    (hne : (Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u)).Nonempty)
    (hw : ∀ i, 0 < w i) :
    polyCenter (Matrix.diagonal w * A) (fun i ↦ w i * b i) l u = polyCenter A b l u := by
  classical
  let wFull : m ⊕ n ⊕ n → ℝ := Sum.elim w (fun _ ↦ 1)
  have hwFull : ∀ r : m ⊕ n ⊕ n, 0 < wFull r := by rintro (i | k | k) <;> simp [wFull, hw]
  have hMat : Matrix.diagonal wFull * fullLPMatrix A = fullLPMatrix (Matrix.diagonal w * A) := by
    ext (i | k | k) j <;> simp [wFull, Matrix.mul_apply, Matrix.diagonal]
  have hRhs : (fun r ↦ wFull r * fullLPRhs b l u r) = fullLPRhs (fun i ↦ w i * b i) l u := by
    ext (i | k | k) <;> simp [wFull]
  have hac :
      Optimization.IsAnalyticCenter (fullLPMatrix (Matrix.diagonal w * A))
        (fullLPRhs (fun i ↦ w i * b i) l u)
        (Optimization.analyticCenter (fullLPMatrix A) (fullLPRhs b l u)) := by
    rw [← hMat, ← hRhs, Optimization.isAnalyticCenter_rowScale_iff hwFull]
    exact Optimization.analyticCenter_spec hne
      (by rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet A b l u)
  rw [polyCenter_eq_analyticCenter ⟨_, hac.1⟩, polyCenter_eq_analyticCenter hne]
  exact (hac.eq_analyticCenter
    (by rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet _ _ _ _)).symm

/-- Equivariance of the analytic center of the full LP system `(fullLPMatrix A, fullLPRhs b l u)`
under an invertible affine transformation `x ↦ M *ᵥ x + d` (`M * N = 1`, `N * M = 1`). -/
theorem intrinsicAnalyticCenter_fullLP_affineMap {m n n' : Type*}
    [Finite m] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    (hne : (Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u)).Nonempty)
    {M : Matrix n' n ℝ} {N : Matrix n n' ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) (d : n' → ℝ) :
    Optimization.intrinsicAnalyticCenter
      ((fullLPMatrix A) * N) (fullLPRhs b l u + ((fullLPMatrix A) * N) *ᵥ d) =
      M *ᵥ polyCenter A b l u + d := by
  let _ := Fintype.ofFinite m
  have hbdd : Bornology.IsBounded ((fullLPMatrix A).halfspacePolyhedron (fullLPRhs b l u)) := by
    rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet A b l u
  have hac_img :
      Optimization.IsAnalyticCenter
        ((fullLPMatrix A) * N) (fullLPRhs b l u + ((fullLPMatrix A) * N) *ᵥ d)
        (M *ᵥ Optimization.analyticCenter (fullLPMatrix A) (fullLPRhs b l u) + d) :=
    (Optimization.isAnalyticCenter_affineMap_iff hMN hNM d).mpr
      (Optimization.analyticCenter_spec hne hbdd)
  have hbdd_img :
      Bornology.IsBounded
        (((fullLPMatrix A) * N).halfspacePolyhedron
          (fullLPRhs b l u + ((fullLPMatrix A) * N) *ᵥ d)) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ)).mp hbdd
    let B : ℝ := ∑ i : n', ∑ j : n, |M i j| * max R 0
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    refine (Metric.isBounded_iff_subset_closedBall (c := (0 : n' → ℝ))).mpr ⟨B + ‖d‖, fun y hy ↦ ?_⟩
    let x : n → ℝ := N *ᵥ (y - d)
    have hx_mem : x ∈ (fullLPMatrix A).halfspacePolyhedron (fullLPRhs b l u) := by
      intro r; have hyr := hy r
      have hmul : (((fullLPMatrix A) * N) *ᵥ y) r =
          (fullLPMatrix A *ᵥ x) r + (((fullLPMatrix A) * N) *ᵥ d) r := by
        conv_lhs => rw [(sub_add_cancel y d).symm]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; rfl
      rw [Pi.add_apply, hmul] at hyr; linarith
    have hx_norm : ‖x‖ ≤ max R 0 :=
      (by simpa [dist_zero_right] using hR hx_mem : ‖x‖ ≤ R).trans (le_max_left R 0)
    have hMx : ‖M *ᵥ x‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB]; intro i
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      calc |∑ j : n, M i j * x j|
          ≤ ∑ j : n, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |M i j| * |x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : n, |M i j| * max R 0 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ((norm_le_pi_norm x j).trans hx_norm) (abs_nonneg _)
        _ ≤ B := Finset.single_le_sum (f := fun i' ↦ ∑ j : n, |M i' j| * max R 0)
            (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (Finset.mem_univ i)
    rw [Metric.mem_closedBall, dist_zero_right,
      show y = M *ᵥ x + d by simp only [x, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec,
        sub_add_cancel]]
    exact (norm_add_le (M *ᵥ x) d).trans (add_le_add_left hMx ‖d‖)
  rw [polyCenter_eq_analyticCenter hne,
    Optimization.intrinsicAnalyticCenter_eq_analyticCenter ⟨_, hac_img.1⟩ hbdd_img]
  exact (hac_img.eq_analyticCenter hbdd_img).symm

/-- Equivariance of `polyCenter` under positive coordinatewise affine rescaling
`x ↦ Matrix.diagonal s *ᵥ x + d` (`∀ j, 0 < s j`), mapping box `[l, u]` to
`[fun j ↦ s j * l j + d j, fun j ↦ s j * u j + d j]`. -/
theorem polyCenter_affineMap {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u s d : n → ℝ}
    (hne : (Optimization.polyhedronStrictInterior (fullLPMatrix A) (fullLPRhs b l u)).Nonempty)
    (hs : ∀ j, 0 < s j) :
    polyCenter (A * Matrix.diagonal (fun j ↦ (s j)⁻¹))
      (b + (A * Matrix.diagonal (fun j ↦ (s j)⁻¹)) *ᵥ d)
      (fun j ↦ s j * l j + d j) (fun j ↦ s j * u j + d j) =
      Matrix.diagonal s *ᵥ polyCenter A b l u + d := by
  classical
  let _ := Fintype.ofFinite m
  let M : Matrix n n ℝ := Matrix.diagonal s
  let N : Matrix n n ℝ := Matrix.diagonal (fun j ↦ (s j)⁻¹)
  have hMN : M * N = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M, N, mul_inv_cancel₀ (hs i).ne']
    · simp [M, N, hij]
  have hNM : N * M = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M, N, inv_mul_cancel₀ (hs i).ne']
    · simp [M, N, hij]
  let wFull : m ⊕ n ⊕ n → ℝ := Sum.elim (fun _ ↦ 1) (Sum.elim s s)
  have hwFull : ∀ r : m ⊕ n ⊕ n, 0 < wFull r := by rintro (i | k | k) <;> simp [wFull, hs]
  have hMat : Matrix.diagonal wFull * ((fullLPMatrix A) * N) = fullLPMatrix (A * N) := by
    ext (i | k | k) j
    · simp [wFull, N, Matrix.mul_apply, Matrix.diagonal]
    · by_cases hkj : k = j <;>
        simp [wFull, N, Matrix.mul_apply, Matrix.diagonal, hkj, mul_inv_cancel₀ (hs _).ne']
    · by_cases hkj : k = j <;>
        simp [wFull, N, Matrix.mul_apply, Matrix.diagonal, hkj, mul_inv_cancel₀ (hs _).ne']
  have hRhs :
      (fun r ↦ wFull r * (fullLPRhs b l u + ((fullLPMatrix A) * N) *ᵥ d) r) =
        fullLPRhs (b + (A * N) *ᵥ d) (fun j ↦ s j * l j + d j) (fun j ↦ s j * u j + d j) := by
    ext (i | k | k)
    · have hmul : (((fullLPMatrix A) * N) *ᵥ d) (Sum.inl i) = ((A * N) *ᵥ d) i := by
        rw [← Matrix.mulVec_mulVec, fullLPMatrix_mulVec_inl, Matrix.mulVec_mulVec]
      simp [wFull, hmul]
    · have hmul : (((fullLPMatrix A) * N) *ᵥ d) (Sum.inr (Sum.inl k)) = (s k)⁻¹ * d k := by
        rw [← Matrix.mulVec_mulVec]; simp [N, Matrix.mulVec_diagonal]
      simp [wFull, hmul, mul_add, mul_inv_cancel_left₀ (hs k).ne']
    · have hmul : (((fullLPMatrix A) * N) *ᵥ d) (Sum.inr (Sum.inr k)) = -((s k)⁻¹ * d k) := by
        rw [← Matrix.mulVec_mulVec]; simp [N, Matrix.mulVec_diagonal]
      simp [wFull, hmul, mul_add, mul_inv_cancel_left₀ (hs k).ne']; ring
  have hac_scaled :
      Optimization.IsAnalyticCenter (fullLPMatrix (A * N))
        (fullLPRhs (b + (A * N) *ᵥ d) (fun j ↦ s j * l j + d j) (fun j ↦ s j * u j + d j))
        (M *ᵥ Optimization.analyticCenter (fullLPMatrix A) (fullLPRhs b l u) + d) := by
    rw [← hMat, ← hRhs, Optimization.isAnalyticCenter_rowScale_iff hwFull]
    exact (Optimization.isAnalyticCenter_affineMap_iff hMN hNM d).mpr
      (Optimization.analyticCenter_spec hne
        (by rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet A b l u))
  rw [polyCenter_eq_analyticCenter ⟨_, hac_scaled.1⟩, polyCenter_eq_analyticCenter hne]
  exact (hac_scaled.eq_analyticCenter
    (by rw [fullLPMatrix_halfspacePolyhedron]; exact isBounded_lpRelaxSet _ _ _ _)).symm

/-- Redundant-inequality shift on $[0, 1] \subseteq \mathbb{R}^1$: adding a redundant constraint
$x_0 \le 1$ when $0 \le x_0 \le 1$ is already enforced by variable bounds leaves `lpRelaxSet`
unchanged while shifting `polyCenter` from `1 / 2` to `1 / 3`. -/
theorem exists_lpRelax_redundant_ineq_polyCenter_shift :
    let A₁ : Matrix (Fin 0) (Fin 1) ℝ := 0; let b₁ : Fin 0 → ℝ := 0
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 1; let b₂ : Fin 1 → ℝ := fun _ ↦ 1
    let l : Fin 1 → ℝ := fun _ ↦ 0; let u : Fin 1 → ℝ := fun _ ↦ 1
    lpRelaxSet A₁ b₁ l u = lpRelaxSet A₂ b₂ l u ∧
      polyCenter A₁ b₁ l u = (fun _ ↦ 1 / 2) ∧
      polyCenter A₂ b₂ l u = (fun _ ↦ 1 / 3) ∧
      polyCenter A₁ b₁ l u ≠ polyCenter A₂ b₂ l u := by
  intro A₁ b₁ A₂ b₂ l u
  have hrel : lpRelaxSet A₁ b₁ l u = lpRelaxSet A₂ b₂ l u := by
    ext x; simp only [mem_lpRelaxSet_iff, Matrix.zero_mulVec, Pi.le_def,
      Matrix.one_mulVec, A₁, b₁, A₂, b₂, l, u]
    exact ⟨fun ⟨_, h0, h1⟩ ↦ ⟨fun i ↦ by obtain rfl := Fin.eq_zero i; exact h1 0, h0, h1⟩,
      fun ⟨_, h0, h1⟩ ↦ ⟨fun i ↦ Fin.elim0 i, h0, h1⟩⟩
  have h1 : Optimization.IsAnalyticCenter (fullLPMatrix A₁) (fullLPRhs b₁ l u) (fun _ ↦ 1 / 2) := by
    rw [Optimization.isAnalyticCenter_iff_grad_eq_zero, mem_polyhedronStrictInterior_fullLP_iff]
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩, ?_⟩
    · obtain rfl := Fin.eq_zero j; simp only [l, u]; norm_num
    · ext j; obtain rfl := Fin.eq_zero j
      simp [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, l, u]; norm_num
  have h2 : Optimization.IsAnalyticCenter (fullLPMatrix A₂) (fullLPRhs b₂ l u) (fun _ ↦ 1 / 3) := by
    rw [Optimization.isAnalyticCenter_iff_grad_eq_zero, mem_polyhedronStrictInterior_fullLP_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · obtain rfl := Fin.eq_zero i; simp only [A₂, b₂, Matrix.one_mulVec]; norm_num
    · obtain rfl := Fin.eq_zero j; simp only [l, u]; norm_num
    · ext j; obtain rfl := Fin.eq_zero j
      simp [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, A₂, b₂, l, u]; norm_num
  have hc₁ : polyCenter A₁ b₁ l u = (fun _ ↦ 1 / 2) := by
    rw [polyCenter_eq_analyticCenter ⟨_, h1.1⟩]
    exact (h1.eq_analyticCenter
      (fullLPMatrix_halfspacePolyhedron A₁ b₁ l u ▸ isBounded_lpRelaxSet A₁ b₁ l u)).symm
  have hc₂ : polyCenter A₂ b₂ l u = (fun _ ↦ 1 / 3) := by
    rw [polyCenter_eq_analyticCenter ⟨_, h2.1⟩]
    exact (h2.eq_analyticCenter
      (fullLPMatrix_halfspacePolyhedron A₂ b₂ l u ▸ isBounded_lpRelaxSet A₂ b₂ l u)).symm
  refine ⟨hrel, hc₁, hc₂, ?_⟩
  rw [hc₁, hc₂]; intro heq; have h0 := congrFun heq 0; norm_num at h0

end BarrierAndInvariance

/-! ### Strict interior behavior and dominance consistency of analytic cut measures -/

section StrictInteriorAndDominance

/-- Because `(optFaceMatrix A c, optFaceRhs b l u vOpt)` pairs `c ⬝ᵥ x ≤ vOpt` with
`-(c ⬝ᵥ x) ≤ -vOpt`, its strict half-space interior is always empty. -/
theorem polyhedronStrictInterior_optFace_eq_empty {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) (vOpt : ℝ) :
    Optimization.polyhedronStrictInterior (optFaceMatrix A c) (optFaceRhs b l u vOpt) = ∅ := by
  ext x
  simp only [Optimization.mem_polyhedronStrictInterior_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := h (Sum.inr (Sum.inl ()))
  have h2 := h (Sum.inr (Sum.inr ()))
  simp only [optFaceMatrix_mulVec_inr_inl, optFaceRhs_inr_inl,
    optFaceMatrix_mulVec_inr_inr, optFaceRhs_inr_inr] at h1 h2
  linarith

/-- Perturbing the right-hand sides and variable bounds of `lpRelaxSet A b l u` by `ε > 0`
places every feasible point `x ∈ lpRelaxSet A b l u` inside the strict half-space interior of the
relaxed LP system. -/
theorem exists_strictInterior_slack_relaxation {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x : n → ℝ}
    (hx : x ∈ lpRelaxSet A b l u) {ε : ℝ} (hε : 0 < ε) :
    x ∈ Optimization.polyhedronStrictInterior (fullLPMatrix A)
      (fullLPRhs (fun i ↦ b i + ε) (fun j ↦ l j - ε) (fun j ↦ u j + ε)) := by
  obtain ⟨hAx, hl, hu⟩ := mem_lpRelaxSet_iff.mp hx
  rw [mem_polyhedronStrictInterior_fullLP_iff]
  exact ⟨fun i ↦ by linarith [hAx i], fun j ↦ ⟨by linarith [hl j], by linarith [hu j]⟩⟩

/-- Canonical analytic efficacy `analyticEff` is dominance-consistent with respect to `C` on `P`
whenever every cut in `C` has nonzero normal and the orthogonal projection of
`lpOptFaceCenter A b c l u` onto any lower-scoring cut is cut off by it and lies in `P`. -/
theorem dominanceConsistent_analyticEff {m n : Type*} [Finite m] [Fintype n]
    (P : Set (n → ℝ)) (A : Matrix m n ℝ) (b : m → ℝ) (c l u x : n → ℝ)
    (C : Set ((n → ℝ) × ℝ))
    (hα : ∀ cut ∈ C, cut.1 ≠ 0)
    (hproj : ∀ cA ∈ C, ∀ cB ∈ C,
      analyticEff cB.1 cB.2 A b c l u < analyticEff cA.1 cA.2 A b c l u →
        CutsOff cB.1 cB.2 (lpOptFaceCenter A b c l u) ∧
          orthProj cB.1 cB.2 (lpOptFaceCenter A b c l u) ∈ P) :
    IsDominanceConsistent P (fun cut _ ↦ analyticEff cut.1 cut.2 A b c l u) x C :=
  fun cA hcA cB hcB hlt ↦
    dominanceConsistent_eff P (lpOptFaceCenter A b c l u) C hα hproj cA hcA cB hcB hlt

/-- Analytic efficacy `aEff` at `optFaceCenter A b c l u xLP` is dominance-consistent with respect
to `C` on `P` whenever every cut in `C` has nonzero normal and the orthogonal projection of
`optFaceCenter A b c l u xLP` onto any lower-scoring cut is cut off by it and lies in `P`. -/
theorem dominanceConsistent_aEff {m n : Type*} [Finite m] [Fintype n]
    (P : Set (n → ℝ)) (A : Matrix m n ℝ) (b : m → ℝ) (c l u xLP x : n → ℝ)
    (C : Set ((n → ℝ) × ℝ))
    (hα : ∀ cut ∈ C, cut.1 ≠ 0)
    (hproj : ∀ cA ∈ C, ∀ cB ∈ C,
      aEff cB.1 cB.2 A b c l u xLP < aEff cA.1 cA.2 A b c l u xLP →
        CutsOff cB.1 cB.2 (optFaceCenter A b c l u xLP) ∧
          orthProj cB.1 cB.2 (optFaceCenter A b c l u xLP) ∈ P) :
    IsDominanceConsistent P (fun cut _ ↦ aEff cut.1 cut.2 A b c l u xLP) x C :=
  fun cA hcA cB hcB hlt ↦
    dominanceConsistent_eff P (optFaceCenter A b c l u xLP) C hα hproj cA hcA cB hcB hlt

/-- Analytic directed cutoff distance `analyticDcd` is dominance-consistent on
`lpRelaxSet A b l u` at any LP-feasible point `x` whenever every cut in `C` cuts off `x` and is
satisfied by `polyCenter A b l u`. -/
theorem dominanceConsistent_analyticDcd {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → ℝ}
    (hne : (lpRelaxSet A b l u).Nonempty) {x : n → ℝ} (hx : x ∈ lpRelaxSet A b l u)
    (C : Set ((n → ℝ) × ℝ))
    (hC : ∀ cut ∈ C, CutsOff cut.1 cut.2 x ∧ cut.1 ⬝ᵥ polyCenter A b l u ≤ cut.2) :
    IsDominanceConsistent (lpRelaxSet A b l u)
      (fun cut z ↦ analyticDcd cut.1 cut.2 A b l u z) x C :=
  dominanceConsistent_directed (convex_lpRelaxSet A b l u) hx
    (polyCenter_mem_lpRelaxSet hne) C hC

/-- When the previous center `xPrev` remains LP-feasible, approximate analytic directed cutoff
distance `approxADcd` is dominance-consistent on `lpRelaxSet A b l u` at `x` whenever every cut
in `C` cuts off `x` and is satisfied by `xPrev`. -/
theorem dominanceConsistent_approxADcd_of_mem {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u xPrev x : n → ℝ}
    (hxPrev : xPrev ∈ lpRelaxSet A b l u) (hx : x ∈ lpRelaxSet A b l u)
    (C : Set ((n → ℝ) × ℝ))
    (hC : ∀ cut ∈ C, CutsOff cut.1 cut.2 x ∧ cut.1 ⬝ᵥ xPrev ≤ cut.2) :
    IsDominanceConsistent (lpRelaxSet A b l u)
      (fun cut z ↦ approxADcd cut.1 cut.2 A b l u xPrev z) x C := by
  intro cA hcA cB hcB hlt
  dsimp only at hlt
  rw [approxADcd_of_mem hxPrev, approxADcd_of_mem hxPrev] at hlt
  exact dominanceConsistent_directed (convex_lpRelaxSet A b l u) hx hxPrev C hC cA hcA cB hcB hlt

/-- When the previous center `xPrev` is no longer LP-feasible, approximate analytic directed
cutoff distance `approxADcd` is dominance-consistent on `lpRelaxSet A b l u` at `x` whenever
every cut in `C` cuts off `x` and is satisfied by `polyCenter A b l u`. -/
theorem dominanceConsistent_approxADcd_of_notMem {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u xPrev x : n → ℝ}
    (hxPrev : xPrev ∉ lpRelaxSet A b l u) (hx : x ∈ lpRelaxSet A b l u)
    (C : Set ((n → ℝ) × ℝ))
    (hC : ∀ cut ∈ C, CutsOff cut.1 cut.2 x ∧ cut.1 ⬝ᵥ polyCenter A b l u ≤ cut.2) :
    IsDominanceConsistent (lpRelaxSet A b l u)
      (fun cut z ↦ approxADcd cut.1 cut.2 A b l u xPrev z) x C := by
  intro cA hcA cB hcB hlt
  dsimp only at hlt
  rw [approxADcd_of_notMem hxPrev, approxADcd_of_notMem hxPrev] at hlt
  exact dominanceConsistent_analyticDcd ⟨x, hx⟩ hx C hC cA hcA cB hcB hlt

end StrictInteriorAndDominance

end Papers.arxiv_2212_07231
