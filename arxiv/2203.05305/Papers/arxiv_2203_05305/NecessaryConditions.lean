module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, "How to decide whether
   two convex octahedra are affinely equivalent using their natural developments only",
   arXiv:2203.05305, https://arxiv.org/abs/2203.05305. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import Papers.arxiv_2203_05305.CayleyMenger
public import Papers.arxiv_2203_05305.Octahedron

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Necessary Conditions for Affine Equivalence of Convex Octahedra

This module formalizes the semimetric induced by a natural development and the five groups of
necessary conditions for affine equivalence of two convex octahedra in `ℝ³` from Sections 3–4
(`alex_hs80.tex:205-507`) of Victor Alexandrov's paper *How to decide whether two convex octahedra
are affinely equivalent using their natural developments only* (`arXiv:2203.05305v1`), verified
under standard Lean axioms.

## Main declarations

* `devDist`, `isSemimetric_devDist`, `devDist_naturalDevelopment_eq_dist`,
  `devDist_eq_dist_of_isNaturalDevelopmentOf`: the semimetric on `Fin 6` induced by a natural
  development and three positive diagonal lengths `(δ₀₅, δ₁₄, δ₂₃)`.
* `GroupOneConditions`, `groupOne_eq6_of_naturalDevelopment`,
  `groupOneConditions_of_isOctahedron`: Group 1 Cayley--Menger conditions (Eqs. (6)–(10)).
* `cayleyMengerDetZeroPair`, `cayleyMengerDetZeroPair_add_eq`, `GroupTwoConditions`,
  `groupTwoConditions_iff_forall_ordered`, `groupTwoConditions_of_isConvexOctahedron`,
  `printedEq12_regularOctahedron_counterexample`: exact Schur-complement halfspace identity,
  Group 2 convexity conditions (24 repaired inequalities), and counterexample to printed Eq. (12).
* `GroupThreeConditions`, `GroupFourConditions`, `GroupFiveConditions`,
  `groupFiveConditions_iff_forall_face`, `NecessaryConditions`,
  `necessaryConditions_of_affinelyEquivalent`,
  `necessaryConditions_of_affinelyEquivalent_devs`: Groups 3–5 and necessity of all five groups
  for affinely equivalent convex octahedra.

## Source correspondence

* `alex_hs80.tex:496-507`: `devDist`, `isSemimetric_devDist`.
* `alex_hs80.tex:205-296` (Eqs. (6)–(10)): `groupOne_eq6_of_naturalDevelopment`,
  `GroupOneConditions`.
* `alex_hs80.tex:298-406` (repaired Matrix (11) and Eq. (12)): `cayleyMengerDetZeroPair`,
  `cayleyMengerDetZeroPair_add_eq`, `GroupTwoConditions`,
  `printedEq12_regularOctahedron_counterexample`.
* `alex_hs80.tex:408-460` and `alex_hs80.tex:475-491`: `GroupThreeConditions`,
  `GroupFourConditions`, `GroupFiveConditions`, `NecessaryConditions`,
  `necessaryConditions_of_affinelyEquivalent`.

## Formalization Notes

* Matrix (11) and inequality (12) (`alex_hs80.tex:315-376`) substitute `t` at `(2, 3)` instead of
  `(3, 4)` as specified at line 311; `printedEq12_regularOctahedron_counterexample` gives
  `0 > 64` on `regularOctahedron`, and `GroupTwoConditions` formalizes the repaired `(3, 4)` form.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2203_05305

/-! ### 1. Semimetric induced by a natural development -/

/-- Semimetric on `Fin 6` induced by a natural development `R` and candidate diagonal lengths
`δ₀₅`, `δ₁₄`, `δ₂₃`. -/
noncomputable def devDist (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) (i j : Fin 6) : ℝ :=
  if i = j then 0
  else if isOctEdge i j then R.edgeLength i j
  else if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) then δ₀₅
  else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then δ₁₄
  else δ₂₃

/-- Equational unfolding of `devDist`. -/
theorem devDist_def (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) (i j : Fin 6) :
    devDist R δ₀₅ δ₁₄ δ₂₃ i j =
      if i = j then 0
      else if isOctEdge i j then R.edgeLength i j
      else if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) then δ₀₅
      else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then δ₁₄
      else δ₂₃ := by rfl

/-- `devDist` vanishes on identical vertices. -/
@[simp]
theorem devDist_self (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) (i : Fin 6) :
    devDist R δ₀₅ δ₁₄ δ₂₃ i i = 0 := by
  simp [devDist_def R]

/-- `devDist` is symmetric in its vertex arguments. -/
theorem devDist_comm (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) (i j : Fin 6) :
    devDist R δ₀₅ δ₁₄ δ₂₃ i j = devDist R δ₀₅ δ₁₄ δ₂₃ j i := by
  simp only [devDist_def, eq_comm (a := i) (b := j), isOctEdge_comm i j, R.edgeLength_symm i j]
  by_cases hij : j = i
  · simp [hij]
  · by_cases he : isOctEdge j i
    · simp [hij, he]
    · simp only [hij, ↓reduceIte, he]
      have h05 : ((i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0)) ↔
          ((j = 0 ∧ i = 5) ∨ (j = 5 ∧ i = 0)) := by tauto
      have h14 : ((i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)) ↔
          ((j = 1 ∧ i = 4) ∨ (j = 4 ∧ i = 1)) := by tauto
      simp only [h05, h14]

/-- On any combinatorial edge, `devDist` evaluates to `R.edgeLength`. -/
@[simp]
theorem devDist_edge (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) {i j : Fin 6}
    (h : isOctEdge i j) : devDist R δ₀₅ δ₁₄ δ₂₃ i j = R.edgeLength i j := by
  have hne : i ≠ j := ((isOctEdge_iff i j).mp h).1
  simp [devDist_def R, hne, h]

/-- `devDist` evaluates to `δ₀₅` on `(0, 5)`. -/
@[simp]
theorem devDist_diag05 (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    devDist R δ₀₅ δ₁₄ δ₂₃ 0 5 = δ₀₅ := by
  have hne : (0 : Fin 6) ≠ 5 := by decide
  have hne_edge : ¬isOctEdge 0 5 := by decide
  simp [devDist_def R, hne, hne_edge]

/-- `devDist` evaluates to `δ₀₅` on `(5, 0)`. -/
@[simp]
theorem devDist_diag50 (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    devDist R δ₀₅ δ₁₄ δ₂₃ 5 0 = δ₀₅ := by
  rw [devDist_comm R, devDist_diag05 R]

/-- `devDist` evaluates to `δ₁₄` on `(1, 4)`. -/
@[simp]
theorem devDist_diag14 (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    devDist R δ₀₅ δ₁₄ δ₂₃ 1 4 = δ₁₄ := by
  have hne : (1 : Fin 6) ≠ 4 := by decide
  have hne_edge : ¬isOctEdge 1 4 := by decide
  simp [devDist_def R, hne, hne_edge]

/-- `devDist` evaluates to `δ₁₄` on `(4, 1)`. -/
@[simp]
theorem devDist_diag41 (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    devDist R δ₀₅ δ₁₄ δ₂₃ 4 1 = δ₁₄ := by
  rw [devDist_comm R, devDist_diag14 R]

/-- `devDist` evaluates to `δ₂₃` on `(2, 3)`. -/
@[simp]
theorem devDist_diag23 (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    devDist R δ₀₅ δ₁₄ δ₂₃ 2 3 = δ₂₃ := by
  have hne : (2 : Fin 6) ≠ 3 := by decide
  have hne_edge : ¬isOctEdge 2 3 := by decide
  simp [devDist_def R, hne, hne_edge]

/-- `devDist` evaluates to `δ₂₃` on `(3, 2)`. -/
@[simp]
theorem devDist_diag32 (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    devDist R δ₀₅ δ₁₄ δ₂₃ 3 2 = δ₂₃ := by
  rw [devDist_comm R, devDist_diag23 R]

private lemma devDist_pos_of_ne (R : NaturalDevelopment) {δ₀₅ δ₁₄ δ₂₃ : ℝ}
    (h05 : 0 < δ₀₅) (h14 : 0 < δ₁₄) (h23 : 0 < δ₂₃) {i j : Fin 6} (hij : i ≠ j) :
    0 < devDist R δ₀₅ δ₁₄ δ₂₃ i j := by
  rw [devDist_def]
  split_ifs with heq hedge
  · exact absurd heq hij
  · exact R.edgeLength_pos hedge
  · exact h05
  · exact h14
  · exact h23

/-- Whenever the three candidate diagonal lengths are strictly positive, `devDist` defines a
semimetric on `Fin 6`. -/
theorem isSemimetric_devDist (R : NaturalDevelopment) {δ₀₅ δ₁₄ δ₂₃ : ℝ}
    (h05 : 0 < δ₀₅) (h14 : 0 < δ₁₄) (h23 : 0 < δ₂₃) :
    Metric.IsSemimetric (devDist R δ₀₅ δ₁₄ δ₂₃) := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, devDist_comm R δ₀₅ δ₁₄ δ₂₃⟩
  · by_cases hij : i = j
    · simp [hij]
    · exact (devDist_pos_of_ne R h05 h14 h23 hij).le
  · refine ⟨fun h0 ↦ ?_, fun hij ↦ by simp [hij]⟩
    by_contra hij
    exact (devDist_pos_of_ne R h05 h14 h23 hij).ne' h0

/-- For any natural development `R` of a geometric octahedron `x`, substituting the actual
diagonal distances of `x` into `devDist` recovers the Euclidean metric `dist (x i) (x j)`. -/
theorem devDist_eq_dist_of_isNaturalDevelopmentOf {R : NaturalDevelopment} {x : Fin 6 → Vec3}
    (hR : IsNaturalDevelopmentOf R x) (i j : Fin 6) :
    devDist R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) i j =
      dist (x i) (x j) := by
  by_cases hij : i = j
  · simp [hij]
  · by_cases hedge : isOctEdge i j
    · rw [devDist_edge _ _ _ _ hedge, hR.edgeLength_eq hedge]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact absurd (by decide : isOctEdge _ _) hedge
        | simp [dist_comm]

/-- For the canonical development `naturalDevelopmentOf x hx`, substituting the diagonal
distances of `x` into `devDist` recovers `dist (x i) (x j)`. -/
theorem devDist_naturalDevelopment_eq_dist (x : Fin 6 → Vec3) (hx : IsOctahedron x)
    (i j : Fin 6) :
    devDist (naturalDevelopmentOf x hx) (dist (x 0) (x 5)) (dist (x 1) (x 4))
        (dist (x 2) (x 3)) i j =
      dist (x i) (x j) :=
  devDist_eq_dist_of_isNaturalDevelopmentOf (naturalDevelopmentOf_isNaturalDevelopmentOf x hx) i j

/-! ### 2. Group 1 necessary conditions -/

/-- The first group of necessary Cayley--Menger conditions on the semimetric induced by a natural
development `R` and candidate diagonal lengths `δ₀₅, δ₁₄, δ₂₃`: strict positivity of the base
tetrahedron determinant `cm(0, 1, 2, 3)` and vanishing of `cm(0, 1, 2, 3, 4)`,
`cm(0, 1, 2, 3, 5)`, and `cm(0, 1, 2, 3, 4, 5)`. -/
def GroupOneConditions (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) : Prop :=
  0 < cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3] ∧
  cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 4] = 0 ∧
  cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 5] = 0 ∧
  cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 4, 5] = 0

/-- Equational unfolding of `GroupOneConditions`. -/
theorem groupOneConditions_def (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    GroupOneConditions R δ₀₅ δ₁₄ δ₂₃ =
      (0 < cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3] ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 4] = 0 ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 5] = 0 ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 4, 5] = 0) := by rfl

/-- Logical characterization of `GroupOneConditions`. -/
theorem groupOneConditions_iff {R : NaturalDevelopment} {δ₀₅ δ₁₄ δ₂₃ : ℝ} :
    GroupOneConditions R δ₀₅ δ₁₄ δ₂₃ ↔
      0 < cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3] ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 4] = 0 ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 5] = 0 ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2, 3, 4, 5] = 0 := by rfl

/-- Lower-dimensional Menger sign conditions `0 < R.edgeLength 0 1 ^ 2` and
`cm(0, 1, 2) < 0` hold automatically for every natural development `R` and any choice of
diagonal lengths `δ₀₅, δ₁₄, δ₂₃`. -/
theorem groupOne_eq6_of_naturalDevelopment (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    0 < R.edgeLength 0 1 ^ 2 ∧
      cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2] < 0 := by
  refine ⟨sq_pos_of_pos (R.edgeLength_pos (by decide)), ?_⟩
  have hf : isOctFace 0 1 2 := by decide
  let tri := R.faceTriangle 0 1 2 hf
  let ρ₀ : Fin 3 → Fin 3 → ℝ := fun a b ↦
    devDist R δ₀₅ δ₁₄ δ₂₃ (![0, 1, 2] a) (![0, 1, 2] b)
  have hdist : ∀ a b : Fin 3, dist (tri a) (tri b) = ρ₀ a b := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact dist_self _ |>.trans (devDist_self _ _ _ _ _).symm
    · change dist (tri 0) (tri 1) = devDist R δ₀₅ δ₁₄ δ₂₃ 0 1
      rw [devDist_edge _ _ _ _ (by decide), R.edgeLength_eq_dist_01 hf]
    · change dist (tri 0) (tri 2) = devDist R δ₀₅ δ₁₄ δ₂₃ 0 2
      rw [devDist_edge _ _ _ _ (by decide), R.edgeLength_eq_dist_02 hf]
    · change dist (tri 1) (tri 0) = devDist R δ₀₅ δ₁₄ δ₂₃ 1 0
      rw [devDist_edge _ _ _ _ (by decide), R.edgeLength_symm, R.edgeLength_eq_dist_01 hf,
        dist_comm]
    · exact dist_self _ |>.trans (devDist_self _ _ _ _ _).symm
    · change dist (tri 1) (tri 2) = devDist R δ₀₅ δ₁₄ δ₂₃ 1 2
      rw [devDist_edge _ _ _ _ (by decide), R.edgeLength_eq_dist_12 hf]
    · change dist (tri 2) (tri 0) = devDist R δ₀₅ δ₁₄ δ₂₃ 2 0
      rw [devDist_edge _ _ _ _ (by decide), R.edgeLength_symm, R.edgeLength_eq_dist_02 hf,
        dist_comm]
    · change dist (tri 2) (tri 1) = devDist R δ₀₅ δ₁₄ δ₂₃ 2 1
      rw [devDist_edge _ _ _ _ (by decide), R.edgeLength_symm, R.edgeLength_eq_dist_12 hf,
        dist_comm]
    · exact dist_self _ |>.trans (devDist_self _ _ _ _ _).symm
  have hcm_eq : cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1, 2] = cayleyMengerDet ρ₀ id := by
    simp only [cayleyMengerDet_def]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [ρ₀]
  rw [hcm_eq, cayleyMengerDet_comp_of_isometry hdist id]
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨tri, R.nondegenerate 0 1 2 hf⟩
  have hcomp : tri ∘ id = s.points := rfl
  rw [hcomp, cayleyMengerDet_simplex_eq, Affine.Simplex.cayleyMengerDet_two]
  have hv : 0 < s.volume ^ 2 := sq_pos_of_pos s.volume_pos
  linarith

private lemma cayleyMengerDet_vec3_eq_zero_of_four_le {k : ℕ} (hk : 4 ≤ k)
    (y : Fin (k + 1) → Vec3) : cayleyMengerDet dist y = 0 := by
  rw [cayleyMengerDet_eq_gramDet]
  have hnot_li : ¬LinearIndependent ℝ (fun i : Fin k ↦ y i.succ - y 0) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
    omega
  have hgram0 : (gramMatrix y).det = 0 := by
    by_contra hne
    rw [gramMatrix_def] at hne
    exact hnot_li (Matrix.linearIndependent_of_det_gram_ne_zero hne)
  simp [hgram0]

/-- Every natural development `R` of a geometric octahedron `x` satisfies `GroupOneConditions`
with the actual diagonal lengths of `x`. -/
theorem groupOneConditions_of_isOctahedron {x : Fin 6 → Vec3} {R : NaturalDevelopment}
    (hx : IsOctahedron x) (hR : IsNaturalDevelopmentOf R x) :
    GroupOneConditions R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) := by
  rw [groupOneConditions_iff]
  have hdist : ∀ a b : Fin 6,
      devDist R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) a b =
        dist (x a) (x b) :=
    devDist_eq_dist_of_isNaturalDevelopmentOf hR
  have hdist' : ∀ a b : Fin 6, dist (x a) (x b) =
      devDist R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) a b := fun a b ↦
    (hdist a b).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cayleyMengerDet_comp_of_isometry hdist' ![0, 1, 2, 3]]
    have hdet3 : det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 :=
      hx.adj_det3_ne_zero (by decide : isOctFace 0 1 2)
    have hcomp : x ∘ (![0, 1, 2, 3] : Fin 4 → Fin 6) = ![x 0, x 1, x 2, x 3] := by
      ext m; fin_cases m <;> rfl
    have haff : AffineIndependent ℝ (x ∘ (![0, 1, 2, 3] : Fin 4 → Fin 6)) := by
      rw [hcomp, ← det3_ne_zero_iff_affineIndependent]
      exact hdet3
    let T : Affine.Simplex ℝ Vec3 3 := ⟨x ∘ ![0, 1, 2, 3], haff⟩
    rw [cayleyMengerDet_simplex_eq T, Affine.Simplex.cayleyMengerDet_three]
    positivity [T.volume_pos]
  · rw [cayleyMengerDet_comp_of_isometry hdist' ![0, 1, 2, 3, 4]]
    exact cayleyMengerDet_vec3_eq_zero_of_four_le (k := 4) le_rfl _
  · rw [cayleyMengerDet_comp_of_isometry hdist' ![0, 1, 2, 3, 5]]
    exact cayleyMengerDet_vec3_eq_zero_of_four_le (k := 4) le_rfl _
  · rw [cayleyMengerDet_comp_of_isometry hdist' ![0, 1, 2, 3, 4, 5]]
    exact cayleyMengerDet_vec3_eq_zero_of_four_le (k := 5) (by decide) _

/-! ### 3. Zero-pair Cayley--Menger determinant, Schur identity, and Group 2 -/

/-- Determinant of the `6 × 6` Cayley--Menger matrix of five points `x : Fin 5 → M` with the
squared distance entry between `x 3` and `x 4` replaced by `0`. -/
def cayleyMengerDetZeroPair {M : Type*} (ρ : M → M → ℝ) (x : Fin 5 → M) : ℝ :=
  (borderedMatrix (Matrix.of fun i j : Fin 5 ↦
    if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 0 else (ρ (x i) (x j)) ^ 2)).det

/-- Equational unfolding of `cayleyMengerDetZeroPair`. -/
theorem cayleyMengerDetZeroPair_def {M : Type*} (ρ : M → M → ℝ) (x : Fin 5 → M) :
    cayleyMengerDetZeroPair ρ x =
      (borderedMatrix (Matrix.of fun i j : Fin 5 ↦
        if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 0 else (ρ (x i) (x j)) ^ 2)).det := by rfl

/-- Distance-preserving maps preserve `cayleyMengerDetZeroPair`. -/
theorem cayleyMengerDetZeroPair_comp_of_isometry {M E : Type*} [Dist E] {ρ : M → M → ℝ}
    {f : M → E} (hf : ∀ x y : M, dist (f x) (f y) = ρ x y) (x : Fin 5 → M) :
    cayleyMengerDetZeroPair ρ x = cayleyMengerDetZeroPair dist (f ∘ x) := by
  simp only [cayleyMengerDetZeroPair_def]
  congr 2
  ext i j
  simp only [Matrix.of_apply, Function.comp_apply]
  split_ifs with h
  · rfl
  · rw [hf]

/-- Swapping points `(1, 2)` simultaneously with `(3, 4)` preserves `cayleyMengerDetZeroPair`. -/
theorem cayleyMengerDetZeroPair_swap {M : Type*} (ρ : M → M → ℝ) (p₀ p₁ p₂ p₃ p₄ : M) :
    cayleyMengerDetZeroPair ρ ![p₀, p₂, p₁, p₄, p₃] =
      cayleyMengerDetZeroPair ρ ![p₀, p₁, p₂, p₃, p₄] := by
  let e₅ : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 2, 1, 4, 3]
      invFun := ![0, 2, 1, 4, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let e₆ : Fin 6 ≃ Fin 6 :=
    ⟨Fin.cons 0 (fun i ↦ (e₅ i).succ), Fin.cons 0 (fun i ↦ (e₅.symm i).succ),
      fun i ↦ Fin.cases rfl (fun i' ↦ by simp) i,
      fun i ↦ Fin.cases rfl (fun i' ↦ by simp) i⟩
  let D₁ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
    if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 0 else
      (ρ (![p₀, p₂, p₁, p₄, p₃] i) (![p₀, p₂, p₁, p₄, p₃] j)) ^ 2
  let D₂ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
    if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 0 else
      (ρ (![p₀, p₁, p₂, p₃, p₄] i) (![p₀, p₁, p₂, p₃, p₄] j)) ^ 2
  have hsub : borderedMatrix D₁ = (borderedMatrix D₂).submatrix e₆ e₆ := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [e₆]
    · simp [e₆]
    · simp [e₆]
    · have he6 (k : Fin 5) : e₆ k.succ = (e₅ k).succ := rfl
      simp only [borderedMatrix_succ_succ, Matrix.submatrix_apply, he6]
      fin_cases i' <;> fin_cases j' <;> simp [D₁, D₂, e₅]
  rw [cayleyMengerDetZeroPair_def, cayleyMengerDetZeroPair_def]
  change (borderedMatrix D₁).det = (borderedMatrix D₂).det
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma inner_cross_eq_det3 (u v w : Vec3) :
    ⟪w, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)⟫ = det3 u v w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross_apply, det3_def]
  ring

private lemma norm_sq_cross_eq_gram_det (u v : Vec3) :
    ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ^ 2 =
      (Matrix.gram ℝ ![u, v]).det := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three, Matrix.det_fin_two]
  simp [cross_apply, Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_three,
    EuclideanSpace.norm_sq_eq]
  ring

private lemma inner_sub_eq_of_dist (p a b : Vec3) :
    (dist a p ^ 2 + dist p b ^ 2 - dist a b ^ 2) / 2 = ⟪a - p, b - p⟫ := by
  simp only [dist_eq_norm]
  rw [show p - b = -(b - p) by simp, norm_neg,
    show a - b = (a - p) - (b - p) by simp, norm_sub_sq_real (a - p) (b - p)]
  ring

/-- Exact algebraic Schur-complement identity relating `cayleyMengerDetZeroPair` to the product
of the signed tetrahedral volumes of `(p₀, p₁, p₂, p₃)` and `(p₀, p₁, p₂, p₄)`. -/
theorem cayleyMengerDetZeroPair_add_eq (p₀ p₁ p₂ p₃ p₄ : Vec3) :
    cayleyMengerDetZeroPair dist ![p₀, p₁, p₂, p₃, p₄] +
      dist p₃ p₄ ^ 4 * cayleyMengerDet dist ![p₀, p₁, p₂] =
        16 * dist p₃ p₄ ^ 2 *
          det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) *
          det3 (p₁ - p₀) (p₂ - p₀) (p₄ - p₀) := by
  set u₁ := p₁ - p₀
  set u₂ := p₂ - p₀
  set u₃ := p₃ - p₀
  set u₄ := p₄ - p₀
  set pts : Fin 5 → Vec3 := ![p₀, p₁, p₂, p₃, p₄]
  let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
    if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 0 else dist (pts i) (pts j) ^ 2
  have hD0 : D 0 0 = 0 := by simp [D]
  have hcm0 : cayleyMengerDetZeroPair dist pts = -16 * (reducedMatrix D).det := by
    rw [cayleyMengerDetZeroPair_def]
    change (borderedMatrix D).det = -16 * (reducedMatrix D).det
    rw [borderedMatrix_det_eq_reducedMatrix_det D hD0]
    norm_num
  set n : Vec3 := WithLp.toLp 2 (WithLp.ofLp u₁ ⨯₃ WithLp.ofLp u₂)
  by_cases hn0 : n = 0
  · have hcross0 : WithLp.ofLp u₁ ⨯₃ WithLp.ofLp u₂ = 0 := by
      simpa [n] using congrArg WithLp.ofLp hn0
    have hnot_li : ¬LinearIndependent ℝ ![WithLp.ofLp u₁, WithLp.ofLp u₂] :=
      (crossProduct_ne_zero_iff_linearIndependent).not.mp (not_not.mpr hcross0)
    rw [Fintype.linearIndependent_iff, not_forall] at hnot_li
    obtain ⟨c, hc⟩ := hnot_li
    obtain ⟨hc_sum, hc_ne⟩ := not_imp.mp hc
    have hcomb : c 0 • u₁ + c 1 • u₂ = 0 := by
      ext k
      have hk := congrFun hc_sum k
      simpa [Fin.sum_univ_two] using hk
    have hc_nz : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hc_ne fun i ↦ by fin_cases i <;> tauto
    have hred_det0 : (reducedMatrix D).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      let v : Fin 4 → ℝ := ![c 0, c 1, 0, 0]
      have hv0 : v 0 = c 0 := rfl
      have hv1 : v 1 = c 1 := rfl
      have hv2 : v 2 = 0 := rfl
      have hv3 : v 3 = 0 := rfl
      refine ⟨v, ?_, ?_⟩
      · intro hv
        rcases hc_nz with h0 | h1
        · exact h0 (congrFun hv 0)
        · exact h1 (congrFun hv 1)
      · ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, mul_zero,
          add_zero, Pi.zero_apply]
        have hi0 : reducedMatrix D i 0 = ⟪pts i.succ - p₀, u₁⟫ := by
          have h1 : ∀ k : Fin 4, ¬(k.succ = 3 ∧ (1 : Fin 5) = 4 ∨
              k.succ = 4 ∧ (1 : Fin 5) = 3) := by intro k; fin_cases k <;> decide
          have h2 : ¬((0 : Fin 5) = 3 ∧ (1 : Fin 5) = 4 ∨
              (0 : Fin 5) = 4 ∧ (1 : Fin 5) = 3) := by decide
          have h3 : ∀ k : Fin 4, ¬(k.succ = 3 ∧ (0 : Fin 5) = 4 ∨
              k.succ = 4 ∧ (0 : Fin 5) = 3) := by intro k; fin_cases k <;> decide
          simp only [reducedMatrix_apply, D, Matrix.of_apply, Fin.succ_zero_eq_one,
            h1 i, h2, h3 i, ↓reduceIte]
          exact inner_sub_eq_of_dist p₀ (pts i.succ) p₁
        have hi1 : reducedMatrix D i 1 = ⟪pts i.succ - p₀, u₂⟫ := by
          have h1 : ∀ k : Fin 4, ¬(k.succ = 3 ∧ (2 : Fin 5) = 4 ∨
              k.succ = 4 ∧ (2 : Fin 5) = 3) := by intro k; fin_cases k <;> decide
          have h2 : ¬((0 : Fin 5) = 3 ∧ (2 : Fin 5) = 4 ∨
              (0 : Fin 5) = 4 ∧ (2 : Fin 5) = 3) := by decide
          have h3 : ∀ k : Fin 4, ¬(k.succ = 3 ∧ (0 : Fin 5) = 4 ∨
              k.succ = 4 ∧ (0 : Fin 5) = 3) := by intro k; fin_cases k <;> decide
          simp only [reducedMatrix_apply, D, Matrix.of_apply, Fin.succ_one_eq_two,
            h1 i, h2, h3 i, ↓reduceIte]
          exact inner_sub_eq_of_dist p₀ (pts i.succ) p₂
        rw [hi0, hi1]
        calc ⟪pts i.succ - p₀, u₁⟫ * c 0 + ⟪pts i.succ - p₀, u₂⟫ * c 1
            = ⟪pts i.succ - p₀, c 0 • u₁ + c 1 • u₂⟫ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
          _ = 0 := by rw [hcomb, inner_zero_right]
    have hcm3 : cayleyMengerDet dist ![p₀, p₁, p₂] = 0 := by
      rw [cayleyMengerDet_eq_gramDet]
      have hgram_det0 : (gramMatrix ![p₀, p₁, p₂]).det = 0 := by
        rw [← Matrix.exists_mulVec_eq_zero_iff]
        let v₂ : Fin 2 → ℝ := ![c 0, c 1]
        have hv0 : v₂ 0 = c 0 := rfl
        have hv1 : v₂ 1 = c 1 := rfl
        refine ⟨v₂, ?_, ?_⟩
        · intro hv
          rcases hc_nz with h0 | h1
          · exact h0 (congrFun hv 0)
          · exact h1 (congrFun hv 1)
        · ext i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gramMatrix_apply, hv0, hv1,
            Pi.zero_apply]
          have h0 : ![p₀, p₁, p₂] 0 = p₀ := rfl
          have hu1 : ![p₀, p₁, p₂] (0 : Fin 2).succ - p₀ = u₁ := rfl
          have hu2 : ![p₀, p₁, p₂] (1 : Fin 2).succ - p₀ = u₂ := rfl
          rw [h0, hu1, hu2]
          calc ⟪![p₀, p₁, p₂] i.succ - p₀, u₁⟫ * c 0 +
                ⟪![p₀, p₁, p₂] i.succ - p₀, u₂⟫ * c 1
              = ⟪![p₀, p₁, p₂] i.succ - p₀, c 0 • u₁ + c 1 • u₂⟫ := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
            _ = 0 := by rw [hcomb, inner_zero_right]
      simp [hgram_det0]
    have hdet3_0 : det3 u₁ u₂ u₃ = 0 := by
      rw [← inner_cross_eq_det3]
      change ⟪u₃, n⟫ = 0
      rw [hn0, inner_zero_right]
    rw [hcm0, hred_det0, hcm3, hdet3_0]
    ring
  · have hn_sq_pos : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn0)
    have hn_sq_ne : ‖n‖ ^ 2 ≠ 0 := hn_sq_pos.ne'
    let pVecs : Fin 2 → Vec3 := ![u₁, u₂]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.gram ℝ pVecs
    have hG_det : G.det = ‖n‖ ^ 2 := (norm_sq_cross_eq_gram_det u₁ u₂).symm
    have hG_unit : IsUnit G.det := (hG_det ▸ hn_sq_ne).isUnit
    let instG : Invertible G := Matrix.invertibleOfIsUnitDet G hG_unit
    let c₃ : ℝ := ⟪u₃, n⟫ / ‖n‖ ^ 2
    let c₄ : ℝ := ⟪u₄, n⟫ / ‖n‖ ^ 2
    let v₃ : Vec3 := u₃ - c₃ • n
    let v₄ : Vec3 := u₄ - c₄ • n
    let y : Fin 2 → Vec3 := ![v₃, v₄]
    have hu1_n : ⟪u₁, n⟫ = 0 := by rw [inner_cross_eq_det3, det3_self_mid]
    have hu2_n : ⟪u₂, n⟫ = 0 := by rw [inner_cross_eq_det3, det3_self_right]
    have hy_orth : ∀ j : Fin 2, ⟪y j, n⟫ = 0 := by
      intro j
      fin_cases j
      · change ⟪v₃, n⟫ = 0
        simp only [v₃, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, c₃]
        rw [div_mul_cancel₀ _ hn_sq_ne, sub_self]
      · change ⟪v₄, n⟫ = 0
        simp only [v₄, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, c₄]
        rw [div_mul_cancel₀ _ hn_sq_ne, sub_self]
    have hli3 : LinearIndependent ℝ ![u₁, u₂, n] := by
      rw [← det3_ne_zero_iff_linearIndependent, ← inner_cross_eq_det3]
      change ⟪n, n⟫ ≠ 0
      rw [real_inner_self_eq_norm_sq]
      exact hn_sq_ne
    have hspan3 : Submodule.span ℝ (Set.range ![u₁, u₂, n]) = ⊤ :=
      hli3.span_eq_top_of_card_eq_finrank (by simp)
    have hy_span : ∀ j : Fin 2, y j ∈ Submodule.span ℝ (Set.range pVecs) := by
      intro j
      have hj_mem : y j ∈ Submodule.span ℝ (Set.range ![u₁, u₂, n]) :=
        hspan3 ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hj_mem
      have h0 : ![u₁, u₂, n] 0 = u₁ := rfl
      have h1 : ![u₁, u₂, n] 1 = u₂ := rfl
      have h2 : ![u₁, u₂, n] 2 = n := rfl
      have ha2 : a 2 = 0 := by
        have hdot : ⟪∑ k : Fin 3, a k • ![u₁, u₂, n] k, n⟫ = 0 := by
          rw [ha]; exact hy_orth j
        rw [Fin.sum_univ_three, h0, h1, h2, inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, hu1_n, hu2_n,
          real_inner_self_eq_norm_sq] at hdot
        simp only [mul_zero, add_zero, zero_add] at hdot
        exact (mul_eq_zero.mp hdot).resolve_right hn_sq_ne
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a 0, a 1], ?_⟩
      rw [← ha, Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2, ha2, zero_smul, add_zero]
      rfl
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ⟪pVecs i, y j⟫
    let uBot : Fin 2 → Vec3 := ![u₃, u₄]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
      if a = b then ⟪uBot a, uBot b⟫ else ⟪uBot a, uBot b⟫ + dist p₃ p₄ ^ 2 / 2
    have hB_eq : ∀ i j : Fin 2, B i j = ⟪pVecs i, uBot j⟫ := by
      intro i j
      have hp_n : ⟪pVecs i, n⟫ = 0 := by fin_cases i <;> simp [pVecs, hu1_n, hu2_n]
      fin_cases j
      · change ⟪pVecs i, v₃⟫ = ⟪pVecs i, u₃⟫
        simp [v₃, inner_sub_right, inner_smul_right, hp_n]
      · change ⟪pVecs i, v₄⟫ = ⟪pVecs i, u₄⟫
        simp [v₄, inner_sub_right, inner_smul_right, hp_n]
    have hp0 : pts 0 = p₀ := rfl
    have hred_block :
        (reducedMatrix D).submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks G B Bᵀ E := by
      ext (i | a) (j | b)
      · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
          reducedMatrix_apply, D, Matrix.of_apply, G, Matrix.gram_apply]
        have hno1 : ¬((Fin.castAdd 2 i).succ = 3 ∧ (0 : Fin 5) = 4 ∨
            (Fin.castAdd 2 i).succ = 4 ∧ (0 : Fin 5) = 3) := by fin_cases i <;> decide
        have hno2 : ¬((0 : Fin 5) = 3 ∧ (Fin.castAdd 2 j).succ = 4 ∨
            (0 : Fin 5) = 4 ∧ (Fin.castAdd 2 j).succ = 3) := by fin_cases j <;> decide
        have hno3 : ¬((Fin.castAdd 2 i).succ = 3 ∧ (Fin.castAdd 2 j).succ = 4 ∨
            (Fin.castAdd 2 i).succ = 4 ∧ (Fin.castAdd 2 j).succ = 3) := by
          fin_cases i <;> fin_cases j <;> decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno3, hp0]
        have h1 : pts (Fin.castAdd 2 i).succ - p₀ = pVecs i := by fin_cases i <;> rfl
        have h2 : pts (Fin.castAdd 2 j).succ - p₀ = pVecs j := by fin_cases j <;> rfl
        rw [inner_sub_eq_of_dist, h1, h2]
      · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Matrix.fromBlocks_apply₁₂, reducedMatrix_apply, D, Matrix.of_apply, hB_eq]
        have hno1 : ¬((Fin.castAdd 2 i).succ = 3 ∧ (0 : Fin 5) = 4 ∨
            (Fin.castAdd 2 i).succ = 4 ∧ (0 : Fin 5) = 3) := by fin_cases i <;> decide
        have hno2 : ¬((0 : Fin 5) = 3 ∧ (Fin.natAdd 2 b).succ = 4 ∨
            (0 : Fin 5) = 4 ∧ (Fin.natAdd 2 b).succ = 3) := by fin_cases b <;> decide
        have hno3 : ¬((Fin.castAdd 2 i).succ = 3 ∧ (Fin.natAdd 2 b).succ = 4 ∨
            (Fin.castAdd 2 i).succ = 4 ∧ (Fin.natAdd 2 b).succ = 3) := by
          fin_cases i <;> fin_cases b <;> decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno3, hp0]
        have h1 : pts (Fin.castAdd 2 i).succ - p₀ = pVecs i := by fin_cases i <;> rfl
        have h2 : pts (Fin.natAdd 2 b).succ - p₀ = uBot b := by fin_cases b <;> rfl
        rw [inner_sub_eq_of_dist, h1, h2]
      · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, reducedMatrix_apply, D,
          Matrix.of_apply, hB_eq]
        have hno1 : ¬((Fin.natAdd 2 a).succ = 3 ∧ (0 : Fin 5) = 4 ∨
            (Fin.natAdd 2 a).succ = 4 ∧ (0 : Fin 5) = 3) := by fin_cases a <;> decide
        have hno2 : ¬((0 : Fin 5) = 3 ∧ (Fin.castAdd 2 j).succ = 4 ∨
            (0 : Fin 5) = 4 ∧ (Fin.castAdd 2 j).succ = 3) := by fin_cases j <;> decide
        have hno3 : ¬((Fin.natAdd 2 a).succ = 3 ∧ (Fin.castAdd 2 j).succ = 4 ∨
            (Fin.natAdd 2 a).succ = 4 ∧ (Fin.castAdd 2 j).succ = 3) := by
          fin_cases a <;> fin_cases j <;> decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno3, hp0]
        have h1 : pts (Fin.natAdd 2 a).succ - p₀ = uBot a := by fin_cases a <;> rfl
        have h2 : pts (Fin.castAdd 2 j).succ - p₀ = pVecs j := by fin_cases j <;> rfl
        rw [inner_sub_eq_of_dist, h1, h2, real_inner_comm]
      · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
          reducedMatrix_apply, D, Matrix.of_apply]
        by_cases hab : a = b
        · subst hab
          have hno1 : ¬((Fin.natAdd 2 a).succ = 3 ∧ (0 : Fin 5) = 4 ∨
              (Fin.natAdd 2 a).succ = 4 ∧ (0 : Fin 5) = 3) := by fin_cases a <;> decide
          have hno2 : ¬((0 : Fin 5) = 3 ∧ (Fin.natAdd 2 a).succ = 4 ∨
              (0 : Fin 5) = 4 ∧ (Fin.natAdd 2 a).succ = 3) := by fin_cases a <;> decide
          have hno3 : ¬((Fin.natAdd 2 a).succ = 3 ∧ (Fin.natAdd 2 a).succ = 4 ∨
              (Fin.natAdd 2 a).succ = 4 ∧ (Fin.natAdd 2 a).succ = 3) := by fin_cases a <;> decide
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hno2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hno3, hp0, inner_sub_eq_of_dist]
          have ha_sub : pts (Fin.natAdd 2 a).succ - p₀ = uBot a := by fin_cases a <;> rfl
          rw [ha_sub]
          simp [E]
        · have h30 : dist p₃ p₀ ^ 2 = ⟪u₃, u₃⟫ := by
            simp [dist_eq_norm, u₃]
          have h04 : dist p₀ p₄ ^ 2 = ⟪u₄, u₄⟫ := by
            rw [dist_comm]; simp [dist_eq_norm, u₄]
          have h34 : dist p₃ p₄ ^ 2 = ⟪u₃, u₃⟫ - 2 * ⟪u₃, u₄⟫ + ⟪u₄, u₄⟫ := by
            rw [dist_eq_norm, show p₃ - p₄ = u₃ - u₄ by simp [u₃, u₄], norm_sub_sq_real u₃ u₄,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · change ((dist p₃ p₀ ^ 2 + dist p₀ p₄ ^ 2 - 0) / 2) = ⟪u₃, u₄⟫ + dist p₃ p₄ ^ 2 / 2
            rw [h30, h04, h34]; ring
          · change ((dist p₄ p₀ ^ 2 + dist p₀ p₃ ^ 2 - 0) / 2) = ⟪u₄, u₃⟫ + dist p₃ p₄ ^ 2 / 2
            rw [dist_comm p₄ p₀, dist_comm p₀ p₃, h30, h04, h34, real_inner_comm u₄ u₃]; ring
          · exact absurd rfl hab
    have hred_det : (reducedMatrix D).det = G.det * (E - Matrix.gram ℝ y).det := by
      let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
      have hsub_det : ((reducedMatrix D).submatrix e4 e4).det = (reducedMatrix D).det :=
        Matrix.det_submatrix_equiv_self e4 (reducedMatrix D)
      rw [← hsub_det]
      change ((reducedMatrix D).submatrix e4 e4).det = G.det * (E - Matrix.gram ℝ y).det
      rw [hred_block, @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ G B Bᵀ E instG]
      congr 2
      rw [transpose_mul_invOf_gram_mul pVecs y hy_span]
    have hv3n : ⟪v₃, n⟫ = 0 := hy_orth 0
    have hv4n : ⟪v₄, n⟫ = 0 := hy_orth 1
    have h33 : ⟪u₃, u₃⟫ - ⟪v₃, v₃⟫ = c₃ ^ 2 * ‖n‖ ^ 2 := by
      have hu : u₃ = v₃ + c₃ • n := by simp [v₃]
      rw [hu, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        inner_smul_right, real_inner_smul_left, inner_smul_right, real_inner_comm v₃ n, hv3n,
        real_inner_self_eq_norm_sq n]
      ring
    have h44 : ⟪u₄, u₄⟫ - ⟪v₄, v₄⟫ = c₄ ^ 2 * ‖n‖ ^ 2 := by
      have hu : u₄ = v₄ + c₄ • n := by simp [v₄]
      rw [hu, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        inner_smul_right, real_inner_smul_left, inner_smul_right, real_inner_comm v₄ n, hv4n,
        real_inner_self_eq_norm_sq n]
      ring
    have h34 : ⟪u₃, u₄⟫ - ⟪v₃, v₄⟫ = c₃ * c₄ * ‖n‖ ^ 2 := by
      have hu3 : u₃ = v₃ + c₃ • n := by simp [v₃]
      have hu4 : u₄ = v₄ + c₄ • n := by simp [v₄]
      rw [hu3, hu4, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        inner_smul_right, real_inner_smul_left, inner_smul_right, real_inner_comm v₄ n, hv3n,
        hv4n, real_inner_self_eq_norm_sq n]
      ring
    have hschur_det : (E - Matrix.gram ℝ y).det =
        -(dist p₃ p₄ ^ 2 * (c₃ * c₄ * ‖n‖ ^ 2) + dist p₃ p₄ ^ 4 / 4) := by
      rw [Matrix.det_fin_two]
      have h00 : (E - Matrix.gram ℝ y) 0 0 = ⟪u₃, u₃⟫ - ⟪v₃, v₃⟫ := rfl
      have h11 : (E - Matrix.gram ℝ y) 1 1 = ⟪u₄, u₄⟫ - ⟪v₄, v₄⟫ := rfl
      have h01 : (E - Matrix.gram ℝ y) 0 1 = ⟪u₃, u₄⟫ + dist p₃ p₄ ^ 2 / 2 - ⟪v₃, v₄⟫ := rfl
      have h10 : (E - Matrix.gram ℝ y) 1 0 = ⟪u₄, u₃⟫ + dist p₃ p₄ ^ 2 / 2 - ⟪v₄, v₃⟫ := rfl
      rw [h00, h11, h01, h10, h33, h44,
        show ⟪u₃, u₄⟫ + dist p₃ p₄ ^ 2 / 2 - ⟪v₃, v₄⟫ =
          (⟪u₃, u₄⟫ - ⟪v₃, v₄⟫) + dist p₃ p₄ ^ 2 / 2 by ring,
        show ⟪u₄, u₃⟫ + dist p₃ p₄ ^ 2 / 2 - ⟪v₄, v₃⟫ =
          (⟪u₃, u₄⟫ - ⟪v₃, v₄⟫) + dist p₃ p₄ ^ 2 / 2 by
          rw [real_inner_comm u₄ u₃, real_inner_comm v₄ v₃]; ring,
        h34]
      ring
    have hcm3 : cayleyMengerDet dist ![p₀, p₁, p₂] = -4 * ‖n‖ ^ 2 := by
      rw [cayleyMengerDet_eq_gramDet]
      have hgram_eq : gramMatrix ![p₀, p₁, p₂] = G := by
        ext i j
        simp only [gramMatrix_apply, G, Matrix.gram_apply]
        have hi : ![p₀, p₁, p₂] i.succ - ![p₀, p₁, p₂] 0 = pVecs i := by fin_cases i <;> rfl
        have hj : ![p₀, p₁, p₂] j.succ - ![p₀, p₁, p₂] 0 = pVecs j := by fin_cases j <;> rfl
        rw [hi, hj]
      rw [hgram_eq, hG_det]
      norm_num
    have hc3_mul : c₃ * ‖n‖ ^ 2 = det3 u₁ u₂ u₃ := by
      dsimp only [c₃]
      rw [div_mul_cancel₀ _ hn_sq_ne, inner_cross_eq_det3]
    have hc4_mul : c₄ * ‖n‖ ^ 2 = det3 u₁ u₂ u₄ := by
      dsimp only [c₄]
      rw [div_mul_cancel₀ _ hn_sq_ne, inner_cross_eq_det3]
    rw [hcm0, hred_det, hG_det, hschur_det, hcm3]
    calc -16 * (‖n‖ ^ 2 * -(dist p₃ p₄ ^ 2 * (c₃ * c₄ * ‖n‖ ^ 2) + dist p₃ p₄ ^ 4 / 4)) +
          dist p₃ p₄ ^ 4 * (-4 * ‖n‖ ^ 2)
        = 16 * dist p₃ p₄ ^ 2 * (c₃ * ‖n‖ ^ 2) * (c₄ * ‖n‖ ^ 2) := by ring
      _ = 16 * dist p₃ p₄ ^ 2 * det3 u₁ u₂ u₃ * det3 u₁ u₂ u₄ := by rw [hc3_mul, hc4_mul]

/-- The second group of necessary conditions: for each of the 8 faces `(i₀, i₁, i₂)` and each
choice of two adjacent faces (indexed by `i₁ < i₂`), the zero-pair Cayley--Menger inequality
ensures that the non-incident vertices `opp i₁` and `opp i₂` lie on the same open side of the
face plane. -/
def GroupTwoConditions (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) : Prop :=
  ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ → i₁ < i₂ →
    cayleyMengerDetZeroPair (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂, opp i₁] >
      -(devDist R δ₀₅ δ₁₄ δ₂₃ (opp i₂) (opp i₁)) ^ 4 *
        cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂]

/-- Equational unfolding of `GroupTwoConditions`. -/
theorem groupTwoConditions_def (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃ =
      (∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ → i₁ < i₂ →
        cayleyMengerDetZeroPair (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂, opp i₁] >
          -(devDist R δ₀₅ δ₁₄ δ₂₃ (opp i₂) (opp i₁)) ^ 4 *
            cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂]) := by rfl

/-- Logical characterization of `GroupTwoConditions`. -/
theorem groupTwoConditions_iff {R : NaturalDevelopment} {δ₀₅ δ₁₄ δ₂₃ : ℝ} :
    GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃ ↔
      ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ → i₁ < i₂ →
        cayleyMengerDetZeroPair (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂, opp i₁] >
          -(devDist R δ₀₅ δ₁₄ δ₂₃ (opp i₂) (opp i₁)) ^ 4 *
            cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂] := by rfl

attribute [irreducible] GroupTwoConditions

/-- `GroupTwoConditions` is equivalent to quantifying over all ordered face triples
`(i₀, i₁, i₂)` without the `i₁ < i₂` restriction. -/
theorem groupTwoConditions_iff_forall_ordered (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃ ↔
      ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ →
        cayleyMengerDetZeroPair (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂, opp i₁] >
          -(devDist R δ₀₅ δ₁₄ δ₂₃ (opp i₂) (opp i₁)) ^ 4 *
            cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂] := by
  rw [groupTwoConditions_iff]
  refine ⟨fun h i₀ i₁ i₂ hf ↦ ?_, fun h i₀ i₁ i₂ hf _ ↦ h i₀ i₁ i₂ hf⟩
  have hne : i₁ ≠ i₂ := ((isOctEdge_iff i₁ i₂).mp ((isOctFace_iff _ _ _).mp hf).2.1).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h i₀ i₁ i₂ hf hlt
  · have hswap := h i₀ i₂ i₁ hf.perm23 hgt
    have hcm : cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₂, i₁] =
        cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂] := by
      have hfun : ![i₀, i₂, i₁] = ![i₀, i₁, i₂] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) := by
        ext m; fin_cases m <;> rfl
      rw [hfun, cayleyMengerDet_reindex]
    rw [cayleyMengerDetZeroPair_swap, devDist_comm, hcm] at hswap
    exact hswap

/-- Every natural development `R` of a convex octahedron `x` satisfies `GroupTwoConditions`
with the actual diagonal distances of `x`. -/
theorem groupTwoConditions_of_isConvexOctahedron {x : Fin 6 → Vec3} {R : NaturalDevelopment}
    (hx : IsConvexOctahedron x) (hR : IsNaturalDevelopmentOf R x) :
    GroupTwoConditions R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) := by
  rw [groupTwoConditions_iff]
  intro i₀ i₁ i₂ hf _
  have hdist : ∀ a b : Fin 6, dist (x a) (x b) =
      devDist R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) a b := fun a b ↦
    (devDist_eq_dist_of_isNaturalDevelopmentOf hR a b).symm
  rw [gt_iff_lt, cayleyMengerDetZeroPair_comp_of_isometry hdist ![i₀, i₁, i₂, opp i₂, opp i₁],
    cayleyMengerDet_comp_of_isometry hdist ![i₀, i₁, i₂], ← hdist (opp i₂) (opp i₁)]
  have hcomp3 : x ∘ (![i₀, i₁, i₂] : Fin 3 → Fin 6) = ![x i₀, x i₁, x i₂] := by
    ext m; fin_cases m <;> rfl
  have hcomp5 : x ∘ (![i₀, i₁, i₂, opp i₂, opp i₁] : Fin 5 → Fin 6) =
      ![x i₀, x i₁, x i₂, x (opp i₂), x (opp i₁)] := by
    ext m; fin_cases m <;> rfl
  rw [hcomp3, hcomp5]
  have hadd := cayleyMengerDetZeroPair_add_eq (x i₀) (x i₁) (x i₂) (x (opp i₂)) (x (opp i₁))
  have hf_opp : isOctFace (opp i₀) (opp i₁) (opp i₂) := by
    rw [isOctFace_iff, isOctEdge_opp_iff, isOctEdge_opp_iff, isOctEdge_opp_iff]
    exact (isOctFace_iff _ _ _).mp hf
  have hne_opp : x (opp i₂) ≠ x (opp i₁) :=
    (hx.toIsOctahedron.face_affineIndependent hf_opp).injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have hdist_pos : 0 < dist (x (opp i₂)) (x (opp i₁)) ^ 2 :=
    sq_pos_of_pos (dist_pos.mpr hne_opp)
  have hconv := isConvexOctahedron_iff.mp hx i₀ i₁ i₂ hf
  dsimp only at hconv
  have hprod_pos : 0 < det3 (x i₁ - x i₀) (x i₂ - x i₀) (x (opp i₂) - x i₀) *
      det3 (x i₁ - x i₀) (x i₂ - x i₀) (x (opp i₁) - x i₀) := by
    rcases hconv with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact mul_pos h2 h1
    · exact mul_pos_of_neg_of_neg h2 h1
  nlinarith

/-- On `regularOctahedron`, zeroing the `(2, 3)` (`δ₂₃²`) entry of the five-point bordered
distance matrix instead of the `(3, 4)` (`d₃₄²`) entry makes rows `2` and `3` equal, yielding
determinant `0` against right-hand side `-(ρ 3 4)^4 * cm(0, 1, 4) = 64` and refuting `0 > 64`. -/
theorem printedEq12_regularOctahedron_counterexample :
    let R := naturalDevelopmentOf regularOctahedron regularOctahedron_isOctahedron
    let ρ := devDist R (dist (regularOctahedron 0) (regularOctahedron 5))
      (dist (regularOctahedron 1) (regularOctahedron 4))
      (dist (regularOctahedron 2) (regularOctahedron 3))
    let printedLHS := (borderedMatrix (Matrix.of fun i j : Fin 5 ↦
      if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0 else ρ i.castSucc j.castSucc ^ 2)).det
    let printedRHS := -(ρ 3 4) ^ 4 * cayleyMengerDet ρ ![0, 1, 4]
    printedLHS = 0 ∧ printedRHS = 64 ∧ ¬(printedLHS > printedRHS) := by
  intro R ρ printedLHS printedRHS
  have hreg := regularOctahedron_eq
  have hρ_eq : ∀ a b : Fin 6, ρ a b = dist (regularOctahedron a) (regularOctahedron b) :=
    devDist_naturalDevelopment_eq_dist regularOctahedron regularOctahedron_isOctahedron
  have hedge_sq : ∀ {a b : Fin 6}, isOctEdge a b →
      dist (regularOctahedron a) (regularOctahedron b) ^ 2 = 2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | (rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
         simp [hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2]
         norm_num)
  have hlhs0 : printedLHS = 0 := by
    apply Matrix.det_zero_of_row_eq (by decide : (3 : Fin 6) ≠ 4)
    ext k
    rw [show (3 : Fin 6) = (2 : Fin 5).succ from rfl,
      show (4 : Fin 6) = (3 : Fin 5).succ from rfl]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [borderedMatrix_succ_zero, borderedMatrix_succ_zero]
    · simp only [borderedMatrix_succ_succ, Matrix.of_apply]
      fin_cases j
      · change ρ 2 0 ^ 2 = ρ 3 0 ^ 2
        rw [hρ_eq, hρ_eq, hedge_sq (by decide : isOctEdge 2 0),
          hedge_sq (by decide : isOctEdge 3 0)]
      · change ρ 2 1 ^ 2 = ρ 3 1 ^ 2
        rw [hρ_eq, hρ_eq, hedge_sq (by decide : isOctEdge 2 1),
          hedge_sq (by decide : isOctEdge 3 1)]
      · simp [hρ_eq]
      · simp [hρ_eq]
      · change ρ 2 4 ^ 2 = ρ 3 4 ^ 2
        rw [hρ_eq, hρ_eq, hedge_sq (by decide : isOctEdge 2 4),
          hedge_sq (by decide : isOctEdge 3 4)]
  have hrhs64 : printedRHS = 64 := by
    have hdist014 : ∀ a b : Fin 6, dist (regularOctahedron a) (regularOctahedron b) = ρ a b :=
      fun a b ↦ (hρ_eq a b).symm
    have hcm014 : cayleyMengerDet ρ ![0, 1, 4] = -16 := by
      rw [cayleyMengerDet_comp_of_isometry hdist014 ![0, 1, 4], cayleyMengerDet_eq_gramDet]
      have hgram : gramMatrix (regularOctahedron ∘ ![0, 1, 4]) =
          Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 0 := by
        ext i j
        simp only [gramMatrix_apply, Function.comp_apply, Matrix.of_apply, PiLp.inner_apply,
          Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
        fin_cases i <;> fin_cases j <;>
          simp [hreg.1, hreg.2.1, hreg.2.2.2.2.1] <;> norm_num
      rw [hgram, Matrix.det_fin_two]
      norm_num
    have h34_pow4 : ρ 3 4 ^ 4 = 4 := by
      rw [show ρ 3 4 ^ 4 = (dist (regularOctahedron 3) (regularOctahedron 4) ^ 2) ^ 2 by
        rw [hρ_eq]; ring]
      rw [hedge_sq (by decide : isOctEdge 3 4)]
      norm_num
    dsimp only [printedRHS]
    rw [h34_pow4, hcm014]
    norm_num
  refine ⟨hlhs0, hrhs64, ?_⟩
  rw [hlhs0, hrhs64]
  norm_num

/-! ### 4. Groups 3, 4, 5 and `NecessaryConditions` -/

/-- The third group of necessary conditions: `GroupOneConditions` applied to the second natural
development `R'` and diagonal lengths `δ'₀₅, δ'₁₄, δ'₂₃`. -/
def GroupThreeConditions (R' : NaturalDevelopment) (δ'₀₅ δ'₁₄ δ'₂₃ : ℝ) : Prop :=
  GroupOneConditions R' δ'₀₅ δ'₁₄ δ'₂₃

/-- Equational unfolding of `GroupThreeConditions`. -/
theorem groupThreeConditions_def (R' : NaturalDevelopment) (δ'₀₅ δ'₁₄ δ'₂₃ : ℝ) :
    GroupThreeConditions R' δ'₀₅ δ'₁₄ δ'₂₃ =
      GroupOneConditions R' δ'₀₅ δ'₁₄ δ'₂₃ := by rfl

/-- Logical characterization of `GroupThreeConditions`. -/
theorem groupThreeConditions_iff {R' : NaturalDevelopment} {δ'₀₅ δ'₁₄ δ'₂₃ : ℝ} :
    GroupThreeConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ↔
      GroupOneConditions R' δ'₀₅ δ'₁₄ δ'₂₃ := by rfl

/-- The fourth group of necessary conditions: `GroupTwoConditions` applied to the second natural
development `R'` and diagonal lengths `δ'₀₅, δ'₁₄, δ'₂₃`. -/
def GroupFourConditions (R' : NaturalDevelopment) (δ'₀₅ δ'₁₄ δ'₂₃ : ℝ) : Prop :=
  GroupTwoConditions R' δ'₀₅ δ'₁₄ δ'₂₃

/-- Equational unfolding of `GroupFourConditions`. -/
theorem groupFourConditions_def (R' : NaturalDevelopment) (δ'₀₅ δ'₁₄ δ'₂₃ : ℝ) :
    GroupFourConditions R' δ'₀₅ δ'₁₄ δ'₂₃ =
      GroupTwoConditions R' δ'₀₅ δ'₁₄ δ'₂₃ := by rfl

/-- Logical characterization of `GroupFourConditions`. -/
theorem groupFourConditions_iff {R' : NaturalDevelopment} {δ'₀₅ δ'₁₄ δ'₂₃ : ℝ} :
    GroupFourConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ↔
      GroupTwoConditions R' δ'₀₅ δ'₁₄ δ'₂₃ := by rfl

/-- The fifth group of necessary conditions: the 12 equations relating the Cayley--Menger
determinants (and hence squared tetrahedral volumes) of the edge-adjacent tetrahedra
`(i₀, i₁, i₂, opp i₂)` across `R` and `R'` by the common scaling factor `α`. -/
def GroupFiveConditions (R R' : NaturalDevelopment)
    (δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ) : Prop :=
  ∀ i₀ i₁ i₂ : Fin 6, (i₀, i₁) ∈ octEdges → isOctFace i₀ i₁ i₂ → i₂ < opp i₂ →
    cayleyMengerDet (devDist R' δ'₀₅ δ'₁₄ δ'₂₃) ![i₀, i₁, i₂, opp i₂] =
      α * cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂]

/-- Equational unfolding of `GroupFiveConditions`. -/
theorem groupFiveConditions_def (R R' : NaturalDevelopment)
    (δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ) :
    GroupFiveConditions R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α =
      (∀ i₀ i₁ i₂ : Fin 6, (i₀, i₁) ∈ octEdges → isOctFace i₀ i₁ i₂ → i₂ < opp i₂ →
        cayleyMengerDet (devDist R' δ'₀₅ δ'₁₄ δ'₂₃) ![i₀, i₁, i₂, opp i₂] =
          α * cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂]) := by rfl

/-- Logical characterization of `GroupFiveConditions`. -/
theorem groupFiveConditions_iff {R R' : NaturalDevelopment}
    {δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ} :
    GroupFiveConditions R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α ↔
      ∀ i₀ i₁ i₂ : Fin 6, (i₀, i₁) ∈ octEdges → isOctFace i₀ i₁ i₂ → i₂ < opp i₂ →
        cayleyMengerDet (devDist R' δ'₀₅ δ'₁₄ δ'₂₃) ![i₀, i₁, i₂, opp i₂] =
          α * cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂] := by rfl

private lemma cayleyMengerDet_four_swap01 {M : Type*} (ρ : M → M → ℝ) (a b c d : M) :
    cayleyMengerDet ρ ![b, a, c, d] = cayleyMengerDet ρ ![a, b, c, d] := by
  have hfun : ![b, a, c, d] = ![a, b, c, d] ∘ ⇑(Equiv.swap (0 : Fin 4) 1) := by
    ext m; fin_cases m <;> rfl
  rw [hfun, cayleyMengerDet_reindex]

private lemma cayleyMengerDet_four_swap23 {M : Type*} (ρ : M → M → ℝ) (a b c d : M) :
    cayleyMengerDet ρ ![a, b, d, c] = cayleyMengerDet ρ ![a, b, c, d] := by
  have hfun : ![a, b, d, c] = ![a, b, c, d] ∘ ⇑(Equiv.swap (2 : Fin 4) 3) := by
    ext m; fin_cases m <;> rfl
  rw [hfun, cayleyMengerDet_reindex]

/-- `GroupFiveConditions` holds if and only if the scaling relation holds for every combinatorial
face `(i₀, i₁, i₂)`. -/
theorem groupFiveConditions_iff_forall_face (R R' : NaturalDevelopment)
    (δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ) :
    GroupFiveConditions R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α ↔
      ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ →
        cayleyMengerDet (devDist R' δ'₀₅ δ'₁₄ δ'₂₃) ![i₀, i₁, i₂, opp i₂] =
          α * cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![i₀, i₁, i₂, opp i₂] := by
  rw [groupFiveConditions_iff]
  refine ⟨fun h i₀ i₁ i₂ hf ↦ ?_, fun h i₀ i₁ i₂ _ hf _ ↦ h i₀ i₁ i₂ hf⟩
  have he : isOctEdge i₀ i₁ := ((isOctFace_iff _ _ _).mp hf).1
  have hne01 : i₀ ≠ i₁ := ((isOctEdge_iff i₀ i₁).mp he).1
  have hne2 : i₂ ≠ opp i₂ := self_ne_opp i₂
  rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01 <;>
    rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
  · have hmem : (i₀, i₁) ∈ octEdges := by
      rw [octEdges_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hlt01, he⟩
    exact h i₀ i₁ i₂ hmem hf hlt2
  · have hmem : (i₀, i₁) ∈ octEdges := by
      rw [octEdges_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hlt01, he⟩
    have h0 := h i₀ i₁ (opp i₂) hmem hf.opp_third (by simpa using hgt2)
    simpa only [opp_opp, cayleyMengerDet_four_swap23] using h0
  · have hmem : (i₁, i₀) ∈ octEdges := by
      rw [octEdges_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hgt01, he.symm⟩
    have h0 := h i₁ i₀ i₂ hmem hf.perm12 hlt2
    simpa only [cayleyMengerDet_four_swap01] using h0
  · have hmem : (i₁, i₀) ∈ octEdges := by
      rw [octEdges_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hgt01, he.symm⟩
    have h0 := h i₁ i₀ (opp i₂) hmem hf.perm12.opp_third (by simpa using hgt2)
    simpa only [opp_opp, cayleyMengerDet_four_swap01, cayleyMengerDet_four_swap23] using h0

private lemma cayleyMengerDet_four_eq_eight_mul_det3_sq (p₀ p₁ p₂ p₃ : Vec3) :
    cayleyMengerDet dist ![p₀, p₁, p₂, p₃] =
      8 * det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ^ 2 := by
  rw [cayleyMengerDet_eq_gramDet]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    (![p₁ - p₀, p₂ - p₀, p₃ - p₀] i) j
  have hM_det : M.det = det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
    rw [Matrix.det_fin_three, det3_def]
    have h0 : ![p₁ - p₀, p₂ - p₀, p₃ - p₀] 0 = p₁ - p₀ := rfl
    have h1 : ![p₁ - p₀, p₂ - p₀, p₃ - p₀] 1 = p₂ - p₀ := rfl
    have h2 : ![p₁ - p₀, p₂ - p₀, p₃ - p₀] 2 = p₃ - p₀ := rfl
    simp only [M, Matrix.of_apply, h0, h1, h2]
    ring
  have hMMt : M * Mᵀ = gramMatrix ![p₀, p₁, p₂, p₃] := by
    have hv (k : Fin 3) :
        ![p₁ - p₀, p₂ - p₀, p₃ - p₀] k = ![p₀, p₁, p₂, p₃] k.succ - ![p₀, p₁, p₂, p₃] 0 := by
      fin_cases k <;> rfl
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, gramMatrix_apply,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, hv]
    ring
  rw [← hMMt, Matrix.det_mul, Matrix.det_transpose, hM_det]
  ring

private lemma affineEquiv_det3_sub (A : Vec3 ≃ᵃ[ℝ] Vec3) (a b c d : Vec3) :
    det3 (A b - A a) (A c - A a) (A d - A a) =
      LinearMap.det A.linear.toLinearMap * det3 (b - a) (c - a) (d - a) := by
  have hsub (p q : Vec3) : A p - A q = A.linear (p - q) := by
    have hp : A p = A ((p - q) +ᵥ q) := by simp
    rw [hp, AffineEquiv.map_vadd, vadd_eq_add, add_sub_cancel_right]
  rw [hsub b a, hsub c a, hsub d a]
  exact det3_affineEquiv_linear A (b - a) (c - a) (d - a)

/-- Any affine equivalence `A` carrying `x` to `x'` induces `GroupFiveConditions` on their
natural developments with scaling factor `α = (det A.linear)²`. -/
theorem groupFiveConditions_of_affinelyEquivalent {x x' : Fin 6 → Vec3}
    {R R' : NaturalDevelopment} (hR : IsNaturalDevelopmentOf R x)
    (hR' : IsNaturalDevelopmentOf R' x') (A : Vec3 ≃ᵃ[ℝ] Vec3)
    (hA : ∀ i : Fin 6, A (x i) = x' i) :
    GroupFiveConditions R R'
      (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3))
      (dist (x' 0) (x' 5)) (dist (x' 1) (x' 4)) (dist (x' 2) (x' 3))
      (LinearMap.det A.linear.toLinearMap ^ 2) := by
  rw [groupFiveConditions_iff_forall_face]
  intro i₀ i₁ i₂ _
  have hdist : ∀ a b : Fin 6, dist (x a) (x b) =
      devDist R (dist (x 0) (x 5)) (dist (x 1) (x 4)) (dist (x 2) (x 3)) a b := fun a b ↦
    (devDist_eq_dist_of_isNaturalDevelopmentOf hR a b).symm
  have hdist' : ∀ a b : Fin 6, dist (x' a) (x' b) =
      devDist R' (dist (x' 0) (x' 5)) (dist (x' 1) (x' 4)) (dist (x' 2) (x' 3)) a b :=
    fun a b ↦ (devDist_eq_dist_of_isNaturalDevelopmentOf hR' a b).symm
  rw [cayleyMengerDet_comp_of_isometry hdist ![i₀, i₁, i₂, opp i₂],
    cayleyMengerDet_comp_of_isometry hdist' ![i₀, i₁, i₂, opp i₂]]
  have hcomp : x ∘ (![i₀, i₁, i₂, opp i₂] : Fin 4 → Fin 6) =
      ![x i₀, x i₁, x i₂, x (opp i₂)] := by
    ext m; fin_cases m <;> rfl
  have hcomp' : x' ∘ (![i₀, i₁, i₂, opp i₂] : Fin 4 → Fin 6) =
      ![x' i₀, x' i₁, x' i₂, x' (opp i₂)] := by
    ext m; fin_cases m <;> rfl
  rw [hcomp, hcomp', cayleyMengerDet_four_eq_eight_mul_det3_sq,
    cayleyMengerDet_four_eq_eight_mul_det3_sq, ← hA i₀, ← hA i₁, ← hA i₂, ← hA (opp i₂),
    affineEquiv_det3_sub]
  ring

/-- Complete system of necessary conditions on two natural developments `R` and `R'`: existence
of seven positive real parameters `(δ₀₅, δ₁₄, δ₂₃, δ'₀₅, δ'₁₄, δ'₂₃, α)` satisfying all five
groups of conditions (`GroupOneConditions` through `GroupFiveConditions`). -/
def NecessaryConditions (R R' : NaturalDevelopment) : Prop :=
  ∃ δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ,
    0 < δ₀₅ ∧ 0 < δ₁₄ ∧ 0 < δ₂₃ ∧
    0 < δ'₀₅ ∧ 0 < δ'₁₄ ∧ 0 < δ'₂₃ ∧ 0 < α ∧
    GroupOneConditions R δ₀₅ δ₁₄ δ₂₃ ∧
    GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃ ∧
    GroupThreeConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ∧
    GroupFourConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ∧
    GroupFiveConditions R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α

/-- Equational unfolding of `NecessaryConditions`. -/
theorem necessaryConditions_def (R R' : NaturalDevelopment) :
    NecessaryConditions R R' =
      (∃ δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ,
        0 < δ₀₅ ∧ 0 < δ₁₄ ∧ 0 < δ₂₃ ∧
        0 < δ'₀₅ ∧ 0 < δ'₁₄ ∧ 0 < δ'₂₃ ∧ 0 < α ∧
        GroupOneConditions R δ₀₅ δ₁₄ δ₂₃ ∧
        GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃ ∧
        GroupThreeConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ∧
        GroupFourConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ∧
        GroupFiveConditions R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α) := by rfl

/-- Logical characterization of `NecessaryConditions`. -/
theorem necessaryConditions_iff {R R' : NaturalDevelopment} :
    NecessaryConditions R R' ↔
      ∃ δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α : ℝ,
        0 < δ₀₅ ∧ 0 < δ₁₄ ∧ 0 < δ₂₃ ∧
        0 < δ'₀₅ ∧ 0 < δ'₁₄ ∧ 0 < δ'₂₃ ∧ 0 < α ∧
        GroupOneConditions R δ₀₅ δ₁₄ δ₂₃ ∧
        GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃ ∧
        GroupThreeConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ∧
        GroupFourConditions R' δ'₀₅ δ'₁₄ δ'₂₃ ∧
        GroupFiveConditions R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α := by rfl

private lemma diag_dist_pos_of_isOctahedron {x : Fin 6 → Vec3} (hx : IsOctahedron x) :
    0 < dist (x 0) (x 5) ∧ 0 < dist (x 1) (x 4) ∧ 0 < dist (x 2) (x 3) := by
  have h05 : x 0 ≠ x 5 := by
    intro h
    have hdet := hx.adj_det3_ne_zero (by decide : isOctFace 1 2 0)
    have hopp : opp (0 : Fin 6) = 5 := by decide
    rw [hopp, h, det3_self_right] at hdet
    exact hdet rfl
  have h14 : x 1 ≠ x 4 := by
    intro h
    have hdet := hx.adj_det3_ne_zero (by decide : isOctFace 0 2 1)
    have hopp : opp (1 : Fin 6) = 4 := by decide
    rw [hopp, h, det3_self_right] at hdet
    exact hdet rfl
  have h23 : x 2 ≠ x 3 := by
    intro h
    have hdet := hx.adj_det3_ne_zero (by decide : isOctFace 0 1 2)
    have hopp : opp (2 : Fin 6) = 3 := by decide
    rw [hopp, h, det3_self_right] at hdet
    exact hdet rfl
  exact ⟨dist_pos.mpr h05, dist_pos.mpr h14, dist_pos.mpr h23⟩

/-- Any natural developments `R` and `R'` of affinely equivalent convex octahedra `x` and `x'`
satisfy `NecessaryConditions R R'`. -/
theorem necessaryConditions_of_affinelyEquivalent_devs {x x' : Fin 6 → Vec3}
    {R R' : NaturalDevelopment} (hx : IsConvexOctahedron x) (hx' : IsConvexOctahedron x')
    (hR : IsNaturalDevelopmentOf R x) (hR' : IsNaturalDevelopmentOf R' x')
    (heq : AffinelyEquivalentOctahedra x x') : NecessaryConditions R R' := by
  rw [affinelyEquivalentOctahedra_iff] at heq
  obtain ⟨A, hA⟩ := heq
  rw [necessaryConditions_iff]
  have hdet_ne : LinearMap.det A.linear.toLinearMap ≠ 0 := by
    let b := PiLp.basisFun 2 ℝ (Fin 3)
    rw [← isUnit_iff_ne_zero, ← LinearMap.det_toMatrix b]
    exact LinearEquiv.isUnit_det A.linear b b
  obtain ⟨h05, h14, h23⟩ := diag_dist_pos_of_isOctahedron hx.toIsOctahedron
  obtain ⟨h05', h14', h23'⟩ := diag_dist_pos_of_isOctahedron hx'.toIsOctahedron
  refine ⟨dist (x 0) (x 5), dist (x 1) (x 4), dist (x 2) (x 3),
    dist (x' 0) (x' 5), dist (x' 1) (x' 4), dist (x' 2) (x' 3),
    LinearMap.det A.linear.toLinearMap ^ 2, h05, h14, h23, h05', h14', h23',
    sq_pos_of_ne_zero hdet_ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact groupOneConditions_of_isOctahedron hx.toIsOctahedron hR
  · exact groupTwoConditions_of_isConvexOctahedron hx hR
  · rw [groupThreeConditions_iff]
    exact groupOneConditions_of_isOctahedron hx'.toIsOctahedron hR'
  · rw [groupFourConditions_iff]
    exact groupTwoConditions_of_isConvexOctahedron hx' hR'
  · exact groupFiveConditions_of_affinelyEquivalent hR hR' A hA

/-- The canonical natural developments of any two affinely equivalent convex octahedra `x` and `x'`
satisfy `NecessaryConditions`. -/
theorem necessaryConditions_of_affinelyEquivalent {x x' : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) (hx' : IsConvexOctahedron x')
    (heq : AffinelyEquivalentOctahedra x x') :
    NecessaryConditions (naturalDevelopmentOf x hx.toIsOctahedron)
      (naturalDevelopmentOf x' hx'.toIsOctahedron) :=
  necessaryConditions_of_affinelyEquivalent_devs hx hx'
    (naturalDevelopmentOf_isNaturalDevelopmentOf x hx.toIsOctahedron)
    (naturalDevelopmentOf_isNaturalDevelopmentOf x' hx'.toIsOctahedron) heq

end Papers.arxiv_2203_05305
