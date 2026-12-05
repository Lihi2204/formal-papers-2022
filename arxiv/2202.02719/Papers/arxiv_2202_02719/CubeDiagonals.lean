module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2202_02719.LineSpace
public import Papers.arxiv_2202_02719.RedBlueRays

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Cube Blue Edges, Main Diagonals, and Claim 4.ii

Formalization of the inscribed unit-cube configuration and Claim 4.ii from Section 6 of
Cheong--Goaoc--Holmsen (`arXiv:2202.02719v12`, *No weak $\varepsilon$-nets for lines and convex sets
in space*).

## Main declarations

- `Papers.arxiv_2202_02719.unitCube`, `Papers.arxiv_2202_02719.twoUnitCube`,
  `Papers.arxiv_2202_02719.cubeBlueBase`, `Papers.arxiv_2202_02719.cubeBlueDir`,
  `Papers.arxiv_2202_02719.cubeBluePt`, `Papers.arxiv_2202_02719.cubeBlueLine`,
  `Papers.arxiv_2202_02719.cubeTriangle`.
- `Papers.arxiv_2202_02719.cubeDiagVec`, `Papers.arxiv_2202_02719.cubeDiagUnitDir`,
  `Papers.arxiv_2202_02719.cubeDiagLine`, `Papers.arxiv_2202_02719.IsEpsPerturbation`.
- `Papers.arxiv_2202_02719.exists_eps_cubeDiag_intersects_intrinsicInterior`,
  `Papers.arxiv_2202_02719.exists_eps_cubeDiag_intersects_cubeTriangle`,
  `Papers.arxiv_2202_02719.exists_eta_perturbed_cube_blue_red`.
- `Papers.arxiv_2202_02719.printedQRays`,
  `Papers.arxiv_2202_02719.not_separatedTriple_printed_qRays`,
  `Papers.arxiv_2202_02719.printedDiag2RRays`,
  `Papers.arxiv_2202_02719.not_separatedTriple_printed_diag2_rRays`.

## Source correspondence

- `v12_arxiv.tex` (§6, lines 402--433 and 498--566,
  ).

## Formalization Notes

1. In `v12_arxiv.tex` (lines 531--533, inside the proof of
   Claim 4.ii), the rays $Q_1, Q_2, Q_3$ are printed with $x_i \le 2$ instead of $x_i \le -2$
   (corresponding to $|x_i| \ge 2$). Under the literal bound $x_i \le 2$, the orthogonal
   projections onto $u^\perp$ for $u = (1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3})$ do not form a
   separated triple (`not_separatedTriple_printed_qRays`, witnessed by $x_1 = -13/4$, $x_2 = 2$,
   $x_3 = 2$).
2. Similarly, in `v12_arxiv.tex` (lines 552--554, for the diagonal
   $(t, -t, t)$), the rays $R_2, Q_1, Q_3$ are printed with $\le 2$ instead of $\le -2$; in
   particular, under the literal bound $x_2 \le 2$ on $R_2$, the projections onto $u^\perp$ for
   $u = (1/\sqrt{3}, -1/\sqrt{3}, 1/\sqrt{3})$ do not form a separated triple
   (`not_separatedTriple_printed_diag2_rRays`, witnessed by $x_1 = 2$, $x_2 = 1/4$, $x_3 = 2$).
   Using the intended bounds $\le -2$ yields Claim 4.ii as stated.
-/

public section

namespace Papers.arxiv_2202_02719

open Set
open scoped InnerProductSpace RealInnerProductSpace

section CubeAndLines

/-- The standard unit cube $C = [-1, 1]^3 \subseteq \mathbb{R}^3$. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, |p i| ≤ 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def :
    unitCube = {p : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |p i| ≤ 1} := by rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =] theorem mem_unitCube_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ unitCube ↔ ∀ i : Fin 3, |p i| ≤ 1 := by rfl

/-- The scaled cube $2C = [-2, 2]^3 \subseteq \mathbb{R}^3$. -/
def twoUnitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, |p i| ≤ 2}

/-- Definitional unfolding of `twoUnitCube`. -/
theorem twoUnitCube_def :
    twoUnitCube = {p : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |p i| ≤ 2} := by rfl

/-- Membership characterization for `twoUnitCube`. -/
@[simp, grind =] theorem mem_twoUnitCube_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ twoUnitCube ↔ ∀ i : Fin 3, |p i| ≤ 2 := by rfl

/-- Basepoints $(0, 1, -1)$, $(-1, 0, 1)$, $(1, -1, 0)$ of the three blue lines inscribing $C$. -/
def cubeBlueBase : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 1, -1]
  | 1 => WithLp.toLp 2 ![-1, 0, 1]
  | 2 => WithLp.toLp 2 ![1, -1, 0]

/-- Standard coordinate unit direction vectors of the three blue lines inscribing $C$. -/
def cubeBlueDir : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1]

/-- Each blue direction vector `cubeBlueDir i` has Euclidean norm $1$. -/
@[simp] theorem norm_cubeBlueDir (i : Fin 3) : ‖cubeBlueDir i‖ = 1 := by
  have hsq : ‖cubeBlueDir i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [cubeBlueDir]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (cubeBlueDir i)])

/-- Each blue direction vector `cubeBlueDir i` is nonzero. -/
theorem cubeBlueDir_ne_zero (i : Fin 3) : cubeBlueDir i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_cubeBlueDir]; exact one_ne_zero)

/-- Parameterized point `cubeBlueBase i + t • cubeBlueDir i` on the $i$-th blue line. -/
def cubeBluePt (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cubeBlueBase i + t • cubeBlueDir i

/-- Definitional unfolding of `cubeBluePt`. -/
theorem cubeBluePt_def (i : Fin 3) :
    cubeBluePt i = fun t : ℝ ↦ cubeBlueBase i + t • cubeBlueDir i := by rfl

/-- Pointwise evaluation of `cubeBluePt`. -/
@[simp] theorem cubeBluePt_apply (i : Fin 3) (t : ℝ) :
    cubeBluePt i t = cubeBlueBase i + t • cubeBlueDir i := by rfl

/-- The three blue affine lines $\ell_x, \ell_y, \ell_z$ containing disjoint edges of $C$. -/
def cubeBlueLine (i : Fin 3) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine (cubeBlueBase i) (cubeBlueDir i) (cubeBlueDir_ne_zero i)

/-- Definitional unfolding of `cubeBlueLine`. -/
theorem cubeBlueLine_def (i : Fin 3) :
    cubeBlueLine i = AffineLine.mkLine (cubeBlueBase i) (cubeBlueDir i) (cubeBlueDir_ne_zero i) :=
  by rfl

/-- Every parameterized point `cubeBluePt i t` lies on `cubeBlueLine i`. -/
theorem cubeBluePt_mem_cubeBlueLine (i : Fin 3) (t : ℝ) :
    cubeBluePt i t ∈ cubeBlueLine i := by
  rw [cubeBlueLine_def, AffineLine.mem_mkLine_iff]
  exact ⟨t, by simp⟩

/-- Membership characterization for `cubeBlueLine i` via `cubeBluePt i`. -/
@[simp, grind =] theorem mem_cubeBlueLine_iff (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    p ∈ cubeBlueLine i ↔ ∃ t : ℝ, p = cubeBluePt i t := by
  rw [cubeBlueLine_def, AffineLine.mem_mkLine_iff]
  simp

/-- A point `cubeBluePt i t` on the $i$-th blue line lies in $2C$ iff $|t| \le 2$. -/
@[grind =] theorem cubeBluePt_mem_twoUnitCube_iff (i : Fin 3) (t : ℝ) :
    cubeBluePt i t ∈ twoUnitCube ↔ |t| ≤ 2 := by
  rw [mem_twoUnitCube_iff]
  refine ⟨fun h ↦ ?_, fun ht j ↦ ?_⟩
  · have hi := h i
    fin_cases i <;> simpa [cubeBluePt, cubeBlueBase, cubeBlueDir] using hi
  · fin_cases i <;> fin_cases j <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, ht]

/-- Distinct blue lines `cubeBlueLine i` and `cubeBlueLine j` are disjoint. -/
theorem disjoint_cubeBlueLine_of_ne {i j : Fin 3} (hne : i ≠ j) :
    Disjoint (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3)))
      (cubeBlueLine j : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  obtain ⟨s, rfl⟩ := (mem_cubeBlueLine_iff p i).mp hpi
  obtain ⟨t, ht⟩ := (mem_cubeBlueLine_iff _ j).mp hpj
  fin_cases i <;> fin_cases j <;> simp at hne
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ht
    simp [cubeBluePt, cubeBlueBase, cubeBlueDir] at h2; norm_num at h2
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ht
    simp [cubeBluePt, cubeBlueBase, cubeBlueDir] at h1; norm_num at h1
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ht
    simp [cubeBluePt, cubeBlueBase, cubeBlueDir] at h2; norm_num at h2
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ht
    simp [cubeBluePt, cubeBlueBase, cubeBlueDir] at h0; norm_num at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ht
    simp [cubeBluePt, cubeBlueBase, cubeBlueDir] at h1; norm_num at h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ht
    simp [cubeBluePt, cubeBlueBase, cubeBlueDir] at h0; norm_num at h0

/-- The triangle $T(x_0, x_1, x_2)$ spanned by `cubeBluePt i (x i)` for $i \in \{0, 1, 2\}$. -/
def cubeTriangle (x : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range fun i : Fin 3 ↦ cubeBluePt i (x i))

/-- Definitional unfolding of `cubeTriangle`. -/
theorem cubeTriangle_def (x : Fin 3 → ℝ) :
    cubeTriangle x = convexHull ℝ (Set.range fun i : Fin 3 ↦ cubeBluePt i (x i)) := by rfl

end CubeAndLines

section DiagonalsAndPerturbations

/-- Unnormalized direction vectors $(1,1,1)$, $(1,1,-1)$, $(1,-1,1)$, $(-1,1,1)$ of the four main
diagonals of the unit cube $C$. -/
def cubeDiagVec : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![1, 1, -1]
  | 2 => WithLp.toLp 2 ![1, -1, 1]
  | 3 => WithLp.toLp 2 ![-1, 1, 1]

/-- Unit direction vectors of the four main diagonals of $C$. -/
noncomputable def cubeDiagUnitDir (j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 3)⁻¹ • cubeDiagVec j

/-- Definitional unfolding of `cubeDiagUnitDir`. -/
theorem cubeDiagUnitDir_def (j : Fin 4) :
    cubeDiagUnitDir j = (Real.sqrt 3)⁻¹ • cubeDiagVec j := by rfl

/-- Every `cubeDiagUnitDir j` is a unit vector in $\mathbb{R}^3$. -/
@[simp] theorem norm_cubeDiagUnitDir (j : Fin 4) : ‖cubeDiagUnitDir j‖ = 1 := by
  have hsq_vec : ‖cubeDiagVec j‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases j <;> simp [cubeDiagVec] <;> norm_num
  have hnorm_vec : ‖cubeDiagVec j‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq_vec]
  rw [cubeDiagUnitDir_def, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_vec,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- Every `cubeDiagUnitDir j` is nonzero. -/
theorem cubeDiagUnitDir_ne_zero (j : Fin 4) : cubeDiagUnitDir j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_cubeDiagUnitDir]; exact one_ne_zero)

/-- The four main diagonal lines of the unit cube $C$ through the origin. -/
noncomputable def cubeDiagLine (j : Fin 4) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine 0 (cubeDiagUnitDir j) (cubeDiagUnitDir_ne_zero j)

/-- Definitional unfolding of `cubeDiagLine`. -/
theorem cubeDiagLine_def (j : Fin 4) :
    cubeDiagLine j = AffineLine.mkLine 0 (cubeDiagUnitDir j) (cubeDiagUnitDir_ne_zero j) := by rfl

/-- Membership characterization for `cubeDiagLine j` via `cubeDiagVec j`. -/
theorem mem_cubeDiagLine_iff (p : EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    p ∈ cubeDiagLine j ↔ ∃ t : ℝ, p = t • cubeDiagVec j := by
  rw [cubeDiagLine_def, AffineLine.mem_mkLine_iff]
  have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t * (Real.sqrt 3)⁻¹, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t * Real.sqrt 3, ?_⟩⟩
  · rw [ht, zero_add, cubeDiagUnitDir_def, smul_smul]
  · rw [ht, zero_add, cubeDiagUnitDir_def, smul_smul, mul_inv_cancel_right₀ hs3]

/-- The main diagonal $(t, t, t)$ (`cubeDiagLine 0`) is disjoint from all three blue lines. -/
theorem disjoint_cubeDiagLine_zero_cubeBlueLine (i : Fin 3) :
    Disjoint (cubeDiagLine 0 : Set (EuclideanSpace ℝ (Fin 3)))
      (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [Set.disjoint_left]
  intro p hp0 hpi
  obtain ⟨t, rfl⟩ := (mem_cubeDiagLine_iff p 0).mp hp0
  obtain ⟨s, hs⟩ := (mem_cubeBlueLine_iff _ i).mp hpi
  fin_cases i
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hs
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
    simp [cubeDiagVec, cubeBluePt, cubeBlueBase, cubeBlueDir] at h1 h2; linarith
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
    simp [cubeDiagVec, cubeBluePt, cubeBlueBase, cubeBlueDir] at h0 h2; linarith
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hs
    simp [cubeDiagVec, cubeBluePt, cubeBlueBase, cubeBlueDir] at h0 h1; linarith

/-- Each of the remaining three main diagonals `cubeDiagLine 1`, `cubeDiagLine 2`, `cubeDiagLine 3`
intersects `cubeBlueLine i` for exactly two indices `i : Fin 3`. -/
theorem ncard_cubeBlueLine_inter_cubeDiagLine {j : Fin 4} (hj : j ≠ 0) :
    {i : Fin 3 | ((cubeDiagLine j : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty}.ncard = 2 := by
  have hiff (i : Fin 3) :
      ((cubeDiagLine j : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ↔
        (j = 1 ∧ (i = 0 ∨ i = 1)) ∨ (j = 2 ∧ (i = 2 ∨ i = 0)) ∨ (j = 3 ∧ (i = 1 ∨ i = 2)) := by
    refine ⟨fun ⟨p, hpj, hpi⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := (mem_cubeDiagLine_iff p j).mp hpj
      obtain ⟨s, hs⟩ := (mem_cubeBlueLine_iff _ i).mp hpi
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hs
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
      fin_cases j <;> simp at hj <;> fin_cases i <;>
        simp [cubeDiagVec, cubeBluePt, cubeBlueBase, cubeBlueDir] at h0 h1 h2 ⊢ <;> linarith
    · rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact ⟨cubeBluePt 0 1, (mem_cubeDiagLine_iff _ 1).mpr ⟨1, by
          ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec]⟩,
          cubeBluePt_mem_cubeBlueLine 0 1⟩
      · exact ⟨cubeBluePt 1 (-1), (mem_cubeDiagLine_iff _ 1).mpr ⟨-1, by
          ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec]⟩,
          cubeBluePt_mem_cubeBlueLine 1 (-1)⟩
      · exact ⟨cubeBluePt 2 1, (mem_cubeDiagLine_iff _ 2).mpr ⟨1, by
          ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec]⟩,
          cubeBluePt_mem_cubeBlueLine 2 1⟩
      · exact ⟨cubeBluePt 0 (-1), (mem_cubeDiagLine_iff _ 2).mpr ⟨-1, by
          ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec]⟩,
          cubeBluePt_mem_cubeBlueLine 0 (-1)⟩
      · exact ⟨cubeBluePt 1 1, (mem_cubeDiagLine_iff _ 3).mpr ⟨1, by
          ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec]⟩,
          cubeBluePt_mem_cubeBlueLine 1 1⟩
      · exact ⟨cubeBluePt 2 (-1), (mem_cubeDiagLine_iff _ 3).mpr ⟨-1, by
          ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec]⟩,
          cubeBluePt_mem_cubeBlueLine 2 (-1)⟩
  rcases (by fin_cases j <;> simp_all : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
  · rw [show {i : Fin 3 | ((cubeDiagLine 1 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty} = ({0, 1} : Set (Fin 3)) by
      ext i; simp only [Set.mem_ofPred_eq, hiff i]; fin_cases i <;> decide]; simp
  · rw [show {i : Fin 3 | ((cubeDiagLine 2 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty} = ({2, 0} : Set (Fin 3)) by
      ext i; simp only [Set.mem_ofPred_eq, hiff i]; fin_cases i <;> decide]; simp
  · rw [show {i : Fin 3 | ((cubeDiagLine 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (cubeBlueLine i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty} = ({1, 2} : Set (Fin 3)) by
      ext i; simp only [Set.mem_ofPred_eq, hiff i]; fin_cases i <;> decide]; simp

/-- A line $\ell'$ is an $\varepsilon$-perturbation of a line $\ell$ through the origin with unit
direction vector $u$ if $\mathrm{dist}(0, \ell') < \varepsilon$ and $\ell'$ admits a unit direction
vector $u'$ with $\langle u, u' \rangle > 1 - \varepsilon$. -/
def IsEpsPerturbation (ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (0 : EuclideanSpace ℝ (Fin 3)) ∈ ℓ ∧ ‖u‖ = 1 ∧
    ℓ.toAffineSubspace.direction = (ℝ ∙ u) ∧
    ptLineDist 0 ℓ' < ε ∧
    ∃ u' : EuclideanSpace ℝ (Fin 3), ‖u'‖ = 1 ∧
      ℓ'.toAffineSubspace.direction = (ℝ ∙ u') ∧ 1 - ε < ⟪u, u'⟫_ℝ

/-- Definitional unfolding of `IsEpsPerturbation`. -/
theorem isEpsPerturbation_def (ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3))) :
    IsEpsPerturbation ℓ u ε ℓ' =
      ((0 : EuclideanSpace ℝ (Fin 3)) ∈ ℓ ∧ ‖u‖ = 1 ∧
        ℓ.toAffineSubspace.direction = (ℝ ∙ u) ∧
        ptLineDist 0 ℓ' < ε ∧
        ∃ u' : EuclideanSpace ℝ (Fin 3), ‖u'‖ = 1 ∧
          ℓ'.toAffineSubspace.direction = (ℝ ∙ u') ∧ 1 - ε < ⟪u, u'⟫_ℝ) := by rfl

/-- Characterization of `IsEpsPerturbation`. -/
@[simp, grind =] theorem isEpsPerturbation_iff (ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3))) :
    IsEpsPerturbation ℓ u ε ℓ' ↔
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ ℓ ∧ ‖u‖ = 1 ∧
        ℓ.toAffineSubspace.direction = (ℝ ∙ u) ∧
        ptLineDist 0 ℓ' < ε ∧
        ∃ u' : EuclideanSpace ℝ (Fin 3), ‖u'‖ = 1 ∧
          ℓ'.toAffineSubspace.direction = (ℝ ∙ u') ∧ 1 - ε < ⟪u, u'⟫_ℝ := by rfl

/-- Every line $\ell$ through the origin with unit direction vector $u$ is an
$\varepsilon$-perturbation of itself for any $\varepsilon > 0$. -/
theorem isEpsPerturbation_self {ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ℓ) (hu : ‖u‖ = 1)
    (hdir : ℓ.toAffineSubspace.direction = (ℝ ∙ u)) (hε : 0 < ε) :
    IsEpsPerturbation ℓ u ε ℓ := by
  refine ⟨h0, hu, hdir, ?_, u, hu, hdir, ?_⟩
  · rwa [(ptLineDist_eq_zero_iff 0 ℓ).mpr h0]
  · rw [real_inner_self_eq_norm_sq, hu, one_pow]
    linarith

end DiagonalsAndPerturbations

section SkewProjection

private lemma finrank_orthPlane {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    Module.finrank ℝ ↥(ℝ ∙ u)ᗮ = 2 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h
  omega

private noncomputable def skewProj (u u' : EuclideanSpace ℝ (Fin 3)) (h : ⟪u, u'⟫_ℝ ≠ 0) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ↥(ℝ ∙ u)ᗮ where
  toFun v := ⟨v - (⟪u, v⟫_ℝ / ⟪u, u'⟫_ℝ) • u',
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ h, sub_self]⟩
  map_add' x y := by
    ext1; simp only [Submodule.coe_add, inner_add_right, add_div, add_smul]; abel
  map_smul' c x := by
    ext1; simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, inner_smul_right, smul_sub]
    rw [mul_div_assoc, mul_smul]

private lemma skewProj_coe (u u' : EuclideanSpace ℝ (Fin 3)) (h : ⟪u, u'⟫_ℝ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (skewProj u u' h v : EuclideanSpace ℝ (Fin 3)) = v - (⟪u, v⟫_ℝ / ⟪u, u'⟫_ℝ) • u' := rfl

private lemma skewProj_self_apply {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    have h : ⟪u, u⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    (skewProj u u h v : EuclideanSpace ℝ (Fin 3)) = v - ⟪u, v⟫_ℝ • u := by
  intro h
  rw [skewProj_coe, real_inner_self_eq_norm_sq, hu, one_pow, div_one]

private lemma skewProj_eq_starProjection {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    have h : ⟪u, u⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    ∀ v : EuclideanSpace ℝ (Fin 3), skewProj u u h v = (ℝ ∙ u)ᗮ.starProjection v := by
  intro h v
  rw [skewProj_self_apply hu v, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, hu, one_pow, RCLike.ofReal_one, div_one]

private lemma norm_skewProj_sub_self_le {u u' : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hhalf : (1 / 2 : ℝ) < ⟪u, u'⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    have h0 : ⟪u, u⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    ‖skewProj u u' (by linarith) v - skewProj u u h0 v‖ ≤ 4 * ‖u' - u‖ * ‖v‖ := by
  intro h0
  have hu'u : ⟪u, u'⟫_ℝ ≠ 0 := by linarith
  have h1 : 1 - ⟪u, u'⟫_ℝ ≤ ‖u' - u‖ := by
    have hsub : 1 - ⟪u, u'⟫_ℝ = ⟪u, u - u'⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hsub]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm u (u - u')).trans
      (by rw [hu, one_mul, norm_sub_rev]))
  have h2 : |1 / ⟪u, u'⟫_ℝ - 1| ≤ 2 * ‖u' - u‖ := by
    have hpos : 0 < ⟪u, u'⟫_ℝ := by linarith
    have hle1 : ⟪u, u'⟫_ℝ ≤ 1 := (le_abs_self _).trans ((abs_real_inner_le_norm u u').trans
      (by rw [hu, hu', one_mul]))
    rw [show 1 / ⟪u, u'⟫_ℝ - 1 = (1 - ⟪u, u'⟫_ℝ) / ⟪u, u'⟫_ℝ by field_simp [hu'u],
      abs_of_nonneg (div_nonneg (by linarith) hpos.le), div_le_iff₀ hpos]
    nlinarith
  have hdiff : (skewProj u u' hu'u v : EuclideanSpace ℝ (Fin 3)) -
      (skewProj u u h0 v : EuclideanSpace ℝ (Fin 3)) =
      -(⟪u, v⟫_ℝ * (1 / ⟪u, u'⟫_ℝ - 1)) • u' - ⟪u, v⟫_ℝ • (u' - u) := by
    rw [skewProj_coe, skewProj_self_apply hu v, div_eq_mul_one_div, mul_sub, mul_one,
      neg_smul, sub_smul, smul_sub]
    abel
  change ‖(skewProj u u' hu'u v : EuclideanSpace ℝ (Fin 3)) -
    (skewProj u u h0 v : EuclideanSpace ℝ (Fin 3))‖ ≤ _
  rw [hdiff]
  have huv : |⟪u, v⟫_ℝ| ≤ ‖v‖ := (abs_real_inner_le_norm u v).trans (by rw [hu, one_mul])
  calc ‖-(⟪u, v⟫_ℝ * (1 / ⟪u, u'⟫_ℝ - 1)) • u' - ⟪u, v⟫_ℝ • (u' - u)‖
      ≤ ‖-(⟪u, v⟫_ℝ * (1 / ⟪u, u'⟫_ℝ - 1)) • u'‖ + ‖⟪u, v⟫_ℝ • (u' - u)‖ := norm_sub_le _ _
    _ = |⟪u, v⟫_ℝ| * |1 / ⟪u, u'⟫_ℝ - 1| + |⟪u, v⟫_ℝ| * ‖u' - u‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, hu',
          mul_one]
    _ ≤ ‖v‖ * (2 * ‖u' - u‖) + ‖v‖ * ‖u' - u‖ := by
        gcongr
    _ ≤ 4 * ‖u' - u‖ * ‖v‖ := by nlinarith [norm_nonneg (u' - u), norm_nonneg v]

private lemma norm_skewProj_le {u u' : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hhalf : (1 / 2 : ℝ) < ⟪u, u'⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖skewProj u u' (by linarith) v‖ ≤ 3 * ‖v‖ := by
  have hu'u : ⟪u, u'⟫_ℝ ≠ 0 := by linarith
  have hpos : 0 < ⟪u, u'⟫_ℝ := by linarith
  change ‖(skewProj u u' hu'u v : EuclideanSpace ℝ (Fin 3))‖ ≤ 3 * ‖v‖
  rw [skewProj_coe]
  have huv : |⟪u, v⟫_ℝ| ≤ ‖v‖ := (abs_real_inner_le_norm u v).trans (by rw [hu, one_mul])
  have hdiv : |⟪u, v⟫_ℝ / ⟪u, u'⟫_ℝ| ≤ 2 * ‖v‖ := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [norm_nonneg v]
  calc ‖v - (⟪u, v⟫_ℝ / ⟪u, u'⟫_ℝ) • u'‖
      ≤ ‖v‖ + ‖(⟪u, v⟫_ℝ / ⟪u, u'⟫_ℝ) • u'‖ := norm_sub_le _ _
    _ = ‖v‖ + |⟪u, v⟫_ℝ / ⟪u, u'⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hu', mul_one]
    _ ≤ 3 * ‖v‖ := by linarith

private lemma skewProj_eq_skewProj_of_mem_line {u u' : EuclideanSpace ℝ (Fin 3)}
    (hu'u : ⟪u, u'⟫_ℝ ≠ 0) {ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3))}
    (hdir : ℓ'.toAffineSubspace.direction = (ℝ ∙ u'))
    {p z : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ℓ') :
    z ∈ ℓ' ↔ skewProj u u' hu'u z = skewProj u u' hu'u p := by
  rw [AffineLine.mem_iff_sub_mem_direction hp, hdir, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun heq ↦ ?_⟩
  · ext1
    have hz : z = p + t • u' := by rw [ht]; abel
    rw [hz, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      skewProj_coe u u' _ u', div_self hu'u, one_smul, sub_self, smul_zero, add_zero]
  · refine ⟨(⟪u, z⟫_ℝ - ⟪u, p⟫_ℝ) / ⟪u, u'⟫_ℝ, ?_⟩
    have hval := congrArg Subtype.val heq
    rw [skewProj_coe, skewProj_coe] at hval
    rw [sub_div, sub_smul]
    calc (⟪u, z⟫_ℝ / ⟪u, u'⟫_ℝ) • u' - (⟪u, p⟫_ℝ / ⟪u, u'⟫_ℝ) • u'
        = z - (z - (⟪u, z⟫_ℝ / ⟪u, u'⟫_ℝ) • u') - (p - (p - (⟪u, p⟫_ℝ / ⟪u, u'⟫_ℝ) • u')) := by
          abel
      _ = z - p := by rw [hval]; abel

private lemma exists_mem_line_inter_intrinsicInterior_of_skewProj
    {u u' : EuclideanSpace ℝ (Fin 3)} (hu'u : ⟪u, u'⟫_ℝ ≠ 0)
    {ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3))}
    (hdir : ℓ'.toAffineSubspace.direction = (ℝ ∙ u'))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ℓ')
    {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (haff : AffineIndependent ℝ (fun i ↦ skewProj u u' hu'u (v i)))
    (hint : skewProj u u' hu'u p ∈
      interior (convexHull ℝ (Set.range fun i ↦ skewProj u u' hu'u (v i)))) :
    ((ℓ' : Set (EuclideanSpace ℝ (Fin 3))) ∩
      intrinsicInterior ℝ (convexHull ℝ (Set.range v))).Nonempty := by
  have hmem_ii : skewProj u u' hu'u p ∈
      intrinsicInterior ℝ (convexHull ℝ (Set.range fun i ↦ skewProj u u' hu'u (v i))) :=
    interior_subset_intrinsicInterior hint
  obtain ⟨w, hw_pos, hw_sum, hw_comb⟩ :=
    (haff.mem_intrinsicInterior_convexHull_iff).mp hmem_ii
  have haff_v : AffineIndependent ℝ v :=
    AffineIndependent.of_comp (skewProj u u' hu'u).toAffineMap haff
  let z : EuclideanSpace ℝ (Fin 3) := Finset.univ.affineCombination ℝ v w
  refine ⟨z, ?_, (haff_v.mem_intrinsicInterior_convexHull_iff).mpr ⟨w, hw_pos, hw_sum, rfl⟩⟩
  rw [SetLike.mem_coe, skewProj_eq_skewProj_of_mem_line hu'u hdir hp]
  have hz_eq : z = ∑ i : Fin 3, w i • v i :=
    Finset.affineCombination_eq_linear_combination Finset.univ v w hw_sum
  have hp_eq : ∑ i : Fin 3, w i • skewProj u u' hu'u (v i) = skewProj u u' hu'u p := by
    rwa [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw_sum] at hw_comb
  rw [hz_eq, map_sum]
  simpa only [map_smul] using hp_eq

end SkewProjection

section RayProjectionAndStability

private def RayTriplePerturbStable (b d : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ δ > 0, ∀ (b' d' : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3)))
    (p₀ u' : EuclideanSpace ℝ (Fin 3)),
    (∀ i, ‖b' i - b i‖ < δ ∧ ‖d' i - d i‖ < δ) →
    p₀ ∈ ℓ' → ‖p₀‖ < δ →
    ‖u'‖ = 1 → ℓ'.toAffineSubspace.direction = (ℝ ∙ u') → ‖u' - u‖ < δ →
    ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (∀ i, ∃ t : ℝ, 0 ≤ t ∧ v i = b' i + t • d' i) →
      ((ℓ' : Set (EuclideanSpace ℝ (Fin 3))) ∩
        intrinsicInterior ℝ (convexHull ℝ (Set.range v))).Nonempty

private lemma rayTriplePerturbStable_of_proj {b d : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    {r : Fin 3 → PlanarRay ↥(ℝ ∙ u)ᗮ}
    (hbase : ∀ i, (r i).base = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (b i))
    (hdir : ∀ i, (r i).dir = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (d i))
    (hr : SeparatedTriple r)
    (h0 : (0 : ↥(ℝ ∙ u)ᗮ) ∈ interior (jointRegion r)) :
    RayTriplePerturbStable b d u := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hd_plane : Module.finrank ℝ ↥(ℝ ∙ u)ᗮ = 2 := finrank_orthPlane hu_ne
  obtain ⟨ρ, hρ, η_ray, hη_ray, hstab⟩ :=
    exists_perturbation_ball_subset_jointRegion hr hd_plane h0
  let M : ℝ := 1 + ∑ i : Fin 3, (‖b i‖ + ‖d i‖)
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      add_nonneg (norm_nonneg (b i)) (norm_nonneg (d i))]
  have hb_le (i : Fin 3) : ‖b i‖ ≤ M := by
    have hsum : ‖b i‖ + ‖d i‖ ≤ ∑ j : Fin 3, (‖b j‖ + ‖d j‖) :=
      Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i)
    dsimp [M]; linarith [norm_nonneg (d i)]
  have hd_le (i : Fin 3) : ‖d i‖ ≤ M := by
    have hsum : ‖b i‖ + ‖d i‖ ≤ ∑ j : Fin 3, (‖b j‖ + ‖d j‖) :=
      Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i)
    dsimp [M]; linarith [norm_nonneg (b i)]
  let η_dir : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 ↦ ‖(r i).dir‖)
  have hη_dir : 0 < η_dir := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ norm_pos_iff.mpr (r i).dir_ne_zero
  let η : ℝ := min η_ray η_dir
  have hη : 0 < η := lt_min hη_ray hη_dir
  let δ : ℝ := min 1 (min (ρ / 4) (min (η / 6) (η / (8 * M))))
  have hδ : 0 < δ := by
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨δ, hδ, fun b' d' ℓ' p₀ u' hbd hp₀ hp₀_norm hu' hℓ'_dir hu'_dist v hv ↦ ?_⟩
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδρ : δ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη6 : δ ≤ η / 6 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδηM : δ ≤ η / (8 * M) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhalf : (1 / 2 : ℝ) < ⟪u, u'⟫_ℝ := by
    have hlt1 : ‖u' - u‖ < 1 := hu'_dist.trans_le hδ1
    have hsq : ‖u' - u‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u' - u)]
    rw [norm_sub_sq_real, hu', hu, real_inner_comm u u'] at hsq
    linarith
  have hu'u : ⟪u, u'⟫_ℝ ≠ 0 := by linarith
  have h0_inner : ⟪u, u⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  let P' := skewProj u u' hu'u
  let P := skewProj u u h0_inner
  have hP_eq (w : EuclideanSpace ℝ (Fin 3)) : P w = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto w :=
    Subtype.ext (skewProj_eq_starProjection hu w)
  have hP'_approx (w w₀ : EuclideanSpace ℝ (Fin 3)) (hw : ‖w - w₀‖ < δ) (hw₀ : ‖w₀‖ ≤ M) :
      ‖P' w - (ℝ ∙ u)ᗮ.orthogonalProjectionOnto w₀‖ < η := by
    rw [← hP_eq w₀, show P' w - P w₀ = P' (w - w₀) + (P' w₀ - P w₀) by rw [map_sub]; abel]
    have h1 : ‖P' (w - w₀)‖ ≤ 3 * ‖w - w₀‖ := norm_skewProj_le hu hu' hhalf (w - w₀)
    have h2 : ‖P' w₀ - P w₀‖ ≤ 4 * ‖u' - u‖ * ‖w₀‖ :=
      norm_skewProj_sub_self_le hu hu' hhalf w₀
    have h3 : 3 * ‖w - w₀‖ < η / 2 := by linarith
    have h4 : 4 * ‖u' - u‖ * ‖w₀‖ < η / 2 := by
      have hltM : ‖u' - u‖ * (8 * M) < η :=
        (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hM_pos)).mp (hu'_dist.trans_le hδηM)
      nlinarith [norm_nonneg w₀, norm_nonneg (u' - u)]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hdir'_ne (i : Fin 3) : P' (d' i) ≠ 0 := fun hzero ↦ by
    have hlt := hP'_approx (d' i) (d i) (hbd i).2 (hd_le i)
    rw [hzero, zero_sub, norm_neg, ← hdir i] at hlt
    have hle1 : η ≤ η_dir := min_le_right _ _
    have hle2 : η_dir ≤ ‖(r i).dir‖ := Finset.inf'_le _ (Finset.mem_univ i)
    linarith
  let r' : Fin 3 → PlanarRay ↥(ℝ ∙ u)ᗮ := fun i ↦ ⟨P' (b' i), P' (d' i), hdir'_ne i⟩
  have hr'_dist : ∀ i, dist (r' i).base (r i).base < η_ray ∧ dist (r' i).dir (r i).dir < η_ray :=
    fun i ↦ by
      have hle : η ≤ η_ray := min_le_left _ _
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, hbase i]
        exact (hP'_approx (b' i) (b i) (hbd i).1 (hb_le i)).trans_le hle
      · rw [dist_eq_norm, hdir i]
        exact (hP'_approx (d' i) (d i) (hbd i).2 (hd_le i)).trans_le hle
  obtain ⟨hr'_sep, hball_sub⟩ := hstab r' hr'_dist
  have hp₀_proj : P' p₀ ∈ interior (jointRegion r') := by
    refine interior_maximal hball_sub Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hle := norm_skewProj_le hu hu' hhalf p₀
    linarith [hp₀_norm.trans_le hδρ]
  have hv_mem : ∀ i, P' (v i) ∈ (r' i : Set ↥(ℝ ∙ u)ᗮ) := fun i ↦ by
    obtain ⟨t, ht, hv_eq⟩ := hv i
    rw [hv_eq, map_add, map_smul]
    exact (r' i).add_smul_mem ht
  exact exists_mem_line_inter_intrinsicInterior_of_skewProj hu'u hℓ'_dir hp₀
    (affineIndependent_of_mem_ray hr'_sep hv_mem)
    (interior_jointRegion_subset_interior_spannedTriangle hr'_sep hd_plane hp₀_proj hv_mem)

private lemma rayTriplePerturbStable_perm {b d : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} (π : Equiv.Perm (Fin 3))
    (h : RayTriplePerturbStable (b ∘ π) (d ∘ π) u) :
    RayTriplePerturbStable b d u := by
  obtain ⟨δ, hδ, hprop⟩ := h
  refine ⟨δ, hδ, fun b' d' ℓ' p₀ u' hbd hp₀ hp₀_norm hu' hdir hu'_dist v hv ↦ ?_⟩
  have hne := hprop (b' ∘ π) (d' ∘ π) ℓ' p₀ u' (fun i ↦ hbd (π i)) hp₀ hp₀_norm hu' hdir
    hu'_dist (v ∘ π) (fun i ↦ hv (π i))
  have hrng : Set.range (v ∘ π) = Set.range v := by
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩⟩
  rwa [hrng] at hne

private lemma rayTriplePerturbStable_neg_dir {b d : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} (h : RayTriplePerturbStable b d (-u)) :
    RayTriplePerturbStable b d u := by
  obtain ⟨δ, hδ, hprop⟩ := h
  refine ⟨δ, hδ, fun b' d' ℓ' p₀ u' hbd hp₀ hp₀_norm hu' hdir hu'_dist v hv ↦ ?_⟩
  have hspan : (ℝ ∙ -u') = (ℝ ∙ u') := by
    ext x; simp only [Submodule.mem_span_singleton]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by rw [← ht, neg_smul, smul_neg]⟩,
      fun ⟨t, ht⟩ ↦ ⟨-t, by rw [← ht, neg_smul, smul_neg, neg_neg]⟩⟩
  refine hprop b' d' ℓ' p₀ (-u') hbd hp₀ hp₀_norm (by rw [norm_neg, hu'])
    (by rw [hspan, hdir]) ?_ v hv
  rwa [show -u' - -u = -(u' - u) by abel, norm_neg]

private lemma rayTriplePerturbStable_isometry {b d : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)}
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : RayTriplePerturbStable (f ∘ b) (f ∘ d) (f u)) :
    RayTriplePerturbStable b d u := by
  obtain ⟨δ, hδ, hprop⟩ := h
  refine ⟨δ, hδ, fun b' d' ℓ' p₀ u' hbd hp₀ hp₀_norm hu' hdir hu'_dist v hv ↦ ?_⟩
  have hu'_ne : u' ≠ 0 := norm_ne_zero_iff.mp (by rw [hu']; norm_num)
  have hfu'_ne : f u' ≠ 0 := norm_ne_zero_iff.mp (by rw [f.norm_map, hu']; norm_num)
  let ℓ'' := AffineLine.mkLine (f p₀) (f u') hfu'_ne
  have hbd' : ∀ i, ‖(f ∘ b') i - (f ∘ b) i‖ < δ ∧ ‖(f ∘ d') i - (f ∘ d) i‖ < δ := fun i ↦ by
    simp only [Function.comp_apply, ← map_sub, f.norm_map]
    exact hbd i
  have hv' : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ (f ∘ v) i = (f ∘ b') i + t • (f ∘ d') i := fun i ↦ by
    obtain ⟨t, ht, hvi⟩ := hv i
    exact ⟨t, ht, by simp only [Function.comp_apply, hvi, map_add, map_smul]⟩
  obtain ⟨z, hz_line, hz_ii⟩ := hprop (f ∘ b') (f ∘ d') ℓ'' (f p₀) (f u') hbd'
    (AffineLine.self_mem_mkLine _ _ _) (by rw [f.norm_map]; exact hp₀_norm)
    (by rw [f.norm_map]; exact hu') (AffineLine.direction_mkLine _ _ _)
    (by rw [← map_sub, f.norm_map]; exact hu'_dist) (f ∘ v) hv'
  refine ⟨f.symm z, ?_, ?_⟩
  · rw [SetLike.mem_coe, AffineLine.eq_mkLine_of_mem_of_direction_eq hp₀ hu'_ne hdir,
      AffineLine.mem_mkLine_iff]
    obtain ⟨t, ht⟩ := (AffineLine.mem_mkLine_iff z (f p₀) (f u') hfu'_ne).mp hz_line
    exact ⟨t, by rw [ht, map_add, map_smul, f.symm_apply_apply, f.symm_apply_apply]⟩
  · have himg : convexHull ℝ (Set.range (f ∘ v)) = f '' convexHull ℝ (Set.range v) := by
      have hlin := f.toLinearMap.image_convexHull (Set.range v)
      change f '' convexHull ℝ (Set.range v) = convexHull ℝ (f '' Set.range v) at hlin
      rw [Set.range_comp, ← hlin]
    rw [himg] at hz_ii
    change z ∈ intrinsicInterior ℝ (f.toLinearEquiv.toAffineEquiv '' convexHull ℝ (Set.range v))
      at hz_ii
    rw [AffineEquiv.intrinsicInterior_image] at hz_ii
    obtain ⟨w, hw, rfl⟩ := hz_ii
    simpa using hw

end RayProjectionAndStability

section BaseProjectionsAndSymmetries

private def signReal (s : Bool) : ℝ := if s then 1 else -1

private def cubeRayBase (σ : Fin 3 → Bool) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  cubeBluePt i (2 * signReal (σ i))

private def cubeRayDir (σ : Fin 3 → Bool) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  signReal (σ i) • cubeBlueDir i

private lemma coe_orthProj_cubeDiagUnitDir (j : Fin 4)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (((ℝ ∙ cubeDiagUnitDir j)ᗮ.orthogonalProjectionOnto v :
      ↥(ℝ ∙ cubeDiagUnitDir j)ᗮ) : EuclideanSpace ℝ (Fin 3)) =
      v - ((∑ k : Fin 3, cubeDiagVec j k * v k) / 3) • cubeDiagVec j := by
  have hu : ‖cubeDiagUnitDir j‖ = 1 := norm_cubeDiagUnitDir j
  change (ℝ ∙ cubeDiagUnitDir j)ᗮ.starProjection v = _
  rw [← skewProj_eq_starProjection hu v, skewProj_self_apply hu v, cubeDiagUnitDir_def,
    real_inner_smul_left, smul_smul, PiLp.inner_apply]
  congr 2
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs]; linarith
  have hsum : (∑ x : Fin 3, inner ℝ (cubeDiagVec j x) (v x)) =
      ∑ k : Fin 3, cubeDiagVec j k * v k :=
    Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hsum]
  calc (Real.sqrt 3)⁻¹ * (∑ k : Fin 3, cubeDiagVec j k * v k) * (Real.sqrt 3)⁻¹
      = ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) * ∑ k : Fin 3, cubeDiagVec j k * v k := by ring
    _ = (∑ k : Fin 3, cubeDiagVec j k * v k) / 3 := by rw [hsq]; ring

private lemma sum_coord_mem_orthPlane (j : Fin 4) (y : ↥(ℝ ∙ cubeDiagUnitDir j)ᗮ) :
    ∑ k : Fin 3, cubeDiagVec j k * (y : EuclideanSpace ℝ (Fin 3)) k = 0 := by
  let v : EuclideanSpace ℝ (Fin 3) := y.1
  have h0 : ⟪cubeDiagUnitDir j, v⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  rw [cubeDiagUnitDir_def, real_inner_smul_left] at h0
  have hs : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h1 := (mul_eq_zero.mp h0).resolve_left hs
  rw [PiLp.inner_apply] at h1
  simpa [v, mul_comm] using h1

private lemma signReal_ne_zero (b : Bool) : signReal b ≠ 0 := by
  cases b <;> simp [signReal]

private lemma neg_signReal (b : Bool) : -signReal b = signReal (!b) := by
  cases b <;> simp [signReal]

private lemma orthProj_cubeRayDir_ne_zero (j : Fin 4) (σ : Fin 3 → Bool) (i : Fin 3) :
    (ℝ ∙ cubeDiagUnitDir j)ᗮ.orthogonalProjectionOnto (cubeRayDir σ i) ≠ 0 := by
  rw [cubeRayDir, map_smul, smul_ne_zero_iff]
  refine ⟨signReal_ne_zero (σ i), fun hzero ↦ ?_⟩
  have hi := congrArg (fun z : ↥(ℝ ∙ cubeDiagUnitDir j)ᗮ ↦
    (z : EuclideanSpace ℝ (Fin 3)) i) hzero
  simp only [Submodule.coe_zero, PiLp.zero_apply, coe_orthProj_cubeDiagUnitDir,
    Fin.sum_univ_three] at hi
  fin_cases j <;> fin_cases i <;> simp [cubeBlueDir, cubeDiagVec] at hi <;> norm_num at hi

private noncomputable def projCubeRay (j : Fin 4) (σ : Fin 3 → Bool) (i : Fin 3) :
    PlanarRay ↥(ℝ ∙ cubeDiagUnitDir j)ᗮ where
  base := (ℝ ∙ cubeDiagUnitDir j)ᗮ.orthogonalProjectionOnto (cubeRayBase σ i)
  dir := (ℝ ∙ cubeDiagUnitDir j)ᗮ.orthogonalProjectionOnto (cubeRayDir σ i)
  dir_ne_zero := orthProj_cubeRayDir_ne_zero j σ i

private lemma coe_projCubeRay_base (j : Fin 4) (σ : Fin 3 → Bool) (i : Fin 3) :
    ((projCubeRay j σ i).base : EuclideanSpace ℝ (Fin 3)) =
      cubeRayBase σ i -
        ((∑ k : Fin 3, cubeDiagVec j k * cubeRayBase σ i k) / 3) • cubeDiagVec j :=
  coe_orthProj_cubeDiagUnitDir j (cubeRayBase σ i)

private lemma coe_projCubeRay_dir (j : Fin 4) (σ : Fin 3 → Bool) (i : Fin 3) :
    ((projCubeRay j σ i).dir : EuclideanSpace ℝ (Fin 3)) =
      cubeRayDir σ i -
        ((∑ k : Fin 3, cubeDiagVec j k * cubeRayDir σ i k) / 3) • cubeDiagVec j :=
  coe_orthProj_cubeDiagUnitDir j (cubeRayDir σ i)

private lemma det_coord_eq_zero_of_collinear {W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    {ℓ : AffineSubspace ℝ ↥W} (hℓ : Module.finrank ℝ ℓ.direction = 1)
    {p₀ p₁ p₂ : ↥W} (hp₀ : p₀ ∈ ℓ) (hp₁ : p₁ ∈ ℓ) (hp₂ : p₂ ∈ ℓ)
    (a b : Fin 3) :
    ((p₁ : EuclideanSpace ℝ (Fin 3)) a - (p₀ : EuclideanSpace ℝ (Fin 3)) a) *
      ((p₂ : EuclideanSpace ℝ (Fin 3)) b - (p₀ : EuclideanSpace ℝ (Fin 3)) b) -
    ((p₁ : EuclideanSpace ℝ (Fin 3)) b - (p₀ : EuclideanSpace ℝ (Fin 3)) b) *
      ((p₂ : EuclideanSpace ℝ (Fin 3)) a - (p₀ : EuclideanSpace ℝ (Fin 3)) a) = 0 := by
  have hne : ℓ.direction ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hℓ; norm_num at hℓ
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hℓ hw_mem hw_ne
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ AffineSubspace.vsub_mem_direction hp₁ hp₀)
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ AffineSubspace.vsub_mem_direction hp₂ hp₀)
  have h1a := congrArg (fun z : ↥W ↦ (z : EuclideanSpace ℝ (Fin 3)) a) hc₁
  have h1b := congrArg (fun z : ↥W ↦ (z : EuclideanSpace ℝ (Fin 3)) b) hc₁
  have h2a := congrArg (fun z : ↥W ↦ (z : EuclideanSpace ℝ (Fin 3)) a) hc₂
  have h2b := congrArg (fun z : ↥W ↦ (z : EuclideanSpace ℝ (Fin 3)) b) hc₂
  simp only [vsub_eq_sub, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1a h1b h2a h2b
  rw [← h1a, ← h1b, ← h2a, ← h2b]
  ring

private lemma add_smul_mem_oppSide {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : Fin 3 → PlanarRay E) (i : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • (r (i + 1)).base + s • (r (i + 2)).base ∈ oppSide r i :=
  convex_oppSide r i
    (subset_convexHull ℝ _ ⟨i + 1, by fin_cases i <;> decide, rfl⟩)
    (subset_convexHull ℝ _ ⟨i + 2, by fin_cases i <;> decide, rfl⟩)
    (by linarith) hs0 (by ring)

private lemma separatedTriple_projCubeRay_pos :
    SeparatedTriple (projCubeRay 0 ![true, true, true]) := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 := congrArg (fun z : ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ ↦
      (z : EuclideanSpace ℝ (Fin 3)) 0) hc
    have h1 := congrArg (fun z : ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ ↦
      (z : EuclideanSpace ℝ (Fin 3)) 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      coe_projCubeRay_dir, Fin.sum_univ_three] at h0 h1
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      have hc0 : c 0 = 0 := by
        simp [cubeRayDir, signReal, cubeBlueDir, cubeDiagVec] at h0 h1; linarith
      have hc1 : c 1 = 0 := by
        simp [cubeRayDir, signReal, cubeBlueDir, cubeDiagVec] at h0 h1; linarith
      fin_cases k <;> assumption
  · rintro ⟨ℓ, hℓ, hhit⟩
    obtain ⟨p₀, hp₀ℓ, hp₀r⟩ := hhit 0; obtain ⟨t₀, ht₀, hp₀_eq⟩ := mem_planarRay_coe.mp hp₀r
    obtain ⟨p₁, hp₁ℓ, hp₁r⟩ := hhit 1; obtain ⟨t₁, ht₁, hp₁_eq⟩ := mem_planarRay_coe.mp hp₁r
    obtain ⟨p₂, hp₂ℓ, hp₂r⟩ := hhit 2; obtain ⟨t₂, ht₂, hp₂_eq⟩ := mem_planarRay_coe.mp hp₂r
    have hdet := det_coord_eq_zero_of_collinear hℓ hp₀ℓ hp₁ℓ hp₂ℓ 0 1
    have hdet' : 7 + (4 / 3) * (t₀ + t₁ + t₂) +
        (1 / 3) * (t₀ * t₁ + t₀ * t₂ + t₁ * t₂) = 0 := by
      rw [← hdet, hp₀_eq, hp₁_eq, hp₂_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
        coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
      simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
        signReal]
      ring
    have hpos : 0 < 7 + (4 / 3) * (t₀ + t₁ + t₂) +
        (1 / 3) * (t₀ * t₁ + t₀ * t₂ + t₁ * t₂) := by positivity
    linarith

private lemma zero_mem_interior_jointRegion_projCubeRay_pos :
    (0 : ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ) ∈
      interior (jointRegion (projCubeRay 0 ![true, true, true])) := by
  have hball : Metric.ball (0 : ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ) (1 / 10 : ℝ) ⊆
      jointRegion (projCubeRay 0 ![true, true, true]) :=
    fun y hy ↦ by
      have hnorm : ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1 / 10 := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hy0 := abs_lt.mp ((PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 3)) 0).trans_lt hnorm)
      have hy1 := abs_lt.mp ((PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 3)) 1).trans_lt hnorm)
      have hy2 := abs_lt.mp ((PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 3)) 2).trans_lt hnorm)
      have hsum : (y : EuclideanSpace ℝ (Fin 3)) 0 + (y : EuclideanSpace ℝ (Fin 3)) 1 +
          (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have hs := sum_coord_mem_orthPlane 0 y
        simpa [Fin.sum_univ_three, cubeDiagVec] using hs
      let y₀ := (y : EuclideanSpace ℝ (Fin 3)) 0
      let y₁ := (y : EuclideanSpace ℝ (Fin 3)) 1
      let y₂ := (y : EuclideanSpace ℝ (Fin 3)) 2
      rw [mem_jointRegion_iff]; intro i; fin_cases i
      · let s := (1 - y₀ - 2 * y₁) / 4; let t := (7 + 9 * y₀ + 6 * y₁) / 4
        refine ⟨(1 - s) • (projCubeRay 0 ![true, true, true] 1).base +
            s • (projCubeRay 0 ![true, true, true] 2).base,
          add_smul_mem_oppSide (projCubeRay 0 ![true, true, true]) 0
            (by dsimp [s, y₀, y₁]; linarith) (by dsimp [s, y₀, y₁]; linarith),
          t, by dsimp [t, y₀, y₁]; linarith, Subtype.ext ?_⟩
        ext k; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
        fin_cases k <;>
          simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
            signReal, s, t, y₀, y₁] <;> linarith
      · let s := (1 - y₁ - 2 * y₂) / 4; let t := (7 + 9 * y₁ + 6 * y₂) / 4
        refine ⟨(1 - s) • (projCubeRay 0 ![true, true, true] 2).base +
            s • (projCubeRay 0 ![true, true, true] 0).base,
          add_smul_mem_oppSide (projCubeRay 0 ![true, true, true]) 1
            (by dsimp [s, y₁, y₂]; linarith) (by dsimp [s, y₁, y₂]; linarith),
          t, by dsimp [t, y₁, y₂]; linarith, Subtype.ext ?_⟩
        ext k; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
        fin_cases k <;>
          simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
            signReal, s, t, y₁, y₂] <;> linarith
      · let s := (1 - y₂ - 2 * y₀) / 4; let t := (7 + 9 * y₂ + 6 * y₀) / 4
        refine ⟨(1 - s) • (projCubeRay 0 ![true, true, true] 0).base +
            s • (projCubeRay 0 ![true, true, true] 1).base,
          add_smul_mem_oppSide (projCubeRay 0 ![true, true, true]) 2
            (by dsimp [s, y₂, y₀]; linarith) (by dsimp [s, y₂, y₀]; linarith),
          t, by dsimp [t, y₂, y₀]; linarith, Subtype.ext ?_⟩
        ext k; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
        fin_cases k <;>
          simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
            signReal, s, t, y₀, y₂] <;> linarith
  exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

private lemma rayTriplePerturbStable_pos :
    RayTriplePerturbStable (cubeRayBase ![true, true, true])
      (cubeRayDir ![true, true, true]) (cubeDiagUnitDir 0) :=
  rayTriplePerturbStable_of_proj (norm_cubeDiagUnitDir 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    separatedTriple_projCubeRay_pos zero_mem_interior_jointRegion_projCubeRay_pos

private lemma separatedTriple_projCubeRay_alt :
    SeparatedTriple (projCubeRay 2 ![true, false, true]) := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 := congrArg (fun z : ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ ↦
      (z : EuclideanSpace ℝ (Fin 3)) 0) hc
    have h2 := congrArg (fun z : ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ ↦
      (z : EuclideanSpace ℝ (Fin 3)) 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      coe_projCubeRay_dir, Fin.sum_univ_three] at h0 h2
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      have hc0 : c 0 = 0 := by
        simp [cubeRayDir, signReal, cubeBlueDir, cubeDiagVec] at h0 h2; linarith
      have hc1 : c 1 = 0 := by
        simp [cubeRayDir, signReal, cubeBlueDir, cubeDiagVec] at h0 h2; linarith
      fin_cases k <;> assumption
  · rintro ⟨ℓ, hℓ, hhit⟩
    obtain ⟨p₀, hp₀ℓ, hp₀r⟩ := hhit 0; obtain ⟨t₀, ht₀, hp₀_eq⟩ := mem_planarRay_coe.mp hp₀r
    obtain ⟨p₁, hp₁ℓ, hp₁r⟩ := hhit 1; obtain ⟨t₁, ht₁, hp₁_eq⟩ := mem_planarRay_coe.mp hp₁r
    obtain ⟨p₂, hp₂ℓ, hp₂r⟩ := hhit 2; obtain ⟨t₂, ht₂, hp₂_eq⟩ := mem_planarRay_coe.mp hp₂r
    have hdet := det_coord_eq_zero_of_collinear hℓ hp₀ℓ hp₁ℓ hp₂ℓ 0 2
    have hdet' : -(3 + (2 / 3) * t₀ + (4 / 3) * t₁ + 2 * t₂ +
        (1 / 3) * (t₀ * t₁ + t₀ * t₂ + t₁ * t₂)) = 0 := by
      rw [← hdet, hp₀_eq, hp₁_eq, hp₂_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
        coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
      simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
        signReal]
      ring
    have hpos : 0 < 3 + (2 / 3) * t₀ + (4 / 3) * t₁ + 2 * t₂ +
        (1 / 3) * (t₀ * t₁ + t₀ * t₂ + t₁ * t₂) := by positivity
    linarith

private lemma zero_mem_interior_jointRegion_projCubeRay_alt :
    (0 : ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ) ∈
      interior (jointRegion (projCubeRay 2 ![true, false, true])) := by
  have hball : Metric.ball (0 : ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ) (1 / 10 : ℝ) ⊆
      jointRegion (projCubeRay 2 ![true, false, true]) :=
    fun y hy ↦ by
      have hnorm : ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1 / 10 := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hy0 := abs_lt.mp ((PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 3)) 0).trans_lt hnorm)
      have hy2 := abs_lt.mp ((PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 3)) 2).trans_lt hnorm)
      have hsum : (y : EuclideanSpace ℝ (Fin 3)) 0 - (y : EuclideanSpace ℝ (Fin 3)) 1 +
          (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have hs := sum_coord_mem_orthPlane 2 y
        simp [Fin.sum_univ_three, cubeDiagVec] at hs
        linarith
      let y₀ := (y : EuclideanSpace ℝ (Fin 3)) 0
      let y₂ := (y : EuclideanSpace ℝ (Fin 3)) 2
      rw [mem_jointRegion_iff]; intro i; fin_cases i
      · let s := (1 + y₀ + 2 * y₂) / 2; let t := (3 + y₀ - 4 * y₂) / 2
        refine ⟨(1 - s) • (projCubeRay 2 ![true, false, true] 1).base +
            s • (projCubeRay 2 ![true, false, true] 2).base,
          add_smul_mem_oppSide (projCubeRay 2 ![true, false, true]) 0
            (by dsimp [s, y₀, y₂]; linarith) (by dsimp [s, y₀, y₂]; linarith),
          t, by dsimp [t, y₀, y₂]; linarith, Subtype.ext ?_⟩
        ext k; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
        fin_cases k <;>
          simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
            signReal, s, t, y₀, y₂] <;> linarith
      · let s := (1 + y₀ - y₂) / 4; let t := (3 - 5 * y₀ - 7 * y₂) / 4
        refine ⟨(1 - s) • (projCubeRay 2 ![true, false, true] 2).base +
            s • (projCubeRay 2 ![true, false, true] 0).base,
          add_smul_mem_oppSide (projCubeRay 2 ![true, false, true]) 1
            (by dsimp [s, y₀, y₂]; linarith) (by dsimp [s, y₀, y₂]; linarith),
          t, by dsimp [t, y₀, y₂]; linarith, Subtype.ext ?_⟩
        ext k; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
        fin_cases k <;>
          simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
            signReal, s, t, y₀, y₂] <;> linarith
      · let s := (3 - 2 * y₀ - y₂) / 6; let t := (3 + 4 * y₀ + 11 * y₂) / 6
        refine ⟨(1 - s) • (projCubeRay 2 ![true, false, true] 0).base +
            s • (projCubeRay 2 ![true, false, true] 1).base,
          add_smul_mem_oppSide (projCubeRay 2 ![true, false, true]) 2
            (by dsimp [s, y₀, y₂]; linarith) (by dsimp [s, y₀, y₂]; linarith),
          t, by dsimp [t, y₀, y₂]; linarith, Subtype.ext ?_⟩
        ext k; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
          coe_projCubeRay_base, coe_projCubeRay_dir, Fin.sum_univ_three]
        fin_cases k <;>
          simp [cubeRayBase, cubeRayDir, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec,
            signReal, s, t, y₀, y₂] <;> linarith
  exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

private lemma rayTriplePerturbStable_alt :
    RayTriplePerturbStable (cubeRayBase ![true, false, true])
      (cubeRayDir ![true, false, true]) (cubeDiagUnitDir 2) :=
  rayTriplePerturbStable_of_proj (norm_cubeDiagUnitDir 2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    separatedTriple_projCubeRay_alt zero_mem_interior_jointRegion_projCubeRay_alt

private def cycPerm : Equiv.Perm (Fin 3) where
  toFun i := i + 2
  invFun i := i + 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def revPerm : Equiv.Perm (Fin 3) where
  toFun i := 2 - i
  invFun i := 2 - i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def cycIso :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ cycPerm

private noncomputable def reflIso :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ revPerm).trans
    (LinearIsometryEquiv.neg ℝ)

private lemma cycIso_apply (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    cycIso v k = v (cycPerm.symm k) := rfl

private lemma reflIso_apply (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    reflIso v k = -v (revPerm.symm k) := rfl

private lemma cycIso_cubeBluePt (i : Fin 3) (t : ℝ) :
    cycIso (cubeBluePt i t) = cubeBluePt (cycPerm i) t := by
  ext k; fin_cases i <;> fin_cases k <;>
    simp [cycIso_apply, cycPerm, cubeBluePt, cubeBlueBase, cubeBlueDir]

private lemma cycIso_cubeBlueDir (i : Fin 3) :
    cycIso (cubeBlueDir i) = cubeBlueDir (cycPerm i) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [cycIso_apply, cycPerm, cubeBlueDir]

private lemma reflIso_cubeBluePt (i : Fin 3) (t : ℝ) :
    reflIso (cubeBluePt i t) = cubeBluePt (revPerm i) (-t) := by
  ext k; fin_cases i <;> fin_cases k <;>
    simp [reflIso_apply, revPerm, cubeBluePt, cubeBlueBase, cubeBlueDir]

private lemma reflIso_cubeBlueDir (i : Fin 3) :
    reflIso (cubeBlueDir i) = -cubeBlueDir (revPerm i) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [reflIso_apply, revPerm, cubeBlueDir]

private lemma rayTriplePerturbStable_of_cyc {σ : Fin 3 → Bool} {j j' : Fin 4}
    (hdiag : cycIso (cubeDiagUnitDir j) = cubeDiagUnitDir j')
    (h : RayTriplePerturbStable (cubeRayBase (σ ∘ cycPerm.symm))
      (cubeRayDir (σ ∘ cycPerm.symm)) (cubeDiagUnitDir j')) :
    RayTriplePerturbStable (cubeRayBase σ) (cubeRayDir σ) (cubeDiagUnitDir j) := by
  refine rayTriplePerturbStable_isometry cycIso ?_
  have hb : cycIso ∘ cubeRayBase σ = cubeRayBase (σ ∘ cycPerm.symm) ∘ cycPerm := by
    ext1 i
    rw [Function.comp_apply, Function.comp_apply, cubeRayBase, cycIso_cubeBluePt, cubeRayBase]
    simp
  have hd : cycIso ∘ cubeRayDir σ = cubeRayDir (σ ∘ cycPerm.symm) ∘ cycPerm := by
    ext1 i; simp [Function.comp_apply, cubeRayDir, map_smul, cycIso_cubeBlueDir]
  rw [hdiag, hb, hd]
  refine rayTriplePerturbStable_perm cycPerm.symm ?_
  convert h using 1 <;> (ext1 i; simp)

private def reflSign (σ : Fin 3 → Bool) : Fin 3 → Bool :=
  fun k ↦ !(σ (revPerm.symm k))

private lemma rayTriplePerturbStable_of_refl {σ : Fin 3 → Bool} {j j' : Fin 4}
    (hdiag : reflIso (cubeDiagUnitDir j) = -cubeDiagUnitDir j')
    (h : RayTriplePerturbStable (cubeRayBase (reflSign σ))
      (cubeRayDir (reflSign σ)) (cubeDiagUnitDir j')) :
    RayTriplePerturbStable (cubeRayBase σ) (cubeRayDir σ) (cubeDiagUnitDir j) := by
  refine rayTriplePerturbStable_isometry reflIso ?_
  have hb : reflIso ∘ cubeRayBase σ = cubeRayBase (reflSign σ) ∘ revPerm := by
    ext1 i
    rw [Function.comp_apply, Function.comp_apply, cubeRayBase, reflIso_cubeBluePt, cubeRayBase]
    simp [reflSign, ← mul_neg, neg_signReal]
  have hd : reflIso ∘ cubeRayDir σ = cubeRayDir (reflSign σ) ∘ revPerm := by
    ext1 i
    simp [Function.comp_apply, cubeRayDir, map_smul, reflIso_cubeBlueDir, reflSign,
      smul_neg, ← neg_smul, neg_signReal]
  rw [hdiag, hb, hd]
  refine rayTriplePerturbStable_neg_dir ?_
  rw [neg_neg]
  refine rayTriplePerturbStable_perm revPerm.symm ?_
  convert h using 1 <;> (ext1 i; simp)

private lemma exists_diag_rayTriplePerturbStable (σ : Fin 3 → Bool) :
    ∃ j : Fin 4,
      RayTriplePerturbStable (cubeRayBase σ) (cubeRayDir σ) (cubeDiagUnitDir j) := by
  have h_ttf : RayTriplePerturbStable (cubeRayBase ![true, true, false])
      (cubeRayDir ![true, true, false]) (cubeDiagUnitDir 1) := by
    refine rayTriplePerturbStable_of_cyc (j' := 2)
      (by ext k; fin_cases k <;> simp [cycIso_apply, cycPerm, cubeDiagUnitDir, cubeDiagVec]) ?_
    convert rayTriplePerturbStable_alt using 2 <;>
      (ext k; fin_cases k <;> rfl)
  have h_ftt : RayTriplePerturbStable (cubeRayBase ![false, true, true])
      (cubeRayDir ![false, true, true]) (cubeDiagUnitDir 3) := by
    refine rayTriplePerturbStable_of_cyc (j' := 1)
      (by ext k; fin_cases k <;> simp [cycIso_apply, cycPerm, cubeDiagUnitDir, cubeDiagVec]) ?_
    convert h_ttf using 2 <;>
      (ext k; fin_cases k <;> rfl)
  have h_fff : RayTriplePerturbStable (cubeRayBase ![false, false, false])
      (cubeRayDir ![false, false, false]) (cubeDiagUnitDir 0) := by
    refine rayTriplePerturbStable_of_refl (j' := 0)
      (by ext k; fin_cases k <;> simp [reflIso_apply, revPerm, cubeDiagUnitDir, cubeDiagVec]) ?_
    convert rayTriplePerturbStable_pos using 2 <;>
      (ext k; fin_cases k <;> rfl)
  have h_ftf : RayTriplePerturbStable (cubeRayBase ![false, true, false])
      (cubeRayDir ![false, true, false]) (cubeDiagUnitDir 2) := by
    refine rayTriplePerturbStable_of_refl (j' := 2)
      (by ext k; fin_cases k <;> simp [reflIso_apply, revPerm, cubeDiagUnitDir, cubeDiagVec]) ?_
    convert rayTriplePerturbStable_alt using 2 <;>
      (ext k; fin_cases k <;> rfl)
  have h_tff : RayTriplePerturbStable (cubeRayBase ![true, false, false])
      (cubeRayDir ![true, false, false]) (cubeDiagUnitDir 3) := by
    refine rayTriplePerturbStable_of_refl (j' := 1)
      (by ext k; fin_cases k <;> simp [reflIso_apply, revPerm, cubeDiagUnitDir, cubeDiagVec]) ?_
    convert h_ttf using 2 <;>
      (ext k; fin_cases k <;> rfl)
  have h_fft : RayTriplePerturbStable (cubeRayBase ![false, false, true])
      (cubeRayDir ![false, false, true]) (cubeDiagUnitDir 1) := by
    refine rayTriplePerturbStable_of_refl (j' := 3)
      (by ext k; fin_cases k <;> simp [reflIso_apply, revPerm, cubeDiagUnitDir, cubeDiagVec]) ?_
    convert h_ftt using 2 <;>
      (ext k; fin_cases k <;> rfl)
  have hσ : σ = ![σ 0, σ 1, σ 2] := by ext i; fin_cases i <;> rfl
  rw [hσ]
  cases σ 0 <;> cases σ 1 <;> cases σ 2
  · exact ⟨0, h_fff⟩
  · exact ⟨1, h_fft⟩
  · exact ⟨2, h_ftf⟩
  · exact ⟨3, h_ftt⟩
  · exact ⟨3, h_tff⟩
  · exact ⟨2, rayTriplePerturbStable_alt⟩
  · exact ⟨1, h_ttf⟩
  · exact ⟨0, rayTriplePerturbStable_pos⟩

end BaseProjectionsAndSymmetries

section MainDiagonalClaims

private lemma exists_uniform_delta_cubeRay :
    ∃ δ > 0, ∀ σ : Fin 3 → Bool, ∃ j : Fin 4,
      ∀ (b' d' : Fin 3 → EuclideanSpace ℝ (Fin 3))
        (ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3)))
        (p₀ u' : EuclideanSpace ℝ (Fin 3)),
        (∀ i, ‖b' i - cubeRayBase σ i‖ < δ ∧ ‖d' i - cubeRayDir σ i‖ < δ) →
        p₀ ∈ ℓ' → ‖p₀‖ < δ →
        ‖u'‖ = 1 → ℓ'.toAffineSubspace.direction = (ℝ ∙ u') →
        ‖u' - cubeDiagUnitDir j‖ < δ →
        ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
          (∀ i, ∃ t : ℝ, 0 ≤ t ∧ v i = b' i + t • d' i) →
          ((ℓ' : Set (EuclideanSpace ℝ (Fin 3))) ∩
            intrinsicInterior ℝ (convexHull ℝ (Set.range v))).Nonempty := by
  choose jf δf hδf hprop using fun σ : Fin 3 → Bool ↦ exists_diag_rayTriplePerturbStable σ
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ hδf σ
  refine ⟨δ, hδ, fun σ ↦ ⟨jf σ, fun b' d' ℓ' p₀ u' hbd hp₀ hp₀_norm hu' hdir hu'_dist v hv ↦ ?_⟩⟩
  have hle : δ ≤ δf σ := Finset.inf'_le _ (Finset.mem_univ σ)
  exact hprop σ b' d' ℓ' p₀ u'
    (fun i ↦ ⟨(hbd i).1.trans_le hle, (hbd i).2.trans_le hle⟩)
    hp₀ (hp₀_norm.trans_le hle) hu' hdir (hu'_dist.trans_le hle) v hv

/-- There exists $\varepsilon > 0$ such that for any $\varepsilon$-perturbations $m_0, \dots, m_3$
of the four main diagonal lines of the unit cube $C$ and any $x \in \mathbb{R}^3$ with
$|x_i| \ge 2$ for every $i$, one of the lines $m_j$ intersects the intrinsic interior of the
triangle $T(x_0, x_1, x_2)$. -/
theorem exists_eps_cubeDiag_intersects_intrinsicInterior :
    ∃ ε > 0, ∀ m : Fin 4 → AffineLine (EuclideanSpace ℝ (Fin 3)),
      (∀ j : Fin 4, IsEpsPerturbation (cubeDiagLine j) (cubeDiagUnitDir j) ε (m j)) →
      ∀ x : Fin 3 → ℝ, (∀ i : Fin 3, 2 ≤ |x i|) →
        ∃ j : Fin 4, ((m j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          intrinsicInterior ℝ (cubeTriangle x)).Nonempty := by
  obtain ⟨δ, hδ, hunif⟩ := exists_uniform_delta_cubeRay
  let ε : ℝ := min (δ / 2) (δ ^ 2 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, hε, fun m hm x hx ↦ ?_⟩
  let σ : Fin 3 → Bool := fun i ↦ decide (0 ≤ x i)
  obtain ⟨j, hj⟩ := hunif σ
  obtain ⟨_, _, _, hpt, u', hu'_norm, hu'_dir, hu'_inner⟩ :=
    (isEpsPerturbation_iff _ _ _ _).mp (hm j)
  obtain ⟨p₀, hp₀_mem, hp₀_dist⟩ := exists_mem_dist_eq_ptLineDist 0 (m j)
  have hp₀_norm : ‖p₀‖ < δ := by
    have hlt : ε ≤ δ / 2 := min_le_left _ _
    rw [← dist_zero_left, hp₀_dist]
    linarith
  have hu'_dist : ‖u' - cubeDiagUnitDir j‖ < δ := by
    have hlt : ε ≤ δ ^ 2 / 4 := min_le_right _ _
    have hsq : ‖u' - cubeDiagUnitDir j‖ ^ 2 < δ ^ 2 := by
      rw [norm_sub_sq_real, hu'_norm, norm_cubeDiagUnitDir, real_inner_comm]
      linarith
    nlinarith [norm_nonneg (u' - cubeDiagUnitDir j)]
  refine ⟨j, ?_⟩
  rw [cubeTriangle_def]
  refine hj (cubeRayBase σ) (cubeRayDir σ) (m j) p₀ u'
    (fun i ↦ ⟨by simp [hδ], by simp [hδ]⟩) hp₀_mem hp₀_norm hu'_norm hu'_dir hu'_dist
    (fun i ↦ cubeBluePt i (x i)) fun i ↦ ⟨|x i| - 2, by linarith [hx i], ?_⟩
  by_cases hxi : 0 ≤ x i
  · have hσi : σ i = true := decide_eq_true hxi
    have hs1 : signReal true = 1 := rfl
    rw [cubeRayBase, cubeRayDir, hσi, hs1, mul_one, one_smul,
      abs_of_nonneg hxi, cubeBluePt_apply, cubeBluePt_apply, add_assoc, ← add_smul]
    ring_nf
  · have hσi : σ i = false := decide_eq_false hxi
    have hs1 : signReal false = -1 := rfl
    have hneg : x i < 0 := not_le.mp hxi
    rw [cubeRayBase, cubeRayDir, hσi, hs1,
      abs_of_neg hneg, cubeBluePt_apply, cubeBluePt_apply, smul_smul, add_assoc, ← add_smul]
    ring_nf

/-- There exists $\varepsilon > 0$ such that for any $\varepsilon$-perturbations $m_0, \dots, m_3$
of the four main diagonal lines of $C$ and any $x \in \mathbb{R}^3$ with $|x_i| \ge 2$ for every
$i$, one of the lines $m_j$ intersects the triangle $T(x_0, x_1, x_2)$. -/
theorem exists_eps_cubeDiag_intersects_cubeTriangle :
    ∃ ε > 0, ∀ m : Fin 4 → AffineLine (EuclideanSpace ℝ (Fin 3)),
      (∀ j : Fin 4, IsEpsPerturbation (cubeDiagLine j) (cubeDiagUnitDir j) ε (m j)) →
      ∀ x : Fin 3 → ℝ, (∀ i : Fin 3, 2 ≤ |x i|) →
        ∃ j : Fin 4, ((m j : Set (EuclideanSpace ℝ (Fin 3))) ∩ cubeTriangle x).Nonempty := by
  obtain ⟨ε, hε, hprop⟩ := exists_eps_cubeDiag_intersects_intrinsicInterior
  refine ⟨ε, hε, fun m hm x hx ↦ ?_⟩
  obtain ⟨j, z, hzm, hz_ii⟩ := hprop m hm x hx
  exact ⟨j, z, hzm, intrinsicInterior_subset hz_ii⟩

private lemma extract_perturbed_mkLine {q u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hu_norm : ‖u‖ = 1) (horth : ⟪u, q⟫_ℝ = 0)
    {ℓ' : AffineLine (EuclideanSpace ℝ (Fin 3))} {η : ℝ}
    (hη_lt : η < 1 / 2) (hdist : dist ℓ' (AffineLine.mkLine q u hu) < η) :
    ‖ℓ'.footpoint - q‖ < η ∧
      ∃ u' : EuclideanSpace ℝ (Fin 3), ‖u'‖ = 1 ∧
        ℓ'.toAffineSubspace.direction = (ℝ ∙ u') ∧ ‖u' - u‖ < 2 * η := by
  let ℓ := AffineLine.mkLine q u hu
  change dist ℓ' ℓ < η at hdist
  have hfoot : ℓ.footpoint = q := by
    rw [AffineLine.footpoint_mkLine, Submodule.starProjection_singleton, horth, zero_div,
      zero_smul, sub_zero]
  have hproj_u : ℓ.dirProj u = u := by
    rw [AffineLine.dirProj_mkLine]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self u)
  rw [AffineLine.dist_def, AffineLine.toFootProj_def, AffineLine.toFootProj_def,
    Prod.dist_eq, max_lt_iff] at hdist
  have hfoot_dist : ‖ℓ'.footpoint - q‖ < η := by
    have h1 := hdist.1
    rwa [Prod.fst, Prod.fst, dist_eq_norm, hfoot] at h1
  have hop_dist : ‖ℓ'.dirProj - ℓ.dirProj‖ < η := by
    have h2 := hdist.2
    rwa [Prod.snd, Prod.snd, dist_eq_norm] at h2
  let w := ℓ'.dirProj u
  have hw_u : ‖w - u‖ < η := by
    have hle := ContinuousLinearMap.le_opNorm (ℓ'.dirProj - ℓ.dirProj) u
    change ‖w - ℓ.dirProj u‖ ≤ _ at hle
    rw [hproj_u, hu_norm, mul_one] at hle
    exact hle.trans_lt hop_dist
  have hw_pos : 1 / 2 < ‖w‖ := by
    have hsub : ‖u‖ - ‖w‖ ≤ ‖w - u‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le u w
    rw [hu_norm] at hsub
    linarith
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let u' : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have hu'_norm : ‖u'‖ = 1 := norm_smul_inv_norm hw_ne
  have hu'_ne : u' ≠ 0 := norm_ne_zero_iff.mp (by rw [hu'_norm]; norm_num)
  have hu'_dir : ℓ'.toAffineSubspace.direction = (ℝ ∙ u') :=
    eq_span_singleton_of_mem_of_finrank_eq_one ℓ'.finrank_direction
      (ℓ'.toAffineSubspace.direction.smul_mem _ (Submodule.starProjection_apply_mem _ u)) hu'_ne
  have hu'_w : ‖u' - w‖ < η := by
    have hdiff : u' - w = (1 - ‖w‖) • u' := by
      dsimp [u']
      calc ‖w‖⁻¹ • w - w
          = ‖w‖⁻¹ • w - (‖w‖ * ‖w‖⁻¹) • w := by
              rw [mul_inv_cancel₀ (by linarith), one_smul]
        _ = (1 - ‖w‖) • (‖w‖⁻¹ • w) := by rw [sub_smul, one_smul, smul_smul]
    rw [hdiff, norm_smul, hu'_norm, mul_one, Real.norm_eq_abs, ← hu_norm]
    exact (abs_norm_sub_norm_le u w).trans_lt (by rwa [norm_sub_rev])
  refine ⟨hfoot_dist, u', hu'_norm, hu'_dir, ?_⟩
  rw [show u' - u = (u' - w) + (w - u) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Two-sided metric perturbation stability for the inscribed cube configuration: there exists
$\eta > 0$ such that for any affine lines $b'_0, b'_1, b'_2$ within distance $\eta$ of the three
blue cube-edge lines and any affine lines $m'_0, \dots, m'_3$ within distance $\eta$ of the four
main diagonal lines, if $p_i \in b'_i \setminus 2C$ for each $i$, then one of the lines $m'_j$
intersects the intrinsic interior of $\mathrm{conv}\{p_0, p_1, p_2\}$. -/
theorem exists_eta_perturbed_cube_blue_red :
    ∃ η > 0, ∀ (b' : Fin 3 → AffineLine (EuclideanSpace ℝ (Fin 3)))
      (m' : Fin 4 → AffineLine (EuclideanSpace ℝ (Fin 3))),
      (∀ i : Fin 3, dist (b' i) (cubeBlueLine i) < η) →
      (∀ j : Fin 4, dist (m' j) (cubeDiagLine j) < η) →
      ∀ p : Fin 3 → EuclideanSpace ℝ (Fin 3),
        (∀ i : Fin 3, p i ∈ b' i) →
        (∀ i : Fin 3, p i ∉ twoUnitCube) →
        ∃ j : Fin 4, ((m' j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          intrinsicInterior ℝ (convexHull ℝ (Set.range p))).Nonempty := by
  obtain ⟨δ, hδ, hunif⟩ := exists_uniform_delta_cubeRay
  let η : ℝ := min (1 / 20) (δ / 10)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη20 : η ≤ 1 / 20 := min_le_left _ _
  have hηδ : η ≤ δ / 10 := min_le_right _ _
  have hη_half : η < 1 / 2 := by linarith
  refine ⟨η, hη, fun b' m' hb' hm' p hp_mem hp_out ↦ ?_⟩
  have hblue_orth (i : Fin 3) : ⟪cubeBlueDir i, cubeBlueBase i⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [cubeBlueDir, cubeBlueBase]
  have hblue_ext : ∀ i : Fin 3, ‖(b' i).footpoint - cubeBlueBase i‖ < η ∧
      ∃ v' : EuclideanSpace ℝ (Fin 3), ‖v'‖ = 1 ∧
        (b' i).toAffineSubspace.direction = (ℝ ∙ v') ∧ ‖v' - cubeBlueDir i‖ < 2 * η :=
    fun i ↦ extract_perturbed_mkLine (cubeBlueDir_ne_zero i) (norm_cubeBlueDir i)
      (hblue_orth i) hη_half (by rw [← cubeBlueLine_def]; exact hb' i)
  choose v' hv'_norm hv'_dir hv'_dist using fun i ↦ (hblue_ext i).2
  have hq'_dist (i : Fin 3) : ‖(b' i).footpoint - cubeBlueBase i‖ < η := (hblue_ext i).1
  have hp_param : ∀ i : Fin 3, ∃ s : ℝ, p i = (b' i).footpoint + s • v' i := fun i ↦ by
    have hv'_ne : v' i ≠ 0 := norm_ne_zero_iff.mp (by rw [hv'_norm i]; norm_num)
    have hline := AffineLine.eq_mkLine_of_mem_of_direction_eq (b' i).footpoint_mem hv'_ne
      (hv'_dir i)
    exact (AffineLine.mem_mkLine_iff _ _ _ hv'_ne).mp (hline ▸ hp_mem i)
  choose s hs_eq using hp_param
  have hpt_coord_le (m k : Fin 3) (t : ℝ) (ht : |t| < 2 - 5 * η) :
      |cubeBluePt m t k| ≤ 2 - 5 * η := by
    fin_cases m <;> fin_cases k <;>
      simp [cubeBluePt, cubeBlueBase, cubeBlueDir] <;> linarith
  have hs_ge (i : Fin 3) : 2 - 5 * η ≤ |s i| := by
    by_contra! hlt
    apply hp_out i
    rw [mem_twoUnitCube_iff]; intro k
    have hs_lt2 : |s i| < 2 := by linarith
    have hdiff : ‖p i - cubeBluePt i (s i)‖ < 5 * η := by
      rw [hs_eq i, cubeBluePt_apply,
        show (b' i).footpoint + s i • v' i - (cubeBlueBase i + s i • cubeBlueDir i) =
          ((b' i).footpoint - cubeBlueBase i) + s i • (v' i - cubeBlueDir i) by
            rw [smul_sub]; abel]
      have h1 := norm_add_le ((b' i).footpoint - cubeBlueBase i) (s i • (v' i - cubeBlueDir i))
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 : |s i| * ‖v' i - cubeBlueDir i‖ ≤ 2 * (2 * η) := by
        nlinarith [abs_nonneg (s i), norm_nonneg (v' i - cubeBlueDir i), hv'_dist i]
      linarith [hq'_dist i]
    have hcoord_diff : |(p i - cubeBluePt i (s i)) k| < 5 * η :=
      (PiLp.norm_apply_le (p i - cubeBluePt i (s i)) k).trans_lt hdiff
    have hpt_le : |cubeBluePt i (s i) k| ≤ 2 - 5 * η := hpt_coord_le i k (s i) hlt
    have htri : |p i k| ≤ |cubeBluePt i (s i) k| + |(p i - cubeBluePt i (s i)) k| := by
      simpa [PiLp.sub_apply] using abs_add_le (cubeBluePt i (s i) k) (p i k - cubeBluePt i (s i) k)
    linarith
  let σ : Fin 3 → Bool := fun i ↦ decide (0 ≤ s i)
  obtain ⟨j, hj⟩ := hunif σ
  have hm_ext := extract_perturbed_mkLine (cubeDiagUnitDir_ne_zero j) (norm_cubeDiagUnitDir j)
    (inner_zero_right _) hη_half (by rw [← cubeDiagLine_def]; exact hm' j)
  obtain ⟨u', hu'_norm, hu'_dir, hu'_dist⟩ := hm_ext.2
  have hp₀_norm : ‖(m' j).footpoint‖ < δ := by
    have hf := hm_ext.1; rw [sub_zero] at hf; linarith
  let b'_ray : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ (b' i).footpoint + ((2 - 5 * η) * signReal (σ i)) • v' i
  let d'_ray : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ signReal (σ i) • v' i
  have hsign_abs (b : Bool) : |signReal b| = 1 := by cases b <;> norm_num [signReal]
  have hbd_ray (i : Fin 3) :
      ‖b'_ray i - cubeRayBase σ i‖ < δ ∧ ‖d'_ray i - cubeRayDir σ i‖ < δ := by
    refine ⟨?_, ?_⟩
    · have hdecomp : b'_ray i - cubeRayBase σ i =
          ((b' i).footpoint - cubeBlueBase i) +
            (2 * signReal (σ i)) • (v' i - cubeBlueDir i) -
            (5 * η * signReal (σ i)) • v' i := by
        dsimp [b'_ray, cubeRayBase]
        rw [cubeBluePt_apply, sub_mul, sub_smul, smul_sub]
        abel
      rw [hdecomp]
      have h1 := norm_sub_le
        (((b' i).footpoint - cubeBlueBase i) + (2 * signReal (σ i)) • (v' i - cubeBlueDir i))
        ((5 * η * signReal (σ i)) • v' i)
      have h2 := norm_add_le ((b' i).footpoint - cubeBlueBase i)
        ((2 * signReal (σ i)) • (v' i - cubeBlueDir i))
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, hsign_abs, mul_one] at h2
      have h3 : ‖(5 * η * signReal (σ i)) • v' i‖ = 5 * η := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 5 * η),
          hsign_abs, mul_one, hv'_norm i, mul_one]
      linarith [hq'_dist i, hv'_dist i]
    · dsimp [d'_ray, cubeRayDir]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, hsign_abs, one_mul]
      linarith [hv'_dist i]
  refine ⟨j, hj b'_ray d'_ray (m' j) (m' j).footpoint u' hbd_ray (m' j).footpoint_mem
    hp₀_norm hu'_norm hu'_dir (by linarith) p fun i ↦ ⟨|s i| - (2 - 5 * η),
      by linarith [hs_ge i], ?_⟩⟩
  by_cases hsi : 0 ≤ s i
  · have hσi : σ i = true := decide_eq_true hsi
    have hs1 : signReal true = 1 := rfl
    dsimp [b'_ray, d'_ray]
    rw [hs_eq i, hσi, hs1, mul_one, one_smul, abs_of_nonneg hsi,
      add_assoc, ← add_smul]
    ring_nf
  · have hσi : σ i = false := decide_eq_false hsi
    have hs1 : signReal false = -1 := rfl
    have hneg : s i < 0 := not_le.mp hsi
    dsimp [b'_ray, d'_ray]
    rw [hs_eq i, hσi, hs1, abs_of_neg hneg,
      smul_smul, add_assoc, ← add_smul]
    ring_nf

end MainDiagonalClaims

section SourceErrata

/-- Orthogonal projections onto $(1, 1, 1)^\perp$ of the three rays
$\{(x_1, 1, -1) \mid x_1 \le 2\}$, $\{(-1, x_2, 1) \mid x_2 \le 2\}$, and
$\{(1, -1, x_3) \mid x_3 \le 2\}$ with upper bound $2$ in place of $-2$. -/
noncomputable def printedQRays (i : Fin 3) : PlanarRay ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ where
  base := (ℝ ∙ cubeDiagUnitDir 0)ᗮ.orthogonalProjectionOnto (cubeBluePt i 2)
  dir := (ℝ ∙ cubeDiagUnitDir 0)ᗮ.orthogonalProjectionOnto (-cubeBlueDir i)
  dir_ne_zero := by
    simpa [cubeRayDir, signReal] using orthProj_cubeRayDir_ne_zero 0 (fun _ ↦ false) i

/-- Basepoint of `printedQRays i`. -/
@[simp] theorem printedQRays_base (i : Fin 3) :
    (printedQRays i).base =
      (ℝ ∙ cubeDiagUnitDir 0)ᗮ.orthogonalProjectionOnto (cubeBluePt i 2) := by rfl

/-- Direction vector of `printedQRays i`. -/
@[simp] theorem printedQRays_dir (i : Fin 3) :
    (printedQRays i).dir =
      (ℝ ∙ cubeDiagUnitDir 0)ᗮ.orthogonalProjectionOnto (-cubeBlueDir i) := by rfl

private lemma orthProj_cubeDiagVec_eq_zero (j : Fin 4) :
    (ℝ ∙ cubeDiagUnitDir j)ᗮ.orthogonalProjectionOnto (cubeDiagVec j) = 0 := by
  apply Subtype.ext
  ext k
  simp only [coe_orthProj_cubeDiagUnitDir, Fin.sum_univ_three, Submodule.coe_zero, PiLp.zero_apply]
  fin_cases j <;> fin_cases k <;> simp [cubeDiagVec] <;> norm_num

/-- The projected rays `printedQRays` with upper bound $x_i \le 2$ do not form a separated triple,
witnessed by the collinear projections at $(x_1, x_2, x_3) = (-13/4, 2, 2)$. -/
theorem not_separatedTriple_printed_qRays : ¬ SeparatedTriple printedQRays := by
  intro hr
  let q : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![cubeBluePt 0 (-13 / 4), cubeBluePt 1 2, cubeBluePt 2 2]
  let P := (ℝ ∙ cubeDiagUnitDir 0)ᗮ.orthogonalProjectionOnto
  let v : Fin 3 → ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ := fun i ↦ P (q i)
  have hv_mem : ∀ i : Fin 3, v i ∈ (printedQRays i : Set ↥(ℝ ∙ cubeDiagUnitDir 0)ᗮ) := fun i ↦ by
    fin_cases i
    · refine ⟨21 / 4, by norm_num, ?_⟩
      change P (cubeBluePt 0 (-13 / 4)) = P (cubeBluePt 0 2) + (21 / 4 : ℝ) • P (-cubeBlueDir 0)
      rw [← map_smul, ← map_add]
      congr 1; ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir]; norm_num
    · exact ⟨0, le_rfl, by simp [v, q, P]⟩
    · exact ⟨0, le_rfl, by simp [v, q, P]⟩
  have haff := affineIndependent_of_mem_ray hr hv_mem
  let w : Fin 3 → ℝ := ![1, -5 / 4, 1 / 4]
  have hw_sum : ∑ i : Fin 3, w i = 0 := by simp [Fin.sum_univ_three, w]; norm_num
  have hq_comb : ∑ i : Fin 3, w i • q i = (-7 / 4 : ℝ) • cubeDiagVec 0 := by
    ext k; fin_cases k <;>
      simp [Fin.sum_univ_three, w, q, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec] <;>
      norm_num
  have hv_comb : ∑ i : Fin 3, w i • v i = 0 := by
    have hmap : ∑ i : Fin 3, w i • v i = P (∑ i : Fin 3, w i • q i) := by
      simp [v, map_sum, map_smul]
    rw [hmap, hq_comb, map_smul, orthProj_cubeDiagVec_eq_zero, smul_zero]
  have hw0 := (affineIndependent_iff_of_fintype ℝ v).mp haff w hw_sum
    (by rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum]; exact hv_comb) 0
  norm_num [w] at hw0

/-- Orthogonal projections onto $(1, -1, 1)^\perp$ of the three rays
$\{(x_1, 1, -1) \mid x_1 \ge 2\}$, $\{(-1, x_2, 1) \mid x_2 \le 2\}$, and
$\{(1, -1, x_3) \mid x_3 \ge 2\}$ with upper bound $x_2 \le 2$ in place of $x_2 \le -2$. -/
noncomputable def printedDiag2RRays (i : Fin 3) : PlanarRay ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ where
  base := (ℝ ∙ cubeDiagUnitDir 2)ᗮ.orthogonalProjectionOnto (cubeBluePt i 2)
  dir := (ℝ ∙ cubeDiagUnitDir 2)ᗮ.orthogonalProjectionOnto
    (if i = 1 then -cubeBlueDir i else cubeBlueDir i)
  dir_ne_zero := by
    have h := orthProj_cubeRayDir_ne_zero 2 ![true, false, true] i
    fin_cases i <;> simpa [cubeRayDir, signReal] using h

/-- Basepoint of `printedDiag2RRays i`. -/
@[simp] theorem printedDiag2RRays_base (i : Fin 3) :
    (printedDiag2RRays i).base =
      (ℝ ∙ cubeDiagUnitDir 2)ᗮ.orthogonalProjectionOnto (cubeBluePt i 2) := by rfl

/-- Direction vector of `printedDiag2RRays i`. -/
@[simp] theorem printedDiag2RRays_dir (i : Fin 3) :
    (printedDiag2RRays i).dir = (ℝ ∙ cubeDiagUnitDir 2)ᗮ.orthogonalProjectionOnto
      (if i = 1 then -cubeBlueDir i else cubeBlueDir i) := by rfl

/-- The projected rays `printedDiag2RRays` with bound $x_2 \le 2$ do not form a separated triple,
witnessed by the collinear projections at $(x_1, x_2, x_3) = (2, 1/4, 2)$. -/
theorem not_separatedTriple_printed_diag2_rRays : ¬ SeparatedTriple printedDiag2RRays := by
  intro hr
  let q : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![cubeBluePt 0 2, cubeBluePt 1 (1 / 4), cubeBluePt 2 2]
  let P := (ℝ ∙ cubeDiagUnitDir 2)ᗮ.orthogonalProjectionOnto
  let v : Fin 3 → ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ := fun i ↦ P (q i)
  have hv_mem : ∀ i : Fin 3, v i ∈ (printedDiag2RRays i : Set ↥(ℝ ∙ cubeDiagUnitDir 2)ᗮ) :=
    fun i ↦ by
      fin_cases i
      · exact ⟨0, le_rfl, by simp [v, q, P]⟩
      · refine ⟨7 / 4, by norm_num, ?_⟩
        change P (cubeBluePt 1 (1 / 4)) =
          P (cubeBluePt 1 2) + (7 / 4 : ℝ) • P (-cubeBlueDir 1)
        rw [← map_smul, ← map_add]
        congr 1; ext k; fin_cases k <;> simp [cubeBluePt, cubeBlueBase, cubeBlueDir]; norm_num
      · exact ⟨0, le_rfl, by simp [v, q, P]⟩
  have haff := affineIndependent_of_mem_ray hr hv_mem
  let w : Fin 3 → ℝ := ![1 / 4, 1, -5 / 4]
  have hw_sum : ∑ i : Fin 3, w i = 0 := by simp [Fin.sum_univ_three, w]; norm_num
  have hq_comb : ∑ i : Fin 3, w i • q i = (-7 / 4 : ℝ) • cubeDiagVec 2 := by
    ext k; fin_cases k <;>
      simp [Fin.sum_univ_three, w, q, cubeBluePt, cubeBlueBase, cubeBlueDir, cubeDiagVec] <;>
      norm_num
  have hv_comb : ∑ i : Fin 3, w i • v i = 0 := by
    have hmap : ∑ i : Fin 3, w i • v i = P (∑ i : Fin 3, w i • q i) := by
      simp [v, map_sum, map_smul]
    rw [hmap, hq_comb, map_smul, orthProj_cubeDiagVec_eq_zero, smul_zero]
  have hw1 := (affineIndependent_iff_of_fintype ℝ v).mp haff w hw_sum
    (by rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum]; exact hv_comb) 1
  norm_num [w] at hw1

end SourceErrata

end Papers.arxiv_2202_02719
