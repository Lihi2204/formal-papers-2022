module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Papers.arxiv_2209_08486.FemSemidiscrete

import TauCeti.Analysis.PDE.Spectrum.Sequence

/-!
# Mesh Regularity, Non-Vacuity Witnesses, and Backward-Euler FEM Algorithm 1

Formalizes the classical triangulation regularity assumptions, concrete two-dimensional FEM
non-vacuity witnesses, and the Section 4.1 fully-discrete backward-Euler FEM scheme and
Algorithm 1 of Geredeli–Givens–Zytoon (`arXiv:2209.08486v1`):

1. **Classical Mesh Regularity Assumptions and Concrete 2D Witnesses**:
   `meshVertices`, `vertexElementCount`, `maxVertexDegree`, `IsRegularTriangulationFamily`,
   verification on the uniform triangulation family `isRegularTriangulationFamily_uniformTriMesh`,
   planar square domain `openSquareDomain`, and explicit spectral Galerkin witness
   `fem_piSquare_dim2_witness` on $(0, \pi)^2$.
2. **Section 4.1 Fully-Discrete Backward-Euler FEM Scheme and Algorithm 1**:
   variational step predicate `IsFemBackwardEulerStep`, unconditional unique solvability
   `existsUnique_femBackwardEuler_variational` for all $\Delta t > 0$, the $\Delta t < 1/\rho$
   corollary `existsUnique_femBackwardEuler_variational_of_lt_inv`, elliptic projection
   equivalence `femNCA_variational_iff`, explicit coefficient step `femBackwardEulerCoeffStep`,
   and the full Algorithm 1 recurrences `femAlg1HomState`, `femAlg1Mu0`, `femAlg1G`,
   `femAlg1Mu1Deriv`, `femAlg1Control`, and `femAlg1State` satisfying every discrete equation
   (`femAlg1_satisfies_equations`).

## Main declarations

- `Papers.arxiv_2209_08486.meshVertices`, `mem_meshVertices_iff`, `vertexElementCount`,
  `maxVertexDegree`, `IsRegularTriangulationFamily`,
  `isRegularTriangulationFamily_uniformTriMesh`, `openSquareDomain`,
  `isBounded_openSquareDomain`, `nonempty_openSquareDomain`, `fem_piSquare_dim2_witness`.
- `Papers.arxiv_2209_08486.IsFemBackwardEulerStep`, `isFemBackwardEulerStep_iff`,
  `existsUnique_femBackwardEuler_variational`,
  `existsUnique_femBackwardEuler_variational_of_lt_inv`, `femNCA_variational_iff`,
  `femBackwardEulerCoeffStep`, `femAlg1HomCoeff`, `femAlg1HomState`, `femAlg1HomState_def`,
  `femAlg1Mu0`, `femAlg1Mu0_def`, `femAlg1GCoeff`, `femAlg1G`, `femAlg1G_eq`,
  `femAlg1Mu1Deriv`, `femAlg1ControlCoeff`, `femAlg1Control`, `femAlg1StateCoeff`,
  `femAlg1State`, `femAlg1_satisfies_equations`.

## Source correspondence

Formalizes Section 2 mesh regularity (`lines 303–335`) and Section 4.1 (`lines 1062–1252`) of
`main.tex` (`arXiv:2209.08486v1`): ,
, , , ,
, , .

## Formalization Notes

In Section 4.1 (`line 1076`), the source remarks that `\eqref{FEMVFTD}` is uniquely solvable under
`Δt < 1 / ρ`; `existsUnique_femBackwardEuler_variational` proves unconditional unique solvability
for every `Δt > 0` (`rho > 0`), with `Δt < 1 / ρ` as the corollary
`existsUnique_femBackwardEuler_variational_of_lt_inv`.
-/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace MatrixOrder

namespace Papers.arxiv_2209_08486

/-! ### 5. Classical Mesh Regularity Assumptions and Non-Vacuity Witnesses -/

section MeshRegularityAndWitnesses

open FiniteElement.TaylorHood PaperLib.FiniteElement.TaylorHood

/-- Finite set of all triangle vertices in a 2D triangulation `mesh`. -/
def meshVertices (mesh : Finset (Affine.Triangle ℝ Vec2)) : Finset Vec2 := by
  classical exact mesh.biUnion fun T ↦ Finset.univ.image T.points

/-- Membership characterization for `meshVertices`. -/
@[simp, grind =]
theorem mem_meshVertices_iff (mesh : Finset (Affine.Triangle ℝ Vec2)) (v : Vec2) :
    v ∈ meshVertices mesh ↔ ∃ T ∈ mesh, ∃ k : Fin 3, T.points k = v := by
  classical simp [meshVertices]

/-- Number of triangles in `mesh` incident to a vertex `v`. -/
def vertexElementCount (mesh : Finset (Affine.Triangle ℝ Vec2)) (v : Vec2) : ℕ := by
  classical exact (mesh.filter fun T ↦ v ∈ Set.range T.points).card

/-- Maximum number of triangles sharing any vertex in `mesh`. -/
def maxVertexDegree (mesh : Finset (Affine.Triangle ℝ Vec2)) : ℕ := by
  classical exact (meshVertices mesh).sup (vertexElementCount mesh)

/-- Quasi-uniform / regular family of conforming 2D triangulations of a planar domain `D`
(Section 2 of `arXiv:2209.08486v1`): bounded vertex degree and two-sided $O(1/N)$ area and
$O(1/\sqrt{N})$ diameter scaling across the family. -/
def IsRegularTriangulationFamily (D : Set Vec2)
    (mesh : ℕ → Finset (Affine.Triangle ℝ Vec2)) : Prop :=
  (∀ k : ℕ, IsConformingTriangulation2D D (mesh k)) ∧
  ∃ (c₀ : ℕ) (c₁ c₂ c₃ c₄ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    ∀ k : ℕ,
      let N : ℕ := (meshVertices (mesh k)).card
      0 < N ∧ maxVertexDegree (mesh k) ≤ c₀ ∧
      ∀ K ∈ mesh k,
        c₁ / (N : ℝ) ≤ |triSignedArea2D K| ∧ |triSignedArea2D K| ≤ c₂ / (N : ℝ) ∧
        c₃ / Real.sqrt (N : ℝ) ≤ Metric.diam K.closedInterior ∧
          Metric.diam K.closedInterior ≤ c₄ / Real.sqrt (N : ℝ)

private lemma gridPoint_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun p : Fin (n + 1) × Fin (n + 1) ↦ gridPoint n p.1 p.2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 := congrArg (fun u : Vec2 ↦ u 0) h; have h1 := congrArg (fun u : Vec2 ↦ u 1) h
  simp only [gridPoint_zero, gridPoint_one, div_left_inj₀ hn'] at h0 h1
  exact Prod.ext (Fin.ext (Nat.cast_injective h0)) (Fin.ext (Nat.cast_injective h1))

private lemma card_meshVertices_uniformTriMesh (n : ℕ) (hn : 0 < n) :
    (meshVertices (uniformTriMesh n hn)).card = (n + 1) ^ 2 := by
  classical
  have heq : meshVertices (uniformTriMesh n hn) =
      Finset.univ.image (fun p : Fin (n + 1) × Fin (n + 1) ↦ gridPoint n p.1 p.2) := by
    ext v; rw [mem_meshVertices_iff, Finset.mem_image]; constructor
    · rintro ⟨T, hT, k, rfl⟩
      obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hn).mp hT <;> fin_cases k
      · exact ⟨(⟨i.1, by omega⟩, ⟨j.1, by omega⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨(⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨(⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨(⟨i.1, by omega⟩, ⟨j.1, by omega⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨(⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩), Finset.mem_univ _, rfl⟩
      · exact ⟨(⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩), Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _, rfl⟩
      by_cases han : a < n <;> by_cases hbn : b < n
      · exact ⟨lowerTri n hn ⟨a, han⟩ ⟨b, hbn⟩, lowerTri_mem_uniformTriMesh hn _ _, 0, rfl⟩
      · refine ⟨upperTri n hn ⟨a, han⟩ ⟨n - 1, Nat.sub_lt hn one_pos⟩,
          upperTri_mem_uniformTriMesh hn _ _, 2, ?_⟩
        simp only [upperTri_points_two]; congr 1; omega
      · refine ⟨lowerTri n hn ⟨n - 1, Nat.sub_lt hn one_pos⟩ ⟨b, hbn⟩,
          lowerTri_mem_uniformTriMesh hn _ _, 1, ?_⟩
        simp only [lowerTri_points_one]; congr 1; omega
      · refine ⟨lowerTri n hn ⟨n - 1, Nat.sub_lt hn one_pos⟩ ⟨n - 1, Nat.sub_lt hn one_pos⟩,
          lowerTri_mem_uniformTriMesh hn _ _, 2, ?_⟩
        simp only [lowerTri_points_two]; congr 1 <;> omega
  rw [heq, Finset.card_image_of_injective _ (gridPoint_injective hn), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

private lemma card_filter_eq_or_succ_le_two {n a : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ i.1 = a ∨ i.1 + 1 = a).card ≤ 2 := by
  classical
  let s : Finset (Fin n) := (if ha : a < n then {⟨a, ha⟩} else ∅) ∪
    (if ha1 : 0 < a ∧ a - 1 < n then {⟨a - 1, ha1.2⟩} else ∅)
  refine (Finset.card_le_card (s := Finset.univ.filter _) (t := s) fun i hi ↦ ?_).trans
    ((Finset.card_union_le _ _).trans (by split_ifs <;> simp))
  rcases (Finset.mem_filter.mp hi).2 with h | h
  · subst h; exact Finset.mem_union_left _ (by simp [i.isLt])
  · refine Finset.mem_union_right _ ?_
    have h0 : 0 < a := by omega
    have h1 : a - 1 = i.1 := by omega
    have hlt : a - 1 < n := h1 ▸ i.isLt
    simp only [h0, hlt, and_self, ↓reduceDIte, Finset.mem_singleton]; exact Fin.ext h1.symm

private lemma floor_div_mul_add_half {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Nat.floor (((m : ℝ) / n) * n + 1 / 2) = m := by
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩

private lemma maxVertexDegree_uniformTriMesh_le (n : ℕ) (hn : 0 < n) :
    maxVertexDegree (uniformTriMesh n hn) ≤ 8 := by
  classical
  refine Finset.sup_le fun v _ ↦ ?_
  let a : ℕ := Nat.floor (v 0 * n + 1 / 2); let b : ℕ := Nat.floor (v 1 * n + 1 / 2)
  let Ia := Finset.univ.filter fun i : Fin n ↦ i.1 = a ∨ i.1 + 1 = a
  let Ib := Finset.univ.filter fun j : Fin n ↦ j.1 = b ∨ j.1 + 1 = b
  let mkTri := fun q : Fin n × Fin n × Bool ↦
    if q.2.2 then upperTri n hn q.1 q.2.1 else lowerTri n hn q.1 q.2.1
  let S := (Ia ×ˢ Ib ×ˢ (Finset.univ : Finset Bool)).image mkTri
  have hsub : (uniformTriMesh n hn).filter (fun T ↦ v ∈ Set.range T.points) ⊆ S := by
    intro T hT; obtain ⟨hTm, k, hk⟩ := Finset.mem_filter.mp hT
    have hcoord_mem : ∀ {c : ℝ} {i : Fin n} {d : ℕ},
        (c = (i.1 : ℝ) / n ∨ c = ((i.1 : ℝ) + 1) / n) →
        d = Nat.floor (c * n + 1 / 2) → i.1 = d ∨ i.1 + 1 = d := fun hc hd ↦ by
      rcases hc with rfl | rfl
      · left; rw [hd, floor_div_mul_add_half hn]
      · right; rw [hd, ← Nat.cast_add_one, floor_div_mul_add_half hn]
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hn).mp hTm
    · have hc : (v 0 = (i.1 : ℝ) / n ∨ v 0 = ((i.1 : ℝ) + 1) / n) ∧
          (v 1 = (j.1 : ℝ) / n ∨ v 1 = ((j.1 : ℝ) + 1) / n) := by
        fin_cases k <;> simp [← hk, gridPoint_zero, gridPoint_one]
      exact Finset.mem_image.mpr ⟨(i, j, false), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoord_mem hc.1 rfl⟩, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoord_mem hc.2 rfl⟩, Finset.mem_univ _⟩⟩,
        rfl⟩
    · have hc : (v 0 = (i.1 : ℝ) / n ∨ v 0 = ((i.1 : ℝ) + 1) / n) ∧
          (v 1 = (j.1 : ℝ) / n ∨ v 1 = ((j.1 : ℝ) + 1) / n) := by
        fin_cases k <;> simp [← hk, gridPoint_zero, gridPoint_one]
      exact Finset.mem_image.mpr ⟨(i, j, true), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoord_mem hc.1 rfl⟩, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoord_mem hc.2 rfl⟩, Finset.mem_univ _⟩⟩,
        rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul card_filter_eq_or_succ_le_two
    (Nat.mul_le_mul card_filter_eq_or_succ_le_two le_rfl)

/-- Verification of `IsRegularTriangulationFamily` for the uniform $P_1$ triangulation family on
the unit square $(0, 1)^2$. -/
theorem isRegularTriangulationFamily_uniformTriMesh :
    IsRegularTriangulationFamily unitSquareOpen
      (fun k ↦ uniformTriMesh (k + 1) (Nat.succ_pos k)) := by
  refine ⟨fun k ↦ isConformingTriangulation2D_uniformTriMesh (k + 1) (Nat.succ_pos k),
    8, 1 / 2, 2, Real.sqrt 2, 2 * Real.sqrt 2, by norm_num, by norm_num, by positivity,
    by positivity, fun k ↦ ?_⟩
  let n : ℕ := k + 1; have hn : 0 < n := Nat.succ_pos k
  have hcard := card_meshVertices_uniformTriMesh n hn
  refine ⟨by rw [hcard]; positivity, maxVertexDegree_uniformTriMesh_le n hn, fun K hK ↦ ?_⟩
  have hNreal : ((meshVertices (uniformTriMesh n hn)).card : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    rw [hcard]; push_cast; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hNpos : (0 : ℝ) < (meshVertices (uniformTriMesh n hn)).card := by rw [hNreal]; positivity
  have hsqrtN : Real.sqrt ((meshVertices (uniformTriMesh n hn)).card : ℝ) = (n : ℝ) + 1 := by
    rw [hNreal, Real.sqrt_sq (by positivity)]
  have hN_lo : (n : ℝ) ^ 2 ≤ ((meshVertices (uniformTriMesh n hn)).card : ℝ) := by
    rw [hNreal]; nlinarith
  have hN_hi : ((meshVertices (uniformTriMesh n hn)).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    rw [hNreal]; have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hn_pos.le]
  have harea : |triSignedArea2D K| = 1 / (2 * (n : ℝ) ^ 2) := by
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hn).mp hK
    · rw [triSignedArea2D_lowerTri]; exact abs_of_pos (by positivity)
    · rw [triSignedArea2D_upperTri]; exact abs_of_pos (by positivity)
  have hdiam : Metric.diam K.closedInterior = Real.sqrt 2 / (n : ℝ) := by
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hn).mp hK <;>
      simp [diam_lowerTri_closedInterior, diam_upperTri_closedInterior]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [harea, div_le_div_iff₀ hNpos (by positivity)]; linarith
  · rw [harea, div_le_div_iff₀ (by positivity) hNpos]; linarith
  · rw [hdiam, hsqrtN, div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [Real.sqrt_nonneg 2]
  · rw [hdiam, hsqrtN, div_le_div_iff₀ hn_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sqrt_nonneg 2, mul_nonneg (sub_nonneg.mpr h1) (Real.sqrt_nonneg 2)]

/-- The open planar square $(0, a)^2 \subset \mathbb{R}^2$. -/
def openSquareDomain (a : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Set.Ioo 0 a ∧ x 1 ∈ Set.Ioo 0 a},
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))⟩

/-- Boundedness of `openSquareDomain a`. -/
theorem isBounded_openSquareDomain (a : ℝ) :
    Bornology.IsBounded (openSquareDomain a : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨2 * max a 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (2 * max a 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : 0 < x.ofLp 0 ∧ x.ofLp 0 < a := hx.1
    have h1 : 0 < x.ofLp 1 ∧ x.ofLp 1 < a := hx.2
    have ha : a ≤ max a 1 := le_max_left a 1; have hmax : 1 ≤ max a 1 := le_max_right a 1
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [h0.1, h0.2, h1.1, h1.2]
  nlinarith [norm_nonneg x, le_max_right a 1]

/-- Nonemptiness of `openSquareDomain a` when `a > 0`. -/
theorem nonempty_openSquareDomain {a : ℝ} (ha : 0 < a) :
    (openSquareDomain a : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  refine ⟨WithLp.toLp 2 ![a / 2, a / 2], ?_⟩
  change ((WithLp.toLp 2 ![a / 2, a / 2]) 0 ∈ Set.Ioo 0 a) ∧
    ((WithLp.toLp 2 ![a / 2, a / 2]) 1 ∈ Set.Ioo 0 a)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma inner_gradient_eq_energyFormH1
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u v : W1p0 volume Omega 2) :
    ⟪W1p.gradient (u : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ =
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) := by
  have h_e := PDE.energyFormH1_one_zero_zero_eq_inner (u : W1p volume Omega 2)
    (v : W1p volume Omega 2)
  convert h_e.symm using 2

private lemma dirichletEigenPair_linearIndependent
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))))
    (u : ℕ → W1p0 volume Omega 2)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ u i.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 : W1p.value (femCombo (fun j : Fin 2 ↦ u j.1) c : W1p volume Omega 2) =
      W1p.value (femCombo (fun j : Fin 2 ↦ u j.1) 0 : W1p volume Omega 2) :=
    congrArg (fun x : W1p0 volume Omega 2 ↦ W1p.value (x : W1p volume Omega 2))
      (hc.trans (femCombo_zero _).symm)
  rw [value_femCombo, value_femCombo] at h0
  have hinner := congrArg (fun x ↦ ⟪basis i.1, x⟫_ℝ) h0
  have hinner_eq : ∀ a b : ℕ, ⟪basis a, basis b⟫_ℝ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp basis.orthonormal
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, inner_zero_right, inner_sum,
    real_inner_smul_right, hval, hinner_eq] at hinner
  fin_cases i <;> simpa [Fin.sum_univ_two] using hinner

private lemma dirichletEigenPair_mass
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))))
    (u : ℕ → W1p0 volume Omega 2)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) :
    femMassMatrix (fun i : Fin 2 ↦ u i.1) = 1 := by
  have hinner_eq : ∀ i j : ℕ, ⟪basis i, basis j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp basis.orthonormal
  ext i j; rw [femMassMatrix_apply, hval, hval, hinner_eq, Matrix.one_apply]
  simp only [Fin.ext_iff, eq_comm]

private lemma dirichletEigenPair_stiffness
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))))
    (kappa : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    femStiffnessMatrix (fun i : Fin 2 ↦ u i.1) = Matrix.diagonal ![kappa 0, kappa 1] := by
  have hinner_eq : ∀ i j : ℕ, ⟪basis i, basis j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp basis.orthonormal
  ext i j; rw [femStiffnessMatrix_apply, dirichletGradForm_apply,
    inner_gradient_eq_energyFormH1, heig, hval, hval, hinner_eq, Matrix.diagonal_apply]
  split_ifs with h1' h2' h2'
  · rw [mul_one, h2']; fin_cases j <;> rfl
  · exact absurd (Fin.ext h1').symm h2'
  · exact absurd (congrArg Fin.val h2').symm h1'
  · ring

private theorem fem_dirichletEigen_dim2_witness
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {rho T₀ : ℝ} (hrho : 0 < rho) (hT₀ : 0 < T₀) :
    ∃ (φ : Fin 2 → W1p0 volume Omega 2) (kappa₀ kappa₁ C : ℝ),
      0 < kappa₀ ∧ kappa₀ ≤ kappa₁ ∧ 0 < C ∧ LinearIndependent ℝ φ ∧
      femMassMatrix φ = 1 ∧ femStiffnessMatrix φ = Matrix.diagonal ![kappa₀, kappa₁] ∧
      femWhitenedMatrix φ = Matrix.diagonal ![kappa₀, kappa₁] ∧
      ∀ {T : ℝ}, T ∈ Set.Ioc (0 : ℝ) T₀ → ∀ f g : Fin 2 → ℝ,
        femCoeffSolution φ rho f g (femSteeringControlCoeff φ rho f g T) T = 0 ∧
        Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) ≤
          C * T ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖W1p.value (femCombo φ f : W1p volume Omega 2)‖ ^ 2 +
              ‖W1p.value (femCombo φ g : W1p volume Omega 2)‖ ^ 2) := by
  obtain ⟨basis, kappa, (u : ℕ → W1p0 volume Omega 2), hpos0, hmono, _, _, hval, heig, _⟩ :=
    PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
      (n := 1) hOmega_bdd hOmega_ne
  have hli := dirichletEigenPair_linearIndependent basis u hval
  have hmass := dirichletEigenPair_mass basis u hval
  have hstiff := dirichletEigenPair_stiffness basis kappa u hval heig
  have hwhite :
      femWhitenedMatrix (fun i : Fin 2 ↦ u i.1) = Matrix.diagonal ![kappa 0, kappa 1] := by
    have hsqrt : femMassSqrt (fun i : Fin 2 ↦ u i.1) = 1 := by
      rw [femMassSqrt_def, hmass]; exact CFC.sqrt_one
    rw [femWhitenedMatrix_def, hsqrt, inv_one, Matrix.one_mul, Matrix.mul_one, hstiff]
  obtain ⟨C, hC, hbound⟩ := fem_null_controllability_uniform_bound hOmega_bdd hrho hT₀
  exact ⟨fun i ↦ u i.1, kappa 0, kappa 1, C, hpos0, hmono (Nat.zero_le 1), hC, hli, hmass,
    hstiff, hwhite, fun hT f g ↦ hbound (fun i ↦ u i.1) hli hT f g⟩

/-- Concrete non-vacuity witness on $\Omega = (0, \pi)^2 \subset \mathbb{R}^2$ ($N = 2$),
exhibiting two linearly independent $H_0^1(\Omega)$ Dirichlet eigenfunctions with
$M_2 = I_2$, $S_2 = D_2 = \mathrm{diag}(\kappa_0, \kappa_1)$, and the uniform $T^{-3/2}$
null-controllability bound. -/
theorem fem_piSquare_dim2_witness {rho T₀ : ℝ} (hrho : 0 < rho) (hT₀ : 0 < T₀) :
    ∃ (φ : Fin 2 → W1p0 volume (openSquareDomain Real.pi) 2) (kappa₀ kappa₁ C : ℝ),
      0 < kappa₀ ∧ kappa₀ ≤ kappa₁ ∧ 0 < C ∧ LinearIndependent ℝ φ ∧
      femMassMatrix φ = 1 ∧ femStiffnessMatrix φ = Matrix.diagonal ![kappa₀, kappa₁] ∧
      femWhitenedMatrix φ = Matrix.diagonal ![kappa₀, kappa₁] ∧
      ∀ {T : ℝ}, T ∈ Set.Ioc (0 : ℝ) T₀ → ∀ f g : Fin 2 → ℝ,
        femCoeffSolution φ rho f g (femSteeringControlCoeff φ rho f g T) T = 0 ∧
        Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖W1p.value (femSteeringControl φ rho f g T t :
            W1p volume (openSquareDomain Real.pi) 2)‖ ^ 2) ≤
          C * T ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖W1p.value (femCombo φ f :
                W1p volume (openSquareDomain Real.pi) 2)‖ ^ 2 +
              ‖W1p.value (femCombo φ g : W1p volume (openSquareDomain Real.pi) 2)‖ ^ 2) :=
  fem_dirichletEigen_dim2_witness (isBounded_openSquareDomain Real.pi)
    (nonempty_openSquareDomain Real.pi_pos) hrho hT₀

end MeshRegularityAndWitnesses

/-! ### 6. Section 4.1 Fully-Discrete Backward-Euler FEM Scheme and Algorithm 1 -/

section BackwardEulerAndAlgorithm1

variable {Omega : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Variational backward-Euler time-step relation (`\eqref{FEMVFTD}`) on `femSubspace φ` for
step size `dt` and damping parameter `rho`. -/
def IsFemBackwardEulerStep {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho dt : ℝ)
    (vPrev wPrev uNext vNext wNext : W1p0 volume Omega 2) : Prop :=
  (∀ ψ ∈ femSubspace φ,
    ⟪W1p.value (vNext : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
      dt * dirichletGradForm Omega wNext ψ +
      ⟪W1p.value (vPrev : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ) ∧
  (∀ ψ ∈ femSubspace φ,
    ⟪W1p.value (wNext : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
      ⟪W1p.value (wPrev : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ -
      dt * (dirichletGradForm Omega vNext ψ + rho * dirichletGradForm Omega wNext ψ -
        ⟪W1p.value (uNext : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ))

/-- Definitional characterization of `IsFemBackwardEulerStep`. -/
theorem isFemBackwardEulerStep_iff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho dt : ℝ)
    (vPrev wPrev uNext vNext wNext : W1p0 volume Omega 2) :
    IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext vNext wNext ↔
      (∀ ψ ∈ femSubspace φ,
        ⟪W1p.value (vNext : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
          dt * dirichletGradForm Omega wNext ψ +
          ⟪W1p.value (vPrev : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ) ∧
      (∀ ψ ∈ femSubspace φ,
        ⟪W1p.value (wNext : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
          ⟪W1p.value (wPrev : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ -
          dt * (dirichletGradForm Omega vNext ψ + rho * dirichletGradForm Omega wNext ψ -
            ⟪W1p.value (uNext : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ)) :=
  Iff.rfl

private def basisInnerVec {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (u : W1p0 volume Omega 2) : Fin N → ℝ :=
  fun i ↦ ⟪W1p.value (u : W1p volume Omega 2), W1p.value (φ i : W1p volume Omega 2)⟫_ℝ

private lemma inner_value_femCombo_right {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (u : W1p0 volume Omega 2) (d : Fin N → ℝ) :
    ⟪W1p.value (u : W1p volume Omega 2), W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
      d ⬝ᵥ basisInnerVec φ u := by
  rw [value_femCombo, inner_sum]
  simp only [real_inner_smul_right, dotProduct, basisInnerVec]

private lemma basisInnerVec_femCombo {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) :
    basisInnerVec φ (femCombo φ c) = femMassMatrix φ *ᵥ c := by
  ext i
  simp [basisInnerVec, value_femCombo, sum_inner, real_inner_smul_left, Matrix.mulVec,
    dotProduct, femMassMatrix_apply, mul_comm]

private lemma backwardEulerBlockMatrix_mulVec_elim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho dt : ℝ) (u v : ι → ℝ) :
    backwardEulerBlockMatrix D rho dt *ᵥ Sum.elim u v =
      Sum.elim (u - dt • (D *ᵥ v)) (dt • (D *ᵥ u) + (v + (rho * dt) • (D *ᵥ v))) := by
  rw [backwardEulerBlockMatrix_def, Matrix.fromBlocks_mulVec]
  ext s; cases s with
  | inl i => simp [Matrix.neg_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]
  | inr i =>
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

private lemma isFemBackwardEulerStep_femCombo_iff {N : ℕ}
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    (rho dt : ℝ) (vPrev wPrev uNext : W1p0 volume Omega 2) (vC wC : Fin N → ℝ) :
    IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext (femCombo φ vC) (femCombo φ wC) ↔
      backwardEulerBlockMatrix (femWhitenedMatrix φ) rho dt *ᵥ
          Sum.elim (femMassSqrt φ *ᵥ vC) (femMassSqrt φ *ᵥ wC) =
        Sum.elim ((femMassSqrt φ)⁻¹ *ᵥ basisInnerVec φ vPrev)
          ((femMassSqrt φ)⁻¹ *ᵥ (basisInnerVec φ wPrev + dt • basisInnerVec φ uNext)) := by
  have hR_inv := femMassSqrt_mul_inv hφ; have hinv_R := inv_femMassSqrt_mul hφ
  have hS : ∀ c, (femMassSqrt φ)⁻¹ *ᵥ (femStiffnessMatrix φ *ᵥ c) =
      femWhitenedMatrix φ *ᵥ (femMassSqrt φ *ᵥ c) := fun c ↦ by
    rw [femWhitenedMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hinv_R, Matrix.mul_one]
  have hM : ∀ c, (femMassSqrt φ)⁻¹ *ᵥ (femMassMatrix φ *ᵥ c) = femMassSqrt φ *ᵥ c := fun c ↦ by
    rw [← femMassSqrt_mul_self φ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv_R, Matrix.one_mul]
  have hR_inj : ∀ a b : Fin N → ℝ, (femMassSqrt φ)⁻¹ *ᵥ a = (femMassSqrt φ)⁻¹ *ᵥ b ↔ a = b :=
    fun a b ↦ ⟨fun h ↦ by
      have h' := congrArg (femMassSqrt φ *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec,
        Matrix.one_mulVec] at h', fun h ↦ by rw [h]⟩
  rw [isFemBackwardEulerStep_iff]; simp_rw [forall_mem_femSubspace_iff]
  have h1_iff : (∀ d : Fin N → ℝ,
      ⟪W1p.value (femCombo φ vC : W1p volume Omega 2),
          W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
        dt * dirichletGradForm Omega (femCombo φ wC) (femCombo φ d) +
        ⟪W1p.value (vPrev : W1p volume Omega 2),
          W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ) ↔
      femMassSqrt φ *ᵥ vC - dt • (femWhitenedMatrix φ *ᵥ (femMassSqrt φ *ᵥ wC)) =
        (femMassSqrt φ)⁻¹ *ᵥ basisInnerVec φ vPrev := by
    have hdot : (∀ d : Fin N → ℝ, d ⬝ᵥ (femMassMatrix φ *ᵥ vC) =
        dt * (d ⬝ᵥ (femStiffnessMatrix φ *ᵥ wC)) + d ⬝ᵥ basisInnerVec φ vPrev) ↔
        femMassMatrix φ *ᵥ vC - dt • (femStiffnessMatrix φ *ᵥ wC) = basisInnerVec φ vPrev := by
      rw [← forall_dotProduct_eq_iff]; refine forall_congr' fun d ↦ ?_
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; constructor <;> intro h <;> linarith
    simp_rw [← dotProduct_mulVec_femMassMatrix, ← dotProduct_mulVec_femStiffnessMatrix,
      inner_value_femCombo_right]
    rw [hdot, ← hR_inj, Matrix.mulVec_sub, Matrix.mulVec_smul, hM, hS]
  have h2_iff : (∀ d : Fin N → ℝ,
      ⟪W1p.value (femCombo φ wC : W1p volume Omega 2),
          W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
        ⟪W1p.value (wPrev : W1p volume Omega 2),
            W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ -
        dt * (dirichletGradForm Omega (femCombo φ vC) (femCombo φ d) +
          rho * dirichletGradForm Omega (femCombo φ wC) (femCombo φ d) -
          ⟪W1p.value (uNext : W1p volume Omega 2),
            W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ)) ↔
      dt • (femWhitenedMatrix φ *ᵥ (femMassSqrt φ *ᵥ vC)) +
        (femMassSqrt φ *ᵥ wC + (rho * dt) • (femWhitenedMatrix φ *ᵥ (femMassSqrt φ *ᵥ wC))) =
          (femMassSqrt φ)⁻¹ *ᵥ (basisInnerVec φ wPrev + dt • basisInnerVec φ uNext) := by
    have hdot : (∀ d : Fin N → ℝ, d ⬝ᵥ (femMassMatrix φ *ᵥ wC) = d ⬝ᵥ basisInnerVec φ wPrev -
        dt * (d ⬝ᵥ (femStiffnessMatrix φ *ᵥ vC) + rho * (d ⬝ᵥ (femStiffnessMatrix φ *ᵥ wC)) -
          d ⬝ᵥ basisInnerVec φ uNext)) ↔
        dt • (femStiffnessMatrix φ *ᵥ vC) +
          (femMassMatrix φ *ᵥ wC + (rho * dt) • (femStiffnessMatrix φ *ᵥ wC)) =
          basisInnerVec φ wPrev + dt • basisInnerVec φ uNext := by
      rw [← forall_dotProduct_eq_iff]; refine forall_congr' fun d ↦ ?_
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; constructor <;> intro h <;> linarith
    simp_rw [← dotProduct_mulVec_femMassMatrix, ← dotProduct_mulVec_femStiffnessMatrix,
      inner_value_femCombo_right]
    rw [hdot, ← hR_inj, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hS, hM, hS]
  rw [h1_iff, h2_iff, backwardEulerBlockMatrix_mulVec_elim]
  constructor
  · rintro ⟨ha, hb⟩; rw [ha, hb]
  · intro h; exact ⟨congrArg (fun z ↦ z ∘ Sum.inl) h, congrArg (fun z ↦ z ∘ Sum.inr) h⟩

private lemma exists_femBackwardEuler_coeff {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) (vPrev wPrev uNext : W1p0 volume Omega 2) :
    ∃ p : (Fin N → ℝ) × (Fin N → ℝ),
      IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext (femCombo φ p.1) (femCombo φ p.2) := by
  have hR_inv := femMassSqrt_mul_inv hφ
  have hD := posDef_femWhitenedMatrix hOmega_bdd hφ
  obtain ⟨x, hx_sol, _⟩ :=
    existsUnique_backwardEuler_step hD hrho hdt
      (Sum.elim ((femMassSqrt φ)⁻¹ *ᵥ basisInnerVec φ vPrev)
        ((femMassSqrt φ)⁻¹ *ᵥ (basisInnerVec φ wPrev + dt • basisInnerVec φ uNext)))
  obtain ⟨vC, hvC⟩ : ∃ vC, vC = (femMassSqrt φ)⁻¹ *ᵥ (x ∘ Sum.inl) := ⟨_, rfl⟩
  obtain ⟨wC, hwC⟩ : ∃ wC, wC = (femMassSqrt φ)⁻¹ *ᵥ (x ∘ Sum.inr) := ⟨_, rfl⟩
  have hsum : Sum.elim (femMassSqrt φ *ᵥ vC) (femMassSqrt φ *ᵥ wC) = x := by
    have h1 : femMassSqrt φ *ᵥ vC = x ∘ Sum.inl := by
      rw [hvC, Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec]
    have h2 : femMassSqrt φ *ᵥ wC = x ∘ Sum.inr := by
      rw [hwC, Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec]
    rw [h1, h2]; ext s; cases s <;> rfl
  exact ⟨(vC, wC),
    (isFemBackwardEulerStep_femCombo_iff hφ rho dt vPrev wPrev uNext vC wC).mpr
      (by rw [hsum]; exact hx_sol)⟩

private lemma unique_femBackwardEuler_coeff {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) (vPrev wPrev uNext : W1p0 volume Omega 2)
    (p q : (Fin N → ℝ) × (Fin N → ℝ))
    (hp : IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext (femCombo φ p.1) (femCombo φ p.2))
    (hq : IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext (femCombo φ q.1) (femCombo φ q.2)) :
    q = p := by
  have hinv_R := inv_femMassSqrt_mul hφ
  have hD := posDef_femWhitenedMatrix hOmega_bdd hφ
  obtain ⟨_, _, hx_uniq⟩ :=
    existsUnique_backwardEuler_step hD hrho hdt
      (Sum.elim ((femMassSqrt φ)⁻¹ *ᵥ basisInnerVec φ vPrev)
        ((femMassSqrt φ)⁻¹ *ᵥ (basisInnerVec φ wPrev + dt • basisInnerVec φ uNext)))
  have h1 := hx_uniq (Sum.elim (femMassSqrt φ *ᵥ p.1) (femMassSqrt φ *ᵥ p.2))
    ((isFemBackwardEulerStep_femCombo_iff hφ rho dt vPrev wPrev uNext p.1 p.2).mp hp)
  have h2 := hx_uniq (Sum.elim (femMassSqrt φ *ᵥ q.1) (femMassSqrt φ *ᵥ q.2))
    ((isFemBackwardEulerStep_femCombo_iff hφ rho dt vPrev wPrev uNext q.1 q.2).mp hq)
  have heq : Sum.elim (femMassSqrt φ *ᵥ q.1) (femMassSqrt φ *ᵥ q.2) =
      Sum.elim (femMassSqrt φ *ᵥ p.1) (femMassSqrt φ *ᵥ p.2) := h2.trans h1.symm
  have hfst : q.1 = p.1 := by
    have ha : femMassSqrt φ *ᵥ q.1 = femMassSqrt φ *ᵥ p.1 :=
      funext fun i ↦ congrFun heq (Sum.inl i)
    have hb := congrArg ((femMassSqrt φ)⁻¹ *ᵥ ·) ha
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_R, Matrix.one_mulVec,
      Matrix.one_mulVec] at hb
  have hsnd : q.2 = p.2 := by
    have ha : femMassSqrt φ *ᵥ q.2 = femMassSqrt φ *ᵥ p.2 :=
      funext fun i ↦ congrFun heq (Sum.inr i)
    have hb := congrArg ((femMassSqrt φ)⁻¹ *ᵥ ·) ha
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_R, Matrix.one_mulVec,
      Matrix.one_mulVec] at hb
  exact Prod.ext hfst hsnd

/-- Unconditional unique solvability of the variational backward-Euler FEM step (`\eqref{FEMVFTD}`)
on `femSubspace φ` for every $\rho > 0$ and every $\Delta t > 0$. -/
theorem existsUnique_femBackwardEuler_variational {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) (vPrev wPrev uNext : W1p0 volume Omega 2) :
    ∃ vNext ∈ femSubspace φ, ∃ wNext ∈ femSubspace φ,
      IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext vNext wNext ∧
      ∀ v' ∈ femSubspace φ, ∀ w' ∈ femSubspace φ,
        IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext v' w' → v' = vNext ∧ w' = wNext := by
  refine Exists.elim
    (exists_femBackwardEuler_coeff hOmega_bdd hφ hrho hdt vPrev wPrev uNext) fun p hsol ↦ ?_
  have hv_mem : femCombo φ p.1 ∈ femSubspace φ :=
    (mem_femSubspace_iff φ (femCombo φ p.1)).mpr ⟨p.1, rfl⟩
  have hw_mem : femCombo φ p.2 ∈ femSubspace φ :=
    (mem_femSubspace_iff φ (femCombo φ p.2)).mpr ⟨p.2, rfl⟩
  refine ⟨femCombo φ p.1, hv_mem, femCombo φ p.2, hw_mem, hsol, ?_⟩
  intro v' hv' w' hw' hstep
  obtain ⟨vc', hvc'⟩ := (mem_femSubspace_iff φ v').mp hv'
  obtain ⟨wc', hwc'⟩ := (mem_femSubspace_iff φ w').mp hw'
  rw [hvc', hwc'] at hstep
  have hp := unique_femBackwardEuler_coeff hOmega_bdd hφ hrho hdt vPrev wPrev uNext p (vc', wc')
    hsol hstep
  exact ⟨hvc'.trans (congrArg (femCombo φ) (congrArg Prod.fst hp)),
    hwc'.trans (congrArg (femCombo φ) (congrArg Prod.snd hp))⟩

/-- Unique solvability of `\eqref{FEMVFTD}` under the small-step condition $\Delta t < 1/\rho$
noted in Section 4.1 (`line 1076`), deduced immediately from
`existsUnique_femBackwardEuler_variational`. -/
theorem existsUnique_femBackwardEuler_variational_of_lt_inv {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) (_ : dt < 1 / rho)
    (vPrev wPrev uNext : W1p0 volume Omega 2) :
    ∃ vNext ∈ femSubspace φ, ∃ wNext ∈ femSubspace φ,
      IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext vNext wNext ∧
      ∀ v' ∈ femSubspace φ, ∀ w' ∈ femSubspace φ,
        IsFemBackwardEulerStep φ rho dt vPrev wPrev uNext v' w' → v' = vNext ∧ w' = wNext :=
  existsUnique_femBackwardEuler_variational hOmega_bdd hφ hrho hdt vPrev wPrev uNext

/-- Equivalence between the variational elliptic projection (`\eqref{FEMNCA}` / `\eqref{FEMNCAMU1}`)
and the matrix formula $c = -S_N^{-1} M_N g$. -/
theorem femNCA_variational_iff {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (c g : Fin N → ℝ) :
    (∀ ψ ∈ femSubspace φ,
      dirichletGradForm Omega (femCombo φ c) ψ =
        -⟪W1p.value (femCombo φ g : W1p volume Omega 2), W1p.value (ψ : W1p volume Omega 2)⟫_ℝ) ↔
      c = -(((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) *ᵥ g) := by
  have hS := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femStiffnessMatrix hOmega_bdd hφ)
  simp_rw [forall_mem_femSubspace_iff]; constructor
  · intro h
    have hmul : femStiffnessMatrix φ *ᵥ c = -(femMassMatrix φ *ᵥ g) := by
      rw [← forall_dotProduct_eq_iff]; intro d; have hd := h d
      rwa [← dotProduct_mulVec_femStiffnessMatrix, ← dotProduct_mulVec_femMassMatrix,
        ← dotProduct_neg] at hd
    have h' := congrArg ((femStiffnessMatrix φ)⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec] at h'
  · rintro rfl d
    rw [← dotProduct_mulVec_femStiffnessMatrix, ← dotProduct_mulVec_femMassMatrix,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc (femStiffnessMatrix φ),
      Matrix.mul_nonsing_inv _ hS, Matrix.one_mul, dotProduct_neg]

/-- Coefficient-space backward-Euler step mapping `(vPrev, wPrev, uNext)` to `(vNext, wNext)`. -/
def femBackwardEulerCoeffStep {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (rho dt : ℝ) (vPrev wPrev uNext : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let R := femMassSqrt φ
  let sol := backwardEulerBlockMatrixInv (femWhitenedMatrix φ) rho dt *ᵥ
    Sum.elim (R *ᵥ vPrev) (R *ᵥ wPrev + dt • (R *ᵥ uNext))
  (R⁻¹ *ᵥ (sol ∘ Sum.inl), R⁻¹ *ᵥ (sol ∘ Sum.inr))

private lemma femBackwardEulerCoeffStep_spec {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) (vPrev wPrev uNext : Fin N → ℝ) :
    let next := femBackwardEulerCoeffStep φ rho dt vPrev wPrev uNext
    IsFemBackwardEulerStep φ rho dt (femCombo φ vPrev) (femCombo φ wPrev) (femCombo φ uNext)
      (femCombo φ next.1) (femCombo φ next.2) := by
  intro next; let R := femMassSqrt φ
  have hR_inv := femMassSqrt_mul_inv hφ; have hinv_R := inv_femMassSqrt_mul hφ
  have hD := posDef_femWhitenedMatrix hOmega_bdd hφ
  have hM : ∀ c, R⁻¹ *ᵥ (femMassMatrix φ *ᵥ c) = R *ᵥ c := fun c ↦ by
    rw [← femMassSqrt_mul_self φ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv_R, Matrix.one_mul]
  rw [isFemBackwardEulerStep_femCombo_iff hφ, basisInnerVec_femCombo, basisInnerVec_femCombo,
    basisInnerVec_femCombo, Matrix.mulVec_add, Matrix.mulVec_smul, hM, hM, hM]
  have hsum : Sum.elim (R *ᵥ next.1) (R *ᵥ next.2) =
      backwardEulerBlockMatrixInv (femWhitenedMatrix φ) rho dt *ᵥ
        Sum.elim (R *ᵥ vPrev) (R *ᵥ wPrev + dt • (R *ᵥ uNext)) := by
    ext s; cases s <;>
    · change (R *ᵥ (R⁻¹ *ᵥ _)) _ = _; rw [Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec]; rfl
  rw [hsum, Matrix.mulVec_mulVec, backwardEulerBlockMatrix_mul_inv hD hrho hdt, Matrix.one_mulVec]

/-- Coefficient-space homogeneous backward-Euler iteration for Algorithm 1. -/
def femAlg1HomCoeff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (rho dt : ℝ) (f g : Fin N → ℝ) : ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (f, g)
  | j + 1 => let p := femAlg1HomCoeff φ rho dt f g j; femBackwardEulerCoeffStep φ rho dt p.1 p.2 0

/-- Homogeneous backward-Euler state pair $(\tilde{v}_h^j, \tilde{w}_h^j) \in V_N \times V_N$
in Algorithm 1 (`\eqref{FEMHVFTDALG}`). -/
def femAlg1HomState {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : W1p0 volume Omega 2 × W1p0 volume Omega 2 :=
  let p := femAlg1HomCoeff φ rho (T / m) f g j; (femCombo φ p.1, femCombo φ p.2)

/-- Definitional unfolding of `femAlg1HomState`. -/
theorem femAlg1HomState_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) :
    femAlg1HomState φ rho T m f g j =
      (femCombo φ (femAlg1HomCoeff φ rho (T / m) f g j).1,
        femCombo φ (femAlg1HomCoeff φ rho (T / m) f g j).2) := rfl

/-- First control component $\mu_{0,h}^{j+1} = -f_T(t_{j+1})(\rho \tilde{v}_h^{j+1} +
\tilde{w}_h^{j+1})$ in Algorithm 1 (`\eqref{MU0ADA}`). -/
def femAlg1Mu0 {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : W1p0 volume Omega 2 :=
  let tNext := ((j + 1 : ℕ) : ℝ) * (T / m); let st := femAlg1HomState φ rho T m f g (j + 1)
  (-(triggianiWeight 1 T tNext)) • (rho • st.1 + st.2)

/-- Definitional unfolding of `femAlg1Mu0`. -/
theorem femAlg1Mu0_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) :
    femAlg1Mu0 φ rho T m f g j =
      (-(triggianiWeight 1 T (((j + 1 : ℕ) : ℝ) * (T / m)))) •
        (rho • (femAlg1HomState φ rho T m f g (j + 1)).1 +
          (femAlg1HomState φ rho T m f g (j + 1)).2) := rfl

/-- Coefficient vector of the auxiliary function $G_h^{j+1}$ in Algorithm 1 (`\eqref{NCALG}`). -/
def femAlg1GCoeff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : Fin N → ℝ :=
  let dt := T / m; let tNext := ((j + 1 : ℕ) : ℝ) * dt
  let v1 := (femAlg1HomCoeff φ rho dt f g (j + 1)).1
  let v2 := (femAlg1HomCoeff φ rho dt f g (j + 2)).1
  (triggianiWeight 1 T tNext / dt) • (v2 - v1) + (deriv (triggianiWeight 1 T) tNext) • v1

/-- Auxiliary function $G_h^{j+1} \in V_N$ in Algorithm 1 (`\eqref{NCALG}`). -/
def femAlg1G {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : W1p0 volume Omega 2 :=
  femCombo φ (femAlg1GCoeff φ rho T m f g j)

/-- Expansion of `femAlg1G` in terms of `femAlg1HomState` (`\eqref{NCALG}`). -/
theorem femAlg1G_eq {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) :
    femAlg1G φ rho T m f g j =
      (triggianiWeight 1 T (((j + 1 : ℕ) : ℝ) * (T / m)) / (T / m)) •
          ((femAlg1HomState φ rho T m f g (j + 2)).1 -
            (femAlg1HomState φ rho T m f g (j + 1)).1) +
        (deriv (triggianiWeight 1 T) (((j + 1 : ℕ) : ℝ) * (T / m))) •
          (femAlg1HomState φ rho T m f g (j + 1)).1 := by
  simp only [femAlg1G, femAlg1GCoeff, femAlg1HomState_def, femCombo_add, femCombo_smul,
    femCombo_sub]

/-- Second control component $(\mu_{1,h}^{j+1})' \in V_N$ solving the elliptic projection
`\eqref{FEMNCAMU1}`. -/
def femAlg1Mu1Deriv {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : W1p0 volume Omega 2 :=
  femCombo φ (-(((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) *ᵥ femAlg1GCoeff φ rho T m f g j))

/-- Coefficient vector of the discrete control $u_h^{j+1}$ in Algorithm 1. -/
def femAlg1ControlCoeff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : Fin N → ℝ :=
  let dt := T / m; let tNext := ((j + 1 : ℕ) : ℝ) * dt
  let st := femAlg1HomCoeff φ rho dt f g (j + 1)
  (-(triggianiWeight 1 T tNext)) • (rho • st.1 + st.2) -
    ((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) *ᵥ femAlg1GCoeff φ rho T m f g j

/-- Discrete control $u_h^{j+1} = \mu_{0,h}^{j+1} + (\mu_{1,h}^{j+1})'$ in Algorithm 1. -/
def femAlg1Control {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : W1p0 volume Omega 2 :=
  femAlg1Mu0 φ rho T m f g j + femAlg1Mu1Deriv φ rho T m f g j

private lemma femAlg1Control_eq_femCombo {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (rho T : ℝ) (m : ℕ) (f g : Fin N → ℝ) (j : ℕ) :
    femAlg1Control φ rho T m f g j = femCombo φ (femAlg1ControlCoeff φ rho T m f g j) := by
  simp only [femAlg1Control, femAlg1Mu0_def, femAlg1HomState_def, femAlg1Mu1Deriv,
    femAlg1ControlCoeff, ← femCombo_smul, ← femCombo_add, sub_eq_add_neg]

/-- Coefficient-space controlled backward-Euler trajectory in Algorithm 1. -/
def femAlg1StateCoeff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) : ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (f, g)
  | j + 1 =>
    let p := femAlg1StateCoeff φ rho T m f g j
    femBackwardEulerCoeffStep φ rho (T / m) p.1 p.2 (femAlg1ControlCoeff φ rho T m f g j)

/-- Controlled backward-Euler state trajectory $(v_h^j, w_h^j) \in V_N \times V_N$ in
Algorithm 1 (`\eqref{FEMVFTDALG}`). -/
def femAlg1State {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho T : ℝ) (m : ℕ)
    (f g : Fin N → ℝ) (j : ℕ) : W1p0 volume Omega 2 × W1p0 volume Omega 2 :=
  let p := femAlg1StateCoeff φ rho T m f g j; (femCombo φ p.1, femCombo φ p.2)

/-- Complete verification of Algorithm 1: `femAlg1HomState`, `femAlg1Mu0`, `femAlg1G`,
`femAlg1Mu1Deriv`, `femAlg1Control`, and `femAlg1State` satisfy the initial conditions and
every variational step equation (`\eqref{FEMHVFTDALG}`, `\eqref{FEMNCAMU1}`, `\eqref{NCALG}`,
`\eqref{FEMVFTDALG}`) for all $j \in \mathbb{N}$. -/
theorem femAlg1_satisfies_equations {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    {rho T : ℝ} {m : ℕ} (hrho : 0 < rho) (hT : 0 < T) (hm : 0 < m) (f g : Fin N → ℝ) :
    femAlg1State φ rho T m f g 0 = (femCombo φ f, femCombo φ g) ∧
    femAlg1HomState φ rho T m f g 0 = (femCombo φ f, femCombo φ g) ∧
    (∀ j : ℕ,
      IsFemBackwardEulerStep φ rho (T / m) (femAlg1HomState φ rho T m f g (j + 1)).1
        (femAlg1HomState φ rho T m f g (j + 1)).2 0
        (femAlg1HomState φ rho T m f g (j + 2)).1 (femAlg1HomState φ rho T m f g (j + 2)).2 ∧
      (∀ ψ ∈ femSubspace φ,
        dirichletGradForm Omega (femAlg1Mu1Deriv φ rho T m f g j) ψ =
          -⟪W1p.value (femAlg1G φ rho T m f g j : W1p volume Omega 2),
            W1p.value (ψ : W1p volume Omega 2)⟫_ℝ) ∧
      femAlg1Control φ rho T m f g j =
        femAlg1Mu0 φ rho T m f g j + femAlg1Mu1Deriv φ rho T m f g j ∧
      IsFemBackwardEulerStep φ rho (T / m) (femAlg1State φ rho T m f g j).1
        (femAlg1State φ rho T m f g j).2 (femAlg1Control φ rho T m f g j)
        (femAlg1State φ rho T m f g (j + 1)).1 (femAlg1State φ rho T m f g (j + 1)).2) := by
  have hdt : 0 < T / m := div_pos hT (Nat.cast_pos.mpr hm)
  refine ⟨rfl, rfl, fun j ↦ ⟨?_, ?_, rfl, ?_⟩⟩
  · simpa only [femAlg1HomState_def, femAlg1HomCoeff, femCombo_zero] using
      femBackwardEulerCoeffStep_spec hOmega_bdd hφ hrho hdt
        (femAlg1HomCoeff φ rho (T / m) f g (j + 1)).1
        (femAlg1HomCoeff φ rho (T / m) f g (j + 1)).2 0
  · exact (femNCA_variational_iff hOmega_bdd hφ _ _).mpr rfl
  · rw [femAlg1Control_eq_femCombo]
    exact femBackwardEulerCoeffStep_spec hOmega_bdd hφ hrho hdt
      (femAlg1StateCoeff φ rho T m f g j).1 (femAlg1StateCoeff φ rho T m f g j).2
      (femAlg1ControlCoeff φ rho T m f g j)

end BackwardEulerAndAlgorithm1

end Papers.arxiv_2209_08486
