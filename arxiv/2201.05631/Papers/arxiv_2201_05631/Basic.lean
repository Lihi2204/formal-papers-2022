module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliana Gabriela Gheorghe, "Fine
   proprieties of Lemoine point and the inscribed conic", arXiv:2201.05631,
   https://arxiv.org/abs/2201.05631. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.BarycentricLine
public import Mathlib.Geometry.Euclidean.Altitude

/-!
# Basic Triangle Centers, Altitude Feet, Complement, Isotomic Conjugation, and Lemoine Hexagon

Foundational Euclidean triangle constructions for *Fine proprieties of Lemoine point and the
inscribed conic* (`arXiv:2201.05631`), built on `Affine.Triangle`, `EuclideanGeometry.baryPoint`,
`EuclideanGeometry.symmedianPoint`, `EuclideanGeometry.baryOrthocenter`, and
`EuclideanGeometry.baryLine`.

## Main declarations
* `sideMidpointA`, `sideMidpointB`, `sideMidpointC`: side midpoints of a triangle and their
  homogeneous barycentric coordinates `(0, 1, 1)`, `(1, 0, 1)`, `(1, 1, 0)`.
* `baryAltitudeFootA`, `baryAltitudeFootB`, `baryAltitudeFootC`, `orthicMidpointA`,
  `orthicMidpointB`, `orthicMidpointC`, `altitudeMidpointA`, `altitudeMidpointB`,
  `altitudeMidpointC`: altitude feet (bridged to `Affine.Simplex.altitudeFoot`), midpoints of
  the sides of the orthic triangle, and midpoints of the altitudes.
* `complement`, `isotomicConjugate`, `IsNonRightTriangle`: homothety of ratio `-1 / 2` centered
  at the centroid, isotomic conjugation on `aff(A, B, C)`, and non-right triangle predicate.
* `symmedianLineA`, `symmedianLineB`, `symmedianLineC`, `IsAntiparallelToBC`, `lemoineHexA₁`,
  `lemoineHexA₂`, `lemoineHexB₁`, `lemoineHexB₂`, `lemoineHexC₁`, `lemoineHexC₂` (with
  definitional unfoldings `lemoineHexA₁_def`, `lemoineHexA₂_def`, `lemoineHexB₁_def`,
  `lemoineHexB₂_def`, `lemoineHexC₁_def`, `lemoineHexC₂_def`): symmedians, antiparallel segments,
  Lemoine hexagon vertices, and antiparallel hexagon diameters.

## Source correspondence
* `main.tex` (`arXiv:2201.05631`), Sections 1--3 (`\ref{fig:ortico}`,
  `\ref{fig:Isotomico}`, `\ref{fig:20070_iconics}`, `\ref{fig:20021_inscript}`).
-/

public section

open EuclideanGeometry
open scoped InnerProductSpace Affine

namespace Papers.arxiv_2201_05631

section AffineComplement

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The complement $\mathrm{complement}_{A,B,C}(X) = G - \frac{1}{2}(X -_{\mathrm{v}} G)$ of $X$
with respect to $\triangle ABC$ (homothety of ratio $-1/2$ at centroid $G$). -/
noncomputable def complement (A B C X : P) : P :=
  (-1 / 2 : ℝ) • (X -ᵥ baryPoint A B C 1 1 1) +ᵥ baryPoint A B C 1 1 1

/-- Definitional unfolding of `complement`. -/
theorem complement_def (A B C X : P) :
    complement A B C X = (-1 / 2 : ℝ) • (X -ᵥ baryPoint A B C 1 1 1) +ᵥ baryPoint A B C 1 1 1 := by
  rfl

/-- Barycentric coordinate formula $\mathrm{complement}_{A,B,C}(\mathrm{bary}_{A,B,C}(u,v,w)) =
\mathrm{bary}_{A,B,C}(v+w, w+u, u+v)$ whenever $u + v + w \ne 0$. -/
theorem complement_baryPoint (A B C : P) {u v w : ℝ} (h : u + v + w ≠ 0) :
    complement A B C (baryPoint A B C u v w) = baryPoint A B C (v + w) (w + u) (u + v) := by
  have h2 : (v + w) + (w + u) + (u + v) ≠ 0 := by
    have : (v + w) + (w + u) + (u + v) = 2 * (u + v + w) := by ring
    rw [this]; exact mul_ne_zero two_ne_zero h
  rw [← vsub_eq_zero_iff_eq, complement_def, vadd_vsub_assoc,
    baryPoint_vsub_baryPoint A B C h (by norm_num : (1 : ℝ) + 1 + 1 ≠ 0),
    baryPoint_vsub_baryPoint A B C (by norm_num : (1 : ℝ) + 1 + 1 ≠ 0) h2,
    smul_add, smul_smul, smul_smul]
  have hden : (v + w) + (w + u) + (u + v) = 2 * (u + v + w) := by ring
  have hc1 : (-1 / 2 : ℝ) * ((u + v + w)⁻¹ * u - (1 + 1 + 1)⁻¹ * 1) +
      ((1 + 1 + 1)⁻¹ * 1 - ((v + w) + (w + u) + (u + v))⁻¹ * (v + w)) = 0 := by
    rw [hden]; field_simp [h]; ring
  have hc2 : (-1 / 2 : ℝ) * ((u + v + w)⁻¹ * v - (1 + 1 + 1)⁻¹ * 1) +
      ((1 + 1 + 1)⁻¹ * 1 - ((v + w) + (w + u) + (u + v))⁻¹ * (w + u)) = 0 := by
    rw [hden]; field_simp [h]; ring
  rw [add_assoc, add_left_comm ((_ : ℝ) • (B -ᵥ C)), ← add_assoc, ← add_smul, hc1, zero_smul,
    zero_add, ← add_smul, hc2, zero_smul]

/-- Complementarity commutes with every $\mathbb{R}$-affine map. -/
theorem map_complement {V₂ P₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (f : P →ᵃ[ℝ] P₂) (A B C X : P) :
    f (complement A B C X) = complement (f A) (f B) (f C) (f X) := by
  rw [complement_def, complement_def, AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub,
    map_baryPoint f A B C (by norm_num : (1 : ℝ) + 1 + 1 ≠ 0)]

end AffineComplement

section EuclideanDefinitions

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Non-right triangle condition $S_A \ne 0 \land S_B \ne 0 \land S_C \ne 0$ ensuring all three
altitude feet are distinct from the vertices and the orthocenter lies off all three sidelines. -/
def IsNonRightTriangle (A B C : P) : Prop :=
  innerFactorA A B C ≠ 0 ∧ innerFactorB A B C ≠ 0 ∧ innerFactorC A B C ≠ 0

/-- Definitional unfolding of `IsNonRightTriangle`. -/
theorem isNonRightTriangle_def (A B C : P) :
    IsNonRightTriangle A B C =
      (innerFactorA A B C ≠ 0 ∧ innerFactorB A B C ≠ 0 ∧ innerFactorC A B C ≠ 0) := by rfl

/-- Equivalence characterization of `IsNonRightTriangle`. -/
@[simp, grind =] theorem isNonRightTriangle_iff {A B C : P} :
    IsNonRightTriangle A B C ↔
      innerFactorA A B C ≠ 0 ∧ innerFactorB A B C ≠ 0 ∧ innerFactorC A B C ≠ 0 := by rfl

/-- Midpoint $M_a$ of side $BC$. -/
noncomputable def sideMidpointA (_A B C : P) : P := midpoint ℝ B C

/-- Midpoint $M_b$ of side $CA$. -/
noncomputable def sideMidpointB (A _B C : P) : P := midpoint ℝ C A

/-- Midpoint $M_c$ of side $AB$. -/
noncomputable def sideMidpointC (A B _C : P) : P := midpoint ℝ A B

/-- Definitional unfolding of `sideMidpointA`. -/
theorem sideMidpointA_def (A B C : P) : sideMidpointA A B C = midpoint ℝ B C := by rfl

/-- Definitional unfolding of `sideMidpointB`. -/
theorem sideMidpointB_def (A B C : P) : sideMidpointB A B C = midpoint ℝ C A := by rfl

/-- Definitional unfolding of `sideMidpointC`. -/
theorem sideMidpointC_def (A B C : P) : sideMidpointC A B C = midpoint ℝ A B := by rfl

private theorem midpoint_eq_vadd (X Y : P) :
    midpoint ℝ X Y = (2⁻¹ : ℝ) • (Y -ᵥ X) +ᵥ X :=
  AffineMap.lineMap_apply X Y (2⁻¹ : ℝ)

/-- Homogeneous barycentric representation of `sideMidpointA`. -/
@[simp] theorem sideMidpointA_eq_baryPoint (A B C : P) :
    sideMidpointA A B C = baryPoint A B C 0 1 1 := by
  rw [← vsub_eq_zero_iff_eq, sideMidpointA_def, midpoint_eq_vadd, vadd_vsub_assoc,
    vsub_baryPoint_left B A B C (by norm_num : (0 : ℝ) + 1 + 1 ≠ 0)]
  simp only [vsub_self, smul_zero, zero_add]
  rw [show B -ᵥ C = -(C -ᵥ B) from (neg_vsub_eq_vsub_rev C B).symm]
  module

/-- Homogeneous barycentric representation of `sideMidpointB`. -/
@[simp] theorem sideMidpointB_eq_baryPoint (A B C : P) :
    sideMidpointB A B C = baryPoint A B C 1 0 1 := by
  rw [← vsub_eq_zero_iff_eq, sideMidpointB_def, midpoint_eq_vadd, vadd_vsub_assoc,
    vsub_baryPoint_left C A B C (by norm_num : (1 : ℝ) + 0 + 1 ≠ 0)]
  simp only [vsub_self, smul_zero, add_zero]
  rw [show C -ᵥ A = -(A -ᵥ C) from (neg_vsub_eq_vsub_rev A C).symm]
  module

/-- Homogeneous barycentric representation of `sideMidpointC`. -/
@[simp] theorem sideMidpointC_eq_baryPoint (A B C : P) :
    sideMidpointC A B C = baryPoint A B C 1 1 0 := by
  rw [← vsub_eq_zero_iff_eq, sideMidpointC_def, midpoint_eq_vadd, vadd_vsub_assoc,
    vsub_baryPoint_left A A B C (by norm_num : (1 : ℝ) + 1 + 0 ≠ 0)]
  simp only [vsub_self, smul_zero, add_zero]
  rw [show A -ᵥ B = -(B -ᵥ A) from (neg_vsub_eq_vsub_rev B A).symm]
  module

/-- Barycentric foot $A_h = \mathrm{bary}_{A,B,C}(0, S_C, S_B)$ of the altitude from $A$ to $BC$. -/
noncomputable def baryAltitudeFootA (A B C : P) : P :=
  baryPoint A B C 0 (innerFactorC A B C) (innerFactorB A B C)

/-- Barycentric foot $B_h = \mathrm{bary}_{A,B,C}(S_C, 0, S_A)$ of the altitude from $B$ to $CA$. -/
noncomputable def baryAltitudeFootB (A B C : P) : P :=
  baryPoint A B C (innerFactorC A B C) 0 (innerFactorA A B C)

/-- Barycentric foot $C_h = \mathrm{bary}_{A,B,C}(S_B, S_A, 0)$ of the altitude from $C$ to $AB$. -/
noncomputable def baryAltitudeFootC (A B C : P) : P :=
  baryPoint A B C (innerFactorB A B C) (innerFactorA A B C) 0

/-- Definitional unfolding of `baryAltitudeFootA`. -/
theorem baryAltitudeFootA_def (A B C : P) :
    baryAltitudeFootA A B C = baryPoint A B C 0 (innerFactorC A B C) (innerFactorB A B C) := by rfl

/-- Definitional unfolding of `baryAltitudeFootB`. -/
theorem baryAltitudeFootB_def (A B C : P) :
    baryAltitudeFootB A B C = baryPoint A B C (innerFactorC A B C) 0 (innerFactorA A B C) := by rfl

/-- Definitional unfolding of `baryAltitudeFootC`. -/
theorem baryAltitudeFootC_def (A B C : P) :
    baryAltitudeFootC A B C = baryPoint A B C (innerFactorB A B C) (innerFactorA A B C) 0 := by rfl

/-- Sum of vertex inner factors $S_B + S_C = \|B -_{\mathrm{v}} C\|^2$. -/
theorem innerFactorB_add_innerFactorC (A B C : P) :
    innerFactorB A B C + innerFactorC A B C = ‖B -ᵥ C‖ ^ 2 := by
  have hB := two_mul_innerFactorB A B C
  have hC := two_mul_innerFactorC A B C
  rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hB hC
  linarith

/-- Sum of vertex inner factors $S_C + S_A = \|C -_{\mathrm{v}} A\|^2$. -/
theorem innerFactorC_add_innerFactorA (A B C : P) :
    innerFactorC A B C + innerFactorA A B C = ‖C -ᵥ A‖ ^ 2 := by
  have hC := two_mul_innerFactorC A B C
  have hA := two_mul_innerFactorA A B C
  rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hC hA
  linarith

/-- Sum of vertex inner factors $S_A + S_B = \|A -_{\mathrm{v}} B\|^2$. -/
theorem innerFactorA_add_innerFactorB (A B C : P) :
    innerFactorA A B C + innerFactorB A B C = ‖A -ᵥ B‖ ^ 2 := by
  have hA := two_mul_innerFactorA A B C
  have hB := two_mul_innerFactorB A B C
  rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hA hB
  linarith

private theorem sq_norm_BC_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖B -ᵥ C‖ ^ 2 := by
  have hd := dist_sq_BC_pos h
  rwa [dist_eq_norm_vsub V B C] at hd

private theorem sq_norm_CA_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖C -ᵥ A‖ ^ 2 := by
  have hd := dist_sq_CA_pos h
  rwa [dist_eq_norm_vsub V C A] at hd

private theorem sq_norm_AB_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖A -ᵥ B‖ ^ 2 := by
  have hd := dist_sq_AB_pos h
  rwa [dist_eq_norm_vsub V A B] at hd

/-- Cyclic permutation of `baryPoint` arguments `(B, C, A; v, w, u) ↦ (A, B, C; u, v, w)`. -/
theorem baryPoint_cycle (A B C : P) (u v w : ℝ) :
    baryPoint B C A v w u = baryPoint A B C u v w := by
  by_cases h : u + v + w = 0
  · have h' : v + w + u = 0 := by linarith
    have hw1 : baryWeights v w u = 0 := by
      ext i; fin_cases i <;> simp [h']
    have hw2 : baryWeights u v w = 0 := by
      ext i; fin_cases i <;> simp [h]
    rw [baryPoint_def, baryPoint_def, hw1, hw2]
    simp [Finset.affineCombination_apply]
  · have h' : v + w + u ≠ 0 := by intro heq; exact h (by linarith)
    rw [← vsub_eq_zero_iff_eq,
      ← vsub_sub_vsub_cancel_right (baryPoint B C A v w u) (baryPoint A B C u v w) A,
      baryPoint_vsub_right B C A A h', baryPoint_vsub_right A B C A h]
    have hden : v + w + u = u + v + w := by ring
    rw [hden]
    simp only [vsub_self, smul_zero, add_zero, zero_add]
    module

/-- `T.altitudeFoot 0` coincides with `baryAltitudeFootA`. -/
theorem altitudeFoot_zero_eq_baryAltitudeFootA (T : Affine.Triangle ℝ P) :
    T.altitudeFoot 0 = baryAltitudeFootA (T.points 0) (T.points 1) (T.points 2) := by
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  have hABC : AffineIndependent ℝ ![A, B, C] := triangle_affineIndependent T
  set sB := innerFactorB A B C; set sC := innerFactorC A B C
  have hsum : (0 : ℝ) + sC + sB ≠ 0 := by
    rw [zero_add, add_comm, innerFactorB_add_innerFactorC]
    exact (sq_norm_BC_pos hABC).ne'
  have hB_mem : B ∈ affineSpan ℝ (Set.range (T.faceOpposite 0).points) := by
    rw [T.range_faceOpposite_points 0]
    exact subset_affineSpan ℝ _ ⟨1, by decide, rfl⟩
  have hC_mem : C ∈ affineSpan ℝ (Set.range (T.faceOpposite 0).points) := by
    rw [T.range_faceOpposite_points 0]
    exact subset_affineSpan ℝ _ ⟨2, by decide, rfl⟩
  have hX_mem : baryAltitudeFootA A B C ∈ affineSpan ℝ (Set.range (T.faceOpposite 0).points) := by
    have h1 : baryAltitudeFootA A B C -ᵥ B = ((0 + sC + sB)⁻¹ * sB) • (C -ᵥ B) := by
      rw [baryAltitudeFootA_def, baryPoint_vsub_right A B C B hsum]
      simp [sB, sC]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hB_mem, h1]
    exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hC_mem hB_mem)
  have hX_orth : A -ᵥ baryAltitudeFootA A B C ∈
      (affineSpan ℝ (Set.range (T.faceOpposite 0).points)).directionᗮ := by
    rw [T.range_faceOpposite_points 0, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_left_ne ℝ (⟨1, by decide, rfl⟩ : B ∈ T.points '' {0}ᶜ),
      Submodule.mem_orthogonal']
    intro v hv
    have hsub : ((T.points '' ({0} : Set (Fin 3))ᶜ) \ {B}) ⊆ {C} := by
      rintro y ⟨⟨j, hj0, rfl⟩, hjB⟩
      fin_cases j
      · exact False.elim (hj0 rfl)
      · exact False.elim (hjB rfl)
      · exact Set.mem_singleton _
    have hv' : v ∈ Submodule.span ℝ {B -ᵥ C} := by
      refine Submodule.span_mono ?_ hv
      rintro w ⟨y, hy, rfl⟩
      rw [Set.mem_singleton_iff.mp (hsub hy), Set.mem_singleton_iff]
    rcases Submodule.mem_span_singleton.mp hv' with ⟨r, rfl⟩
    have hAX : A -ᵥ baryAltitudeFootA A B C =
        ((0 + sC + sB)⁻¹ * sC) • (A -ᵥ B) + ((0 + sC + sB)⁻¹ * sB) • (A -ᵥ C) := by
      rw [baryAltitudeFootA_def, vsub_baryPoint_left A A B C hsum]
      simp [sB, sC]
    rw [real_inner_smul_right, hAX, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : ⟪A -ᵥ B, B -ᵥ C⟫_ℝ = -sB := by
      rw [show B -ᵥ C = -(C -ᵥ B) from (neg_vsub_eq_vsub_rev C B).symm, inner_neg_right,
        real_inner_comm, ← innerFactorB_apply A B C]
    have h2 : ⟪A -ᵥ C, B -ᵥ C⟫_ℝ = sC := by
      rw [← innerFactorC_apply A B C]
    rw [h1, h2]
    ring
  rw [Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan]
  have h_mk : baryAltitudeFootA A B C ∈
      AffineSubspace.mk' A (affineSpan ℝ (Set.range (T.faceOpposite 0).points)).directionᗮ := by
    rw [AffineSubspace.mem_mk', ← neg_vsub_eq_vsub_rev]
    exact Submodule.neg_mem _ hX_orth
  have h_inter := inter_eq_singleton_orthogonalProjection
    (s := affineSpan ℝ (Set.range (T.faceOpposite 0).points)) A
  have h_mem : baryAltitudeFootA A B C ∈
      (affineSpan ℝ (Set.range (T.faceOpposite 0).points) : Set P) ∩
        AffineSubspace.mk' A (affineSpan ℝ (Set.range (T.faceOpposite 0).points)).directionᗮ :=
    ⟨hX_mem, h_mk⟩
  rw [h_inter, Set.mem_singleton_iff] at h_mem
  exact h_mem.symm

private theorem baryPoint_swap01 (A B C : P) (u v w : ℝ) :
    baryPoint B A C v u w = baryPoint A B C u v w := by
  by_cases h : u + v + w = 0
  · have h' : v + u + w = 0 := by linarith
    have hw1 : baryWeights v u w = 0 := by ext i; fin_cases i <;> simp [h']
    have hw2 : baryWeights u v w = 0 := by ext i; fin_cases i <;> simp [h]
    rw [baryPoint_def, baryPoint_def, hw1, hw2]; simp [Finset.affineCombination_apply]
  · have h' : v + u + w ≠ 0 := by intro heq; exact h (by linarith)
    rw [← vsub_eq_zero_iff_eq,
      ← vsub_sub_vsub_cancel_right (baryPoint B A C v u w) (baryPoint A B C u v w) A,
      baryPoint_vsub_right B A C A h', baryPoint_vsub_right A B C A h]
    have hden : v + u + w = u + v + w := by ring
    rw [hden]; simp only [vsub_self, smul_zero, add_zero, zero_add]; module

private theorem baryPoint_swap02 (A B C : P) (u v w : ℝ) :
    baryPoint C B A w v u = baryPoint A B C u v w := by
  rw [← baryPoint_cycle, baryPoint_swap01]

/-- `T.altitudeFoot 1` coincides with `baryAltitudeFootB`. -/
theorem altitudeFoot_one_eq_baryAltitudeFootB (T : Affine.Triangle ℝ P) :
    T.altitudeFoot 1 = baryAltitudeFootB (T.points 0) (T.points 1) (T.points 2) := by
  have h := altitudeFoot_zero_eq_baryAltitudeFootA (T.reindex (Equiv.swap 0 1))
  rw [Affine.Simplex.altitudeFoot_reindex] at h
  simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Affine.Simplex.reindex_points, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)] at h
  rw [h, baryAltitudeFootA_def, baryAltitudeFootB_def, baryPoint_swap01]
  have h1 : innerFactorC (T.points 1) (T.points 0) (T.points 2) =
      innerFactorC (T.points 0) (T.points 1) (T.points 2) := by
    rw [innerFactorC_apply, innerFactorC_apply, real_inner_comm]
  have h2 : innerFactorB (T.points 1) (T.points 0) (T.points 2) =
      innerFactorA (T.points 0) (T.points 1) (T.points 2) := by
    rw [innerFactorB_apply, innerFactorA_apply, real_inner_comm]
  rw [h1, h2]

/-- `T.altitudeFoot 2` coincides with `baryAltitudeFootC`. -/
theorem altitudeFoot_two_eq_baryAltitudeFootC (T : Affine.Triangle ℝ P) :
    T.altitudeFoot 2 = baryAltitudeFootC (T.points 0) (T.points 1) (T.points 2) := by
  have h := altitudeFoot_zero_eq_baryAltitudeFootA (T.reindex (Equiv.swap 0 2))
  rw [Affine.Simplex.altitudeFoot_reindex] at h
  simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Affine.Simplex.reindex_points,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_right] at h
  rw [h, baryAltitudeFootA_def, baryAltitudeFootC_def, baryPoint_swap02]
  have h1 : innerFactorB (T.points 2) (T.points 1) (T.points 0) =
      innerFactorB (T.points 0) (T.points 1) (T.points 2) := by
    rw [innerFactorB_apply, innerFactorB_apply, real_inner_comm]
  have h2 : innerFactorC (T.points 2) (T.points 1) (T.points 0) =
      innerFactorA (T.points 0) (T.points 1) (T.points 2) := by
    rw [innerFactorC_apply, innerFactorA_apply, real_inner_comm]
  rw [h1, h2]

/-- Midpoint $A_m$ of side $B_h C_h$ of the orthic triangle. -/
noncomputable def orthicMidpointA (A B C : P) : P :=
  midpoint ℝ (baryAltitudeFootB A B C) (baryAltitudeFootC A B C)

/-- Midpoint $B_m$ of side $C_h A_h$ of the orthic triangle. -/
noncomputable def orthicMidpointB (A B C : P) : P :=
  midpoint ℝ (baryAltitudeFootC A B C) (baryAltitudeFootA A B C)

/-- Midpoint $C_m$ of side $A_h B_h$ of the orthic triangle. -/
noncomputable def orthicMidpointC (A B C : P) : P :=
  midpoint ℝ (baryAltitudeFootA A B C) (baryAltitudeFootB A B C)

/-- Definitional unfolding of `orthicMidpointA`. -/
theorem orthicMidpointA_def (A B C : P) :
    orthicMidpointA A B C = midpoint ℝ (baryAltitudeFootB A B C) (baryAltitudeFootC A B C) := by rfl

/-- Definitional unfolding of `orthicMidpointB`. -/
theorem orthicMidpointB_def (A B C : P) :
    orthicMidpointB A B C = midpoint ℝ (baryAltitudeFootC A B C) (baryAltitudeFootA A B C) := by rfl

/-- Definitional unfolding of `orthicMidpointC`. -/
theorem orthicMidpointC_def (A B C : P) :
    orthicMidpointC A B C = midpoint ℝ (baryAltitudeFootA A B C) (baryAltitudeFootB A B C) := by rfl

/-- Midpoint $A'_m$ of the altitude $A A_h$. -/
noncomputable def altitudeMidpointA (A B C : P) : P :=
  midpoint ℝ A (baryAltitudeFootA A B C)

/-- Midpoint $B'_m$ of the altitude $B B_h$. -/
noncomputable def altitudeMidpointB (A B C : P) : P :=
  midpoint ℝ B (baryAltitudeFootB A B C)

/-- Midpoint $C'_m$ of the altitude $C C_h$. -/
noncomputable def altitudeMidpointC (A B C : P) : P :=
  midpoint ℝ C (baryAltitudeFootC A B C)

/-- Definitional unfolding of `altitudeMidpointA`. -/
theorem altitudeMidpointA_def (A B C : P) :
    altitudeMidpointA A B C = midpoint ℝ A (baryAltitudeFootA A B C) := by rfl

/-- Definitional unfolding of `altitudeMidpointB`. -/
theorem altitudeMidpointB_def (A B C : P) :
    altitudeMidpointB A B C = midpoint ℝ B (baryAltitudeFootB A B C) := by rfl

/-- Definitional unfolding of `altitudeMidpointC`. -/
theorem altitudeMidpointC_def (A B C : P) :
    altitudeMidpointC A B C = midpoint ℝ C (baryAltitudeFootC A B C) := by rfl

/-- Midpoint of two `baryPoint`s with equal weight sums equals `baryPoint` of their weight sums. -/
theorem midpoint_baryPoint_of_sum_eq (A B C : P) {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hs : u₁ + v₁ + w₁ = u₂ + v₂ + w₂) (h1 : u₁ + v₁ + w₁ ≠ 0) :
    midpoint ℝ (baryPoint A B C u₁ v₁ w₁) (baryPoint A B C u₂ v₂ w₂) =
      baryPoint A B C (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) := by
  have h2 : u₂ + v₂ + w₂ ≠ 0 := hs ▸ h1
  have hden : (u₁ + u₂) + (v₁ + v₂) + (w₁ + w₂) = 2 * (u₁ + v₁ + w₁) := by linarith
  have hsum : (u₁ + u₂) + (v₁ + v₂) + (w₁ + w₂) ≠ 0 := by
    rw [hden]; exact mul_ne_zero two_ne_zero h1
  rw [← vsub_eq_zero_iff_eq, midpoint_eq_vadd, vadd_vsub_assoc,
    baryPoint_vsub_baryPoint A B C h2 h1,
    baryPoint_vsub_baryPoint A B C h1 hsum, hden, ← hs]
  have hc1 : (2⁻¹ : ℝ) * ((u₁ + v₁ + w₁)⁻¹ * u₂ - (u₁ + v₁ + w₁)⁻¹ * u₁) +
      ((u₁ + v₁ + w₁)⁻¹ * u₁ - (2 * (u₁ + v₁ + w₁))⁻¹ * (u₁ + u₂)) = 0 := by
    field_simp [h1]; ring
  have hc2 : (2⁻¹ : ℝ) * ((u₁ + v₁ + w₁)⁻¹ * v₂ - (u₁ + v₁ + w₁)⁻¹ * v₁) +
      ((u₁ + v₁ + w₁)⁻¹ * v₁ - (2 * (u₁ + v₁ + w₁))⁻¹ * (v₁ + v₂)) = 0 := by
    field_simp [h1]; ring
  rw [smul_add, smul_smul, smul_smul, add_assoc, add_left_comm ((_ : ℝ) • (B -ᵥ C)),
    ← add_assoc, ← add_smul, hc1, zero_smul, zero_add, ← add_smul, hc2, zero_smul]

/-- Barycentric representation of `altitudeMidpointA`. -/
theorem altitudeMidpointA_eq_baryPoint (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    altitudeMidpointA A B C =
      baryPoint A B C (‖B -ᵥ C‖ ^ 2) (innerFactorC A B C) (innerFactorB A B C) := by
  have ha2 : ‖B -ᵥ C‖ ^ 2 ≠ 0 := (sq_norm_BC_pos h).ne'
  rw [altitudeMidpointA_def, baryAltitudeFootA_def]
  conv_lhs => arg 2; rw [← baryPoint_one_zero_zero A B C, ← baryPoint_smul A B C ha2 1 0 0]
  rw [mul_one, mul_zero, midpoint_baryPoint_of_sum_eq A B C
    (by rw [add_zero, add_zero, zero_add, add_comm, innerFactorB_add_innerFactorC])
    (by rw [add_zero, add_zero]; exact ha2)]
  simp only [add_zero, zero_add]

/-- Barycentric representation of `altitudeMidpointB`. -/
theorem altitudeMidpointB_eq_baryPoint (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    altitudeMidpointB A B C =
      baryPoint A B C (innerFactorC A B C) (‖C -ᵥ A‖ ^ 2) (innerFactorA A B C) := by
  have hb2 : ‖C -ᵥ A‖ ^ 2 ≠ 0 := (sq_norm_CA_pos h).ne'
  rw [altitudeMidpointB_def, baryAltitudeFootB_def]
  conv_lhs => arg 2; rw [← baryPoint_zero_one_zero A B C, ← baryPoint_smul A B C hb2 0 1 0]
  rw [mul_one, mul_zero, midpoint_baryPoint_of_sum_eq A B C
    (by rw [zero_add, add_zero, add_zero, innerFactorC_add_innerFactorA])
    (by rw [zero_add, add_zero]; exact hb2)]
  simp only [add_zero, zero_add]

/-- Barycentric representation of `altitudeMidpointC`. -/
theorem altitudeMidpointC_eq_baryPoint (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    altitudeMidpointC A B C =
      baryPoint A B C (innerFactorB A B C) (innerFactorA A B C) (‖A -ᵥ B‖ ^ 2) := by
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 := (sq_norm_AB_pos h).ne'
  rw [altitudeMidpointC_def, baryAltitudeFootC_def]
  conv_lhs => arg 2; rw [← baryPoint_zero_zero_one A B C, ← baryPoint_smul A B C hc2 0 0 1]
  rw [mul_one, mul_zero, midpoint_baryPoint_of_sum_eq A B C
    (by rw [zero_add, zero_add, add_zero, add_comm, innerFactorA_add_innerFactorB])
    (by rw [zero_add, zero_add]; exact hc2)]
  simp only [add_zero, zero_add]

/-- Barycentric representation of `orthicMidpointA`. -/
theorem orthicMidpointA_eq_baryPoint (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    orthicMidpointA A B C =
      baryPoint A B C (‖C -ᵥ A‖ ^ 2 * innerFactorB A B C + ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C)
        (‖C -ᵥ A‖ ^ 2 * innerFactorA A B C) (‖A -ᵥ B‖ ^ 2 * innerFactorA A B C) := by
  have hb2 : ‖C -ᵥ A‖ ^ 2 ≠ 0 := (sq_norm_CA_pos h).ne'
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 := (sq_norm_AB_pos h).ne'
  have h1 : innerFactorC A B C + innerFactorA A B C = ‖C -ᵥ A‖ ^ 2 :=
    innerFactorC_add_innerFactorA A B C
  have h2 : innerFactorA A B C + innerFactorB A B C = ‖A -ᵥ B‖ ^ 2 :=
    innerFactorA_add_innerFactorB A B C
  have hpos : 0 < ‖A -ᵥ B‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 :=
    mul_pos (sq_norm_AB_pos h) (sq_norm_CA_pos h)
  rw [orthicMidpointA_def, baryAltitudeFootB_def, baryAltitudeFootC_def,
    ← baryPoint_smul A B C hc2 (innerFactorC A B C) 0 (innerFactorA A B C),
    ← baryPoint_smul A B C hb2 (innerFactorB A B C) (innerFactorA A B C) 0,
    midpoint_baryPoint_of_sum_eq A B C
      (by linear_combination ‖A -ᵥ B‖ ^ 2 * h1 - ‖C -ᵥ A‖ ^ 2 * h2)
      (by
        have hsum : ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C + ‖A -ᵥ B‖ ^ 2 * 0 +
            ‖A -ᵥ B‖ ^ 2 * innerFactorA A B C = ‖A -ᵥ B‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 := by
          linear_combination ‖A -ᵥ B‖ ^ 2 * h1
        linarith)]
  have hx : ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C + ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C =
      ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C + ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C := by ring
  have hy : ‖A -ᵥ B‖ ^ 2 * 0 + ‖C -ᵥ A‖ ^ 2 * innerFactorA A B C =
      ‖C -ᵥ A‖ ^ 2 * innerFactorA A B C := by ring
  have hz : ‖A -ᵥ B‖ ^ 2 * innerFactorA A B C + ‖C -ᵥ A‖ ^ 2 * 0 =
      ‖A -ᵥ B‖ ^ 2 * innerFactorA A B C := by ring
  rw [hx, hy, hz]

/-- Isotomic conjugate $\mathrm{isotomic}_{A,B,C}(X)$ of a point $X \in P$ relative to an affinely
independent triangle $(A, B, C)$, sending barycentric weights $(u, v, w)$ to $(v w, u w, u v)$. -/
noncomputable def isotomicConjugate {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (X : P) : P :=
  baryPoint A B C (orthBaryCoord h 1 X * orthBaryCoord h 2 X)
    (orthBaryCoord h 0 X * orthBaryCoord h 2 X)
    (orthBaryCoord h 0 X * orthBaryCoord h 1 X)

/-- Definitional unfolding of `isotomicConjugate`. -/
theorem isotomicConjugate_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (X : P) :
    isotomicConjugate h X =
      baryPoint A B C (orthBaryCoord h 1 X * orthBaryCoord h 2 X)
        (orthBaryCoord h 0 X * orthBaryCoord h 2 X)
        (orthBaryCoord h 0 X * orthBaryCoord h 1 X) := by rfl

/-- Evaluating `isotomicConjugate` on `baryPoint A B C u v w` when $u + v + w \ne 0$ yields
`baryPoint A B C (v * w) (u * w) (u * v)`. -/
theorem isotomicConjugate_baryPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    isotomicConjugate h (baryPoint A B C u v w) = baryPoint A B C (v * w) (u * w) (u * v) := by
  rw [isotomicConjugate_def, orthBaryCoord_baryPoint h huvw 0, orthBaryCoord_baryPoint h huvw 1,
    orthBaryCoord_baryPoint h huvw 2, baryWeights_zero, baryWeights_one, baryWeights_two,
    ← baryPoint_smul A B C (mul_ne_zero (inv_ne_zero huvw) (inv_ne_zero huvw))
      (v * w) (u * w) (u * v)]
  congr 1 <;> ring

/-- Double isotomic conjugation recovers `baryPoint A B C u v w` away from the sidelines and the
Steiner circumellipse $v w + u w + u v = 0$. -/
theorem isotomicConjugate_involutive {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (huvw : u + v + w ≠ 0)
    (hsteiner : v * w + u * w + u * v ≠ 0) :
    isotomicConjugate h (isotomicConjugate h (baryPoint A B C u v w)) =
      baryPoint A B C u v w := by
  have hk : u * v * w ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) hw
  rw [isotomicConjugate_baryPoint h huvw, isotomicConjugate_baryPoint h hsteiner,
    ← baryPoint_smul A B C hk u v w]
  congr 1 <;> ring

/-- Isotomic conjugation commutes with every $\mathbb{R}$-affine equivalence
$e \colon P \simeqᵃ[ℝ] P₂$ away from the line at infinity and the Steiner circumellipse. -/
theorem map_isotomicConjugate {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P ≃ᵃ[ℝ] P₂)
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (he : AffineIndependent ℝ ![e A, e B, e C])
    {u v w : ℝ} (huvw : u + v + w ≠ 0) (hsteiner : v * w + u * w + u * v ≠ 0) :
    e (isotomicConjugate h (baryPoint A B C u v w)) =
      isotomicConjugate he (baryPoint (e A) (e B) (e C) u v w) := by
  rw [isotomicConjugate_baryPoint h huvw, isotomicConjugate_baryPoint he huvw]
  exact map_baryPoint e.toAffineMap A B C hsteiner

/-- The $A$-symmedian line `line[ℝ, A, symmedianPoint A B C]`. -/
@[expose] noncomputable def symmedianLineA (A B C : P) : AffineSubspace ℝ P :=
  line[ℝ, A, symmedianPoint A B C]

/-- The $B$-symmedian line `line[ℝ, B, symmedianPoint A B C]`. -/
@[expose] noncomputable def symmedianLineB (A B C : P) : AffineSubspace ℝ P :=
  line[ℝ, B, symmedianPoint A B C]

/-- The $C$-symmedian line `line[ℝ, C, symmedianPoint A B C]`. -/
@[expose] noncomputable def symmedianLineC (A B C : P) : AffineSubspace ℝ P :=
  line[ℝ, C, symmedianPoint A B C]

/-- Definitional unfolding of `symmedianLineA`. -/
theorem symmedianLineA_def (A B C : P) :
    symmedianLineA A B C = line[ℝ, A, symmedianPoint A B C] := rfl

/-- Definitional unfolding of `symmedianLineB`. -/
theorem symmedianLineB_def (A B C : P) :
    symmedianLineB A B C = line[ℝ, B, symmedianPoint A B C] := rfl

/-- Definitional unfolding of `symmedianLineC`. -/
theorem symmedianLineC_def (A B C : P) :
    symmedianLineC A B C = line[ℝ, C, symmedianPoint A B C] := rfl

/-- Segment $P_b P_c$ with $P_b \in \mathrm{line}(A, C)$ and $P_c \in \mathrm{line}(A, B)$ is
antiparallel to $BC$ across angle $A$ if $P_b = \mathrm{bary}_{A,B,C}(1 - t_b, 0, t_b)$ and
$P_c = \mathrm{bary}_{A,B,C}(1 - t_c, t_c, 0)$ satisfy $t_c \|A -_{\mathrm{v}} B\|^2 =
t_b \|C -_{\mathrm{v}} A\|^2$. -/
def IsAntiparallelToBC (A B C Pb Pc : P) : Prop :=
  ∃ tb tc : ℝ, Pb = baryPoint A B C (1 - tb) 0 tb ∧
    Pc = baryPoint A B C (1 - tc) tc 0 ∧
    tc * ‖A -ᵥ B‖ ^ 2 = tb * ‖C -ᵥ A‖ ^ 2

/-- Definitional unfolding of `IsAntiparallelToBC`. -/
theorem isAntiparallelToBC_def (A B C Pb Pc : P) :
    IsAntiparallelToBC A B C Pb Pc =
      (∃ tb tc : ℝ, Pb = baryPoint A B C (1 - tb) 0 tb ∧
        Pc = baryPoint A B C (1 - tc) tc 0 ∧
        tc * ‖A -ᵥ B‖ ^ 2 = tb * ‖C -ᵥ A‖ ^ 2) := by rfl

/-- Geometric characterization of `IsAntiparallelToBC`: $P_b \in \mathrm{line}(A, C)$,
$P_c \in \mathrm{line}(A, B)$, and $\langle P_b -_{\mathrm{v}} A, C -_{\mathrm{v}} A \rangle =
\langle P_c -_{\mathrm{v}} A, B -_{\mathrm{v}} A \rangle$ (i.e., directed power relation
$A P_b \cdot A C = A P_c \cdot A B$). -/
theorem isAntiparallelToBC_iff_inner {A B C Pb Pc : P} (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC A B C Pb Pc ↔
      Pb ∈ line[ℝ, A, C] ∧ Pc ∈ line[ℝ, A, B] ∧
        ⟪Pb -ᵥ A, C -ᵥ A⟫_ℝ = ⟪Pc -ᵥ A, B -ᵥ A⟫_ℝ := by
  have hb2 : ‖C -ᵥ A‖ ^ 2 ≠ 0 := (sq_norm_CA_pos h).ne'
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 := (sq_norm_AB_pos h).ne'
  have hAC : A ≠ C := h.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hAB : A ≠ B := h.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hline (t : ℝ) :
      baryPoint A B C (1 - t) 0 t = AffineMap.lineMap A C t ∧
        baryPoint A B C (1 - t) t 0 = AffineMap.lineMap A B t := by
    constructor <;> apply eq_of_vsub_eq_zero <;>
    · rw [← vsub_sub_vsub_cancel_right _ _ A, AffineMap.lineMap_apply, vadd_vsub_assoc,
        baryPoint_vsub_right A B C A (by ring_nf; exact one_ne_zero)]
      simp only [vsub_self, smul_zero, zero_add, add_zero]
      module
  constructor
  · rintro ⟨tb, tc, rfl, rfl, hrel⟩
    have hPb_eq : baryPoint A B C (1 - tb) 0 tb = AffineMap.lineMap A C tb := (hline tb).1
    have hPc_eq : baryPoint A B C (1 - tc) tc 0 = AffineMap.lineMap A B tc := (hline tc).2
    refine ⟨hPb_eq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _,
      hPc_eq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
    rw [hPb_eq, hPc_eq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc,
      vadd_vsub_assoc, vsub_self, add_zero, add_zero, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ‖B -ᵥ A‖ ^ 2 = ‖A -ᵥ B‖ ^ 2 by
        rw [show B -ᵥ A = -(A -ᵥ B) from (neg_vsub_eq_vsub_rev A B).symm, norm_neg]]
    exact hrel.symm
  · rintro ⟨hPb, hPc, hinner⟩
    have hmem_span : ∀ {Y X : P}, A ≠ Y → X ∈ line[ℝ, A, Y] →
        ∃ t : ℝ, X = AffineMap.lineMap A Y t := fun {Y X} hAY hX ↦ by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ A Y),
        direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hX
      rcases hX with ⟨t, ht⟩
      refine ⟨t, eq_of_vsub_eq_zero ?_⟩
      rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, ht, sub_self]
    obtain ⟨tb, htb⟩ := hmem_span hAC hPb
    obtain ⟨tc, htc⟩ := hmem_span hAB hPc
    refine ⟨tb, tc, htb.trans (hline tb).1.symm, htc.trans (hline tc).2.symm, ?_⟩
    rw [htb, htc, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc,
      vadd_vsub_assoc, vsub_self, add_zero, add_zero, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ‖B -ᵥ A‖ ^ 2 = ‖A -ᵥ B‖ ^ 2 by
        rw [show B -ᵥ A = -(A -ᵥ B) from (neg_vsub_eq_vsub_rev A B).symm, norm_neg]] at hinner
    exact hinner.symm

/-- Vertex $A_1 = \mathrm{bary}_{A,B,C}(0, b^2, S_B)$ of the Lemoine hexagon on side $BC$. -/
noncomputable def lemoineHexA₁ (A B C : P) : P :=
  baryPoint A B C 0 (‖C -ᵥ A‖ ^ 2) (innerFactorB A B C)

/-- Vertex $A_2 = \mathrm{bary}_{A,B,C}(0, S_C, c^2)$ of the Lemoine hexagon on side $BC$. -/
noncomputable def lemoineHexA₂ (A B C : P) : P :=
  baryPoint A B C 0 (innerFactorC A B C) (‖A -ᵥ B‖ ^ 2)

/-- Vertex $B_1 = \mathrm{bary}_{A,B,C}(S_C, 0, c^2)$ of the Lemoine hexagon on side $CA$. -/
noncomputable def lemoineHexB₁ (A B C : P) : P :=
  baryPoint A B C (innerFactorC A B C) 0 (‖A -ᵥ B‖ ^ 2)

/-- Vertex $B_2 = \mathrm{bary}_{A,B,C}(a^2, 0, S_A)$ of the Lemoine hexagon on side $CA$. -/
noncomputable def lemoineHexB₂ (A B C : P) : P :=
  baryPoint A B C (‖B -ᵥ C‖ ^ 2) 0 (innerFactorA A B C)

/-- Vertex $C_1 = \mathrm{bary}_{A,B,C}(a^2, S_A, 0)$ of the Lemoine hexagon on side $AB$. -/
noncomputable def lemoineHexC₁ (A B C : P) : P :=
  baryPoint A B C (‖B -ᵥ C‖ ^ 2) (innerFactorA A B C) 0

/-- Vertex $C_2 = \mathrm{bary}_{A,B,C}(S_B, b^2, 0)$ of the Lemoine hexagon on side $AB$. -/
noncomputable def lemoineHexC₂ (A B C : P) : P :=
  baryPoint A B C (innerFactorB A B C) (‖C -ᵥ A‖ ^ 2) 0

/-- Definitional unfolding of `lemoineHexA₁`. -/
theorem lemoineHexA₁_def (A B C : P) :
    lemoineHexA₁ A B C = baryPoint A B C 0 (‖C -ᵥ A‖ ^ 2) (innerFactorB A B C) := by rfl

/-- Definitional unfolding of `lemoineHexA₂`. -/
theorem lemoineHexA₂_def (A B C : P) :
    lemoineHexA₂ A B C = baryPoint A B C 0 (innerFactorC A B C) (‖A -ᵥ B‖ ^ 2) := by rfl

/-- Definitional unfolding of `lemoineHexB₁`. -/
theorem lemoineHexB₁_def (A B C : P) :
    lemoineHexB₁ A B C = baryPoint A B C (innerFactorC A B C) 0 (‖A -ᵥ B‖ ^ 2) := by rfl

/-- Definitional unfolding of `lemoineHexB₂`. -/
theorem lemoineHexB₂_def (A B C : P) :
    lemoineHexB₂ A B C = baryPoint A B C (‖B -ᵥ C‖ ^ 2) 0 (innerFactorA A B C) := by rfl

/-- Definitional unfolding of `lemoineHexC₁`. -/
theorem lemoineHexC₁_def (A B C : P) :
    lemoineHexC₁ A B C = baryPoint A B C (‖B -ᵥ C‖ ^ 2) (innerFactorA A B C) 0 := by rfl

/-- Definitional unfolding of `lemoineHexC₂`. -/
theorem lemoineHexC₂_def (A B C : P) :
    lemoineHexC₂ A B C = baryPoint A B C (innerFactorB A B C) (‖C -ᵥ A‖ ^ 2) 0 := by rfl

private theorem sum_side_sq_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2 := by
  have ha := sq_norm_BC_pos h; have hb := sq_norm_CA_pos h; have hc := sq_norm_AB_pos h
  linarith

private theorem half_sum_side_sq (A B C : P) :
    innerFactorA A B C + innerFactorB A B C + innerFactorC A B C =
      (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2) / 2 := by
  have h1 := innerFactorB_add_innerFactorC A B C
  have h2 := innerFactorC_add_innerFactorA A B C
  have h3 := innerFactorA_add_innerFactorB A B C
  linarith

private theorem innerFactor_sum_identities {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (innerFactorB A B C + innerFactorC A B C = ‖B -ᵥ C‖ ^ 2) ∧
      (innerFactorC A B C + innerFactorA A B C = ‖C -ᵥ A‖ ^ 2) ∧
      (innerFactorA A B C + innerFactorB A B C = ‖A -ᵥ B‖ ^ 2) ∧
      (0 < ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2) ∧
      (innerFactorA A B C + innerFactorB A B C + innerFactorC A B C =
        (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2) / 2) :=
  ⟨innerFactorB_add_innerFactorC A B C, innerFactorC_add_innerFactorA A B C,
    innerFactorA_add_innerFactorB A B C, sum_side_sq_pos h, half_sum_side_sq A B C⟩

/-- The Lemoine point $K$ is the midpoint of the Lemoine hexagon diameter $A_1 B_2$. -/
theorem midpoint_lemoineHexA₁_B₂ (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    midpoint ℝ (lemoineHexA₁ A B C) (lemoineHexB₂ A B C) = symmedianPoint A B C := by
  obtain ⟨h1, h2, h3, hpos, heq⟩ := innerFactor_sum_identities h
  have hsum : (0 : ℝ) + ‖C -ᵥ A‖ ^ 2 + innerFactorB A B C ≠ 0 := by linarith
  rw [lemoineHexA₁_def, lemoineHexB₂_def, symmedianPoint_def,
    midpoint_baryPoint_of_sum_eq A B C (by linarith) hsum]
  rw [show (0 : ℝ) + ‖B -ᵥ C‖ ^ 2 = ‖B -ᵥ C‖ ^ 2 by linarith,
    show ‖C -ᵥ A‖ ^ 2 + 0 = ‖C -ᵥ A‖ ^ 2 by linarith,
    show innerFactorB A B C + innerFactorA A B C = ‖A -ᵥ B‖ ^ 2 by linarith]

/-- The Lemoine point $K$ is the midpoint of the Lemoine hexagon diameter $A_2 C_1$. -/
theorem midpoint_lemoineHexA₂_C₁ (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    midpoint ℝ (lemoineHexA₂ A B C) (lemoineHexC₁ A B C) = symmedianPoint A B C := by
  obtain ⟨h1, h2, h3, hpos, heq⟩ := innerFactor_sum_identities h
  have hsum : (0 : ℝ) + innerFactorC A B C + ‖A -ᵥ B‖ ^ 2 ≠ 0 := by linarith
  rw [lemoineHexA₂_def, lemoineHexC₁_def, symmedianPoint_def,
    midpoint_baryPoint_of_sum_eq A B C (by linarith) hsum]
  rw [show (0 : ℝ) + ‖B -ᵥ C‖ ^ 2 = ‖B -ᵥ C‖ ^ 2 by linarith,
    show innerFactorC A B C + innerFactorA A B C = ‖C -ᵥ A‖ ^ 2 by linarith,
    show ‖A -ᵥ B‖ ^ 2 + 0 = ‖A -ᵥ B‖ ^ 2 by linarith]

/-- The Lemoine point $K$ is the midpoint of the Lemoine hexagon diameter $B_1 C_2$. -/
theorem midpoint_lemoineHexB₁_C₂ (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    midpoint ℝ (lemoineHexB₁ A B C) (lemoineHexC₂ A B C) = symmedianPoint A B C := by
  obtain ⟨h1, h2, h3, hpos, heq⟩ := innerFactor_sum_identities h
  have hsum : innerFactorC A B C + 0 + ‖A -ᵥ B‖ ^ 2 ≠ 0 := by linarith
  rw [lemoineHexB₁_def, lemoineHexC₂_def, symmedianPoint_def,
    midpoint_baryPoint_of_sum_eq A B C (by linarith) hsum]
  rw [show innerFactorC A B C + innerFactorB A B C = ‖B -ᵥ C‖ ^ 2 by linarith,
    show (0 : ℝ) + ‖C -ᵥ A‖ ^ 2 = ‖C -ᵥ A‖ ^ 2 by linarith,
    show ‖A -ᵥ B‖ ^ 2 + 0 = ‖A -ᵥ B‖ ^ 2 by linarith]

/-- The Lemoine hexagon diameter $B_1 C_2$ is antiparallel to side $BC$ across angle $A$. -/
theorem isAntiparallelToBC_lemoineHexB₁_C₂ (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC A B C (lemoineHexB₁ A B C) (lemoineHexC₂ A B C) := by
  set σ := ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2
  have hσ : σ ≠ 0 := (sum_side_sq_pos h).ne'
  refine ⟨2 * ‖A -ᵥ B‖ ^ 2 / σ, 2 * ‖C -ᵥ A‖ ^ 2 / σ, ?_, ?_, ?_⟩
  · have h1 : 1 - 2 * ‖A -ᵥ B‖ ^ 2 / σ = 2 * innerFactorC A B C / σ := by
      have hC := two_mul_innerFactorC A B C
      rw [dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B] at hC
      field_simp [hσ]; linarith
    rw [lemoineHexB₁_def, h1, ← baryPoint_smul A B C (mul_ne_zero two_ne_zero (inv_ne_zero hσ))
      (innerFactorC A B C) 0 (‖A -ᵥ B‖ ^ 2)]
    congr 1 <;> ring
  · have h1 : 1 - 2 * ‖C -ᵥ A‖ ^ 2 / σ = 2 * innerFactorB A B C / σ := by
      have hB := two_mul_innerFactorB A B C
      rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hB
      field_simp [hσ]; linarith
    rw [lemoineHexC₂_def, h1, ← baryPoint_smul A B C (mul_ne_zero two_ne_zero (inv_ne_zero hσ))
      (innerFactorB A B C) (‖C -ᵥ A‖ ^ 2) 0]
    congr 1 <;> ring
  · ring

/-- The Lemoine hexagon diameter $C_1 A_2$ is antiparallel to side $CA$ across angle $B$. -/
theorem isAntiparallelToBC_lemoineHexC₁_A₂ (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC B C A (lemoineHexC₁ A B C) (lemoineHexA₂ A B C) := by
  set σ := ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2
  have hσ : σ ≠ 0 := (sum_side_sq_pos h).ne'
  refine ⟨2 * ‖B -ᵥ C‖ ^ 2 / σ, 2 * ‖A -ᵥ B‖ ^ 2 / σ, ?_, ?_, ?_⟩
  · have h1 : 1 - 2 * ‖B -ᵥ C‖ ^ 2 / σ = 2 * innerFactorA A B C / σ := by
      have hA := two_mul_innerFactorA A B C
      rw [dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C] at hA
      field_simp [hσ]; linarith
    rw [lemoineHexC₁_def, ← baryPoint_cycle A B C, h1,
      ← baryPoint_smul B C A (mul_ne_zero two_ne_zero (inv_ne_zero hσ))
        (innerFactorA A B C) 0 (‖B -ᵥ C‖ ^ 2)]
    congr 1 <;> ring
  · have h1 : 1 - 2 * ‖A -ᵥ B‖ ^ 2 / σ = 2 * innerFactorC A B C / σ := by
      have hC := two_mul_innerFactorC A B C
      rw [dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B] at hC
      field_simp [hσ]; linarith
    rw [lemoineHexA₂_def, ← baryPoint_cycle A B C, h1,
      ← baryPoint_smul B C A (mul_ne_zero two_ne_zero (inv_ne_zero hσ))
        (innerFactorC A B C) (‖A -ᵥ B‖ ^ 2) 0]
    congr 1 <;> ring
  · ring

/-- The Lemoine hexagon diameter $A_1 B_2$ is antiparallel to side $AB$ across angle $C$. -/
theorem isAntiparallelToBC_lemoineHexA₁_B₂ (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    IsAntiparallelToBC C A B (lemoineHexA₁ A B C) (lemoineHexB₂ A B C) := by
  set σ := ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2
  have hσ : σ ≠ 0 := (sum_side_sq_pos h).ne'
  refine ⟨2 * ‖C -ᵥ A‖ ^ 2 / σ, 2 * ‖B -ᵥ C‖ ^ 2 / σ, ?_, ?_, ?_⟩
  · have h1 : 1 - 2 * ‖C -ᵥ A‖ ^ 2 / σ = 2 * innerFactorB A B C / σ := by
      have hB := two_mul_innerFactorB A B C
      rw [dist_eq_norm_vsub V B C, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A] at hB
      field_simp [hσ]; linarith
    rw [lemoineHexA₁_def, baryPoint_cycle C A B, h1,
      ← baryPoint_smul C A B (mul_ne_zero two_ne_zero (inv_ne_zero hσ))
        (innerFactorB A B C) 0 (‖C -ᵥ A‖ ^ 2)]
    congr 1 <;> ring
  · have h1 : 1 - 2 * ‖B -ᵥ C‖ ^ 2 / σ = 2 * innerFactorA A B C / σ := by
      have hA := two_mul_innerFactorA A B C
      rw [dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C] at hA
      field_simp [hσ]; linarith
    rw [lemoineHexB₂_def, baryPoint_cycle C A B, h1,
      ← baryPoint_smul C A B (mul_ne_zero two_ne_zero (inv_ne_zero hσ))
        (innerFactorA A B C) (‖B -ᵥ C‖ ^ 2) 0]
    congr 1 <;> ring
  · ring

end EuclideanDefinitions

end Papers.arxiv_2201_05631
