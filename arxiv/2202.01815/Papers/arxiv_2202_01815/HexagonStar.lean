module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Lassak, "Position of the centroid of a planar convex body", arXiv:2202.01815 (v4),
https://arxiv.org/abs/2202.01815. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Convex.Centroid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic

/-!
# Planar Centroid Coordinates, Affine-Regular Hexagons, and Star Over-Approximation

This module formalizes the planar geometric setup of Marek Lassak, *Position of the centroid of a
planar convex body* (`arXiv:2202.01815v4`, Section 1 Eq. (1) and Section 2):

- Coordinate centroid functions `cenX`, `cenY` and finite union decomposition formulas (Eq. (1)).
- Planar Steiner symmetrization convexity (Lemma) and vertical centroid preservation across `x = 0`.
- Regular and affine-regular hexagons (`regularHexagon`, `canonicalHexagon`,
  `IsAffineRegularHexagon`, `IsInscribedAffineRegularHexagon`), cyclic vertex rotation `rotHex`,
  and reduction of homothety membership `(4 / 21) • canonicalHexagon` to the single half-plane
  bound `cenY ≤ 4 / 21`.
- The star `starOverCanonicalHexagon` over `canonicalHexagon`, the containment
  `A ⊆ starOverCanonicalHexagon` for any convex body `A` with `canonicalHexagon` inscribed, and
  upper truncation removing the lower star triangles $T_4, T_5, T_6$.

## Main declarations

- `Papers.«arxiv-2202.01815».cenX`, `Papers.«arxiv-2202.01815».cenY`,
  `Papers.«arxiv-2202.01815».cenX_biUnion_eq`, `Papers.«arxiv-2202.01815».cenY_biUnion_eq`:
  planar centroid coordinates and finite union formulas (Eq. (1)).
- `Papers.«arxiv-2202.01815».convex_steinerSymmetral_plane`,
  `Papers.«arxiv-2202.01815».cenY_steinerSymmetral_horiz`:
  Steiner symmetrization convexity in $\mathbb{R}^2$ (Lemma) and invariance of `cenY` under
  symmetrization across `x = 0`.
- `Papers.«arxiv-2202.01815».regularHexagonVertices`, `Papers.«arxiv-2202.01815».regularHexagon`,
  `Papers.«arxiv-2202.01815».canonicalHexagonVertices`,
  `Papers.«arxiv-2202.01815».canonicalHexagon`,
  `Papers.«arxiv-2202.01815».IsAffineRegularHexagon`,
  `Papers.«arxiv-2202.01815».IsInscribedAffineRegularHexagon`,
  `Papers.«arxiv-2202.01815».rotHex`:
  affine-regular hexagons, canonical coordinates $(1,1), (-1,1), (-2,0), (-1,-1), (1,-1), (2,0)$,
  and cyclic vertex rotation.
- `Papers.«arxiv-2202.01815».mem_canonicalHexagon_iff`,
  `Papers.«arxiv-2202.01815».isConvexBody_canonicalHexagon`,
  `Papers.«arxiv-2202.01815».mem_homothety_canonicalHexagon_iff`,
  `Papers.«arxiv-2202.01815».outerStarVertices`, `Papers.«arxiv-2202.01815».starTriangle`,
  `Papers.«arxiv-2202.01815».starOverCanonicalHexagon`,
  `Papers.«arxiv-2202.01815».subset_starOverCanonicalHexagon`,
  `Papers.«arxiv-2202.01815».upperTruncate`, `Papers.«arxiv-2202.01815».upperTruncate_spec`:
  coordinate description of `canonicalHexagon`, star enclosure $A \subseteq S(H_A)$, and upper
  truncation eliminating $T_4, T_5, T_6$.

## Source correspondence

- `arXivCentroid.tex` (`arXiv:2202.01815v4`, Section 1 Eq. (1),
  Section 2 Lemma, and Section 2 preliminary reductions).
-/

@[expose] public section
noncomputable section

open Convex MeasureTheory Set Function
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2202_01815

/-! ### Planar centroid coordinates and Equation (1) -/

/-- First coordinate $\mathrm{cen}_x(C)$ of the centroid of a planar set
$C \subset \mathbb{R}^2$. -/
def cenX (C : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  centroid C 0

theorem cenX_def (C : Set (EuclideanSpace ℝ (Fin 2))) : cenX C = centroid C 0 := rfl

/-- Second coordinate $\mathrm{cen}_y(C)$ of the centroid of a planar set
$C \subset \mathbb{R}^2$. -/
def cenY (C : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  centroid C 1

theorem cenY_def (C : Set (EuclideanSpace ℝ (Fin 2))) : cenY C = centroid C 1 := rfl

/-- Equation (1), first coordinate: $\mathrm{cen}_x\bigl(\bigcup_{j \in s} B_j\bigr)$ for a finite
collection of compact planar sets with pairwise disjoint interiors (specializing to the classical
area-weighted average when total area is positive). -/
theorem cenX_biUnion_eq {ι : Type*} (s : Finset ι) {B : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hB_cpt : ∀ j ∈ s, IsCompact (B j))
    (hB_disj : (s : Set ι).Pairwise (Disjoint on (fun j ↦ _root_.interior (B j))))
    (hB_fr : ∀ j ∈ s, volume (frontier (B j)) = 0) :
    cenX (⋃ j ∈ s, B j) =
      (∑ j ∈ s, cenX (B j) * volume.real (B j)) / (∑ j ∈ s, volume.real (B j)) := by
  have h_pair := pairwise_volume_inter_eq_zero_of_disjoint_interior s hB_disj hB_fr
  have h_cent := centroid_biUnion_eq s
    (fun j hj ↦ (hB_cpt j hj).isClosed.nullMeasurableSet)
    (fun j hj ↦ (hB_cpt j hj).measure_lt_top.ne) h_pair
    (fun j hj ↦ continuous_id.continuousOn.integrableOn_compact (hB_cpt j hj))
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h_cent
  rw [cenX_def, h0]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, cenX_def,
    div_eq_inv_mul, mul_comm]

/-- Equation (1), second coordinate: $\mathrm{cen}_y\bigl(\bigcup_{j \in s} B_j\bigr)$ for a finite
collection of compact planar sets with pairwise disjoint interiors (specializing to the classical
area-weighted average when total area is positive). -/
theorem cenY_biUnion_eq {ι : Type*} (s : Finset ι) {B : ι → Set (EuclideanSpace ℝ (Fin 2))}
    (hB_cpt : ∀ j ∈ s, IsCompact (B j))
    (hB_disj : (s : Set ι).Pairwise (Disjoint on (fun j ↦ _root_.interior (B j))))
    (hB_fr : ∀ j ∈ s, volume (frontier (B j)) = 0) :
    cenY (⋃ j ∈ s, B j) =
      (∑ j ∈ s, cenY (B j) * volume.real (B j)) / (∑ j ∈ s, volume.real (B j)) := by
  have h_pair := pairwise_volume_inter_eq_zero_of_disjoint_interior s hB_disj hB_fr
  have h_cent := centroid_biUnion_eq s
    (fun j hj ↦ (hB_cpt j hj).isClosed.nullMeasurableSet)
    (fun j hj ↦ (hB_cpt j hj).measure_lt_top.ne) h_pair
    (fun j hj ↦ continuous_id.continuousOn.integrableOn_compact (hB_cpt j hj))
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_cent
  rw [cenY_def, h1]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, cenY_def,
    div_eq_inv_mul, mul_comm]

/-! ### Planar Steiner symmetrization (Section 2 Lemma) -/

/-- Section 2 Lemma: Steiner symmetrization of a bounded convex planar set preserves convexity. -/
theorem convex_steinerSymmetral_plane (u : EuclideanSpace ℝ (Fin 2))
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    (hD_conv : Convex ℝ D) :
    Convex ℝ (Set.steinerSymmetral u D) :=
  convex_steinerSymmetral_of_isBounded u hD_bdd hD_conv

/-- Steiner symmetrization across the vertical axis `x = 0` (along `u = (1, 0)`) preserves `cenY`
for every compact convex planar set. -/
theorem cenY_steinerSymmetral_horiz {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) :
    cenY (Set.steinerSymmetral (!₂[(1 : ℝ), 0]) K) = cenY K := by
  have h_proj := centroid_steinerSymmetral_eq_orthComplProj (!₂[(1 : ℝ), 0]) hK_cpt hK_conv
  have h_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_proj
  rw [cenY_def, h1, EuclideanGeometry.orthComplProj_apply_of_norm_eq_one h_norm]
  simp [cenY_def]

/-! ### Regular and affine-regular hexagons and cyclic symmetry -/

/-- Vertices $(\cos(k\pi/3), \sin(k\pi/3))$ ($k = 0, \dots, 5$) of the standard unit regular
hexagon in $\mathbb{R}^2$. -/
def regularHexagonVertices (k : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos ((k : ℝ) * Real.pi / 3), Real.sin ((k : ℝ) * Real.pi / 3)]

theorem regularHexagonVertices_def (k : Fin 6) :
    regularHexagonVertices k =
      !₂[Real.cos ((k : ℝ) * Real.pi / 3), Real.sin ((k : ℝ) * Real.pi / 3)] := rfl

/-- The standard unit regular hexagon in $\mathbb{R}^2$. -/
def regularHexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range regularHexagonVertices)

theorem regularHexagon_def :
    regularHexagon = convexHull ℝ (Set.range regularHexagonVertices) := rfl

/-- Canonical affine-regular hexagon vertices $a_1, \dots, a_6$:
$(1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1), (2, 0)$. -/
def canonicalHexagonVertices : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(1 : ℝ), 1], !₂[-1, 1], !₂[-2, 0], !₂[-1, -1], !₂[1, -1], !₂[2, 0]]

theorem canonicalHexagonVertices_def :
    canonicalHexagonVertices =
      ![!₂[(1 : ℝ), 1], !₂[-1, 1], !₂[-2, 0], !₂[-1, -1], !₂[1, -1], !₂[2, 0]] := rfl

/-- The canonical affine-regular hexagon $H_0 = \mathrm{conv}\{a_1, \dots, a_6\}$ centered at
$(0, 0)$. -/
def canonicalHexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range canonicalHexagonVertices)

theorem canonicalHexagon_def :
    canonicalHexagon = convexHull ℝ (Set.range canonicalHexagonVertices) := rfl

/-- A planar set $H$ is an *affine-regular hexagon* with center $c$ if
$H = e(\mathrm{regularHexagon})$ and $c = e(0)$ for an invertible affine map $e$. -/
def IsAffineRegularHexagon (H : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
    H = e '' regularHexagon ∧ c = e 0

theorem isAffineRegularHexagon_def (H : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) :
    IsAffineRegularHexagon H c ↔
      ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        H = e '' regularHexagon ∧ c = e 0 :=
  Iff.rfl

/-- An affine-regular hexagon $H$ with center $c$ is *inscribed* in $A \subset \mathbb{R}^2$ if all
six vertices of $H$ lie on the boundary $\partial A = \mathrm{frontier}\ A$. -/
def IsInscribedAffineRegularHexagon (H : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
    H = e '' regularHexagon ∧ c = e 0 ∧
      ∀ k : Fin 6, e (regularHexagonVertices k) ∈ frontier A

theorem isInscribedAffineRegularHexagon_def (H : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsInscribedAffineRegularHexagon H c A ↔
      ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        H = e '' regularHexagon ∧ c = e 0 ∧
          ∀ k : Fin 6, e (regularHexagonVertices k) ∈ frontier A :=
  Iff.rfl

private def regularToCanonicalLinear :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[2 * p 0, (2 / Real.sqrt 3) * p 1]
  invFun p := !₂[p 0 / 2, (Real.sqrt 3 / 2) * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring
  left_inv p := by
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> simp; field_simp [hs]
  right_inv p := by
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i <;> simp <;> field_simp [hs]

private lemma regularToCanonicalLinear_vertex (k : Fin 6) :
    regularToCanonicalLinear (regularHexagonVertices k) =
      canonicalHexagonVertices (k + 5) := by
  fin_cases k
  · ext i; fin_cases i <;> simp [regularToCanonicalLinear, regularHexagonVertices,
      canonicalHexagonVertices]
  · have hc : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hsn : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    ext i; fin_cases i <;> simp [regularToCanonicalLinear, regularHexagonVertices,
      canonicalHexagonVertices, hc, hsn]
  · have harg : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have hc : Real.cos ((2 : ℝ) * Real.pi / 3) = -(1 / 2) := by
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsn : Real.sin ((2 : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp [regularToCanonicalLinear, regularHexagonVertices,
      canonicalHexagonVertices, hc, hsn]
  · have harg : (3 : ℝ) * Real.pi / 3 = Real.pi := by ring
    ext i; fin_cases i <;> simp [regularToCanonicalLinear, regularHexagonVertices,
      canonicalHexagonVertices, harg]
  · have harg : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    have hc : Real.cos ((4 : ℝ) * Real.pi / 3) = -(1 / 2) := by
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]
    have hsn : Real.sin ((4 : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [harg, Real.sin_add_pi, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp [regularToCanonicalLinear, regularHexagonVertices,
      canonicalHexagonVertices, hc, hsn]
  · have harg : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    have hc : Real.cos ((5 : ℝ) * Real.pi / 3) = 1 / 2 := by
      rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsn : Real.sin ((5 : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [harg, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp [regularToCanonicalLinear, regularHexagonVertices,
      canonicalHexagonVertices, hc, hsn]

private lemma image_regularToCanonicalLinear_regularHexagon :
    regularToCanonicalLinear.toAffineEquiv '' regularHexagon = canonicalHexagon := by
  rw [regularHexagon_def, canonicalHexagon_def, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull, ← Set.range_comp]
  congr 1
  ext x
  simp only [AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, Function.comp_apply,
    regularToCanonicalLinear_vertex, Set.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 5, hk⟩
  · rintro ⟨j, hj⟩
    refine ⟨j - 5, ?_⟩
    have hidx : j - 5 + 5 = j := sub_add_cancel j 5
    rwa [hidx]

/-- `canonicalHexagon` is an affine-regular hexagon centered at `0`. -/
theorem isAffineRegularHexagon_canonicalHexagon :
    IsAffineRegularHexagon canonicalHexagon 0 :=
  ⟨regularToCanonicalLinear.toAffineEquiv,
    image_regularToCanonicalLinear_regularHexagon.symm, by simp⟩

/-- Every inscribed affine-regular hexagon `H` in a convex body `A` is a subset of `A` and can be
mapped onto `canonicalHexagon` (with center at `0`) by an invertible affine transformation. -/
theorem exists_affineEquiv_canonicalHexagon_of_inscribed
    {H A : Set (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)}
    (hA : IsConvexBody A) (hH : IsInscribedAffineRegularHexagon H c A) :
    H ⊆ A ∧ ∃ ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      ψ '' H = canonicalHexagon ∧ ψ c = 0 ∧
        ∀ i : Fin 6, canonicalHexagonVertices i ∈ frontier (ψ '' A) := by
  obtain ⟨e, rfl, rfl, hfr⟩ := hH
  let e₀ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    regularToCanonicalLinear.toAffineEquiv
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := e.symm.trans e₀
  have hsub : e '' regularHexagon ⊆ A := by
    rw [regularHexagon_def, ← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull]
    refine convexHull_min ?_ hA.convex
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact frontier_subset_closure.trans hA.isClosed.closure_eq.subset (hfr k)
  refine ⟨hsub, ψ, ?_, ?_, ?_⟩
  · ext y
    simp only [ψ, AffineEquiv.coe_trans, Function.comp_apply, Set.mem_image,
      exists_exists_and_eq_and, AffineEquiv.symm_apply_apply]
    rw [← image_regularToCanonicalLinear_regularHexagon]
    simp [e₀]
  · change e₀ (e.symm (e 0)) = 0
    rw [e.symm_apply_apply]
    simp [e₀]
  · intro i
    have h_eq_idx : canonicalHexagonVertices i = e₀ (regularHexagonVertices (i - 5)) := by
      have hv := regularToCanonicalLinear_vertex (i - 5)
      have hidx : i - 5 + 5 = i := sub_add_cancel i 5
      rw [hidx] at hv
      exact hv.symm
    let ψHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toEquiv := ψ.toEquiv
        continuous_toFun := ψ.toAffineMap.continuous_of_finiteDimensional
        continuous_invFun := ψ.symm.toAffineMap.continuous_of_finiteDimensional }
    have h_homeo : (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' frontier A =
        frontier (ψ '' A) := ψHomeo.image_frontier A
    rw [← h_homeo, h_eq_idx]
    refine ⟨e (regularHexagonVertices (i - 5)), hfr (i - 5), ?_⟩
    change e₀ (e.symm (e (regularHexagonVertices (i - 5)))) = _
    rw [e.symm_apply_apply]

/-- Linear automorphism rotating the vertices of `canonicalHexagon` cyclically by one step:
$a_1 \mapsto a_2 \mapsto a_3 \mapsto a_4 \mapsto a_5 \mapsto a_6 \mapsto a_1$. -/
def rotHex : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[(1 / 2 : ℝ) * p 0 - (3 / 2 : ℝ) * p 1, (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1]
  invFun p := !₂[(1 / 2 : ℝ) * p 0 + (3 / 2 : ℝ) * p 1, -(1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring
  left_inv p := by ext i; fin_cases i <;> simp <;> ring
  right_inv p := by ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem rotHex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    rotHex p =
      !₂[(1 / 2 : ℝ) * p 0 - (3 / 2 : ℝ) * p 1, (1 / 2 : ℝ) * p 0 + (1 / 2 : ℝ) * p 1] := rfl

/-- `rotHex` cycles `canonicalHexagonVertices` by `+1` modulo `6`. -/
theorem rotHex_vertex (i : Fin 6) :
    rotHex (canonicalHexagonVertices i) = canonicalHexagonVertices (i + 1) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [rotHex_apply, canonicalHexagonVertices] <;> norm_num

private def modSix (k : ℕ) : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩

private lemma modSix_zero : modSix 0 = 0 := rfl

private lemma modSix_succ (k : ℕ) : modSix (k + 1) = modSix k + 1 := by
  ext
  simp [modSix, Fin.val_add, Nat.add_mod]

/-- Iterating `rotHex` `k` times maps `canonicalHexagonVertices i` to
`canonicalHexagonVertices (i + ⟨k % 6, _⟩)`. -/
theorem rotHex_iterate_vertex (k : ℕ) (i : Fin 6) :
    (rotHex^[k]) (canonicalHexagonVertices i) =
      canonicalHexagonVertices (i + ⟨k % 6, Nat.mod_lt k (by decide)⟩) := by
  change (rotHex^[k]) (canonicalHexagonVertices i) = canonicalHexagonVertices (i + modSix k)
  induction k generalizing i with
  | zero => simp [modSix_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, rotHex_vertex, ih, modSix_succ]
    congr 1
    abel

private lemma rotHex_pow_coe (k : ℕ) :
    ((rotHex ^ k : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (rotHex^[k]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    have h1 : (rotHex ^ (k + 1)) x = rotHex ((rotHex ^ k) x) := by simp [pow_succ']
    rw [h1, ih]
    exact (Function.iterate_succ_apply' rotHex k x).symm

/-- Every iterate `rotHex^[k]` maps `canonicalHexagon` onto itself. -/
theorem rotHex_iterate_image_canonicalHexagon (k : ℕ) :
    (rotHex^[k]) '' canonicalHexagon = canonicalHexagon := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := rotHex ^ k
  have he : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (rotHex^[k]) :=
    rotHex_pow_coe k
  rw [← he, canonicalHexagon_def, ← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull, ← Set.range_comp]
  congr 1
  ext x
  simp only [AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, Function.comp_apply,
    he, rotHex_iterate_vertex, Set.mem_range]
  change (∃ i : Fin 6, canonicalHexagonVertices (i + modSix k) = x) ↔
    ∃ j : Fin 6, canonicalHexagonVertices j = x
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + modSix k, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨j - modSix k, ?_⟩
    have hidx : j - modSix k + modSix k = j := sub_add_cancel _ _
    rwa [hidx]

/-! ### Coordinate characterization of `canonicalHexagon` and `(4 / 21) • canonicalHexagon` -/

private lemma mem_convex_of_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • x + b • y + c • z ∈ S := by
  by_cases hbc : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    simpa [hb0, hc0, ha1] using hx
  · have hpos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
    have h1 : a + (b + c) = 1 := by linarith
    have h2 : b / (b + c) + c / (b + c) = 1 := by field_simp [hpos.ne']
    have hyz : (b / (b + c)) • y + (c / (b + c)) • z ∈ S :=
      hS hy hz (div_nonneg hb hpos.le) (div_nonneg hc hpos.le) h2
    have heq : a • x + b • y + c • z =
        a • x + (b + c) • ((b / (b + c)) • y + (c / (b + c)) • z) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', add_assoc]
    rw [heq]
    exact hS hx hyz ha hpos.le h1

private lemma neg_canonicalHexagonVertex (i : Fin 6) :
    -canonicalHexagonVertices i = canonicalHexagonVertices (i + 3) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [canonicalHexagonVertices]

private lemma neg_canonicalHexagon : -canonicalHexagon = canonicalHexagon := by
  have heq : -canonicalHexagon =
      (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) ''
        canonicalHexagon := by
    ext x; simp
  rw [heq, canonicalHexagon_def, ← LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull, ← Set.range_comp]
  congr 1
  ext x
  simp only [AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_neg, Function.comp_apply,
    neg_canonicalHexagonVertex, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i + 3, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨j - 3, ?_⟩
    have hidx : j - 3 + 3 = j := sub_add_cancel j 3
    rwa [hidx]

private lemma canonicalHexagon_mem_of_upper {p : EuclideanSpace ℝ (Fin 2)}
    (hy0 : 0 ≤ p 1) (hy : p 1 ≤ 1) (hxy1 : p 0 + p 1 ≤ 2) (hxy2 : -p 0 + p 1 ≤ 2) :
    p ∈ canonicalHexagon := by
  rw [canonicalHexagon_def]
  have hv : ∀ i : Fin 6,
      canonicalHexagonVertices i ∈ convexHull ℝ (Set.range canonicalHexagonVertices) :=
    fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hconv := convex_convexHull ℝ (Set.range canonicalHexagonVertices)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ (Set.range canonicalHexagonVertices) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) =
        (1 / 2 : ℝ) • canonicalHexagonVertices 0 + (1 / 2 : ℝ) • canonicalHexagonVertices 3 := by
      ext j; fin_cases j <;> simp [canonicalHexagonVertices]
    rw [h0]
    exact hconv (hv 0) (hv 3) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : p 1 ≤ p 0
  · have hp : p = ((2 - p 0 - p 1) / 2) • (0 : EuclideanSpace ℝ (Fin 2)) +
        p 1 • canonicalHexagonVertices 0 + ((p 0 - p 1) / 2) • canonicalHexagonVertices 5 := by
      ext j; fin_cases j <;> simp [canonicalHexagonVertices]
    rw [hp]
    exact mem_convex_of_three hconv hzero (hv 0) (hv 5)
      (by linarith) hy0 (by linarith) (by ring)
  · by_cases h2 : -p 1 ≤ p 0
    · have hp : p = (1 - p 1) • (0 : EuclideanSpace ℝ (Fin 2)) +
          ((p 1 + p 0) / 2) • canonicalHexagonVertices 0 +
          ((p 1 - p 0) / 2) • canonicalHexagonVertices 1 := by
        ext j; fin_cases j <;> simp [canonicalHexagonVertices] <;> ring
      rw [hp]
      exact mem_convex_of_three hconv hzero (hv 0) (hv 1)
        (by linarith) (by linarith) (by linarith) (by ring)
    · have hp : p = ((2 + p 0 - p 1) / 2) • (0 : EuclideanSpace ℝ (Fin 2)) +
          p 1 • canonicalHexagonVertices 1 + ((-p 0 - p 1) / 2) • canonicalHexagonVertices 2 := by
        ext j; fin_cases j <;> simp [canonicalHexagonVertices]
      rw [hp]
      exact mem_convex_of_three hconv hzero (hv 1) (hv 2)
        (by linarith) hy0 (by linarith) (by ring)

/-- Exact coordinate characterization of `canonicalHexagon`:
$|y| \le 1$, $|x + y| \le 2$, and $|x - y| \le 2$. -/
theorem mem_canonicalHexagon_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ canonicalHexagon ↔
      |p 1| ≤ 1 ∧ |p 0 + p 1| ≤ 2 ∧ |p 0 - p 1| ≤ 2 := by
  constructor
  · rw [canonicalHexagon_def]
    intro hp
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | |q 1| ≤ 1 ∧ |q 0 + q 1| ≤ 2 ∧ |q 0 - q 1| ≤ 2}
    have hS_sub : Set.range canonicalHexagonVertices ⊆ S := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [S, canonicalHexagonVertices] <;> norm_num
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
        at hx hy ⊢
      refine ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
        ⟨by nlinarith [hx.2.1.1, hy.2.1.1], by nlinarith [hx.2.1.2, hy.2.1.2]⟩,
        ⟨by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩⟩
    exact convexHull_min hS_sub hS_conv hp
  · rintro ⟨hy, hxy1, hxy2⟩
    rw [abs_le] at hy hxy1 hxy2
    by_cases hy0 : 0 ≤ p 1
    · exact canonicalHexagon_mem_of_upper hy0 hy.2 hxy1.2 (by linarith [hxy2.1])
    · have hneg_mem : -p ∈ canonicalHexagon :=
        canonicalHexagon_mem_of_upper (by simp; linarith) (by simp; linarith)
          (by simp; linarith [hxy1.1]) (by simp; linarith [hxy2.2])
      have hmem : p ∈ -canonicalHexagon := by simpa [Set.mem_neg] using hneg_mem
      rwa [neg_canonicalHexagon] at hmem

/-- `canonicalHexagon` is a full-dimensional planar convex body with `cenY canonicalHexagon = 0`. -/
theorem isConvexBody_canonicalHexagon :
    IsConvexBody canonicalHexagon ∧ cenY canonicalHexagon = 0 := by
  have hconv : Convex ℝ canonicalHexagon := by
    rw [canonicalHexagon_def]; exact convex_convexHull ℝ _
  have hclosed : IsClosed canonicalHexagon := by
    have heq : canonicalHexagon =
        {p : EuclideanSpace ℝ (Fin 2) | |p 1| ≤ 1 ∧ |p 0 + p 1| ≤ 2 ∧ |p 0 - p 1| ≤ 2} := by
      ext p; exact mem_canonicalHexagon_iff p
    rw [heq]
    have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    refine (isClosed_le hc1.abs continuous_const).inter
      ((isClosed_le (hc0.add hc1).abs continuous_const).inter
        (isClosed_le (hc0.sub hc1).abs continuous_const))
  have hbnd : Bornology.IsBounded canonicalHexagon := by
    refine Metric.isBounded_closedBall.subset (convexHull_min ?_ (convex_closedBall 0 2))
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [canonicalHexagonVertices] <;> norm_num
  have hcomp : IsCompact canonicalHexagon :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbnd
  have hint : (_root_.interior canonicalHexagon).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro p hp
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hp
    have h0sq : |p 0| ≤ 1 / 2 := by
      have h0le : |p 0| ≤ Real.sqrt (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) := by
        simpa [Real.norm_eq_abs] using
          Real.abs_le_sqrt (by nlinarith [sq_nonneg (p 1)] : (p 0) ^ 2 ≤ _)
      linarith
    have h1sq : |p 1| ≤ 1 / 2 := by
      have h1le : |p 1| ≤ Real.sqrt (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) := by
        simpa [Real.norm_eq_abs] using
          Real.abs_le_sqrt (by nlinarith [sq_nonneg (p 0)] : (p 1) ^ 2 ≤ _)
      linarith
    rw [abs_le] at h0sq h1sq
    rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcen : cenY canonicalHexagon = 0 := by
    rw [cenY_def, centroid_eq_zero_of_neg_eq neg_canonicalHexagon]
    simp
  exact ⟨⟨hconv, hcomp, hint⟩, hcen⟩

/-- Reduction of membership in $(4 / 21) H_0$ around `0` to the six rotated half-planes
`((rotHex^[k]) q) 1 ≤ 4 / 21`. -/
theorem mem_homothety_canonicalHexagon_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) (4 / 21 : ℝ) '' canonicalHexagon ↔
      ∀ k : Fin 6, ((rotHex^[k.1]) q) 1 ≤ 4 / 21 := by
  have hhom : AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) (4 / 21 : ℝ) '' canonicalHexagon =
      (4 / 21 : ℝ) • canonicalHexagon := by
    ext x; simp [AffineMap.homothety_apply, Set.mem_smul_set]
  rw [hhom]
  constructor
  · rintro ⟨x, hx, rfl⟩ k
    have hrot : (rotHex^[k.1]) x ∈ canonicalHexagon :=
      rotHex_iterate_image_canonicalHexagon k.1 ▸ ⟨x, hx, rfl⟩
    have hy := (abs_le.mp ((mem_canonicalHexagon_iff _).mp hrot).1).2
    have hlin : ∀ n : ℕ, (rotHex^[n]) ((4 / 21 : ℝ) • x) = (4 / 21 : ℝ) • ((rotHex^[n]) x) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotHex.map_smul]
    rw [hlin k.1, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    have h4 := hall 4
    have h5 := hall 5
    change q 1 ≤ 4 / 21 at h0
    change (rotHex q) 1 ≤ 4 / 21 at h1
    change (rotHex (rotHex q)) 1 ≤ 4 / 21 at h2
    change (rotHex (rotHex (rotHex q))) 1 ≤ 4 / 21 at h3
    change (rotHex (rotHex (rotHex (rotHex q)))) 1 ≤ 4 / 21 at h4
    change (rotHex (rotHex (rotHex (rotHex (rotHex q))))) 1 ≤ 4 / 21 at h5
    simp only [rotHex_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4 h5
    have hmem : (21 / 4 : ℝ) • q ∈ canonicalHexagon := by
      rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
      simp only [PiLp.smul_apply, smul_eq_mul]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨(21 / 4 : ℝ) • q, hmem, ?_⟩
    dsimp only
    rw [smul_smul]
    norm_num

/-! ### Star $S(H_0)$ over `canonicalHexagon`, $A \subseteq S(H_0)$, and upper truncation -/

/-- Outer star vertices $\bar{a}_1, \dots, \bar{a}_6$:
$(3, 1), (0, 2), (-3, 1), (-3, -1), (0, -2), (3, -1)$. -/
def outerStarVertices : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(3 : ℝ), 1], !₂[0, 2], !₂[-3, 1], !₂[-3, -1], !₂[0, -2], !₂[3, -1]]

theorem outerStarVertices_def :
    outerStarVertices =
      ![!₂[(3 : ℝ), 1], !₂[0, 2], !₂[-3, 1], !₂[-3, -1], !₂[0, -2], !₂[3, -1]] := rfl

/-- The $i$-th outer star triangle $T_{i+1}(H_0) = a_i \bar{a}_{i+1} a_{i+1}$
($i = 0, \dots, 5$). -/
def starTriangle (i : Fin 6) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {canonicalHexagonVertices (i + 5), outerStarVertices i,
    canonicalHexagonVertices i}

theorem starTriangle_def (i : Fin 6) :
    starTriangle i =
      convexHull ℝ {canonicalHexagonVertices (i + 5), outerStarVertices i,
        canonicalHexagonVertices i} := rfl

/-- The star $S(H_0) = H_0 \cup \bigcup_{i=0}^5 T_{i+1}(H_0)$ over `canonicalHexagon`. -/
def starOverCanonicalHexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  canonicalHexagon ∪ ⋃ i : Fin 6, starTriangle i

theorem starOverCanonicalHexagon_def :
    starOverCanonicalHexagon = canonicalHexagon ∪ ⋃ i : Fin 6, starTriangle i := rfl

private lemma rotHex_outerStarVertex (i : Fin 6) :
    rotHex (outerStarVertices i) = outerStarVertices (i + 1) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [rotHex_apply, outerStarVertices] <;> norm_num

private lemma rotHex_iterate_outerStarVertex (k : ℕ) (i : Fin 6) :
    (rotHex^[k]) (outerStarVertices i) = outerStarVertices (i + modSix k) := by
  induction k generalizing i with
  | zero => simp [modSix_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, rotHex_outerStarVertex, ih, modSix_succ]
    congr 1
    abel

private lemma rotHex_iterate_image_starOverCanonicalHexagon (k : ℕ) :
    (rotHex^[k]) '' starOverCanonicalHexagon = starOverCanonicalHexagon := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := rotHex ^ k
  have he : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (rotHex^[k]) :=
    rotHex_pow_coe k
  rw [starOverCanonicalHexagon, Set.image_union, rotHex_iterate_image_canonicalHexagon k,
    Set.image_iUnion]
  congr 1
  ext x
  simp only [Set.mem_iUnion, starTriangle]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + modSix k, ?_⟩
    rw [← he, ← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
      AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, he] at hi
    simp only [rotHex_iterate_vertex, rotHex_iterate_outerStarVertex] at hi
    change x ∈ convexHull ℝ {canonicalHexagonVertices (i + 5 + modSix k),
      outerStarVertices (i + modSix k), canonicalHexagonVertices (i + modSix k)} at hi
    have hidx : i + 5 + modSix k = i + modSix k + 5 := by abel
    rwa [hidx] at hi
  · rintro ⟨j, hj⟩
    refine ⟨j - modSix k, ?_⟩
    rw [← he, ← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
      AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, he]
    simp only [rotHex_iterate_vertex, rotHex_iterate_outerStarVertex]
    change x ∈ convexHull ℝ {canonicalHexagonVertices (j - modSix k + 5 + modSix k),
      outerStarVertices (j - modSix k + modSix k),
      canonicalHexagonVertices (j - modSix k + modSix k)}
    have hidx : j - modSix k + 5 + modSix k = j + 5 := by abel
    have hidx2 : j - modSix k + modSix k = j := sub_add_cancel _ _
    rwa [hidx, hidx2]

private lemma mem_starTriangle_one_of_coords {p : EuclideanSpace ℝ (Fin 2)}
    (hy : 1 ≤ p 1) (hxy1 : p 0 + p 1 ≤ 2) (hxy2 : -p 0 + p 1 ≤ 2) :
    p ∈ starTriangle 1 := by
  rw [starTriangle]
  have hv0 : canonicalHexagonVertices (1 + 5) ∈
      convexHull ℝ ({canonicalHexagonVertices (1 + 5), outerStarVertices 1,
        canonicalHexagonVertices 1} : Set _) :=
    subset_convexHull ℝ _ (by simp)
  have hv1 : outerStarVertices 1 ∈
      convexHull ℝ ({canonicalHexagonVertices (1 + 5), outerStarVertices 1,
        canonicalHexagonVertices 1} : Set _) :=
    subset_convexHull ℝ _ (by simp)
  have hv2 : canonicalHexagonVertices 1 ∈
      convexHull ℝ ({canonicalHexagonVertices (1 + 5), outerStarVertices 1,
        canonicalHexagonVertices 1} : Set _) :=
    subset_convexHull ℝ _ (by simp)
  have hp : p = ((2 + p 0 - p 1) / 2) • canonicalHexagonVertices (1 + 5) +
      (p 1 - 1) • outerStarVertices 1 + ((2 - p 0 - p 1) / 2) • canonicalHexagonVertices 1 := by
    ext j; fin_cases j <;> simp [canonicalHexagonVertices, outerStarVertices] <;> ring
  rw [hp]
  exact mem_convex_of_three (convex_convexHull ℝ _) hv0 hv1 hv2
    (by linarith) (by linarith) (by linarith) (by ring)

/-- Coordinate bounds satisfied by points in each outer star triangle `starTriangle i`. -/
theorem mem_starTriangle_coord_bounds {i : Fin 6} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ starTriangle i) :
    ((i = 0 ∧ 2 ≤ p 0 + p 1 ∧ p 1 ≤ 1 ∧ p 0 - p 1 ≤ 2) ∨
     (i = 1 ∧ 1 ≤ p 1 ∧ p 0 + p 1 ≤ 2 ∧ -p 0 + p 1 ≤ 2) ∨
     (i = 2 ∧ 2 ≤ -p 0 + p 1 ∧ p 1 ≤ 1 ∧ -p 0 - p 1 ≤ 2) ∨
     (i = 3 ∧ 2 ≤ -p 0 - p 1 ∧ -1 ≤ p 1 ∧ -p 0 + p 1 ≤ 2) ∨
     (i = 4 ∧ 1 ≤ -p 1 ∧ -p 0 - p 1 ≤ 2 ∧ p 0 - p 1 ≤ 2) ∨
     (i = 5 ∧ 2 ≤ p 0 - p 1 ∧ -1 ≤ p 1 ∧ p 0 + p 1 ≤ 2)) := by
  rw [starTriangle] at hp
  fin_cases i
  · left; refine ⟨rfl, ?_⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 2 ≤ q 0 + q 1 ∧ q 1 ≤ 1 ∧ q 0 - q 1 ≤ 2}
    exact convexHull_min (t := S)
      (by rintro _ (rfl | rfl | rfl) <;> dsimp [S] <;>
        simp [canonicalHexagonVertices, outerStarVertices] <;> norm_num)
      (fun x hx y hy a b ha hb hab ↦ by
        simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩) hp
  · right; left; refine ⟨rfl, ?_⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 1 ≤ q 1 ∧ q 0 + q 1 ≤ 2 ∧ -q 0 + q 1 ≤ 2}
    exact convexHull_min (t := S)
      (by rintro _ (rfl | rfl | rfl) <;> dsimp [S] <;>
        simp [canonicalHexagonVertices, outerStarVertices] <;> norm_num)
      (fun x hx y hy a b ha hb hab ↦ by
        simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩) hp
  · right; right; left; refine ⟨rfl, ?_⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 2 ≤ -q 0 + q 1 ∧ q 1 ≤ 1 ∧ -q 0 - q 1 ≤ 2}
    exact convexHull_min (t := S)
      (by rintro _ (rfl | rfl | rfl) <;> dsimp [S] <;>
        simp [canonicalHexagonVertices, outerStarVertices] <;> norm_num)
      (fun x hx y hy a b ha hb hab ↦ by
        simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩) hp
  · right; right; right; left; refine ⟨rfl, ?_⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 2 ≤ -q 0 - q 1 ∧ -1 ≤ q 1 ∧ -q 0 + q 1 ≤ 2}
    exact convexHull_min (t := S)
      (by rintro _ (rfl | rfl | rfl) <;> dsimp [S] <;>
        simp [canonicalHexagonVertices, outerStarVertices] <;> norm_num)
      (fun x hx y hy a b ha hb hab ↦ by
        simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩) hp
  · right; right; right; right; left; refine ⟨rfl, ?_⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 1 ≤ -q 1 ∧ -q 0 - q 1 ≤ 2 ∧ q 0 - q 1 ≤ 2}
    exact convexHull_min (t := S)
      (by rintro _ (rfl | rfl | rfl) <;> dsimp [S] <;>
        simp [canonicalHexagonVertices, outerStarVertices] <;> norm_num)
      (fun x hx y hy a b ha hb hab ↦ by
        simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩) hp
  · right; right; right; right; right; refine ⟨rfl, ?_⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 2 ≤ q 0 - q 1 ∧ -1 ≤ q 1 ∧ q 0 + q 1 ≤ 2}
    exact convexHull_min (t := S)
      (by rintro _ (rfl | rfl | rfl) <;> dsimp [S] <;>
        simp [canonicalHexagonVertices, outerStarVertices] <;> norm_num)
      (fun x hx y hy a b ha hb hab ↦ by
        simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩) hp

private lemma vertex0_mem_interior_of_upper_right {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA_conv : Convex ℝ A) {p : EuclideanSpace ℝ (Fin 2)} (hpA : p ∈ A)
    (ha2 : canonicalHexagonVertices 1 ∈ A) (ha3 : canonicalHexagonVertices 2 ∈ A)
    (ha6 : canonicalHexagonVertices 5 ∈ A)
    (hy : 1 < p 1) (hxy : 2 < p 0 + p 1) :
    canonicalHexagonVertices 0 ∈ _root_.interior A := by
  let D : ℝ := p 0 + 3 * p 1 - 2
  let M : ℝ := max (2 * p 1) (p 0 - p 1 + 2)
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_gt2 : 2 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_lt : M < D := max_lt (by dsimp [D]; linarith) (by dsimp [D]; linarith)
  let lam : ℝ := 1 / D + 1 / M
  have hlam_pos : 0 < lam := by positivity
  have hlt_inv : 1 / D < 1 / M := one_div_lt_one_div_of_lt hM_pos hM_lt
  have hlam_gt : 2 / D < lam := by
    have h2 : 2 / D = 1 / D + 1 / D := by ring
    dsimp [lam]; linarith [hlt_inv]
  have hlam_lt : lam < 2 / M := by
    have h2 : 2 / M = 1 / M + 1 / M := by ring
    dsimp [lam]; linarith [hlt_inv]
  have hlam_lt1 : lam < 1 := lt_trans hlam_lt ((div_lt_one hM_pos).mpr hM_gt2)
  let mu2 : ℝ := 1 - lam * p 1
  let mu3 : ℝ := (lam * D - 2) / 4
  let mu6 : ℝ := (2 - lam * (p 0 - p 1 + 2)) / 4
  have hmu2_pos : 0 < mu2 := by
    have hM1 : 2 * p 1 ≤ M := le_max_left _ _
    have hlamM : lam * M < 2 := (lt_div_iff₀ hM_pos).mp hlam_lt
    have h2p : lam * (2 * p 1) ≤ lam * M := mul_le_mul_of_nonneg_left hM1 hlam_pos.le
    dsimp [mu2]; linarith
  have hmu3_pos : 0 < mu3 := by
    have h1 : 2 < lam * D := (div_lt_iff₀ hD_pos).mp hlam_gt
    dsimp [mu3]; linarith
  have hmu6_pos : 0 < mu6 := by
    have hle : p 0 - p 1 + 2 ≤ M := le_max_right _ _
    have hlt : lam * M < 2 := (lt_div_iff₀ hM_pos).mp hlam_lt
    have h2p : lam * (p 0 - p 1 + 2) ≤ lam * M := mul_le_mul_of_nonneg_left hle hlam_pos.le
    dsimp [mu6]; linarith
  let r : ℝ := min (mu2 / 2) (min (mu3 / 2) (mu6 / 2))
  have hr_pos : 0 < r := lt_min (half_pos hmu2_pos) (lt_min (half_pos hmu3_pos) (half_pos hmu6_pos))
  refine mem_interior.mpr ⟨{q : EuclideanSpace ℝ (Fin 2) |
      |q 1 - 1| < r ∧ |(q 0 - 1) - (q 1 - 1)| < 4 * r}, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    have hq1 := abs_lt.mp hq.1
    have hq2 := abs_lt.mp hq.2
    let dq0 : ℝ := q 0 - 1
    let dq1 : ℝ := q 1 - 1
    let t2 : ℝ := mu2 + dq1
    let t3 : ℝ := mu3 - (dq0 + 3 * dq1) / 4
    let t6 : ℝ := mu6 + (dq0 - dq1) / 4
    have ht2 : 0 ≤ t2 := by
      dsimp [t2, dq1]; linarith [hq1.1, min_le_left (mu2 / 2) (min (mu3 / 2) (mu6 / 2))]
    have ht3 : 0 ≤ t3 := by
      have hr3 : r ≤ mu3 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp [t3, dq0, dq1]; linarith [hq1.2, hq2.2]
    have ht6 : 0 ≤ t6 := by
      have hr6 : r ≤ mu6 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp [t6, dq0, dq1]; linarith [hq2.1, hmu6_pos]
    have hsum : lam + t2 + t3 + t6 = 1 := by
      dsimp [t2, t3, t6, mu2, mu3, mu6, D]; ring
    have hq_eq : q = lam • p + t2 • canonicalHexagonVertices 1 +
        t3 • canonicalHexagonVertices 2 + t6 • canonicalHexagonVertices 5 := by
      ext j; fin_cases j <;>
        simp [lam, t2, t3, t6, mu2, mu3, mu6, D, dq0, dq1, canonicalHexagonVertices]; ring
    rw [hq_eq, add_assoc, add_assoc]
    have ht236 : 0 < t2 + t3 + t6 := by linarith [hsum, hlam_lt1]
    have hw : (t2 / (t2 + t3 + t6)) • canonicalHexagonVertices 1 +
        (t3 / (t2 + t3 + t6)) • canonicalHexagonVertices 2 +
        (t6 / (t2 + t3 + t6)) • canonicalHexagonVertices 5 ∈ A :=
      mem_convex_of_three hA_conv ha2 ha3 ha6
        (div_nonneg ht2 ht236.le) (div_nonneg ht3 ht236.le) (div_nonneg ht6 ht236.le)
        (by field_simp [ht236.ne'])
    have heq2 : lam • p + (t2 • canonicalHexagonVertices 1 +
        (t3 • canonicalHexagonVertices 2 + t6 • canonicalHexagonVertices 5)) =
        lam • p + (t2 + t3 + t6) • ((t2 / (t2 + t3 + t6)) • canonicalHexagonVertices 1 +
          (t3 / (t2 + t3 + t6)) • canonicalHexagonVertices 2 +
          (t6 / (t2 + t3 + t6)) • canonicalHexagonVertices 5) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ ht236.ne', mul_div_cancel₀ _ ht236.ne', mul_div_cancel₀ _ ht236.ne']
      abel
    rw [heq2]
    exact hA_conv hpA hw hlam_pos.le ht236.le (by linarith)
  · have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    exact (isOpen_lt (hc1.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((hc0.sub continuous_const).sub (hc1.sub continuous_const)).abs continuous_const)
  · simp [canonicalHexagonVertices, hr_pos]

private def horizFlip : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[-p 0, p 1]
  invFun p := !₂[-p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' r p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

private lemma horizFlip_vertex (i : Fin 6) :
    horizFlip (canonicalHexagonVertices i) =
      canonicalHexagonVertices (![1, 0, 5, 4, 3, 2] i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [horizFlip, canonicalHexagonVertices]

/-- Enclosure $A \subseteq S(H_0)$: every planar convex body $A$ with `canonicalHexagon` inscribed
lies inside `starOverCanonicalHexagon`. -/
theorem subset_starOverCanonicalHexagon {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexBody A) (hfr : ∀ i : Fin 6, canonicalHexagonVertices i ∈ frontier A) :
    A ⊆ starOverCanonicalHexagon := by
  have hvA : ∀ i : Fin 6, canonicalHexagonVertices i ∈ A := fun i ↦
    frontier_subset_closure.trans hA.isClosed.closure_eq.subset (hfr i)
  intro p hpA
  by_contra hpS
  have hex_not : p ∉ canonicalHexagon := fun h ↦ hpS (Or.inl h)
  have h_exists_k : ∃ k : Fin 6, 1 < ((rotHex^[k.1]) p) 1 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    have h4 := hall 4
    have h5 := hall 5
    change p 1 ≤ 1 at h0
    change (rotHex p) 1 ≤ 1 at h1
    change (rotHex (rotHex p)) 1 ≤ 1 at h2
    change (rotHex (rotHex (rotHex p))) 1 ≤ 1 at h3
    change (rotHex (rotHex (rotHex (rotHex p)))) 1 ≤ 1 at h4
    change (rotHex (rotHex (rotHex (rotHex (rotHex p))))) 1 ≤ 1 at h5
    simp only [rotHex_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4 h5
    apply hex_not
    rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨k, hk1⟩ := h_exists_k
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := rotHex ^ k.1
  have he : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (rotHex^[k.1]) :=
    rotHex_pow_coe k.1
  let eHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := e.toEquiv
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  let q : EuclideanSpace ℝ (Fin 2) := (rotHex^[k.1]) p
  let B : Set (EuclideanSpace ℝ (Fin 2)) := e '' A
  have hB_conv : Convex ℝ B := hA.convex.linear_image e.toLinearMap
  have hqB : q ∈ B := ⟨p, hpA, he.symm ▸ rfl⟩
  have hq_not_S : q ∉ starOverCanonicalHexagon := by
    intro hqS
    have hpre := rotHex_iterate_image_starOverCanonicalHexagon k.1 ▸ hqS
    obtain ⟨p', hp'S, hp'eq⟩ := hpre
    have h_inj : Function.Injective (rotHex^[k.1]) := rotHex.injective.iterate k.1
    exact hpS ((h_inj hp'eq) ▸ hp'S)
  have hq_not_T1 : q ∉ starTriangle 1 := fun h ↦
    hq_not_S (Or.inr (Set.mem_iUnion.mpr ⟨1, h⟩))
  have hvB : ∀ i : Fin 6, canonicalHexagonVertices i ∈ B := fun i ↦ by
    refine ⟨canonicalHexagonVertices (i - k), hvA (i - k), ?_⟩
    rw [he, rotHex_iterate_vertex]
    change canonicalHexagonVertices (i - k + modSix k.1) = canonicalHexagonVertices i
    have hmk : modSix k.1 = k := Fin.ext (Nat.mod_eq_of_lt k.2)
    rw [hmk, sub_add_cancel]
  have hv0_not_intB : canonicalHexagonVertices 0 ∉ _root_.interior B := by
    intro hint
    have hfr0 := hfr (0 - k)
    have h_homeo : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' _root_.interior A =
        _root_.interior B := eHomeo.image_interior A
    rw [← h_homeo] at hint
    obtain ⟨x, hx_int, hxeq⟩ := hint
    have hx_eq_v : x = canonicalHexagonVertices (0 - k) := by
      apply e.injective
      rw [hxeq, he, rotHex_iterate_vertex]
      change canonicalHexagonVertices 0 = canonicalHexagonVertices (0 - k + modSix k.1)
      have hmk : modSix k.1 = k := Fin.ext (Nat.mod_eq_of_lt k.2)
      rw [hmk, sub_add_cancel]
    exact hfr0.2 (hx_eq_v ▸ hx_int)
  have hor : 2 < q 0 + q 1 ∨ 2 < -q 0 + q 1 := by
    by_contra hboth
    push Not at hboth
    exact hq_not_T1 (mem_starTriangle_one_of_coords hk1.le hboth.1 hboth.2)
  rcases hor with h_right | h_left
  · exact hv0_not_intB (vertex0_mem_interior_of_upper_right hB_conv hqB (hvB 1) (hvB 2) (hvB 5)
      hk1 h_right)
  · let B' : Set (EuclideanSpace ℝ (Fin 2)) := horizFlip '' B
    let hfHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toEquiv := horizFlip.toEquiv
        continuous_toFun := horizFlip.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := horizFlip.symm.toLinearMap.continuous_of_finiteDimensional }
    have hB'_conv : Convex ℝ B' := hB_conv.linear_image horizFlip.toLinearMap
    have hq'B' : horizFlip q ∈ B' := ⟨q, hqB, rfl⟩
    have hvB' : ∀ i : Fin 6, canonicalHexagonVertices i ∈ B' := fun i ↦ by
      refine ⟨canonicalHexagonVertices (![1, 0, 5, 4, 3, 2] i), hvB _, ?_⟩
      rw [horizFlip_vertex]
      fin_cases i <;> rfl
    have hv0_intB' : canonicalHexagonVertices 0 ∈ _root_.interior B' :=
      vertex0_mem_interior_of_upper_right hB'_conv hq'B' (hvB' 1) (hvB' 2) (hvB' 5)
        (by simpa [horizFlip] using hk1) (by simpa [horizFlip] using h_left)
    have h_homeo : (horizFlip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
        _root_.interior B = _root_.interior B' := hfHomeo.image_interior B
    rw [← h_homeo] at hv0_intB'
    obtain ⟨x, hx_int, hxeq⟩ := hv0_intB'
    have hx_eq : x = canonicalHexagonVertices 1 := by
      apply horizFlip.injective
      rw [hxeq, horizFlip_vertex]
      rfl
    have hv1_not_intB : canonicalHexagonVertices 1 ∉ _root_.interior B := by
      intro hint
      have hfr1 := hfr (1 - k)
      have h_hom2 : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ''
          _root_.interior A = _root_.interior B := eHomeo.image_interior A
      rw [← h_hom2] at hint
      obtain ⟨y, hy_int, hyeq⟩ := hint
      have hy_eq : y = canonicalHexagonVertices (1 - k) := by
        apply e.injective
        rw [hyeq, he, rotHex_iterate_vertex]
        change canonicalHexagonVertices 1 = canonicalHexagonVertices (1 - k + modSix k.1)
        have hmk : modSix k.1 = k := Fin.ext (Nat.mod_eq_of_lt k.2)
        rw [hmk, sub_add_cancel]
      exact hfr1.2 (hy_eq ▸ hy_int)
    exact hv1_not_intB (hx_eq ▸ hx_int)

/-! ### Upper truncation removing $T_4, T_5, T_6$ -/

/-- Upper truncation $A_{\mathrm{up}}$ of a planar body $A$, removing the lower star triangles
$T_4, T_5, T_6$ while preserving $H_0$ and symmetry across `x = 0`. -/
def upperTruncate (A : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  A ∩ {p : EuclideanSpace ℝ (Fin 2) | -1 ≤ p 1 ∧ -p 0 - p 1 ≤ 2 ∧ p 0 - p 1 ≤ 2}

theorem upperTruncate_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    upperTruncate A =
      A ∩ {p : EuclideanSpace ℝ (Fin 2) | -1 ≤ p 1 ∧ -p 0 - p 1 ≤ 2 ∧ p 0 - p 1 ≤ 2} := rfl

/-- Properties of `upperTruncate A` when `A` is symmetric across `x = 0`, contains
`canonicalHexagon`, lies in `starOverCanonicalHexagon`, and satisfies `0 ≤ cenY A`:
`upperTruncate A` is a symmetric convex body containing `canonicalHexagon`, contained in
`canonicalHexagon ∪ T_1 ∪ T_2 ∪ T_3`, with `a_1, a_2 ∈ frontier (upperTruncate A)` and
`cenY A ≤ cenY (upperTruncate A)`. -/
theorem upperTruncate_spec {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexBody A) (hHA : canonicalHexagon ⊆ A)
    (hAS : A ⊆ starOverCanonicalHexagon)
    (hfr0 : canonicalHexagonVertices 0 ∈ frontier A)
    (hfr1 : canonicalHexagonVertices 1 ∈ frontier A)
    (hsym : (fun p : EuclideanSpace ℝ (Fin 2) ↦ !₂[-p 0, p 1]) '' A = A)
    (hcen : 0 ≤ cenY A) :
    IsConvexBody (upperTruncate A) ∧
      canonicalHexagon ⊆ upperTruncate A ∧
      upperTruncate A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2 ∧
      canonicalHexagonVertices 0 ∈ frontier (upperTruncate A) ∧
      canonicalHexagonVertices 1 ∈ frontier (upperTruncate A) ∧
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ !₂[-p 0, p 1]) '' upperTruncate A = upperTruncate A ∧
      cenY A ≤ cenY (upperTruncate A) := by
  let H_half : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p : EuclideanSpace ℝ (Fin 2) | -1 ≤ p 1 ∧ -p 0 - p 1 ≤ 2 ∧ p 0 - p 1 ≤ 2}
  have hH_conv : Convex ℝ H_half := by
    intro x hx y hy a b ha hb hab
    simp only [H_half, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩
  have hH_closed : IsClosed H_half := by
    have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    exact (isClosed_le continuous_const hc1).inter
      ((isClosed_le ((hc0.neg).sub hc1) continuous_const).inter
        (isClosed_le (hc0.sub hc1) continuous_const))
  have hsub_hex : canonicalHexagon ⊆ upperTruncate A := by
    intro p hp
    refine ⟨hHA hp, ?_⟩
    have hb := (mem_canonicalHexagon_iff p).mp hp
    have hb1 := abs_le.mp hb.1
    have hb21 := abs_le.mp hb.2.1
    have hb22 := abs_le.mp hb.2.2
    exact ⟨hb1.1, by linarith [hb21.1], hb22.2⟩
  have hbody_up : IsConvexBody (upperTruncate A) := by
    refine ⟨hA.convex.inter hH_conv, hA.isCompact.inter_right hH_closed, ?_⟩
    exact isConvexBody_canonicalHexagon.1.nonempty_interior.mono (interior_mono hsub_hex)
  have hsub_star :
      upperTruncate A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2 := by
    intro p ⟨hpA, hpH⟩
    rcases hAS hpA with hpHex | hpU
    · exact Or.inl (Or.inl (Or.inl hpHex))
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
      rcases mem_starTriangle_coord_bounds hpi with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩ | ⟨rfl, h5⟩
      · exact Or.inl (Or.inl (Or.inr hpi))
      · exact Or.inl (Or.inr hpi)
      · exact Or.inr hpi
      · have h_hex : p ∈ canonicalHexagon := by
          rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
          refine ⟨⟨hpH.1, by linarith [h3.2.2, hpH.2.2]⟩,
            ⟨by linarith [hpH.2.1], by linarith [h3.1]⟩, ⟨by linarith [h3.2.2], hpH.2.2⟩⟩
        exact Or.inl (Or.inl (Or.inl h_hex))
      · have h_hex : p ∈ canonicalHexagon := by
          rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
          refine ⟨⟨hpH.1, by linarith [h4.1]⟩,
            ⟨by linarith [h4.2.1], by linarith [h4.1, h4.2.2]⟩,
            ⟨by linarith [h4.1, h4.2.1], hpH.2.2⟩⟩
        exact Or.inl (Or.inl (Or.inl h_hex))
      · have h_hex : p ∈ canonicalHexagon := by
          rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
          refine ⟨⟨hpH.1, by linarith [h5.2.2, hpH.2.1]⟩,
            ⟨by linarith [hpH.2.1], h5.2.2⟩, ⟨by linarith [h5.1], hpH.2.2⟩⟩
        exact Or.inl (Or.inl (Or.inl h_hex))
  have hfr_up0 : canonicalHexagonVertices 0 ∈ frontier (upperTruncate A) := by
    refine ⟨subset_closure (hsub_hex (subset_convexHull ℝ _ ⟨0, rfl⟩)), ?_⟩
    exact fun hint ↦ hfr0.2 (interior_mono Set.inter_subset_left hint)
  have hfr_up1 : canonicalHexagonVertices 1 ∈ frontier (upperTruncate A) := by
    refine ⟨subset_closure (hsub_hex (subset_convexHull ℝ _ ⟨1, rfl⟩)), ?_⟩
    exact fun hint ↦ hfr1.2 (interior_mono Set.inter_subset_left hint)
  have hsym_up :
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ !₂[-p 0, p 1]) '' upperTruncate A = upperTruncate A := by
    ext p
    simp only [mem_image, upperTruncate, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hqA, hqH⟩, rfl⟩
      refine ⟨hsym ▸ ⟨q, hqA, rfl⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hqH.1, by linarith [hqH.2.2], by linarith [hqH.2.1]⟩
    · rintro ⟨hpA, hpH⟩
      let q : EuclideanSpace ℝ (Fin 2) := !₂[-p 0, p 1]
      have hqA : q ∈ A := hsym ▸ ⟨p, hpA, rfl⟩
      refine ⟨q, ⟨hqA, ?_⟩, ?_⟩
      · simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨hpH.1, by linarith [hpH.2.2], by linarith [hpH.2.1]⟩
      · ext i; fin_cases i <;> simp [q]
  have hcen_le : cenY A ≤ cenY (upperTruncate A) := by
    let V : Set (EuclideanSpace ℝ (Fin 2)) := A \ upperTruncate A
    have hV_nonpos : ∀ p ∈ V, p 1 ≤ 0 := by
      intro p ⟨hpA, hp_not⟩
      rcases hAS hpA with hpHex | hpU
      · exact absurd (hsub_hex hpHex) hp_not
      · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
        rcases mem_starTriangle_coord_bounds hpi with
          ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩ | ⟨rfl, h5⟩
        · exfalso; apply hp_not; refine ⟨hpA, ?_⟩
          exact ⟨by linarith [h0.1, h0.2.2], by linarith [h0.1], h0.2.2⟩
        · exfalso; apply hp_not; refine ⟨hpA, ?_⟩
          exact ⟨by linarith [h1.1], by linarith [h1.1, h1.2.1], by linarith [h1.1, h1.2.2]⟩
        · exfalso; apply hp_not; refine ⟨hpA, ?_⟩
          exact ⟨by linarith [h2.1, h2.2.2], h2.2.2, by linarith [h2.1]⟩
        · linarith [h3.1, h3.2.2]
        · linarith [h4.1]
        · linarith [h5.1, h5.2.2]
    have hV_int : ∫ x in V, x 1 ≤ cenY A * volume.real V := by
      have hint_nonpos : ∫ x in V, x 1 ≤ 0 :=
        setIntegral_nonpos (hA.measurableSet.diff hbody_up.measurableSet) hV_nonpos
      have hmul_nonneg : 0 ≤ cenY A * volume.real V := mul_nonneg hcen ENNReal.toReal_nonneg
      linarith
    have hV_sub : V ⊆ A := Set.sdiff_subset
    have hV_meas : NullMeasurableSet V volume :=
      (hA.measurableSet.diff hbody_up.measurableSet).nullMeasurableSet
    have hsdiff_eq : A \ V = upperTruncate A := Set.sdiff_sdiff_cancel_left inter_subset_left
    have h_volA : 0 < volume.real A :=
      ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume hA.nonempty_interior).trans_le
          (measure_mono interior_subset)).ne'
        hA.isCompact.measure_lt_top.ne
    have h_vol_up : 0 < volume.real (upperTruncate A) :=
      ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume hbody_up.nonempty_interior).trans_le
          (measure_mono interior_subset)).ne'
        hbody_up.isCompact.measure_lt_top.ne
    have hA_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) A :=
      continuous_id.continuousOn.integrableOn_compact hA.isCompact
    have hG_ge : cenY A * volume.real A ≤ ∫ x in A, x 1 := by
      let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[0, 1]
      have hproj1_apply : ∀ x : EuclideanSpace ℝ (Fin 2), proj1 x = x 1 := fun x ↦ by
        simp [proj1, EuclideanSpace.inner_eq_star_dotProduct]
        rfl
      have hproj1 : proj1 (∫ x in A, x) = ∫ x in A, x 1 := by
        simpa [hproj1_apply] using (proj1.integral_comp_comm hA_int).symm
      have hcent_eq : volume.real A • centroid A = ∫ x in A, x := by
        rw [centroid_def, smul_inv_smul₀ h_volA.ne']
      have h1 := congr_arg proj1 hcent_eq
      rw [map_smul, smul_eq_mul, hproj1, hproj1_apply, mul_comm] at h1
      exact h1.symm.ge
    rw [← hsdiff_eq]
    have h_lin := le_centroid_sdiff_of_ge
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap (cenY A) hV_sub hV_meas
      hA.isCompact.measure_lt_top.ne hA_int (hsdiff_eq ▸ h_vol_up) hG_ge hV_int
    simpa [cenY_def] using h_lin
  exact ⟨hbody_up, hsub_hex, hsub_star, hfr_up0, hfr_up1, hsym_up, hcen_le⟩

end Papers.arxiv_2202_01815
