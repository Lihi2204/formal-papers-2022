module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Prasad, S. Verma, "Fractal
   Interpolation Function On Products of the Sierpi\'nski Gaskets", arXiv:2206.01920,
   https://arxiv.org/abs/2206.01920, DOI: https://doi.org/10.1016/j.chaos.2022.112988. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2206_01920.SierpinskiGasket
/-!
# Barycentric Geometry, Exact Diameters, and Cell Separation on the Sierpiński Gasket

This module formalizes the planar barycentric geometry of the Sierpiński gasket $SG(p)$:
barycentric coordinates `Papers.arxiv_2206_01920.baryCoord`, exact Euclidean distance formula
`Papers.arxiv_2206_01920.dist_sq_eq_baryCoord`, exact diameters
`Papers.arxiv_2206_01920.diam_sierpinskiGasket_eq` and
`Papers.arxiv_2206_01920.diam_gasketCell_eq`, unit-diameter bound on `stdEquilateral (1 / 2)`,
binary integer word coordinates `Papers.arxiv_2206_01920.wordBaryBase`, exact characterization of
equal-length cell overlaps `Papers.arxiv_2206_01920.mem_gasketCell_inter_exists_vertices`,
uniform separation lower bound `Papers.arxiv_2206_01920.dist_ge_of_gasketCell_disjoint`, and the
uniform neighbor count bound `Papers.arxiv_2206_01920.ncard_close_gasketCells_le`.

## Source correspondence

Formalizes the geometric separation and diameter bounds supporting `arXiv:2206.01920`
(`main.tex`, Section `sec:sm`, line 210).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section BarycentricGeometry

open Set
open scoped RealInnerProductSpace

/-- Planar barycentric coordinates relative to vertices $p : \mathrm{Fin}\,3 \to \mathrm{Plane}$
and side length $\ell$. -/
noncomputable def baryCoord (p : Fin 3 → Plane) (ℓ : ℝ) (t : Plane) : Fin 3 → ℝ :=
  ![1 - ((2 * @inner ℝ Plane _ (t - p 0) (p 1 - p 0) -
        @inner ℝ Plane _ (t - p 0) (p 2 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2) +
      (2 * @inner ℝ Plane _ (t - p 0) (p 2 - p 0) -
        @inner ℝ Plane _ (t - p 0) (p 1 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2)),
    (2 * @inner ℝ Plane _ (t - p 0) (p 1 - p 0) -
      @inner ℝ Plane _ (t - p 0) (p 2 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2),
    (2 * @inner ℝ Plane _ (t - p 0) (p 2 - p 0) -
      @inner ℝ Plane _ (t - p 0) (p 1 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2)]
lemma baryCoord_def (p : Fin 3 → Plane) (ℓ : ℝ) (t : Plane) :
    baryCoord p ℓ t =
      ![1 - ((2 * @inner ℝ Plane _ (t - p 0) (p 1 - p 0) -
            @inner ℝ Plane _ (t - p 0) (p 2 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2) +
          (2 * @inner ℝ Plane _ (t - p 0) (p 2 - p 0) -
            @inner ℝ Plane _ (t - p 0) (p 1 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2)),
        (2 * @inner ℝ Plane _ (t - p 0) (p 1 - p 0) -
          @inner ℝ Plane _ (t - p 0) (p 2 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2),
        (2 * @inner ℝ Plane _ (t - p 0) (p 2 - p 0) -
          @inner ℝ Plane _ (t - p 0) (p 1 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2)] := rfl
@[simp, grind =] lemma baryCoord_zero (p : Fin 3 → Plane) (ℓ : ℝ) (t : Plane) :
    baryCoord p ℓ t 0 =
      1 - ((2 * @inner ℝ Plane _ (t - p 0) (p 1 - p 0) -
          @inner ℝ Plane _ (t - p 0) (p 2 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2) +
        (2 * @inner ℝ Plane _ (t - p 0) (p 2 - p 0) -
          @inner ℝ Plane _ (t - p 0) (p 1 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2)) := rfl
@[simp, grind =] lemma baryCoord_one (p : Fin 3 → Plane) (ℓ : ℝ) (t : Plane) :
    baryCoord p ℓ t 1 =
      (2 * @inner ℝ Plane _ (t - p 0) (p 1 - p 0) -
        @inner ℝ Plane _ (t - p 0) (p 2 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2) := rfl
@[simp, grind =] lemma baryCoord_two (p : Fin 3 → Plane) (ℓ : ℝ) (t : Plane) :
    baryCoord p ℓ t 2 =
      (2 * @inner ℝ Plane _ (t - p 0) (p 2 - p 0) -
        @inner ℝ Plane _ (t - p 0) (p 1 - p 0)) / ((3 / 2 : ℝ) * ℓ ^ 2) := rfl

/-- Continuity of `Papers.arxiv_2206_01920.baryCoord p ℓ`. -/
@[continuity, fun_prop]
theorem continuous_baryCoord (p : Fin 3 → Plane) (ℓ : ℝ) : Continuous (baryCoord p ℓ) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun t ↦ baryCoord p ℓ t 0; simp only [baryCoord_zero]; fun_prop
  · change Continuous fun t ↦ baryCoord p ℓ t 1; simp only [baryCoord_one]; fun_prop
  · change Continuous fun t ↦ baryCoord p ℓ t 2; simp only [baryCoord_two]; fun_prop

/-- Barycentric coordinates always sum to $1$. -/
theorem sum_baryCoord (p : Fin 3 → Plane) (ℓ : ℝ) (t : Plane) :
    ∑ i : Fin 3, baryCoord p ℓ t i = 1 := by
  rw [Fin.sum_univ_three, baryCoord_zero, baryCoord_one, baryCoord_two]; ring

private lemma inner_side_self {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    {i : Fin 3} (hi : i ≠ 0) : ⟪p i - p 0, p i - p 0⟫ = ℓ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hp.dist_eq hi]

private lemma inner_side_one_two {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ) :
    ⟪p 1 - p 0, p 2 - p 0⟫ = ℓ ^ 2 / 2 := by
  have h12 : ‖(p 1 - p 0) - (p 2 - p 0)‖ ^ 2 = ℓ ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hp.dist_eq (by decide)]
  rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm,
    hp.dist_eq (by decide), hp.dist_eq (by decide)] at h12
  linarith

/-- Barycentric coordinates of vertex $p_i$ are the indicator $\mathbf{1}_{j = i}$. -/
theorem baryCoord_vertex {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    (i j : Fin 3) : baryCoord p ℓ (p i) j = if j = i then 1 else 0 := by
  have hℓ0 : ℓ ≠ 0 := hp.pos.ne'
  have h11 := inner_side_self hp (i := 1) (by decide)
  have h22 := inner_side_self hp (i := 2) (by decide)
  have h12 := inner_side_one_two hp
  have h21 : ⟪p 2 - p 0, p 1 - p 0⟫ = ℓ ^ 2 / 2 := by rw [real_inner_comm, h12]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [baryCoord_zero, baryCoord_one, baryCoord_two, sub_self, inner_zero_left,
      h11, h22, h12, h21] <;>
    field_simp [hℓ0] <;> norm_num

/-- Affine action of `Papers.arxiv_2206_01920.gasketMap p j` on barycentric coordinates. -/
theorem baryCoord_gasketMap {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    (j : Fin 3) (t : Plane) (i : Fin 3) :
    baryCoord p ℓ (gasketMap p j t) i =
      (1 / 2 : ℝ) * baryCoord p ℓ t i + if i = j then 1 / 2 else 0 := by
  have hsub : gasketMap p j t - p 0 = (1 / 2 : ℝ) • (t - p 0) + (1 / 2 : ℝ) • (p j - p 0) := by
    ext k; simp [gasketMap_apply]; ring
  have hin1 : ⟪gasketMap p j t - p 0, p 1 - p 0⟫ =
      (1 / 2 : ℝ) * ⟪t - p 0, p 1 - p 0⟫ + (1 / 2 : ℝ) * ⟪p j - p 0, p 1 - p 0⟫ := by
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hin2 : ⟪gasketMap p j t - p 0, p 2 - p 0⟫ =
      (1 / 2 : ℝ) * ⟪t - p 0, p 2 - p 0⟫ + (1 / 2 : ℝ) * ⟪p j - p 0, p 2 - p 0⟫ := by
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have h0 := baryCoord_vertex hp j 0
    simp only [baryCoord_zero] at h0 ⊢
    rw [hin1, hin2]
    calc 1 - ((2 * (1 / 2 * ⟪t - p 0, p 1 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 1 - p 0⟫) -
            (1 / 2 * ⟪t - p 0, p 2 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 2 - p 0⟫)) / (3 / 2 * ℓ ^ 2) +
          (2 * (1 / 2 * ⟪t - p 0, p 2 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 2 - p 0⟫) -
            (1 / 2 * ⟪t - p 0, p 1 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 1 - p 0⟫)) / (3 / 2 * ℓ ^ 2))
        = (1 / 2 : ℝ) * (1 - ((2 * ⟪t - p 0, p 1 - p 0⟫ - ⟪t - p 0, p 2 - p 0⟫) / (3 / 2 * ℓ ^ 2) +
            (2 * ⟪t - p 0, p 2 - p 0⟫ - ⟪t - p 0, p 1 - p 0⟫) / (3 / 2 * ℓ ^ 2))) +
          (1 / 2 : ℝ) * (1 - ((2 * ⟪p j - p 0, p 1 - p 0⟫ - ⟪p j - p 0, p 2 - p 0⟫) /
            (3 / 2 * ℓ ^ 2) + (2 * ⟪p j - p 0, p 2 - p 0⟫ - ⟪p j - p 0, p 1 - p 0⟫) /
            (3 / 2 * ℓ ^ 2))) := by ring
      _ = (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * (if (0 : Fin 3) = j then 1 else 0) := by rw [h0]
      _ = _ := by split_ifs <;> ring
  · have h1 := baryCoord_vertex hp j 1
    simp only [baryCoord_one] at h1 ⊢
    rw [hin1, hin2]
    calc (2 * (1 / 2 * ⟪t - p 0, p 1 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 1 - p 0⟫) -
          (1 / 2 * ⟪t - p 0, p 2 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 2 - p 0⟫)) / (3 / 2 * ℓ ^ 2)
        = (1 / 2 : ℝ) * ((2 * ⟪t - p 0, p 1 - p 0⟫ - ⟪t - p 0, p 2 - p 0⟫) / (3 / 2 * ℓ ^ 2)) +
          (1 / 2 : ℝ) * ((2 * ⟪p j - p 0, p 1 - p 0⟫ - ⟪p j - p 0, p 2 - p 0⟫) /
            (3 / 2 * ℓ ^ 2)) := by ring
      _ = (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * (if (1 : Fin 3) = j then 1 else 0) := by rw [h1]
      _ = _ := by split_ifs <;> ring
  · have h2 := baryCoord_vertex hp j 2
    simp only [baryCoord_two] at h2 ⊢
    rw [hin1, hin2]
    calc (2 * (1 / 2 * ⟪t - p 0, p 2 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 2 - p 0⟫) -
          (1 / 2 * ⟪t - p 0, p 1 - p 0⟫ + 1 / 2 * ⟪p j - p 0, p 1 - p 0⟫)) / (3 / 2 * ℓ ^ 2)
        = (1 / 2 : ℝ) * ((2 * ⟪t - p 0, p 2 - p 0⟫ - ⟪t - p 0, p 1 - p 0⟫) / (3 / 2 * ℓ ^ 2)) +
          (1 / 2 : ℝ) * ((2 * ⟪p j - p 0, p 2 - p 0⟫ - ⟪p j - p 0, p 1 - p 0⟫) /
            (3 / 2 * ℓ ^ 2)) := by ring
      _ = (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * (if (2 : Fin 3) = j then 1 else 0) := by rw [h2]
      _ = _ := by split_ifs <;> ring

private lemma plane_eq_bary_sum {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    (t : Plane) : t = ∑ i : Fin 3, baryCoord p ℓ t i • p i := by
  let u : Fin 2 → Plane := ![p 1 - p 0, p 2 - p 0]
  have h11 := inner_side_self hp (i := 1) (by decide)
  have h22 := inner_side_self hp (i := 2) (by decide)
  have h12 := inner_side_one_two hp
  have h21 : ⟪p 2 - p 0, p 1 - p 0⟫ = ℓ ^ 2 / 2 := by rw [real_inner_comm, h12]
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hd1 : ⟪g 0 • (p 1 - p 0) + g 1 • (p 2 - p 0), p 1 - p 0⟫ = 0 := by
      dsimp [u] at hg; rw [hg, inner_zero_left]
    have hd2 : ⟪g 0 • (p 1 - p 0) + g 1 • (p 2 - p 0), p 2 - p 0⟫ = 0 := by
      dsimp [u] at hg; rw [hg, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21] at hd1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h12, h22] at hd2
    have hℓ2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hp.pos.ne'
    have hg0 : g 0 = 0 :=
      (mul_eq_zero.mp (by linarith : (3 / 2 : ℝ) * ℓ ^ 2 * g 0 = 0)).resolve_left
        (mul_ne_zero (by norm_num) hℓ2)
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_mul, zero_add] at hd2
      exact (mul_eq_zero.mp hd2).resolve_right hℓ2
    intro i; fin_cases i <;> [exact hg0; exact hg1]
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
  let v : Plane := t - p 0 - (baryCoord p ℓ t 1 • (p 1 - p 0) + baryCoord p ℓ t 2 • (p 2 - p 0))
  have hℓ0 : ℓ ≠ 0 := hp.pos.ne'
  have hv1 : ⟪v, p 1 - p 0⟫ = 0 := by
    dsimp [v]; rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [h11, h21]; field_simp [hℓ0]; ring
  have hv2 : ⟪v, p 2 - p 0⟫ = 0 := by
    dsimp [v]; rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [h12, h22]; field_simp [hℓ0]; ring
  have hv_orth : ∀ w : Plane, ⟪v, w⟫ = 0 := fun w ↦ by
    have hw : w ∈ Submodule.span ℝ (Set.range u) := hspan ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; fin_cases i <;> [exact hv1; exact hv2]
    | zero => exact inner_zero_right v
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have hv0 : v = 0 := inner_self_eq_zero.mp (hv_orth v)
  have hre : t = p 0 + baryCoord p ℓ t 1 • (p 1 - p 0) + baryCoord p ℓ t 2 • (p 2 - p 0) :=
    (eq_add_of_sub_eq (sub_eq_zero.mp hv0)).trans (by abel)
  rw [Fin.sum_univ_three, baryCoord_zero]
  nth_rw 1 [hre]
  simp only [baryCoord_one, baryCoord_two]
  module

/-- Every point of $SG(p)$ is a convex barycentric combination of the vertices $p_0, p_1, p_2$
with weights in $[0, 1]$. -/
theorem sierpinskiGasket_subset_barySimplex {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) :
    ∀ t ∈ sierpinskiGasket p,
      (t = ∑ i : Fin 3, baryCoord p ℓ t i • p i) ∧
        (∀ i : Fin 3, 0 ≤ baryCoord p ℓ t i ∧ baryCoord p ℓ t i ≤ 1) := by
  let S : Set Plane := {t | ∀ i : Fin 3, 0 ≤ baryCoord p ℓ t i ∧ baryCoord p ℓ t i ≤ 1}
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ i : Fin 3, (fun t ↦ baryCoord p ℓ t i) ⁻¹' Icc 0 1 := by ext t; simp [S]
    rw [hEq]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage ((continuous_apply i).comp (continuous_baryCoord p ℓ))
  have hS_ne : S.Nonempty := ⟨p 0, fun i ↦ by rw [baryCoord_vertex hp 0 i]; split_ifs <;> norm_num⟩
  have hS_maps : ∀ j : Fin 3, MapsTo (gasketMap p j) S S := fun j t ht i ↦ by
    rw [baryCoord_gasketMap hp j t i]; obtain ⟨h0, h1⟩ := ht i
    split_ifs <;> constructor <;> linarith
  have hsub := Dynamics.attractor_subset_of_mapsTo (isHyperbolicIFS_gasketMap p)
    hS_closed hS_ne hS_maps
  exact fun t ht ↦ ⟨plane_eq_bary_sum hp t, hsub ht⟩

/-- Exact squared Euclidean distance formula on $SG(p)$ in terms of barycentric coordinate
differences. -/
theorem dist_sq_eq_baryCoord {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    {x y : Plane} (hx : x ∈ sierpinskiGasket p) (hy : y ∈ sierpinskiGasket p) :
    dist x y ^ 2 = (ℓ ^ 2 / 2) * ∑ i : Fin 3, (baryCoord p ℓ x i - baryCoord p ℓ y i) ^ 2 := by
  let d : Fin 3 → ℝ := fun i ↦ baryCoord p ℓ x i - baryCoord p ℓ y i
  have hd_sum : d 0 + d 1 + d 2 = 0 := by
    have h1 := sum_baryCoord p ℓ x; have h2 := sum_baryCoord p ℓ y
    rw [Fin.sum_univ_three] at h1 h2; dsimp [d]; linarith
  have hd0 : d 0 = -(d 1 + d 2) := by linarith
  have hxy : x - y = d 1 • (p 1 - p 0) + d 2 • (p 2 - p 0) := by
    have hx_sum := (sierpinskiGasket_subset_barySimplex hp x hx).1
    have hy_sum := (sierpinskiGasket_subset_barySimplex hp y hy).1
    rw [hx_sum, hy_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    calc (baryCoord p ℓ x 0 • p 0 + baryCoord p ℓ x 1 • p 1 + baryCoord p ℓ x 2 • p 2) -
          (baryCoord p ℓ y 0 • p 0 + baryCoord p ℓ y 1 • p 1 + baryCoord p ℓ y 2 • p 2)
        = d 0 • p 0 + d 1 • p 1 + d 2 • p 2 := by simp only [d, sub_smul]; abel
      _ = (-(d 1 + d 2)) • p 0 + d 1 • p 1 + d 2 • p 2 := by rw [hd0]
      _ = d 1 • (p 1 - p 0) + d 2 • (p 2 - p 0) := by
          simp only [smul_sub, neg_smul, add_smul]; abel
  rw [dist_eq_norm, hxy, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    ← dist_eq_norm, ← dist_eq_norm, hp.dist_eq (by decide), hp.dist_eq (by decide),
    inner_side_one_two hp, Fin.sum_univ_three]
  dsimp [d] at hd0 ⊢; rw [hd0]; ring

/-- Any two points in $SG(p)$ lie within distance $\ell$. -/
theorem dist_le_of_mem_sierpinskiGasket {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {x y : Plane} (hx : x ∈ sierpinskiGasket p)
    (hy : y ∈ sierpinskiGasket p) : dist x y ≤ ℓ := by
  have hx_b := (sierpinskiGasket_subset_barySimplex hp x hx).2
  have hy_b := (sierpinskiGasket_subset_barySimplex hp y hy).2
  have ha_sq : ∑ i : Fin 3, baryCoord p ℓ x i ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ by nlinarith [(hx_b i).1, (hx_b i).2]).trans_eq
      (sum_baryCoord p ℓ x)
  have hb_sq : ∑ i : Fin 3, baryCoord p ℓ y i ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ by nlinarith [(hy_b i).1, (hy_b i).2]).trans_eq
      (sum_baryCoord p ℓ y)
  have hab : 0 ≤ ∑ i : Fin 3, baryCoord p ℓ x i * baryCoord p ℓ y i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx_b i).1 (hy_b i).1
  have hexp : ∑ i : Fin 3, (baryCoord p ℓ x i - baryCoord p ℓ y i) ^ 2 =
      ∑ i : Fin 3, baryCoord p ℓ x i ^ 2 + ∑ i : Fin 3, baryCoord p ℓ y i ^ 2 -
        2 * ∑ i : Fin 3, baryCoord p ℓ x i * baryCoord p ℓ y i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hsum_le : ∑ i : Fin 3, (baryCoord p ℓ x i - baryCoord p ℓ y i) ^ 2 ≤ 2 := by linarith
  have hdist_sq : dist x y ^ 2 ≤ ℓ ^ 2 := by
    rw [dist_sq_eq_baryCoord hp hx hy]; nlinarith [sq_nonneg ℓ]
  exact (sq_le_sq₀ dist_nonneg hp.pos.le).mp hdist_sq

/-- Exact diameter of the Sierpiński gasket: $\mathrm{diam}(SG(p)) = \ell$. -/
theorem diam_sierpinskiGasket_eq {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ) :
    Metric.diam (sierpinskiGasket p) = ℓ := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le hp.pos.le fun x hx y hy ↦
      dist_le_of_mem_sierpinskiGasket hp hx hy) ?_
  calc ℓ = dist (p 0) (p 1) := (hp.dist_eq (by decide)).symm
    _ ≤ Metric.diam (sierpinskiGasket p) :=
      Metric.dist_le_diam_of_mem (isCompact_sierpinskiGasket p).isBounded
        (vertex_mem_sierpinskiGasket p 0) (vertex_mem_sierpinskiGasket p 1)

/-- Exact diameter of a symbolic cell: $\mathrm{diam}(L_{\boldsymbol{\omega}}(SG(p))) =
2^{-|\boldsymbol{\omega}|} \ell$. -/
theorem diam_gasketCell_eq {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    (ω : Dynamics.Word (Fin 3)) :
    Metric.diam (gasketCell p ω) = (1 / 2 : ℝ) ^ ω.length * ℓ := by
  have hℓ := hp.pos
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rcases mem_gasketCell_iff.mp hx with ⟨x', hx', rfl⟩
    rcases mem_gasketCell_iff.mp hy with ⟨y', hy', rfl⟩
    rw [dist_wordGasketMap]
    exact mul_le_mul_of_nonneg_left (dist_le_of_mem_sierpinskiGasket hp hx' hy') (by positivity)
  · calc (1 / 2 : ℝ) ^ ω.length * ℓ
        = dist (wordGasketMap p ω (p 0)) (wordGasketMap p ω (p 1)) := by
          rw [dist_wordGasketMap, hp.dist_eq (by decide)]
      _ ≤ Metric.diam (gasketCell p ω) :=
        Metric.dist_le_diam_of_mem (isCompact_gasketCell p ω).isBounded
          ⟨p 0, vertex_mem_sierpinskiGasket p 0, rfl⟩
          ⟨p 1, vertex_mem_sierpinskiGasket p 1, rfl⟩

/-- On the product of two standard Sierpiński gaskets of side length $1/2$, every pair of points
has Euclidean distance at most $1$. -/
theorem dist_le_one_sierpinskiProd_stdEquilateral_half {u v : PlaneProd}
    (hu : u ∈ sierpinskiProd (stdEquilateral (1 / 2)) (stdEquilateral (1 / 2)))
    (hv : v ∈ sierpinskiProd (stdEquilateral (1 / 2)) (stdEquilateral (1 / 2))) :
    dist u v ≤ 1 := by
  have htri := isEquilateralTriangle_stdEquilateral (ℓ := 1 / 2) (by norm_num)
  have h1 := dist_le_of_mem_sierpinskiGasket htri hu.1 hv.1
  have h2 := dist_le_of_mem_sierpinskiGasket htri hu.2 hv.2
  have hsq : dist u v ^ 2 ≤ 1 ^ 2 := by
    rw [dist_planeProd_sq]
    nlinarith [pow_le_pow_left₀ dist_nonneg h1 2, pow_le_pow_left₀ dist_nonneg h2 2]
  exact (sq_le_sq₀ dist_nonneg zero_le_one).mp hsq

/-- Lower bound on Euclidean distance in terms of any single barycentric coordinate difference:
$\frac{\sqrt{3}}{2} \ell |b_i(x) - b_i(y)| \le \mathrm{dist}(x, y)$. -/
theorem baryCoord_sub_le_dist {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    {x y : Plane} (hx : x ∈ sierpinskiGasket p) (hy : y ∈ sierpinskiGasket p) (i : Fin 3) :
    (Real.sqrt 3 / 2) * ℓ * |baryCoord p ℓ x i - baryCoord p ℓ y i| ≤ dist x y := by
  have hℓ := hp.pos
  let d : Fin 3 → ℝ := fun k ↦ baryCoord p ℓ x k - baryCoord p ℓ y k
  have hd_sum : d 0 + d 1 + d 2 = 0 := by
    have h1 := sum_baryCoord p ℓ x; have h2 := sum_baryCoord p ℓ y
    rw [Fin.sum_univ_three] at h1 h2; dsimp [d]; linarith
  have hsum_sq : (3 / 2 : ℝ) * d i ^ 2 ≤ ∑ k : Fin 3, d k ^ 2 := by
    rw [Fin.sum_univ_three]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have h0 : (d 1 + d 2) ^ 2 = d 0 ^ 2 := by rw [show d 1 + d 2 = -d 0 by linarith, neg_sq]
      linarith [sq_nonneg (d 1 - d 2),
        show (d 1 - d 2) ^ 2 = 2 * (d 1 ^ 2 + d 2 ^ 2) - (d 1 + d 2) ^ 2 by ring]
    · have h1 : (d 0 + d 2) ^ 2 = d 1 ^ 2 := by rw [show d 0 + d 2 = -d 1 by linarith, neg_sq]
      linarith [sq_nonneg (d 0 - d 2),
        show (d 0 - d 2) ^ 2 = 2 * (d 0 ^ 2 + d 2 ^ 2) - (d 0 + d 2) ^ 2 by ring]
    · have h2 : (d 0 + d 1) ^ 2 = d 2 ^ 2 := by rw [show d 0 + d 1 = -d 2 by linarith, neg_sq]
      linarith [sq_nonneg (d 0 - d 1),
        show (d 0 - d 1) ^ 2 = 2 * (d 0 ^ 2 + d 1 ^ 2) - (d 0 + d 1) ^ 2 by ring]
  have hsq : ((Real.sqrt 3 / 2) * ℓ * |d i|) ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq_eq_baryCoord hp hx hy]
    have hconst : ((Real.sqrt 3 / 2) * ℓ * |d i|) ^ 2 = (ℓ ^ 2 / 2) * ((3 / 2 : ℝ) * d i ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hconst]
    exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq

/-- A point of $SG(p)$ equals vertex $p_i$ if and only if its $i$-th barycentric coordinate is
$1$. -/
theorem mem_sierpinskiGasket_eq_vertex_iff {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {x : Plane} (hx : x ∈ sierpinskiGasket p) (i : Fin 3) :
    x = p i ↔ baryCoord p ℓ x i = 1 := by
  constructor
  · rintro rfl; simp [baryCoord_vertex hp i i]
  · intro hbi
    have hxb := (sierpinskiGasket_subset_barySimplex hp x hx).2
    have hsum : ∑ k : Fin 3, baryCoord p ℓ x k = 1 := sum_baryCoord p ℓ x
    rw [Fin.sum_univ_three] at hsum
    have hzero : ∀ k : Fin 3, k ≠ i → baryCoord p ℓ x k = 0 := fun k hki ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact (hki rfl).elim
      · linarith [(hxb 1).1, (hxb 2).1]
      · linarith [(hxb 1).1, (hxb 2).1]
      · linarith [(hxb 0).1, (hxb 2).1]
      · exact (hki rfl).elim
      · linarith [(hxb 0).1, (hxb 2).1]
      · linarith [(hxb 0).1, (hxb 1).1]
      · linarith [(hxb 0).1, (hxb 1).1]
      · exact (hki rfl).elim
    have hdist0 : dist x (p i) ^ 2 = 0 := by
      rw [dist_sq_eq_baryCoord hp hx (vertex_mem_sierpinskiGasket p i)]
      have hdiff : ∀ k : Fin 3, baryCoord p ℓ x k - baryCoord p ℓ (p i) k = 0 := fun k ↦ by
        rw [baryCoord_vertex hp i k]; split_ifs with hki
        · rw [hki, hbi, sub_self]
        · rw [hzero k hki, sub_self]
      simp [hdiff]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hdist0)

/-- Binary integer numerator of the $i$-th barycentric coordinate of $L_{\boldsymbol{\omega}}$. -/
def wordBaryBase : Dynamics.Word (Fin 3) → Fin 3 → ℕ
  | [], _ => 0
  | j :: u, i => wordBaryBase u i + if i = j then 2 ^ u.length else 0
lemma wordBaryBase_def (ω : Dynamics.Word (Fin 3)) :
    wordBaryBase ω = match ω with
      | [] => fun _ ↦ 0
      | j :: u => fun i ↦ wordBaryBase u i + if i = j then 2 ^ u.length else 0 := by
  cases ω <;> rfl
@[simp, grind =] lemma wordBaryBase_nil (i : Fin 3) : wordBaryBase [] i = 0 := rfl
@[simp, grind =] lemma wordBaryBase_cons (j : Fin 3) (u : Dynamics.Word (Fin 3)) (i : Fin 3) :
    wordBaryBase (j :: u) i = wordBaryBase u i + if i = j then 2 ^ u.length else 0 := rfl

/-- Sum of `Papers.arxiv_2206_01920.wordBaryBase ω` across $i \in \mathrm{Fin}\,3$ is
$2^{|\boldsymbol{\omega}|} - 1$. -/
theorem sum_wordBaryBase (ω : Dynamics.Word (Fin 3)) :
    ∑ i : Fin 3, wordBaryBase ω i = 2 ^ ω.length - 1 := by
  induction ω with
  | nil => simp
  | cons j u ih =>
    simp only [wordBaryBase_cons, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ih, List.length_cons, pow_succ']
    have hpow : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
    omega

private lemma wordBaryBase_lt_pow (ω : Dynamics.Word (Fin 3)) (i : Fin 3) :
    wordBaryBase ω i < 2 ^ ω.length := by
  have hle : wordBaryBase ω i ≤ ∑ k : Fin 3, wordBaryBase ω k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [sum_wordBaryBase] at hle
  have hpow : 1 ≤ 2 ^ ω.length := Nat.one_le_two_pow
  omega

private lemma wordBaryBase_eq_pow_sub_one_iff (ω : Dynamics.Word (Fin 3)) (j : Fin 3) :
    wordBaryBase ω j = 2 ^ ω.length - 1 ↔ ω = List.replicate ω.length j := by
  induction ω with
  | nil => simp
  | cons a u ih =>
    have hu : wordBaryBase u j ≤ 2 ^ u.length - 1 :=
      Nat.le_sub_one_of_lt (wordBaryBase_lt_pow u j)
    have hpow : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
    simp only [wordBaryBase_cons, List.length_cons, pow_succ', List.replicate_succ, List.cons.injEq]
    by_cases hja : j = a
    · subst hja
      simp only [↓reduceIte, true_and, ← ih]
      omega
    · simp only [hja, ↓reduceIte, add_zero, Ne.symm hja, false_and, iff_false]
      omega

/-- Exact barycentric coordinate formula under word iteration:
$b_i(L_{\boldsymbol{\omega}}(t)) = 2^{-|\boldsymbol{\omega}|}(m_{\boldsymbol{\omega}, i} +
b_i(t))$. -/
theorem baryCoord_wordGasketMap {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    (ω : Dynamics.Word (Fin 3)) (t : Plane) (i : Fin 3) :
    baryCoord p ℓ (wordGasketMap p ω t) i =
      (1 / 2 : ℝ) ^ ω.length * ((wordBaryBase ω i : ℝ) + baryCoord p ℓ t i) := by
  induction ω with
  | nil => simp
  | cons j u ih =>
    rw [wordGasketMap_cons, Function.comp_apply, baryCoord_gasketMap hp, ih,
      wordBaryBase_cons, List.length_cons, pow_succ']
    push_cast
    split_ifs with hij
    · have hhalf : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ u.length * (2 : ℝ) ^ u.length) = 1 / 2 := by
        rw [← mul_pow]; norm_num
      linarith [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ u.length *
          ((wordBaryBase u i : ℝ) + (2 : ℝ) ^ u.length + baryCoord p ℓ t i)) =
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ u.length * ((wordBaryBase u i : ℝ) + baryCoord p ℓ t i)) +
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ u.length * (2 : ℝ) ^ u.length) by ring]
    · ring

/-- Vertex equality characterization $L_{\boldsymbol{\omega}}(p_i) = p_j \iff i = j \land
\boldsymbol{\omega} = j^{|\boldsymbol{\omega}|}$. -/
theorem wordGasketMap_vertex_eq_vertex_iff {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) (ω : Dynamics.Word (Fin 3)) (i j : Fin 3) :
    wordGasketMap p ω (p i) = p j ↔ i = j ∧ ω = List.replicate ω.length j := by
  have hmem : wordGasketMap p ω (p i) ∈ sierpinskiGasket p :=
    wordGasketMap_mem_sierpinskiGasket p ω (vertex_mem_sierpinskiGasket p i)
  rw [mem_sierpinskiGasket_eq_vertex_iff hp hmem j, baryCoord_wordGasketMap hp ω (p i) j,
    baryCoord_vertex hp i j]
  have hmul : (1 / 2 : ℝ) ^ ω.length * (2 : ℝ) ^ ω.length = 1 := by rw [← mul_pow]; norm_num
  have hiff_nat :
      (1 / 2 : ℝ) ^ ω.length * ((wordBaryBase ω j : ℝ) + (if j = i then 1 else 0)) = 1 ↔
        wordBaryBase ω j + (if j = i then 1 else 0) = 2 ^ ω.length := by
    constructor
    · intro h
      have h2 : (wordBaryBase ω j : ℝ) + (if j = i then 1 else 0) = (2 : ℝ) ^ ω.length := by
        calc (wordBaryBase ω j : ℝ) + (if j = i then 1 else 0)
            = ((1 / 2 : ℝ) ^ ω.length * (2 : ℝ) ^ ω.length) *
                ((wordBaryBase ω j : ℝ) + (if j = i then 1 else 0)) := by rw [hmul, one_mul]
          _ = (2 : ℝ) ^ ω.length * ((1 / 2 : ℝ) ^ ω.length *
                ((wordBaryBase ω j : ℝ) + (if j = i then 1 else 0))) := by ring
          _ = (2 : ℝ) ^ ω.length := by rw [h, mul_one]
      exact_mod_cast h2
    · intro h
      have h2 : (wordBaryBase ω j : ℝ) + (if j = i then 1 else 0) = (2 : ℝ) ^ ω.length := by
        exact_mod_cast h
      rw [h2, hmul]
  rw [hiff_nat, ← wordBaryBase_eq_pow_sub_one_iff ω j]
  have hlt := wordBaryBase_lt_pow ω j
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, true_and]; omega
  · simp only [Ne.symm hij, ↓reduceIte, add_zero, hij, false_and, iff_false]; omega

/-- Equal-length words are uniquely determined by their `Papers.arxiv_2206_01920.wordBaryBase`
vectors. -/
theorem wordBaryBase_injective_of_length_eq {u v : Dynamics.Word (Fin 3)}
    (hlen : u.length = v.length) (h : wordBaryBase u = wordBaryBase v) : u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := Nat.succ.inj hlen
      have ha : a = b := by
        by_contra hab
        have h1 : 2 ^ v.length ≤ wordBaryBase (a :: u) a := by rw [← hlen']; simp
        have h2 : wordBaryBase (b :: v) a = wordBaryBase v a := by simp [hab]
        have h3 : wordBaryBase v a < 2 ^ v.length := wordBaryBase_lt_pow v a
        have heq := congr_fun h a
        omega
      subst ha
      have htail : wordBaryBase u = wordBaryBase v := by
        funext i
        have hi := congr_fun h i
        simp only [wordBaryBase_cons, hlen'] at hi
        omega
      rw [ih hlen' htail]

private lemma wordBaryBase_sub_sum_eq_zero {u v : Dynamics.Word (Fin 3)}
    (hlen : u.length = v.length) :
    ((wordBaryBase v 0 : ℤ) - wordBaryBase u 0) +
      ((wordBaryBase v 1 : ℤ) - wordBaryBase u 1) +
      ((wordBaryBase v 2 : ℤ) - wordBaryBase u 2) = 0 := by
  have hsu := sum_wordBaryBase u; have hsv := sum_wordBaryBase v
  rw [Fin.sum_univ_three] at hsu hsv
  have hsuZ : (wordBaryBase u 0 : ℤ) + wordBaryBase u 1 + wordBaryBase u 2 =
      (2 ^ u.length - 1 : ℕ) := by exact_mod_cast hsu
  have hsvZ : (wordBaryBase v 0 : ℤ) + wordBaryBase v 1 + wordBaryBase v 2 =
      (2 ^ v.length - 1 : ℕ) := by exact_mod_cast hsv
  rw [hlen] at hsuZ; linarith

private lemma exists_pos_neg_of_fin3_sum_zero {Δ : Fin 3 → ℤ}
    (hbd : ∀ m : Fin 3, -1 ≤ Δ m ∧ Δ m ≤ 1) (hsum : Δ 0 + Δ 1 + Δ 2 = 0)
    (hne : ∃ m : Fin 3, Δ m ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ Δ i = -1 ∧ Δ j = 1 ∧
      ∀ m : Fin 3, Δ m = (if m = j then 1 else 0) - (if m = i then 1 else 0) := by
  have h0 := hbd 0; have h1 := hbd 1; have h2 := hbd 2
  rcases hne with ⟨m₀, hm₀⟩
  have hm0_ne : Δ 0 = -1 ∨ Δ 0 = 0 ∨ Δ 0 = 1 := by omega
  rcases hm0_ne with h0m | h0z | h0p
  · have h12 : Δ 1 = 1 ∨ Δ 2 = 1 := by omega
    rcases h12 with h1p | h2p
    · exact ⟨0, 1, by decide, h0m, h1p, fun m ↦ by fin_cases m <;> dsimp <;> omega⟩
    · exact ⟨0, 2, by decide, h0m, h2p, fun m ↦ by fin_cases m <;> dsimp <;> omega⟩
  · have h1_ne : Δ 1 = -1 ∨ Δ 1 = 1 := by fin_cases m₀ <;> dsimp at hm₀ <;> omega
    rcases h1_ne with h1m | h1p
    · exact ⟨1, 2, by decide, h1m, by omega, fun m ↦ by fin_cases m <;> dsimp <;> omega⟩
    · exact ⟨2, 1, by decide, by omega, h1p, fun m ↦ by fin_cases m <;> dsimp <;> omega⟩
  · have h12 : Δ 1 = -1 ∨ Δ 2 = -1 := by omega
    rcases h12 with h1m | h2m
    · exact ⟨1, 0, by decide, h1m, h0p, fun m ↦ by fin_cases m <;> dsimp <;> omega⟩
    · exact ⟨2, 0, by decide, h2m, h0p, fun m ↦ by fin_cases m <;> dsimp <;> omega⟩

/-- Exact characterization of equal-length cell overlaps: any point in the intersection of two
distinct equal-length cells $L_{\mathbf{u}}(SG(p)) \cap L_{\mathbf{v}}(SG(p))$ is of the form
$L_{\mathbf{u}}(p_j) = L_{\mathbf{v}}(p_i)$ with $i \ne j$. -/
theorem mem_gasketCell_inter_exists_vertices {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {u v : Dynamics.Word (Fin 3)} (hlen : u.length = v.length)
    (hne : u ≠ v) {x : Plane} (hxu : x ∈ gasketCell p u) (hxv : x ∈ gasketCell p v) :
    ∃ i j : Fin 3, i ≠ j ∧ x = wordGasketMap p u (p j) ∧ x = wordGasketMap p v (p i) := by
  rcases mem_gasketCell_iff.mp hxu with ⟨y, hy, rfl⟩
  rcases mem_gasketCell_iff.mp hxv with ⟨z, hz, hzx⟩
  have hdiff_real : ∀ m : Fin 3,
      baryCoord p ℓ y m - baryCoord p ℓ z m = (wordBaryBase v m : ℝ) - (wordBaryBase u m : ℝ) := by
    intro m
    have hb : baryCoord p ℓ (wordGasketMap p u y) m = baryCoord p ℓ (wordGasketMap p v z) m := by
      rw [hzx]
    rw [baryCoord_wordGasketMap hp u y m, baryCoord_wordGasketMap hp v z m, hlen] at hb
    have hpos : (1 / 2 : ℝ) ^ v.length ≠ 0 := by positivity
    linarith [mul_left_cancel₀ hpos hb]
  let Δ : Fin 3 → ℤ := fun m ↦ (wordBaryBase v m : ℤ) - (wordBaryBase u m : ℤ)
  have hΔ_bd : ∀ m : Fin 3, -1 ≤ Δ m ∧ Δ m ≤ 1 := fun m ↦ by
    have hyb := (sierpinskiGasket_subset_barySimplex hp y hy).2 m
    have hzb := (sierpinskiGasket_subset_barySimplex hp z hz).2 m
    have hr : -1 ≤ (Δ m : ℝ) ∧ (Δ m : ℝ) ≤ 1 := by
      have hc : (Δ m : ℝ) = (wordBaryBase v m : ℝ) - (wordBaryBase u m : ℝ) := by
        dsimp [Δ]; push_cast; rfl
      rw [hc, ← hdiff_real m]
      constructor <;> linarith [hyb.1, hyb.2, hzb.1, hzb.2]
    exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  have hΔ_ne : ∃ m : Fin 3, Δ m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (wordBaryBase_injective_of_length_eq hlen (funext fun m ↦ by
      have hm := hall m; dsimp [Δ] at hm; omega))
  obtain ⟨i, j, hij, hi, hj, _⟩ :=
    exists_pos_neg_of_fin3_sum_zero hΔ_bd (wordBaryBase_sub_sum_eq_zero hlen) hΔ_ne
  have hyj : baryCoord p ℓ y j = 1 := by
    have hc : (Δ j : ℝ) = (wordBaryBase v j : ℝ) - (wordBaryBase u j : ℝ) := by
      dsimp [Δ]; push_cast; rfl
    have hdj : baryCoord p ℓ y j - baryCoord p ℓ z j = 1 := by rw [hdiff_real j, ← hc, hj]; norm_num
    linarith [(sierpinskiGasket_subset_barySimplex hp y hy).2 j,
      (sierpinskiGasket_subset_barySimplex hp z hz).2 j]
  have hzi : baryCoord p ℓ z i = 1 := by
    have hc : (Δ i : ℝ) = (wordBaryBase v i : ℝ) - (wordBaryBase u i : ℝ) := by
      dsimp [Δ]; push_cast; rfl
    have hdi : baryCoord p ℓ y i - baryCoord p ℓ z i = -1 := by
      rw [hdiff_real i, ← hc, hi]; norm_num
    linarith [(sierpinskiGasket_subset_barySimplex hp y hy).2 i,
      (sierpinskiGasket_subset_barySimplex hp z hz).2 i]
  have hypj : y = p j := (mem_sierpinskiGasket_eq_vertex_iff hp hy j).mpr hyj
  have hzpi : z = p i := (mem_sierpinskiGasket_eq_vertex_iff hp hz i).mpr hzi
  exact ⟨i, j, hij, by rw [hypj], by rw [← hzx, hzpi]⟩

/-- Symmetry of level-$1$ corner midpoints: $L_i(p_j) = L_j(p_i)$. -/
theorem gasketMap_vertex_symm (p : Fin 3 → Plane) (i j : Fin 3) :
    gasketMap p i (p j) = gasketMap p j (p i) := by
  simp only [gasketMap_apply, add_comm]

/-- Level-$1$ singleton cell intersection: for $i \ne j$, $L_i(SG(p)) \cap L_j(SG(p)) =
\{L_i(p_j)\}$. -/
theorem gasketCell_singleton_inter_eq {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {i j : Fin 3} (hij : i ≠ j) :
    gasketCell p [i] ∩ gasketCell p [j] = {gasketMap p i (p j)} := by
  ext x
  constructor
  · rintro ⟨hxi, hxj⟩
    have hne : ([i] : Dynamics.Word (Fin 3)) ≠ [j] := fun h ↦ hij (List.cons.inj h).1
    have hlen : ([i] : Dynamics.Word (Fin 3)).length = ([j] : Dynamics.Word (Fin 3)).length := rfl
    rcases mem_gasketCell_inter_exists_vertices hp hlen hne hxi hxj with ⟨a, b, _, hxb, hxa⟩
    have hb := congr_arg (fun t ↦ baryCoord p ℓ t j) (hxb.symm.trans hxa)
    rw [baryCoord_wordGasketMap hp [i] (p b) j, baryCoord_wordGasketMap hp [j] (p a) j,
      baryCoord_vertex hp b j, baryCoord_vertex hp a j] at hb
    simp only [wordBaryBase_cons, wordBaryBase_nil, zero_add, List.length_nil, pow_zero,
      hij.symm, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hb
    have hbj : b = j := by
      by_contra hbj'
      simp only [Ne.symm hbj', ↓reduceIte, List.length_singleton, pow_one] at hb
      split_ifs at hb <;> linarith
    rw [mem_singleton_iff, hxb, hbj, wordGasketMap_cons, Function.comp_apply, wordGasketMap_nil,
      id_eq]
  · rintro rfl
    refine ⟨⟨p j, vertex_mem_sierpinskiGasket p j, rfl⟩,
      ⟨p i, vertex_mem_sierpinskiGasket p i, ?_⟩⟩
    rw [wordGasketMap_cons, Function.comp_apply, wordGasketMap_nil, id_eq, gasketMap_vertex_symm]

/-- Uniform level-$n$ separation lower bound for disjoint cells: if $L_{\mathbf{u}}(SG(p))$ and
$L_{\mathbf{v}}(SG(p))$ are disjoint with $|\mathbf{u}| = |\mathbf{v}| = n$, then every $x \in
L_{\mathbf{u}}(SG(p))$ and $y \in L_{\mathbf{v}}(SG(p))$ satisfy
$\frac{\sqrt{3}}{2} \ell \cdot 2^{-n} \le \mathrm{dist}(x, y)$. -/
theorem dist_ge_of_gasketCell_disjoint {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {n : ℕ} {u v : Dynamics.Word (Fin 3)}
    (hu : u.length = n) (hv : v.length = n)
    (hdisj : Disjoint (gasketCell p u) (gasketCell p v))
    {x y : Plane} (hx : x ∈ gasketCell p u) (hy : y ∈ gasketCell p v) :
    (Real.sqrt 3 / 2) * ℓ * (1 / 2 : ℝ) ^ n ≤ dist x y := by
  have hℓ := hp.pos
  have hne : u ≠ v := by
    rintro rfl; obtain ⟨z, hz⟩ := gasketCell_nonempty p u; exact Set.disjoint_left.mp hdisj hz hz
  have hlen : u.length = v.length := hu.trans hv.symm
  let Δ : Fin 3 → ℤ := fun m ↦ (wordBaryBase v m : ℤ) - (wordBaryBase u m : ℤ)
  have hΔ_ne : ∃ m : Fin 3, Δ m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (wordBaryBase_injective_of_length_eq hlen (funext fun m ↦ by
      have hm := hall m; dsimp [Δ] at hm; omega))
  have hbig : ∃ m : Fin 3, 2 ≤ |Δ m| := by
    by_contra hsmall; push Not at hsmall
    have hΔ_bd : ∀ m : Fin 3, -1 ≤ Δ m ∧ Δ m ≤ 1 := fun m ↦ by
      rcases abs_lt.mp (hsmall m) with ⟨h1, h2⟩; omega
    obtain ⟨i, j, _, _, _, hΔ_eq⟩ :=
      exists_pos_neg_of_fin3_sum_zero hΔ_bd (wordBaryBase_sub_sum_eq_zero hlen) hΔ_ne
    have hb_eq : ∀ m : Fin 3,
        baryCoord p ℓ (wordGasketMap p u (p j)) m =
          baryCoord p ℓ (wordGasketMap p v (p i)) m := fun m ↦ by
      rw [baryCoord_wordGasketMap hp u (p j) m, baryCoord_wordGasketMap hp v (p i) m,
        baryCoord_vertex hp j m, baryCoord_vertex hp i m, hlen]
      have hmR := congr_arg (Int.cast (R := ℝ)) (hΔ_eq m)
      dsimp [Δ] at hmR
      push_cast at hmR
      congr 1; linarith
    have hpt_eq : wordGasketMap p u (p j) = wordGasketMap p v (p i) := by
      rw [plane_eq_bary_sum hp (wordGasketMap p u (p j)),
        plane_eq_bary_sum hp (wordGasketMap p v (p i))]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hb_eq m]
    exact Set.disjoint_left.mp hdisj ⟨p j, vertex_mem_sierpinskiGasket p j, rfl⟩
      (hpt_eq ▸ ⟨p i, vertex_mem_sierpinskiGasket p i, rfl⟩)
  rcases hbig with ⟨m, hm⟩
  rcases mem_gasketCell_iff.mp hx with ⟨x', hx', rfl⟩
  rcases mem_gasketCell_iff.mp hy with ⟨y', hy', rfl⟩
  have hx'b := (sierpinskiGasket_subset_barySimplex hp x' hx').2 m
  have hy'b := (sierpinskiGasket_subset_barySimplex hp y' hy').2 m
  have hsub_ge : (1 : ℝ) ≤ |(wordBaryBase u m : ℝ) + baryCoord p ℓ x' m -
      ((wordBaryBase v m : ℝ) + baryCoord p ℓ y' m)| := by
    have hmR : (2 : ℝ) ≤ |(wordBaryBase v m : ℝ) - (wordBaryBase u m : ℝ)| := by
      have hmZ : (2 : ℝ) ≤ |(Δ m : ℝ)| := by exact_mod_cast hm
      simpa [Δ] using hmZ
    have hbd : |baryCoord p ℓ x' m - baryCoord p ℓ y' m| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hx'b.1, hy'b.2], by linarith [hx'b.2, hy'b.1]⟩
    have htri := abs_sub_abs_le_abs_sub ((wordBaryBase v m : ℝ) - (wordBaryBase u m : ℝ))
      (baryCoord p ℓ x' m - baryCoord p ℓ y' m)
    have hid : ((wordBaryBase v m : ℝ) - (wordBaryBase u m : ℝ)) -
        (baryCoord p ℓ x' m - baryCoord p ℓ y' m) =
        -((wordBaryBase u m : ℝ) + baryCoord p ℓ x' m -
          ((wordBaryBase v m : ℝ) + baryCoord p ℓ y' m)) := by ring
    rw [hid, abs_neg] at htri; linarith
  have hcoord : (1 / 2 : ℝ) ^ n ≤
      |baryCoord p ℓ (wordGasketMap p u x') m - baryCoord p ℓ (wordGasketMap p v y') m| := by
    rw [baryCoord_wordGasketMap hp u x' m, baryCoord_wordGasketMap hp v y' m, hu, hv, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hsub_ge
  calc (Real.sqrt 3 / 2) * ℓ * (1 / 2 : ℝ) ^ n
      ≤ (Real.sqrt 3 / 2) * ℓ *
          |baryCoord p ℓ (wordGasketMap p u x') m - baryCoord p ℓ (wordGasketMap p v y') m| :=
        mul_le_mul_of_nonneg_left hcoord (by positivity)
    _ ≤ dist (wordGasketMap p u x') (wordGasketMap p v y') :=
        baryCoord_sub_le_dist hp (wordGasketMap_mem_sierpinskiGasket p u hx')
          (wordGasketMap_mem_sierpinskiGasket p v hy') m

/-- Contrapositive of `Papers.arxiv_2206_01920.dist_ge_of_gasketCell_disjoint`: equal-length
cells containing points at distance strictly less than $\frac{\sqrt{3}}{2}\ell \cdot 2^{-n}$ must
intersect. -/
theorem nonempty_gasketCell_inter_of_dist_lt {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {n : ℕ} {u v : Dynamics.Word (Fin 3)}
    (hu : u.length = n) (hv : v.length = n)
    {x y : Plane} (hx : x ∈ gasketCell p u) (hy : y ∈ gasketCell p v)
    (hlt : dist x y < (Real.sqrt 3 / 2) * ℓ * (1 / 2 : ℝ) ^ n) :
    (gasketCell p u ∩ gasketCell p v).Nonempty := by
  rw [← Set.not_disjoint_iff_nonempty_inter]
  exact fun hdisj ↦ hlt.not_ge (dist_ge_of_gasketCell_disjoint hp hu hv hdisj hx hy)

/-- Uniform neighbor count bound at level $n$: at most $9$ distinct level-$n$ cells lie within
distance $\frac{\sqrt{3}}{4}\ell \cdot 2^{-n}$ of a given level-$n$ cell. -/
theorem ncard_close_gasketCells_le {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) (n : ℕ) {u : Dynamics.Word (Fin 3)}
    (hu : u ∈ Dynamics.wordsOfLength (Fin 3) n) :
    ({v ∈ Dynamics.wordsOfLength (Fin 3) n |
        v ≠ u ∧ ∃ x ∈ gasketCell p u, ∃ y ∈ gasketCell p v,
          dist x y ≤ (Real.sqrt 3 / 4) * ℓ * (1 / 2 : ℝ) ^ n}.ncard : ℝ) ≤ 9 := by
  classical
  let S : Set (Dynamics.Word (Fin 3)) :=
    {v ∈ Dynamics.wordsOfLength (Fin 3) n |
      v ≠ u ∧ ∃ x ∈ gasketCell p u, ∃ y ∈ gasketCell p v,
        dist x y ≤ (Real.sqrt 3 / 4) * ℓ * (1 / 2 : ℝ) ^ n}
  have hu_len : u.length = n := Dynamics.mem_wordsOfLength_iff.mp hu
  have h_vert : ∀ v : S,
      ∃ ij : Fin 3 × Fin 3, wordGasketMap p u (p ij.2) = wordGasketMap p v.1 (p ij.1) := by
    rintro ⟨v, hv_len, hv_ne, x, hx, y, hy, hdist⟩
    have hlt : dist x y < (Real.sqrt 3 / 2) * ℓ * (1 / 2 : ℝ) ^ n := by
      have hpos : 0 < Real.sqrt 3 * ℓ * (1 / 2 : ℝ) ^ n := by positivity [hp.pos]
      linarith
    obtain ⟨z, hzu, hzv⟩ := nonempty_gasketCell_inter_of_dist_lt hp hu_len
      (Dynamics.mem_wordsOfLength_iff.mp hv_len) hx hy hlt
    have huv_len : u.length = v.length :=
      hu_len.trans (Dynamics.mem_wordsOfLength_iff.mp hv_len).symm
    obtain ⟨i, j, _, hzu_eq, hzv_eq⟩ :=
      mem_gasketCell_inter_exists_vertices hp huv_len hv_ne.symm hzu hzv
    exact ⟨(i, j), hzu_eq.symm.trans hzv_eq⟩
  choose f hf using h_vert
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hfeq
    have hlen12 : v₁.1.length = v₂.1.length :=
      (Dynamics.mem_wordsOfLength_iff.mp v₁.2.1).trans
        (Dynamics.mem_wordsOfLength_iff.mp v₂.2.1).symm
    have hmap : wordGasketMap p v₁.1 (p (f v₁).1) = wordGasketMap p v₂.1 (p (f v₁).1) := by
      calc wordGasketMap p v₁.1 (p (f v₁).1)
          = wordGasketMap p u (p (f v₁).2) := (hf v₁).symm
        _ = wordGasketMap p u (p (f v₂).2) := by rw [hfeq]
        _ = wordGasketMap p v₂.1 (p (f v₂).1) := hf v₂
        _ = wordGasketMap p v₂.1 (p (f v₁).1) := by rw [hfeq]
    have hbase : wordBaryBase v₁.1 = wordBaryBase v₂.1 := funext fun m ↦ by
      have hb := congr_arg (fun t ↦ baryCoord p ℓ t m) hmap
      rw [baryCoord_wordGasketMap hp v₁.1 (p (f v₁).1) m,
        baryCoord_wordGasketMap hp v₂.1 (p (f v₁).1) m, hlen12] at hb
      have hpos : (1 / 2 : ℝ) ^ v₂.1.length ≠ 0 := by positivity
      exact_mod_cast add_right_cancel (mul_left_cancel₀ hpos hb)
    exact Subtype.ext (wordBaryBase_injective_of_length_eq hlen12 hbase)
  have hcard : S.ncard ≤ 9 := by
    rw [← Nat.card_coe_set_eq]
    calc Nat.card S ≤ Nat.card (Fin 3 × Fin 3) := Nat.card_le_card_of_injective f hf_inj
      _ = 9 := by simp
  exact_mod_cast hcard

end BarycentricGeometry

end Papers.arxiv_2206_01920
