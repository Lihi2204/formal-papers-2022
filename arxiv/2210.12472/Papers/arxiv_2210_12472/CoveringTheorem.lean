module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12472.CrossPolytopePolytope
public import Papers.arxiv_2210_12472.Defs
public import Papers.arxiv_2210_12472.SphericalSimplexVolume
public import Papers.arxiv_2210_12472.SteinerMaximizer
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Covering Theorem for Antipodal $2d$-Point Configurations on $S^{d-1}$

Formalizes Theorem `\ref{covering}` (`\eqref{3}`, `main.tex:114-120`, proof `main.tex:267-282`)
and Corollary `\ref{centered'}` (`main.tex:174-176`) of Sergiy Borodachov's paper
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`).

## Main declarations

* `Papers.«arxiv-2210.12472».theorem_covering_le`: $\eta(\omega_{2d}, S^{d-1}) \le 1 / \sqrt{d}$
  for every antipodal $2d$-point configuration on $S^{d-1}$ ($d \ge 2$).
* `Papers.«arxiv-2210.12472».theorem_covering_eq_iff`: equality holds if and only if
  $\omega_{2d}$ is the vertex set of a regular cross-polytope inscribed in $S^{d-1}$.
* `Papers.«arxiv-2210.12472».theorem_covering`: combined statement of Theorem `\ref{covering}`.
* `Papers.«arxiv-2210.12472».meshNorm_antipodal_ge`: equivalent mesh-norm formulation of
  Theorem `\ref{covering}` for Problem `\ref{covering'}`.
* `Papers.«arxiv-2210.12472».corollary_centered`: Corollary `\ref{centered'}` — every antipodal
  $2d$-point configuration on $S^{d-1}$ ($d \ge 2$) is centered.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2210_12472

public section

private theorem inv_sqrt_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : 0 < 1 / Real.sqrt d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hd_pos)

private theorem inv_sqrt_lt_one_of_two_le {d : ℕ} (hd : 2 ≤ d) : 1 / Real.sqrt d < 1 := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hd_gt
  rw [div_lt_one (by linarith)]
  exact hsqrt_gt

/-- An antipodal $2d$-point configuration with strictly positive dot-covering quantity is in
general position (`main.tex:270`). -/
theorem inGeneralPosition_of_dotCovering_pos {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d} (hant : IsAntipodal ω) (hpos : 0 < dotCovering ω) :
    InGeneralPosition (Set.range fun i ↦ (ω i : Euc d)) := by
  rw [inGeneralPosition_iff_not_subset_hyperplane (by omega)]
  intro v c hv hsub
  have hc0 : c = 0 := by
    let i₀ : Fin (2 * d) := ⟨0, by omega⟩
    obtain ⟨j₀, hj₀⟩ := (isAntipodal_iff ω).mp hant i₀
    have hi : ⟪v, (ω i₀ : Euc d)⟫_ℝ = c := hsub ⟨i₀, rfl⟩
    have hj : ⟪v, (ω j₀ : Euc d)⟫_ℝ = c := hsub ⟨j₀, rfl⟩
    rw [hj₀, inner_neg_right, hi] at hj
    linarith
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : UnitSphere d :=
    ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv_norm), inv_mul_cancel₀ hv_norm.ne']⟩
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  have hle : dotCovering ω ≤ ⨆ i : Fin (2 * d), ⟪(u : Euc d), (ω i : Euc d)⟫_ℝ :=
    dotCovering_le ω u
  have hsup0 : (⨆ i : Fin (2 * d), ⟪(u : Euc d), (ω i : Euc d)⟫_ℝ) ≤ 0 := by
    refine ciSup_le fun i ↦ ?_
    have hi : ⟪v, (ω i : Euc d)⟫_ℝ = 0 := by
      rw [← hc0]
      exact hsub ⟨i, rfl⟩
    change ⟪‖v‖⁻¹ • v, (ω i : Euc d)⟫_ℝ ≤ 0
    rw [real_inner_smul_left, hi, mul_zero]
  linarith

private theorem height_lt_one_of_simplex {d : ℕ} (hd : 2 ≤ d)
    (Y : Affine.Simplex ℝ (Euc d) (d - 1)) (z : UnitSphere d) {a : ℝ}
    (hY_sphere : ∀ j, ‖Y.points j‖ = 1) (hY_plane : ∀ j, ⟪(z : Euc d), Y.points j⟫_ℝ = a) :
    a < 1 := by
  have hz_norm : ‖(z : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hle : a ≤ 1 := by
    let j₀ : Fin ((d - 1) + 1) := ⟨0, by omega⟩
    calc
      a = ⟪(z : Euc d), Y.points j₀⟫_ℝ := (hY_plane j₀).symm
      _ ≤ ‖(z : Euc d)‖ * ‖Y.points j₀‖ := real_inner_le_norm _ _
      _ = 1 := by rw [hz_norm, hY_sphere j₀, mul_one]
  refine lt_of_le_of_ne hle fun ha1 ↦ ?_
  have heq : ∀ j, Y.points j = (z : Euc d) := fun j ↦ by
    have hsq : ‖Y.points j - (z : Euc d)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hY_sphere j, hz_norm, real_inner_comm, hY_plane j, ha1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let j₀ : Fin ((d - 1) + 1) := ⟨0, by omega⟩
  let j₁ : Fin ((d - 1) + 1) := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  exact hne (Y.independent.injective (by rw [heq j₀, heq j₁]))

private theorem toSphere_radialProjImage_regular_inv_sqrt {d : ℕ} (hd : 2 ≤ d)
    (z : UnitSphere d) (W : Affine.Simplex ℝ (Euc d) (d - 1))
    (hWreg : IsRegularSimplex W)
    (hW : ∀ j, W.points j ∈ sliceHyperplane z (1 / Real.sqrt d) ∩ Metric.sphere 0 1) :
    (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) =
      (2 ^ d : ENNReal)⁻¹ * (volume : Measure (Euc d)).toSphere Set.univ := by
  let hli := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent
  let S₀ : Affine.Simplex ℝ (Euc d) (d - 1) :=
    antipodalFacetSimplex hd hli (fun _ ↦ true)
  obtain ⟨z₀, hz₀⟩ := exists_unitNormal_stdCrossPolytope_facet hd (fun _ ↦ true)
  have hS₀_reg : IsRegularSimplex S₀ := isRegularSimplex_stdCrossPolytope_facet hd (fun _ ↦ true)
  obtain ⟨U, hUz⟩ := exists_linearIsometryEquiv_map_unit z₀ z
  let S₁ : Affine.Simplex ℝ (Euc d) (d - 1) :=
    ⟨fun j ↦ U (S₀.points j),
      (S₀.independent.map' U.toAffineIsometryEquiv.toAffineEquiv.toAffineMap
        U.toAffineIsometryEquiv.injective)⟩
  have hS₁_reg : IsRegularSimplex S₁ := by
    rw [isRegularSimplex_iff] at hS₀_reg ⊢
    rcases hS₀_reg with ⟨c, hc, hdist⟩
    refine ⟨c, hc, fun i j hij ↦ ?_⟩
    simpa [S₁, U.dist_map] using hdist i j hij
  have hS₁_in : ∀ j, S₁.points j ∈ sliceHyperplane z (1 / Real.sqrt d) ∩ Metric.sphere 0 1 := by
    intro j
    constructor
    · rw [mem_sliceHyperplane_iff]
      dsimp [S₁]
      rw [← hUz, U.inner_map_map]
      exact (hz₀ j).2
    · rw [mem_sphere_zero_iff_norm]
      dsimp [S₁]
      rw [U.norm_map]
      exact (hz₀ j).1
  have hclosed : S₁.closedSimplex = U '' S₀.closedSimplex := by
    rw [S₁.closedSimplex_def, S₀.closedSimplex_def]
    change convexHull ℝ (Set.range (fun j ↦ U.toLinearEquiv.toLinearMap (S₀.points j))) =
      U.toLinearEquiv.toLinearMap '' convexHull ℝ (Set.range S₀.points)
    rw [show Set.range (fun j ↦ U.toLinearEquiv.toLinearMap (S₀.points j)) =
      U.toLinearEquiv.toLinearMap '' Set.range S₀.points by ext x; simp]
    exact (LinearMap.image_convexHull _ _).symm
  rw [toSphere_radialProjImage_eq_of_isRegularSimplex hd z (inv_sqrt_pos_of_two_le hd)
        (inv_sqrt_lt_one_of_two_le hd) hWreg hW hS₁_reg hS₁_in,
      hclosed, toSphere_radialProjImage_linearIsometryEquiv U S₀.closedSimplex]
  exact toSphere_radialProjImage_stdCrossPolytope_facet hd (fun _ ↦ true)

private theorem toSphere_univ_ne_top {d : ℕ} (hd : 2 ≤ d) :
    (volume : Measure (Euc d)).toSphere Set.univ ≠ ⊤ := by
  have hne : (volume : Measure (Euc d)).toSphere Set.univ < ⊤ := by
    have : Nontrivial (Euc d) :=
      ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
        have := congrArg (fun u : Euc d ↦ u ⟨0, by omega⟩) h
        simp at this⟩
    exact measure_lt_top _ _
  exact hne.ne

private theorem sum_ennreal_lt_of_le_of_exists_lt {ι : Type*} [Fintype ι]
    {f : ι → ENNReal} {c : ENNReal} (hc : c ≠ ⊤)
    (hle : ∀ k, f k ≤ c) (hlt : ∃ k₀, f k₀ < c) :
    ∑ k : ι, f k < ∑ _k : ι, c := by
  classical
  rcases hlt with ⟨k₀, hk₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ (fun _ ↦ c) (Finset.mem_univ k₀)]
  have hrest_le : ∑ k ∈ Finset.univ.erase k₀, f k ≤ ∑ _k ∈ Finset.univ.erase k₀, c :=
    Finset.sum_le_sum fun k _ ↦ hle k
  have hrest_ne_top : ∑ k ∈ Finset.univ.erase k₀, f k ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ lt_of_le_of_lt (hle k) hc.lt_top)
  exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hk₀ hrest_le

/-- Theorem `\ref{covering}`, inequality `\eqref{3}` (`main.tex:114-120, 270-279`):
for every antipodal $2d$-point configuration $\omega_{2d}$ on $S^{d-1}$ ($d \ge 2$),
$\eta(\omega_{2d}, S^{d-1}) \le 1 / \sqrt{d}$. -/
theorem theorem_covering_le {d : ℕ} (hd : 2 ≤ d) {ω : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω) :
    dotCovering ω ≤ 1 / Real.sqrt d := by
  by_contra hgt
  push Not at hgt
  have hpos : 0 < dotCovering ω := (inv_sqrt_pos_of_two_le hd).trans hgt
  have hgp : InGeneralPosition (Set.range fun i ↦ (ω i : Euc d)) :=
    inGeneralPosition_of_dotCovering_pos hd hant hpos
  obtain ⟨F, z, a, -, hverts, -, -, -, ha_pos, hz_pts, hz_bound, -, -, -, -, hsum⟩ :=
    lemma_q_facets_with_normals hd hant hgp
  set ν : ENNReal := (2 ^ d : ENNReal)⁻¹ * (volume : Measure (Euc d)).toSphere Set.univ
  have hν_ne_top : ν ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) (toSphere_univ_ne_top hd)
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  have hlt_all : ∀ k : Fin (2 ^ d),
      (volume : Measure (Euc d)).toSphere (radialProjImage (F k).closedSimplex) < ν := by
    intro k
    have ha_ge_eta : dotCovering ω ≤ a k := by
      refine (dotCovering_le ω (z k)).trans (ciSup_le fun i ↦ ?_)
      have hmem : (ω i : Euc d) ∈ convexHull ℝ (Set.range fun j ↦ (ω j : Euc d)) :=
        subset_convexHull ℝ _ ⟨i, rfl⟩
      exact (le_abs_self _).trans (hz_bound k (ω i : Euc d) hmem)
    have ha_gt : 1 / Real.sqrt d < a k := hgt.trans_le ha_ge_eta
    have hFk_sphere : ∀ j, ‖(F k).points j‖ = 1 := fun j ↦ by
      rcases hverts k j with ⟨i, hi⟩
      rw [← hi]
      exact mem_sphere_zero_iff_norm.mp (ω i).2
    have ha_lt1 : a k < 1 := height_lt_one_of_simplex hd (F k) (z k) hFk_sphere (hz_pts k)
    have hFk_in : ∀ j, (F k).points j ∈ sliceHyperplane (z k) (a k) ∩ Metric.sphere 0 1 :=
      fun j ↦ ⟨(mem_sliceHyperplane_iff).mpr (hz_pts k j),
        mem_sphere_zero_iff_norm.mpr (hFk_sphere j)⟩
    obtain ⟨V, hVreg, hV⟩ := exists_isRegularSimplex_inscribed hd (z k) (ha_pos k) ha_lt1
    obtain ⟨W, hWreg, hW⟩ :=
      exists_isRegularSimplex_inscribed hd (z k) (inv_sqrt_pos_of_two_le hd)
        (inv_sqrt_lt_one_of_two_le hd)
    have h1 := toSphere_radialProjImage_le_of_isRegularSimplex hd (z k) (ha_pos k) ha_lt1
      hFk_in hV hVreg
    have h2 := toSphere_radialProjImage_strictAnti_height hd (z k) (inv_sqrt_pos_of_two_le hd)
      ha_gt ha_lt1 hWreg hW hVreg hV
    have h3 : (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) = ν :=
      toSphere_radialProjImage_regular_inv_sqrt hd (z k) W hWreg hW
    rw [← h3]
    exact lt_of_le_of_lt h1 h2
  have hsum_lt :
      ∑ k : Fin (2 ^ d),
        (volume : Measure (Euc d)).toSphere (radialProjImage (F k).closedSimplex) <
      ∑ _k : Fin (2 ^ d), ν :=
    sum_ennreal_lt_of_le_of_exists_lt hν_ne_top (fun k ↦ (hlt_all k).le)
      ⟨⟨0, by positivity⟩, hlt_all ⟨0, by positivity⟩⟩
  have hsum_ν : ∑ _k : Fin (2 ^ d), ν = (volume : Measure (Euc d)).toSphere Set.univ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [ν]
    rw [← mul_assoc]
    have hcast : ((2 ^ d : ℕ) : ENNReal) = (2 ^ d : ENNReal) := by norm_cast
    rw [hcast, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
  rw [hsum, hsum_ν] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Theorem `\ref{covering}`, equality characterization (`main.tex:119, 281`):
equality $\eta(\omega_{2d}, S^{d-1}) = 1 / \sqrt{d}$ holds if and only if $\omega_{2d}$ is the
vertex set of a regular cross-polytope inscribed in $S^{d-1}$. -/
theorem theorem_covering_eq_iff {d : ℕ} (hd : 2 ≤ d) {ω : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω) :
    dotCovering ω = 1 / Real.sqrt d ↔
      IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d)) := by
  constructor
  · intro heq
    have hpos : 0 < dotCovering ω := heq.symm ▸ inv_sqrt_pos_of_two_le hd
    have hgp : InGeneralPosition (Set.range fun i ↦ (ω i : Euc d)) :=
      inGeneralPosition_of_dotCovering_pos hd hant hpos
    obtain ⟨F, z, a, -, hverts, -, -, -, ha_pos, hz_pts, hz_bound, -, -, -, -, hsum⟩ :=
      lemma_q_facets_with_normals hd hant hgp
    set ν : ENNReal := (2 ^ d : ENNReal)⁻¹ * (volume : Measure (Euc d)).toSphere Set.univ
    have hν_ne_top : ν ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) (toSphere_univ_ne_top hd)
    have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
    have hFk_sphere : ∀ k j, ‖(F k).points j‖ = 1 := fun k j ↦ by
      rcases hverts k j with ⟨i, hi⟩
      rw [← hi]
      exact mem_sphere_zero_iff_norm.mp (ω i).2
    have ha_ge : ∀ k, 1 / Real.sqrt d ≤ a k := fun k ↦ by
      rw [← heq]
      refine (dotCovering_le ω (z k)).trans (ciSup_le fun i ↦ ?_)
      have hmem : (ω i : Euc d) ∈ convexHull ℝ (Set.range fun j ↦ (ω j : Euc d)) :=
        subset_convexHull ℝ _ ⟨i, rfl⟩
      exact (le_abs_self _).trans (hz_bound k (ω i : Euc d) hmem)
    have ha_lt1 : ∀ k, a k < 1 :=
      fun k ↦ height_lt_one_of_simplex hd (F k) (z k) (hFk_sphere k) (hz_pts k)
    have hFk_in : ∀ k j, (F k).points j ∈ sliceHyperplane (z k) (a k) ∩ Metric.sphere 0 1 :=
      fun k j ↦ ⟨(mem_sliceHyperplane_iff).mpr (hz_pts k j),
        mem_sphere_zero_iff_norm.mpr (hFk_sphere k j)⟩
    have hle_all : ∀ k : Fin (2 ^ d),
        (volume : Measure (Euc d)).toSphere (radialProjImage (F k).closedSimplex) ≤ ν := by
      intro k
      obtain ⟨V, hVreg, hV⟩ := exists_isRegularSimplex_inscribed hd (z k) (ha_pos k) (ha_lt1 k)
      obtain ⟨W, hWreg, hW⟩ :=
        exists_isRegularSimplex_inscribed hd (z k) (inv_sqrt_pos_of_two_le hd)
          (inv_sqrt_lt_one_of_two_le hd)
      have h1 := toSphere_radialProjImage_le_of_isRegularSimplex hd (z k) (ha_pos k) (ha_lt1 k)
        (hFk_in k) hV hVreg
      have h3 : (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) = ν :=
        toSphere_radialProjImage_regular_inv_sqrt hd (z k) W hWreg hW
      rw [← h3]
      rcases lt_or_eq_of_le (ha_ge k) with hlt | hEq
      · exact h1.trans (toSphere_radialProjImage_strictAnti_height hd (z k)
          (inv_sqrt_pos_of_two_le hd) hlt (ha_lt1 k) hWreg hW hVreg hV).le
      · have hV' : ∀ j, V.points j ∈ sliceHyperplane (z k) (1 / Real.sqrt d) ∩ Metric.sphere 0 1 :=
          fun j ↦ hEq ▸ hV j
        have hVW := toSphere_radialProjImage_eq_of_isRegularSimplex hd (z k)
          (inv_sqrt_pos_of_two_le hd) (inv_sqrt_lt_one_of_two_le hd) hVreg hV' hWreg hW
        exact h1.trans hVW.le
    have hsum_ν : ∑ _k : Fin (2 ^ d), ν = (volume : Measure (Euc d)).toSphere Set.univ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [ν]
      rw [← mul_assoc]
      have hcast : ((2 ^ d : ℕ) : ENNReal) = (2 ^ d : ENNReal) := by norm_cast
      rw [hcast, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
    have heq_all : ∀ k : Fin (2 ^ d),
        (volume : Measure (Euc d)).toSphere (radialProjImage (F k).closedSimplex) = ν := by
      intro k
      by_contra hne
      have hlt : (volume : Measure (Euc d)).toSphere (radialProjImage (F k).closedSimplex) < ν :=
        lt_of_le_of_ne (hle_all k) hne
      have hsum_lt := sum_ennreal_lt_of_le_of_exists_lt hν_ne_top hle_all ⟨k, hlt⟩
      rw [hsum, hsum_ν] at hsum_lt
      exact lt_irrefl _ hsum_lt
    let k₀ : Fin (2 ^ d) := ⟨0, by positivity⟩
    have ha_eq : a k₀ = 1 / Real.sqrt d := by
      by_contra hne
      have hlt : 1 / Real.sqrt d < a k₀ := lt_of_le_of_ne (ha_ge k₀) (Ne.symm hne)
      obtain ⟨V, hVreg, hV⟩ := exists_isRegularSimplex_inscribed hd (z k₀) (ha_pos k₀) (ha_lt1 k₀)
      obtain ⟨W, hWreg, hW⟩ :=
        exists_isRegularSimplex_inscribed hd (z k₀) (inv_sqrt_pos_of_two_le hd)
          (inv_sqrt_lt_one_of_two_le hd)
      have h1 := toSphere_radialProjImage_le_of_isRegularSimplex hd (z k₀) (ha_pos k₀) (ha_lt1 k₀)
        (hFk_in k₀) hV hVreg
      have h2 := toSphere_radialProjImage_strictAnti_height hd (z k₀) (inv_sqrt_pos_of_two_le hd)
        hlt (ha_lt1 k₀) hWreg hW hVreg hV
      have h3 : (volume : Measure (Euc d)).toSphere (radialProjImage W.closedSimplex) = ν :=
        toSphere_radialProjImage_regular_inv_sqrt hd (z k₀) W hWreg hW
      have hlt' : (volume : Measure (Euc d)).toSphere (radialProjImage (F k₀).closedSimplex) < ν :=
        h3 ▸ lt_of_le_of_lt h1 h2
      exact (ne_of_lt hlt') (heq_all k₀)
    have hFk₀_in :
        ∀ j, (F k₀).points j ∈ sliceHyperplane (z k₀) (1 / Real.sqrt d) ∩ Metric.sphere 0 1 :=
      fun j ↦ ha_eq ▸ hFk_in k₀ j
    have hFk₀_reg : IsRegularSimplex (F k₀) := by
      by_contra hnot
      obtain ⟨W, hWreg, hW⟩ :=
        exists_isRegularSimplex_inscribed hd (z k₀) (inv_sqrt_pos_of_two_le hd)
          (inv_sqrt_lt_one_of_two_le hd)
      have hlt := toSphere_radialProjImage_lt_of_not_isRegularSimplex hd (z k₀)
        (inv_sqrt_pos_of_two_le hd) (inv_sqrt_lt_one_of_two_le hd) hFk₀_in hW hWreg hnot
      rw [toSphere_radialProjImage_regular_inv_sqrt hd (z k₀) W hWreg hW, heq_all k₀] at hlt
      exact lt_irrefl _ hlt
    exact isRegularCrossPolytope_of_regular_facet_height_inv_sqrt hd (F k₀) (z k₀)
      (hverts k₀) (fun j ↦ (mem_sliceHyperplane_iff).mp (hFk₀_in j).1) hFk₀_reg hant
  · intro hrcp
    exact dotCovering_of_isRegularCrossPolytope hd hrcp

/-- Theorem `\ref{covering}` (`main.tex:114-120`): for every antipodal $2d$-point configuration
$\omega_{2d}$ on $S^{d-1}$ ($d \ge 2$), $\eta(\omega_{2d}, S^{d-1}) \le 1 / \sqrt{d}$, with
equality if and only if $\omega_{2d}$ is the vertex set of a regular cross-polytope inscribed in
$S^{d-1}$. -/
theorem theorem_covering {d : ℕ} (hd : 2 ≤ d) {ω : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω) :
    dotCovering ω ≤ 1 / Real.sqrt d ∧
      (dotCovering ω = 1 / Real.sqrt d ↔
        IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d))) :=
  ⟨theorem_covering_le hd hant, theorem_covering_eq_iff hd hant⟩

/-- Mesh-norm formulation of Theorem `\ref{covering}` (`main.tex:85, 101-120`): among antipodal
$2d$-point configurations on $S^{d-1}$ ($d \ge 2$), the regular cross-polytope uniquely minimizes
the mesh norm with value $\sqrt{2 - 2 / \sqrt{d}}$. -/
theorem meshNorm_antipodal_ge {d : ℕ} (hd : 2 ≤ d) {ω : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω) :
    Real.sqrt (2 - 2 / Real.sqrt d) ≤ meshNorm ω ∧
      (meshNorm ω = Real.sqrt (2 - 2 / Real.sqrt d) ↔
        IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d))) := by
  have hN : 1 ≤ 2 * d := by omega
  have h1 : 1 ≤ d := by omega
  have hmesh := meshNorm_eq_sqrt_two_sub_two_mul_dotCovering h1 hN ω
  have hle : dotCovering ω ≤ 1 / Real.sqrt d := theorem_covering_le hd hant
  have h2div : 2 / Real.sqrt d = 2 * (1 / Real.sqrt d) := by ring
  have hnn : 0 ≤ 2 - 2 / Real.sqrt d := by
    have hlt := inv_sqrt_lt_one_of_two_le hd
    linarith
  have hnn' : 0 ≤ 2 - 2 * dotCovering ω := by
    have hle1 : dotCovering ω ≤ 1 := (abs_le.mp (abs_dotCovering_le_one h1 hN ω)).2
    linarith
  constructor
  · rw [hmesh]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [hmesh, Real.sqrt_inj hnn' hnn]
    constructor
    · intro h
      exact (theorem_covering_eq_iff hd hant).mp (by linarith)
    · intro hrcp
      have h := (theorem_covering_eq_iff hd hant).mpr hrcp
      linarith

/-- Any antipodal $2d$-point configuration on $S^{d-1}$ ($d \ge 2$) admits a centering point
$x^\ast \in S^{d-1}$ that simultaneously attains $\eta(\omega, S^{d-1})$ (`main.tex:174-176,
348-349`). -/
theorem exists_centered_dotCovering_witness {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d} (hant : IsAntipodal ω) :
    ∃ xStar : UnitSphere d,
      (∀ i : Fin (2 * d), |⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d) ∧
      (⨆ i : Fin (2 * d), ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ) = dotCovering ω := by
  obtain ⟨xStar, hxStar⟩ := exists_dotCovering_eq (by omega : 1 ≤ d) ω
  have hle : dotCovering ω ≤ 1 / Real.sqrt d := theorem_covering_le hd hant
  refine ⟨xStar, fun i ↦ ?_, hxStar⟩
  have hpos : ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ ≤ 1 / Real.sqrt d := by
    calc
      ⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ
          ≤ ⨆ k : Fin (2 * d), ⟪(xStar : Euc d), (ω k : Euc d)⟫_ℝ :=
            le_ciSup (f := fun k : Fin (2 * d) ↦ ⟪(xStar : Euc d), (ω k : Euc d)⟫_ℝ)
              (Finite.bddAbove_range _) i
      _ = dotCovering ω := hxStar
      _ ≤ 1 / Real.sqrt d := hle
  obtain ⟨j, hj⟩ := (isAntipodal_iff ω).mp hant i
  have hneg : -⟪(xStar : Euc d), (ω i : Euc d)⟫_ℝ ≤ 1 / Real.sqrt d := by
    have hj_le : ⟪(xStar : Euc d), (ω j : Euc d)⟫_ℝ ≤ 1 / Real.sqrt d := by
      calc
        ⟪(xStar : Euc d), (ω j : Euc d)⟫_ℝ
            ≤ ⨆ k : Fin (2 * d), ⟪(xStar : Euc d), (ω k : Euc d)⟫_ℝ :=
              le_ciSup (f := fun k : Fin (2 * d) ↦ ⟪(xStar : Euc d), (ω k : Euc d)⟫_ℝ)
                (Finite.bddAbove_range _) j
        _ = dotCovering ω := hxStar
        _ ≤ 1 / Real.sqrt d := hle
    rwa [hj, inner_neg_right] at hj_le
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Corollary `\ref{centered'}` (`main.tex:174-176`): every antipodal $2d$-point configuration on
$S^{d-1}$ ($d \ge 2$) is centered. -/
theorem corollary_centered {d : ℕ} (hd : 2 ≤ d) {ω : Fin (2 * d) → UnitSphere d}
    (hant : IsAntipodal ω) : IsCentered ω := by
  obtain ⟨xStar, hxStar, -⟩ := exists_centered_dotCovering_witness hd hant
  exact (isCentered_iff ω).mpr ⟨xStar, hxStar⟩

end

end Papers.arxiv_2210_12472
