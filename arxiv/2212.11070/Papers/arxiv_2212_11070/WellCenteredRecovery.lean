module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11070.ErrorAnalysis
public import Papers.arxiv_2212_11070.OptimalRecovery
public import Papers.arxiv_2212_11070.WellCentered

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Completely Well-Centered Recovery (Corollary `wcT`) and Non-Vacuity Witnesses

This module formalizes Corollary `wcT` (`main.tex:323-325`) by combining Theorem `Th1`
(`thm_optimalRecovery`) with Proposition `T_c` (`prop_T_c`), and verifies joint non-vacuity of
all main theorem hypotheses on a concrete regular tetrahedron in `ℝ^3` (vertices
`(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)`) together with a concrete monotone seminorm
on `C(T, ℝ)`, under standard Lean axioms only.

## Main declarations

- `cor_wcT`: Corollary `wcT` (`main.tex:323-325`), pointwise and global optimal recovery on
  `W^2(T)` for any non-degenerate completely well-centered simplex `T`.
- `regTetrahedron`: a concrete non-degenerate regular tetrahedron in `ℝ^3`.
- `regTetrahedron_isCompletelyWellCentered`, `regTetrahedron_isAdmissibleDomain`,
  `regTetrahedron_circumcenter_mem`, `regTetrahedron_facet_proj`: verification that
  `regTetrahedron` simultaneously satisfies all hypotheses of `cor_wcT`, `thm_optimalRecovery`,
  `thm_well_c`, `prop_T_c`, and `thm_normal_deriv_zero`.
- `evalSeminorm`, `isMonotoneSeminorm_evalSeminorm`: concrete monotone seminorm on `C(P, ℝ)`.
-/

namespace Papers.arxiv_2212_11070

public section

open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Corollary `wcT` (`main.tex:323-325`) -/

/-- Corollary `wcT` (`main.tex:323-325`): for any non-degenerate completely well-centered simplex
`T` in `ℝ^d`, the recovery spline `p_f` is pointwise optimal on `W^2(T)` (Problem `P1`) with
exact error `e_w(W^2(T)) = E(w)`, and globally optimal on `W^2(T)` in every monotone seminorm
`s` on `C(T, ℝ)` (Problem `P2`) with exact error `R(W^2(T); s) = s(E)`. -/
theorem cor_wcT (T : SimplexD d) (hT : IsCompletelyWellCentered T) :
    (∀ w ∈ simplexSet T,
      IsPointwiseOptimalAlg T (simplexSet T) (W2Class (simplexSet T)) w
        (optimalPointwiseAlg T w) ∧
      optPointwiseError T (simplexSet T) (W2Class (simplexSet T)) w =
        ENNReal.ofReal (errorFn T w)) ∧
    IsPointwiseOptimalGlobalAlg T (simplexSet T) (W2Class (simplexSet T))
      (optimalGlobalAlg T (simplexSet T)) ∧
    ∀ (s : Seminorm ℝ C(simplexSet T, ℝ)), IsMonotoneSeminorm s →
      IsGlobalOptimalAlg T (simplexSet T) (W2Class (simplexSet T)) s
        (optimalGlobalAlg T (simplexSet T)) ∧
      optGlobalError T (simplexSet T) (W2Class (simplexSet T)) s =
        ENNReal.ofReal (s (restrictContinuous (simplexSet T) (errorFn T))) :=
  thm_optimalRecovery T (prop_T_c T hT)

/-! ### Concrete Regular Tetrahedron Witness in `ℝ^3` and Joint Non-Vacuity -/

/-- Vertices of the regular tetrahedron inscribed in `[-1, 1]^3`:
`(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`. -/
private def regTetVerts : Fin 4 → E 3
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![1, -1, -1]
  | 2 => WithLp.toLp 2 ![-1, 1, -1]
  | 3 => WithLp.toLp 2 ![-1, -1, 1]

private lemma regTetVerts_inner_self (i : Fin 4) : ⟪regTetVerts i, regTetVerts i⟫ = 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> simp [regTetVerts, dotProduct, Fin.sum_univ_three] <;> norm_num

private lemma regTetVerts_inner_ne {i j : Fin 4} (h : i ≠ j) :
    ⟪regTetVerts i, regTetVerts j⟫ = -1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | simp [regTetVerts, dotProduct, Fin.sum_univ_three]

private lemma regTetVerts_sum_zero : ∑ i : Fin 4, regTetVerts i = 0 := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four, regTetVerts]

private lemma regTetVerts_affineIndependent : AffineIndependent ℝ regTetVerts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ regTetVerts (0 : Fin 4)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ k : Fin 3,
      (∑ i : {x : Fin 4 // x ≠ 0}, g i • (regTetVerts i.1 - regTetVerts 0)) k = 0 := by
    intro k
    have := congrArg (fun v : E 3 ↦ v k) hg
    simpa [vsub_eq_sub] using this
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have hfin : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [hfin] at h0 h1 h2
  simp [regTetVerts] at h0 h1 h2
  intro i
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · change g ⟨1, by decide⟩ = 0; linarith
  · change g ⟨2, by decide⟩ = 0; linarith
  · change g ⟨3, by decide⟩ = 0; linarith

/-- The concrete non-degenerate regular tetrahedron in `ℝ^3` with vertices
`(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`. -/
def regTetrahedron : SimplexD 3 :=
  ⟨regTetVerts, regTetVerts_affineIndependent⟩

private lemma regTetrahedron_points (i : Fin 4) : regTetrahedron.points i = regTetVerts i := rfl

/-- The circumcenter of every nonempty face `M` of `regTetrahedron` equals its barycenter
`(#M)⁻¹ • ∑ i ∈ M, v_i`, which belongs to the closed face
`(faceSimplex regTetrahedron hM).closedInterior`. -/
theorem regTetrahedron_faceCircumcenter_eq (M : Finset (Fin 4)) (hM : M.Nonempty) :
    faceCircumcenter regTetrahedron hM =
      (M.card : ℝ)⁻¹ • ∑ i ∈ M, regTetrahedron.points i := by
  set m : E 3 := (M.card : ℝ)⁻¹ • ∑ i ∈ M, regTetrahedron.points i
  have hcard_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.2 hM.card_pos
  have hm_span : m ∈ affineSpan ℝ (Set.range (faceSimplex regTetrahedron hM).points) := by
    rw [← faceAffineSpan_eq_affineSpan_faceSimplex regTetrahedron hM, faceAffineSpan_def]
    let w : M → ℝ := fun _ ↦ (M.card : ℝ)⁻¹
    have hw1 : ∑ i : M, w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard_pos.ne'
    have hm_eq : m = (Finset.univ : Finset M).affineCombination ℝ
        (fun i : M ↦ regTetrahedron.points i.1) w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp only [m, w, Finset.smul_sum]
      rw [Finset.sum_coe_sort M (fun i ↦ (M.card : ℝ)⁻¹ • regTetrahedron.points i)]
    have hrange : Set.range (fun i : M ↦ regTetrahedron.points i.1) =
        regTetrahedron.points '' (M : Set (Fin 4)) := by
      ext y
      simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, Set.mem_image, exists_prop]
    rw [hm_eq, ← hrange]
    exact affineCombination_mem_affineSpan hw1 (fun i : M ↦ regTetrahedron.points i.1)
  have hinner_const : ∀ j ∈ M,
      ⟪m, regTetrahedron.points j⟫ = (4 - (M.card : ℝ)) / (M.card : ℝ) := by
    intro j hj
    have hsum : ∑ i ∈ M, ⟪regTetrahedron.points i, regTetrahedron.points j⟫ =
        4 - (M.card : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hj]
      have hself : ⟪regTetrahedron.points j, regTetrahedron.points j⟫ = 3 := by
        rw [regTetrahedron_points]; exact regTetVerts_inner_self j
      have hrest : ∑ i ∈ M.erase j, ⟪regTetrahedron.points i, regTetrahedron.points j⟫ =
          ∑ _i ∈ M.erase j, (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [regTetrahedron_points, regTetrahedron_points]
        exact regTetVerts_inner_ne (Finset.mem_erase.1 hi).1
      rw [hself, hrest, Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul]
      have hle : 1 ≤ M.card := hM.card_pos
      have hcast : ((M.card - 1 : ℕ) : ℝ) = (M.card : ℝ) - 1 := by simpa using Nat.cast_sub hle
      rw [hcast]
      ring
    simp only [m, inner_smul_left, conj_trivial, sum_inner, hsum]
    ring
  have hnorm_m : ‖m‖ ^ 2 = (4 - (M.card : ℝ)) / (M.card : ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪m, m⟫ = (M.card : ℝ)⁻¹ * ∑ j ∈ M, ⟪m, regTetrahedron.points j⟫ := by
          simp only [m, inner_smul_right, inner_sum]
      _ = (M.card : ℝ)⁻¹ * ∑ _j ∈ M, ((4 - (M.card : ℝ)) / (M.card : ℝ)) := by
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ hinner_const j hj
      _ = (4 - (M.card : ℝ)) / (M.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hcard_pos.ne']
  have hdist_sq : ∀ j ∈ M,
      ‖regTetrahedron.points j - m‖ ^ 2 = 4 - 4 / (M.card : ℝ) := by
    intro j hj
    rw [norm_sub_sq_real, real_inner_comm, hinner_const j hj, hnorm_m,
      ← real_inner_self_eq_norm_sq, regTetrahedron_points, regTetVerts_inner_self j]
    field_simp [hcard_pos.ne']
    ring
  have hdist : ∀ k, dist ((faceSimplex regTetrahedron hM).points k) m =
      Real.sqrt (4 - 4 / (M.card : ℝ)) := by
    intro k
    have hrange : Set.range (faceSimplex regTetrahedron hM).points =
        regTetrahedron.points '' (M : Set (Fin 4)) := by
      rw [faceSimplex_def, Affine.Simplex.range_face_points]
    have hk_mem : (faceSimplex regTetrahedron hM).points k ∈
        regTetrahedron.points '' (M : Set (Fin 4)) :=
      hrange ▸ Set.mem_range_self k
    rcases hk_mem with ⟨j, hj, hjk⟩
    rw [← hjk, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hdist_sq j hj]
  rw [faceCircumcenter_def]
  exact ((faceSimplex regTetrahedron hM).eq_circumcenter_of_dist_eq hm_span hdist).symm

/-- `regTetrahedron` is completely well-centered: it and every nonempty face contain their
circumcenters. -/
theorem regTetrahedron_isCompletelyWellCentered : IsCompletelyWellCentered regTetrahedron := by
  rw [isCompletelyWellCentered_def]
  intro M hM
  rw [regTetrahedron_faceCircumcenter_eq M hM]
  have hwM : AffineIndependent ℝ (fun i : M ↦ regTetrahedron.points i.1) :=
    regTetrahedron.independent.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
  rw [← (subCircumcenter_face_eq regTetrahedron hM hwM).2, subSimplexSet_def]
  have hcard_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.2 hM.card_pos
  have hconv : Convex ℝ (convexHull ℝ (regTetrahedron.points '' (M : Set (Fin 4)))) :=
    convex_convexHull ℝ _
  have hsum : (M.card : ℝ)⁻¹ • ∑ i ∈ M, regTetrahedron.points i =
      ∑ i ∈ M, (M.card : ℝ)⁻¹ • regTetrahedron.points i := Finset.smul_sum
  rw [hsum]
  refine hconv.sum_mem (fun _ _ ↦ inv_nonneg.2 hcard_pos.le) ?_ ?_
  · simp [mul_inv_cancel₀ hcard_pos.ne']
  · intro i hi
    exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

/-- `regTetrahedron` is an admissible domain for itself (Proposition `T_c` instantiated). -/
theorem regTetrahedron_isAdmissibleDomain :
    IsAdmissibleDomain regTetrahedron (simplexSet regTetrahedron) :=
  prop_T_c regTetrahedron regTetrahedron_isCompletelyWellCentered

/-- `regTetrahedron` contains its circumcenter (which equals `0`). -/
theorem regTetrahedron_circumcenter_eq_zero : regTetrahedron.circumcenter = 0 := by
  have hdist : ∀ i : Fin 4, dist (regTetrahedron.points i) 0 = Real.sqrt 3 := by
    intro i
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      regTetrahedron_points]
    exact congrArg Real.sqrt (regTetVerts_inner_self i)
  have hspan : (0 : E 3) ∈ affineSpan ℝ (Set.range regTetrahedron.points) := by
    rw [affineSpan_simplex_eq_top]
    trivial
  exact (regTetrahedron.eq_circumcenter_of_dist_eq hspan hdist).symm

/-- `regTetrahedron` contains its circumcenter in `simplexSet regTetrahedron`. -/
theorem regTetrahedron_circumcenter_mem :
    regTetrahedron.circumcenter ∈ simplexSet regTetrahedron := by
  rw [regTetrahedron_circumcenter_eq_zero, simplexSet_eq_convexHull]
  have hconv : Convex ℝ (convexHull ℝ (Set.range regTetrahedron.points)) := convex_convexHull ℝ _
  have h0 : (0 : E 3) = ∑ i : Fin 4, (1 / 4 : ℝ) • regTetrahedron.points i := by
    rw [← Finset.smul_sum, show ∑ i : Fin 4, regTetrahedron.points i = 0 from regTetVerts_sum_zero,
      smul_zero]
  rw [h0]
  refine hconv.sum_mem (fun _ _ ↦ by norm_num) (by norm_num) fun i _ ↦ ?_
  exact subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Every facet of `regTetrahedron` contains the orthogonal projection of the opposite vertex,
verifying the projection hypothesis of Theorem `nd` (`thm_normal_deriv_zero`). -/
theorem regTetrahedron_facet_proj (i : Fin 4) (hI : (Finset.univ.erase i).Nonempty) :
    ∃ p ∈ (faceSimplex regTetrahedron hI).closedInterior,
      regTetrahedron.points i - p ∈
        (faceAffineSpan regTetrahedron (Finset.univ.erase i)).directionᗮ := by
  refine ⟨faceCircumcenter regTetrahedron hI,
    (isCompletelyWellCentered_def regTetrahedron).mp
      regTetrahedron_isCompletelyWellCentered _ hI, ?_⟩
  rw [regTetrahedron_faceCircumcenter_eq _ hI]
  have hcard : (Finset.univ.erase i).card = 3 := by simp
  have hsum_erase :
      ∑ j ∈ Finset.univ.erase i, regTetrahedron.points j = -regTetrahedron.points i := by
    have htot :
        regTetrahedron.points i + ∑ j ∈ Finset.univ.erase i, regTetrahedron.points j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact regTetVerts_sum_zero
    exact eq_neg_of_add_eq_zero_right htot
  have hdiff : regTetrahedron.points i -
      ((Finset.univ.erase i).card : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, regTetrahedron.points j =
      (4 / 3 : ℝ) • regTetrahedron.points i := by
    rw [hcard, hsum_erase, smul_neg, sub_neg_eq_add]
    ext k; simp; ring
  rw [hdiff, faceAffineSpan_def, direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro w ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, inner_smul_right, inner_sub_left, regTetrahedron_points,
      regTetrahedron_points, regTetrahedron_points]
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hki : k ≠ i := (Finset.mem_erase.1 hk).1
    rw [regTetVerts_inner_ne hji, regTetVerts_inner_ne hki, sub_self, mul_zero]
  · simp
  · intro w₁ w₂ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero]
  · intro r w _ hw; rw [inner_smul_left, hw, mul_zero]

/-- Point-evaluation seminorm `f ↦ |f x₀|` on `C(P, ℝ)` (`main.tex:125`). -/
def evalSeminorm (P : Set (E d)) (x₀ : P) : Seminorm ℝ C(P, ℝ) where
  toFun f := |f x₀|
  map_zero' := by simp
  add_le' f g := abs_add_le (f x₀) (g x₀)
  neg' f := abs_neg (f x₀)
  smul' r f := by simp [Real.norm_eq_abs, abs_mul]

/-- The point-evaluation seminorm `evalSeminorm P x₀` is a monotone seminorm on `C(P, ℝ)`. -/
theorem isMonotoneSeminorm_evalSeminorm (P : Set (E d)) (x₀ : P) :
    IsMonotoneSeminorm (evalSeminorm P x₀) := by
  rw [isMonotoneSeminorm_def]
  intro f₁ f₂ h
  exact h x₀

/-- Joint non-vacuity check: on the concrete regular tetrahedron `regTetrahedron` in `ℝ^3`,
Corollary `wcT` yields an exact optimal global error in `evalSeminorm`, and Theorem `nd` gives
vanishing normal derivative at the barycenter of facet `Σ \ {0}` along the unit normal. -/
theorem regTetrahedron_joint_nonvacuity :
    (optGlobalError regTetrahedron (simplexSet regTetrahedron) (W2Class (simplexSet regTetrahedron))
      (evalSeminorm (simplexSet regTetrahedron) ⟨0, regTetrahedron_circumcenter_eq_zero ▸
        regTetrahedron_circumcenter_mem⟩) =
      ENNReal.ofReal (evalSeminorm (simplexSet regTetrahedron)
        ⟨0, regTetrahedron_circumcenter_eq_zero ▸ regTetrahedron_circumcenter_mem⟩
        (restrictContinuous (simplexSet regTetrahedron) (errorFn regTetrahedron)))) ∧
    (∀ x : E 3, x ∈ openFaceT regTetrahedron (Finset.univ.erase (0 : Fin 4)) →
      ∀ n : E 3, ‖n‖ = 1 →
      (∀ v ∈ (faceAffineSpan regTetrahedron (Finset.univ.erase (0 : Fin 4))).direction,
        ⟪v, n⟫ = 0) →
      deriv (fun t : ℝ ↦ errorFn regTetrahedron (x + t • n)) 0 = 0) := by
  refine ⟨?_, ?_⟩
  · have hwc := (cor_wcT regTetrahedron regTetrahedron_isCompletelyWellCentered).2.2
      (evalSeminorm (simplexSet regTetrahedron)
        ⟨0, regTetrahedron_circumcenter_eq_zero ▸ regTetrahedron_circumcenter_mem⟩)
      (isMonotoneSeminorm_evalSeminorm _ _)
    exact hwc.2
  · intro x hx n hn horth
    exact (thm_normal_deriv_zero regTetrahedron (by omega) regTetrahedron_circumcenter_mem
      regTetrahedron_facet_proj 0 hx hn horth).1

end

end Papers.arxiv_2212_11070
