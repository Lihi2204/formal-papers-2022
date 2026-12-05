module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Iterated Spherical Simplex Measure and Orthogonal Haar Equivalence

This module constructs the conditional spherical measures and the iterated simplex measure
associated with a non-degenerate simplex in `ℝ^d`, and establishes its equivalence with the
pushforward of the normalized Haar probability measure on `O(d + 1)` as well as its permutation
symmetry.

## Main declarations

* `embedFinSucc`: isometric embedding of `EuclideanSpace ℝ (Fin d)` into
  `EuclideanSpace ℝ (Fin (d + 1))` appending zero in the last coordinate.
* `simplexUnitVec`, `simplexProjCoeff`, `simplexStepRadius`, `simplexCenter`: Gram–Schmidt step
  directions, projection coefficients, orthogonal radii, and conditional sphere centers.
* `simplexOrthoFrame`, `simplexOrthoComp`: measurable orthonormal frame via Householder
  reflections and its complementary coordinate isometry.
* `condSphereMeasure`: conditional spherical measure on the orthogonal complement sphere of a
  prefix.
* `simplexPrefixMeasure`, `simplexMeasure`: inductive prefix measures and the full iterated
  simplex measure.
* `probOrthogonalGroupMeasure`: normalized Haar probability measure on `O(m)`.
* `simplexMeasure_eq_map_orthogonalGroupMeasure`: identification of the iterated simplex measure
  with the pushforward of Haar probability measure on `O(d + 1)`.
* `simplexMeasure_map_perm`: permutation symmetry of the iterated simplex measure.

## Source correspondence

Formalizes Section 2 (`\label{sec:forms}`, lines 141–162) of
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace BigOperators

/-! ### Euclidean embedding and simplex Gram–Schmidt geometry -/

section Embedding

/-- Isometric embedding of `EuclideanSpace ℝ (Fin d)` into `EuclideanSpace ℝ (Fin (d + 1))`
sending coordinate `j` to `Fin.castSucc j` and `Fin.last d` to `0`. -/
def embedFinSucc (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
  map_add' x y := by ext i; induction i using Fin.lastCases <;> simp
  map_smul' c x := by ext i; induction i using Fin.lastCases <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- Unfolding lemma for `embedFinSucc`. -/
theorem embedFinSucc_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    embedFinSucc d x = WithLp.toLp 2 (Fin.snoc x.ofLp 0) := rfl

/-- Applying `embedFinSucc` at a cast index preserves the coordinate. -/
@[simp] theorem embedFinSucc_apply_castSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    embedFinSucc d x j.castSucc = x j := by simp [embedFinSucc_def]

/-- Applying `embedFinSucc` at the last index yields zero. -/
@[simp] theorem embedFinSucc_apply_last (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    embedFinSucc d x (Fin.last d) = 0 := by simp [embedFinSucc_def]

/-- `embedFinSucc` preserves inner products. -/
theorem embedFinSucc_inner (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪embedFinSucc d x, embedFinSucc d y⟫_ℝ = ⟪x, y⟫_ℝ := (embedFinSucc d).inner_map_map x y

/-- `embedFinSucc` preserves linear independence of vector families. -/
theorem linearIndependent_embedFinSucc {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (fun j ↦ embedFinSucc d (v j)) :=
  hv.map' (embedFinSucc d).toLinearMap (LinearMap.ker_eq_bot.mpr (embedFinSucc d).injective)

end Embedding

section SimplexGeometry

private lemma finCastLE_ne_of_lt {d : ℕ} (j : Fin d) (r : Fin j.1) :
    Fin.castLE j.2.le r ≠ j := fun h ↦ by
  have hval := congrArg Fin.val h; simp only [Fin.val_castLE] at hval; have hr := r.2; omega

/-- Normalized embedded vertex direction `‖embedFinSucc d (v j)‖⁻¹ • embedFinSucc d (v j)`. -/
def simplexUnitVec {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EuclideanSpace ℝ (Fin (d + 1)) := ‖embedFinSucc d (v j)‖⁻¹ • embedFinSucc d (v j)

/-- Unfolding lemma for `simplexUnitVec`. -/
theorem simplexUnitVec_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    simplexUnitVec v j = ‖embedFinSucc d (v j)‖⁻¹ • embedFinSucc d (v j) := rfl

/-- For a linearly independent family `v`, each `simplexUnitVec v j` has unit norm. -/
theorem norm_simplexUnitVec {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) (j : Fin d) : ‖simplexUnitVec v j‖ = 1 := by
  have hvj : embedFinSucc d (v j) ≠ 0 := (linearIndependent_embedFinSucc hv).ne_zero j
  rw [simplexUnitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvj)]

/-- For a linearly independent family `v`, the normalized embedded vectors are linearly
independent. -/
theorem linearIndependent_simplexUnitVec {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (simplexUnitVec v) := by
  have hne : ∀ j : Fin d, ‖embedFinSucc d (v j)‖⁻¹ ≠ 0 := fun j ↦
    inv_ne_zero (norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero j))
  have hli := (linearIndependent_embedFinSucc hv).units_smul
    (fun j ↦ (isUnit_iff_ne_zero.mpr (hne j)).unit)
  convert hli using 1; ext j i; simp [simplexUnitVec_def, Units.smul_def]

/-- Gram–Schmidt orthogonal projection coefficients of `simplexUnitVec v j` onto
`span {simplexUnitVec v r : r < j}`. -/
def simplexProjCoeff {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) : Fin j.1 → ℝ :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((Submodule.span ℝ (Set.range (fun r : Fin j.1 ↦
      simplexUnitVec v (Fin.castLE j.2.le r)))).starProjection_apply_mem
      (simplexUnitVec v j)))

/-- Unfolding lemma for `simplexProjCoeff`. -/
theorem simplexProjCoeff_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    simplexProjCoeff v j = Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℝ).mp
      ((Submodule.span ℝ (Set.range (fun r : Fin j.1 ↦
        simplexUnitVec v (Fin.castLE j.2.le r)))).starProjection_apply_mem
        (simplexUnitVec v j))) := rfl

/-- The linear combination of earlier unit directions with coefficients `simplexProjCoeff v j`
equals the orthogonal projection of `simplexUnitVec v j` onto their span. -/
theorem sum_simplexProjCoeff_smul {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∑ r : Fin j.1, simplexProjCoeff v j r • simplexUnitVec v (Fin.castLE j.2.le r) =
      (Submodule.span ℝ (Set.range (fun r : Fin j.1 ↦
        simplexUnitVec v (Fin.castLE j.2.le r)))).starProjection (simplexUnitVec v j) :=
  Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((Submodule.span ℝ (Set.range (fun r : Fin j.1 ↦
      simplexUnitVec v (Fin.castLE j.2.le r)))).starProjection_apply_mem
      (simplexUnitVec v j)))

/-- Orthogonal step radius `‖u_j - proj_j‖` at coordinate `j`. -/
def simplexStepRadius {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  ‖simplexUnitVec v j - (Submodule.span ℝ (Set.range (fun r : Fin j.1 ↦
    simplexUnitVec v (Fin.castLE j.2.le r)))).starProjection (simplexUnitVec v j)‖

/-- Unfolding lemma for `simplexStepRadius`. -/
theorem simplexStepRadius_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    simplexStepRadius v j = ‖simplexUnitVec v j - (Submodule.span ℝ (Set.range (fun r : Fin j.1 ↦
      simplexUnitVec v (Fin.castLE j.2.le r)))).starProjection (simplexUnitVec v j)‖ := rfl

/-- The orthogonal step radius is nonnegative. -/
theorem simplexStepRadius_nonneg {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ simplexStepRadius v j := norm_nonneg _

/-- When `v` is linearly independent, every orthogonal step radius is strictly positive. -/
theorem simplexStepRadius_pos {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) (j : Fin d) : 0 < simplexStepRadius v j := by
  rw [simplexStepRadius_def, norm_pos_iff]; intro hsub
  have hu_mem : simplexUnitVec v j ∈ Submodule.span ℝ
      (Set.range (fun r : Fin j.1 ↦ simplexUnitVec v (Fin.castLE j.2.le r))) := by
    rw [sub_eq_zero.mp hsub]; exact Submodule.starProjection_apply_mem _ _
  have hnot : simplexUnitVec v j ∉
      Submodule.span ℝ (simplexUnitVec v '' {k : Fin d | k ≠ j}) :=
    (linearIndependent_simplexUnitVec hv).notMem_span_image (by simp)
  refine hnot (Submodule.span_mono ?_ hu_mem)
  rintro _ ⟨r, rfl⟩; exact ⟨Fin.castLE j.2.le r, finCastLE_ne_of_lt j r, rfl⟩

/-- Conditional sphere center map `∑ r, β_{j,r} • (‖x r‖⁻¹ • x r)` on `EuclideanSpace`. -/
def simplexCenter {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ r : Fin j.1, simplexProjCoeff v j r • (‖x r‖⁻¹ • x r)

/-- Unfolding lemma for `simplexCenter`. -/
theorem simplexCenter_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) :
    simplexCenter v j x = ∑ r : Fin j.1, simplexProjCoeff v j r • (‖x r‖⁻¹ • x r) := rfl

/-- `simplexCenter v j` is measurable in the prefix `x`. -/
@[fun_prop]
theorem measurable_simplexCenter {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Measurable (simplexCenter v j) := by
  unfold simplexCenter
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  have hnorm : Measurable fun x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖x r‖⁻¹ • x r :=
    (TauCeti.measurable_normalize (E := EuclideanSpace ℝ (Fin (d + 1)))).comp
      (measurable_pi_apply r)
  exact hnorm.const_smul (simplexProjCoeff v j r)

end SimplexGeometry

/-! ### Measurable orthonormal complement frames via Householder reflections -/

section OrthoFrame

private lemma gramSchmidt_castSucc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (x : Fin (j + 1) → E) (r : Fin j) :
    InnerProductSpace.gramSchmidt ℝ (x ∘ Fin.castSucc) r =
      InnerProductSpace.gramSchmidt ℝ x r.castSucc := by
  suffices h : ∀ n (hn : n < j), InnerProductSpace.gramSchmidt ℝ (x ∘ Fin.castSucc) ⟨n, hn⟩ =
      InnerProductSpace.gramSchmidt ℝ x (Fin.castSucc ⟨n, hn⟩) from h r.1 r.2
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rw [InnerProductSpace.gramSchmidt_def, InnerProductSpace.gramSchmidt_def]; congr 1
    have hIio : Finset.Iio (Fin.castSucc (⟨n, hn⟩ : Fin j)) =
        (Finset.Iio (⟨n, hn⟩ : Fin j)).image Fin.castSucc := by
      ext k; simp only [Finset.mem_Iio, Finset.mem_image, Fin.lt_def, Fin.val_castSucc]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk.trans hn⟩, hk, Fin.ext rfl⟩, by rintro ⟨i, hi, rfl⟩; exact hi⟩
    rw [hIio, Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective j hab)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) i.2]; rfl

private lemma gramSchmidtNormed_castSucc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {j : ℕ} (x : Fin (j + 1) → E) (r : Fin j) :
    InnerProductSpace.gramSchmidtNormed ℝ (x ∘ Fin.castSucc) r =
      InnerProductSpace.gramSchmidtNormed ℝ x r.castSucc := by
  simp [InnerProductSpace.gramSchmidtNormed, gramSchmidt_castSucc]

private lemma measurable_gramSchmidtNormed {d j : ℕ} (r : Fin j) :
    Measurable fun x : Fin j → EuclideanSpace ℝ (Fin (d + 1)) ↦
      InnerProductSpace.gramSchmidtNormed ℝ x r := by
  suffices hgs : ∀ n (hn : n < j), Measurable fun x : Fin j → EuclideanSpace ℝ (Fin (d + 1)) ↦
      InnerProductSpace.gramSchmidt ℝ x ⟨n, hn⟩ by
    have h := hgs r.1 r.2; simp only [InnerProductSpace.gramSchmidtNormed]; exact h.norm.inv.smul h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hformula : ∀ x : Fin j → EuclideanSpace ℝ (Fin (d + 1)),
        InnerProductSpace.gramSchmidt ℝ x ⟨n, hn⟩ = x ⟨n, hn⟩ -
          ∑ i ∈ Finset.Iio (⟨n, hn⟩ : Fin j), (⟪InnerProductSpace.gramSchmidt ℝ x i,
            x ⟨n, hn⟩⟫_ℝ / ‖InnerProductSpace.gramSchmidt ℝ x i‖ ^ 2) •
              InnerProductSpace.gramSchmidt ℝ x i := fun x ↦
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ x ⟨n, hn⟩).symm
    simp_rw [hformula]; refine (measurable_pi_apply _).sub (Finset.measurable_sum _ fun i hi ↦ ?_)
    have hi' := ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) i.2
    exact ((continuous_inner.measurable.comp (hi'.prodMk (measurable_pi_apply _))).div
      (hi'.norm.pow_const 2)).smul hi'

/-- Orthonormal frame built by Householder reflections from Gram–Schmidt orthonormalization.
When `LinearIndependent ℝ x`, it sends the first `j` standard basis vectors to the normalized
Gram–Schmidt vectors of `x`, mapping `span {e_r : r < j}` onto `span (Set.range x)` and its
orthogonal complement onto `(span (Set.range x))ᗮ`. -/
def simplexOrthoFrame {d : ℕ} :
    ∀ {j : ℕ}, j ≤ d + 1 → (Fin j → EuclideanSpace ℝ (Fin (d + 1))) →
      EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))
  | 0, _, _ => LinearIsometryEquiv.refl ℝ _
  | j + 1, hj, x =>
    let Q := simplexOrthoFrame (Nat.le_of_lt hj) (x ∘ Fin.castSucc)
    let a := Q (EuclideanSpace.single ⟨j, hj⟩ (1 : ℝ))
    let w := InnerProductSpace.gramSchmidtNormed ℝ x (Fin.last j)
    Q.trans (ℝ ∙ (a - w))ᗮ.reflection

/-- Base case of `simplexOrthoFrame`. -/
@[simp]
theorem simplexOrthoFrame_zero {d : ℕ} (hj : 0 ≤ d + 1)
    (x : Fin 0 → EuclideanSpace ℝ (Fin (d + 1))) :
    simplexOrthoFrame hj x = LinearIsometryEquiv.refl ℝ _ := rfl

/-- Recursive step of `simplexOrthoFrame`. -/
theorem simplexOrthoFrame_succ {d j : ℕ} (hj : j + 1 ≤ d + 1)
    (x : Fin (j + 1) → EuclideanSpace ℝ (Fin (d + 1))) :
    simplexOrthoFrame hj x =
      (simplexOrthoFrame (Nat.le_of_lt hj) (x ∘ Fin.castSucc)).trans
        (ℝ ∙ (simplexOrthoFrame (Nat.le_of_lt hj) (x ∘ Fin.castSucc)
          (EuclideanSpace.single ⟨j, hj⟩ (1 : ℝ)) -
            InnerProductSpace.gramSchmidtNormed ℝ x (Fin.last j)))ᗮ.reflection := rfl

/-- Unfolding lemma for `simplexOrthoFrame` at a vector. -/
theorem simplexOrthoFrame_def {d : ℕ} {j : ℕ} (hj : j ≤ d + 1)
    (x : Fin j → EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    simplexOrthoFrame hj x y = match j, hj, x with
      | 0, _, _ => y
      | j + 1, hj, x =>
        let Q := simplexOrthoFrame (Nat.le_of_lt hj) (x ∘ Fin.castSucc)
        let a := Q (EuclideanSpace.single ⟨j, hj⟩ (1 : ℝ))
        let w := InnerProductSpace.gramSchmidtNormed ℝ x (Fin.last j)
        (ℝ ∙ (a - w))ᗮ.reflection (Q y) := by cases j <;> rfl

/-- When `LinearIndependent ℝ x`, `simplexOrthoFrame` sends each of the first `j` standard basis
vectors to the corresponding normalized Gram–Schmidt vector of `x`. -/
theorem simplexOrthoFrame_single {d : ℕ} :
    ∀ {j : ℕ} (hj : j ≤ d + 1) {x : Fin j → EuclideanSpace ℝ (Fin (d + 1))},
      LinearIndependent ℝ x → ∀ r : Fin j,
        simplexOrthoFrame hj x (EuclideanSpace.single (Fin.castLE hj r) (1 : ℝ)) =
          InnerProductSpace.gramSchmidtNormed ℝ x r
  | 0, _, _, _, r => Fin.elim0 r
  | j + 1, hj, x, hx, r => by
    rw [simplexOrthoFrame_succ, LinearIsometryEquiv.trans_apply]
    have hx' := hx.comp Fin.castSucc (Fin.castSucc_injective j)
    set Q := simplexOrthoFrame (Nat.le_of_lt hj) (x ∘ Fin.castSucc)
    set a := Q (EuclideanSpace.single ⟨j, hj⟩ (1 : ℝ))
    have horth := InnerProductSpace.gramSchmidtNormed_orthonormal hx
    have ha_norm : ‖a‖ = 1 := by simp [a, Q]
    induction r using Fin.lastCases with
    | last =>
      rw [show Fin.castLE hj (Fin.last j) = ⟨j, hj⟩ from Fin.ext rfl]
      exact Submodule.reflection_sub (ha_norm.trans (horth.1 (Fin.last j)).symm)
    | cast r =>
      have ih := simplexOrthoFrame_single (Nat.le_of_lt hj) hx' r
      rw [show Fin.castLE hj r.castSucc = Fin.castLE (Nat.le_of_lt hj) r from Fin.ext rfl,
        ih, gramSchmidtNormed_castSucc]
      refine TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero ?_
      have hne1 : (⟨j, hj⟩ : Fin (d + 1)) ≠ Fin.castLE (Nat.le_of_lt hj) r := fun h ↦ by
        have hval := congrArg Fin.val h; simp only [Fin.val_castLE] at hval; have hr := r.2; omega
      have ha_inner : ⟪a, InnerProductSpace.gramSchmidtNormed ℝ x r.castSucc⟫_ℝ = 0 := by
        rw [← gramSchmidtNormed_castSucc, ← ih]; dsimp only [a]
        rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left,
          EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne1, mul_zero]
      rw [inner_sub_left, ha_inner, horth.2 (Fin.castSucc_lt_last r).ne', sub_zero]

/-- When `LinearIndependent ℝ x`, `simplexOrthoFrame` maps `span {e_r : r < j}` onto
`span (Set.range x)`. -/
theorem simplexOrthoFrame_map_span {d j : ℕ} (hj : j ≤ d + 1)
    {x : Fin j → EuclideanSpace ℝ (Fin (d + 1))} (hx : LinearIndependent ℝ x) :
    (Submodule.span ℝ (Set.range (fun r : Fin j ↦
        EuclideanSpace.single (Fin.castLE hj r) (1 : ℝ)))).map
      (simplexOrthoFrame hj x).toLinearMap = Submodule.span ℝ (Set.range x) := by
  rw [Submodule.map_span]
  have himage : (simplexOrthoFrame hj x).toLinearMap ''
      Set.range (fun r : Fin j ↦ EuclideanSpace.single (Fin.castLE hj r) (1 : ℝ)) =
      Set.range (InnerProductSpace.gramSchmidtNormed ℝ x) := by
    ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr ▸ (simplexOrthoFrame_single hj hx r).symm⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, hr ▸ simplexOrthoFrame_single hj hx r⟩⟩
  rw [himage, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]

/-- When `LinearIndependent ℝ x`, `simplexOrthoFrame` maps `{e_r : r < j}ᗮ` onto
`(span (Set.range x))ᗮ`. -/
theorem simplexOrthoFrame_map_orthogonal {d j : ℕ} (hj : j ≤ d + 1)
    {x : Fin j → EuclideanSpace ℝ (Fin (d + 1))} (hx : LinearIndependent ℝ x) :
    (Submodule.span ℝ (Set.range (fun r : Fin j ↦
        EuclideanSpace.single (Fin.castLE hj r) (1 : ℝ))))ᗮ.map
      (simplexOrthoFrame hj x).toLinearMap = (Submodule.span ℝ (Set.range x))ᗮ := by
  have heq := Submodule.map_orthogonal_equiv (Submodule.span ℝ (Set.range (fun r : Fin j ↦
    EuclideanSpace.single (Fin.castLE hj r) (1 : ℝ)))) (simplexOrthoFrame hj x)
  change _ = _ at heq
  rw [show ((simplexOrthoFrame hj x).toLinearEquiv : _ →ₗ[ℝ] _) =
    (simplexOrthoFrame hj x).toLinearMap from rfl] at heq
  rw [heq, simplexOrthoFrame_map_span hj hx]

/-- Joint measurability of `(x, y) ↦ simplexOrthoFrame hj x y`. -/
theorem measurable_simplexOrthoFrame_apply {d j : ℕ} (hj : j ≤ d + 1) :
    Measurable fun p : (Fin j → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ simplexOrthoFrame hj p.1 p.2 := by
  induction j with
  | zero => simpa using measurable_snd
  | succ j ih =>
    have hcast : Measurable fun p : (Fin (j + 1) → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ (fun r : Fin j ↦ p.1 (Fin.castSucc r), p.2) :=
      (Measurable.of_eval fun r ↦
        (measurable_pi_apply (Fin.castSucc r)).comp measurable_fst).prodMk measurable_snd
    have hcast_e : Measurable fun p : (Fin (j + 1) → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ (fun r : Fin j ↦ p.1 (Fin.castSucc r),
          EuclideanSpace.single (⟨j, hj⟩ : Fin (d + 1)) (1 : ℝ)) :=
      (Measurable.of_eval fun r ↦
        (measurable_pi_apply (Fin.castSucc r)).comp measurable_fst).prodMk measurable_const
    have hQy := (ih (Nat.le_of_lt hj)).comp hcast
    have hc := ((ih (Nat.le_of_lt hj)).comp hcast_e).sub
      ((measurable_gramSchmidtNormed (d := d) (Fin.last j)).comp measurable_fst)
    have hexpr : (fun p : (Fin (j + 1) → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ simplexOrthoFrame hj p.1 p.2) = fun p ↦
          let Q := simplexOrthoFrame (Nat.le_of_lt hj) (p.1 ∘ Fin.castSucc)
          let c := Q (EuclideanSpace.single ⟨j, hj⟩ (1 : ℝ)) -
            InnerProductSpace.gramSchmidtNormed ℝ p.1 (Fin.last j)
          Q p.2 - (2 * (⟪c, Q p.2⟫_ℝ / ‖c‖ ^ 2)) • c := by
      ext p; rw [simplexOrthoFrame_succ, LinearIsometryEquiv.trans_apply,
        TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq]
    rw [hexpr]
    exact hQy.sub (((measurable_const.mul ((continuous_inner.measurable.comp
      (hc.prodMk hQy)).div (hc.norm.pow_const 2)))).smul hc)

/-- For every `y`, the evaluation `x ↦ simplexOrthoFrame hj x y` is measurable. -/
theorem measurable_simplexOrthoFrame {d j : ℕ} (hj : j ≤ d + 1)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    Measurable fun x : Fin j → EuclideanSpace ℝ (Fin (d + 1)) ↦ simplexOrthoFrame hj x y :=
  (measurable_simplexOrthoFrame_apply hj).comp (measurable_id.prodMk measurable_const)

/-- Index embedding shifting `Fin (d + 1 - j)` to the last `d + 1 - j` indices of `Fin (d + 1)`. -/
def finNatAddEmb {d j : ℕ} (hj : j ≤ d + 1) : Fin (d + 1 - j) ↪ Fin (d + 1) where
  toFun i := ⟨j + i.1, by omega⟩
  inj' a b hab := Fin.ext (by have h := congrArg Fin.val hab; simp at h; omega)

/-- Unfolding lemma for `finNatAddEmb`. -/
theorem finNatAddEmb_def {d j : ℕ} (hj : j ≤ d + 1) (i : Fin (d + 1 - j)) :
    finNatAddEmb hj i = ⟨j + i.1, by omega⟩ := rfl

/-- Applying `finNatAddEmb` shifts the index by `j`. -/
@[simp] theorem finNatAddEmb_val {d j : ℕ} (hj : j ≤ d + 1) (i : Fin (d + 1 - j)) :
    (finNatAddEmb hj i).1 = j + i.1 := rfl

/-- Complementary coordinate isometry mapping `EuclideanSpace ℝ (Fin (d + 1 - j))` into the
last `d + 1 - j` coordinates under `simplexOrthoFrame hj x`. -/
def simplexOrthoComp {d j : ℕ} (hj : j ≤ d + 1) (x : Fin j → EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1 - j)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (simplexOrthoFrame hj x).toLinearIsometry.comp
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hj))

/-- Unfolding lemma for `simplexOrthoComp`. -/
theorem simplexOrthoComp_def {d j : ℕ} (hj : j ≤ d + 1)
    (x : Fin j → EuclideanSpace ℝ (Fin (d + 1))) :
    simplexOrthoComp hj x = (simplexOrthoFrame hj x).toLinearIsometry.comp
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hj)) := rfl

/-- Evaluation of `simplexOrthoComp` on a vector `z`. -/
theorem simplexOrthoComp_apply {d j : ℕ} (hj : j ≤ d + 1)
    (x : Fin j → EuclideanSpace ℝ (Fin (d + 1))) (z : EuclideanSpace ℝ (Fin (d + 1 - j))) :
    simplexOrthoComp hj x z =
      simplexOrthoFrame hj x (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hj) z) := rfl

private lemma range_piLpExtendByZero_finNatAddEmb {d j : ℕ} (hj : j ≤ d + 1) :
    LinearMap.range (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hj)).toLinearMap =
      (Submodule.span ℝ (Set.range (fun r : Fin j ↦
        EuclideanSpace.single (Fin.castLE hj r) (1 : ℝ))))ᗮ := by
  ext y; rw [LinearMap.mem_range, Submodule.mem_orthogonal]; constructor
  · rintro ⟨z, rfl⟩ w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, rfl⟩ := hu
      rw [LinearIsometry.coe_toLinearMap, EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul]
      refine LinearIsometry.piLpExtendByZero_apply_eq_zero (fun ⟨i, hi⟩ ↦ ?_) z
      have hval := congrArg Fin.val hi; simp only [finNatAddEmb_val, Fin.val_castLE] at hval
      have hr := r.2; omega
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
  · intro hy; refine ⟨WithLp.toLp 2 fun i ↦ y (finNatAddEmb hj i), ?_⟩
    ext k; rw [LinearIsometry.coe_toLinearMap]
    by_cases hk : k.1 < j
    · have hk_not : k ∉ Set.range (finNatAddEmb hj) := by
        rintro ⟨i, rfl⟩; simp only [finNatAddEmb_val] at hk; omega
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hk_not]
      have hinner := hy (EuclideanSpace.single (Fin.castLE hj ⟨k.1, hk⟩) 1)
        (Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩)
      rw [EuclideanSpace.inner_single_left, show Fin.castLE hj ⟨k.1, hk⟩ = k from Fin.ext rfl]
        at hinner
      simpa using hinner.symm
    · have hik : finNatAddEmb hj ⟨k.1 - j, by omega⟩ = k := Fin.ext (by simp; omega)
      conv_lhs => rw [← hik, LinearIsometry.piLpExtendByZero_apply_apply]
      rw [WithLp.ofLp_toLp, hik]

/-- When `LinearIndependent ℝ x`, the range of `simplexOrthoComp hj x` is the orthogonal
complement of `span (Set.range x)`. -/
theorem range_simplexOrthoComp_eq_orthogonal {d j : ℕ} (hj : j ≤ d + 1)
    {x : Fin j → EuclideanSpace ℝ (Fin (d + 1))} (hx : LinearIndependent ℝ x) :
    LinearMap.range (simplexOrthoComp hj x).toLinearMap = (Submodule.span ℝ (Set.range x))ᗮ := by
  rw [simplexOrthoComp_def, show ((simplexOrthoFrame hj x).toLinearIsometry.comp
      (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hj))).toLinearMap =
      (simplexOrthoFrame hj x).toLinearMap.comp
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hj)).toLinearMap from rfl,
    LinearMap.range_comp, range_piLpExtendByZero_finNatAddEmb hj]
  exact simplexOrthoFrame_map_orthogonal hj hx

/-- Joint measurability of `(x, z) ↦ simplexOrthoComp hj x z`. -/
theorem measurable_simplexOrthoComp_apply {d j : ℕ} (hj : j ≤ d + 1) :
    Measurable fun p : (Fin j → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1 - j)) ↦ simplexOrthoComp hj p.1 p.2 := by
  simp_rw [simplexOrthoComp_apply]
  exact (measurable_simplexOrthoFrame_apply hj).comp
    (measurable_fst.prodMk ((LinearIsometry.continuous _).measurable.comp measurable_snd))

end OrthoFrame

/-! ### Conditional spherical measure and iterated simplex measure -/

section IteratedMeasure

private lemma measurable_snoc_prod {d m : ℕ} :
    Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast r => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply r).comp measurable_fst

private lemma measurable_snoc_left {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin (d + 1))) :
    Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) :=
  measurable_snoc_prod.comp (measurable_const.prodMk measurable_id)

private lemma measurable_map_const_measure {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure β) [SFinite ν]
    {F : α × β → γ} (hF : Measurable F) : Measurable fun a ↦ ν.map (fun b ↦ F (a, b)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hFa : ∀ a, Measurable (fun b ↦ F (a, b)) := fun a ↦
    hF.comp (measurable_const.prodMk measurable_id)
  have hind : Measurable fun p : α × β ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F p) :=
    (measurable_const.indicator hs).comp hF
  have hfun : (fun a ↦ (ν.map (fun b ↦ F (a, b))) s) =
      fun a ↦ ∫⁻ b, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (a, b)) ∂ν := by
    ext1 a; rw [Measure.map_apply (hFa a) hs, ← lintegral_indicator_one (hFa a hs)]
    exact lintegral_congr fun b ↦ by by_cases hb : F (a, b) ∈ s <;> simp [hb]
  rw [hfun]; exact hind.lintegral_prod_right'

/-- Conditional spherical measure at step `j`, obtained by pushing forward the uniform measure on
the unit sphere of `ℝ^{d + 1 - j}` along the affine-isometric map centered at
`simplexCenter v j x` with radius `simplexStepRadius v j` and scale `lam * ‖v j‖`. -/
def condSphereMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (j : Fin d)
    (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - j.1)))).map
    fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦
      (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j x +
        simplexStepRadius v j • simplexOrthoComp (Nat.le_succ_of_le j.2.le) x (z : _))

/-- Unfolding lemma for `condSphereMeasure`. -/
theorem condSphereMeasure_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (j : Fin d) (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) :
    condSphereMeasure v lam j x =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - j.1)))).map
        fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦
          (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j x +
            simplexStepRadius v j • simplexOrthoComp (Nat.le_succ_of_le j.2.le) x (z : _)) := rfl

/-- Each conditional spherical measure `condSphereMeasure v lam j x` is a probability measure. -/
instance isProbabilityMeasure_condSphereMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (j : Fin d) (x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) :
    IsProbabilityMeasure (condSphereMeasure v lam j x) := by
  have hpos : 0 < d + 1 - j.1 := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - j.1))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
  rw [condSphereMeasure_def]; infer_instance

/-- Independence of `condSphereMeasure` from the choice of linear isometry `Q` whose range is
`(span (Set.range x))ᗮ`, when `LinearIndependent ℝ x`. -/
theorem condSphereMeasure_eq_map_of_linearIsometry {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (j : Fin d)
    {x : Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))} (hx : LinearIndependent ℝ x)
    (Q : EuclideanSpace ℝ (Fin (d + 1 - j.1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hQ : LinearMap.range Q.toLinearMap = (Submodule.span ℝ (Set.range x))ᗮ) :
    condSphereMeasure v lam j x =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - j.1)))).map
        fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦
          (lam * ‖embedFinSucc d (v j)‖) •
            (simplexCenter v j x + simplexStepRadius v j • Q (z : _)) := by
  let R₀ := simplexOrthoComp (Nat.le_succ_of_le j.2.le) x
  have hR₀ := range_simplexOrthoComp_eq_orthogonal (Nat.le_succ_of_le j.2.le) hx
  let T := R₀.equivRange.trans
    ((LinearIsometryEquiv.ofEq _ _ (hR₀.trans hQ.symm)).trans Q.equivRange.symm)
  have hQT : ∀ z, Q (T z) = R₀ z := fun z ↦ by
    have hmem : R₀ z ∈ LinearMap.range Q.toLinearMap := hQ ▸ hR₀ ▸ LinearMap.mem_range_self _ z
    have h1 : Q.equivRange (T z) = ⟨R₀ z, hmem⟩ := by
      simp only [T, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
    simpa [Q.equivRange_apply_coe] using congrArg Subtype.val h1
  let f : EuclideanSpace ℝ (Fin (d + 1 - j.1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun w ↦ (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j x + simplexStepRadius v j • Q w)
  have hf_cont : Continuous f := by fun_prop
  let mT : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 :=
    Subtype.map T fun z hz ↦ by simpa using hz
  have hcomp : (fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦ f (mT z : _)) =
      fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦
        (lam * ‖embedFinSucc d (v j)‖) •
          (simplexCenter v j x + simplexStepRadius v j • R₀ (z : _)) := by
    ext1 z; simp [f, mT, hQT]
  rw [condSphereMeasure_def, ← hcomp, show (fun z ↦ f (mT z : _)) = (f ∘ Subtype.val) ∘ mT from rfl,
    ← Measure.map_map (hf_cont.comp continuous_subtype_val).measurable
      (T.continuous.measurable.subtype_map _), T.map_uniformSphereMeasure]
  rfl

private lemma measurable_condSphereMap {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (j : Fin d) :
    Measurable fun p : (Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) ×
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦
      (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j p.1 +
        simplexStepRadius v j • simplexOrthoComp (Nat.le_succ_of_le j.2.le) p.1 (p.2 : _)) :=
  (((measurable_simplexCenter v j).comp measurable_fst).add
    (((measurable_simplexOrthoComp_apply (Nat.le_succ_of_le j.2.le)).comp
      (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd))).const_smul
      (simplexStepRadius v j))).const_smul (lam * ‖embedFinSucc d (v j)‖)

/-- Measurability of `x ↦ condSphereMeasure v lam j x`. -/
@[fun_prop] theorem measurable_condSphereMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (j : Fin d) : Measurable (condSphereMeasure v lam j) := by
  have hpos : 0 < d + 1 - j.1 := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - j.1))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
  exact measurable_map_const_measure (TauCeti.Probability.uniformSphereMeasure _)
    (measurable_condSphereMap v lam j)

private lemma measurable_condSphereMeasure_map_snoc {d m : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (hm : m < d) :
    Measurable fun x : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) := by
  have hpos : 0 < d + 1 - m := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - m))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
  have hΦ := measurable_condSphereMap v lam ⟨m, hm⟩
  have hF := measurable_snoc_prod.comp (measurable_fst.prodMk hΦ)
  have heq : (fun x : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) =
      fun x ↦ (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d + 1 - m)))).map
          (fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
            Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x
              ((lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
                (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
                  simplexOrthoComp (Nat.le_succ_of_le hm.le) x (z : _)))) := by
    ext1 x
    have hstep : Measurable fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
        (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
          (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
            simplexOrthoComp (Nat.le_succ_of_le hm.le) x (z : _)) :=
      (measurable_const.add (((simplexOrthoComp (Nat.le_succ_of_le hm.le)
        x).continuous.measurable.comp continuous_subtype_val.measurable).const_smul
          (simplexStepRadius v ⟨m, hm⟩))).const_smul (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖)
    rw [condSphereMeasure_def, Measure.map_map (measurable_snoc_left x) hstep]; rfl
  rw [heq]; exact measurable_map_const_measure (TauCeti.Probability.uniformSphereMeasure _) hF

/-- Inductive prefix measures constructing `simplexMeasure v lam`. -/
def simplexPrefixMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (m : ℕ) → m ≤ d → Measure (Fin m → EuclideanSpace ℝ (Fin (d + 1)))
  | 0, _ => Measure.dirac Fin.elim0
  | m + 1, hm => (simplexPrefixMeasure v lam m (Nat.le_of_lt hm)).bind fun x ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)

/-- Base case of `simplexPrefixMeasure`. -/
@[simp] theorem simplexPrefixMeasure_zero {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (hm : 0 ≤ d) : simplexPrefixMeasure v lam 0 hm = Measure.dirac Fin.elim0 := rfl

/-- Inductive step of `simplexPrefixMeasure`. -/
theorem simplexPrefixMeasure_succ {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    {m : ℕ} (hm : m + 1 ≤ d) :
    simplexPrefixMeasure v lam (m + 1) hm =
      (simplexPrefixMeasure v lam m (Nat.le_of_lt hm)).bind fun x ↦
        (condSphereMeasure v lam ⟨m, hm⟩ x).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) := rfl

/-- Unfolding lemma for `simplexPrefixMeasure`. -/
theorem simplexPrefixMeasure_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (m : ℕ) → (hm : m ≤ d) → simplexPrefixMeasure v lam m hm = match m, hm with
      | 0, _ => Measure.dirac Fin.elim0
      | m + 1, hm => (simplexPrefixMeasure v lam m (Nat.le_of_lt hm)).bind fun x ↦
          (condSphereMeasure v lam ⟨m, hm⟩ x).map
            (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Iterated spherical simplex measure `σ_{Δ, λ}` on `Fin d → EuclideanSpace ℝ (Fin (d + 1))`. -/
def simplexMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Measure (Fin d → EuclideanSpace ℝ (Fin (d + 1))) := simplexPrefixMeasure v lam d le_rfl

/-- Unfolding lemma for `simplexMeasure`. -/
theorem simplexMeasure_def {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    simplexMeasure v lam = simplexPrefixMeasure v lam d le_rfl := rfl

/-- Every prefix measure `simplexPrefixMeasure v lam m hm` is a probability measure. -/
instance isProbabilityMeasure_simplexPrefixMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (m : ℕ) (hm : m ≤ d) : IsProbabilityMeasure (simplexPrefixMeasure v lam m hm) := by
  induction m with
  | zero => rw [simplexPrefixMeasure_zero]; infer_instance
  | succ m ih =>
    have := ih (Nat.le_of_lt hm); rw [simplexPrefixMeasure_succ]
    exact isProbabilityMeasure_bind (measurable_condSphereMeasure_map_snoc v lam hm).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- The iterated simplex measure `simplexMeasure v lam` is a probability measure. -/
instance isProbabilityMeasure_simplexMeasure {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) : IsProbabilityMeasure (simplexMeasure v lam) :=
  isProbabilityMeasure_simplexPrefixMeasure v lam d le_rfl

private lemma ae_bind_of_measurableSet {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ : α → Measure β} (hκ : AEMeasurable κ μ) {p : β → Prop}
    (hp : MeasurableSet {y | p y}) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), p y) :
    ∀ᵐ y ∂(μ.bind κ), p y := by
  rw [ae_iff]; change (μ.bind κ) {y | p y}ᶜ = 0; rw [Measure.bind_apply hp.compl hκ]
  refine (lintegral_eq_zero_iff' ((Measure.measurable_coe hp.compl).comp_aemeasurable hκ)).mpr ?_
  filter_upwards [h] with x hx; exact ae_iff.mp hx

private lemma ae_map_map_of_forall {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {f : α → β} {g : β → γ} (hf : Measurable f)
    (hg : Measurable g) {s : Set γ} (hs : MeasurableSet s) (h : ∀ a, g (f a) ∈ s) :
    ∀ᵐ c ∂((μ.map f).map g), c ∈ s := by
  rw [ae_iff]; change ((μ.map f).map g) sᶜ = 0
  rw [Measure.map_apply hg hs.compl, Measure.map_apply hf (hg hs.compl),
    show f ⁻¹' (g ⁻¹' sᶜ) = ∅ from Set.eq_empty_of_forall_notMem fun a ha ↦ ha (h a),
    measure_empty]

private lemma linearIndependent_of_inner_eq {E F ι : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : ι → E} {w : ι → F} (hw : LinearIndependent ℝ w)
    (h : ∀ l k : ι, ⟪x l, x k⟫_ℝ = ⟪w l, w k⟫_ℝ) : LinearIndependent ℝ x := by
  have := Fintype.ofFinite ι; rw [Fintype.linearIndependent_iff]; intro c hc
  have hnorm : ‖∑ i, c i • x i‖ ^ 2 = ‖∑ i, c i • w i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, h]
  rw [hc, norm_zero, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hnorm
  exact (Fintype.linearIndependent_iff.mp hw) c hnorm

private lemma linearIndependent_smul_prefix {d m : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) (hm : m ≤ d) :
    LinearIndependent ℝ (fun r : Fin m ↦ lam • v (Fin.castLE hm r)) := by
  have h1 := (hv.comp _ (Fin.castLE_injective hm)).units_smul
    (fun _ ↦ (isUnit_iff_ne_zero.mpr hlam.ne').unit)
  convert h1 using 1; ext r i; simp [Units.smul_def]

private lemma inner_simplexStep_of_gram {d m : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) (hm : m + 1 ≤ d)
    {x : Fin m → EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ∀ l k : Fin m, ⟪x l, x k⟫_ℝ =
      ⟪lam • v (Fin.castLE (Nat.le_of_lt hm) l), lam • v (Fin.castLE (Nat.le_of_lt hm) k)⟫_ℝ)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz_norm : ‖z‖ = 1)
    (hz_orth : z ∈ (Submodule.span ℝ (Set.range x))ᗮ) :
    let j : Fin d := ⟨m, hm⟩
    let y := (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j x + simplexStepRadius v j • z)
    (∀ r : Fin m, ⟪x r, y⟫_ℝ = ⟪lam • v (Fin.castLE (Nat.le_of_lt hm) r), lam • v j⟫_ℝ) ∧
      ‖y‖ ^ 2 = ‖lam • v j‖ ^ 2 := by
  intro j y
  have hli_v := linearIndependent_smul_prefix hv hlam (Nat.le_of_lt hm)
  have hvr_ne : ∀ r : Fin m, x r ≠ 0 := fun r hr ↦ by
    have h0 := hx r r; rw [hr, inner_zero_left, eq_comm, inner_self_eq_zero] at h0
    exact hli_v.ne_zero r h0
  have hnorm_xr : ∀ r : Fin m, ‖x r‖ = lam * ‖v (Fin.castLE (Nat.le_of_lt hm) r)‖ := fun r ↦ by
    have h0 := hx r r; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hlam.le] at h0
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h0
  have hunorm_xr : ∀ r l : Fin m, ⟪‖x r‖⁻¹ • x r, ‖x l‖⁻¹ • x l⟫_ℝ =
      ⟪simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r),
        simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) l)⟫_ℝ := fun r l ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, simplexUnitVec_def, simplexUnitVec_def,
      real_inner_smul_left, real_inner_smul_right, hx r l, hnorm_xr r, hnorm_xr l,
      (embedFinSucc d).norm_map, (embedFinSucc d).norm_map, real_inner_smul_left,
      real_inner_smul_right, embedFinSucc_inner]
    have hr0 : ‖v (Fin.castLE (Nat.le_of_lt hm) r)‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero _)
    have hl0 : ‖v (Fin.castLE (Nat.le_of_lt hm) l)‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero _)
    field_simp [hlam.ne', hr0, hl0]
  set U := Submodule.span ℝ (Set.range (fun r : Fin m ↦
    simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r)))
  set proj := U.starProjection (simplexUnitVec v j)
  have hproj_eq : proj = ∑ r : Fin m,
      simplexProjCoeff v j r • simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r) :=
    (sum_simplexProjCoeff_smul v j).symm
  have hcenter_norm : ‖simplexCenter v j x‖ ^ 2 = ‖proj‖ ^ 2 := by
    rw [simplexCenter_def, hproj_eq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum, inner_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, hunorm_xr r l]
    symm; rw [real_inner_smul_left, real_inner_smul_right]
  have hz_center : ⟪simplexCenter v j x, z⟫_ℝ = 0 := (Submodule.mem_orthogonal _ z).mp hz_orth _
    (Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)))
  have hz_xr : ∀ r : Fin m, ⟪x r, z⟫_ℝ = 0 := fun r ↦
    (Submodule.mem_orthogonal _ z).mp hz_orth _ (Submodule.subset_span ⟨r, rfl⟩)
  have hproj_orth : ⟪proj, simplexUnitVec v j - proj⟫_ℝ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (K := U) (simplexUnitVec v j) proj
      (Submodule.starProjection_apply_mem _ _)
  have hproj_radius_sq : ‖proj‖ ^ 2 + simplexStepRadius v j ^ 2 = 1 := by
    rw [simplexStepRadius_def]
    have hadd : ‖proj + (simplexUnitVec v j - proj)‖ ^ 2 = 1 := by
      simpa using show ‖simplexUnitVec v j‖ ^ 2 = 1 by rw [norm_simplexUnitVec hv j, one_pow]
    rwa [norm_add_sq_real, hproj_orth, mul_zero, add_zero] at hadd
  have hvis_norm : ‖simplexCenter v j x + simplexStepRadius v j • z‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, hz_center, mul_zero, norm_smul, hz_norm, mul_one,
      Real.norm_eq_abs, sq_abs, hcenter_norm]
    linarith
  refine ⟨fun r ↦ ?_, ?_⟩
  · have hxr_proj : ⟪simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r), proj⟫_ℝ =
        ⟪simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r), simplexUnitVec v j⟫_ℝ := by
      have h0 := Submodule.sub_starProjection_mem_orthogonal (K := U) (simplexUnitVec v j) _
        (Submodule.subset_span ⟨r, rfl⟩)
      linarith [inner_sub_right (𝕜 := ℝ) (simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r))
        (simplexUnitVec v j) proj]
    have hxr_center : ⟪‖x r‖⁻¹ • x r, simplexCenter v j x⟫_ℝ =
        ⟪simplexUnitVec v (Fin.castLE (Nat.le_of_lt hm) r), simplexUnitVec v j⟫_ℝ := by
      rw [← hxr_proj, simplexCenter_def, hproj_eq, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_right]; conv_rhs => rw [real_inner_smul_right]
      rw [← hunorm_xr r l, real_inner_smul_right]
    have hxy : ⟪x r, y⟫_ℝ = (lam * ‖embedFinSucc d (v j)‖) * ‖x r‖ *
        ⟪‖x r‖⁻¹ • x r, simplexCenter v j x + simplexStepRadius v j • z⟫_ℝ := by
      simp only [y, real_inner_smul_right, real_inner_smul_left]
      have hnr : ‖x r‖ ≠ 0 := norm_ne_zero_iff.mpr (hvr_ne r); field_simp [hnr]
    rw [hxy, inner_add_right, real_inner_smul_right, hxr_center, real_inner_smul_left, hz_xr r,
      mul_zero, mul_zero, add_zero, hnorm_xr r, (embedFinSucc d).norm_map, simplexUnitVec_def,
      simplexUnitVec_def, (embedFinSucc d).norm_map, (embedFinSucc d).norm_map,
      real_inner_smul_left, real_inner_smul_right, embedFinSucc_inner, real_inner_smul_left,
      real_inner_smul_right]
    have hr0 : ‖v (Fin.castLE (Nat.le_of_lt hm) r)‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero _)
    have hj0 : ‖v j‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.ne_zero j)
    field_simp [hr0, hj0]
  · rw [norm_smul, mul_pow, hvis_norm, mul_one, Real.norm_of_nonneg (by positivity),
      (embedFinSucc d).norm_map, norm_smul, Real.norm_of_nonneg hlam.le]

/-- Almost every prefix `x` under `simplexPrefixMeasure v lam m hm` has the exact Gram matrix
of `lam • v` on the first `m` coordinates. -/
theorem ae_inner_simplexPrefixMeasure {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (hm : m ≤ d) :
    ∀ᵐ x ∂simplexPrefixMeasure v lam m hm,
      ∀ l k : Fin m, ⟪x l, x k⟫_ℝ =
        ⟪lam • v (Fin.castLE hm l), lam • v (Fin.castLE hm k)⟫_ℝ := by
  induction m with
  | zero => filter_upwards with x l; exact Fin.elim0 l
  | succ m ih =>
    rw [simplexPrefixMeasure_succ]
    let S : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) :=
      {y | ∀ l k : Fin (m + 1), ⟪y l, y k⟫_ℝ =
        ⟪lam • v (Fin.castLE hm l), lam • v (Fin.castLE hm k)⟫_ℝ}
    have hset : MeasurableSet S := by
      change MeasurableSet {y : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)) | _}
      rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun l ↦ ?_
      rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
        (continuous_inner.measurable.comp ((measurable_pi_apply l).prodMk (measurable_pi_apply k)))
        measurable_const
    refine ae_bind_of_measurableSet
      (measurable_condSphereMeasure_map_snoc v lam hm).aemeasurable hset ?_
    filter_upwards [ih (Nat.le_of_lt hm)] with x hx
    have hx_li : LinearIndependent ℝ x :=
      linearIndependent_of_inner_eq (linearIndependent_smul_prefix hv hlam (Nat.le_of_lt hm)) hx
    have hm1 : m ≤ d + 1 := Nat.le_succ_of_le (Nat.le_of_lt hm)
    have hstep_meas : Measurable fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
        (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
          (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
            simplexOrthoComp (Nat.le_succ_of_le (⟨m, hm⟩ : Fin d).2.le) x (z : _)) :=
      (measurable_const.add (((simplexOrthoComp (Nat.le_succ_of_le (⟨m, hm⟩ : Fin d).2.le)
        x).continuous.measurable.comp continuous_subtype_val.measurable).const_smul
          (simplexStepRadius v ⟨m, hm⟩))).const_smul (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖)
    rw [condSphereMeasure_def]
    refine ae_map_map_of_forall hstep_meas (measurable_snoc_left x) hset fun z ↦ ?_
    have hz_norm : ‖simplexOrthoComp hm1 x (z : _)‖ = 1 := by
      rw [LinearIsometry.norm_map, mem_sphere_zero_iff_norm.mp z.2]
    have hz_orth : simplexOrthoComp hm1 x (z : _) ∈ (Submodule.span ℝ (Set.range x))ᗮ := by
      rw [← range_simplexOrthoComp_eq_orthogonal hm1 hx_li]
      exact LinearMap.mem_range_self _ (z : EuclideanSpace ℝ (Fin (d + 1 - m)))
    obtain ⟨hcross, hself⟩ := inner_simplexStep_of_gram hv hlam hm hx hz_norm hz_orth
    intro l k
    induction l using Fin.lastCases <;> induction k using Fin.lastCases
    · simp only [Fin.snoc_last]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      exact hself
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [real_inner_comm, real_inner_comm (lam • v _)]; exact hcross _
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hcross _
    · simp only [Fin.snoc_castSucc]; exact hx _ _

/-- Almost every prefix `x` under `simplexPrefixMeasure v lam m hm` is linearly independent. -/
theorem ae_linearIndependent_simplexPrefixMeasure {d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (hm : m ≤ d) :
    ∀ᵐ x ∂simplexPrefixMeasure v lam m hm, LinearIndependent ℝ x := by
  filter_upwards [ae_inner_simplexPrefixMeasure hv hlam m hm] with x hx
  exact linearIndependent_of_inner_eq (linearIndependent_smul_prefix hv hlam hm) hx

/-- Almost every tuple `y` under `simplexMeasure v lam` has the same Gram matrix as `lam • v`. -/
theorem ae_inner_simplexMeasure {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ y ∂simplexMeasure v lam, ∀ l m : Fin d, ⟪y l, y m⟫_ℝ = ⟪lam • v l, lam • v m⟫_ℝ := by
  rw [simplexMeasure_def]
  filter_upwards [ae_inner_simplexPrefixMeasure hv hlam d le_rfl] with y hy l m; exact hy l m

/-- Almost every tuple `y` under `simplexMeasure v lam` is linearly independent. -/
theorem ae_linearIndependent_simplexMeasure {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ y ∂simplexMeasure v lam, LinearIndependent ℝ y := by
  rw [simplexMeasure_def]; exact ae_linearIndependent_simplexPrefixMeasure hv hlam d le_rfl

private lemma ae_zero_simplexPrefixMeasure_zero {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (m : ℕ) (hm : m ≤ d) :
    ∀ᵐ x ∂simplexPrefixMeasure v 0 m hm, x = 0 := by
  induction m with
  | zero => filter_upwards with x; exact Subsingleton.elim x 0
  | succ m ih =>
    rw [simplexPrefixMeasure_succ]
    have hset : MeasurableSet ({0} : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)))) :=
      measurableSet_singleton 0
    refine ae_bind_of_measurableSet (measurable_condSphereMeasure_map_snoc v 0 hm).aemeasurable
      hset ?_
    filter_upwards [ih (Nat.le_of_lt hm)] with x hx; subst hx
    have hpos : 0 < d + 1 - m := by omega
    have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - m))) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
    have hdir : condSphereMeasure v 0 ⟨m, hm⟩ 0 = Measure.dirac 0 := by
      rw [condSphereMeasure_def, show (fun z : sphere
          (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦ (0 * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
            (simplexCenter v ⟨m, hm⟩ 0 + simplexStepRadius v ⟨m, hm⟩ •
              simplexOrthoComp (Nat.le_succ_of_le (Nat.le_of_lt hm)) 0 (z : _))) =
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin (d + 1))) by ext1 z; simp]
      rw [Measure.map_const, measure_univ, one_smul]
    have hsnoc0 : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1)))
        (0 : Fin m → EuclideanSpace ℝ (Fin (d + 1))) 0 = 0 := by
      ext i; induction i using Fin.lastCases <;> simp
    rw [hdir, Measure.map_dirac' (measurable_snoc_left 0), hsnoc0, ae_dirac_iff hset]

/-- Almost every tuple `y` under `simplexMeasure v lam` satisfies `‖y r‖ = |lam| * ‖v r‖` for
all `r : Fin d` (assuming `0 ≤ lam` and `LinearIndependent ℝ v`). -/
theorem ae_norm_simplexMeasure {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ y ∂simplexMeasure v lam, ∀ r : Fin d, ‖y r‖ = |lam| * ‖v r‖ := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [simplexMeasure_def]
    filter_upwards [ae_zero_simplexPrefixMeasure_zero v d le_rfl] with y hy r; simp [hy]
  · filter_upwards [ae_inner_simplexMeasure hv hpos] with y hy r
    have hsq := hy r r
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Uniform diameter bound: there exists `C > 0` (depending only on `v`) such that for every
`lam > 0`, almost every `y` under `simplexMeasure v lam` satisfies `‖y‖ ≤ lam * C` and
`∀ r, ‖y r‖ ≤ lam * C`. -/
theorem ae_norm_le_diameter_simplexMeasure {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ lam > 0, ∀ᵐ y ∂simplexMeasure v lam,
      ‖y‖ ≤ lam * C ∧ ∀ r : Fin d, ‖y r‖ ≤ lam * C := by
  refine ⟨1 + ∑ r : Fin d, ‖v r‖, by positivity, fun lam hlam ↦ ?_⟩
  filter_upwards [ae_norm_simplexMeasure hv hlam.le] with y hy
  have hr : ∀ r : Fin d, ‖y r‖ ≤ lam * (1 + ∑ s : Fin d, ‖v s‖) := fun r ↦ by
    rw [hy r, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun s _ ↦ norm_nonneg (v s))
      (Finset.mem_univ r)).trans (le_add_of_nonneg_left zero_le_one)) hlam.le
  exact ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr hr, hr⟩

end IteratedMeasure

/-! ### Haar measure on `O(d + 1)` equivalence and permutation symmetry -/

section HaarEquivalence

/-- Normalized Haar probability measure on the orthogonal group `O(m)`. -/
def probOrthogonalGroupMeasure (m : ℕ) : Measure (Matrix.orthogonalGroup (Fin m) ℝ) :=
  (TauCeti.orthogonalGroupMeasure m Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure m

/-- Unfolding lemma for `probOrthogonalGroupMeasure`. -/
theorem probOrthogonalGroupMeasure_def (m : ℕ) :
    probOrthogonalGroupMeasure m =
      (TauCeti.orthogonalGroupMeasure m Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure m := rfl

private lemma orthogonalGroupMeasure_univ_ne_zero (m : ℕ) :
    TauCeti.orthogonalGroupMeasure m Set.univ ≠ 0 := by
  have hpos := TauCeti.orthogonalGroupVolume_pos m
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, ENNReal.toReal_pos_iff] at hpos
  exact hpos.1.ne'

private lemma orthogonalGroupMeasure_univ_ne_top (m : ℕ) :
    TauCeti.orthogonalGroupMeasure m Set.univ ≠ ⊤ := measure_ne_top _ _

/-- The normalized orthogonal group measure `probOrthogonalGroupMeasure m` is a probability
measure. -/
instance isProbabilityMeasure_probOrthogonalGroupMeasure (m : ℕ) :
    IsProbabilityMeasure (probOrthogonalGroupMeasure m) where
  measure_univ := by
    rw [probOrthogonalGroupMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero m)
      (orthogonalGroupMeasure_univ_ne_top m)

/-- The normalized orthogonal group measure `probOrthogonalGroupMeasure m` is left invariant. -/
instance isMulLeftInvariant_probOrthogonalGroupMeasure (m : ℕ) :
    (probOrthogonalGroupMeasure m).IsMulLeftInvariant := by
  rw [probOrthogonalGroupMeasure_def]; infer_instance

/-- The normalized orthogonal group measure `probOrthogonalGroupMeasure m` is a Haar measure. -/
instance isHaarMeasure_probOrthogonalGroupMeasure (m : ℕ) :
    (probOrthogonalGroupMeasure m).IsHaarMeasure := by
  rw [probOrthogonalGroupMeasure_def]
  exact Measure.IsHaarMeasure.smul (TauCeti.orthogonalGroupMeasure m)
    (ENNReal.inv_ne_zero.mpr (orthogonalGroupMeasure_univ_ne_top m))
    (ENNReal.inv_ne_top.mpr (orthogonalGroupMeasure_univ_ne_zero m))

/-- By compactness of `O(m)`, `probOrthogonalGroupMeasure m` is also right invariant. -/
instance isMulRightInvariant_probOrthogonalGroupMeasure (m : ℕ) :
    (probOrthogonalGroupMeasure m).IsMulRightInvariant := by
  have _ : CompactSpace (Matrix.orthogonalGroup (Fin m) ℝ) := inferInstance
  exact Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _

private lemma map_toLinearIsometryEquiv_sphere_probOrthogonalGroupMeasure
    {n : ℕ} (hn : 0 < n) (z₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (probOrthogonalGroupMeasure n).map
      (fun k : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv k (z₀ : _), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            mem_sphere_zero_iff_norm.mp z₀.2]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlast : (probOrthogonalGroupMeasure (k' + 1)).map (TauCeti.orthogonalGroupLastColumn k') =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (k' + 1))) := by
    rw [probOrthogonalGroupMeasure_def, Measure.map_smul,
      TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure k',
      TauCeti.orthogonalGroupMeasure_univ_succ k', smul_smul]
    · have hS0 : (volume : Measure (EuclideanSpace ℝ (Fin (k' + 1)))).toSphere Set.univ ≠ 0 :=
        Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
      rw [ENNReal.mul_inv (Or.inl hS0) (Or.inl (measure_ne_top _ _)), mul_assoc,
        ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero k')
          (orthogonalGroupMeasure_univ_ne_top k'),
        mul_one, TauCeti.Probability.uniformSphereMeasure_def]
    · exact (TauCeti.continuous_orthogonalGroupLastColumn k').measurable.aemeasurable
  obtain ⟨h₀, hh₀⟩ := TauCeti.orthogonalGroupLastColumn_surjective k' z₀
  have hcomp : (fun k : Matrix.orthogonalGroup (Fin (k' + 1)) ℝ ↦
      (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv k (z₀ : _), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.mp z₀.2]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (k' + 1))) 1)) =
      TauCeti.orthogonalGroupLastColumn k' ∘ (· * h₀) := by
    ext k i
    have hhz : (z₀ : EuclideanSpace ℝ (Fin (k' + 1))) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv h₀ (EuclideanSpace.single (Fin.last k') 1) := by
      rw [← hh₀, TauCeti.coe_orthogonalGroupLastColumn]
    simp only [Function.comp_apply, TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hhz]
  have hmul : Measurable (fun k : Matrix.orthogonalGroup (Fin (k' + 1)) ℝ ↦ k * h₀) :=
    Measurable.subtype_mk ((measurable_subtype_coe.comp measurable_id).mul measurable_const)
  rw [hcomp, ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn k').measurable hmul,
    map_mul_right_eq_self (probOrthogonalGroupMeasure (k' + 1)) h₀, hlast]

private def tailCoord {d m : ℕ} (hm : m ≤ d + 1) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1 - m)) where
  toFun y := WithLp.toLp 2 (fun s ↦ y (finNatAddEmb hm s))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma tailCoord_apply {d m : ℕ} (hm : m ≤ d + 1)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (s : Fin (d + 1 - m)) :
    tailCoord hm y s = y (finNatAddEmb hm s) := rfl

private lemma tailCoord_extend {d m : ℕ} (hm : m ≤ d + 1) (z : EuclideanSpace ℝ (Fin (d + 1 - m))) :
    tailCoord hm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm) z) = z := by
  ext s; rw [tailCoord_apply, LinearIsometry.piLpExtendByZero_apply_apply]

private lemma inner_sub_extend_tailCoord {d m : ℕ} (hm : m ≤ d + 1)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (w : EuclideanSpace ℝ (Fin (d + 1 - m))) :
    ⟪y - LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm) (tailCoord hm y),
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm) w⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ Set.range (finNatAddEmb hm)
  · obtain ⟨s, rfl⟩ := hi
    simp only [PiLp.sub_apply, LinearIsometry.piLpExtendByZero_apply_apply, tailCoord_apply,
      sub_self, inner_zero_left]
  · simp [LinearIsometry.piLpExtendByZero_apply_eq_zero hi]

private def blockTailFun {d m : ℕ} (hm : m ≤ d + 1)
    (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.id + ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm)).toLinearMap.comp
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv k).toLinearEquiv.toLinearMap -
      LinearMap.id)).comp (tailCoord hm)

private lemma blockTailFun_comp {d m : ℕ} (hm : m ≤ d + 1)
    (k₁ k₂ : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    blockTailFun hm k₁ (blockTailFun hm k₂ y) = blockTailFun hm (k₁ * k₂) y := by
  ext i; simp only [blockTailFun, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearIsometry.coe_toLinearMap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, map_add, tailCoord_extend,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, PiLp.add_apply, PiLp.sub_apply, map_sub]
  ring

private def blockTailLIE {d m : ℕ} (hm : m ≤ d + 1)
    (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toLinearMap := blockTailFun hm k
  invFun := blockTailFun hm k⁻¹
  left_inv y := by
    change blockTailFun hm k⁻¹ (blockTailFun hm k y) = y
    rw [blockTailFun_comp, inv_mul_cancel]; simp [blockTailFun]
  right_inv y := by
    change blockTailFun hm k (blockTailFun hm k⁻¹ y) = y
    rw [blockTailFun_comp, mul_inv_cancel]; simp [blockTailFun]
  norm_map' y := by
    let ext := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm)
    let y₀ := y - ext (tailCoord hm y)
    have hy : blockTailFun hm k y =
        y₀ + ext (Matrix.UnitaryGroup.toLinearIsometryEquiv k (tailCoord hm y)) := by
      simp only [blockTailFun, y₀, ext, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.sub_apply, LinearIsometry.coe_toLinearMap,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, map_sub]; abel
    change ‖blockTailFun hm k y‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hy, norm_add_sq_real]
    conv_rhs => rw [show y = y₀ + ext (tailCoord hm y) by simp [y₀], norm_add_sq_real]
    rw [inner_sub_extend_tailCoord hm y, inner_sub_extend_tailCoord hm y, ext.norm_map,
      ext.norm_map, LinearIsometryEquiv.norm_map]

private lemma blockTailLIE_apply_castLE {d m : ℕ} (hm : m ≤ d + 1)
    (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) (r : Fin m) :
    blockTailLIE hm k (EuclideanSpace.single (Fin.castLE hm r) (1 : ℝ)) =
      EuclideanSpace.single (Fin.castLE hm r) (1 : ℝ) := by
  have ht : tailCoord hm (EuclideanSpace.single (Fin.castLE hm r) (1 : ℝ)) = 0 := by
    ext s; have hne : finNatAddEmb hm s ≠ Fin.castLE hm r := fun h ↦ by
      have hval := congrArg Fin.val h; simp at hval; have hr := r.2; omega
    simp [tailCoord_apply, EuclideanSpace.single, hne]
  change blockTailFun hm k _ = _; simp [blockTailFun, ht]

private lemma blockTailLIE_apply_extend {d m : ℕ} (hm : m ≤ d + 1)
    (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) (z : EuclideanSpace ℝ (Fin (d + 1 - m))) :
    blockTailLIE hm k (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm) z) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm)
        (Matrix.UnitaryGroup.toLinearIsometryEquiv k z) := by
  change blockTailFun hm k _ = _
  simp only [blockTailFun, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearIsometry.coe_toLinearMap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, tailCoord_extend, map_sub]; abel

private def orthoMatrixOfLIE {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis e.toLinearEquiv,
    e.toMatrix_mem_unitaryGroup _ _⟩

private lemma toLinearIsometryEquiv_orthoMatrixOfLIE {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (orthoMatrixOfLIE e) = e := by
  ext x i
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (e.toLinearEquiv : _ →ₗ[ℝ] _) x) i
  have hrepr : ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr x) = x.ofLp := by ext j; simp
  rw [hrepr] at h; simpa [orthoMatrixOfLIE] using h

private def stabEmbed {d m : ℕ} (hm1 : m ≤ d + 1) (hm : m ≤ d)
    (v : Fin d → EuclideanSpace ℝ (Fin d))
    (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) :
    Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
  let Q₀ := simplexOrthoFrame hm1 (simplexUnitVec v ∘ Fin.castLE hm)
  orthoMatrixOfLIE (Q₀.symm.trans ((blockTailLIE hm1 k).trans Q₀))

private lemma measurable_unitaryApply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    Measurable fun k : Matrix.orthogonalGroup (Fin n) ℝ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv k z := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact ((PiLp.continuous_toLp 2 _).comp
    (continuous_subtype_val.matrix_mulVec continuous_const)).measurable

private lemma measurable_stabEmbed {d m : ℕ} (hm1 : m ≤ d + 1) (hm : m ≤ d)
    (v : Fin d → EuclideanSpace ℝ (Fin d)) : Measurable (stabEmbed hm1 hm v) := by
  let Q₀ := simplexOrthoFrame hm1 (simplexUnitVec v ∘ Fin.castLE hm)
  refine Measurable.subtype_mk (Measurable.of_eval_matrix
    (fun k ↦ (stabEmbed hm1 hm v k : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) fun a b ↦ ?_)
  have hentry : (fun k ↦ (stabEmbed hm1 hm v k : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) a b) =
      fun k ↦ Q₀ (blockTailLIE hm1 k (Q₀.symm (EuclideanSpace.single b 1))) a := funext fun k ↦ by
    change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
      ((Q₀.symm.trans ((blockTailLIE hm1 k).trans Q₀)).toLinearEquiv : _ →ₗ[ℝ] _) a b = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]; rfl
  rw [hentry]
  have hbt : ∀ y, Measurable fun k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ ↦
      blockTailLIE hm1 k y := fun y ↦ by
    change Measurable fun k ↦ blockTailFun hm1 k y
    simp only [blockTailFun, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearIsometry.coe_toLinearMap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, map_sub]
    exact measurable_const.add (((LinearIsometry.continuous _).measurable.comp
      (measurable_unitaryApply _)).sub measurable_const)
  exact ((PiLp.continuous_apply 2 _ a).comp Q₀.continuous).measurable.comp (hbt _)

private lemma toLinearIsometryEquiv_stabEmbed_fix {d m : ℕ} (hm1 : m ≤ d + 1) (hm : m ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ) (r : Fin m) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (stabEmbed hm1 hm v k)
        (embedFinSucc d (v (Fin.castLE hm r))) = embedFinSucc d (v (Fin.castLE hm r)) := by
  let u_prefix := simplexUnitVec v ∘ Fin.castLE hm
  have hu_li := (linearIndependent_simplexUnitVec hv).comp _ (Fin.castLE_injective hm)
  let Q₀ := simplexOrthoFrame hm1 u_prefix
  have hfix_U : ∀ w ∈ Submodule.span ℝ (Set.range u_prefix),
      Matrix.UnitaryGroup.toLinearIsometryEquiv (stabEmbed hm1 hm v k) w = w := by
    intro w hw
    have hw_mem : Q₀.symm w ∈ Submodule.span ℝ (Set.range (fun r : Fin m ↦
        EuclideanSpace.single (Fin.castLE hm1 r) (1 : ℝ))) := by
      have hmap := simplexOrthoFrame_map_span hm1 hu_li
      rw [← hmap, Submodule.mem_map] at hw; obtain ⟨y, hy, hyw⟩ := hw
      rwa [show Q₀.symm w = y from Q₀.injective (by simpa [Q₀] using hyw.symm)]
    have hfix_span : ∀ y ∈ Submodule.span ℝ (Set.range (fun r : Fin m ↦
        EuclideanSpace.single (Fin.castLE hm1 r) (1 : ℝ))), blockTailLIE hm1 k y = y := by
      intro y hy; induction hy using Submodule.span_induction with
      | mem u hu => obtain ⟨s, rfl⟩ := hu; exact blockTailLIE_apply_castLE hm1 k s
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add, ha, hb]
      | smul c _ _ ha => rw [map_smul, ha]
    rw [stabEmbed, toLinearIsometryEquiv_orthoMatrixOfLIE, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply, hfix_span _ hw_mem, LinearIsometryEquiv.apply_symm_apply]
  have hvne : ‖embedFinSucc d (v (Fin.castLE hm r))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero _)
  refine hfix_U _ ?_; rw [← smul_inv_smul₀ hvne (embedFinSucc d (v (Fin.castLE hm r)))]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

private lemma toLinearIsometryEquiv_stabEmbed_comp {d m : ℕ} (hm1 : m ≤ d + 1) (hm : m ≤ d)
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1 - m))) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (stabEmbed hm1 hm v k)
        (simplexOrthoComp hm1 (simplexUnitVec v ∘ Fin.castLE hm) z) =
      simplexOrthoComp hm1 (simplexUnitVec v ∘ Fin.castLE hm)
        (Matrix.UnitaryGroup.toLinearIsometryEquiv k z) := by
  let u_prefix := simplexUnitVec v ∘ Fin.castLE hm
  let Q₀ := simplexOrthoFrame hm1 u_prefix
  have h1 : Q₀.symm (simplexOrthoComp hm1 u_prefix z) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (finNatAddEmb hm1) z := by
    apply Q₀.injective; rw [LinearIsometryEquiv.apply_symm_apply, simplexOrthoComp_apply]
  rw [stabEmbed, toLinearIsometryEquiv_orthoMatrixOfLIE, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, h1, blockTailLIE_apply_extend]; rfl

private lemma map_prod_stabEmbed {d m : ℕ} (hm1 : m ≤ d + 1) (hm : m ≤ d)
    (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    ((probOrthogonalGroupMeasure (d + 1)).prod (probOrthogonalGroupMeasure (d + 1 - m))).map
      (fun p ↦ p.1 * stabEmbed hm1 hm v p.2) = probOrthogonalGroupMeasure (d + 1) := by
  let μ := probOrthogonalGroupMeasure (d + 1)
  let ν := probOrthogonalGroupMeasure (d + 1 - m)
  let multMap : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ×
      Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ → Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
    fun p ↦ p.1 * stabEmbed hm1 hm v p.2
  have hmult : Measurable multMap := Measurable.subtype_mk
    ((measurable_subtype_coe.comp measurable_fst).mul
      ((measurable_subtype_coe.comp (measurable_stabEmbed hm1 hm v)).comp measurable_snd))
  ext s hs
  rw [Measure.map_apply hmult hs, ← lintegral_indicator_one (hmult hs),
    lintegral_prod_symm' _ (measurable_one.indicator (hmult hs))]
  change ∫⁻ k, ∫⁻ g, (multMap ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (g, k) ∂μ ∂ν = μ s
  have hslice : ∀ k, ∫⁻ g, (multMap ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (g, k) ∂μ = μ s :=
    fun k ↦ by
      have hpre : (fun g ↦ (multMap ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (g, k)) =
          ((· * stabEmbed hm1 hm v k) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by ext1 g; rfl
      have hmk : Measurable (fun g ↦ g * stabEmbed hm1 hm v k) :=
        Measurable.subtype_mk (measurable_subtype_coe.mul measurable_const)
      rw [hpre, lintegral_indicator (hmk hs), setLIntegral_const, one_mul,
        ← Measure.map_apply hmk hs, map_mul_right_eq_self μ (stabEmbed hm1 hm v k)]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

private def orthAct {d n : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (hn : n ≤ d) (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) (r : Fin n) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  lam • Matrix.UnitaryGroup.toLinearIsometryEquiv g (embedFinSucc d (v (Fin.castLE hn r)))

private lemma measurable_orthAct {d n : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (hn : n ≤ d) : Measurable (orthAct v lam hn) :=
  Measurable.of_eval fun r ↦
    (measurable_unitaryApply (embedFinSucc d (v (Fin.castLE hn r)))).const_smul lam

private lemma range_comp_stabStep {d m : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) (hm : m + 1 ≤ d)
    (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    let hm_le : m ≤ d := Nat.le_of_lt hm
    let hm1 : m ≤ d + 1 := hm_le.trans (Nat.le_succ d)
    let Lg := (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearIsometry.comp
      (simplexOrthoComp hm1 (simplexUnitVec v ∘ Fin.castLE hm_le))
    LinearMap.range Lg.toLinearMap =
      (Submodule.span ℝ (Set.range (orthAct v lam hm_le g)))ᗮ := by
  intro hm_le hm1 Lg
  let u_prefix := simplexUnitVec v ∘ Fin.castLE hm_le
  have hu_li := (linearIndependent_simplexUnitVec hv).comp _ (Fin.castLE_injective hm_le)
  have hR_range := range_simplexOrthoComp_eq_orthogonal hm1 hu_li
  rw [show Lg.toLinearMap = (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearMap.comp
      (simplexOrthoComp hm1 u_prefix).toLinearMap from rfl, LinearMap.range_comp, hR_range]
  have hspan_Φ : Submodule.span ℝ (Set.range (orthAct v lam hm_le g)) =
      (Submodule.span ℝ (Set.range u_prefix)).map
        (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨r, rfl⟩
      have hvne : ‖embedFinSucc d (v (Fin.castLE hm_le r))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero _)
      refine ⟨lam • embedFinSucc d (v (Fin.castLE hm_le r)), ?_, by simp [orthAct]⟩
      rw [show lam • embedFinSucc d (v (Fin.castLE hm_le r)) =
          (lam * ‖embedFinSucc d (v (Fin.castLE hm_le r))‖) • u_prefix r by
        simp only [u_prefix, Function.comp_apply, simplexUnitVec_def, smul_smul, mul_assoc,
          mul_inv_cancel₀ hvne, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.map_span]; refine Submodule.span_le.mpr ?_; rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      have hvne : ‖embedFinSucc d (v (Fin.castLE hm_le r))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero _)
      have hinv : (Matrix.UnitaryGroup.toLinearIsometryEquiv g) (u_prefix r) =
          (lam * ‖embedFinSucc d (v (Fin.castLE hm_le r))‖)⁻¹ • orthAct v lam hm_le g r := by
        simp only [u_prefix, Function.comp_apply, simplexUnitVec_def, orthAct, map_smul, smul_smul]
        congr 1; field_simp [hlam.ne', hvne]
      change (Matrix.UnitaryGroup.toLinearIsometryEquiv g) (u_prefix r) ∈ _
      rw [hinv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [hspan_Φ]
  exact Submodule.map_orthogonal_equiv _ (Matrix.UnitaryGroup.toLinearIsometryEquiv g)

private lemma map_stabEmbed_step {d m : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) (hm : m + 1 ≤ d)
    (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    let hm_le : m ≤ d := Nat.le_of_lt hm
    let hm1 : m ≤ d + 1 := hm_le.trans (Nat.le_succ d)
    (probOrthogonalGroupMeasure (d + 1 - m)).map
        (fun k ↦ orthAct v lam hm (g * stabEmbed hm1 hm_le v k)) =
      (condSphereMeasure v lam ⟨m, hm⟩ (orthAct v lam hm_le g)).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) (orthAct v lam hm_le g)) := by
  intro hm_le hm1
  set j : Fin d := ⟨m, hm⟩
  let u_prefix := simplexUnitVec v ∘ Fin.castLE hm_le
  have hu_li := (linearIndependent_simplexUnitVec hv).comp _ (Fin.castLE_injective hm_le)
  let U := Submodule.span ℝ (Set.range u_prefix)
  have hU_eq : U = Submodule.span ℝ (Set.range (fun r : Fin m ↦
      simplexUnitVec v (Fin.castLE j.2.le r))) := rfl
  let proj := U.starProjection (simplexUnitVec v j)
  let r_step := simplexStepRadius v j
  have hr_pos : 0 < r_step := simplexStepRadius_pos hv j
  let n_m := r_step⁻¹ • (simplexUnitVec v j - proj)
  have hn_norm : ‖n_m‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      show ‖simplexUnitVec v j - proj‖ = r_step from rfl, inv_mul_cancel₀ hr_pos.ne']
  have hn_orth : n_m ∈ Uᗮ := Submodule.smul_mem _ _
    ((Submodule.mem_orthogonal U _).mpr (Submodule.sub_starProjection_mem_orthogonal _))
  let R_prefix := simplexOrthoComp hm1 u_prefix
  have hR_range := range_simplexOrthoComp_eq_orthogonal hm1 hu_li
  obtain ⟨z₀_vec, hz₀_eq⟩ := LinearMap.mem_range.mp (hR_range.symm ▸ hn_orth)
  have hz₀_norm : ‖z₀_vec‖ = 1 := by
    have h1 : ‖R_prefix z₀_vec‖ = ‖n_m‖ := congrArg norm hz₀_eq
    rwa [R_prefix.norm_map, hn_norm] at h1
  let z₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 :=
    ⟨z₀_vec, mem_sphere_zero_iff_norm.mpr hz₀_norm⟩
  let Lg := (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearIsometry.comp R_prefix
  have hΦm_li : LinearIndependent ℝ (orthAct v lam hm_le g) := by
    let T := (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearIsometry.comp (embedFinSucc d)
    have hli := (linearIndependent_smul_prefix hv hlam hm_le).map' T.toLinearMap
      (LinearMap.ker_eq_bot.mpr T.injective)
    convert hli using 1; ext r i; simp [T, orthAct, map_smul]
  have hLg_range := range_comp_stabStep hv hlam hm g
  have hΦm1_snoc : ∀ k, orthAct v lam hm (g * stabEmbed hm1 hm_le v k) =
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) (orthAct v lam hm_le g)
        ((lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j (orthAct v lam hm_le g) +
          r_step • Lg (Matrix.UnitaryGroup.toLinearIsometryEquiv k z₀_vec))) := fun k ↦ by
    ext i; induction i using Fin.lastCases with
    | last =>
      simp only [orthAct, Fin.snoc_last, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
      have hvj_ne : ‖embedFinSucc d (v j)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero j)
      have hvj_eq : embedFinSucc d (v j) = ‖embedFinSucc d (v j)‖ • (proj + r_step • n_m) := by
        rw [show r_step • n_m = simplexUnitVec v j - proj by simp [n_m, smul_smul, hr_pos.ne'],
          add_sub_cancel, simplexUnitVec_def, smul_inv_smul₀ hvj_ne]
      have hproj_eq : proj = ∑ r : Fin m,
          simplexProjCoeff v j r • simplexUnitVec v (Fin.castLE j.2.le r) := by
        dsimp only [proj]; rw [hU_eq, sum_simplexProjCoeff_smul v j]
      have hproj_fix : Matrix.UnitaryGroup.toLinearIsometryEquiv
          (stabEmbed hm1 hm_le v k) proj = proj := by
        rw [hproj_eq, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, simplexUnitVec_def, map_smul,
          toLinearIsometryEquiv_stabEmbed_fix hm1 hm_le hv k r]
      have hg_proj : Matrix.UnitaryGroup.toLinearIsometryEquiv g proj =
          simplexCenter v j (orthAct v lam hm_le g) := by
        rw [hproj_eq, map_sum, simplexCenter_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul]; congr 1
        have hnorm_φ : ‖orthAct v lam hm_le g r‖ =
            lam * ‖embedFinSucc d (v (Fin.castLE hm_le r))‖ := by
          simp only [orthAct, norm_smul, Real.norm_of_nonneg hlam.le, LinearIsometryEquiv.norm_map]
        have hv_ne : ‖embedFinSucc d (v (Fin.castLE hm_le r))‖ ≠ 0 :=
          norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero _)
        simp only [simplexUnitVec_def, map_smul, hnorm_φ]
        simp only [orthAct, smul_smul]
        congr 1; field_simp [hlam.ne', hv_ne]
      rw [show Fin.castLE hm (Fin.last m) = j from Fin.ext rfl]
      conv_lhs => rw [hvj_eq]
      rw [map_smul, map_smul, map_add, map_add, map_smul, map_smul, hproj_fix, hg_proj,
        show Matrix.UnitaryGroup.toLinearIsometryEquiv (stabEmbed hm1 hm_le v k) n_m =
          R_prefix (Matrix.UnitaryGroup.toLinearIsometryEquiv k z₀_vec) from hz₀_eq ▸
            toLinearIsometryEquiv_stabEmbed_comp hm1 hm_le v k z₀_vec, smul_smul]; rfl
    | cast r =>
      have hcast_eq : Fin.castLE hm r.castSucc = Fin.castLE hm_le r := Fin.ext rfl
      simp only [orthAct, Fin.snoc_castSucc, hcast_eq,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
      rw [toLinearIsometryEquiv_stabEmbed_fix hm1 hm_le hv k r]
  have hcond := condSphereMeasure_eq_map_of_linearIsometry v lam j hΦm_li Lg hLg_range
  have haff_meas : Measurable (fun w : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
      (lam * ‖embedFinSucc d (v j)‖) •
        (simplexCenter v j (orthAct v lam hm_le g) + r_step • Lg (w : _))) :=
    (by fun_prop : Continuous _).measurable
  have hsphere_meas : Measurable (fun k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ ↦
      (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv k z₀_vec, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hz₀_norm]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1)) :=
    (measurable_unitaryApply z₀_vec).subtype_mk
  have hsphere_law := map_toLinearIsometryEquiv_sphere_probOrthogonalGroupMeasure
    (n := d + 1 - m) (by omega) z₀
  have hcomp_fun : (fun k ↦ orthAct v lam hm (g * stabEmbed hm1 hm_le v k)) =
      ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) (orthAct v lam hm_le g)) ∘
        (fun w : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
          (lam * ‖embedFinSucc d (v j)‖) •
            (simplexCenter v j (orthAct v lam hm_le g) + r_step • Lg (w : _)))) ∘
        (fun k : Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ ↦
          (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv k z₀_vec, by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hz₀_norm]⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1)) := funext hΦm1_snoc
  rw [hcond, Measure.map_map (measurable_snoc_left _) haff_meas, ← hsphere_law,
    Measure.map_map ((measurable_snoc_left _).comp haff_meas) hsphere_meas, ← hcomp_fun]

private lemma simplexPrefixMeasure_eq_map_orthogonalGroupMeasure {d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (hm : m ≤ d) :
    simplexPrefixMeasure v lam m hm =
      (probOrthogonalGroupMeasure (d + 1)).map (orthAct v lam hm) := by
  induction m with
  | zero =>
    rw [simplexPrefixMeasure_zero]
    have hconst : orthAct v lam hm = fun _ ↦ Fin.elim0 := by ext g r; exact Fin.elim0 r
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  | succ m ih =>
    have hm_le : m ≤ d := Nat.le_of_lt hm
    have hm1 : m ≤ d + 1 := hm_le.trans (Nat.le_succ d)
    let μ := probOrthogonalGroupMeasure (d + 1)
    let ν := probOrthogonalGroupMeasure (d + 1 - m)
    let multMap : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ×
        Matrix.orthogonalGroup (Fin (d + 1 - m)) ℝ → Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
      fun p ↦ p.1 * stabEmbed hm1 hm_le v p.2
    have hι := measurable_stabEmbed hm1 hm_le v
    have hmult : Measurable multMap := Measurable.subtype_mk
      ((measurable_subtype_coe.comp measurable_fst).mul
        ((measurable_subtype_coe.comp hι).comp measurable_snd))
    have hprod_eq : (μ.prod ν).map multMap = μ := map_prod_stabEmbed hm1 hm_le v
    rw [simplexPrefixMeasure_succ]
    have hbind_eq : μ.map (orthAct v lam hm) = (μ.map (orthAct v lam hm_le)).bind
        (fun x ↦ (condSphereMeasure v lam ⟨m, hm⟩ x).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) := by
      ext s hs
      conv_lhs => rw [← hprod_eq]
      rw [Measure.map_map (measurable_orthAct v lam hm) hmult,
        Measure.map_apply ((measurable_orthAct v lam hm).comp hmult) hs,
        ← lintegral_indicator_one (((measurable_orthAct v lam hm).comp hmult) hs),
        lintegral_prod _ (measurable_one.indicator
          (((measurable_orthAct v lam hm).comp hmult) hs)).aemeasurable]
      change ∫⁻ g, ∫⁻ k, (multMap ⁻¹' (orthAct v lam hm ⁻¹' s)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (g, k) ∂ν ∂μ = _
      have hinner_eq : ∀ g, ∫⁻ k, (multMap ⁻¹' (orthAct v lam hm ⁻¹' s)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (g, k) ∂ν =
          ((condSphereMeasure v lam ⟨m, hm⟩ (orthAct v lam hm_le g)).map
            (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1)))
              (orthAct v lam hm_le g))) s := fun g ↦ by
        have hpre : (fun k ↦ ((multMap ⁻¹' (orthAct v lam hm ⁻¹' s)).indicator
            (fun _ ↦ (1 : ℝ≥0∞))) (g, k)) =
            ((fun k ↦ orthAct v lam hm (g * stabEmbed hm1 hm_le v k)) ⁻¹' s).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) := by ext1 k; rfl
        have hmk : Measurable (fun k ↦ orthAct v lam hm (g * stabEmbed hm1 hm_le v k)) :=
          (measurable_orthAct v lam hm).comp (Measurable.subtype_mk (measurable_const.mul
            (measurable_subtype_coe.comp hι)))
        rw [hpre, lintegral_indicator (hmk hs), setLIntegral_const, one_mul,
          ← Measure.map_apply hmk hs, map_stabEmbed_step hv hlam hm g]
      simp_rw [hinner_eq]; symm
      rw [Measure.bind_map (measurable_orthAct v lam hm_le).aemeasurable
          (measurable_condSphereMeasure_map_snoc v lam hm).aemeasurable]
      exact Measure.bind_apply hs ((measurable_condSphereMeasure_map_snoc v lam hm).comp
        (measurable_orthAct v lam hm_le)).aemeasurable
    rw [hbind_eq, ih hm_le]

private lemma orthAct_le_rfl {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    orthAct v lam le_rfl = fun g r ↦
      lam • Matrix.UnitaryGroup.toLinearIsometryEquiv g (embedFinSucc d (v r)) := by
  ext g r i; simp [orthAct]

/-- Equivalence between the iterated spherical simplex measure `simplexMeasure v lam` and the
pushforward of the normalized Haar probability measure on `O(d + 1)` acting on
`embedFinSucc d ∘ v`. -/
theorem simplexMeasure_eq_map_orthogonalGroupMeasure {d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) :
    simplexMeasure v lam =
      (probOrthogonalGroupMeasure (d + 1)).map
        fun g r ↦ lam • Matrix.UnitaryGroup.toLinearIsometryEquiv g (embedFinSucc d (v r)) := by
  rw [simplexMeasure_def, ← orthAct_le_rfl]
  exact simplexPrefixMeasure_eq_map_orthogonalGroupMeasure hv hlam d le_rfl

/-- Permutation symmetry of the iterated simplex measure `σ_{Δ, λ}`: permuting the vertices
`v` pushes forward `simplexMeasure v lam` by the corresponding coordinate permutation. -/
theorem simplexMeasure_map_perm {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) (σ : Equiv.Perm (Fin d)) :
    simplexMeasure (v ∘ σ) lam = (simplexMeasure v lam).map (fun y r ↦ y (σ r)) := by
  have hvσ : LinearIndependent ℝ (v ∘ σ) := hv.comp σ σ.injective
  have hperm_meas : Measurable (fun y : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      fun r ↦ y (σ r)) := Measurable.of_eval fun r ↦ measurable_pi_apply (σ r)
  have hact_meas : Measurable (fun g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ ↦
      fun r : Fin d ↦ lam • Matrix.UnitaryGroup.toLinearIsometryEquiv g (embedFinSucc d (v r))) :=
    orthAct_le_rfl v lam ▸ measurable_orthAct v lam le_rfl
  rw [simplexMeasure_eq_map_orthogonalGroupMeasure hvσ hlam,
    simplexMeasure_eq_map_orthogonalGroupMeasure hv hlam,
    Measure.map_map hperm_meas hact_meas]
  rfl

end HaarEquivalence

end Papers.arxiv_2206_10004
