module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_03921.MeshAssembly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-!
# Reference Simplex, Affine Pullback, Discrete Stiffness Assembly, and 7-Point Quadrature

Lean 4 formalization of the reference simplex, 2D simplex volume and iterated integral reduction,
affine pullback of local stiffness integrals, Assumption 3 untruncated pullback, reference
quadrature rules, local and global discrete stiffness matrix assembly, symmetry and constant-vector
nullspace properties under quadrature (Remark 2), and cubic exactness of the 7-point triangle
quadrature rule from Section 2.4 and Section 3.1 (footnote 3) of Manuel Klar, Christian Vollmann,
and Volker Schulz, *`nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion and
Mechanics* (`arXiv:2207.03921v1`).

## Main declarations

- **Reference simplex, affine pullback & Assumption 3 reduction**:
  - `Papers.«arxiv-2207.03921».refSimplex`, `Papers.«arxiv-2207.03921».refSimplex_def`,
    `Papers.«arxiv-2207.03921».mem_refSimplex_iff`, `Papers.«arxiv-2207.03921».convex_refSimplex`,
    `Papers.«arxiv-2207.03921».isClosed_refSimplex`,
    `Papers.«arxiv-2207.03921».isCompact_refSimplex`,
    `Papers.«arxiv-2207.03921».measurableSet_refSimplex`,
    `Papers.«arxiv-2207.03921».integral_refSimplex_two_eq_iterated`,
    `Papers.«arxiv-2207.03921».volume_refSimplex_two`,
    `Papers.«arxiv-2207.03921».localStiffness_affine_pullback_eq`,
    `Papers.«arxiv-2207.03921».localStiffness_eq_untruncated_of_isFullyInteracting`,
    `Papers.«arxiv-2207.03921».localStiffness_affine_pullback_of_isFullyInteracting`.
- **Discrete quadrature assembly & Remark 2**:
  - `Papers.«arxiv-2207.03921».RefQuadRule`,
    `Papers.«arxiv-2207.03921».discreteStiffnessEntry`,
    `Papers.«arxiv-2207.03921».discreteStiffnessEntry_def`,
    `Papers.«arxiv-2207.03921».discreteStiffnessEntry_symm`,
    `Papers.«arxiv-2207.03921».discreteStiffnessEntry_const_left`,
    `Papers.«arxiv-2207.03921».discreteStiffnessEntry_const_right`,
    `Papers.«arxiv-2207.03921».discreteStiffnessMatrix`,
    `Papers.«arxiv-2207.03921».discreteStiffnessMatrix_def`,
    `Papers.«arxiv-2207.03921».discreteStiffnessMatrix_apply`,
    `Papers.«arxiv-2207.03921».discreteStiffnessMatrix_isSymm`,
    `Papers.«arxiv-2207.03921».discreteStiffnessMatrix_mulVec_const_eq_zero`.
- **7-point triangle quadrature rule exactness**:
  - `Papers.«arxiv-2207.03921».sevenPointTriangleRule`,
    `Papers.«arxiv-2207.03921».sevenPointTriangleRule_mem_refSimplex`,
    `Papers.«arxiv-2207.03921».sevenPointTriangleRule_weight_pos`,
    `Papers.«arxiv-2207.03921».sum_sevenPointTriangleRule_weight`,
    `Papers.«arxiv-2207.03921».sevenPointTriangleRule_exact_cubic`.

## Source correspondence

Formalizes Section 2.4 and Section 3.1 of Klar, Vollmann, and Schulz (`arXiv:2207.03921v1`):
- Section 2.4 (`\label{subsec:quadrature}`):
  - Reference simplex and affine pullback (eqs. (15)–(17)): `refSimplex`,
    `volume_refSimplex_two`, `integral_refSimplex_two_eq_iterated`,
    `localStiffness_affine_pullback_eq`, `RefQuadRule`, `discreteStiffnessEntry`,
    `discreteStiffnessMatrix`.
  - Assumption 3 (`\label{assump:fullyInteract}`) and singular reference integral (eq. (18),
    `\label{def:innerCloseReferenceIntegral}`):
    `localStiffness_eq_untruncated_of_isFullyInteracting`,
    `localStiffness_affine_pullback_of_isFullyInteracting`.
  - Remark 2 (`\label{rem:assymmetryDueToQuadrature}`):
    `discreteStiffnessEntry_symm`, `discreteStiffnessEntry_const_left`,
    `discreteStiffnessEntry_const_right`, `discreteStiffnessMatrix_isSymm`,
    `discreteStiffnessMatrix_mulVec_const_eq_zero`.
- Section 3.1, footnote 3: `sevenPointTriangleRule`,
  `sevenPointTriangleRule_mem_refSimplex`, `sevenPointTriangleRule_weight_pos`,
  `sum_sevenPointTriangleRule_weight`, `sevenPointTriangleRule_exact_cubic`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Reference Simplex, Affine Pullback, and Assumption 3 Reduction -/

/-- The standard `d`-dimensional reference simplex
`{x ∈ ℝ^d | (∀ i, 0 ≤ x_i) ∧ ∑ i, x_i ≤ 1}`. -/
def refSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem refSimplex_def (d : ℕ) :
    refSimplex d = {x : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := rfl

@[simp, grind =]
theorem mem_refSimplex_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ refSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

/-- The reference simplex `refSimplex d` is convex. -/
theorem convex_refSimplex (d : ℕ) : Convex ℝ (refSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hsum : ∑ i : Fin d, (a • x + b • y) i = a * (∑ i, x i) + b * (∑ i, y i) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  nlinarith [hx.2, hy.2]

/-- The reference simplex `refSimplex d` is closed. -/
theorem isClosed_refSimplex (d : ℕ) : IsClosed (refSimplex d) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} := by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∑ i, x i ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i) continuous_const
  exact h1.inter h2

/-- The reference simplex `refSimplex d` is compact. -/
theorem isCompact_refSimplex (d : ℕ) : IsCompact (refSimplex d) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_refSimplex d, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi0 : 0 ≤ x i := hx.1 i
      have hxi1 : x i ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2
      rw [Real.norm_of_nonneg hxi0]
      nlinarith
    _ = d := by simp

/-- The reference simplex `refSimplex d` is Lebesgue measurable. -/
theorem measurableSet_refSimplex (d : ℕ) : MeasurableSet (refSimplex d) :=
  (isClosed_refSimplex d).measurableSet

/-- Volume-preserving measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
private noncomputable def euclideanFin2EquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private theorem euclideanFin2EquivProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFin2EquivProd x = (x 0, x 1) := rfl

private theorem euclideanFin2EquivProd_symm_apply (p : ℝ × ℝ) :
    euclideanFin2EquivProd.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private theorem volume_preserving_euclideanFin2EquivProd :
    MeasurePreserving euclideanFin2EquivProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem refSimplex_two_image_prod :
    euclideanFin2EquivProd '' refSimplex 2 =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
  ext ⟨a, b⟩
  simp only [Set.mem_image, mem_refSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨⟨h0, h1⟩, hsum⟩, hx⟩
    have ha : x 0 = a := congrArg Prod.fst hx
    have hb : x 1 = b := congrArg Prod.snd hx
    exact ⟨ha ▸ h0, hb ▸ h1, by linarith⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨WithLp.toLp 2 ![a, b], ⟨⟨ha, hb⟩, hab⟩, ?_⟩
    ext <;> rfl

/-- The set integral of an integrable function over the 2D reference simplex equals the iterated
interval integral `∫ x₀ in 0..1, ∫ x₁ in 0..(1 - x₀), f (toLp 2 ![x₀, x₁])`. -/
theorem integral_refSimplex_two_eq_iterated {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f (refSimplex 2) volume) :
    ∫ x in refSimplex 2, f x =
      ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(1 - x₀), f (WithLp.toLp 2 ![x₀, x₁]) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst |>.measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      isClosed_le continuous_const continuous_snd |>.measurableSet
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
      isClosed_le (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
    exact h1.inter (h2.inter h3)
  let g : ℝ × ℝ → ℝ := fun p ↦ f (WithLp.toLp 2 ![p.1, p.2])
  have hpre : euclideanFin2EquivProd ⁻¹' S = refSimplex 2 := by
    have himg : euclideanFin2EquivProd '' refSimplex 2 = S := refSimplex_two_image_prod
    rw [← himg, euclideanFin2EquivProd.preimage_image]
  have hcomp_eq : g ∘ euclideanFin2EquivProd = f := by
    funext x
    change f (WithLp.toLp 2 ![x 0, x 1]) = f x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hcomp : ∫ x in refSimplex 2, f x = ∫ p in S, g p := by
    have h1 := volume_preserving_euclideanFin2EquivProd.setIntegral_preimage_emb
      euclideanFin2EquivProd.measurableEmbedding g S
    rw [hpre] at h1
    rw [← h1]
    congr 1; funext x
    exact congrFun hcomp_eq.symm x
  have hg_int : IntegrableOn g S volume := by
    rw [← (volume_preserving_euclideanFin2EquivProd.integrableOn_comp_preimage
      euclideanFin2EquivProd.measurableEmbedding (s := S)), hpre, hcomp_eq]
    exact hf
  rw [hcomp, ← integral_indicator hS_meas]
  have hind_int : Integrable (S.indicator g) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using (integrable_indicator_iff hS_meas).2 hg_int
  rw [Measure.volume_eq_prod, integral_prod _ hind_int]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 1
  funext x₀
  by_cases hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx₀, intervalIntegral.integral_of_le (by linarith [hx₀.2])]
    rw [← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1
    funext x₁
    by_cases hx₁ : x₁ ∈ Set.Icc (0 : ℝ) (1 - x₀)
    · have hmem : (x₀, x₁) ∈ S := ⟨hx₀.1, hx₁.1, by linarith [hx₁.2]⟩
      simp [Set.indicator_of_mem hx₁, Set.indicator_of_mem hmem, g]
    · have hnot : (x₀, x₁) ∉ S := by
        rintro ⟨_, h1, h2⟩
        exact hx₁ ⟨h1, by linarith⟩
      simp [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hnot]
  · rw [Set.indicator_of_notMem hx₀]
    have hzero : ∀ x₁ : ℝ, S.indicator g (x₀, x₁) = 0 := by
      intro x₁
      apply Set.indicator_of_notMem
      rintro ⟨h0, h1, h2⟩
      exact hx₀ ⟨h0, by linarith⟩
    simp [hzero]

/-- The 2D Lebesgue measure (area) of the reference triangle `refSimplex 2` is `1 / 2`. -/
theorem volume_refSimplex_two : volume (refSimplex 2) = ENNReal.ofReal (1 / 2) := by
  have hfin : volume (refSimplex 2) ≠ ⊤ := (isCompact_refSimplex 2).measure_lt_top.ne
  have hint : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (refSimplex 2) volume :=
    integrableOn_const (by exact hfin)
  have hval : ∫ _x in refSimplex 2, (1 : ℝ) = 1 / 2 := by
    rw [integral_refSimplex_two_eq_iterated hint]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x₀ : ℝ ↦ x₀)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
    have hid : ∫ x₀ in (0 : ℝ)..1, x₀ = 1 / 2 := by
      simp
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hid]
    norm_num
  have hreal : (volume (refSimplex 2)).toReal = 1 / 2 := by
    simpa [Measure.real] using hval
  rw [← ENNReal.ofReal_toReal hfin, hreal]

/-- Affine pullback of a local stiffness integral to `refSimplex d × refSimplex d`:
if `E_k = (L_k · + b_k) '' refSimplex d` and `E_l = (L_l · + b_l) '' refSimplex d` for
continuous linear equivalences `L_k, L_l`, then
`localStiffness T F k l = |det L_k| * |det L_l| * ∫ x, ∫ y, F (L_k x + b_k) (L_l y + b_l)`. -/
theorem localStiffness_affine_pullback_eq {d K : ℕ} (T : PolyhedralSubdivision d K)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (k l : Fin K)
    (L_k L_l : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b_k b_l : EuclideanSpace ℝ (Fin d))
    (hk : T.elem k = (fun x ↦ L_k x + b_k) '' refSimplex d)
    (hl : T.elem l = (fun y ↦ L_l y + b_l) '' refSimplex d) :
    localStiffness T F k l =
      |LinearMap.det L_k.toLinearMap| * |LinearMap.det L_l.toLinearMap| *
        ∫ x in refSimplex d, ∫ y in refSimplex d, F (L_k x + b_k) (L_l y + b_l) := by
  have hderiv_k : ∀ x ∈ refSimplex d,
      HasFDerivWithinAt (fun z ↦ L_k z + b_k) (L_k : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)) (refSimplex d) x :=
    fun x _ ↦ ((L_k.toContinuousLinearMap.hasFDerivAt).add_const b_k).hasFDerivWithinAt
  have hderiv_l : ∀ y ∈ refSimplex d,
      HasFDerivWithinAt (fun z ↦ L_l z + b_l) (L_l : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)) (refSimplex d) y :=
    fun y _ ↦ ((L_l.toContinuousLinearMap.hasFDerivAt).add_const b_l).hasFDerivWithinAt
  have hinj_k : Set.InjOn (fun z ↦ L_k z + b_k) (refSimplex d) :=
    ((add_left_injective b_k).comp L_k.injective).injOn
  have hinj_l : Set.InjOn (fun z ↦ L_l z + b_l) (refSimplex d) :=
    ((add_left_injective b_l).comp L_l.injective).injOn
  rw [localStiffness_def, hk, hl,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_refSimplex d)
      hderiv_k hinj_k]
  simp only [smul_eq_mul, ContinuousLinearMap.det]
  rw [integral_const_mul]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y in (fun z ↦ L_l z + b_l) '' refSimplex d, F (L_k x + b_k) y) =
        |LinearMap.det L_l.toLinearMap| *
          ∫ y in refSimplex d, F (L_k x + b_k) (L_l y + b_l) := by
    intro x
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_refSimplex d)
      hderiv_l hinj_l]
    simp only [smul_eq_mul, ContinuousLinearMap.det]
    rw [integral_const_mul]
    rfl
  simp only [hinner, integral_const_mul]
  change |LinearMap.det L_k.toLinearMap| *
      (|LinearMap.det L_l.toLinearMap| *
        ∫ x in refSimplex d, ∫ y in refSimplex d, F (L_k x + b_k) (L_l y + b_l)) =
    |LinearMap.det L_k.toLinearMap| * |LinearMap.det L_l.toLinearMap| *
      ∫ x in refSimplex d, ∫ y in refSimplex d, F (L_k x + b_k) (L_l y + b_l)
  ring

/-- Under Assumption 3 (`T.IsFullyInteracting B`), the interaction indicator `ind` is redundant
on every intersecting element pair `(k, l)` whenever `ind x y = 1` for `y ∈ B x`. -/
theorem localStiffness_eq_untruncated_of_isFullyInteracting {d K : ℕ}
    (T : PolyhedralSubdivision d K)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {k l : Fin K} (hfull : T.IsFullyInteracting B) (hinter : T.Intersecting k l)
    (hind : ∀ x y, y ∈ B x → ind x y = 1) :
    localStiffness T (fun x y ↦ ind x y * Φ x y) k l = localStiffness T Φ k l := by
  rw [localStiffness_def, localStiffness_def]
  refine setIntegral_congr_fun (T.measurableSet_elem k) fun x hx ↦ ?_
  refine setIntegral_congr_fun (T.measurableSet_elem l) fun y hy ↦ ?_
  have hyB : y ∈ B x := hfull k l hinter x hx hy
  rw [hind x y hyB, one_mul]

/-- Reference-element evaluation under Assumption 3 (`\label{def:innerCloseReferenceIntegral}`,
eq. (18)): for an intersecting pair `(k, l)` satisfying `T.IsFullyInteracting B`, the truncated
local stiffness entry reduces to the untruncated reference-simplex double integral. -/
theorem localStiffness_affine_pullback_of_isFullyInteracting {d K : ℕ}
    (T : PolyhedralSubdivision d K)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {k l : Fin K} (hfull : T.IsFullyInteracting B) (hinter : T.Intersecting k l)
    (hind : ∀ x y, y ∈ B x → ind x y = 1)
    (L_k L_l : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b_k b_l : EuclideanSpace ℝ (Fin d))
    (hk : T.elem k = (fun x ↦ L_k x + b_k) '' refSimplex d)
    (hl : T.elem l = (fun y ↦ L_l y + b_l) '' refSimplex d) :
    localStiffness T (fun x y ↦ ind x y * Φ x y) k l =
      |LinearMap.det L_k.toLinearMap| * |LinearMap.det L_l.toLinearMap| *
        ∫ x in refSimplex d, ∫ y in refSimplex d, Φ (L_k x + b_k) (L_l y + b_l) := by
  rw [localStiffness_eq_untruncated_of_isFullyInteracting T B ind Φ hfull hinter hind,
    localStiffness_affine_pullback_eq T Φ k l L_k L_l b_k b_l hk hl]

/-! ### 2. Reference Quadrature Rules, Discrete Stiffness Assembly, and Remark 2 -/

/-- A `P`-point quadrature rule on the `d`-dimensional reference simplex `refSimplex d`. -/
@[ext]
structure RefQuadRule (d P : ℕ) where
  /-- Quadrature nodes in `ℝ^d`. -/
  node : Fin P → EuclideanSpace ℝ (Fin d)
  /-- Corresponding quadrature weights. -/
  weight : Fin P → ℝ

/-- The fully-discrete local stiffness matrix entry obtained by applying an outer quadrature rule
`qOut` on `refSimplex d`, an arbitrary outer-point-dependent retriangulation `L_retriang p` of
`E_l ∩ B_δ^#(χ_k(x̂_p))` with affine maps `retriangMap p t`, and an inner quadrature rule `qIn`
on each retriangulated sub-element. -/
def discreteStiffnessEntry {d n P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin P → ℕ)
    (retriangMap : (p : Fin P) → Fin (L_retriang p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  ∑ p : Fin P,
    (∑ t : Fin (L_retriang p), ∑ q : Fin Q,
      ((φ_i (χ_k (qOut.node p)) - φ_i (retriangMap p t (qIn.node q))) ⬝ᵥ
        (Ψ (χ_k (qOut.node p)) (retriangMap p t (qIn.node q)) *ᵥ φ_j (χ_k (qOut.node p)) -
          Ψ (retriangMap p t (qIn.node q)) (χ_k (qOut.node p)) *ᵥ
            φ_j (retriangMap p t (qIn.node q)))) *
        qIn.weight q) *
      qOut.weight p

theorem discreteStiffnessEntry_def {d n P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin P → ℕ)
    (retriangMap : (p : Fin P) → Fin (L_retriang p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ φ_j φ_i =
      ∑ p : Fin P,
        (∑ t : Fin (L_retriang p), ∑ q : Fin Q,
          ((φ_i (χ_k (qOut.node p)) - φ_i (retriangMap p t (qIn.node q))) ⬝ᵥ
            (Ψ (χ_k (qOut.node p)) (retriangMap p t (qIn.node q)) *ᵥ φ_j (χ_k (qOut.node p)) -
              Ψ (retriangMap p t (qIn.node q)) (χ_k (qOut.node p)) *ᵥ
                φ_j (retriangMap p t (qIn.node q)))) *
            qIn.weight q) *
          qOut.weight p := rfl

/-- Exact symmetry of the discrete local stiffness entry (Remark 2): whenever the kernel `Ψ` is
spatially symmetric (`Ψ x y = Ψ y x`) and matrix-symmetric (`(Ψ x y).IsSymm`), the discrete entry
is symmetric in `(φ_j, φ_i)` regardless of any asymmetry in the quadrature rules or
retriangulation. -/
theorem discreteStiffnessEntry_symm {d n P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin P → ℕ)
    (retriangMap : (p : Fin P) → Fin (L_retriang p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (hΨ_xy : ∀ x y, Ψ x y = Ψ y x)
    (hΨ_symm : ∀ x y, (Ψ x y).IsSymm)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ φ_i φ_j =
      discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ φ_j φ_i := by
  simp only [discreteStiffnessEntry_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  set x := χ_k (qOut.node p)
  set y := retriangMap p t (qIn.node q)
  rw [← hΨ_xy x y, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hΨ_symm x y).eq,
    dotProduct_comm]

/-- Exact left nullspace property for constant functions (Remark 2): if `Ψ x y = Ψ y x` for all
`x, y`, then any constant trial function lies in the exact left nullspace of the discrete
stiffness entry. -/
theorem discreteStiffnessEntry_const_left {d n P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin P → ℕ)
    (retriangMap : (p : Fin P) → Fin (L_retriang p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (hΨ_xy : ∀ x y, Ψ x y = Ψ y x)
    (c : Fin n → ℝ) (φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ (fun _ ↦ c) φ_i = 0 := by
  simp only [discreteStiffnessEntry_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h0 : ∑ t : Fin (L_retriang p), ∑ q : Fin Q,
      ((φ_i (χ_k (qOut.node p)) - φ_i (retriangMap p t (qIn.node q))) ⬝ᵥ
        (Ψ (χ_k (qOut.node p)) (retriangMap p t (qIn.node q)) *ᵥ c -
          Ψ (retriangMap p t (qIn.node q)) (χ_k (qOut.node p)) *ᵥ c)) * qIn.weight q = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hΨ_xy (retriangMap p t (qIn.node q)) (χ_k (qOut.node p)), sub_self, dotProduct_zero,
      zero_mul]
  rw [h0, zero_mul]

/-- Exact right nullspace property for constant functions (Remark 2): any constant test function
lies in the exact right nullspace of the discrete stiffness entry (even for nonsymmetric `Ψ`). -/
theorem discreteStiffnessEntry_const_right {d n P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin P → ℕ)
    (retriangMap : (p : Fin P) → Fin (L_retriang p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (c : Fin n → ℝ) :
    discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ φ_j (fun _ ↦ c) = 0 := by
  simp [discreteStiffnessEntry_def]

/-- The global discrete stiffness matrix `A_h ∈ ℝ^{J × J}` assembled by summing the local
discrete stiffness entries `discreteStiffnessEntry` over all element pairs `(k, l) : Fin K × Fin K`,
with row index `i` (test function `φ i`) and column index `j` (trial function `φ j`). -/
def discreteStiffnessMatrix {d n K J P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin K → Fin K → Fin P → ℕ)
    (retriangMap : (k l : Fin K) → (p : Fin P) → Fin (L_retriang k l p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin K, ∑ l : Fin K,
      discreteStiffnessEntry qOut qIn (χ k) (L_retriang k l) (retriangMap k l) Ψ (φ j) (φ i)

theorem discreteStiffnessMatrix_def {d n K J P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin K → Fin K → Fin P → ℕ)
    (retriangMap : (k l : Fin K) → (p : Fin P) → Fin (L_retriang k l p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    discreteStiffnessMatrix qOut qIn χ L_retriang retriangMap Ψ φ =
      Matrix.of fun i j ↦
        ∑ k : Fin K, ∑ l : Fin K,
          discreteStiffnessEntry qOut qIn (χ k) (L_retriang k l) (retriangMap k l) Ψ (φ j) (φ i) :=
  rfl

@[simp, grind =]
theorem discreteStiffnessMatrix_apply {d n K J P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin K → Fin K → Fin P → ℕ)
    (retriangMap : (k l : Fin K) → (p : Fin P) → Fin (L_retriang k l p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (i j : Fin J) :
    discreteStiffnessMatrix qOut qIn χ L_retriang retriangMap Ψ φ i j =
      ∑ k : Fin K, ∑ l : Fin K,
        discreteStiffnessEntry qOut qIn (χ k) (L_retriang k l) (retriangMap k l) Ψ (φ j) (φ i) :=
  rfl

/-- Exact symmetry of the assembled global discrete stiffness matrix (Remark 2): whenever the
kernel `Ψ` is spatially symmetric (`Ψ x y = Ψ y x`) and matrix-symmetric (`(Ψ x y).IsSymm`), the
assembled global matrix `discreteStiffnessMatrix` is symmetric regardless of quadrature or
retriangulation asymmetry. -/
theorem discreteStiffnessMatrix_isSymm {d n K J P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin K → Fin K → Fin P → ℕ)
    (retriangMap : (k l : Fin K) → (p : Fin P) → Fin (L_retriang k l p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (hΨ_xy : ∀ x y, Ψ x y = Ψ y x)
    (hΨ_symm : ∀ x y, (Ψ x y).IsSymm)
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    (discreteStiffnessMatrix qOut qIn χ L_retriang retriangMap Ψ φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, discreteStiffnessMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  exact discreteStiffnessEntry_symm qOut qIn (χ k) (L_retriang k l) (retriangMap k l) Ψ
    hΨ_xy hΨ_symm (φ j) (φ i)

private theorem discreteStiffnessEntry_sum_left {d n J P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin P → ℕ)
    (retriangMap : (p : Fin P) → Fin (L_retriang p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin J → ℝ) (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    (∑ j : Fin J,
      discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ (φ j) φ_i * u j) =
      discreteStiffnessEntry qOut qIn χ_k L_retriang retriangMap Ψ
        (fun x ↦ ∑ j : Fin J, u j • φ j x) φ_i := by
  simp only [discreteStiffnessEntry_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set a := φ_i (χ_k (qOut.node p)) - φ_i (retriangMap p t (qIn.node q))
  set M₁ := Ψ (χ_k (qOut.node p)) (retriangMap p t (qIn.node q))
  set M₂ := Ψ (retriangMap p t (qIn.node q)) (χ_k (qOut.node p))
  set x := χ_k (qOut.node p)
  set y := retriangMap p t (qIn.node q)
  have hterm : ∀ j : Fin J,
      (a ⬝ᵥ (M₁ *ᵥ φ j x - M₂ *ᵥ φ j y)) * qIn.weight q * qOut.weight p * u j =
        (a ⬝ᵥ (M₁ *ᵥ (u j • φ j x) - M₂ *ᵥ (u j • φ j y))) *
          qIn.weight q * qOut.weight p := by
    intro j
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub, dotProduct_smul, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← dotProduct_sum, Finset.sum_sub_distrib,
    Matrix.mulVec_sum]

/-- Exact constant-vector nullspace property for the global discrete stiffness matrix
(Remark 2): if `Ψ x y = Ψ y x` for all `x, y`, then any coefficient vector `u : Fin J → ℝ`
whose ansatz function `x ↦ ∑ j, u j • φ j x` is identically equal to a constant `c : Fin n → ℝ`
lies in the nullspace of `discreteStiffnessMatrix`. -/
theorem discreteStiffnessMatrix_mulVec_const_eq_zero {d n K J P Q : ℕ}
    (qOut : RefQuadRule d P) (qIn : RefQuadRule d Q)
    (χ : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L_retriang : Fin K → Fin K → Fin P → ℕ)
    (retriangMap : (k l : Fin K) → (p : Fin P) → Fin (L_retriang k l p) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (hΨ_xy : ∀ x y, Ψ x y = Ψ y x)
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (u : Fin J → ℝ) (c : Fin n → ℝ)
    (hu : ∀ x, (∑ j : Fin J, u j • φ j x) = c) :
    discreteStiffnessMatrix qOut qIn χ L_retriang retriangMap Ψ φ *ᵥ u = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, discreteStiffnessMatrix_apply, Pi.zero_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [discreteStiffnessEntry_sum_left]
  have hfn : (fun x ↦ ∑ j : Fin J, u j • φ j x) = fun _ ↦ c := funext hu
  rw [hfn]
  exact discreteStiffnessEntry_const_left qOut qIn (χ k) (L_retriang k l) (retriangMap k l) Ψ
    hΨ_xy c (φ i)

/-! ### 3. 7-Point Triangle Quadrature Rule Exactness -/

/-- The 7-point quadrature rule on the 2D reference triangle `refSimplex 2` using the barycenter
`(1/3, 1/3)` (weight `27/120`), the three vertices `(0, 0), (1, 0), (0, 1)` (weight `3/120` each),
and the three edge midpoints `(1/2, 0), (0, 1/2), (1/2, 1/2)` (weight `8/120` each). -/
noncomputable def sevenPointTriangleRule : RefQuadRule 2 7 where
  node := ![
    WithLp.toLp 2 ![1 / 3, 1 / 3],
    WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![1 / 2, 0],
    WithLp.toLp 2 ![0, 1 / 2],
    WithLp.toLp 2 ![1 / 2, 1 / 2]]
  weight := ![27 / 120, 3 / 120, 3 / 120, 3 / 120, 8 / 120, 8 / 120, 8 / 120]

/-- Every quadrature node of `sevenPointTriangleRule` lies in the reference triangle
`refSimplex 2`. -/
theorem sevenPointTriangleRule_mem_refSimplex (q : Fin 7) :
    sevenPointTriangleRule.node q ∈ refSimplex 2 := by
  rw [mem_refSimplex_iff]
  fin_cases q <;>
    refine ⟨fun i ↦ by fin_cases i <;> simp [sevenPointTriangleRule], ?_⟩ <;>
    simp [sevenPointTriangleRule, Fin.sum_univ_two]
  all_goals norm_num

/-- Every quadrature weight of `sevenPointTriangleRule` is strictly positive. -/
theorem sevenPointTriangleRule_weight_pos (q : Fin 7) :
    0 < sevenPointTriangleRule.weight q := by
  fin_cases q <;> simp [sevenPointTriangleRule]

/-- The weights of `sevenPointTriangleRule` sum to `1 / 2`, the area of `refSimplex 2`. -/
theorem sum_sevenPointTriangleRule_weight :
    ∑ q : Fin 7, sevenPointTriangleRule.weight q = 1 / 2 := by
  simp [sevenPointTriangleRule, Fin.sum_univ_succ]
  norm_num

private theorem integral_refSimplex_two_monomial (i j : ℕ) :
    ∫ x in refSimplex 2, (x 0) ^ i * (x 1) ^ j =
      (Nat.factorial i * Nat.factorial j : ℝ) / (Nat.factorial (i + j + 2) : ℝ) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ i * (x 1) ^ j) :=
    ((PiLp.continuous_apply 2 _ 0).pow i).mul ((PiLp.continuous_apply 2 _ 1).pow j)
  rw [integral_refSimplex_two_eq_iterated
    (hcont.continuousOn.integrableOn_compact (isCompact_refSimplex 2))]
  have hinner : ∀ x₀ : ℝ,
      ∫ x₁ in (0 : ℝ)..(1 - x₀),
          (WithLp.toLp 2 ![x₀, x₁] : EuclideanSpace ℝ (Fin 2)) 0 ^ i *
            (WithLp.toLp 2 ![x₀, x₁] : EuclideanSpace ℝ (Fin 2)) 1 ^ j =
        x₀ ^ i * ((1 - x₀) ^ (j + 1) / (j + 1 : ℝ)) := by
    intro x₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  simp only [hinner]
  rw [show (fun x₀ : ℝ ↦ x₀ ^ i * ((1 - x₀) ^ (j + 1) / (j + 1 : ℝ))) =
      fun x₀ : ℝ ↦ (1 / (j + 1 : ℝ)) * (x₀ ^ i * (1 - x₀) ^ (j + 1)) by
        funext x₀; ring]
  rw [intervalIntegral.integral_const_mul]
  have hbeta : ∀ a b : ℕ,
      ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
        (Nat.factorial a * Nat.factorial b : ℝ) / (Nat.factorial (a + b + 1) : ℝ) := by
    intro a b
    induction b generalizing a with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow]
      rw [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
      push_cast
      have hfac : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      field_simp [hfac]
    | succ b ih =>
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ u ^ (a + 1) / (a + 1 : ℝ)) (t ^ a) t := by
        intro t _
        have := (hasDerivAt_pow (a + 1) t).div_const (a + 1 : ℝ)
        have hne : (a + 1 : ℝ) ≠ 0 := by positivity
        convert this using 1
        push_cast
        field_simp [hne]
      have hderiv2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (b + 1)) (-((b + 1 : ℝ) * (1 - t) ^ b)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) t :=
          HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
        have h2 := (hasDerivAt_pow (b + 1) (1 - t)).comp t h1
        have h3 : (↑(b + 1) * (1 - t) ^ (b + 1 - 1) * (0 - 1 : ℝ)) =
            -((b + 1 : ℝ) * (1 - t) ^ b) := by
          push_cast
          ring
        change HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (b + 1)) _ t at h2
        rwa [h3] at h2
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun u : ℝ ↦ (1 - u) ^ (b + 1))
        (u' := fun u : ℝ ↦ -((b + 1 : ℝ) * (1 - u) ^ b))
        (v := fun u : ℝ ↦ u ^ (a + 1) / (a + 1 : ℝ))
        (v' := fun u : ℝ ↦ u ^ a)
        hderiv2 hderiv
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow b)).neg.intervalIntegrable
          0 1)
        ((continuous_id.pow a).intervalIntegrable 0 1)
      have hcomm : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a := by
        congr 1; funext t; ring
      rw [hcomm, hparts]
      have hbdry : (1 - (1 : ℝ)) ^ (b + 1) * ((1 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) -
          (1 - (0 : ℝ)) ^ (b + 1) * ((0 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) = 0 := by
        simp [zero_pow (Nat.succ_ne_zero _)]
      rw [hbdry, zero_sub]
      have hrew : (fun t : ℝ ↦ -((b + 1 : ℝ) * (1 - t) ^ b) * (t ^ (a + 1) / (a + 1 : ℝ))) =
          fun t : ℝ ↦ -(((b + 1 : ℝ) / (a + 1 : ℝ)) * (t ^ (a + 1) * (1 - t) ^ b)) := by
        funext t; ring
      rw [hrew, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul,
        ih (a + 1)]
      have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
      rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
      push_cast
      have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
      field_simp [ha1]
  rw [hbeta i (j + 1)]
  have hidx : i + (j + 1) + 1 = i + j + 2 := by omega
  rw [hidx, Nat.factorial_succ j]
  push_cast
  have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hj1]

private theorem sevenPointTriangleRule_exact_monomial {i j : ℕ} (hij : i + j ≤ 3) :
    ∑ q : Fin 7, sevenPointTriangleRule.weight q *
        ((sevenPointTriangleRule.node q 0) ^ i * (sevenPointTriangleRule.node q 1) ^ j) =
      ∫ x in refSimplex 2, (x 0) ^ i * (x 1) ^ j := by
  rw [integral_refSimplex_two_monomial i j]
  have hcases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
      (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [sevenPointTriangleRule, Fin.sum_univ_succ, Nat.factorial] <;>
    norm_num

/-- Exactness of `sevenPointTriangleRule` on all bivariate polynomials of total degree at most 3
over the reference triangle `refSimplex 2`. -/
theorem sevenPointTriangleRule_exact_cubic (c : Fin 4 → Fin 4 → ℝ) :
    ∑ q : Fin 7, sevenPointTriangleRule.weight q *
        (∑ i : Fin 4, ∑ j : Fin 4, if i.val + j.val ≤ 3 then
          c i j * (sevenPointTriangleRule.node q 0) ^ i.val *
            (sevenPointTriangleRule.node q 1) ^ j.val else 0) =
      ∫ x in refSimplex 2,
        ∑ i : Fin 4, ∑ j : Fin 4, if i.val + j.val ≤ 3 then
          c i j * (x 0) ^ i.val * (x 1) ^ j.val else 0 := by
  have hInt : ∀ i j : Fin 4,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if i.val + j.val ≤ 3 then c i j * (x 0) ^ i.val * (x 1) ^ j.val else 0)
        (refSimplex 2) volume := by
    intro i j
    split_ifs
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          c i j * (x 0) ^ i.val * (x 1) ^ j.val) :=
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow i.val)).mul
          ((PiLp.continuous_apply 2 _ 1).pow j.val)
      exact hcont.continuousOn.integrableOn_compact (isCompact_refSimplex 2)
    · exact integrableOn_zero
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hInt i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hInt _ j]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · have hrew : (∑ q : Fin 7, sevenPointTriangleRule.weight q *
        (c i j * (sevenPointTriangleRule.node q 0) ^ i.val *
          (sevenPointTriangleRule.node q 1) ^ j.val)) =
        c i j * ∑ q : Fin 7, sevenPointTriangleRule.weight q *
          ((sevenPointTriangleRule.node q 0) ^ i.val *
            (sevenPointTriangleRule.node q 1) ^ j.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hint_rew : (∫ x in refSimplex 2, c i j * (x 0) ^ i.val * (x 1) ^ j.val) =
        c i j * ∫ x in refSimplex 2, (x 0) ^ i.val * (x 1) ^ j.val := by
      rw [← integral_const_mul]
      congr 1; funext x; ring
    rw [hrew, hint_rew, sevenPointTriangleRule_exact_monomial hij]
  · simp

end Papers.arxiv_2207_03921
