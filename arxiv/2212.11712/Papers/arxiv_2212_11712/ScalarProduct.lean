module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2212_11712.BarycentricCoordinates

/-!
# Barycentric Scalar Product and Distance Formulas

This module formalizes the barycentric scalar-product and squared-distance formulas for generalized
barycentric coordinates and generalized displacement vectors on real modules equipped with symmetric
bilinear forms, together with their probabilistic expectation counterparts and Euclidean and
pseudo-Euclidean specializations:

1. **Weighted Huygens–Steiner / variance identity**: `Papers.arxiv_2212_11712.lemma1_bilinear`
   for any symmetric bilinear form $B$ and unit-sum weights $\sum_i w_i = 1$ (without sign
   restrictions), its nonnegative-weight specialization
   `Papers.arxiv_2212_11712.lemma1_nonneg`, the Euclidean barycenter optimality inequality
   `Papers.arxiv_2212_11712.barycenter_norm_sq_le`, and the probability-mass-function expectation
   identity `Papers.arxiv_2212_11712.lemma1_pmf`.
2. **Pairwise distance-matrix quadratic-form decomposition**:
   `Papers.arxiv_2212_11712.lemma2_double_sum` and `Papers.arxiv_2212_11712.lemma2_bilinear`
   for two unit-sum weight tuples $w_1, w_2 : \iota \to \mathbb{R}$, the nonnegative-weight
   specialization `Papers.arxiv_2212_11712.lemma2_nonneg`, and the independent two-sample
   expectation identity `Papers.arxiv_2212_11712.lemma2_pmf` with respect to
   `p.toMeasure.prod q.toMeasure`.
3. **Barycentric scalar product and squared distance**: `Papers.arxiv_2212_11712.theorem_bsp`,
   `Papers.arxiv_2212_11712.theorem_bsp_eq_neg_half_mul`,
   `Papers.arxiv_2212_11712.theorem_bsp_self`, and
   `Papers.arxiv_2212_11712.theorem_bsp_sqDist_of_isNormBaryCoords`, expressing $B(u, v)$,
   $B(u, u)$, and $B(p - q, p - q)$ via $\bar{u}^T (-\frac{1}{2} D) \bar{v}$ for arbitrary
   generalized displacement vectors $\bar{u}, \bar{v}$ and generalized normalized barycentric
   coordinates $a, b$.
4. **Euclidean and pseudo-Euclidean instantiations**:
   `Papers.arxiv_2212_11712.theorem_bsp_inner`,
   `Papers.arxiv_2212_11712.theorem_bsp_norm_sq`,
   `Papers.arxiv_2212_11712.theorem_bsp_dist_sq`,
   `Papers.arxiv_2212_11712.theorem_bsp_signedInner`, and
   `Papers.arxiv_2212_11712.theorem_bsp_signedInner_self` (with concrete overcomplete Euclidean
   and neutral pseudo-Euclidean witness evaluations placed in the applications module).

## Main declarations

- `Papers.arxiv_2212_11712.lemma1_bilinear`, `Papers.arxiv_2212_11712.lemma1_nonneg`,
  `Papers.arxiv_2212_11712.barycenter_norm_sq_le`, `Papers.arxiv_2212_11712.lemma1_pmf`
- `Papers.arxiv_2212_11712.lemma2_double_sum`, `Papers.arxiv_2212_11712.lemma2_bilinear`,
  `Papers.arxiv_2212_11712.lemma2_nonneg`, `Papers.arxiv_2212_11712.lemma2_pmf`
- `Papers.arxiv_2212_11712.theorem_bsp`, `Papers.arxiv_2212_11712.theorem_bsp_eq_neg_half_mul`,
  `Papers.arxiv_2212_11712.theorem_bsp_self`,
  `Papers.arxiv_2212_11712.theorem_bsp_sqDist_of_isNormBaryCoords`
- `Papers.arxiv_2212_11712.theorem_bsp_inner`, `Papers.arxiv_2212_11712.theorem_bsp_norm_sq`,
  `Papers.arxiv_2212_11712.theorem_bsp_dist_sq`,
  `Papers.arxiv_2212_11712.theorem_bsp_signedInner`,
  `Papers.arxiv_2212_11712.theorem_bsp_signedInner_self`

## Source correspondence

- `BaryProduct.tex`, Section 5:
  - `\label{L1}` and following Remark (lines 265–289): `lemma1_bilinear`, `lemma1_nonneg`,
    `barycenter_norm_sq_le`, `lemma1_pmf`.
  - `\label{L2}` and following Remark (lines 291–321): `lemma2_double_sum`, `lemma2_bilinear`,
    `lemma2_nonneg`, `lemma2_pmf`.
  - `\label{Thm}`, equation `\label{BSP}` (`(BSP)`), and following Remark (lines 246–257, 322–361):
    `theorem_bsp`, `theorem_bsp_eq_neg_half_mul`, `theorem_bsp_self`,
    `theorem_bsp_sqDist_of_isNormBaryCoords`, `theorem_bsp_inner`, `theorem_bsp_norm_sq`,
    `theorem_bsp_dist_sq`, `theorem_bsp_signedInner`, `theorem_bsp_signedInner_self`.

## Formalization Notes

In Section 5 of `BaryProduct.tex`, `\label{L1}` and `\label{L2}` state nonnegativity hypotheses
$\lambda_i, \nu_i \ge 0$, whereas the proof of `\label{Thm}` invokes `\label{L2}` on generalized
absolute barycentric coordinates, which need not be nonnegative; because the source proofs of
`\label{L1}` and `\label{L2}` use only the unit-sum condition $\sum_i w_i = 1$, `lemma1_bilinear`
and `lemma2_bilinear` omit the sign condition so `theorem_bsp` holds unconditionally, while
`lemma1_nonneg` and `lemma2_nonneg` record the nonnegative-weight specializations.
-/

public section

namespace Papers.arxiv_2212_11712

open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix

section BilinearIdentities

variable {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Weighted Huygens–Steiner identity for a symmetric bilinear form `B` and unit-sum weights
`∑ i, w i = 1`:
`∑ i, w i * B (y - x i) (y - x i) = B (y - c) (y - c) + ∑ i, w i * B (x i - c) (x i - c)`
where `c = ∑ j, w j • x j`. -/
theorem lemma1_bilinear {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (x : ι → M) (y : M)
    {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    ∑ i, w i * B (y - x i) (y - x i) =
      B (y - ∑ j, w j • x j) (y - ∑ j, w j • x j) +
        ∑ i, w i * B (x i - ∑ j, w j • x j) (x i - ∑ j, w j • x j) := by
  let c : M := ∑ j, w j • x j
  have hdiff (i : ι) :
      B (y - x i) (y - x i) =
        B (y - c) (y - c) + B (x i - c) (x i - c) - 2 * B (y - c) (x i - c) := by
    have hsub : y - x i = (y - c) - (x i - c) := by abel
    rw [hsub, bilin_sub_self hB]
  have hsum_zero : ∑ i, w i * B (y - c) (x i - c) = 0 := by
    have hlin : ∑ i, w i * B (y - c) (x i - c) = B (y - c) (∑ i, w i • (x i - c)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hvec : ∑ i, w i • (x i - c) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
      exact sub_self c
    rw [hlin, hvec, map_zero]
  calc
    ∑ i, w i * B (y - x i) (y - x i) =
        ∑ i, (w i * B (y - c) (y - c) + w i * B (x i - c) (x i - c) -
          2 * (w i * B (y - c) (x i - c))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiff i]
      ring
    _ = (∑ i, w i) * B (y - c) (y - c) + (∑ i, w i * B (x i - c) (x i - c)) -
          2 * ∑ i, w i * B (y - c) (x i - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = B (y - c) (y - c) + ∑ i, w i * B (x i - c) (x i - c) := by
      rw [hw, one_mul, hsum_zero]
      ring

/-- Specialization of `lemma1_bilinear` to nonnegative unit-sum weights `(∀ i, 0 ≤ w i)` and
`∑ i, w i = 1`. -/
theorem lemma1_nonneg {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (x : ι → M) (y : M)
    {w : ι → ℝ} (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) :
    ∑ i, w i * B (y - x i) (y - x i) =
      B (y - ∑ j, w j • x j) (y - ∑ j, w j • x j) +
        ∑ i, w i * B (x i - ∑ j, w j • x j) (x i - ∑ j, w j • x j) :=
  lemma1_bilinear hB x y hw.2

/-- Double-sum expansion
`w₁ ⬝ᵥ (sqDistMatrix B x *ᵥ w₂) = ∑ i, ∑ j, w₁ i * w₂ j * B (x i - x j) (x i - x j)`. -/
theorem lemma2_double_sum (B : LinearMap.BilinForm ℝ M) (x : ι → M) (w₁ w₂ : ι → ℝ) :
    w₁ ⬝ᵥ (sqDistMatrix B x *ᵥ w₂) =
      ∑ i, ∑ j, w₁ i * w₂ j * B (x i - x j) (x i - x j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, sqDistMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Three-term decomposition of `w₁ ⬝ᵥ (sqDistMatrix B x *ᵥ w₂)` for a symmetric bilinear form `B`
and unit-sum weight vectors `w₁, w₂ : ι → ℝ`. -/
theorem lemma2_bilinear {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (x : ι → M)
    {w₁ w₂ : ι → ℝ} (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ i, w₂ i = 1) :
    w₁ ⬝ᵥ (sqDistMatrix B x *ᵥ w₂) =
      (∑ i, w₁ i * B (x i - ∑ j, w₁ j • x j) (x i - ∑ j, w₁ j • x j)) +
        B (∑ j, w₁ j • x j - ∑ j, w₂ j • x j) (∑ j, w₁ j • x j - ∑ j, w₂ j • x j) +
        ∑ i, w₂ i * B (∑ j, w₂ j • x j - x i) (∑ j, w₂ j • x j - x i) := by
  let c₁ : M := ∑ j, w₁ j • x j
  let c₂ : M := ∑ j, w₂ j • x j
  rw [lemma2_double_sum]
  have hinner (i : ι) :
      ∑ j, w₁ i * w₂ j * B (x i - x j) (x i - x j) =
        w₁ i * B (c₂ - x i) (c₂ - x i) +
          w₁ i * ∑ j, w₂ j * B (c₂ - x j) (c₂ - x j) := by
    calc
      ∑ j, w₁ i * w₂ j * B (x i - x j) (x i - x j) =
          w₁ i * ∑ j, w₂ j * B (x i - x j) (x i - x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = w₁ i * (B (x i - c₂) (x i - c₂) + ∑ j, w₂ j * B (x j - c₂) (x j - c₂)) := by
        rw [lemma1_bilinear hB x (x i) hw₂]
      _ = w₁ i * B (c₂ - x i) (c₂ - x i) +
            w₁ i * ∑ j, w₂ j * B (c₂ - x j) (c₂ - x j) := by
        rw [mul_add, bilin_sub_comm B (x i) c₂]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [bilin_sub_comm B (x j) c₂]
  calc
    ∑ i, ∑ j, w₁ i * w₂ j * B (x i - x j) (x i - x j) =
        (∑ i, w₁ i * B (c₂ - x i) (c₂ - x i)) +
          (∑ i, w₁ i) * ∑ j, w₂ j * B (c₂ - x j) (c₂ - x j) := by
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (B (c₂ - c₁) (c₂ - c₁) + ∑ i, w₁ i * B (x i - c₁) (x i - c₁)) +
          ∑ j, w₂ j * B (c₂ - x j) (c₂ - x j) := by
      rw [lemma1_bilinear hB x c₂ hw₁, hw₁, one_mul]
    _ = (∑ i, w₁ i * B (x i - c₁) (x i - c₁)) + B (c₁ - c₂) (c₁ - c₂) +
          ∑ i, w₂ i * B (c₂ - x i) (c₂ - x i) := by
      rw [bilin_sub_comm B c₂ c₁]
      ring

/-- Specialization of `lemma2_bilinear` to nonnegative unit-sum weight vectors `w₁` and `w₂`. -/
theorem lemma2_nonneg {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (x : ι → M)
    {w₁ w₂ : ι → ℝ} (hw₁ : (∀ i, 0 ≤ w₁ i) ∧ ∑ i, w₁ i = 1)
    (hw₂ : (∀ i, 0 ≤ w₂ i) ∧ ∑ i, w₂ i = 1) :
    w₁ ⬝ᵥ (sqDistMatrix B x *ᵥ w₂) =
      (∑ i, w₁ i * B (x i - ∑ j, w₁ j • x j) (x i - ∑ j, w₁ j • x j)) +
        B (∑ j, w₁ j • x j - ∑ j, w₂ j • x j) (∑ j, w₁ j • x j - ∑ j, w₂ j • x j) +
        ∑ i, w₂ i * B (∑ j, w₂ j • x j - x i) (∑ j, w₂ j • x j - x i) :=
  lemma2_bilinear hB x hw₁.2 hw₂.2

/-- Barycentric scalar-product formula: for a symmetric bilinear form `B` and generalized
displacement vectors `ubar` of `u` and `vbar` of `v` with respect to `x`,
`B u v = ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix B x) *ᵥ vbar)`. -/
theorem theorem_bsp {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) {x : ι → M} {u v : M}
    {ubar vbar : ι → ℝ} (hu : IsDispVector x u ubar) (hv : IsDispVector x v vbar) :
    B u v = ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix B x) *ᵥ vbar) := by
  obtain ⟨ub, lb, hlb, hle⟩ := isDispVector_iff.mp hu
  obtain ⟨vb, nb, hnb, hne⟩ := isDispVector_iff.mp hv
  let le : ι → ℝ := lb + ubar
  let ne : ι → ℝ := nb + vbar
  let ue : M := u + ub
  let ve : M := v + vb
  obtain ⟨hlb_sum, hlb_eq⟩ := isNormBaryCoords_iff.mp hlb
  obtain ⟨hle_sum, hle_eq⟩ := isNormBaryCoords_iff.mp hle
  obtain ⟨hnb_sum, hnb_eq⟩ := isNormBaryCoords_iff.mp hnb
  obtain ⟨hne_sum, hne_eq⟩ := isNormBaryCoords_iff.mp hne
  have hubar : ubar = le - lb := by
    ext i
    simp [le]
  have hvbar : vbar = ne - nb := by
    ext i
    simp [ne]
  have hquad :
      ubar ⬝ᵥ (sqDistMatrix B x *ᵥ vbar) =
        le ⬝ᵥ (sqDistMatrix B x *ᵥ ne) + lb ⬝ᵥ (sqDistMatrix B x *ᵥ nb) -
          le ⬝ᵥ (sqDistMatrix B x *ᵥ nb) - lb ⬝ᵥ (sqDistMatrix B x *ᵥ ne) := by
    rw [hubar, hvbar, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub]
    ring
  have h1 := lemma2_bilinear hB x hle_sum hne_sum
  have h2 := lemma2_bilinear hB x hlb_sum hnb_sum
  have h3 := lemma2_bilinear hB x hle_sum hnb_sum
  have h4 := lemma2_bilinear hB x hlb_sum hne_sum
  rw [← hle_eq] at h1 h3
  rw [← hlb_eq] at h2 h4
  rw [← hne_eq] at h1 h4
  rw [← hnb_eq] at h2 h3
  have hcancel :
      ubar ⬝ᵥ (sqDistMatrix B x *ᵥ vbar) =
        B (ue - ve) (ue - ve) + B (ub - vb) (ub - vb) -
          B (ue - vb) (ue - vb) - B (ub - ve) (ub - ve) := by
    rw [hquad, h1, h2, h3, h4]
    ring
  have hbilin :
      B (ue - ve) (ue - ve) + B (ub - vb) (ub - vb) -
        B (ue - vb) (ue - vb) - B (ub - ve) (ub - ve) = -2 * B u v := by
    rw [bilin_sub_self hB ue ve, bilin_sub_self hB ub vb,
      bilin_sub_self hB ue vb, bilin_sub_self hB ub ve]
    have hu_eq : ue - ub = u := add_sub_cancel_right u ub
    have hv_eq : ve - vb = v := add_sub_cancel_right v vb
    have hexp : B u v = B ue ve + B ub vb - B ue vb - B ub ve := by
      rw [← hu_eq, ← hv_eq, LinearMap.map_sub₂, map_sub, map_sub]
      ring
    linarith
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hcancel, hbilin]
  ring

/-- Factored scalar form `B u v = -(1 / 2) * (ubar ⬝ᵥ (sqDistMatrix B x *ᵥ vbar))` of the
barycentric scalar-product formula. -/
theorem theorem_bsp_eq_neg_half_mul {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) {x : ι → M}
    {u v : M} {ubar vbar : ι → ℝ} (hu : IsDispVector x u ubar) (hv : IsDispVector x v vbar) :
    B u v = -(1 / 2 : ℝ) * (ubar ⬝ᵥ (sqDistMatrix B x *ᵥ vbar)) := by
  rw [theorem_bsp hB hu hv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Barycentric squared-norm formula: for a symmetric bilinear form `B` and any generalized
displacement vector `ubar` of `u`,
`B u u = ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix B x) *ᵥ ubar)`. -/
theorem theorem_bsp_self {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) {x : ι → M} {u : M}
    {ubar : ι → ℝ} (hu : IsDispVector x u ubar) :
    B u u = ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix B x) *ᵥ ubar) :=
  theorem_bsp hB hu hu

/-- Barycentric squared-distance formula between points `p, q : M` given any generalized normalized
barycentric coordinate tuples `a` of `p` and `b` of `q`:
`B (p - q) (p - q) = (a - b) ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix B x) *ᵥ (a - b))`. -/
theorem theorem_bsp_sqDist_of_isNormBaryCoords {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm)
    {x : ι → M} {p q : M} {a b : ι → ℝ} (ha : IsNormBaryCoords x p a)
    (hb : IsNormBaryCoords x q b) :
    B (p - q) (p - q) =
      (a - b) ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix B x) *ᵥ (a - b)) :=
  theorem_bsp_self hB (ha.sub_isDispVector hb)

end BilinearIdentities

section ProbabilisticAndEuclidean

private theorem isSymm_innerₗ (E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearMap.BilinForm.IsSymm (innerₗ E) :=
  ⟨fun u v ↦ by simp [real_inner_comm]⟩

private theorem sum_pmf_toReal_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i, (p i).toReal = 1 := by
  have hsum : ∑ i, p i = 1 := by simpa [tsum_fintype] using p.tsum_coe
  have htop : ∀ i ∈ (Finset.univ : Finset ι), p i ≠ ⊤ := fun i _ ↦ p.apply_ne_top i
  rw [← ENNReal.toReal_sum htop, hsum, ENNReal.toReal_one]

/-- On a real inner-product space, for any nonnegative unit-sum weights `w : ι → ℝ`, the squared
distance from `y` to the barycenter `∑ j, w j • x j` is bounded above by the weighted average
`∑ i, w i * ‖y - x i‖ ^ 2`. -/
theorem barycenter_norm_sq_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ι → E) (y : E) {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) :
    ‖y - ∑ j, w j • x j‖ ^ 2 ≤ ∑ i, w i * ‖y - x i‖ ^ 2 := by
  have hid := lemma1_bilinear (isSymm_innerₗ E) x y hw₁
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hid
  have hnonneg : 0 ≤ ∑ i, w i * ‖x i - ∑ j, w j • x j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₀ i) (sq_nonneg _)
  linarith

/-- Probabilistic Huygens–Steiner identity for a finite probability mass function `p : PMF ι` on a
real Hilbert space `E`:
`∫ i, ‖y - x i‖ ^ 2 ∂p.toMeasure =`
`‖y - ∫ j, x j ∂p.toMeasure‖ ^ 2 + ∫ i, ‖x i - ∫ j, x j ∂p.toMeasure‖ ^ 2 ∂p.toMeasure`. -/
theorem lemma1_pmf {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x : ι → E) (y : E) (p : PMF ι) :
    ∫ i, ‖y - x i‖ ^ 2 ∂p.toMeasure =
      ‖y - ∫ j, x j ∂p.toMeasure‖ ^ 2 +
        ∫ i, ‖x i - ∫ j, x j ∂p.toMeasure‖ ^ 2 ∂p.toMeasure := by
  cases nonempty_fintype ι
  rw [PMF.integral_eq_sum p x, PMF.integral_eq_sum p (fun i ↦ ‖y - x i‖ ^ 2),
    PMF.integral_eq_sum p (fun i ↦ ‖x i - ∑ j, (p j).toReal • x j‖ ^ 2)]
  simp only [smul_eq_mul]
  have hid := lemma1_bilinear (isSymm_innerₗ E) x y (sum_pmf_toReal_eq_one p)
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using hid

/-- Probabilistic pairwise squared-distance decomposition for two independent finite probability
mass functions `p q : PMF ι` on a real Hilbert space `E` under `p.toMeasure.prod q.toMeasure`. -/
theorem lemma2_pmf {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x : ι → E) (p q : PMF ι) :
    ∫ z : ι × ι, ‖x z.1 - x z.2‖ ^ 2 ∂(p.toMeasure.prod q.toMeasure) =
      (∫ i, ‖x i - ∫ j, x j ∂p.toMeasure‖ ^ 2 ∂p.toMeasure) +
        ‖(∫ j, x j ∂p.toMeasure) - ∫ j, x j ∂q.toMeasure‖ ^ 2 +
        ∫ i, ‖(∫ j, x j ∂q.toMeasure) - x i‖ ^ 2 ∂q.toMeasure := by
  cases nonempty_fintype ι
  have hlhs :
      ∫ z : ι × ι, ‖x z.1 - x z.2‖ ^ 2 ∂(p.toMeasure.prod q.toMeasure) =
        ∑ i, ∑ j, (p i).toReal * (q j).toReal * ‖x i - x j‖ ^ 2 := by
    rw [integral_fintype .of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton p i (MeasurableSet.singleton i),
      PMF.toMeasure_apply_singleton q j (MeasurableSet.singleton j),
      ENNReal.toReal_mul, smul_eq_mul]
  rw [hlhs, PMF.integral_eq_sum p x, PMF.integral_eq_sum q x,
    PMF.integral_eq_sum p (fun i ↦ ‖x i - ∑ j, (p j).toReal • x j‖ ^ 2),
    PMF.integral_eq_sum q (fun i ↦ ‖(∑ j, (q j).toReal • x j) - x i‖ ^ 2)]
  simp only [smul_eq_mul]
  have hid := lemma2_bilinear (isSymm_innerₗ E) x
    (sum_pmf_toReal_eq_one p) (sum_pmf_toReal_eq_one q)
  rw [lemma2_double_sum] at hid
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using hid

/-- Euclidean barycentric inner-product formula for generalized displacement vectors `ubar` of `u`
and `vbar` of `v` in a real inner-product space `E`. -/
theorem theorem_bsp_inner {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ι → E} {u v : E} {ubar vbar : ι → ℝ}
    (hu : IsDispVector x u ubar) (hv : IsDispVector x v vbar) :
    ⟪u, v⟫_ℝ = ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ E) x) *ᵥ vbar) := by
  simpa only [innerₗ_apply_apply] using theorem_bsp (isSymm_innerₗ E) hu hv

/-- Euclidean barycentric squared-norm formula for a generalized displacement vector `ubar` of
`u`. -/
theorem theorem_bsp_norm_sq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ι → E} {u : E} {ubar : ι → ℝ}
    (hu : IsDispVector x u ubar) :
    ‖u‖ ^ 2 = ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ E) x) *ᵥ ubar) := by
  rw [← real_inner_self_eq_norm_sq]
  exact theorem_bsp_inner hu hu

/-- Euclidean barycentric squared-distance formula between points `p, q : E` with generalized
normalized barycentric coordinate tuples `a` and `b`. -/
theorem theorem_bsp_dist_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ι → E} {p q : E} {a b : ι → ℝ}
    (ha : IsNormBaryCoords x p a) (hb : IsNormBaryCoords x q b) :
    dist p q ^ 2 =
      (a - b) ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ E) x) *ᵥ (a - b)) := by
  rw [dist_eq_norm]
  exact theorem_bsp_norm_sq (ha.sub_isDispVector hb)

/-- Pseudo-Euclidean barycentric scalar-product formula for `PseudoEuclidean.signedInner ε` on
`Fin m → ℝ`. -/
theorem theorem_bsp_signedInner {ι : Type*} [Fintype ι] {m : ℕ} (ε : Fin m → ℝ)
    {x : ι → Fin m → ℝ} {u v : Fin m → ℝ} {ubar vbar : ι → ℝ}
    (hu : IsDispVector x u ubar) (hv : IsDispVector x v vbar) :
    PseudoEuclidean.signedInner ε u v =
      ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (PseudoEuclidean.signedBilinForm ε) x) *ᵥ vbar) := by
  rw [PseudoEuclidean.signedInner_def]
  exact theorem_bsp (PseudoEuclidean.isSymm_signedBilinForm ε) hu hv

/-- Pseudo-Euclidean barycentric squared-norm formula for `PseudoEuclidean.signedInner ε` on
`Fin m → ℝ`. -/
theorem theorem_bsp_signedInner_self {ι : Type*} [Fintype ι] {m : ℕ} (ε : Fin m → ℝ)
    {x : ι → Fin m → ℝ} {u : Fin m → ℝ} {ubar : ι → ℝ}
    (hu : IsDispVector x u ubar) :
    PseudoEuclidean.signedInner ε u u =
      ubar ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (PseudoEuclidean.signedBilinForm ε) x) *ᵥ ubar) :=
  theorem_bsp_signedInner ε hu hu

end ProbabilisticAndEuclidean

end Papers.arxiv_2212_11712

end
