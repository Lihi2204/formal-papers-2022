module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Venkatesha, H. Aruna Kumara, "Quasi
   Yamabe Solitons on 3-Dimensional Contact Metric Manifolds with Q\varphi=\varphi Q",
   arXiv:2206.04898, https://arxiv.org/abs/2206.04898, DOI: https://doi.org/10.46298/cm.9695.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04898.ContactPreliminaries

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature of 3-Dimensional Contact Metric Manifolds with $Q\varphi = \varphi Q$

Curvature, Ricci-tensor, and Ricci-operator decompositions on `3`-dimensional contact metric
manifolds satisfying `Q φ = φ Q` (Equations (8), (9), (10), `484.tex:100-108`), together with the
Blair–Koufogiorgos–Sharma constancy and flatness results (Lemma 3.2, `484.tex:184-186`):

- `Q ξ = (tr l) ξ`, explicit formulas for `Ric(X, Y)`, `Q X`, and `R(X, Y) Z` in terms of the
  scalar curvature `r` and `tr l`.
- `l(X) = (tr l / 2) (X - η(X) ξ)` and `h²(X) = (1 - tr l / 2) (X - η(X) ξ)`.
- Constancy of `tr l`, `ξ(r) = 0`, and flatness (`R = 0`) when `tr l = 0`.

## Main declarations
- `Papers.arxiv_2206_04898.ricciOperator_ξ_eq_trace_lOp_smul`: `Q ξ = (tr l) ξ`.
- `Papers.arxiv_2206_04898.ricciTensor_eq_of_ricciCommutesPhi`: Equation (10) (`484.tex:107`).
- `Papers.arxiv_2206_04898.ricciOperator_eq_of_ricciCommutesPhi`: Equation (9) (`484.tex:103`).
- `Papers.arxiv_2206_04898.curvatureTensor_eq_of_ricciCommutesPhi`:
  Equation (8) (`484.tex:101-102`).
- `Papers.arxiv_2206_04898.lOp_eq_of_ricciCommutesPhi`,
  `Papers.arxiv_2206_04898.hOp_comp_hOp_eq_of_ricciCommutesPhi`.
- `Papers.arxiv_2206_04898.mvfderiv_trace_lOp_eq_zero_of_ricciCommutesPhi`,
  `Papers.arxiv_2206_04898.trace_lOp_const_of_ricciCommutesPhi`,
  `Papers.arxiv_2206_04898.mvfderiv_scalarCurvature_ξ_eq_zero`,
  `Papers.arxiv_2206_04898.curvatureTensor_eq_zero_of_trace_lOp_eq_zero`,
  `Papers.arxiv_2206_04898.curvatureTensor_eq_zero_of_trace_lOp_eq_zero_at`: Lemma 3.2.

## Source correspondence
- `484.tex` (`arXiv:2206.04898v1`):
  - Section 2 (`484.tex:100-108`):
    `curvatureTensor_eq_of_ricciCommutesPhi`, `ricciOperator_eq_of_ricciCommutesPhi`,
    `ricciTensor_eq_of_ricciCommutesPhi`.
  - Section 3 (`484.tex:184-186`): `mvfderiv_trace_lOp_eq_zero_of_ricciCommutesPhi`,
    `trace_lOp_const_of_ricciCommutesPhi`, `mvfderiv_scalarCurvature_ξ_eq_zero`,
    `curvatureTensor_eq_zero_of_trace_lOp_eq_zero`,
    `curvatureTensor_eq_zero_of_trace_lOp_eq_zero_at`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_04898

open Bundle CovariantDerivative FiberBundle Riemannian.Tensor TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section ThreeDimCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On any contact metric manifold with `Q φ = φ Q`, the Reeb field `ξ` is an eigenvector of the
Ricci operator `Q` with eigenvalue `tr l`. -/
theorem ricciOperator_ξ_eq_trace_lOp_smul {S : AlmostContactMetricStructure I M}
    (hq : RicciCommutesPhi S) (x : M) :
    ricciOperator I x (S.ξ x) =
      LinearMap.trace ℝ (TangentSpace I x) (lOp S x) • S.ξ x := by
  have hφQξ : S.φ x (ricciOperator I x (S.ξ x)) = 0 := by
    rw [← (ricciCommutesPhi_def S).mp hq x (S.ξ x), S.φ_ξ, map_zero]
  have hQξ : ricciOperator I x (S.ξ x) = S.η x (ricciOperator I x (S.ξ x)) • S.ξ x := by
    have h1 := S.φ_apply_φ x (ricciOperator I x (S.ξ x))
    rw [hφQξ, map_zero] at h1
    rw [← sub_eq_zero] at h1 ⊢
    convert h1 using 1
    abel
  rw [hQξ, ← S.inner_ξ_left, inner_ricciOperator_left, trace_lOp_eq_ricciTensor_ξ_ξ]

/-- Ricci tensor formula on a `3`-dimensional contact metric manifold with `Q φ = φ Q`
(Equation (10), `484.tex:107`):
`Ric(u, v) = (1 / 2)(r - tr l) ⟪u, v⟫ + (1 / 2)(3 tr l - r) η(u) η(v)`. -/
theorem ricciTensor_eq_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (1 / 2 : ℝ) * ((leviCivitaConnection I M).scalarCurvature x -
        LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) * inner ℝ u v +
      (1 / 2 : ℝ) * (3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) -
        (leviCivitaConnection I M).scalarCurvature x) * S.η x u * S.η x v := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  obtain ⟨b, hb2, hφ0, _, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη2 : S.η x (b 2) = 1 := by rw [hb2, S.η_ξ]
  have hcomm : ∀ p q, cov.ricciTensor x (b p) (b q) = cov.ricciTensor x (b q) (b p) :=
    fun p q ↦ IsMetricCompatible.ricciTensor_comm cov hmc ht x (b p) (b q)
  have h22 : cov.ricciTensor x (b 2) (b 2) = LinearMap.trace ℝ (TangentSpace I x) (lOp S x) := by
    rw [hb2, trace_lOp_eq_ricciTensor_ξ_ξ]
  have h02 : cov.ricciTensor x (b 0) (b 2) = 0 := by
    rw [hb2, ← inner_ricciOperator_left, ricciOperator_ξ_eq_trace_lOp_smul hq x,
      inner_smul_right, S.inner_ξ_right, hη0, mul_zero]
  have h12 : cov.ricciTensor x (b 1) (b 2) = 0 := by
    rw [hb2, ← inner_ricciOperator_left, ricciOperator_ξ_eq_trace_lOp_smul hq x,
      inner_smul_right, S.inner_ξ_right, hη1, mul_zero]
  have h01 : cov.ricciTensor x (b 0) (b 1) = 0 := by
    have h1 : cov.ricciTensor x (b 0) (b 1) = -cov.ricciTensor x (b 1) (b 0) := by
      rw [← inner_ricciOperator, ← hφ0, S.inner_φ_right,
        ← (ricciCommutesPhi_def S).mp hq x (b 0), hφ0, inner_ricciOperator, neg_inj]
    rw [hcomm 1 0] at h1
    linarith
  have h11 : cov.ricciTensor x (b 1) (b 1) = cov.ricciTensor x (b 0) (b 0) := by
    rw [← inner_ricciOperator, ← hφ0, (ricciCommutesPhi_def S).mp hq x (b 0), S.inner_φ_φ', hη0,
      mul_zero, sub_zero, inner_ricciOperator]
  have hscal : cov.scalarCurvature x =
      cov.ricciTensor x (b 0) (b 0) + cov.ricciTensor x (b 1) (b 1) +
        cov.ricciTensor x (b 2) (b 2) := by
    rw [cov.scalarCurvature_eq_sum x b, Fin.sum_univ_three]
  have h00 : cov.ricciTensor x (b 0) (b 0) =
      (1 / 2 : ℝ) * (cov.scalarCurvature x - LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) := by
    linarith
  have hbasis : ∀ i j : Fin 3,
      cov.ricciTensor x (b i) (b j) =
        (1 / 2 : ℝ) * (cov.scalarCurvature x - LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) *
            inner ℝ (b i) (b j) +
          (1 / 2 : ℝ) * (3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) -
            cov.scalarCurvature x) * S.η x (b i) * S.η x (b j) := by
    intro i j
    match i, j with
    | 0, 0 => rw [h00, hη0, b.inner_eq_one]; ring
    | 0, 1 => rw [h01, hη0, hη1, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]; ring
    | 0, 2 => rw [h02, hη0, hη2, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)]; ring
    | 1, 0 => rw [hcomm 1 0, h01, hη0, hη1, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]; ring
    | 1, 1 => rw [h11, h00, hη1, b.inner_eq_one]; ring
    | 1, 2 => rw [h12, hη1, hη2, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]; ring
    | 2, 0 => rw [hcomm 2 0, h02, hη0, hη2, b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]; ring
    | 2, 1 => rw [hcomm 2 1, h12, hη1, hη2, b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]; ring
    | 2, 2 => rw [h22, hη2, b.inner_eq_one]; ring
  have hu : u = ∑ i : Fin 3, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
  have hv : v = ∑ j : Fin 3, inner ℝ (b j) v • b j := (b.sum_repr' v).symm
  have hstep : ∀ i : Fin 3,
      cov.ricciTensor x (b i) v =
        (1 / 2 : ℝ) * (cov.scalarCurvature x - LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) *
            inner ℝ (b i) v +
          (1 / 2 : ℝ) * (3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) -
            cov.scalarCurvature x) * S.η x (b i) * S.η x v := by
    intro i
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, inner_sum, inner_smul_right,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbasis i j]
    ring
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sum_inner, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hstep i]
  ring

/-- Ricci operator formula on a `3`-dimensional contact metric manifold with `Q φ = φ Q`
(Equation (9), `484.tex:103`):
`Q u = (1 / 2)(r - tr l) u + (1 / 2)(3 tr l - r) η(u) ξ`. -/
theorem ricciOperator_eq_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      ((1 / 2 : ℝ) * ((leviCivitaConnection I M).scalarCurvature x -
        LinearMap.trace ℝ (TangentSpace I x) (lOp S x))) • u +
      ((1 / 2 : ℝ) * (3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) -
        (leviCivitaConnection I M).scalarCurvature x) * S.η x u) • S.ξ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, ricciTensor_eq_of_ricciCommutesPhi hdim hq x u v, inner_add_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, S.inner_ξ_left]

/-- Riemann curvature tensor formula on a `3`-dimensional contact metric manifold with `Q φ = φ Q`
(Equation (8), `484.tex:101-102`):
`R(u, v) w = (r / 2 - tr l)(⟪v, w⟫ u - ⟪u, w⟫ v) + (1 / 2)(3 tr l - r)(⟪v, w⟫ η(u) ξ -
  ⟪u, w⟫ η(v) ξ + η(v) η(w) u - η(u) η(w) v)`. -/
theorem curvatureTensor_eq_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      ((leviCivitaConnection I M).scalarCurvature x / 2 -
        LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) •
          (inner ℝ v w • u - inner ℝ u w • v) +
      ((1 / 2 : ℝ) * (3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) -
        (leviCivitaConnection I M).scalarCurvature x)) •
          ((inner ℝ v w * S.η x u) • S.ξ x - (inner ℝ u w * S.η x v) • S.ξ x +
            (S.η x v * S.η x w) • u - (S.η x u * S.η x w) • v) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  refine ext_inner_right ℝ fun z ↦ ?_
  have hRm : inner ℝ (cov.curvatureTensor x u v w) z =
      LinearMap.BilinForm.kulkarniNomizu (cov.schoutenTensor x)
        (innerₗ (TangentSpace I x)) u v w z := by
    rw [← cov.riemannCurvatureTensor_apply]
    exact IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
      cov hmc x hfin u v w z
  have hP : ∀ p q : TangentSpace I x, cov.schoutenTensor x p q =
      cov.ricciTensor x p q - cov.scalarCurvature x / 4 * inner ℝ p q := fun p q ↦ by
    rw [cov.schoutenTensor_apply x p q, hfin]
    norm_num
  change inner ℝ (cov.curvatureTensor x u v w) z = _
  rw [hRm, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [innerₗ_apply_apply, hP, cov, ricciTensor_eq_of_ricciCommutesPhi hdim hq x,
    inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]
  ring

/-- Action of `l = R(·, ξ) ξ` on a `3`-dimensional contact metric manifold with `Q φ = φ Q`:
`l(u) = (1 / 2)(tr l)(u - η(u) ξ)`. -/
theorem lOp_eq_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) (x : M) (u : TangentSpace I x) :
    lOp S x u =
      ((1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) •
        (u - S.η x u • S.ξ x) := by
  rw [lOp_def, curvatureTensor_eq_of_ricciCommutesPhi hdim hq x u (S.ξ x) (S.ξ x),
    S.inner_ξ_ξ, S.inner_ξ_right, S.η_ξ]
  module

/-- Identity `h²(u) = (1 - (1 / 2) tr l)(u - η(u) ξ)` on a `3`-dimensional contact metric manifold
with `Q φ = φ Q`. -/
theorem hOp_comp_hOp_eq_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    (x : M) (u : TangentSpace I x) :
    (hOp S x).comp (hOp S x) u =
      (1 - (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) •
        (u - S.η x u • S.ξ x) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  let D : TangentSpace I x :=
    leviCivitaConnection I M (fun y ↦ hOp S y (U y)) x (S.ξ x) -
      hOp S x (leviCivitaConnection I M U x (S.ξ x))
  have h1 : lOp S x (U x) =
      U x - S.η x (U x) • S.ξ x - (hOp S x).comp (hOp S x) (U x) + S.φ x D :=
    lOp_eq_sub_hOp_sq_add_φ_covDeriv_hOp hc hU x
  have h2 := lOp_eq_sub_hOp_sq_add_φ_covDeriv_hOp hc (S.contMDiff_φ_apply hU) x
  simp only [← S.φ_def] at h2
  have hcovφ : S.φ x (leviCivitaConnection I M (fun y ↦ hOp S y (S.φ y (U y))) x (S.ξ x) -
      hOp S x (leviCivitaConnection I M (fun y ↦ S.φ y (U y)) x (S.ξ x))) = D := by
    have hhh : (fun y ↦ hOp S y (S.φ y (U y))) = -(fun y ↦ S.φ y (hOp S y (U y))) :=
      funext fun y ↦ by rw [Pi.neg_apply, hOp_φ hc]
    have hcov1 : leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (U y))) x (S.ξ x) =
        S.φ x (leviCivitaConnection I M (fun y ↦ hOp S y (U y)) x (S.ξ x)) := by
      have h0 := covDerivPhi_ξ_eq_zero hc (contMDiff_hOp_apply S hU) x
      rw [S.covDerivPhi_def, sub_eq_zero] at h0
      exact h0
    have hcov2 : leviCivitaConnection I M (fun y ↦ S.φ y (U y)) x (S.ξ x) =
        S.φ x (leviCivitaConnection I M U x (S.ξ x)) := by
      have h0 := covDerivPhi_ξ_eq_zero hc hU x
      rw [S.covDerivPhi_def, sub_eq_zero] at h0
      exact h0
    have hmd_φh : MDiffAt (T% fun y ↦ S.φ y (hOp S y (U y))) x := by
      have h' := ((S.contMDiff_φ_apply (contMDiff_hOp_apply S hU)).contMDiffAt
        (x := x)).mdifferentiableAt (by simp)
      simpa only [← S.φ_def] using h'
    have hη_covhU : S.η x (leviCivitaConnection I M (fun y ↦ hOp S y (U y)) x (S.ξ x)) = 0 := by
      have hce := S.covDerivEta_eq_inner_covDeriv_ξ S.ξ (contMDiff_hOp_apply S hU) x
      have hη0 : (fun y ↦ S.η y (hOp S y (U y))) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ η_hOp S y (U y)
      rw [S.covDerivEta_def, covDeriv_ξ_ξ_eq_zero hc x, inner_zero_left, hη0, mvfderiv_const,
        zero_apply, zero_sub, neg_eq_zero] at hce
      exact hce
    rw [hhh, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.neg hmd_φh trivial,
      neg_apply, hcov1, hcov2, hOp_φ hc, map_sub, map_neg, map_neg, S.φ_apply_φ, S.φ_apply_φ,
      η_hOp, hη_covhU]
    simp only [D, zero_smul, add_zero]
    abel
  have h2φ := congrArg (S.φ x) h2
  rw [hcovφ, map_add, map_sub, map_sub, map_smul, S.φ_apply_φ, S.φ_ξ, smul_zero, sub_zero] at h2φ
  have hhφ2 : S.φ x ((hOp S x).comp (hOp S x) (S.φ x (U x))) =
      -((hOp S x).comp (hOp S x) (U x)) := by
    simp only [LinearMap.comp_apply, hOp_φ hc, map_neg, neg_neg, S.φ_apply_φ, η_hOp, zero_smul,
      add_zero]
  rw [hhφ2] at h2φ
  rw [lOp_eq_of_ricciCommutesPhi hdim hq x (U x)] at h1
  rw [lOp_eq_of_ricciCommutesPhi hdim hq x (S.φ x (U x)), S.η_φ, zero_smul, sub_zero, map_smul,
    S.φ_apply_φ] at h2φ
  have hdiff := congrArg₂ (· - ·) h1 h2φ
  have halg : (2 : ℝ) • ((hOp S x).comp (hOp S x) (U x)) =
      (2 - LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) • (U x - S.η x (U x) • S.ξ x) := by
    rw [← sub_eq_zero] at hdiff ⊢
    convert hdiff using 1
    module
  have hhalf := congrArg ((1 / 2 : ℝ) • ·) halg
  convert hhalf using 1 <;> module

private theorem contMDiff_trace_lOp (S : AlmostContactMetricStructure I M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) := by
  have hfun : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) =
      fun y ↦ (leviCivitaConnection I M).ricciTensor y (S.ξ y) (S.ξ y) :=
    funext fun y ↦ trace_lOp_eq_ricciTensor_ξ_ξ S y
  rw [hfun]
  intro y
  exact (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
    S.contMDiff_ξ.contMDiffAt S.contMDiff_ξ.contMDiffAt

private theorem derivRicciTensor_eq_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) (x : M)
    (u w z : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u w z =
      (1 / 2 : ℝ) * (mvfderiv I (leviCivitaConnection I M).scalarCurvature x z -
          mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) x z) *
          inner ℝ u w +
        (1 / 2 : ℝ) *
          (3 * mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) x z -
            mvfderiv I (leviCivitaConnection I M).scalarCurvature x z) *
          S.η x u * S.η x w +
        (1 / 2 : ℝ) * (3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) -
          (leviCivitaConnection I M).scalarCurvature x) *
          (inner ℝ (leviCivitaConnection I M S.ξ x z) u * S.η x w +
            S.η x u * inner ℝ (leviCivitaConnection I M S.ξ x z) w) := by
  let cov := leviCivitaConnection I M
  let r : M → ℝ := cov.scalarCurvature
  let trl : M → ℝ := fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, _, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)
  have hrd : MDiffAt r x := cov.contMDiff_scalarCurvature.contMDiffAt.mdifferentiableAt (by simp)
  have htd : MDiffAt trl x := (contMDiff_trace_lOp S).contMDiffAt.mdifferentiableAt (by simp)
  have hηU : MDiffAt (fun y ↦ S.η y (U y)) x := S.mdifferentiableAt_η_apply hU x
  have hηW : MDiffAt (fun y ↦ S.η y (W y)) x := S.mdifferentiableAt_η_apply hW x
  have hinn : MDiffAt (fun y ↦ inner ℝ (U y) (W y)) x :=
    (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hW :
      ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt (by simp)
  let A : M → ℝ := fun y ↦ (1 / 2 : ℝ) * (r y - trl y)
  let B : M → ℝ := fun y ↦ (1 / 2 : ℝ) * (3 * trl y - r y)
  have hAd : MDiffAt A x := (hrd.sub htd).const_smul (1 / 2 : ℝ)
  have hBd : MDiffAt B x := ((htd.const_smul (3 : ℝ)).sub hrd).const_smul (1 / 2 : ℝ)
  have hdA :
      mvfderiv I A x (Z x) = (1 / 2 : ℝ) * (mvfderiv I r x (Z x) - mvfderiv I trl x (Z x)) := by
    have hAeq : A = (1 / 2 : ℝ) • (r - trl) := rfl
    rw [hAeq, TauCeti.mvfderiv_const_smul_field, mvfderiv_sub hrd htd, smul_apply, sub_apply,
      smul_eq_mul]
  have hdB : mvfderiv I B x (Z x) =
      (1 / 2 : ℝ) * (3 * mvfderiv I trl x (Z x) - mvfderiv I r x (Z x)) := by
    have hBeq : B = (1 / 2 : ℝ) • ((3 : ℝ) • trl - r) := funext fun y ↦ by
      simp [B, smul_eq_mul]
    rw [hBeq, TauCeti.mvfderiv_const_smul_field, mvfderiv_sub (htd.const_smul (3 : ℝ)) hrd,
      TauCeti.mvfderiv_const_smul_field, smul_apply, sub_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
  have hd_inn : mvfderiv I (fun y ↦ inner ℝ (U y) (W y)) x (Z x) =
      inner ℝ (cov U x (Z x)) (W x) + inner ℝ (U x) (cov W x (Z x)) :=
    hmc.mvfderiv_inner_eq Z hUd hWd
  have hd_ηU : mvfderiv I (fun y ↦ S.η y (U y)) x (Z x) =
      inner ℝ (cov S.ξ x (Z x)) (U x) + S.η x (cov U x (Z x)) := by
    have hce := S.covDerivEta_eq_inner_covDeriv_ξ Z hU x
    rw [S.covDerivEta_def] at hce
    linarith
  have hd_ηW : mvfderiv I (fun y ↦ S.η y (W y)) x (Z x) =
      inner ℝ (cov S.ξ x (Z x)) (W x) + S.η x (cov W x (Z x)) := by
    have hce := S.covDerivEta_eq_inner_covDeriv_ξ Z hW x
    rw [S.covDerivEta_def] at hce
    linarith
  have hfun : (fun y ↦ cov.ricciTensor y (U y) (W y)) =
      A * (fun y ↦ inner ℝ (U y) (W y)) +
        B * ((fun y ↦ S.η y (U y)) * (fun y ↦ S.η y (W y))) := by
    funext y
    simp only [Pi.add_apply, Pi.mul_apply, A, B]
    rw [ricciTensor_eq_of_ricciCommutesPhi hdim hq y (U y) (W y)]
    ring
  have hderiv : mvfderiv I (fun y ↦ cov.ricciTensor y (U y) (W y)) x (Z x) =
      (A x * mvfderiv I (fun y ↦ inner ℝ (U y) (W y)) x (Z x) +
        inner ℝ (U x) (W x) * mvfderiv I A x (Z x)) +
      (B x * (S.η x (U x) * mvfderiv I (fun y ↦ S.η y (W y)) x (Z x) +
        S.η x (W x) * mvfderiv I (fun y ↦ S.η y (U y)) x (Z x)) +
        S.η x (U x) * S.η x (W x) * mvfderiv I B x (Z x)) := by
    rw [hfun, mvfderiv_add (hAd.mul hinn) (hBd.mul (hηU.mul hηW)), add_apply,
      mvfderiv_mul hAd hinn, mvfderiv_mul hBd (hηU.mul hηW), mvfderiv_mul hηU hηW]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  rw [cov.derivRicciTensor_apply hUd hWd (Z x), hderiv, hdA, hdB, hd_inn, hd_ηU, hd_ηW,
    ricciTensor_eq_of_ricciCommutesPhi hdim hq x (cov U x (Z x)) (W x),
    ricciTensor_eq_of_ricciCommutesPhi hdim hq x (U x) (cov W x (Z x))]
  dsimp only [A, B, r, trl, cov]
  ring

private theorem mvfderiv_trace_lOp_eq_smul_η {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    (x : M) :
    (∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) x v =
        mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) x (S.ξ x) *
          S.η x v) ∧
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x (S.ξ x) =
        2 * mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) x (S.ξ x) := by
  let cov := leviCivitaConnection I M
  let r : M → ℝ := cov.scalarCurvature
  let trl : M → ℝ := fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  obtain ⟨b, hb2, _, _, _⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη2 : S.η x (b 2) = 1 := by rw [hb2, S.η_ξ]
  have hsum_ξ : ∑ i : Fin 3, inner ℝ (cov S.ξ x (b i)) (b i) = 0 := by
    have hterm : ∀ i : Fin 3,
        inner ℝ (cov S.ξ x (b i)) (b i) =
          -inner ℝ (b i) (((S.φ x).comp (hOp S x)) (b i)) := fun i ↦ by
      rw [covDeriv_ξ_eq, inner_sub_left, inner_neg_left, S.inner_φ_self, neg_zero, zero_sub,
        real_inner_comm, LinearMap.comp_apply]
    simp_rw [hterm, Finset.sum_neg_distrib, ← LinearMap.trace_eq_sum_inner _ b,
      trace_φ_comp_hOp hc x, neg_zero]
  have hsum_η : ∀ v : TangentSpace I x,
      ∑ i : Fin 3, S.η x (b i) * inner ℝ (cov S.ξ x (b i)) v = 0 := fun v ↦ by
    rw [Fin.sum_univ_three, hη0, hη1, hη2, zero_mul, zero_mul, one_mul, zero_add, zero_add, hb2,
      covDeriv_ξ_ξ_eq_zero hc x, inner_zero_left]
  have hsum_repr : ∀ (L : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x),
      ∑ i : Fin 3, L (b i) * inner ℝ (b i) v = L v := fun L v ↦ by
    have h : ∑ i : Fin 3, inner ℝ (b i) v • b i = v := b.sum_repr' v
    calc ∑ i : Fin 3, L (b i) * inner ℝ (b i) v
        = ∑ i : Fin 3, L (inner ℝ (b i) v • b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
      _ = L (∑ i : Fin 3, inner ℝ (b i) v • b i) := (map_sum L _ _).symm
      _ = L v := by rw [h]
  have hmain : ∀ v : TangentSpace I x,
      mvfderiv I trl x v = (3 * mvfderiv I trl x (S.ξ x) - mvfderiv I r x (S.ξ x)) * S.η x v := by
    intro v
    have hbi := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b v
    have hdiv : ∑ i : Fin 3, cov.derivRicciTensor x (b i) v (b i) =
        (1 / 2 : ℝ) * (mvfderiv I r x v - mvfderiv I trl x v) +
          (1 / 2 : ℝ) * (3 * mvfderiv I trl x (S.ξ x) - mvfderiv I r x (S.ξ x)) * S.η x v := by
      have hterm : ∀ i : Fin 3,
          cov.derivRicciTensor x (b i) v (b i) =
            ((1 / 2 : ℝ) * (mvfderiv I r x (b i) * inner ℝ (b i) v) -
              (1 / 2 : ℝ) * (mvfderiv I trl x (b i) * inner ℝ (b i) v)) +
            (1 / 2 : ℝ) * S.η x v *
              ((3 * mvfderiv I trl x (b i) - mvfderiv I r x (b i)) * S.η x (b i)) +
            ((1 / 2 : ℝ) * (3 * trl x - r x) * S.η x v *
              inner ℝ (cov S.ξ x (b i)) (b i) +
              (1 / 2 : ℝ) * (3 * trl x - r x) *
                (S.η x (b i) * inner ℝ (cov S.ξ x (b i)) v)) := fun i ↦ by
        rw [derivRicciTensor_eq_of_ricciCommutesPhi hdim hq x (b i) v (b i)]
        dsimp only [cov, r, trl]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_repr (mvfderiv I r x) v, hsum_repr (mvfderiv I trl x) v,
        hsum_ξ, hsum_η v, mul_zero, add_zero]
      have hηsum : ∑ i : Fin 3, (3 * mvfderiv I trl x (b i) - mvfderiv I r x (b i)) * S.η x (b i) =
          3 * mvfderiv I trl x (S.ξ x) - mvfderiv I r x (S.ξ x) := by
        rw [Fin.sum_univ_three, hη0, hη1, hη2, mul_zero, mul_zero, mul_one, zero_add, zero_add, hb2]
      rw [hηsum]
      ring
    linarith
  have hξ : mvfderiv I r x (S.ξ x) = 2 * mvfderiv I trl x (S.ξ x) := by
    have h0 := hmain (S.ξ x)
    rw [S.η_ξ, mul_one] at h0
    linarith
  refine ⟨fun v ↦ ?_, hξ⟩
  have h0 := hmain v
  rw [hξ] at h0
  linarith

/-- On a `3`-dimensional contact metric manifold with `Q φ = φ Q`, the differential of `tr l`
vanishes everywhere (`d(tr l) = 0`). -/
theorem mvfderiv_trace_lOp_eq_zero_of_ricciCommutesPhi {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    (x : M) :
    mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)) x = 0 := by
  let cov := leviCivitaConnection I M
  let trl : M → ℝ := fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (lOp S y)
  let α : M → ℝ := fun y ↦ mvfderiv I trl y (S.ξ y)
  have hgrad_eq : mgradient I trl = α • S.ξ := by
    funext y
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_mgradient, (mvfderiv_trace_lOp_eq_smul_η hc hdim hq y).1 v, Pi.smul_apply',
      inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad_sm : CMDiff ∞ (T% (mgradient I trl)) :=
    contMDiff_mgradient (I := I) (f := trl) (n := ∞) (by simpa using contMDiff_trace_lOp S)
  have hα_eq : α = fun y ↦ inner ℝ (mgradient I trl y) (S.ξ y) :=
    funext fun y ↦ (inner_mgradient (S.ξ y)).symm
  have hα_cm : ContMDiff I 𝓘(ℝ) ∞ α := by
    rw [hα_eq]
    exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      hgrad_sm S.contMDiff_ξ
  have hαd : MDiffAt α x := hα_cm.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  obtain ⟨b, hb2, hφ0, hφ1, _⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hsymm : hessian I trl x (b 0) (b 1) = hessian I trl x (b 1) (b 0) :=
    hessian_symm x ((contMDiff_trace_lOp S).of_le (by simp)).contMDiffAt (b 0) (b 1)
  have hhess : ∀ u v : TangentSpace I x,
      hessian I trl x u v = α x * inner ℝ (cov S.ξ x u) v + mvfderiv I α x u * S.η x v := by
    intro u v
    rw [hessian_def, hgrad_eq, cov.covariantDerivative_smul_section_apply hαd hξd u,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      S.inner_ξ_left]
  rw [hhess (b 0) (b 1), hhess (b 1) (b 0), hη0, hη1, mul_zero, mul_zero, add_zero, add_zero,
    covDeriv_ξ_eq, covDeriv_ξ_eq, hφ0, hφ1, inner_sub_left, inner_neg_left, b.inner_eq_one,
    inner_sub_left, inner_neg_left, inner_neg_left, neg_neg, b.inner_eq_one,
    inner_φ_hOp_symm hc x (b 0) (b 1)] at hsymm
  have hα0 : α x = 0 := by linarith
  ext v
  rw [zero_apply, (mvfderiv_trace_lOp_eq_smul_η hc hdim hq x).1 v]
  dsimp only [α] at hα0
  rw [hα0, zero_mul]

/-- On a connected `3`-dimensional contact metric manifold with `Q φ = φ Q`, `tr l` is constant
everywhere (Lemma 3.2). -/
theorem trace_lOp_const_of_ricciCommutesPhi [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) (x y : M) :
    LinearMap.trace ℝ (TangentSpace I x) (lOp S x) =
      LinearMap.trace ℝ (TangentSpace I y) (lOp S y) := by
  have hmd : MDifferentiable I 𝓘(ℝ) (fun z ↦ LinearMap.trace ℝ (TangentSpace I z) (lOp S z)) :=
    (contMDiff_trace_lOp S).mdifferentiable (by simp)
  have hzero : ∀ z : M,
      mfderiv I 𝓘(ℝ) (fun z ↦ LinearMap.trace ℝ (TangentSpace I z) (lOp S z)) z = 0 :=
    fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp
      (mvfderiv_trace_lOp_eq_zero_of_ricciCommutesPhi hc hdim hq z)
  exact hmd.apply_eq_of_mfderiv_eq_zero hzero x y

/-- On a `3`-dimensional contact metric manifold with `Q φ = φ Q`, the scalar curvature `r`
satisfies `ξ(r) = 0` everywhere (Lemma 3.2). -/
theorem mvfderiv_scalarCurvature_ξ_eq_zero {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x (S.ξ x) = 0 := by
  have h := (mvfderiv_trace_lOp_eq_smul_η hc hdim hq x).2
  rw [mvfderiv_trace_lOp_eq_zero_of_ricciCommutesPhi hc hdim hq x, zero_apply, mul_zero] at h
  exact h

private theorem exists_nonzero_hOp_eigenvector_of_trace_lOp_eq_zero
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S) {x : M}
    (hl : LinearMap.trace ℝ (TangentSpace I x) (lOp S x) = 0) :
    ∃ w₀ : TangentSpace I x, w₀ ≠ 0 ∧ S.η x w₀ = 0 ∧ hOp S x w₀ = w₀ := by
  obtain ⟨b, hb2, hφ0, _, _⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hsq0 : hOp S x (hOp S x (b 0)) = b 0 := by
    have h := hOp_comp_hOp_eq_of_ricciCommutesPhi hc hdim hq x (b 0)
    rw [LinearMap.comp_apply, hl, mul_zero, sub_zero, one_smul, hη0, zero_smul, sub_zero] at h
    exact h
  by_cases hne : b 0 + hOp S x (b 0) = 0
  · refine ⟨b 1, ?_, hη1, ?_⟩
    · intro hb1
      have h1 : ‖b 1‖ = 1 := b.norm_eq_one 1
      rw [hb1, norm_zero] at h1
      norm_num at h1
    · have hh0 : hOp S x (b 0) = -b 0 := eq_neg_of_add_eq_zero_right hne
      rw [← hφ0, hOp_φ hc, hh0, map_neg, neg_neg]
  · refine ⟨b 0 + hOp S x (b 0), hne, ?_, ?_⟩
    · rw [map_add, hη0, η_hOp, add_zero]
    · rw [map_add, hsq0, add_comm]

private theorem curvatureTensor_apply_ξ_eq_zero_of_trace_lOp_eq_zero
    {S : AlmostContactMetricStructure I M} (hdim : Module.finrank ℝ E = 3)
    (hq : RicciCommutesPhi S) {y : M}
    (hl : LinearMap.trace ℝ (TangentSpace I y) (lOp S y) = 0)
    (u v : TangentSpace I y) :
    (leviCivitaConnection I M).curvatureTensor y u v (S.ξ y) = 0 := by
  rw [curvatureTensor_eq_of_ricciCommutesPhi hdim hq y u v (S.ξ y), hl, S.inner_ξ_right,
    S.inner_ξ_right, S.η_ξ]
  module

private theorem exists_orthonormalBasis_of_orthogonal_triple
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hdim : Module.finrank ℝ F = 3) {e₁ e₂ e₃ : F} (he₁ : e₁ ≠ 0)
    (h22 : inner ℝ e₂ e₂ = inner ℝ e₁ e₁) (h12 : inner ℝ e₁ e₂ = 0)
    (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) (h33 : inner ℝ e₃ e₃ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ F,
      b 0 = ‖e₁‖⁻¹ • e₁ ∧ b 1 = ‖e₁‖⁻¹ • e₂ ∧ b 2 = e₃ := by
  have hn : ‖e₁‖ ≠ 0 := norm_ne_zero_iff.mpr he₁
  have h11 : inner ℝ e₁ e₁ = ‖e₁‖ ^ 2 := real_inner_self_eq_norm_sq e₁
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, h12]
  have h31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, h13]
  have h32 : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, h23]
  let v : Fin 3 → F := ![‖e₁‖⁻¹ • e₁, ‖e₁‖⁻¹ • e₂, e₃]
  have hv00 : inner ℝ (v 0) (v 0) = 1 := by
    simp only [v, Matrix.cons_val_zero, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h11]
    field_simp
  have hv11 : inner ℝ (v 1) (v 1) = 1 := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h22, h11]
    field_simp
  have hv01 : inner ℝ (v 0) (v 1) = 0 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h12, mul_zero]
  have hv02 : inner ℝ (v 0) (v 2) = 0 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      inner_smul_left, RCLike.conj_to_real, h13, mul_zero]
  have hv10 : inner ℝ (v 1) (v 0) = 0 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h21, mul_zero]
  have hv12 : inner ℝ (v 1) (v 2) = 0 := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, inner_smul_left, RCLike.conj_to_real, h23, mul_zero]
  have hv20 : inner ℝ (v 2) (v 0) = 0 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      inner_smul_right, h31, mul_zero]
  have hv21 : inner ℝ (v 2) (v 1) = 0 := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, inner_smul_right, h32, mul_zero]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    match i, j with
    | 0, 0 => simpa using hv00
    | 0, 1 => simpa using hv01
    | 0, 2 => simpa using hv02
    | 1, 0 => simpa using hv10
    | 1, 1 => simpa using hv11
    | 1, 2 => simpa using hv12
    | 2, 0 => simpa using hv20
    | 2, 1 => simpa using hv21
    | 2, 2 => simpa [v] using h33
  let bas := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hdim])
  have hbas : (bas : Fin 3 → F) = v := by ext i; simp [bas]
  refine ⟨bas.toOrthonormalBasis (hbas.symm ▸ horth), ?_, ?_, ?_⟩ <;> simp [hbas, v]

/-- On a `3`-dimensional contact metric manifold with `Q φ = φ Q`, if `tr l = 0` everywhere, then
the Riemann curvature tensor vanishes identically (flatness, Lemma 3.2). -/
theorem curvatureTensor_eq_zero_of_trace_lOp_eq_zero {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    (hl : ∀ y : M, LinearMap.trace ℝ (TangentSpace I y) (lOp S y) = 0) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x = 0 := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : ∀ {X Y : Π y : M, TangentSpace I y} {y : M},
      MDiffAt (T% X) y → MDiffAt (T% Y) y →
      cov Y y (X y) - cov X y (Y y) = mlieBracket I X Y y :=
    cov.torsion_eq_zero_iff.mp
      (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have hmd : ∀ {X : Π y : M, TangentSpace I y} {y : M}, CMDiff ∞ (T% X) → MDiffAt (T% X) y :=
    fun hX ↦ hX.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨w₀, hw₀_ne, hw₀_η, hw₀_h⟩ :=
    exists_nonzero_hOp_eigenvector_of_trace_lOp_eq_zero hc hdim hq (hl x)
  obtain ⟨V, hV, hVx⟩ := exists_contMDiff_section_eq I E ∞ w₀
  let W₀ : Π y : M, TangentSpace I y :=
    (V - (fun y ↦ S.η y (V y)) • S.ξ) + fun y ↦ hOp S y (V y)
  have hW₀ : CMDiff ∞ (T% W₀) :=
    (hV.sub_section ((S.contMDiff_η_apply hV).smul_section S.contMDiff_ξ)).add_section
      (contMDiff_hOp_apply S hV)
  let Z₀ : Π y : M, TangentSpace I y := fun y ↦ S.φ y (W₀ y)
  have hZ₀ : CMDiff ∞ (T% Z₀) := S.contMDiff_φ_apply hW₀
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hηW₀ : ∀ y : M, S.η y (W₀ y) = 0 := fun y ↦ by
    simp only [W₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply', map_add, map_sub, map_smul,
      smul_eq_mul, S.η_ξ, mul_one, sub_self, η_hOp, zero_add]
  have hhW₀ : ∀ y : M, hOp S y (W₀ y) = W₀ y := fun y ↦ by
    have hhsq := hOp_comp_hOp_eq_of_ricciCommutesPhi hc hdim hq y (V y)
    rw [LinearMap.comp_apply, hl y, mul_zero, sub_zero, one_smul] at hhsq
    simp only [W₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply', map_add, map_sub, map_smul,
      hOp_ξ hc, smul_zero, sub_zero, hhsq]
    abel
  have hW₀x : W₀ x = (2 : ℝ) • w₀ := by
    simp only [W₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply', hVx, hw₀_η, zero_smul, sub_zero,
      hw₀_h]
    module
  have hW₀x_ne : W₀ x ≠ 0 := by rw [hW₀x]; exact smul_ne_zero two_ne_zero hw₀_ne
  have hηZ₀ : ∀ y : M, S.η y (Z₀ y) = 0 := fun y ↦ S.η_φ y (W₀ y)
  have hφZ₀ : ∀ y : M, S.φ y (Z₀ y) = -W₀ y := fun y ↦ by
    dsimp only [Z₀]; rw [S.φ_apply_φ, hηW₀ y, zero_smul, add_zero]
  have hhZ₀ : ∀ y : M, hOp S y (Z₀ y) = -Z₀ y := fun y ↦ by
    dsimp only [Z₀]; rw [hOp_φ hc, hhW₀ y]
  have hinn_ZW : ∀ y : M, inner ℝ (Z₀ y) (W₀ y) = 0 := fun y ↦ S.inner_φ_self y (W₀ y)
  have hinn_ZZ : ∀ y : M, inner ℝ (Z₀ y) (Z₀ y) = inner ℝ (W₀ y) (W₀ y) := fun y ↦ by
    dsimp only [Z₀]; rw [S.inner_φ_φ', hηW₀ y, mul_zero, sub_zero]
  have hcovξ_Z₀ : ∀ y : M, cov S.ξ y (Z₀ y) = 0 := fun y ↦ by
    rw [covDeriv_ξ_eq, hhZ₀ y, map_neg, sub_neg_eq_add, neg_add_cancel]
  have hcovξ_W₀ : ∀ y : M, cov S.ξ y (W₀ y) = (-2 : ℝ) • Z₀ y := fun y ↦ by
    rw [covDeriv_ξ_eq, hhW₀ y]
    change -Z₀ y - Z₀ y = (-2 : ℝ) • Z₀ y
    module
  have hinn_covξ_W₀ : ∀ (y : M) (u : TangentSpace I y), inner ℝ (cov S.ξ y u) (W₀ y) = 0 := by
    intro y u
    rw [covDeriv_ξ_eq, inner_sub_left, inner_neg_left, S.inner_φ_left,
      inner_φ_hOp_symm hc y u (W₀ y), hhW₀ y]
    change -(-inner ℝ u (Z₀ y)) - inner ℝ (Z₀ y) u = 0
    rw [real_inner_comm]
    ring
  have hinn_covξ_Z₀ : ∀ (y : M) (u : TangentSpace I y),
      inner ℝ (cov S.ξ y u) (Z₀ y) = -2 * inner ℝ u (W₀ y) := by
    intro y u
    rw [covDeriv_ξ_eq, inner_sub_left, inner_neg_left, S.inner_φ_left, hφZ₀ y,
      inner_φ_hOp_symm hc y u (Z₀ y), hhZ₀ y, map_neg, hφZ₀ y, inner_neg_left, inner_neg_right,
      inner_neg_left, real_inner_comm (W₀ y) u]
    ring
  have hinn_covZ₀_ξ_W₀ : ∀ y : M, inner ℝ (cov Z₀ y (S.ξ y)) (W₀ y) = 0 := by
    intro y
    have h0 : cov.curvatureTensor y (S.ξ y) (Z₀ y) (S.ξ y) = 0 :=
      curvatureTensor_apply_ξ_eq_zero_of_trace_lOp_eq_zero hdim hq (hl y) (S.ξ y) (Z₀ y)
    have h1 : (fun p ↦ cov S.ξ p (Z₀ p)) = (0 : Π p : M, TangentSpace I p) := funext hcovξ_Z₀
    have h2 : (fun p ↦ cov S.ξ p (S.ξ p)) = (0 : Π p : M, TangentSpace I p) :=
      funext (covDeriv_ξ_ξ_eq_zero hc)
    rw [cov.curvatureTensor_apply y hξ hZ₀ hξ, curvatureOperator_apply, h1, h2] at h0
    simp only [cov.isCovariantDerivativeOnUniv.zero trivial, zero_apply, sub_zero, zero_sub,
      ← ht (hmd hξ) (hmd hZ₀), hcovξ_Z₀ y, neg_eq_zero] at h0
    have hdot := congrArg (fun q ↦ inner ℝ q (Z₀ y)) h0
    rw [inner_zero_left, hinn_covξ_Z₀ y] at hdot
    linarith
  have hcurv_WZξ : ∀ y : M,
      (2 : ℝ) • cov Z₀ y (Z₀ y) - cov S.ξ y (cov Z₀ y (W₀ y) - cov W₀ y (Z₀ y)) = 0 := by
    intro y
    have h0 : cov.curvatureTensor y (W₀ y) (Z₀ y) (S.ξ y) = 0 :=
      curvatureTensor_apply_ξ_eq_zero_of_trace_lOp_eq_zero hdim hq (hl y) (W₀ y) (Z₀ y)
    have h1 : (fun p ↦ cov S.ξ p (Z₀ p)) = (0 : Π p : M, TangentSpace I p) := funext hcovξ_Z₀
    have h3 : (fun p ↦ cov S.ξ p (W₀ p)) = (fun _ : M ↦ (-2 : ℝ)) • Z₀ := funext hcovξ_W₀
    have hsm : cov ((fun _ : M ↦ (-2 : ℝ)) • Z₀) y (Z₀ y) = (-2 : ℝ) • cov Z₀ y (Z₀ y) := by
      rw [cov.covariantDerivative_smul_section_apply mdifferentiableAt_const (hmd hZ₀) (Z₀ y),
        mvfderiv_const, zero_apply, zero_smul, add_zero]
    rw [cov.curvatureTensor_apply y hW₀ hZ₀ hξ, curvatureOperator_apply, h1, h3,
      cov.isCovariantDerivativeOnUniv.zero trivial, zero_apply, hsm,
      ← ht (hmd hW₀) (hmd hZ₀)] at h0
    rw [← h0]
    module
  have hinn_covZ₀_Z₀_W₀ : ∀ y : M, inner ℝ (cov Z₀ y (Z₀ y)) (W₀ y) = 0 := fun y ↦ by
    have hdot := congrArg (fun q ↦ inner ℝ q (W₀ y)) (hcurv_WZξ y)
    rw [inner_zero_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      hinn_covξ_W₀ y, sub_zero] at hdot
    linarith
  have hinn_covZ₀_W₀_W₀ : ∀ y : M, inner ℝ (cov Z₀ y (W₀ y)) (W₀ y) = 0 := fun y ↦ by
    have hnorm_eq : (fun p ↦ inner ℝ (Z₀ p) (Z₀ p)) = fun p ↦ inner ℝ (W₀ p) (W₀ p) :=
      funext hinn_ZZ
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f y (Z₀ y)) hnorm_eq
    rw [hmc.mvfderiv_inner_eq Z₀ (hmd hZ₀) (hmd hZ₀),
      hmc.mvfderiv_inner_eq Z₀ (hmd hW₀) (hmd hW₀)] at hd
    dsimp only at hd
    have hnorm_deriv : inner ℝ (cov Z₀ y (Z₀ y)) (Z₀ y) = inner ℝ (cov W₀ y (Z₀ y)) (W₀ y) := by
      linarith [hd, real_inner_comm (Z₀ y) (cov Z₀ y (Z₀ y)),
        real_inner_comm (W₀ y) (cov W₀ y (Z₀ y))]
    have hdot := congrArg (fun q ↦ inner ℝ q (Z₀ y)) (hcurv_WZξ y)
    rw [inner_zero_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      hinn_covξ_Z₀ y, inner_sub_left] at hdot
    linarith
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_orthonormalBasis_of_orthogonal_triple hfin hW₀x_ne
    (hinn_ZZ x) (by rw [real_inner_comm]; exact hinn_ZW x)
    (by rw [S.inner_ξ_right]; exact hηW₀ x) (by rw [S.inner_ξ_right]; exact hηZ₀ x)
    (S.inner_ξ_ξ x)
  have hinn_covZ₀_Z₀_ξ : inner ℝ (cov Z₀ x (Z₀ x)) (S.ξ x) = 0 := by
    have h0 : (fun y ↦ inner ℝ (Z₀ y) (S.ξ y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [S.inner_ξ_right, hηZ₀ y]
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (Z₀ x)) h0
    rw [hmc.mvfderiv_inner_eq Z₀ (hmd hZ₀) (hmd hξ), mvfderiv_const, zero_apply] at hd
    dsimp only at hd
    rw [hcovξ_Z₀ x, inner_zero_right, add_zero] at hd
    exact hd
  have hinn_covW₀_W₀_Z₀ : inner ℝ (cov W₀ x (W₀ x)) (Z₀ x) = 0 := by
    have h0 : (fun y ↦ inner ℝ (W₀ y) (Z₀ y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [real_inner_comm, hinn_ZW y]
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (W₀ x)) h0
    rw [hmc.mvfderiv_inner_eq W₀ (hmd hW₀) (hmd hZ₀), mvfderiv_const, zero_apply] at hd
    dsimp only at hd
    linarith [hd, hinn_covZ₀_W₀_W₀ x, real_inner_comm (W₀ x) (cov Z₀ x (W₀ x))]
  have hinn_covW₀_Z₀_Z₀ : inner ℝ (cov W₀ x (Z₀ x)) (Z₀ x) = 0 := by
    have h0 : (fun y ↦ inner ℝ (W₀ y) (Z₀ y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [real_inner_comm, hinn_ZW y]
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (Z₀ x)) h0
    rw [hmc.mvfderiv_inner_eq Z₀ (hmd hW₀) (hmd hZ₀), mvfderiv_const, zero_apply] at hd
    dsimp only at hd
    linarith [hd, hinn_covZ₀_Z₀_W₀ x, real_inner_comm (W₀ x) (cov Z₀ x (Z₀ x))]
  have hinn_covW₀_Z₀_ξ : inner ℝ (cov W₀ x (Z₀ x)) (S.ξ x) = 0 := by
    have h0 : (fun y ↦ inner ℝ (W₀ y) (S.ξ y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [S.inner_ξ_right, hηW₀ y]
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (Z₀ x)) h0
    rw [hmc.mvfderiv_inner_eq Z₀ (hmd hW₀) (hmd hξ), mvfderiv_const, zero_apply] at hd
    dsimp only at hd
    rw [hcovξ_Z₀ x, inner_zero_right, add_zero] at hd
    exact hd
  have hcovZ₀_Z₀_md : MDiffAt (T% fun y ↦ cov Z₀ y (Z₀ y)) x :=
    (cov.contMDiff_apply hZ₀ hZ₀).contMDiffAt.mdifferentiableAt (by simp)
  have hcovZ₀_W₀_md : MDiffAt (T% fun y ↦ cov Z₀ y (W₀ y)) x :=
    (cov.contMDiff_apply hW₀ hZ₀).contMDiffAt.mdifferentiableAt (by simp)
  have hterm1 : inner ℝ (cov (fun y ↦ cov Z₀ y (Z₀ y)) x (W₀ x)) (W₀ x) = 0 := by
    have h0 : (fun y ↦ inner ℝ (cov Z₀ y (Z₀ y)) (W₀ y)) = fun _ ↦ (0 : ℝ) :=
      funext hinn_covZ₀_Z₀_W₀
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (W₀ x)) h0
    rw [hmc.mvfderiv_inner_eq W₀ hcovZ₀_Z₀_md (hmd hW₀), mvfderiv_const, zero_apply] at hd
    dsimp only at hd
    have horth : inner ℝ (cov Z₀ x (Z₀ x)) (cov W₀ x (W₀ x)) = 0 := by
      have hc1 : inner ℝ (Z₀ x) (cov W₀ x (W₀ x)) = 0 := by
        rw [real_inner_comm]; exact hinn_covW₀_W₀_Z₀
      rw [← b.sum_inner_mul_inner (cov Z₀ x (Z₀ x)) (cov W₀ x (W₀ x)), Fin.sum_univ_three,
        hb0, hb1, hb2]
      simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real, hinn_covZ₀_Z₀_W₀ x,
        hinn_covZ₀_Z₀_ξ, hc1, mul_zero, zero_mul, add_zero]
    linarith
  have hterm2 : inner ℝ (cov (fun y ↦ cov Z₀ y (W₀ y)) x (Z₀ x)) (W₀ x) = 0 := by
    have h0 : (fun y ↦ inner ℝ (cov Z₀ y (W₀ y)) (W₀ y)) = fun _ ↦ (0 : ℝ) :=
      funext hinn_covZ₀_W₀_W₀
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (Z₀ x)) h0
    rw [hmc.mvfderiv_inner_eq Z₀ hcovZ₀_W₀_md (hmd hW₀), mvfderiv_const, zero_apply] at hd
    dsimp only at hd
    have horth : inner ℝ (cov Z₀ x (W₀ x)) (cov W₀ x (Z₀ x)) = 0 := by
      have hc1 : inner ℝ (Z₀ x) (cov W₀ x (Z₀ x)) = 0 := by
        rw [real_inner_comm]; exact hinn_covW₀_Z₀_Z₀
      have hc2 : inner ℝ (S.ξ x) (cov W₀ x (Z₀ x)) = 0 := by
        rw [real_inner_comm]; exact hinn_covW₀_Z₀_ξ
      rw [← b.sum_inner_mul_inner (cov Z₀ x (W₀ x)) (cov W₀ x (Z₀ x)), Fin.sum_univ_three,
        hb0, hb1, hb2]
      simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real, hinn_covZ₀_W₀_W₀ x,
        hc1, hc2, mul_zero, zero_mul, add_zero]
    linarith
  have hterm3 : inner ℝ (cov Z₀ x (mlieBracket I W₀ Z₀ x)) (W₀ x) = 0 := by
    let L : TangentSpace I x →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ inner ℝ (cov Z₀ x u) (W₀ x)
        map_add' := fun u₁ u₂ ↦ by simp only [map_add, inner_add_left]
        map_smul' := fun c u ↦ by simp only [map_smul, inner_smul_left, RCLike.conj_to_real]; rfl }
    have hL0 : L (b 0) = 0 := by simp [L, hb0, hinn_covZ₀_W₀_W₀ x]
    have hL1 : L (b 1) = 0 := by simp [L, hb1, hinn_covZ₀_Z₀_W₀ x]
    have hL2 : L (b 2) = 0 := by simp [L, hb2, hinn_covZ₀_ξ_W₀ x]
    change L (mlieBracket I W₀ Z₀ x) = 0
    rw [← b.sum_repr' (mlieBracket I W₀ Z₀ x), map_sum, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, hL0, hL1, hL2, mul_zero, add_zero]
  have hRm0 : inner ℝ (cov.curvatureTensor x (W₀ x) (Z₀ x) (Z₀ x)) (W₀ x) = 0 := by
    rw [cov.curvatureTensor_apply x hW₀ hZ₀ hZ₀, curvatureOperator_apply, inner_sub_left,
      inner_sub_left, hterm1, hterm2, hterm3, sub_zero, sub_zero]
  have hinn_WZ : inner ℝ (W₀ x) (Z₀ x) = 0 := by rw [real_inner_comm]; exact hinn_ZW x
  rw [curvatureTensor_eq_of_ricciCommutesPhi hdim hq x (W₀ x) (Z₀ x) (Z₀ x), hl x,
    hinn_ZZ x, hinn_WZ, hηW₀ x, hηZ₀ x] at hRm0
  simp only [sub_zero, mul_zero, zero_pow two_ne_zero, zero_smul, sub_self, smul_zero, add_zero,
    inner_smul_left, RCLike.conj_to_real, ← sq] at hRm0
  have hnorm_sq_ne : inner ℝ (W₀ x) (W₀ x) ^ 2 ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW₀x_ne))
  have hr0 : cov.scalarCurvature x = 0 := by
    rcases mul_eq_zero.mp hRm0 with h | h
    · linarith
    · exact absurd h hnorm_sq_ne
  ext u v w
  rw [curvatureTensor_eq_of_ricciCommutesPhi hdim hq x u v w, hl x, hr0]
  simp only [zero_div, sub_zero, zero_smul, mul_zero, zero_add, LinearMap.zero_apply]

/-- On a connected `3`-dimensional contact metric manifold with `Q φ = φ Q`, if `tr l` vanishes
at a single point, then the Riemann curvature tensor vanishes identically (flatness, Lemma 3.2). -/
theorem curvatureTensor_eq_zero_of_trace_lOp_eq_zero_at [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {x₀ : M} (hl₀ : LinearMap.trace ℝ (TangentSpace I x₀) (lOp S x₀) = 0) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x = 0 := by
  refine curvatureTensor_eq_zero_of_trace_lOp_eq_zero hc hdim hq (fun y ↦ ?_) x
  rw [trace_lOp_const_of_ricciCommutesPhi hc hdim hq y x₀, hl₀]

end ThreeDimCurvature

end Papers.arxiv_2206_04898
