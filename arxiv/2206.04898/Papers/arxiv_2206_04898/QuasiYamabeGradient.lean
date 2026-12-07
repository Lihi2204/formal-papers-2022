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

public import Papers.arxiv_2206_04898.Definitions

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Quasi Yamabe Gradient Solitons and Scalar Curvature Constancy

Curvature identities for quasi Yamabe gradient solitons (Lemma 3.1, Equations (18) and (19),
`484.tex:161-167`), Huang–Li scalar curvature constancy on compact boundaryless manifolds of
dimension at least `3`, and vanishing of compact constant-scalar-curvature non-gradient quasi Yamabe
solitons (`m ≠ 0`) in dimension at least `2`, proved directly under standard Lean axioms.

## Main declarations
- `curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton`,
  `curvatureTensor_mgradient_of_isYamabeGradientSoliton`: Equation (18) (`484.tex:164`) and its
  `m = ∞` Yamabe gradient counterpart.
- `ricciTensor_mgradient_of_isQuasiYamabeGradientSoliton`,
  `ricciTensor_mgradient_of_isYamabeGradientSoliton`: Equation (19) (`484.tex:165`) and its
  `m = ∞` counterpart in dimension `3`.
- `scalarCurvature_eq_of_isQuasiYamabeGradientSoliton_of_compactSpace`,
  `scalarCurvature_eq_of_isYamabeGradientSoliton_of_compactSpace`: Huang–Li scalar curvature
  constancy (`r = λ`) on compact boundaryless manifolds (`dim ≥ 3`).
- `eq_zero_of_isQuasiYamabeSoliton_of_compactSpace_of_const_scalarCurvature`: vanishing (`V = 0`)
  of compact boundaryless constant-scalar-curvature non-gradient quasi Yamabe solitons (`m ≠ 0`,
  `dim ≥ 2`).

## Source correspondence
- `484.tex` (`arXiv:2206.04898v2`):
  - Section 3 (`484.tex:161-167`): Lemma 3.1 and `IsYamabeGradientSoliton` analogues.
  - Section 3 (`484.tex:201`): Huang–Li scalar curvature constancy (`r = λ`).
  - Section 3: compact non-gradient constant-scalar-curvature
    triviality.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_04898

open Bundle CovariantDerivative FiberBundle MeasureTheory Riemannian.Tensor
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

section Lemma31

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem secondCovariantDerivative_mgradient_of_isQuasiYamabeGradientSoliton
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
        (mgradient I f) x u v =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x u • v +
        (m⁻¹ * ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ v u) •
          mgradient I f x +
        (2 * m⁻¹ ^ 2 * mvfderiv I f x u * mvfderiv I f x v) • mgradient I f x +
        (m⁻¹ * ((leviCivitaConnection I M).scalarCurvature x - lam) * mvfderiv I f x v) • u := by
  let cov := leviCivitaConnection I M
  let r := cov.scalarCurvature
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨_, hf, hcov_eq⟩ := (isQuasiYamabeGradientSoliton_iff_covDeriv I f lam m).1 hsol
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let a : M → ℝ := fun y ↦ r y - lam
  let b : M → ℝ := fun y ↦ m⁻¹ * inner ℝ (V y) (mgradient I f y)
  have ha_smooth : ContMDiff I 𝓘(ℝ) ∞ a := cov.contMDiff_scalarCurvature.sub contMDiff_const
  have hVG_smooth : CMDiff ∞ (fun y ↦ inner ℝ (V y) (mgradient I f y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hV hgrad
  have hb_smooth : ContMDiff I 𝓘(ℝ) ∞ b := contMDiff_const.mul hVG_smooth
  have ha_md : MDiffAt a x := ha_smooth.mdifferentiableAt (by simp)
  have hb_md : MDiffAt b x := hb_smooth.mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hG_md : MDiffAt (T% (mgradient I f)) x := hgrad.mdifferentiableAt (by simp)
  have haV_md : MDiffAt (T% (a • V)) x := ha_md.smul_section hV_md
  have hbG_md : MDiffAt (T% (b • mgradient I f)) x := hb_md.smul_section hG_md
  have hfun : (fun y ↦ cov (mgradient I f) y (V y)) = a • V + b • mgradient I f := by
    funext y
    exact hcov_eq y (V y)
  have hda : mvfderiv I a x u = mvfderiv I r x u := by
    change mvfderiv I (r - fun _ ↦ lam) x u = mvfderiv I r x u
    rw [mvfderiv_sub (cov.contMDiff_scalarCurvature.mdifferentiableAt (by simp))
      mdifferentiableAt_const, sub_apply, mvfderiv_const, zero_apply, sub_zero]
  have hdb : mvfderiv I b x u =
      m⁻¹ * (inner ℝ (cov V x u) (mgradient I f x) +
        inner ℝ (V x) (cov (mgradient I f) x u)) := by
    change mvfderiv I (m⁻¹ • fun y ↦ inner ℝ (V y) (mgradient I f y)) x u = _
    rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E u) hV_md hG_md
    simp only [FiberBundle.extend_apply_self] at hm
    rw [hm]
  have h1 : cov (fun y ↦ cov (mgradient I f) y (V y)) x u =
      a x • cov V x u + mvfderiv I a x u • V x +
        (b x • cov (mgradient I f) x u + mvfderiv I b x u • mgradient I f x) := by
    rw [hfun, cov.isCovariantDerivativeOnUniv.add haV_md hbG_md, add_apply,
      cov.covariantDerivative_smul_section_apply ha_md hV_md u,
      cov.covariantDerivative_smul_section_apply hb_md hG_md u]
  have h2 : cov (mgradient I f) x (cov V x u) =
      a x • cov V x u +
        (m⁻¹ * inner ℝ (cov V x u) (mgradient I f x)) • mgradient I f x :=
    hcov_eq x (cov V x u)
  rw [← hVx, cov.secondCovariantDerivative_apply cov hgrad x hV u, h1, h2, hda, hdb, hVx]
  rw [hcov_eq x u]
  simp only [a, b, hVx, inner_add_right, inner_smul_right, inner_mgradient_right]
  module

/-- **Lemma 3.1 (i), Equation (18)** (`484.tex:164`): curvature of the gradient of a quasi Yamabe
gradient soliton: `R(u, v) Df = (u r) v - (v r) u + ((r - λ) / m) (df(v) u - df(u) v)`. -/
theorem curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x u • v -
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x v • u +
        (((leviCivitaConnection I M).scalarCurvature x - lam) / m) •
          (mvfderiv I f x v • u - mvfderiv I f x u • v) := by
  let cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I (M := M))
  obtain ⟨_, hf, _⟩ := (isQuasiYamabeGradientSoliton_iff_covDeriv I f lam m).1 hsol
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  rw [← cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hgrad x u v,
    secondCovariantDerivative_mgradient_of_isQuasiYamabeGradientSoliton hsol x u v,
    secondCovariantDerivative_mgradient_of_isQuasiYamabeGradientSoliton hsol x v u,
    real_inner_comm v u, div_eq_inv_mul]
  module

private theorem secondCovariantDerivative_mgradient_of_isYamabeGradientSoliton
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
        (mgradient I f) x u v =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x u • v := by
  let cov := leviCivitaConnection I M
  let r := cov.scalarCurvature
  obtain ⟨hf, hcov_eq⟩ := (isYamabeGradientSoliton_iff_covDeriv I f lam).1 hsol
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let a : M → ℝ := fun y ↦ r y - lam
  have ha_md : MDiffAt a x :=
    (cov.contMDiff_scalarCurvature.sub contMDiff_const).mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ cov (mgradient I f) y (V y)) = a • V := by
    funext y
    exact hcov_eq y (V y)
  have hda : mvfderiv I a x u = mvfderiv I r x u := by
    change mvfderiv I (r - fun _ ↦ lam) x u = mvfderiv I r x u
    rw [mvfderiv_sub (cov.contMDiff_scalarCurvature.mdifferentiableAt (by simp))
      mdifferentiableAt_const, sub_apply, mvfderiv_const, zero_apply, sub_zero]
  rw [← hVx, cov.secondCovariantDerivative_apply cov hgrad x hV u, hfun,
    cov.covariantDerivative_smul_section_apply ha_md hV_md u, hcov_eq x (cov V x u), hda, hVx]
  module

/-- `m = ∞` counterpart of Equation (18) (`484.tex:164`): curvature of the gradient of a Yamabe
gradient soliton: `R(u, v) Df = (u r) v - (v r) u`. -/
theorem curvatureTensor_mgradient_of_isYamabeGradientSoliton
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x u • v -
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x v • u := by
  let cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I (M := M))
  obtain ⟨hf, _⟩ := (isYamabeGradientSoliton_iff_covDeriv I f lam).1 hsol
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  rw [← cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hgrad x u v,
    secondCovariantDerivative_mgradient_of_isYamabeGradientSoliton hsol x u v,
    secondCovariantDerivative_mgradient_of_isYamabeGradientSoliton hsol x v u]

end Lemma31

private theorem sum_inner_mvfderiv_smul_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (x : M) (g : M → ℝ) (v : TangentSpace I x)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x)) :
    ∑ i, inner ℝ (b i) (mvfderiv I g x (b i) • v - mvfderiv I g x v • b i) =
      -((Module.finrank ℝ E : ℝ) - 1) * mvfderiv I g x v := by
  have hsum1 : ∑ i, inner ℝ (b i) (mvfderiv I g x (b i) • v) = mvfderiv I g x v := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (b i) (mvfderiv I g x (b i) • v) = mvfderiv I g x (inner ℝ (b i) v • b i) := by
      rw [real_inner_smul_right, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hterm]
    rw [← map_sum, b.sum_repr' v]
  have hsum2 : ∑ i, inner ℝ (b i) (mvfderiv I g x v • b i) =
      (Module.finrank ℝ E : ℝ) * mvfderiv I g x v := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (b i) (mvfderiv I g x v • b i) = mvfderiv I g x v := by
      rw [real_inner_smul_right, b.inner_eq_one, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]
  simp only [inner_sub_right, Finset.sum_sub_distrib, hsum1, hsum2]
  ring

section Lemma31Ricci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem ricciTensor_mgradient_of_isQuasiYamabeGradientSoliton_finrank
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v (mgradient I f x) =
      -((Module.finrank ℝ E : ℝ) - 1) *
          mvfderiv I (leviCivitaConnection I M).scalarCurvature x v +
        ((Module.finrank ℝ E : ℝ) - 1) *
          (((leviCivitaConnection I M).scalarCurvature x - lam) / m) *
          mvfderiv I f x v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b v (mgradient I f x)]
  have hcurv (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).curvatureTensor x (b i) v (mgradient I f x) =
        (mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b i) • v -
          mvfderiv I (leviCivitaConnection I M).scalarCurvature x v • b i) +
          (((leviCivitaConnection I M).scalarCurvature x - lam) / m) •
            (mvfderiv I f x v • b i - mvfderiv I f x (b i) • v) :=
    curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton hsol x (b i) v
  simp_rw [hcurv, inner_add_right, inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_inner_mvfderiv_smul_sub x (leviCivitaConnection I M).scalarCurvature v b
  have h2 := sum_inner_mvfderiv_smul_sub x f v b
  have h2' : ∑ i, inner ℝ (b i) (mvfderiv I f x v • b i - mvfderiv I f x (b i) • v) =
      ((Module.finrank ℝ E : ℝ) - 1) * mvfderiv I f x v := by
    have hneg : ∀ i, inner ℝ (b i) (mvfderiv I f x v • b i - mvfderiv I f x (b i) • v) =
        -inner ℝ (b i) (mvfderiv I f x (b i) • v - mvfderiv I f x v • b i) := fun i ↦ by
      rw [← inner_neg_right, neg_sub]
    simp_rw [hneg, Finset.sum_neg_distrib, h2]
    ring
  rw [h1, h2']
  ring

/-- **Lemma 3.1 (ii), Equation (19)** (`484.tex:165`): in dimension `3`, for a quasi Yamabe gradient
soliton, `Ric(v, Df) = -2 (v r) + (2 (r - λ) / m) (v f)`. -/
theorem ricciTensor_mgradient_of_isQuasiYamabeGradientSoliton
    (hdim : Module.finrank ℝ E = 3)
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v (mgradient I f x) =
      -2 * mvfderiv I (leviCivitaConnection I M).scalarCurvature x v +
        2 * ((leviCivitaConnection I M).scalarCurvature x - lam) / m * mvfderiv I f x v := by
  rw [ricciTensor_mgradient_of_isQuasiYamabeGradientSoliton_finrank hsol x v, hdim]
  norm_num
  ring

private theorem ricciTensor_mgradient_of_isYamabeGradientSoliton_finrank
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v (mgradient I f x) =
      -((Module.finrank ℝ E : ℝ) - 1) *
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b v (mgradient I f x)]
  have hcurv (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).curvatureTensor x (b i) v (mgradient I f x) =
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b i) • v -
          mvfderiv I (leviCivitaConnection I M).scalarCurvature x v • b i :=
    curvatureTensor_mgradient_of_isYamabeGradientSoliton hsol x (b i) v
  simp_rw [hcurv]
  exact sum_inner_mvfderiv_smul_sub x (leviCivitaConnection I M).scalarCurvature v b

/-- `m = ∞` counterpart of Equation (19) (`484.tex:165`) in dimension `3`:
`Ric(v, Df) = -2 (v r)`. -/
theorem ricciTensor_mgradient_of_isYamabeGradientSoliton
    (hdim : Module.finrank ℝ E = 3)
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v (mgradient I f x) =
      -2 * mvfderiv I (leviCivitaConnection I M).scalarCurvature x v := by
  rw [ricciTensor_mgradient_of_isYamabeGradientSoliton_finrank hsol x v, hdim]
  norm_num

end Lemma31Ricci

section HuangLi

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_ricciOperator_apply
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun y ↦ ricciOperator I y (X y))) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  let Φ : (y : M) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.ricciTensor y (X y)).toContinuousLinearMap
  rw [← contMDiffOn_univ]
  intro x _
  have hΦ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Φ y (chartLocalFrame (I := I) x j y)) x := by
    intro j
    have hframe_on : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x j y))
        (chartAt H x).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
    have hframe : CMDiffAt ∞ (T% (chartLocalFrame (I := I) x j)) x :=
      hframe_on.contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    exact cov.contMDiffAt_ricciTensor_apply hX.contMDiffAt hframe
  have hriesz := contMDiffAt_rieszDual (I := I) x (mem_chart_source H x) hΦ
  refine (hriesz.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).contMDiffWithinAt
  exact TotalSpace.ext rfl (heq_of_eq (ricciOperator_def I y (X y)))

private theorem divergence_ricciOperator_apply_eq
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    {c : M → ℝ} (hc : ∀ y (v : TangentSpace I y), leviCivitaConnection I M X y v = c y • v)
    (y : M) :
    divergence I (fun z ↦ ricciOperator I z (X z)) y =
      (1 / 2 : ℝ) * mvfderiv I (leviCivitaConnection I M).scalarCurvature y (X y) +
        c y * (leviCivitaConnection I M).scalarCurvature y := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht0 : cov.torsion = 0 := torsion_leviCivitaConnection_eq_zero I (M := M)
  let W : Π z : M, TangentSpace I z := fun z ↦ ricciOperator I z (X z)
  have hW_md : MDiffAt (T% W) y := (contMDiff_ricciOperator_apply hX).mdifferentiableAt (by simp)
  have hX_md : MDiffAt (T% X) y := hX.mdifferentiableAt (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I y)
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I y))) :
      inner ℝ (leviCivitaConnection I M W y (b i)) (b i) =
        (leviCivitaConnection I M).derivRicciTensor y (b i) (X y) (b i) +
          c y * (leviCivitaConnection I M).ricciTensor y (b i) (b i) := by
    obtain ⟨B, hB, hBy⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
    have hB_md : MDiffAt (T% B) y := hB.mdifferentiableAt (by simp)
    have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E (b i)) hW_md hB_md
    simp only [FiberBundle.extend_apply_self] at hm
    have heq : (fun z ↦ inner ℝ (W z) (B z)) = fun z ↦ cov.ricciTensor z (X z) (B z) := by
      funext z
      exact inner_ricciOperator I z (X z) (B z)
    have hdrv := cov.derivRicciTensor_apply hX_md hB_md (b i)
    rw [← heq, hm] at hdrv
    have hW_inner : inner ℝ (W y) (cov B y (b i)) = cov.ricciTensor y (X y) (cov B y (b i)) :=
      inner_ricciOperator I y (X y) (cov B y (b i))
    have hcomm := congrArg (fun L ↦ L (b i)) (hmc.derivRicciTensor_comm ht0 y (X y) (B y))
    rw [hBy] at hdrv hcomm
    rw [hW_inner] at hdrv
    have hric_smul : cov.ricciTensor y (cov X y (b i)) (b i) =
        c y * cov.ricciTensor y (b i) (b i) := by
      rw [hc y (b i), map_smul, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [cov] at hdrv hric_smul ⊢
    linarith
  rw [divergence_eq_sum_inner I W y b]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbianchi := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht0 y b (X y)
  rw [← (leviCivitaConnection I M).scalarCurvature_eq_sum y b]
  linarith

private theorem scalarCurvature_eq_of_covDeriv_mgradient_eq_smul
    [I.Boundaryless] [CompactSpace M] (hdim : 3 ≤ Module.finrank ℝ E)
    {g u : M → ℝ} {c lam : ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ y, 0 < u y) (hc : c ≠ 0)
    (hcov_g : ∀ y (v : TangentSpace I y),
      leviCivitaConnection I M (mgradient I g) y v =
        (c * ((leviCivitaConnection I M).scalarCurvature y - lam) * u y) • v)
    (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = lam := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  let r := cov.scalarCurvature
  have hgrad_g : CMDiff ∞ (T% (mgradient I g)) :=
    contMDiff_mgradient (I := I) (f := g) (n := ∞) (by simpa using hg)
  have hlap_g (y : M) :
      laplaceBeltrami I g y = ((Module.finrank ℝ E : ℝ) * c) * ((r y - lam) * u y) := by
    have hhess : ∀ v w : TangentSpace I y,
        hessian I g y v w = (c * (r y - lam) * u y) * inner ℝ v w := fun v w ↦ by
      rw [hessian_def, hcov_g y v, real_inner_smul_left]
    rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner hhess]
    ring
  have hint_lap := integral_laplaceBeltrami_eq_zero (I := I) (hg.of_le (by simp))
    (HasCompactSupport.of_compactSpace g)
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : 0 < Module.finrank ℝ E := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hint1 : ∫ y, (r y - lam) * u y ∂riemannianVolume I M = 0 := by
    have hfun : laplaceBeltrami I g =
        fun y ↦ ((Module.finrank ℝ E : ℝ) * c) * ((r y - lam) * u y) := funext hlap_g
    rw [hfun, integral_const_mul] at hint_lap
    exact (mul_eq_zero.mp hint_lap).resolve_left (mul_ne_zero hdim_ne hc)
  let W : Π y : M, TangentSpace I y := fun y ↦ ricciOperator I y (mgradient I g y)
  have hW_smooth : CMDiff ∞ (T% W) := contMDiff_ricciOperator_apply hgrad_g
  have hrG_smooth : CMDiff ∞ (T% (r • mgradient I g)) :=
    cov.contMDiff_scalarCurvature.smul_section hgrad_g
  have hdiv_W (y : M) : divergence I W y =
      (1 / 2 : ℝ) * mvfderiv I r y (mgradient I g y) + c * r y * (r y - lam) * u y := by
    have hd := divergence_ricciOperator_apply_eq hgrad_g hcov_g y
    linarith
  have hdiv_rG (y : M) : divergence I (r • mgradient I g) y =
      (Module.finrank ℝ E : ℝ) * c * r y * (r y - lam) * u y +
        mvfderiv I r y (mgradient I g y) := by
    rw [divergence_smul_function I r (mgradient I g) y
      (cov.contMDiff_scalarCurvature.mdifferentiableAt (by simp))
      (hgrad_g.mdifferentiableAt (by simp)), ← laplaceBeltrami_def, hlap_g y]
    ring
  have hcomb (y : M) : 2 * divergence I W y - divergence I (r • mgradient I g) y =
      (-((Module.finrank ℝ E : ℝ) - 2) * c) * (r y * (r y - lam) * u y) := by
    rw [hdiv_W y, hdiv_rG y]
    ring
  have hint_W : ∫ y, divergence I W y ∂riemannianVolume I M = 0 :=
    integral_divergence_eq_zero (hW_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace W)
  have hint_rG : ∫ y, divergence I (r • mgradient I g) y ∂riemannianVolume I M = 0 :=
    integral_divergence_eq_zero (hrG_smooth.of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
  have hint_W_int : Integrable (divergence I W) (riemannianVolume I M) :=
    integrable_divergence (hW_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace W)
  have hint_rG_int : Integrable (divergence I (r • mgradient I g)) (riemannianVolume I M) :=
    integrable_divergence (hrG_smooth.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  have hint_comb : ∫ y, (-((Module.finrank ℝ E : ℝ) - 2) * c) *
      (r y * (r y - lam) * u y) ∂riemannianVolume I M = 0 := by
    have hfun : (fun y ↦ (-((Module.finrank ℝ E : ℝ) - 2) * c) *
        (r y * (r y - lam) * u y)) =
        fun y ↦ (2 * divergence I W y) - divergence I (r • mgradient I g) y :=
      funext fun y ↦ (hcomb y).symm
    have hsub := integral_sub (hint_W_int.const_mul 2) hint_rG_int
    rw [hfun, hsub, integral_const_mul, hint_W, hint_rG, mul_zero, sub_zero]
  have hdim_sub_ne : -((Module.finrank ℝ E : ℝ) - 2) ≠ 0 := by
    have : (2 : ℝ) < Module.finrank ℝ E := by
      exact_mod_cast (by omega : 2 < Module.finrank ℝ E)
    linarith
  have hint2 : ∫ y, r y * (r y - lam) * u y ∂riemannianVolume I M = 0 := by
    rw [integral_const_mul] at hint_comb
    exact (mul_eq_zero.mp hint_comb).resolve_left (mul_ne_zero hdim_sub_ne hc)
  have hcont1 : Continuous fun y ↦ (r y - lam) * u y :=
    (cov.continuous_scalarCurvature.sub continuous_const).mul hu.continuous
  have hcont2 : Continuous fun y ↦ r y * (r y - lam) * u y :=
    (cov.continuous_scalarCurvature.mul (cov.continuous_scalarCurvature.sub continuous_const)).mul
      hu.continuous
  have hint_sq : ∫ y, (r y - lam) ^ 2 * u y ∂riemannianVolume I M = 0 := by
    have hfun : (fun y ↦ (r y - lam) ^ 2 * u y) =
        fun y ↦ (r y * (r y - lam) * u y) - lam * ((r y - lam) * u y) := by
      funext y
      ring
    have hsub := integral_sub (μ := riemannianVolume I M)
      (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((continuous_const (y := lam)).mul hcont1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    simp only [Pi.mul_apply] at hsub
    rw [hfun, hsub, hint2, integral_const_mul, hint1, mul_zero, sub_zero]
  have hcont_sq : Continuous fun y ↦ (r y - lam) ^ 2 * u y :=
    ((cov.continuous_scalarCurvature.sub continuous_const).pow 2).mul hu.continuous
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (sq_nonneg _) (hu_pos y).le)
    (hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint_sq
  have hx : (r x - lam) ^ 2 * u x = 0 :=
    congrFun ((hcont_sq.ae_eq_iff_eq _ continuous_zero).mp hae) x
  have hsq0 : (r x - lam) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_right (hu_pos x).ne'
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)

/-- **Huang–Li scalar curvature constancy** for quasi Yamabe gradient solitons (`m ≠ 0`): on a
compact boundaryless Riemannian manifold of dimension at least `3`, the scalar curvature equals
the soliton constant `λ` everywhere. -/
theorem scalarCurvature_eq_of_isQuasiYamabeGradientSoliton_of_compactSpace
    [I.Boundaryless] [CompactSpace M] (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = lam := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  obtain ⟨hm, hf, hcov_eq⟩ := (isQuasiYamabeGradientSoliton_iff_covDeriv I f lam m).1 hsol
  have hgrad_f : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  let u : M → ℝ := fun y ↦ Real.exp (-m⁻¹ * f y)
  have hu_smooth : ContMDiff I 𝓘(ℝ) ∞ u :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hf)
  have hu_grad (y : M) : mgradient I u y = (-m⁻¹ * u y) • mgradient I f y := by
    have hg1 : HasDerivAt (fun t : ℝ ↦ -m⁻¹ * t) (-m⁻¹) (f y) := by
      simpa using (hasDerivAt_id' (f y)).const_mul (-m⁻¹)
    have hg : HasDerivAt (fun t : ℝ ↦ Real.exp (-m⁻¹ * t))
        (Real.exp (-m⁻¹ * f y) * -m⁻¹) (f y) :=
      (Real.hasDerivAt_exp (-m⁻¹ * f y)).comp (f y) hg1
    have h := mgradient_comp_hasDerivAt (I := I) hg (hf.mdifferentiableAt (by simp))
    simpa only [Function.comp_def, u, mul_comm] using h
  have hcov_u (y : M) (v : TangentSpace I y) :
      cov (mgradient I u) y v = (-m⁻¹ * (cov.scalarCurvature y - lam) * u y) • v := by
    let φ : M → ℝ := fun z ↦ -m⁻¹ * u z
    have hφ_smooth : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_const.mul hu_smooth
    have hfun : mgradient I u = φ • mgradient I f := funext hu_grad
    have hdφ : mvfderiv I φ y v = (m⁻¹ ^ 2 * u y) * inner ℝ v (mgradient I f y) := by
      change mvfderiv I ((-m⁻¹) • u) y v = _
      rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul, ← inner_mgradient_right, hu_grad y,
        real_inner_smul_right]
      ring
    rw [hfun, cov.covariantDerivative_smul_section_apply (hφ_smooth.mdifferentiableAt (by simp))
      (hgrad_f.mdifferentiableAt (by simp)) v, hcov_eq y v, hdφ]
    simp only [φ]
    module
  exact scalarCurvature_eq_of_covDeriv_mgradient_eq_smul hdim hu_smooth hu_smooth
    (fun y ↦ Real.exp_pos _) (neg_ne_zero.mpr (inv_ne_zero hm)) hcov_u x

/-- **Huang–Li scalar curvature constancy** for Yamabe gradient solitons (`m = ∞`): on a compact
boundaryless Riemannian manifold of dimension at least `3`, the scalar curvature equals `λ`
everywhere. -/
theorem scalarCurvature_eq_of_isYamabeGradientSoliton_of_compactSpace
    [I.Boundaryless] [CompactSpace M] (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = lam := by
  obtain ⟨hf, hcov_eq⟩ := (isYamabeGradientSoliton_iff_covDeriv I f lam).1 hsol
  exact scalarCurvature_eq_of_covDeriv_mgradient_eq_smul hdim hf contMDiff_const
    (fun _ ↦ one_pos) one_ne_zero (fun y v ↦ by simpa only [one_mul, mul_one] using hcov_eq y v) x

end HuangLi

section CompactNonGradientTriviality

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a compact boundaryless Riemannian manifold of dimension at least `2` with constant scalar
curvature, every quasi Yamabe soliton (`m ≠ 0`) has vanishing soliton vector field `V = 0`. -/
theorem eq_zero_of_isQuasiYamabeSoliton_of_compactSpace_of_const_scalarCurvature
    [I.Boundaryless] [CompactSpace M] (hdim : 2 ≤ Module.finrank ℝ E)
    {V : Π x : M, TangentSpace I x} {lam m : ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam m)
    (hr : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    (x : M) : V x = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨hm, hV, hsol_eq⟩ := (isQuasiYamabeSoliton_def I V lam m).1 hsol
  let r₀ := cov.scalarCurvature x
  have hr_eq (y : M) : cov.scalarCurvature y = r₀ := hr y x
  let g : M → ℝ := fun y ↦ ‖V y‖ ^ 2
  have hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g := by
    have hVV : CMDiff ∞ fun y ↦ inner ℝ (V y) (V y) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hV hV
    simpa only [real_inner_self_eq_norm_sq] using hVV
  have hg_cont : Continuous g := hg_smooth.continuous
  have hdiv (y : M) : divergence I V y = (Module.finrank ℝ E : ℝ) * (r₀ - lam) + m⁻¹ * g y := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    have hsum_lie : ∑ i, ((1 / 2 : ℝ) * lieDerivMetric I V y (b i) (b i)) = divergence I V y := by
      rw [← Finset.mul_sum, sum_lieDerivMetric_eq_two_mul_divergence V y b]
      ring
    have hsum_norm : ∑ i, inner ℝ (V y) (b i) * inner ℝ (V y) (b i) = g y := by
      have hterm (i : Fin (Module.finrank ℝ (TangentSpace I y))) :
          inner ℝ (V y) (b i) * inner ℝ (V y) (b i) =
            inner ℝ (V y) (inner ℝ (b i) (V y) • b i) := by
        rw [real_inner_smul_right, real_inner_comm (b i) (V y)]
      simp_rw [hterm]
      rw [← inner_sum, b.sum_repr' (V y), real_inner_self_eq_norm_sq]
    have hsum_rhs : ∑ i, ((cov.scalarCurvature y - lam) * inner ℝ (b i) (b i) +
        m⁻¹ * inner ℝ (V y) (b i) * inner ℝ (V y) (b i)) =
        (Module.finrank ℝ E : ℝ) * (r₀ - lam) + m⁻¹ * g y := by
      have h1 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I y)),
          (cov.scalarCurvature y - lam) * inner ℝ (b i) (b i) =
          (Module.finrank ℝ E : ℝ) * (r₀ - lam) := by
        simp only [b.inner_eq_one, mul_one, hr_eq y, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, (tangentSpaceCastModel I y).toLinearEquiv.finrank_eq, nsmul_eq_mul]
      have h2 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I y)),
          m⁻¹ * inner ℝ (V y) (b i) * inner ℝ (V y) (b i) = m⁻¹ * g y := by
        simp only [mul_assoc, ← Finset.mul_sum, hsum_norm]
      rw [Finset.sum_add_distrib, h1, h2]
    have htr : ∑ i, ((1 / 2 : ℝ) * lieDerivMetric I V y (b i) (b i)) =
        ∑ i, ((cov.scalarCurvature y - lam) * inner ℝ (b i) (b i) +
          m⁻¹ * inner ℝ (V y) (b i) * inner ℝ (V y) (b i)) :=
      Finset.sum_congr rfl fun i _ ↦ hsol_eq y (b i) (b i)
    linarith [hsum_lie, hsum_rhs]
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hg_cont.continuousOn
  have hmax : IsLocalMax g p := hp.isLocalMax Filter.univ_mem
  have hmv0 : mvfderiv I g p (V p) = 0 := by
    have hmv := mem_criticalPoints.mp (hmax.mem_criticalPoints (I := I))
    exact congrArg (fun L ↦ L (V p)) hmv
  have hmv_eq : mvfderiv I g p (V p) = 2 * (r₀ - lam + m⁻¹ * g p) * g p := by
    have hfun : g = fun y ↦ inner ℝ (V y) (V y) :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    have hm_drv := hmc.mvfderiv_inner_eq (x := p) (FiberBundle.extend E (V p))
      (hV.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
    simp only [FiberBundle.extend_apply_self] at hm_drv
    have hlie := hsol_eq p (V p) (V p)
    rw [lieDerivMetric_apply, hr_eq p, real_inner_self_eq_norm_sq] at hlie
    conv_lhs => rw [hfun, hm_drv]
    have hmul : 2 * (r₀ - lam + m⁻¹ * g p) * g p =
        2 * ((r₀ - lam) * ‖V p‖ ^ 2 + m⁻¹ * ‖V p‖ ^ 2 * ‖V p‖ ^ 2) := by
      dsimp only [g]
      ring
    rw [hmul, ← hlie]
    ring
  have hp_zero : V p = 0 := by
    by_contra hp_ne
    have hgp_pos : 0 < g p := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
    have hcrit_val : r₀ - lam + m⁻¹ * g p = 0 := by
      have hprod : 2 * (r₀ - lam + m⁻¹ * g p) * g p = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hgp_pos.ne')).resolve_left
        two_ne_zero
    have hint_div : ∫ y, divergence I V y ∂riemannianVolume I M = 0 :=
      integral_divergence_eq_zero (hV.of_le (by simp)) (HasCompactSupport.of_compactSpace V)
    have hdiv_cont : Continuous (divergence I V) :=
      (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
        (hV.of_le (by simp))).continuous
    have hdim_sub : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
      have : (1 : ℝ) < Module.finrank ℝ E := by
        exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
      linarith
    rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
    · have hinv_neg : m⁻¹ < 0 := inv_lt_zero.mpr hm_neg
      have hr_pos : 0 < r₀ - lam := by
        have : m⁻¹ * g p < 0 := mul_neg_of_neg_of_pos hinv_neg hgp_pos
        linarith
      have hdiv_pos (y : M) : 0 < divergence I V y := by
        have hgy : g y ≤ g p := hp (Set.mem_univ y)
        have hm_le : -(r₀ - lam) ≤ m⁻¹ * g y := by
          have : m⁻¹ * g p ≤ m⁻¹ * g y := mul_le_mul_of_nonpos_left hgy hinv_neg.le
          linarith
        have h1 : ((Module.finrank ℝ E : ℝ) - 1) * (r₀ - lam) ≤ divergence I V y := by
          rw [hdiv y]
          linarith
        exact lt_of_lt_of_le (mul_pos hdim_sub hr_pos) h1
      have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ (hdiv_pos y).le)
        (hdiv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        hint_div
      have hp0 : divergence I V p = 0 :=
        congrFun ((hdiv_cont.ae_eq_iff_eq _ continuous_zero).mp hae) p
      exact (hdiv_pos p).ne' hp0
    · have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
      have hr_neg : r₀ - lam < 0 := by
        have : 0 < m⁻¹ * g p := mul_pos hinv_pos hgp_pos
        linarith
      have hdiv_neg (y : M) : divergence I V y < 0 := by
        have hgy : g y ≤ g p := hp (Set.mem_univ y)
        have hm_le : m⁻¹ * g y ≤ -(r₀ - lam) := by
          have : m⁻¹ * g y ≤ m⁻¹ * g p := mul_le_mul_of_nonneg_left hgy hinv_pos.le
          linarith
        have h1 : divergence I V y ≤ ((Module.finrank ℝ E : ℝ) - 1) * (r₀ - lam) := by
          rw [hdiv y]
          linarith
        exact lt_of_le_of_lt h1 (mul_neg_of_pos_of_neg hdim_sub hr_neg)
      have hint_neg : ∫ y, -divergence I V y ∂riemannianVolume I M = 0 := by
        rw [integral_neg, hint_div, neg_zero]
      have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ neg_nonneg.mpr (hdiv_neg y).le)
        (hdiv_cont.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        hint_neg
      have hp0 : -divergence I V p = 0 :=
        congrFun ((hdiv_cont.neg.ae_eq_iff_eq _ continuous_zero).mp hae) p
      exact (hdiv_neg p).ne (neg_eq_zero.mp hp0)
  have hgx : g x ≤ g p := hp (Set.mem_univ x)
  have hgp0 : g p = 0 := by simp [g, hp_zero]
  have hgx0 : g x = 0 := le_antisymm (hgp0 ▸ hgx) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hgx0)

end CompactNonGradientTriviality

end Papers.arxiv_2206_04898
