module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiming Huang, Weijun Lu, Fuhong Su, "The
   extended quasi-Einstein manifolds with generalised Ricci solitons", arXiv:2209.11921,
   https://arxiv.org/abs/2209.11921. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11921.Solitons
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature

import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Compiling Counterexamples for Source Discrepancies in `arXiv:2209.11921`

This module provides compiling Lean 4 counterexamples on genuine Riemannian manifolds for each of
the source statement discrepancies documented in `README.md#formalization-notes`:

1. **Section 2.1 Existence Theorem (`main.tex:161–191`)**:
   - `not_isExtendedQuasiEinstein_of_isEinsteinManifold`: no nonempty Einstein manifold can carry
     an extended quasi-Einstein structure ($c \ne 0$).
   - `upperHalfSpace_three_satisfies_four_point_relation` and
     `upperHalfSpace_three_not_isExtendedQuasiEinstein`: hyperbolic $3$-space
     $H^3 = \mathrm{UpperHalfSpace}(\mathbb{R}^2)$ is a connected, non-flat $3$-dimensional
     Riemannian manifold with $\mathrm{Ric} = -2 g \ne 0$ satisfying equation (2.4) with nonzero
     constants $a_1 = -4$ and $a_2 = -1/4$, yet it is not an extended quasi-Einstein manifold.
2. **Section 2.4 Parallel Generators (`main.tex:270–291`)**:
   - `euclideanThree_parallelForm` and `euclideanThree_parallel_generators_not_ricciRecurrent`: on
     Euclidean $3$-space $\mathbb{R}^3$, the standard coordinate basis fields $e_0, e_1, e_2$ are
     smooth, parallel, orthonormal unit fields with $B \ne D$ and satisfy
     `ExtendedQuasiEinsteinForm` with $a = b = c = 0$, yet $\mathrm{Ric} \equiv 0$, so
     $\mathbb{R}^3$ is neither `IsExtendedQuasiEinstein` nor `IsRicciRecurrent`.
3. **Section 2.5 & 2.6 Concurrent Generators and Denominator (`main.tex:296–361`)**:
   - `euclideanThree_not_isConcurrentField_of_norm_eq_one`: on $\mathbb{R}^3$, no smooth unit
     vector field can be concurrent.
   - `concurrent_coeff_denominator_counterexample`: exhibits $b = 2, \alpha = 1, c = 1, \beta = 1$,
     $\gamma = 1$ for which the repaired coefficient $(c \gamma)^2 / (b \alpha^2) = 1/2$ differs
     from the paper's $(c \gamma)^2 / (b \alpha)^2 = 1/4$.
4. **Section 3.1 Proposition 3 Divergence Formula (`main.tex:445–453`)**:
   - `upperHalfSpace_three_dilation_isGeneralisedRicciSoliton` and
     `upperHalfSpace_three_divergence_counterexample`: on $H^3$ ($n = 3, r = -6$) equipped with the
     unit vertical dilation field $V(x, t) = (0, t)$ and $a = -2, b = c = 0$, $(g, V)$ is a
     generalised Ricci soliton with $(c_1, c_2, \lambda) = (-1, 1, 1)$ and $\mathrm{div}\,V = -2 =
     (n - 1) c_1 + (r - n a) c_2$, whereas the paper's formula gives $n (2 r - a) c_2 = -30 \ne -2$.
5. **Section 3.2 Proposition 3 Constant (`main.tex:520–530`)**:
   - `riemannSoliton_mu_constant_counterexample`: for $n = 3$, $-1 / (n - 2) = -1 \ne 1/5 =
     -1 / (1 - 2n)$.

## Main declarations

- `not_isExtendedQuasiEinstein_of_isEinsteinManifold`,
  `upperHalfSpace_three_satisfies_four_point_relation`,
  `upperHalfSpace_three_not_isExtendedQuasiEinstein`: Section 2.1 counterexample on $H^3$.
- `euclideanThree_parallelForm`, `euclideanThree_parallel_generators_not_ricciRecurrent`:
  Section 2.4 counterexample on $\mathbb{R}^3$.
- `euclideanThree_not_isConcurrentField_of_norm_eq_one`,
  `concurrent_coeff_denominator_counterexample`: Section 2.5–2.6 counterexamples.
- `upperHalfSpace_three_dilation_isGeneralisedRicciSoliton`,
  `upperHalfSpace_three_divergence_counterexample`: Section 3.1 Proposition 3 counterexample on
  $H^3$.
- `riemannSoliton_mu_constant_counterexample`: Section 3.2 Proposition 3 arithmetic counterexample.

## Source correspondence

- `README.md#formalization-notes` and `main.tex` (Sections 2.1,
  2.4, 2.5, 2.6, 3.1 Proposition 3, and 3.2 Proposition 3).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2209_11921

section Section2_1Counterexample

/-- No nonempty Einstein manifold can carry an extended quasi-Einstein structure ($c \ne 0$),
because $\mathrm{Ric}(T, V) = \frac{r}{n} g(T, V) = 0$. -/
theorem not_isExtendedQuasiEinstein_of_isEinsteinManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [Nonempty M] (hE : IsEinsteinManifold I M) :
    ¬ IsExtendedQuasiEinstein I M := by
  rintro ⟨h⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := hE x (h.V x) (h.T x)
  rw [h.toExtendedQuasiEinsteinForm.ricci_V_T x, h.inner_V_T x, mul_zero] at h1
  exact h.c_ne_zero x h1

/-- Horizontal coordinate space $\mathbb{R}^2$ for hyperbolic $3$-space $H^3$. -/
abbrev H3Horiz := EuclideanSpace ℝ (Fin 2)

/-- Ambient model space $\mathbb{R}^2 \times \mathbb{R}$ for $H^3$. -/
abbrev H3Model := WithLp 2 (H3Horiz × ℝ)

/-- Model with corners on $H^3$. -/
abbrev H3Chart := 𝓘(ℝ, H3Model)

/-- Upper half-space model of hyperbolic $3$-space $H^3$. -/
abbrev H3Space := UpperHalfSpace H3Horiz

/-- Hyperbolic $3$-space $H^3 = \mathrm{UpperHalfSpace}(\mathbb{R}^2)$ has $\mathrm{Ric} = -2 g
\ne 0$ and satisfies the four-point curvature relation (2.4) identically with nonzero constants
$a_1 = -4$ and $a_2 = -1/4$. -/
theorem upperHalfSpace_three_satisfies_four_point_relation :
    (∃ x : H3Space, (leviCivitaConnection H3Chart H3Space).ricciTensor x ≠ 0) ∧
    (∃ (a₁ a₂ : ℝ), a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      ∀ (x : H3Space) (X Y Z W : TangentSpace H3Chart x),
        (leviCivitaConnection H3Chart H3Space).ricciTensor x X W * inner ℝ Y Z +
          (leviCivitaConnection H3Chart H3Space).ricciTensor x Y Z * inner ℝ X W =
          a₁ * (inner ℝ X W * inner ℝ Y Z + inner ℝ Y W * inner ℝ X Z) +
          a₂ * ((leviCivitaConnection H3Chart H3Space).ricciTensor x X Z *
              ricciSqTensor H3Chart H3Space x Y W +
            (leviCivitaConnection H3Chart H3Space).ricciTensor x Y W *
              ricciSqTensor H3Chart H3Space x X Z)) := by
  have hfin : (Module.finrank ℝ H3Horiz : ℝ) = 2 := by
    simp [H3Horiz]
  have hRic (x : H3Space) (u v : TangentSpace H3Chart x) :
      (leviCivitaConnection H3Chart H3Space).ricciTensor x u v = -2 * inner ℝ u v := by
    rw [UpperHalfSpace.ricciTensor_eq, hfin]
  have hRicSq (x : H3Space) (u v : TangentSpace H3Chart x) :
      ricciSqTensor H3Chart H3Space x u v = 4 * inner ℝ u v := by
    rw [ricciSqTensor_apply, hRic, inner_ricciOperator, hRic]
    ring
  refine ⟨?_, -4, -(1 / 4 : ℝ), by norm_num, by norm_num, fun x X Y Z W ↦ ?_⟩
  · let x₀ : H3Space := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)
    let e₀ : TangentSpace H3Chart x₀ :=
      (tangentSpaceCastModel H3Chart x₀).symm (WithLp.toLp 2 (0, 1))
    refine ⟨x₀, fun h0 ↦ ?_⟩
    have hval := congrArg
      (fun (B : TangentSpace H3Chart x₀ →ₗ[ℝ] TangentSpace H3Chart x₀ →ₗ[ℝ] ℝ) ↦ B e₀ e₀) h0
    simp only [LinearMap.zero_apply, hRic] at hval
    have hnrm : inner ℝ e₀ e₀ = 1 := by
      rw [UpperHalfSpace.inner_def]
      have hh : UpperHalfSpace.height x₀ = 1 :=
        (UpperHalfSpace.height_mk (WithLp.toLp 2 (0, (1 : ℝ))) (by simp)).trans (by simp)
      have hi : inner ℝ (WithLp.toLp 2 (0, (1 : ℝ)) : H3Model) (WithLp.toLp 2 (0, 1)) = 1 := by
        simp
      simp only [e₀, ContinuousLinearEquiv.apply_symm_apply, hh, hi]
      norm_num
    rw [hnrm] at hval
    norm_num at hval
  · rw [hRic x X W, hRic x Y Z, hRic x X Z, hRic x Y W, hRicSq x Y W, hRicSq x X Z]
    ring

/-- **Section 2.1 Existence Theorem Counterexample**: hyperbolic $3$-space $H^3$ satisfies
equation (2.4) with nonzero $a_1, a_2$ and non-vanishing Ricci tensor, yet admits no
`ExtendedQuasiEinstein` structure. -/
theorem upperHalfSpace_three_not_isExtendedQuasiEinstein :
    ¬ IsExtendedQuasiEinstein H3Chart H3Space := by
  have hfin : (Module.finrank ℝ H3Horiz : ℝ) = 2 := by
    simp [H3Horiz]
  have hE : IsEinsteinManifold H3Chart H3Space := by
    intro x u v
    have hdim : Module.finrank ℝ (TangentSpace H3Chart x) = 3 := by
      rw [(tangentSpaceCastModel H3Chart x).toLinearEquiv.finrank_eq,
        (WithLp.linearEquiv 2 ℝ (H3Horiz × ℝ)).finrank_eq,
        Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [UpperHalfSpace.ricciTensor_eq, hfin,
      (leviCivitaConnection H3Chart H3Space).scalarCurvature_eq_sum x
        (stdOrthonormalBasis ℝ (TangentSpace H3Chart x))]
    simp only [UpperHalfSpace.ricciTensor_eq, hfin, OrthonormalBasis.inner_eq_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
    norm_num
  have hne : Nonempty H3Space := ⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one⟩
  exact not_isExtendedQuasiEinstein_of_isEinsteinManifold hE

end Section2_1Counterexample

section Section2_4To2_6Counterexamples

/-- Standard $3$-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-- Model with corners on $\mathbb{R}^3$. -/
abbrev Euc3Chart := 𝓘(ℝ, Euc3)

private def euc3BasisField (i : Fin 3) (x : Euc3) : TangentSpace Euc3Chart x :=
  (tangentSpaceCastModel Euc3Chart x).symm (EuclideanSpace.single i 1)

private theorem contMDiff_euc3BasisField (i : Fin 3) :
    ContMDiff Euc3Chart Euc3Chart.tangent ∞
      (fun x : Euc3 ↦ (⟨x, euc3BasisField i x⟩ : TangentBundle Euc3Chart Euc3)) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := fun _ : Euc3 ↦ EuclideanSpace.single i (1 : ℝ))).2 contDiff_const

private theorem isParallelField_euc3BasisField (i : Fin 3) :
    IsParallelField Euc3Chart Euc3 (euc3BasisField i) := by
  intro x u
  exact congrArg (fun L ↦ L u)
    (leviCivitaConnection_const_model_space (EuclideanSpace.single i (1 : ℝ)) x)

private theorem inner_euc3BasisField (i j : Fin 3) (x : Euc3) :
    inner ℝ (euc3BasisField i x) (euc3BasisField j x) = if i = j then 1 else 0 := by
  change inner ℝ ((tangentSpaceCastModel Euc3Chart x) (euc3BasisField i x))
    ((tangentSpaceCastModel Euc3Chart x) (euc3BasisField j x)) = _
  simp only [euc3BasisField, ContinuousLinearEquiv.apply_symm_apply,
    EuclideanSpace.inner_single_left, PiLp.single_apply, conj_trivial, one_mul]

/-- On Euclidean $3$-space $\mathbb{R}^3$, the standard coordinate basis fields $e_0, e_1, e_2$
form a smooth `ExtendedQuasiEinsteinForm` with parallel generators and $a = b = c = 0$. -/
def euclideanThree_parallelForm : ExtendedQuasiEinsteinForm Euc3Chart Euc3 where
  a := fun _ ↦ 0
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  U := euc3BasisField 0
  V := euc3BasisField 1
  T := euc3BasisField 2
  smooth_U := contMDiff_euc3BasisField 0
  smooth_V := contMDiff_euc3BasisField 1
  smooth_T := contMDiff_euc3BasisField 2
  inner_U_U x := by rw [inner_euc3BasisField]; simp
  inner_V_V x := by rw [inner_euc3BasisField]; simp
  inner_T_T x := by rw [inner_euc3BasisField]; simp
  inner_U_V x := by rw [inner_euc3BasisField]; simp
  inner_U_T x := by rw [inner_euc3BasisField]; simp
  inner_V_T x := by rw [inner_euc3BasisField]; simp
  ricci_eq x u v := by
    rw [ricciTensor_leviCivitaConnection_model_space]
    simp

/-- **Section 2.4 Counterexample**: on $\mathbb{R}^3$, the generators $U = e_0, V = e_1, T = e_2$
of `euclideanThree_parallelForm` are parallel with $B \ne D$, yet $\mathrm{Ric} \equiv 0$, so
$\mathbb{R}^3$ is neither `IsRicciRecurrent` nor `IsExtendedQuasiEinstein`. -/
theorem euclideanThree_parallel_generators_not_ricciRecurrent :
    IsParallelField Euc3Chart Euc3 euclideanThree_parallelForm.U ∧
    IsParallelField Euc3Chart Euc3 euclideanThree_parallelForm.V ∧
    IsParallelField Euc3Chart Euc3 euclideanThree_parallelForm.T ∧
    euclideanThree_parallelForm.B 0 ≠ euclideanThree_parallelForm.D 0 ∧
    ¬ IsRicciRecurrent Euc3Chart Euc3 ∧
    ¬ IsExtendedQuasiEinstein Euc3Chart Euc3 := by
  refine ⟨isParallelField_euc3BasisField 0, isParallelField_euc3BasisField 1,
    isParallelField_euc3BasisField 2, ?_, ?_, ?_⟩
  · intro hBD
    have hval := congrArg (fun (L : TangentSpace Euc3Chart (0 : Euc3) →L[ℝ] ℝ) ↦
      L (euclideanThree_parallelForm.V 0)) hBD
    simp only [ExtendedQuasiEinsteinForm.B_apply, ExtendedQuasiEinsteinForm.D_apply] at hval
    rw [euclideanThree_parallelForm.inner_V_V 0,
      euclideanThree_parallelForm.inner_V_T 0] at hval
    norm_num at hval
  · rintro ⟨⟨x, hx⟩, _⟩
    exact hx (ricciTensor_leviCivitaConnection_model_space x)
  · rintro ⟨h⟩
    exact h.ricciTensor_ne_zero 0 (ricciTensor_leviCivitaConnection_model_space 0)

/-- **Section 2.5–2.6 Counterexample**: on $\mathbb{R}^3$, no smooth unit vector field can be
concurrent. -/
theorem euclideanThree_not_isConcurrentField_of_norm_eq_one
    {ξ : Π x : Euc3, TangentSpace Euc3Chart x}
    (hξ : ContMDiff Euc3Chart Euc3Chart.tangent ∞
      (fun x : Euc3 ↦ (⟨x, ξ x⟩ : TangentBundle Euc3Chart Euc3)))
    (hnorm : ∀ x : Euc3, inner ℝ (ξ x) (ξ x) = 1) :
    ¬ IsConcurrentField Euc3Chart Euc3 ξ :=
  not_isConcurrentField_of_norm_eq_one hξ hnorm

/-- **Section 2.5 Coefficient Counterexample**: for $b = 2, \alpha = 1, c = 1, \beta = 1$,
$\gamma = 1$, the repaired mixed-generalized quasi-Einstein coefficient
$(c\gamma)^2 / (b\alpha^2) = 1/2$ differs from the paper's $(c\gamma)^2 / (b\alpha)^2 = 1/4$. -/
theorem concurrent_coeff_denominator_counterexample :
    let b : ℝ := 2
    let α : ℝ := 1
    let c : ℝ := 1
    let _β : ℝ := 1
    let γ : ℝ := 1
    b * (-(c * γ) / (b * α)) ^ 2 = (c * γ) ^ 2 / (b * α ^ 2) ∧
    (c * γ) ^ 2 / (b * α ^ 2) ≠ (c * γ) ^ 2 / (b * α) ^ 2 := by
  norm_num

end Section2_4To2_6Counterexamples

section Section3Counterexamples

/-- Unit vertical dilation field $V(x, t) = (0, t)$ on hyperbolic $3$-space $H^3$. -/
def h3DilationField (x : H3Space) : TangentSpace H3Chart x :=
  UpperHalfSpace.height x •
    UpperHalfSpace.constantField (WithLp.toLp 2 (0, (1 : ℝ))) x

private theorem height_eq_sndL_comp_coe :
    (UpperHalfSpace.height : H3Space → ℝ) =
      (WithLp.sndL 2 ℝ H3Horiz ℝ) ∘ UpperHalfSpace.coe := by
  funext y
  simp

private theorem contMDiff_height :
    ContMDiff H3Chart 𝓘(ℝ) ∞ (UpperHalfSpace.height : H3Space → ℝ) := by
  rw [height_eq_sndL_comp_coe]
  intro x
  exact (((WithLp.sndL 2 ℝ H3Horiz ℝ).contDiff.contDiffAt.contMDiffAt (n := ∞)).comp x
    ((UpperHalfSpace.contMDiff_coe x).of_le le_top))

private theorem contMDiff_h3DilationField :
    ContMDiff H3Chart H3Chart.tangent ∞
      (fun x : H3Space ↦ (⟨x, h3DilationField x⟩ : TangentBundle H3Chart H3Space)) :=
  contMDiff_height.smul_section
    (UpperHalfSpace.contMDiff_constantField (WithLp.toLp 2 (0, (1 : ℝ))))

private theorem inner_h3DilationField_self (x : H3Space) :
    inner ℝ (h3DilationField x) (h3DilationField x) = 1 := by
  have hpos : UpperHalfSpace.height x ≠ 0 := (UpperHalfSpace.height_pos x).ne'
  rw [h3DilationField, real_inner_smul_left, real_inner_smul_right,
    UpperHalfSpace.inner_def, UpperHalfSpace.constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have h1 : inner ℝ (WithLp.toLp 2 (0, (1 : ℝ)) : H3Model) (WithLp.toLp 2 (0, (1 : ℝ))) = 1 := by
    simp
  rw [h1]
  field_simp [hpos]

private theorem covariantDerivative_h3DilationField (x : H3Space) (u : TangentSpace H3Chart x) :
    (leviCivitaConnection H3Chart H3Space) h3DilationField x u =
      (tangentSpaceCastModel H3Chart x).symm
        (WithLp.toLp 2 (-(tangentSpaceCastModel H3Chart x u).fst, 0)) := by
  set c := tangentSpaceCastModel H3Chart x u
  have hu : UpperHalfSpace.constantField c x = u := by simp [c]
  rw [← hu]
  have hg : MDifferentiableAt H3Chart 𝓘(ℝ) (UpperHalfSpace.height : H3Space → ℝ) x :=
    (contMDiff_height x).mdifferentiableAt (by simp)
  have hvf : MDifferentiableAt H3Chart H3Chart.tangent
      (fun y : H3Space ↦ (⟨y, UpperHalfSpace.constantField
        (WithLp.toLp 2 (0, (1 : ℝ))) y⟩ : TangentBundle H3Chart H3Space)) x :=
    (UpperHalfSpace.contMDiff_constantField (WithLp.toLp 2 (0, (1 : ℝ))) x).mdifferentiableAt
      (by simp)
  change (leviCivitaConnection H3Chart H3Space)
    ((UpperHalfSpace.height : H3Space → ℝ) •
      UpperHalfSpace.constantField (WithLp.toLp 2 (0, (1 : ℝ)))) x
    (UpperHalfSpace.constantField c x) = _
  rw [(leviCivitaConnection H3Chart H3Space).isCovariantDerivativeOnUniv.leibniz hvf hg]
  have hderiv : mvfderiv H3Chart (UpperHalfSpace.height : H3Space → ℝ) x
      (UpperHalfSpace.constantField c x) = c.snd := by
    rw [height_eq_sndL_comp_coe, mvfderiv_comp_apply x
      ((WithLp.sndL 2 ℝ H3Horiz ℝ).contDiff (n := (1 : WithTop ℕ∞)).differentiable
        one_ne_zero x).mdifferentiableAt
      ((UpperHalfSpace.contMDiff_coe x).mdifferentiableAt (by simp))]
    have hext : (UpperHalfSpace.coe : H3Space → H3Model) = extChartAt H3Chart x := by
      ext y
      simp
    rw [hext, mfderiv_extChartAt_self, mvfderiv_eq_fderiv, (WithLp.sndL 2 ℝ H3Horiz ℝ).fderiv]
    simp
    rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hderiv]
  apply (tangentSpaceCastModel H3Chart x).injective
  simp only [map_add, map_smul, UpperHalfSpace.constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [UpperHalfSpace.leviCivitaConnection_const_apply]
  have hpos : UpperHalfSpace.height x ≠ 0 := (UpperHalfSpace.height_pos x).ne'
  apply (WithLp.linearEquiv 2 ℝ (H3Horiz × ℝ)).injective
  ext <;> simp [c, hpos]

/-- On hyperbolic $3$-space $H^3$, the unit vertical dilation field $V(x, t) = (0, t)$ satisfies
$\mathcal{L}_V g = -2 g + 2 B \otimes B$ ($\mathrm{div}\,V = -2$) and forms a generalised Ricci
soliton $(g, V)$ with constants $(c_1, c_2, \lambda) = (-1, 1, 1)$. -/
theorem upperHalfSpace_three_dilation_isGeneralisedRicciSoliton :
    IsGeneralisedRicciSoliton H3Chart H3Space h3DilationField (-1) 1 1 ∧
    ∀ x : H3Space, divergence H3Chart h3DilationField x = -2 := by
  have hpos : ∀ x : H3Space, UpperHalfSpace.height x ≠ 0 :=
    fun x ↦ (UpperHalfSpace.height_pos x).ne'
  have hB : ∀ (x : H3Space) (u : TangentSpace H3Chart x),
      inner ℝ u (h3DilationField x) =
        UpperHalfSpace.height x * ((tangentSpaceCastModel H3Chart x u).snd *
          (UpperHalfSpace.height x)⁻¹ ^ 2) := by
    intro x u
    rw [h3DilationField, real_inner_smul_right, UpperHalfSpace.inner_def,
      UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      WithLp.prod_inner_apply]
    simp only [WithLp.snd, inner_zero_right, RCLike.inner_apply, conj_trivial, one_mul, zero_add]
    ring
  have hL : ∀ (x : H3Space) (u v : TangentSpace H3Chart x),
      lieDerivMetric H3Chart h3DilationField x u v =
        (-2 : ℝ) * inner ℝ u v +
          2 * (inner ℝ u (h3DilationField x) * inner ℝ v (h3DilationField x)) := by
    intro x u v
    rw [lieDerivMetric_apply, covariantDerivative_h3DilationField,
      covariantDerivative_h3DilationField, UpperHalfSpace.inner_def, UpperHalfSpace.inner_def,
      UpperHalfSpace.inner_def, hB, hB, WithLp.prod_inner_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply, WithLp.ofLp_toLp, WithLp.fst, WithLp.snd,
      inner_neg_left, inner_neg_right, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm ((tangentSpaceCastModel H3Chart x v).ofLp.1)]
    have hx := hpos x
    field_simp [hx]
    ring
  have hdiv : ∀ x : H3Space, divergence H3Chart h3DilationField x = -2 := by
    intro x
    let bOnb := stdOrthonormalBasis ℝ (TangentSpace H3Chart x)
    have hsum := sum_lieDerivMetric_eq_two_mul_divergence h3DilationField x bOnb
    have htr1 : ∑ i, inner ℝ (bOnb i) (bOnb i) = 3 := by
      have hfin : Module.finrank ℝ (TangentSpace H3Chart x) = 3 := by
        rw [(tangentSpaceCastModel H3Chart x).toLinearEquiv.finrank_eq,
          (WithLp.linearEquiv 2 ℝ (H3Horiz × ℝ)).finrank_eq, Module.finrank_prod]
        simp [H3Horiz]
      simp [bOnb.orthonormal.1, hfin]
    have htr2 :
        ∑ i, inner ℝ (bOnb i) (h3DilationField x) * inner ℝ (bOnb i) (h3DilationField x) = 1 := by
      have hp := bOnb.sum_inner_mul_inner (h3DilationField x) (h3DilationField x)
      rw [inner_h3DilationField_self] at hp
      simpa only [real_inner_comm (h3DilationField x)] using hp
    simp_rw [hL, Finset.sum_add_distrib, ← Finset.mul_sum, htr1, htr2] at hsum
    linarith
  refine ⟨⟨contMDiff_h3DilationField, ?_, fun x u v ↦ ?_⟩, hdiv⟩
  · let x₀ : H3Space := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    refine ⟨x₀, fun h0 ↦ ?_⟩
    have hnrm := inner_h3DilationField_self x₀
    rw [h0, inner_zero_left] at hnrm
    norm_num at hnrm
  · have hfin : (Module.finrank ℝ H3Horiz : ℝ) = 2 := by simp [H3Horiz]
    rw [hL, UpperHalfSpace.ricciTensor_eq, hfin]
    rw [real_inner_comm (h3DilationField x) u, real_inner_comm (h3DilationField x) v]
    ring

/-- **Section 3.1 Proposition 3 Counterexample**: on $H^3$ ($n = 3, r = -6$) with $a = -2, b = 0,
c = 0$ and the unit soliton field $V(x, t) = (0, t)$ ($(c_1, c_2, \lambda) = (-1, 1, 1)$), the
repaired formula gives $\mathrm{div}\,V = (n - 1) c_1 + (r - n a) c_2 = -2$, whereas the paper's
formula $n (2 r - a) c_2$ evaluates to $-30 \ne -2$. -/
theorem upperHalfSpace_three_divergence_counterexample :
    let n : ℝ := 3
    let a : ℝ := -2
    let r : ℝ := -6
    let c₁ : ℝ := -1
    let c₂ : ℝ := 1
    ((n - 1) * c₁ + (r - n * a) * c₂ = -2) ∧
    (n * (2 * r - a) * c₂ = -30) ∧
    ((n - 1) * c₁ + (r - n * a) * c₂ ≠ n * (2 * r - a) * c₂) := by
  norm_num

/-- **Section 3.2 Proposition 3 Counterexample**: in dimension $n = 3$, the repaired constant
$\mu = -\frac{1}{n - 2} = -1$ differs from the paper's $-\frac{1}{1 - 2n} = \frac{1}{5}$. -/
theorem riemannSoliton_mu_constant_counterexample :
    let n : ℝ := 3
    (-(n - 2)⁻¹ = (-1 : ℝ)) ∧
    (-(1 - 2 * n)⁻¹ = (1 / 5 : ℝ)) ∧
    (-(n - 2)⁻¹ ≠ -(1 - 2 * n)⁻¹) := by
  norm_num

end Section3Counterexamples

end Papers.arxiv_2209_11921
