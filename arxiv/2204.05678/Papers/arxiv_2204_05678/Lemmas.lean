module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Bucataru, Oana Constantinescu,
   Georgeta Cretu, "First integrals for Finsler metrics with vanishing $\chi$-curvature",
   arXiv:2204.05678, https://arxiv.org/abs/2204.05678, DOI:
   https://doi.org/10.1007/s10455-022-09872-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05678.Defs
public import Papers.arxiv_2204_05678.BerwaldExample

/-!
# Section 2 Identities, Lemma 3.1 (`lemcfi`), and Lemma 3.2 (`lemchi`)

Faithful 1-to-1 formalization of the geometric structure identities in Section 2 and the two core
characterization lemmas in Section 3 of `arXiv:2204.05678`:

- Section 2: geodesic invariance $G(F) = 0$ and $d_h F = 0$, the symplectic/Hilbert $2$-form
  decomposition `\eqref{ddjf2}`, the symplectic volume form `\eqref{o'n}`, the repaired sign
  relation $\Omega'_F = -F^{n-1} dF \wedge \Omega_F$ (with an explicit $n = 3$ counterexample to
  the paper's `(-1)^(n-1)` factor at `main.tex:187, 371, 385`), and $\nabla g_{ij} = 0$.
- **Lemma 3.1 (, `main.tex:243-250`)**: equivalence of $\nabla E_{ij} = 0$,
  basicness of $d_h d_J S$, and $2\chi = i_G\omega$ for a basic $2$-form $\omega$.
- **Lemma 3.2 (, `main.tex:302-309`)**: equivalence of $\chi = 0$,
  $\mathcal{L}_G\alpha = 0$, $d_h d_J S = 0$, and $d\alpha = 2 E_{ij}\delta y^i \wedge dx^j$,
  together with $i_{\mathcal{C}}\alpha = 0$ and $i_G\alpha = 0$ (`main.tex:300`).
- Unconditional non-degenerate, non-Riemannian joint-hypothesis witnesses on the $3$-dimensional
  Berwald metric of Section 4.3 (where $E_{ij} \neq 0$, $\chi = 0$, and $\nabla E_{ij} = 0$).
-/

public section

namespace Papers.arxiv_2204_05678

open FinslerGeometry
open scoped ContDiff

section Section2Identities

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Geodesic invariance $G(F) = 0$ and horizontal constancy $d_h F = 0$ (`main.tex:156-159`). -/
theorem finsler_geodesic_and_horizontal_invariance (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    geodesicSprayDeriv F F x y = 0 ∧ horizFDeriv F F x y = 0 :=
  ⟨geodesicSprayDeriv_self_eq_zero hU hF hx hy, horizFDeriv_self_eq_zero hU hF hx hy⟩

/-- Symplectic $2$-form decomposition `\eqref{ddjf2}` (`main.tex:179`):
$\frac{1}{2} dd_J F^2 = g_{ij}\delta y^i \wedge dx^j = F\,dd_J F + dF \wedge d_J F$. -/
theorem symplectic_two_form_decomposition (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticTwoForm F x y = adaptedTwoForm F (fundamentalTensor (F x) y) x y ∧
      symplecticTwoForm F x y =
        F x y • hilbertTwoForm F x y +
          (extDeriv (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (Fin 0) (F p.1 p.2))
            (x, y)).wedge (hilbertOneForm F x y) :=
  ⟨symplecticTwoForm_eq_adaptedTwoForm hU hF hx hy, symplecticTwoForm_eq hU hF hx hy⟩

/-- Symplectic volume form `\eqref{o'n}` (`main.tex:183`): $\Omega'_F = \det g \, dx \wedge dy$. -/
theorem symplectic_volume_form_det (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticVolumeForm F x y = (fundamentalMatrix (F x) y).det • coordVolumeForm n :=
  symplecticVolumeForm_eq_det_mul hU hF hx hy

/-- Repaired volume-form relation (`main.tex:187`): for every dimension $n \ge 1$,
$\Omega'_F = -F^{n-1} dF \wedge \Omega_F$ and $\Omega_F = -F^{-n} i_{\mathcal{C}} \Omega'_F$. -/
theorem volume_forms_relation_repaired (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hn : 1 ≤ n) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    symplecticVolumeForm F x y =
      -(F x y ^ (n - 1)) •
        castDeg (by omega : 1 + (2 * n - 1) = 2 * n)
          ((extDeriv (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (Fin 0) (F p.1 p.2))
            (x, y)).wedge (contactVolumeForm F x y)) ∧
      contactVolumeForm F x y =
        -((F x y ^ n)⁻¹) •
          (castDeg (by omega : 2 * n = (2 * n - 1) + 1)
            (symplecticVolumeForm F x y)).curryLeft (liouvilleVector x y) :=
  ⟨symplecticVolumeForm_eq_neg_wedge_contactVolumeForm hU hF hn hx hy,
    contactVolumeForm_eq_neg_inv_pow_curryLeft_symplecticVolumeForm hU hF hn hx hy⟩

/-- Case-1 counterexample (`main.tex:187, 371, 385`): in dimension $n = 3$ on the Euclidean metric,
the factor $(-1)^{n-1} = +1$ gives the opposite sign to $\Omega'_F$. -/
theorem volume_forms_sign_counterexample_dim_three :
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ w ↦ ‖w‖
    let x : EuclideanSpace ℝ (Fin 3) := 0
    let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    symplecticVolumeForm F x y ≠
      ((-1 : ℝ) ^ (3 - 1) * F x y ^ (3 - 1)) •
        castDeg (by omega : 1 + (2 * 3 - 1) = 2 * 3)
          ((extDeriv (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            ContinuousAlternatingMap.constOfIsEmpty ℝ
              (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (Fin 0) (F p.1 p.2))
            (x, y)).wedge (contactVolumeForm F x y)) :=
  contactVolumeForm_dim_three_sign_counterexample

/-- Covariant constancy of the fundamental tensor $\nabla g_{ij} = 0$ (`main.tex:231`). -/
theorem dynamical_cov_deriv_metric_eq_zero (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    dynamicalCovDerivBilin F (fun z w ↦ fundamentalTensor (F z) w) x y = 0 :=
  dynamicalCovDerivBilin_fundamentalTensor_eq_zero hU hF hx hy

/-- Mean Berwald curvature via the $S$-function `\eqref{es}` (`main.tex:218`):
$E_{ij} = \frac{1}{2} \frac{\partial^2 S}{\partial y^i \partial y^j}$. -/
theorem mean_berwald_from_s_curvature {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ 1 σ U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldCurvature F x y u v =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (sCurvatureWith σ F x)) y u v :=
  meanBerwaldCurvature_eq_half_fderiv2_sCurvatureWith hU hF hσ_cd hσ_pos hx hy u v

end Section2Identities

section CoreLemmas

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {σ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Lemma 3.1 (, `main.tex:243-250`).**
On a Finsler manifold $(U, F)$, the following three conditions are equivalent:
1. $\nabla E_{ij} = 0$;
2. $d_h d_J S$ is a basic $2$-form ($\partial_y (d_h d_J S) = 0$);
3. there exists a basic $2$-form $\omega(x)$ such that $2\chi = i_G\omega$. -/
theorem lemma_lemcfi (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    List.TFAE [
      ∀ x ∈ U, ∀ y ≠ 0, dynamicalCovDerivBilin F (meanBerwaldCurvature F) x y = 0,
      ∀ x ∈ U, ∀ y ≠ 0, fderiv ℝ (horizVertMixedSCurvature σ F x) y = 0,
      ∃ B : EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        (∀ x ∈ U, ∀ u v, B x u v = -B x v u) ∧
        (∀ x ∈ U, ∀ y ≠ 0, (2 : ℝ) • chiCurvatureWith σ F x y = B x y)] :=
  dynamicalCovDerivMeanBerwald_tfae hU hF hσ_cd hσ_pos

/-- Contraction identities for the $1$-form $\alpha$ (`main.tex:300`):
$i_{\mathcal{C}}\alpha = 0$ and $i_G\alpha = 0$. -/
theorem alpha_contractions (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    dualSymmetryAlpha σ F x y ![liouvilleVector x y] = 0 ∧
      dualSymmetryAlpha σ F x y ![sprayVector F x y] = 0 :=
  ⟨frolicherNijenhuisAlphaWith_interior_liouville hU hF hσ_cd hσ_pos hx hy,
    frolicherNijenhuisAlphaWith_interior_spray hU hF hσ_cd hσ_pos hx hy⟩

/-- Lie derivative and exterior derivative identities for $\alpha$
(`\eqref{lgalpha}`, `main.tex:313, 333`):
$\mathcal{L}_G \alpha = 2\chi$ and $d\alpha = d_h d_J S + 2 E_{ij}\,\delta y^i \wedge dx^j$. -/
theorem alpha_lie_and_ext_deriv (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    (∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      TauCeti.lieDerivForm (fun p ↦ sprayVector F p.1 p.2)
        (fun p ↦ dualSymmetryAlpha σ F p.1 p.2) (x, y) ![v] =
      2 * chiCurvatureWith σ F x y v.1) ∧
    extDeriv (fun p ↦ dualSymmetryAlpha σ F p.1 p.2) (x, y) =
      horizExtDerivVertS σ F x y +
        (2 : ℝ) • adaptedTwoForm F (meanBerwaldCurvature F x y) x y := by
  refine ⟨fun v ↦ ?_, extDeriv_frolicherNijenhuisAlphaWith_eq hU hF hσ_cd hσ_pos hx hy⟩
  rw [lieDerivForm_sprayVector_frolicherNijenhuisAlphaWith hU hF hσ_cd hσ_pos hx hy]
  exact eulerLagrangeSCurvatureWith_eq_two_chiCurvatureWith hU hF hσ_cd hσ_pos hx hy v

/-- **Lemma 3.2 (, `main.tex:302-309`).**
On a Finsler manifold $(U, F)$, the $\chi$-curvature vanishes if and only if any of the following
equivalent conditions holds:
1. $\mathcal{L}_G \alpha = 0$ ($\alpha$ is geodesically invariant / a dual symmetry);
2. $d_h d_J S = 0$ ($S$ is a Hamel function);
3. $d\alpha = 2 E_{ij}\,\delta y^i \wedge dx^j$. -/
theorem lemma_lemchi (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    List.TFAE [
      ∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ F x y = 0,
      ∀ x ∈ U, ∀ y ≠ 0,
        TauCeti.lieDerivForm (fun p ↦ sprayVector F p.1 p.2)
          (fun p ↦ dualSymmetryAlpha σ F p.1 p.2) (x, y) = 0,
      ∀ x ∈ U, ∀ y ≠ 0, horizExtDerivVertS σ F x y = 0,
      ∀ x ∈ U, ∀ y ≠ 0,
        extDeriv (fun p ↦ dualSymmetryAlpha σ F p.1 p.2) (x, y) =
          adaptedTwoForm F ((2 : ℝ) • meanBerwaldCurvature F x y) x y] :=
  chiCurvatureWith_eq_zero_tfae hU hF hσ_cd hσ_pos

/-- Coordinate-matrix identification between `scaledMeanBerwaldEndoMatrix` applied to
`berwaldExampleF` and `berwaldExampleEndoMat`. -/
theorem scaledMeanBerwaldEndoMatrix_berwaldExampleF (x y : EuclideanSpace ℝ (Fin 3)) :
    scaledMeanBerwaldEndoMatrix berwaldExampleF x y = berwaldExampleEndoMat x y := by
  rw [scaledMeanBerwaldEndoMatrix_def, berwaldExampleEndoMat_apply]
  congr 2
  ext i j
  exact meanBerwaldMatrix_apply berwaldExampleF x y i j

/-- Unconditional non-degenerate non-Riemannian joint-hypothesis witness for Lemmas 3.1 and 3.2:
the $3$-dimensional Berwald metric `berwaldExampleF` on `Metric.ball 0 1` has vanishing
$\chi$-curvature, covariantly constant non-zero mean Berwald curvature ($\nabla E_{ij} = 0$,
$\mathrm{Tr}(\mathcal{E})(0, e_0) = 8 \neq 0$), and geodesically invariant $1$-form $\alpha$. -/
theorem lemmas_nondegenerate_witness :
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    IsOpen U ∧ IsSmoothFinslerMetricOn berwaldExampleF U ∧
      ContDiffOn ℝ ∞ σ U ∧ (∀ z ∈ U, 0 < σ z) ∧
      (∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ berwaldExampleF x y = 0) ∧
      (∀ x ∈ U, ∀ y ≠ 0,
        dynamicalCovDerivBilin berwaldExampleF (meanBerwaldCurvature berwaldExampleF) x y = 0) ∧
      (∀ x ∈ U, ∀ y ≠ 0,
        TauCeti.lieDerivForm (fun p ↦ sprayVector berwaldExampleF p.1 p.2)
          (fun p ↦ dualSymmetryAlpha σ berwaldExampleF p.1 p.2) (x, y) = 0) ∧
      powerTraceIntegral berwaldExampleF 1 witnessX0 witnessY0 = 8 := by
  let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hF : IsSmoothFinslerMetricOn berwaldExampleF U := isSmoothFinslerMetricOn_berwaldExampleF
  have hσ_cd : ContDiffOn ℝ ∞ σ U := contDiffOn_const
  have hσ_pos : ∀ z ∈ U, 0 < σ z := fun _ _ ↦ zero_lt_one
  have hχ : ∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ berwaldExampleF x y = 0 := fun x hx y hy ↦
    isConstantFlagCurvatureOn_berwaldExampleF.chiCurvatureWith_eq_zero
      hU hF (hσ_cd.of_le (by simp)) hσ_pos hx hy
  have hNablaE : ∀ x ∈ U, ∀ y ≠ 0,
      dynamicalCovDerivBilin berwaldExampleF (meanBerwaldCurvature berwaldExampleF) x y = 0 := by
    have htfae := lemma_lemcfi hU hF (hσ_cd.of_le (by simp)) hσ_pos
    apply (htfae.out 1 3).mpr
    exact ⟨fun _ ↦ 0, fun _ _ _ _ ↦ by simp, fun x hx y hy ↦ by simp [hχ x hx y hy]⟩
  have hLα : ∀ x ∈ U, ∀ y ≠ 0,
      TauCeti.lieDerivForm (fun p ↦ sprayVector berwaldExampleF p.1 p.2)
        (fun p ↦ dualSymmetryAlpha σ berwaldExampleF p.1 p.2) (x, y) = 0 := by
    have htfae := lemma_lemchi hU hF hσ_cd hσ_pos
    exact (htfae.out 1 2).mp hχ
  have htr : powerTraceIntegral berwaldExampleF 1 witnessX0 witnessY0 = 8 := by
    have h1 := paperExampleG1_witness0_ne_trace.2.1
    rw [powerTraceIntegral_def, firstIntegralPowerTrace_apply, pow_one,
      scaledMeanBerwaldEndoMatrix_berwaldExampleF]
    exact h1
  exact ⟨hU, hF, hσ_cd, hσ_pos, hχ, hNablaE, hLα, htr⟩

end CoreLemmas

end Papers.arxiv_2204_05678
