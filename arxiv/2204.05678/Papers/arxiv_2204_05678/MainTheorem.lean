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

public import Papers.arxiv_2204_05678.Lemmas

/-!
# Main Theorem (Theorem 1.1) and Newton's Identities for `arXiv:2204.05678`

Faithful formalization of Theorem 1.1 of
Bucataru, Constantinescu, and Crețu (`arXiv:2204.05678`), including:

- Characteristic polynomial structure (`\eqref{pl}`, `main.tex:92-94`): $\mathcal{E}^i_j y^j = 0$,
  $\det(\mathcal{E}) = 0$, $g_0 = 1$, $g_n = 0$, and positive $0$-homogeneity of $f_a$ and $g_a$.
- **First proof of Theorem 1.1 (`main.tex:239-286`)**: via $\nabla E_{ij} = 0$ (Lemma 3.1),
  $\nabla \mathcal{E} = 0$, and $G(\mathrm{Tr}(\mathcal{E}^a)) = 0$.
- **Second proof of Theorem 1.1 (`main.tex:288-402`)**: via the invariant $(2n-1)$-forms
  $\Omega_a$ (`\eqref{oa}`), $\mathcal{L}_{G/F}\Omega_a = 0$, and $\Omega_a = g_{n-a}\Omega_n$
  (`\eqref{ga}`).
- **Newton's determinant identities (, `main.tex:403-415`)** relating
  $\{f_1, \dots, f_{n-1}\}$ and $\{g_1, \dots, g_{n-1}\}$.
- **Manifold-level Theorem 1.1 (`theorem_mainthm_manifold`)** on any smooth $n$-dimensional
  Finsler manifold $(M, F)$ with $n \ge 2$ and vanishing $\chi$-curvature.
- Unconditional non-degenerate non-Riemannian joint-hypothesis witness on the $3$-dimensional
  Berwald metric of Section 4.3 (`f_1(0, e_0) = 8`, `g_2(0, e_0) = 16`).
-/

public section

namespace Papers.arxiv_2204_05678

open FinslerGeometry
open scoped ContDiff Manifold

section SpectralStructure

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Characteristic polynomial expansion `\eqref{pl}` (`main.tex:92-94`):
$\det(\mathcal{E} + \Lambda I) = \sum_{a=0}^n g_a \Lambda^{n-a}$ with $g_0 = 1$,
$g_1 = f_1 = \mathrm{Tr}(\mathcal{E})$, $\mathcal{E}(y) = 0$, and $g_n = \det(\mathcal{E}) = 0$. -/
theorem charpoly_structure (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) (Λ : ℝ) :
    (meanBerwaldTensorMatrix F x y + Λ • 1).det =
      ∑ a ∈ Finset.range (n + 1), charpolyCoeff F a x y * Λ ^ (n - a) ∧
    charpolyCoeff F 0 x y = 1 ∧
    charpolyCoeff F 1 x y = powerTraceIntegral F 1 x y ∧
    meanBerwaldTensorEndo F x y y = 0 ∧
    charpolyCoeff F n x y = 0 :=
  ⟨by
      simp_rw [charpolyCoeff_def, firstIntegralCharpolyCoeff_def]
      exact Matrix.det_add_smul_one_eq_sum_charpolyShiftCoeff _ Λ,
    firstIntegralCharpolyCoeff_zero F x y,
    firstIntegralCharpolyCoeff_one F x y,
    meanBerwaldEndomorphism_apply_self hU hF hx hy,
    firstIntegralCharpolyCoeff_self hU hF hx hy⟩

/-- Positive $0$-homogeneity of $f_a$ and $g_a$ in the fiber variable $y$ (`main.tex:94, 98`). -/
theorem firstIntegrals_zero_homogeneous (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) (a : ℕ) :
    powerTraceIntegral F a x (t • y) = powerTraceIntegral F a x y ∧
      charpolyCoeff F a x (t • y) = charpolyCoeff F a x y :=
  ⟨firstIntegralPowerTrace_smul_pos hU hF hx hy ht a,
    firstIntegralCharpolyCoeff_smul_pos hU hF hx hy ht a⟩

/-- **Newton's determinant identities (, `main.tex:403-415`).**
For every $a \in \mathbb{N}$ (in particular $a \in \{1, \dots, n-1\}$),
$g_a = \frac{1}{a!} \det H_a(f_1, \dots, f_a)$. -/
theorem newton_identities (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (a : ℕ) :
    charpolyCoeff F a x y = Matrix.newtonDet (fun k ↦ powerTraceIntegral F k x y) a :=
  firstIntegralCharpolyCoeff_eq_newtonDet F x y a

end SpectralStructure

section TwoProofsOfMainTheorem

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {σ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **First proof of Theorem 1.1 (`main.tex:239-286`)**: via $\chi = 0 \implies \nabla E_{ij} = 0$
(Lemma 3.1) $\implies \nabla \mathcal{E} = 0 \implies G(f_a) = 0$ and (via Newton's recurrence)
$G(g_a) = 0$. -/
theorem theorem_mainthm_first_proof (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) (a : ℕ) :
    geodesicSprayDeriv F (powerTraceIntegral F a) x y = 0 ∧
      geodesicSprayDeriv F (charpolyCoeff F a) x y = 0 :=
  ⟨geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero hU hF hσ_cd hσ_pos hχ hx hy a,
    geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero_of_powerTrace hU hF hx hy
      (fun k ↦ geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero hU hF hσ_cd hσ_pos hχ hx hy k) a⟩

/-- Proportionality and Reeb invariance of the $(2n-1)$-forms $\Omega_a$ (`\eqref{oa}`,
`\eqref{ga}`, `main.tex:343-366`): when $\chi = 0$, $\mathcal{L}_{G/F}\Omega_a = 0$ and
$\Omega_a = g_{n-a}\Omega_n$ for all $1 \le a \le n$. -/
theorem invariant_forms_proportionality_and_reeb_invariance (hU : IsOpen U)
    (hF : IsSmoothFinslerMetricOn F U) (hσ_cd : ContDiffOn ℝ ∞ σ U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) (hn : 1 ≤ n)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    invariantSphereForm σ F a x y =
      charpolyCoeff F (n - a) x y • invariantSphereForm σ F n x y ∧
    TauCeti.lieDerivForm (fun p ↦ reebVector F p.1 p.2)
      (fun p ↦ invariantSphereForm σ F a p.1 p.2) (x, y) = 0 := by
  have hEL : ∀ z ∈ U, ∀ w ≠ 0, eulerLagrangeSCurvatureWith σ F z w = 0 := fun z hz w hw ↦
    (eulerLagrangeSCurvatureWith_eq_zero_iff hU hF hσ_cd hσ_pos hz hw).mpr (hχ z hz w hw)
  have hdhAll : ∀ z ∈ U, ∀ w ≠ 0, horizExtDerivVertS σ F z w = 0 :=
    ((chiCurvatureWith_eq_zero_tfae hU hF hσ_cd hσ_pos).out 1 3).mp hχ
  have hdh : horizExtDerivVertS σ F x y = 0 := hdhAll x hx y hy
  refine ⟨?_, lieDerivForm_reebVector_invariantTopSphereForm_eq_zero
    hU hF hσ_cd hσ_pos hn ha1 han hEL hx hy⟩
  simp only [invariantSphereForm_def, charpolyCoeff_def]
  rw [invariantTopSphereForm_self σ F hn]
  exact invariantTopSphereForm_eq_charpolyShiftCoeff_smul hU hF hσ_cd hσ_pos hn ha1 han hx hy hdh

/-- **Second proof of Theorem 1.1 (`main.tex:288-402`)**: via Reeb invariance of $\Omega_a$
and proportionality $\Omega_a = g_{n-a}\Omega_n \implies G(g_a) = 0$, followed by Newton's
recurrence to conclude $G(f_a) = 0$. -/
theorem theorem_mainthm_second_proof (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ ∞ σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (hn : 2 ≤ n)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    {a : ℕ} (ha : a ≤ n) :
    geodesicSprayDeriv F (charpolyCoeff F a) x y = 0 ∧
      geodesicSprayDeriv F (powerTraceIntegral F a) x y = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hg : ∀ k ≤ n, geodesicSprayDeriv F (charpolyCoeff F k) x y = 0 := fun k hk ↦
    geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero_via_forms
      hU hF hσ_cd hσ_pos hn1 hk hχ hx hy
  exact ⟨hg a ha,
    geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero_of_charpoly hU hF hx hy hg a⟩

/-- **Theorem 1.1 (, `main.tex:97-103`).**
For a smooth Finsler metric $F$ on an open domain $U \subseteq \mathbb{R}^n$ ($n \ge 2$) of
vanishing $\chi$-curvature, the $n - 1$ positively $0$-homogeneous functions
$f_a = \mathrm{Tr}(\mathcal{E}^a)$ and the characteristic polynomial coefficients
$g_a$ ($a \in \{1, \dots, n - 1\}$) are first integrals for the geodesic spray $G$:
$G(f_a) = 0$ and $G(g_a) = 0$. -/
theorem theorem_mainthm (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) (_hn : 2 ≤ n)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0) :
    ∀ a ∈ Finset.Icc 1 (n - 1), ∀ x ∈ U, ∀ y ≠ 0,
      (∀ t : ℝ, 0 < t →
        powerTraceIntegral F a x (t • y) = powerTraceIntegral F a x y ∧
        charpolyCoeff F a x (t • y) = charpolyCoeff F a x y) ∧
      geodesicSprayDeriv F (powerTraceIntegral F a) x y = 0 ∧
      geodesicSprayDeriv F (charpolyCoeff F a) x y = 0 := fun a _ _ hx _ hy ↦
  ⟨fun _ ht ↦ firstIntegrals_zero_homogeneous hU hF hx hy ht a,
    (theorem_mainthm_first_proof hU hF hσ_cd hσ_pos hχ hx hy a).1,
    (theorem_mainthm_first_proof hU hF hσ_cd hσ_pos hχ hx hy a).2⟩

/-- **Geodesic constancy form of Theorem 1.1**: under vanishing $\chi$-curvature, $f_a$ and $g_a$
are constant along every regular Finsler geodesic $\gamma : I \to U$. -/
theorem theorem_mainthm_geodesic_constancy (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 2 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith σ F z w = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} (hI : Convex ℝ I)
    (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I) (a : ℕ) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    powerTraceIntegral F a (γ t) (deriv γ t) = powerTraceIntegral F a (γ s) (deriv γ s) ∧
      charpolyCoeff F a (γ t) (deriv γ t) = charpolyCoeff F a (γ s) (deriv γ s) :=
  ⟨const_along_geodesic_firstIntegralPowerTrace hU hF hσ_cd hσ_pos hχ hI hγU hγ_ne hγ a ht hs,
    const_along_geodesic_firstIntegralCharpolyCoeff hU hF hσ_cd hσ_pos hχ hI hγU hγ_ne hγ a ht hs⟩

/-- **Manifold-level Theorem 1.1 (`main.tex:75-103`)**: for any smooth $n$-dimensional Finsler
manifold $(M, F)$ ($n \ge 2$) with vanishing $\chi$-curvature on charts, in every coordinate chart
at $\alpha \in M$ the chart representations of $f_a$ and $g_a$ ($a \in \{1, \dots, n - 1\}$)
are first integrals of the chart geodesic spray. -/
theorem theorem_mainthm_manifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (_hn : 2 ≤ n)
    (hF : IsFinslerStructure n F) (hχ : HasVanishingChiCurvatureOnCharts n F)
    (α : M) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) (hv : v ≠ 0) (a : ℕ) :
    geodesicSprayDeriv (chartFinsler n F α) (powerTraceIntegral (chartFinsler n F α) a) u v = 0 ∧
      geodesicSprayDeriv (chartFinsler n F α) (charpolyCoeff (chartFinsler n F α) a) u v = 0 :=
  hF.geodesicSprayDeriv_chartFinsler_firstIntegrals_eq_zero hχ α hu hv a

/-- Unconditional non-degenerate non-Riemannian joint-hypothesis witness for Theorem 1.1:
the $3$-dimensional Berwald metric on $B^3$ satisfies all hypotheses of Theorem 1.1 with $n = 3$,
and attains strictly non-zero values $f_1(0, e_0) = 8$, $g_2(0, e_0) = 16$. -/
theorem theorem_mainthm_nondegenerate_witness :
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    IsOpen U ∧ IsSmoothFinslerMetricOn berwaldExampleF U ∧
      ContDiffOn ℝ ∞ σ U ∧ (∀ z ∈ U, 0 < σ z) ∧
      (∀ x ∈ U, ∀ y ≠ 0, chiCurvatureWith σ berwaldExampleF x y = 0) ∧
      (∀ a ∈ Finset.Icc 1 2, ∀ x ∈ U, ∀ y ≠ 0,
        geodesicSprayDeriv berwaldExampleF (powerTraceIntegral berwaldExampleF a) x y = 0 ∧
        geodesicSprayDeriv berwaldExampleF (charpolyCoeff berwaldExampleF a) x y = 0) ∧
      powerTraceIntegral berwaldExampleF 1 witnessX0 witnessY0 = 8 ∧
      charpolyCoeff berwaldExampleF 2 witnessX0 witnessY0 = 16 := by
  obtain ⟨hU, hF, hσ_cd, hσ_pos, hχ, _, _, hf1⟩ := lemmas_nondegenerate_witness
  refine ⟨hU, hF, hσ_cd, hσ_pos, hχ, fun a ha x hx y hy ↦ ?_, hf1, ?_⟩
  · have hmt := theorem_mainthm hU hF (hσ_cd.of_le (by simp)) hσ_pos (by omega) hχ a ha x hx y hy
    exact ⟨hmt.2.1, hmt.2.2⟩
  · have hx0 : witnessX0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp [witnessX0_def]
    have hy0 : witnessY0 ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp [witnessY0_def] at this
    have hdet := det_add_smul_berwaldExampleEndoMat hx0 hy0
    have hpoly : ∀ Λ : ℝ,
        (meanBerwaldTensorMatrix berwaldExampleF witnessX0 witnessY0 + Λ • 1).det =
          Λ ^ 3 + trueG1 witnessX0 witnessY0 * Λ ^ 2 + trueG2 witnessX0 witnessY0 * Λ := by
      intro Λ
      rw [meanBerwaldTensorMatrix_def, scaledMeanBerwaldEndoMatrix_berwaldExampleF]
      exact hdet Λ
    have hch := fun Λ ↦ (charpoly_structure hU hF hx0 hy0 Λ).1
    have h0 : charpolyCoeff berwaldExampleF 0 witnessX0 witnessY0 = 1 :=
      firstIntegralCharpolyCoeff_zero _ _ _
    have h1 : charpolyCoeff berwaldExampleF 1 witnessX0 witnessY0 = 8 := by
      rw [charpolyCoeff_def, firstIntegralCharpolyCoeff_one]; exact hf1
    have h3 : charpolyCoeff berwaldExampleF 3 witnessX0 witnessY0 = 0 :=
      firstIntegralCharpolyCoeff_self hU hF hx0 hy0
    have ht1 : trueG1 witnessX0 witnessY0 = 8 := by
      rw [← trace_berwaldExampleEndoMat hx0 hy0]
      exact paperExampleG1_witness0_ne_trace.2.1
    have ht2 : trueG2 witnessX0 witnessY0 = 16 := paperExampleG2_witness0_ne_trueG2.2.1
    have heq1 := (hch 1).symm.trans (hpoly 1)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, mul_one] at heq1
    rw [h0, h1, h3, ht1, ht2] at heq1
    linarith

end TwoProofsOfMainTheorem

end Papers.arxiv_2204_05678
