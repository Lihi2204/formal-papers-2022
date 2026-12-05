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

public import Papers.arxiv_2204_05678.MainTheorem

/-!
# Section 4: Corollary 4.1 (`const`), Alternative Expressions, and Example Integration

Formalization of Section 4 of `arXiv:2204.05678`:

- **Section 4.1 (, `main.tex:422-443`)**:
  - `corollary_const`: Finsler metrics of constant flag curvature have vanishing $\chi$-curvature
    and hence $f_a$, $g_a$ are constant along all geodesics.
  - `eq_g_n_sub_one_det` and `eq_g_n_sub_one_borderedDet`: determinant and bordered-determinant
    formulas for $g_{n-1}$ (`main.tex:437`).
- **Section 4.2 (, , `main.tex:445-462`)**:
  - `eq_eCL`: $E_{ij} = \frac{1}{2}(I_{j;i} + J_{i\cdot j})$.
  - `eq_f1_repaired`: the sharp trace identity $g_1 = f_1 = F g^{ij}(I_{j;i} + J_{i\cdot j})$.
  - `eq_f1_paper_counterexample`: Case-1 counterexample refuting the missing-$2F$ formula
    $g_1 = f_1 = \frac{1}{2} g^{ij}(I_{j;i} + J_{i\cdot j})$ at `main.tex:458`, evaluated on the
    Section 4.3 Berwald metric at $(0, e_0)$ where the paper's RHS equals $4 \neq 8 = f_1$.
- **Section 4.3 (`main.tex:464-500`)**:
  - Full integration of `BerwaldExample.lean` with `FirstIntegrals`: vanishing $\chi$-curvature,
    exact identification of `charpolyCoeff berwaldExampleF 1 = trueG1` and
    `charpolyCoeff berwaldExampleF 2 = trueG2`, geodesic constancy along geodesics, Poisson
    commutation `{trueG1, trueG2} = 0`, and non-degenerate witness for Corollary 4.1.
-/

public section

namespace Papers.arxiv_2204_05678

open FinslerGeometry

section Section4_1

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Corollary 4.1 (, `main.tex:424-426`)** — geodesic constancy form:
for a smooth Finsler metric $F$ of constant flag curvature $k$, the functions $f_a$ (`\eqref{fa}`)
and the characteristic polynomial coefficients $g_a$ (`\eqref{pl}`) are constant along every
regular geodesic of $F$. -/
theorem corollary_const {k : ℝ} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hK : IsConstantFlagCurvatureOn F U k)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} (hI : Convex ℝ I)
    (hγU : ∀ t ∈ I, γ t ∈ U) (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0)
    (hγ : IsFinslerGeodesic F γ I) (a : ℕ) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    powerTraceIntegral F a (γ t) (deriv γ t) = powerTraceIntegral F a (γ s) (deriv γ s) ∧
      charpolyCoeff F a (γ t) (deriv γ t) = charpolyCoeff F a (γ s) (deriv γ s) :=
  ⟨hK.const_along_geodesic_firstIntegralPowerTrace hU hF hI hγU hγ_ne hγ a ht hs,
    hK.const_along_geodesic_firstIntegralCharpolyCoeff hU hF hI hγU hγ_ne hγ a ht hs⟩

/-- **Corollary 4.1** — spray-derivative form: for constant flag curvature $k$,
$\chi = 0$ and $G(f_a) = G(g_a) = 0$. -/
theorem corollary_const_sprayDeriv {k : ℝ} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hK : IsConstantFlagCurvatureOn F U k) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ≠ 0) (a : ℕ) :
    chiCurvatureWith (fun _ ↦ (1 : ℝ)) F x y = 0 ∧
      geodesicSprayDeriv F (powerTraceIntegral F a) x y = 0 ∧
      geodesicSprayDeriv F (charpolyCoeff F a) x y = 0 := by
  have hχ : ∀ z ∈ U, ∀ w ≠ 0, chiCurvatureWith (fun _ ↦ (1 : ℝ)) F z w = 0 := fun z hz w hw ↦
    hK.chiCurvatureWith_eq_zero hU hF contDiffOn_const (fun _ _ ↦ zero_lt_one) hz hw
  exact ⟨hχ x hx y hy,
    geodesicSprayDeriv_firstIntegralPowerTrace_eq_zero hU hF contDiffOn_const
      (fun _ _ ↦ zero_lt_one) hχ hx hy a,
    geodesicSprayDeriv_firstIntegralCharpolyCoeff_eq_zero hU hF contDiffOn_const
      (fun _ _ ↦ zero_lt_one) hχ hx hy a⟩

/-- Section 4.1 determinant formula for $g_{n-1}$ (`main.tex:437`, matching `[BCC21, (1.1)]`):
$g_{n-1} = \frac{1}{\det g} \det(2 F E_{ij} + F_{y^i} F_{y^j})$. -/
theorem eq_g_n_sub_one_det (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    charpolyCoeff F (n - 1) x y =
      (fundamentalMatrix (F x) y).det⁻¹ *
        ((2 * F x y) • meanBerwaldMatrix F x y +
          Matrix.of fun i j : Fin n ↦ partialDeriv (F x) y i * partialDeriv (F x) y j).det :=
  firstIntegralCharpolyCoeff_sub_one_eq_det_div hU hF hn hx hy

/-- Section 4.1 bordered-determinant formula for $g_{n-1}$ (`main.tex:437-441`):
$g_{n-1} = \frac{-1}{\det g} \det
  \begin{pmatrix} 2 F E_{ij} & F_{y^i} \\ F_{y^j} & 0 \end{pmatrix}$. -/
theorem eq_g_n_sub_one_borderedDet (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) (hn : 1 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    charpolyCoeff F (n - 1) x y =
      -((fundamentalMatrix (F x) y).det⁻¹) *
        (Matrix.rankOneBorderedMatrix ((2 * F x y) • meanBerwaldMatrix F x y)
          (fun i ↦ partialDeriv (F x) y i) (fun j ↦ partialDeriv (F x) y j) 0).det :=
  firstIntegralCharpolyCoeff_sub_one_eq_neg_borderedDet_div hU hF hn hx hy

end Section4_1

section Section4_2

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {σ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Section 4.2 equation `\eqref{eCL}` (`main.tex:448`):
$E_{ij} = \frac{1}{2} \{I_{j;i} + J_{i\cdot j}\}$. -/
theorem eq_eCL (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldCurvature F x y u v =
      (1 / 2 : ℝ) *
        (berwaldHorizCovDerivCartan F x y u v +
          fderiv ℝ (meanLandsbergCovector σ F x) y v u) :=
  meanBerwaldCurvature_eq_half_cartan_landsberg hU hF hσ_pos hx hy u v

/-- Repaired Section 4.2 equation `\eqref{f1}` (`main.tex:458`):
$g_1 = f_1 = F g^{ij}\{I_{j;i} + J_{i\cdot j}\}$ (restoring the factor $2F$ from
$\mathcal{E}^i_j = 2 F g^{ik} E_{kj}$). -/
theorem eq_f1_repaired (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    charpolyCoeff F 1 x y = cartanLandsbergTrace σ F x y ∧
      powerTraceIntegral F 1 x y = cartanLandsbergTrace σ F x y := by
  have h := firstIntegralPowerTrace_one_eq_cartan_landsberg hU hF hσ_pos hx hy
  rw [charpolyCoeff_def, firstIntegralCharpolyCoeff_one, cartanLandsbergTrace_def]
  exact ⟨h, h⟩

/-- Exact ratio between the paper's displayed RHS of `\eqref{f1}` (`main.tex:458`) and $f_1$:
$\frac{1}{2} g^{ij}\{I_{j;i} + J_{i\cdot j}\} = \frac{1}{2 F} f_1$. -/
theorem eq_f1_paper_ratio (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_pos : ∀ z ∈ U, 0 < σ z) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    cartanLandsbergHalfTrace σ F x y = (2 * F x y)⁻¹ * powerTraceIntegral F 1 x y := by
  rw [cartanLandsbergHalfTrace_def]
  exact half_cartan_landsberg_trace_eq hU hF hσ_pos hx hy

/-- **Case-1 counterexample to `\eqref{f1}` (`main.tex:458`)**: on the $3$-dimensional Berwald
metric `berwaldExampleF` at $(x_0, y_0) = (0, e_0)$ (which has constant curvature $0$ and
vanishing $\chi$-curvature, with $F(0, e_0) = 1$), the paper's expression
$\frac{1}{2} g^{ij}(I_{j;i} + J_{i\cdot j})$ evaluates to $4$, whereas $f_1 = g_1 = 8 \neq 4$. -/
theorem eq_f1_paper_counterexample :
    let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    cartanLandsbergHalfTrace σ berwaldExampleF witnessX0 witnessY0 = 4 ∧
      powerTraceIntegral berwaldExampleF 1 witnessX0 witnessY0 = 8 ∧
      cartanLandsbergHalfTrace σ berwaldExampleF witnessX0 witnessY0 ≠
        powerTraceIntegral berwaldExampleF 1 witnessX0 witnessY0 := by
  intro σ
  have hx0 : witnessX0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [witnessX0_def]
  have hy0 : witnessY0 ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [witnessY0_def] at this
  have hF0 : berwaldExampleF witnessX0 witnessY0 = 1 := by
    rw [berwaldExampleF_apply, berwaldRadicand_apply, witnessX0_def, witnessY0_def]
    have hny : ‖WithLp.toLp 2 ![(1 : ℝ), 0, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    simp [hny]
  have hf1 : powerTraceIntegral berwaldExampleF 1 witnessX0 witnessY0 = 8 :=
    lemmas_nondegenerate_witness.2.2.2.2.2.2.2
  have hratio := eq_f1_paper_ratio Metric.isOpen_ball isSmoothFinslerMetricOn_berwaldExampleF
    (σ := σ) (fun _ _ ↦ zero_lt_one) hx0 hy0
  rw [hF0, hf1] at hratio
  have h4 : cartanLandsbergHalfTrace σ berwaldExampleF witnessX0 witnessY0 = 4 := by
    rw [hratio]; norm_num
  exact ⟨h4, hf1, by rw [h4, hf1]; norm_num⟩

end Section4_2

section Section4_3Integration

/-- On `Metric.ball 0 1 ⊂ ℝ³`, the Berwald metric `berwaldExampleF` has vanishing $\chi$-curvature,
and its true characteristic polynomial coefficients $g_1, g_2$ equal `trueG1` and `trueG2`. -/
theorem berwaldExampleF_charpolyCoeffs {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy : y ≠ 0) :
    chiCurvatureWith (fun _ ↦ (1 : ℝ)) berwaldExampleF x y = 0 ∧
      charpolyCoeff berwaldExampleF 1 x y = trueG1 x y ∧
      charpolyCoeff berwaldExampleF 2 x y = trueG2 x y := by
  have hχ := isConstantFlagCurvatureOn_berwaldExampleF.chiCurvatureWith_eq_zero
    Metric.isOpen_ball isSmoothFinslerMetricOn_berwaldExampleF contDiffOn_const
    (fun _ _ ↦ zero_lt_one) hx hy
  have hg1 : charpolyCoeff berwaldExampleF 1 x y = trueG1 x y := by
    rw [charpolyCoeff_def, firstIntegralCharpolyCoeff_one, firstIntegralPowerTrace_apply, pow_one,
      scaledMeanBerwaldEndoMatrix_berwaldExampleF]
    exact trace_berwaldExampleEndoMat hx hy
  have hg2 : charpolyCoeff berwaldExampleF 2 x y = trueG2 x y := by
    have hdet := det_add_smul_berwaldExampleEndoMat hx hy 1
    have hch := (charpoly_structure Metric.isOpen_ball
      isSmoothFinslerMetricOn_berwaldExampleF hx hy 1).1
    rw [meanBerwaldTensorMatrix_def, scaledMeanBerwaldEndoMatrix_berwaldExampleF] at hch
    have heq := hch.symm.trans hdet
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, mul_one] at heq
    have h0 : charpolyCoeff berwaldExampleF 0 x y = 1 :=
      firstIntegralCharpolyCoeff_zero _ _ _
    have h3 : charpolyCoeff berwaldExampleF 3 x y = 0 :=
      firstIntegralCharpolyCoeff_self Metric.isOpen_ball
        isSmoothFinslerMetricOn_berwaldExampleF hx hy
    rw [h0, hg1, h3] at heq
    linarith
  exact ⟨hχ, hg1, hg2⟩

/-- Unconditional non-degenerate non-Riemannian joint-hypothesis witness for Corollary 4.1:
`berwaldExampleF` has constant flag curvature $0$ on $B^3$ with non-zero
first integrals $g_1(0, e_0) = 8$, $g_2(0, e_0) = 16$ that Poisson commute identically. -/
theorem corollary_const_nondegenerate_witness :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsSmoothFinslerMetricOn berwaldExampleF (Metric.ball 0 1) ∧
      IsConstantFlagCurvatureOn berwaldExampleF (Metric.ball 0 1) 0 ∧
      charpolyCoeff berwaldExampleF 1 witnessX0 witnessY0 = 8 ∧
      charpolyCoeff berwaldExampleF 2 witnessX0 witnessY0 = 16 ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ y ≠ 0,
        geodesicSprayDeriv berwaldExampleF (charpolyCoeff berwaldExampleF 1) x y = 0 ∧
        geodesicSprayDeriv berwaldExampleF (charpolyCoeff berwaldExampleF 2) x y = 0 ∧
        finslerPoissonBracket (fundamentalMatrix (berwaldExampleF x) y)⁻¹
          (nonlinearConn berwaldExampleF x y) trueG1 trueG2 x y = 0) := by
  have hx0 : witnessX0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [witnessX0_def]
  have hy0 : witnessY0 ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [witnessY0_def] at this
  have h0 := berwaldExampleF_charpolyCoeffs hx0 hy0
  have ht1 : trueG1 witnessX0 witnessY0 = 8 := by
    rw [← trace_berwaldExampleEndoMat hx0 hy0]
    exact paperExampleG1_witness0_ne_trace.2.1
  have ht2 : trueG2 witnessX0 witnessY0 = 16 := paperExampleG2_witness0_ne_trueG2.2.1
  refine ⟨Metric.isOpen_ball, isSmoothFinslerMetricOn_berwaldExampleF,
    isConstantFlagCurvatureOn_berwaldExampleF, h0.2.1.trans ht1, h0.2.2.trans ht2,
    fun x hx y hy ↦ ?_⟩
  have h1 := corollary_const_sprayDeriv Metric.isOpen_ball isSmoothFinslerMetricOn_berwaldExampleF
    isConstantFlagCurvatureOn_berwaldExampleF hx hy 1
  have h2 := corollary_const_sprayDeriv Metric.isOpen_ball isSmoothFinslerMetricOn_berwaldExampleF
    isConstantFlagCurvatureOn_berwaldExampleF hx hy 2
  exact ⟨h1.2.2, h2.2.2, finslerPoissonBracket_trueG1_trueG2_berwald hy⟩

end Section4_3Integration

end Papers.arxiv_2204_05678
