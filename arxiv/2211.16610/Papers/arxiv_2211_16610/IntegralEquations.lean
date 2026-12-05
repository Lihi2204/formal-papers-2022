module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Saha, Chanwook Park,
   Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, "Deep Learning
   Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal
   Approximation for STEM Education to Frontier Research", arXiv:2211.16610 (v1),
   https://arxiv.org/abs/2211.16610. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Solving Integral Equations via Green's Functions, Self-Consistent Clustering, and Graph Kernels

Formalization of Section 3.2 ("Solving Integral Equations") of Sourav Saha, Chanwook Park,
Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, *Deep Learning Discrete Calculus (DLDC)*
(`arXiv:2211.16610v1`, `DLDC_paper_new.tex`, lines 579–666).

## Main declarations
All declarations live in `Papers.arxiv_2211_16610`:
- **Fredholm & Screened Poisson Green Operators**: `fredholmFirstKind`, `fredholmFirstKind_add`,
  `fredholmFirstKind_smul`, `abs_fredholmFirstKind_le`, `greenConvOp`, `screenedPoissonGreen`,
  `screenedPoissonConv`, `screenedPoissonGreen_dirac_identity`, `screenedPoissonConv_pde_inversion`.
- **Lippmann–Schwinger Homogenization & SCA**: `lippmannSchwingerRHS`, `IsClusterPartition`,
  `clusterIndicator`, `clusterPiecewise`, `clusterVolFrac`, `sum_clusterVolFrac`,
  `scaInteractionTensor`, `scaInteractionTensor_eq_setIntegral`, `scaPaperEq18RHS`,
  `scaClusteredRHS`, `scaClusteredRHS_eq_of_lippmannSchwinger`, `erratum_eq18_counterexample`.
- **Graph Kernel Network Layers & SCA Bridge**: `gknContLayer`,
  `gknContLayer_eq_lippmannSchwingerRHS`, `gknContLayer_linear_eq_fredholmFirstKind`,
  `gknContLayer_eq_greenConvOp`, `gknNbrhd`, `gknDiscLayer`, `scaGknKernel`,
  `gknDiscLayer_eq_scaClusteredRHS_of_forall_dist_le`.
- **1D Heterogeneous Elastic Bar ($C(x) = 1 / (1 + x^2)$ on $[0, 10]$)**: `rveBarStiffness`,
  `rveBarEffectiveModulus`, `rveBarExactStrain`, `rveBarExactStrain_average`,
  `rveBarExactStrain_lippmannSchwinger`, `rveBarUniformCluster`, `rveBarMeanCompliance`,
  `rveBarSCAEffectiveModulus`, `rveBarSCAStrain`, `rveBarSCAStrain_unique_iff`,
  `abs_rveBarSCAEffectiveModulus_sub_le`, `abs_rveBarSCAStrain_sub_rveBarExactStrain_le`,
  `abs_clusterPiecewise_rveBarSCAStrain_sub_le`.

## Source correspondence
- `arXiv:2211.16610v1` (`DLDC_paper_new.tex`, Section 3.2, lines 579–666):
  - : `fredholmFirstKind`, `fredholmFirstKind_add`, `abs_fredholmFirstKind_le`.
  - Line 589, , : `greenConvOp`, `screenedPoissonGreen`,
    `screenedPoissonConv`, `screenedPoissonGreen_dirac_identity`,
    `screenedPoissonConv_pde_inversion`.
  - , , : `lippmannSchwingerRHS`,
    `IsClusterPartition`, `clusterVolFrac`, `scaInteractionTensor`, `scaPaperEq18RHS`,
    `scaClusteredRHS`, `scaClusteredRHS_eq_of_lippmannSchwinger`, `erratum_eq18_counterexample`.
  - ,  (omitting stray $dy$ inside the finite sum of ):
    `gknContLayer`, `gknContLayer_eq_lippmannSchwingerRHS`,
    `gknContLayer_linear_eq_fredholmFirstKind`, `gknContLayer_eq_greenConvOp`, `gknNbrhd`,
    `gknDiscLayer`, `scaGknKernel`, `gknDiscLayer_eq_scaClusteredRHS_of_forall_dist_le`.
  - 1D bar $C(x) = 1 / (1 + x^2)$ on $[0, 10]$ (line 657, Figures ,
    ): `rveBarStiffness`, `rveBarEffectiveModulus`, `rveBarExactStrain`,
    `rveBarUniformCluster`, `rveBarMeanCompliance`, `rveBarSCAStrain_unique_iff`,
    `abs_rveBarSCAEffectiveModulus_sub_le`, `abs_clusterPiecewise_rveBarSCAStrain_sub_le`.

## Formalization notes
- **Statement discrepancy in  (`DLDC_paper_new.tex`, line 626,
  `arXiv:2211.16610v1`)**: Inside the cluster sum over $J = 1, \dots, k$, the stress increment is
  printed with superscript $I$ ($\Delta\sigma^I - C^0 : \Delta\epsilon^J$) rather than $J$
  ($\Delta\sigma^J - C^0 : \Delta\epsilon^J$). Because $y$ is integrated against $\chi^J(y)$ over
  cluster $J$, cluster averaging of  requires $\Delta\sigma^J$. Theorem
  `erratum_eq18_counterexample` constructs a two-cluster partition of $[0, 1]$ with strictly
  positive stiffness, strain, and stresses satisfying  identically on $[0, 1]$ and
  `scaClusteredRHS` ($1 = 1$), whereas `scaPaperEq18RHS` gives $0 \ne 1$ at $I = 0$ and $2 \ne 1$
  at $I = 1$. Theorem `scaClusteredRHS_eq_of_lippmannSchwinger` proves the repaired identity.
-/

public section
namespace Papers.arxiv_2211_16610
open MeasureTheory Set Filter Function
open scoped Topology

/-! ### 1. Fredholm First-Kind Operators and Screened Poisson Green's Function -/
section FredholmAndGreen
/-- Fredholm first-kind integral operator $(\mathcal{T}_K u)(x) = \int_a^b K(x, y) u(y)\,dy$. -/
noncomputable def fredholmFirstKind (a b : ℝ) (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in a..b, K x y * u y
lemma fredholmFirstKind_def (a b : ℝ) (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fredholmFirstKind a b K u x = ∫ y in a..b, K x y * u y := by rfl
@[simp, grind =] lemma fredholmFirstKind_zero (a b : ℝ) (K : ℝ → ℝ → ℝ) (x : ℝ) :
    fredholmFirstKind a b K 0 x = 0 := by simp [fredholmFirstKind]
/-- Additivity of `fredholmFirstKind` in $u$ under interval integrability. -/
theorem fredholmFirstKind_add {a b : ℝ} {K : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu : IntervalIntegrable (fun y ↦ K x y * u y) volume a b)
    (hv : IntervalIntegrable (fun y ↦ K x y * v y) volume a b) :
    fredholmFirstKind a b K (u + v) x =
      fredholmFirstKind a b K u x + fredholmFirstKind a b K v x := by
  simp only [fredholmFirstKind, Pi.add_apply, mul_add]; exact intervalIntegral.integral_add hu hv
/-- Scalar homogeneity of `fredholmFirstKind` in $u$. -/
@[simp, grind =] theorem fredholmFirstKind_smul (a b : ℝ) (K : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ)
    (x : ℝ) : fredholmFirstKind a b K (c • u) x = c * fredholmFirstKind a b K u x := by
  simp only [fredholmFirstKind, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y ↦ K x y * (c * u y)) = fun y ↦ c * (K x y * u y) by ext y; ring,
    intervalIntegral.integral_const_mul]
/-- Supremum norm bound $|\mathrm{fredholmFirstKind}\; a\; b\; K\; u\; x| \le (b - a) M_K M_u$. -/
theorem abs_fredholmFirstKind_le {a b M_K M_u x : ℝ} {K : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hMK : ∀ y ∈ Icc a b, |K x y| ≤ M_K) (hMu : ∀ y ∈ Icc a b, |u y| ≤ M_u) :
    |fredholmFirstKind a b K u x| ≤ (b - a) * M_K * M_u := by
  have hMK0 : 0 ≤ M_K := (abs_nonneg (K x a)).trans (hMK a ⟨le_rfl, hab⟩)
  have hbound : ∀ y ∈ uIoc a b, ‖K x y * u y‖ ≤ M_K * M_u := fun y hy ↦ by
    have hyIcc : y ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hy)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMK y hyIcc) (hMu y hyIcc) (abs_nonneg _) hMK0
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  rw [fredholmFirstKind]; linarith
/-- Whole-line translation-invariant Green convolution $\int_{\mathbb{R}} G(x - y) f(y)\,dy$. -/
noncomputable def greenConvOp (G f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, G (x - y) * f y
lemma greenConvOp_def (G f : ℝ → ℝ) (x : ℝ) : greenConvOp G f x = ∫ y : ℝ, G (x - y) * f y := by rfl
@[simp, grind =] lemma greenConvOp_zero_right (G : ℝ → ℝ) (x : ℝ) :
    greenConvOp G 0 x = 0 := by simp [greenConvOp]
/-- Screened Poisson Green kernel $\mathcal{G}_\kappa(z) = \frac{1}{2\kappa} e^{-\kappa |z|}$. -/
noncomputable def screenedPoissonGreen (κ z : ℝ) : ℝ := (1 / (2 * κ)) * Real.exp (-κ * |z|)
lemma screenedPoissonGreen_def (κ z : ℝ) :
    screenedPoissonGreen κ z = (1 / (2 * κ)) * Real.exp (-κ * |z|) := by rfl
@[simp, grind =] lemma screenedPoissonGreen_zero (κ : ℝ) :
    screenedPoissonGreen κ 0 = 1 / (2 * κ) := by simp [screenedPoissonGreen]
/-- Continuity of `screenedPoissonGreen κ` on $\mathbb{R}$. -/
theorem continuous_screenedPoissonGreen (κ : ℝ) : Continuous (screenedPoissonGreen κ) := by
  unfold screenedPoissonGreen; fun_prop
/-- Whole-line Green convolution with `screenedPoissonGreen κ`. -/
noncomputable def screenedPoissonConv (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  greenConvOp (screenedPoissonGreen κ) f x
lemma screenedPoissonConv_def (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    screenedPoissonConv κ f x = greenConvOp (screenedPoissonGreen κ) f x := by rfl
@[simp, grind =] lemma screenedPoissonConv_zero (κ x : ℝ) :
    screenedPoissonConv κ 0 x = 0 := by simp [screenedPoissonConv]
private lemma exists_radius_tsupport_subset {g : ℝ → ℝ} (hg : HasCompactSupport g) (x : ℝ) :
    ∃ R : ℝ, 0 < R ∧ x ∈ Ioo (-R) R ∧ ∀ y : ℝ, R ≤ |y| → y ∉ tsupport g := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hg.isCompact.isBounded
  refine ⟨max 0 r + |x| + 2, by positivity, ?_, fun y hy hmem ↦ ?_⟩
  · have hlt : |x| < max 0 r + |x| + 2 := by linarith [le_max_left 0 r]
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩
  · have hyr : |y| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hmem
    linarith [le_max_right 0 r, abs_nonneg x]
private lemma integral_eq_intervalIntegral_of_abs_ge_zero {F : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ y : ℝ, R ≤ |y| → F y = 0) : (∫ y : ℝ, F y) = ∫ y in (-R)..R, F y := by
  have hcompl : ∀ y : ℝ, y ∉ Ioc (-R) R → F y = 0 := fun y hy ↦ by
    apply hF; rw [mem_Ioc, not_and_or, not_lt, not_le] at hy; rcases hy with hy | hy
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    intervalIntegral.integral_of_le (by linarith)]
private lemma hasDerivAt_const_mul_exp_affine (c a b y : ℝ) :
    HasDerivAt (fun t ↦ c * Real.exp (a * t + b)) (c * a * Real.exp (a * y + b)) y := by
  have hlin : HasDerivAt (fun t ↦ a * t + b) (a * 1 + 0) y :=
    ((hasDerivAt_id' y).const_mul a).add (hasDerivAt_const y b)
  exact (hlin.exp.const_mul c).congr_deriv (by ring)
private lemma ibp_twice_exp_affine {a b c p q : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    let g : ℝ → ℝ := fun y ↦ c * Real.exp (a * y + b)
    let g' : ℝ → ℝ := fun y ↦ (c * a) * Real.exp (a * y + b)
    (∫ y in p..q, g y * (-deriv (deriv φ) y + a ^ 2 * φ y)) =
      -(g q * deriv φ q - g p * deriv φ p) + (g' q * φ q - g' p * φ p) := by
  intro g g'
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ' : ContDiff ℝ ((0 : ℕ) + 1) (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφ'_d : Differentiable ℝ (deriv φ) := hφ'.differentiable (by norm_num)
  have hφ''_c : Continuous (deriv (deriv φ)) := (contDiff_succ_iff_deriv.mp hφ').2.2.continuous
  have hg_c : Continuous g := by unfold g; fun_prop
  have hg'_c : Continuous g' := by unfold g'; fun_prop
  have hibp1 : (∫ y in p..q, g y * deriv (deriv φ) y) =
      g q * deriv φ q - g p * deriv φ p - ∫ y in p..q, g' y * deriv φ y :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hasDerivAt_const_mul_exp_affine c a b y) (fun y _ ↦ (hφ'_d y).hasDerivAt)
      (hg'_c.intervalIntegrable p q) (hφ''_c.intervalIntegrable p q)
  have hibp2 : (∫ y in p..q, g' y * deriv φ y) =
      g' q * φ q - g' p * φ p - ∫ y in p..q, (a ^ 2 * g y) * φ y :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hasDerivAt_const_mul_exp_affine (c * a) a b y).congr_deriv (by simp [g]; ring))
      (fun y _ ↦ (hφ_d y).hasDerivAt) ((continuous_const.mul hg_c).intervalIntegrable p q)
      (hφ'.continuous.intervalIntegrable p q)
  rw [show (fun y ↦ g y * (-deriv (deriv φ) y + a ^ 2 * φ y)) =
      fun y ↦ -(g y * deriv (deriv φ) y) + (a ^ 2 * g y) * φ y by ext y; ring,
    intervalIntegral.integral_add (f := fun y ↦ -(g y * deriv (deriv φ) y))
      (g := fun y ↦ (a ^ 2 * g y) * φ y) ((hg_c.mul hφ''_c).neg.intervalIntegrable p q)
      (((continuous_const.mul hg_c).mul hφ.continuous).intervalIntegrable p q),
    intervalIntegral.integral_neg, hibp1, hibp2]; ring

/-- **Distributional Dirac-delta Green's identity** for $\mathcal{L}_\kappa = -\frac{d^2}{dy^2} +
\kappa^2$ ($\kappa > 0$) on $C^2$ compactly supported test functions $\varphi$. -/
theorem screenedPoissonGreen_dirac_identity {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) (x : ℝ) :
    (∫ y : ℝ, screenedPoissonGreen κ (x - y) * (-deriv (deriv φ) y + κ ^ 2 * φ y)) = φ x := by
  obtain ⟨R, hRpos, hxIoo, htsupp⟩ := exists_radius_tsupport_subset hsupp x
  have hφ' : ContDiff ℝ ((0 : ℕ) + 1) (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφ''_c : Continuous (deriv (deriv φ)) := (contDiff_succ_iff_deriv.mp hφ').2.2.continuous
  have hφ_van : ∀ y : ℝ, R ≤ |y| → φ y = 0 ∧ deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := fun y hy ↦ by
    have hev0 : φ =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem
      ((isClosed_tsupport φ).isOpen_compl.mem_nhds (htsupp y hy))
      (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
    have hev1 : deriv φ =ᶠ[𝓝 y] 0 := hev0.deriv.trans (by simp)
    have hev2 : deriv (deriv φ) =ᶠ[𝓝 y] 0 := hev1.deriv.trans (by simp)
    exact ⟨hev0.eq_of_nhds, hev1.eq_of_nhds, hev2.eq_of_nhds⟩
  set F : ℝ → ℝ := fun y ↦ screenedPoissonGreen κ (x - y) * (-deriv (deriv φ) y + κ ^ 2 * φ y)
  have hF_c : Continuous F := ((continuous_screenedPoissonGreen κ).comp
    (continuous_const.sub continuous_id)).mul (hφ''_c.neg.add (continuous_const.mul hφ.continuous))
  rw [integral_eq_intervalIntegral_of_abs_ge_zero hRpos.le (fun y hy ↦ by
      obtain ⟨h0, _, h2⟩ := hφ_van y hy; simp [h0, h2]),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hF_c.intervalIntegrable (-R) x) (hF_c.intervalIntegrable x R)]
  have hL : (∫ y in (-R)..x, F y) = ∫ y in (-R)..x,
      ((1 / (2 * κ)) * Real.exp (κ * y + -κ * x)) * (-deriv (deriv φ) y + κ ^ 2 * φ y) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      have hxy : 0 ≤ x - y := sub_nonneg.mpr (uIcc_of_le hxIoo.1.le ▸ hy).2
      simp only [F, screenedPoissonGreen, abs_of_nonneg hxy,
        show Real.exp (-κ * (x - y)) = Real.exp (κ * y + -κ * x) by congr 1; ring]
  have hR : (∫ y in x..R, F y) = ∫ y in x..R,
      ((1 / (2 * κ)) * Real.exp (-κ * y + κ * x)) * (-deriv (deriv φ) y + (-κ) ^ 2 * φ y) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      have hxy : x - y ≤ 0 := sub_nonpos.mpr (uIcc_of_le hxIoo.2.le ▸ hy).1
      simp only [F, screenedPoissonGreen, abs_of_nonpos hxy, neg_sq,
        show Real.exp (-κ * -(x - y)) = Real.exp (-κ * y + κ * x) by congr 1; ring]
  obtain ⟨hφ_nR, hφ'_nR, _⟩ := hφ_van (-R) (by rw [abs_neg, abs_of_pos hRpos])
  obtain ⟨hφ_pR, hφ'_pR, _⟩ := hφ_van R (by rw [abs_of_pos hRpos])
  rw [hL, hR, ibp_twice_exp_affine (b := -κ * x) hφ, ibp_twice_exp_affine (b := κ * x) hφ,
    hφ_nR, hφ'_nR, hφ_pR, hφ'_pR]; dsimp only
  rw [show Real.exp (κ * x + -κ * x) = 1 by simp, show Real.exp (-κ * x + κ * x) = 1 by simp]
  have hκ_ne : κ ≠ 0 := hκ.ne'; field_simp [hκ_ne]; ring

/-- **Classical whole-line PDE inversion** ($\kappa > 0$): for continuous compactly supported $f$,
$u = \mathrm{screenedPoissonConv}\; \kappa\; f$ satisfies $-u''(x) + \kappa^2 u(x) = f(x)$ on
$\mathbb{R}$. -/
theorem screenedPoissonConv_pde_inversion {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (x : ℝ) :
    -deriv (deriv (screenedPoissonConv κ f)) x + κ ^ 2 * screenedPoissonConv κ f x = f x := by
  obtain ⟨R₀, hR₀pos, _, htsupp⟩ := exists_radius_tsupport_subset hsupp 0
  set R : ℝ := R₀ + |x| + 2
  have hRpos : 0 < R := by positivity
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hf_van : ∀ y : ℝ, R ≤ |y| → f y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (htsupp y (by linarith [abs_nonneg x]))
  set hPos : ℝ → ℝ := fun y ↦ Real.exp (κ * y) * f y
  set hNeg : ℝ → ℝ := fun y ↦ Real.exp (-κ * y) * f y
  have hhPos : Continuous hPos := by unfold hPos; fun_prop
  have hhNeg : Continuous hNeg := by unfold hNeg; fun_prop
  set Iminus : ℝ → ℝ := fun z ↦ ∫ y in (-R)..z, hPos y
  set Iplus : ℝ → ℝ := fun z ↦ ∫ y in z..R, hNeg y
  set w : ℝ → ℝ := fun z ↦ (1 / (2 * κ)) * Real.exp (-κ * z + 0) * Iminus z +
    (1 / (2 * κ)) * Real.exp (κ * z + 0) * Iplus z
  set w' : ℝ → ℝ := fun z ↦ -(1 / 2) * Real.exp (-κ * z + 0) * Iminus z +
    (1 / 2) * Real.exp (κ * z + 0) * Iplus z
  have hw_eq : ∀ z ∈ Ioo (-R) R, screenedPoissonConv κ f z = w z := fun z hz ↦ by
    have hint_c : Continuous (fun y ↦ screenedPoissonGreen κ (z - y) * f y) :=
      ((continuous_screenedPoissonGreen κ).comp (continuous_const.sub continuous_id)).mul hf
    rw [show screenedPoissonConv κ f z = ∫ y in (-R)..R, screenedPoissonGreen κ (z - y) * f y from
        integral_eq_intervalIntegral_of_abs_ge_zero hRpos.le (fun y hy ↦ by simp [hf_van y hy]),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_c.intervalIntegrable (-R) z) (hint_c.intervalIntegrable z R)]
    congr 1 <;> rw [← intervalIntegral.integral_const_mul] <;>
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
    · have hzy : 0 ≤ z - y := sub_nonneg.mpr (uIcc_of_le hz.1.le ▸ hy).2
      simp only [screenedPoissonGreen, abs_of_nonneg hzy, hPos, add_zero]
      rw [show Real.exp (-κ * (z - y)) = Real.exp (-κ * z) * Real.exp (κ * y) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    · have hzy : z - y ≤ 0 := sub_nonpos.mpr (uIcc_of_le hz.2.le ▸ hy).1
      simp only [screenedPoissonGreen, abs_of_nonpos hzy, hNeg, add_zero]
      rw [show Real.exp (-κ * -(z - y)) = Real.exp (κ * z) * Real.exp (-κ * y) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hIm_d : ∀ z : ℝ, HasDerivAt Iminus (hPos z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (hhPos.intervalIntegrable (-R) z)
      hhPos.stronglyMeasurable.stronglyMeasurableAtFilter hhPos.continuousAt
  have hIp_d : ∀ z : ℝ, HasDerivAt Iplus (-hNeg z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_left (hhNeg.intervalIntegrable z R)
      hhNeg.stronglyMeasurable.stronglyMeasurableAtFilter hhNeg.continuousAt
  have hexp_pair : ∀ c₁ c₂ z : ℝ,
      HasDerivAt (fun t ↦ c₁ * Real.exp (-κ * t + 0) * Iminus t +
          c₂ * Real.exp (κ * t + 0) * Iplus t)
        (-(c₁ * κ) * Real.exp (-κ * z + 0) * Iminus z +
          (c₂ * κ) * Real.exp (κ * z + 0) * Iplus z + (c₁ - c₂) * f z) z := fun c₁ c₂ z ↦ by
    refine (((hasDerivAt_const_mul_exp_affine c₁ (-κ) 0 z).mul (hIm_d z)).add
      ((hasDerivAt_const_mul_exp_affine c₂ κ 0 z).mul (hIp_d z))).congr_deriv ?_
    have he1 : Real.exp (-κ * z + 0) * (Real.exp (κ * z) * f z) = f z := by
      rw [add_zero, ← mul_assoc, ← Real.exp_add]; simp
    have he2 : Real.exp (κ * z + 0) * -(Real.exp (-κ * z) * f z) = -f z := by
      rw [add_zero, mul_neg, ← mul_assoc, ← Real.exp_add]; simp
    dsimp only [hPos, hNeg]; linear_combination c₁ * he1 + c₂ * he2
  have hw_d : ∀ z : ℝ, HasDerivAt w (w' z) z := fun z ↦
    (hexp_pair (1 / (2 * κ)) (1 / (2 * κ)) z).congr_deriv (by dsimp only [w']; field_simp; ring)
  have hw'_d : HasDerivAt w' (κ ^ 2 * w x - f x) x :=
    (hexp_pair (-(1 / 2)) (1 / 2) x).congr_deriv (by dsimp only [w]; field_simp [hκ_ne]; ring)
  have hx_mem : x ∈ Ioo (-R) R :=
    ⟨(abs_lt.mp (by linarith : |x| < R)).1, (abs_lt.mp (by linarith : |x| < R)).2⟩
  have hev_u : screenedPoissonConv κ f =ᶠ[𝓝 x] w :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_mem) hw_eq
  have hev_u' : deriv (screenedPoissonConv κ f) =ᶠ[𝓝 x] w' :=
    hev_u.deriv.trans (Filter.Eventually.of_forall fun z ↦ (hw_d z).deriv)
  rw [hev_u'.deriv_eq, hw'_d.deriv, hw_eq x hx_mem]; ring
end FredholmAndGreen

/-! ### 2. Lippmann–Schwinger Homogenization, SCA Cluster Reduction, and Erratum 2 -/
section LippmannSchwingerSCA
variable {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {Ω : Set X} {k : ℕ} {cluster : Fin k → Set X}
/-- Continuous Lippmann–Schwinger homogenization right-hand side on an RVE $\Omega \subseteq X$. -/
noncomputable def lippmannSchwingerRHS (μ : Measure X) (Ω : Set X)
    (G : X → X → (E →L[ℝ] E)) (C₀ : X → (E →L[ℝ] E)) (ε₀ σ ε : X → E) (x : X) : E :=
  ε₀ x - ∫ y in Ω, G x y (σ y - C₀ y (ε y)) ∂μ
lemma lippmannSchwingerRHS_def (μ : Measure X) (Ω : Set X) (G : X → X → (E →L[ℝ] E))
    (C₀ : X → (E →L[ℝ] E)) (ε₀ σ ε : X → E) (x : X) : lippmannSchwingerRHS μ Ω G C₀ ε₀ σ ε x =
      ε₀ x - ∫ y in Ω, G x y (σ y - C₀ y (ε y)) ∂μ := by rfl
@[simp, grind =] lemma lippmannSchwingerRHS_zero_kernel (μ : Measure X) (Ω : Set X)
    (C₀ : X → (E →L[ℝ] E)) (ε₀ σ ε : X → E) (x : X) :
    lippmannSchwingerRHS μ Ω 0 C₀ ε₀ σ ε x = ε₀ x := by simp [lippmannSchwingerRHS]
/-- Measurable $k$-cluster partition of a finite-positive-measure RVE $\Omega$. -/
def IsClusterPartition (μ : Measure X) (Ω : Set X) (k : ℕ) (cluster : Fin k → Set X) : Prop :=
  MeasurableSet Ω ∧ μ Ω ≠ ⊤ ∧ 0 < μ.real Ω ∧ (∀ I, MeasurableSet (cluster I)) ∧
    (∀ I, cluster I ⊆ Ω) ∧ Pairwise (Disjoint on cluster) ∧ (⋃ I, cluster I) = Ω ∧
    (∀ I, 0 < μ.real (cluster I))
lemma isClusterPartition_def (μ : Measure X) (Ω : Set X) (k : ℕ) (cluster : Fin k → Set X) :
    IsClusterPartition μ Ω k cluster =
      (MeasurableSet Ω ∧ μ Ω ≠ ⊤ ∧ 0 < μ.real Ω ∧ (∀ I, MeasurableSet (cluster I)) ∧
        (∀ I, cluster I ⊆ Ω) ∧ Pairwise (Disjoint on cluster) ∧ (⋃ I, cluster I) = Ω ∧
        (∀ I, 0 < μ.real (cluster I))) := by rfl
/-- Unfolded equivalence characterizing `IsClusterPartition`. -/
theorem isClusterPartition_iff (μ : Measure X) (Ω : Set X) (k : ℕ)
    (cluster : Fin k → Set X) : IsClusterPartition μ Ω k cluster ↔
      MeasurableSet Ω ∧ μ Ω ≠ ⊤ ∧ 0 < μ.real Ω ∧ (∀ I, MeasurableSet (cluster I)) ∧
        (∀ I, cluster I ⊆ Ω) ∧ Pairwise (Disjoint on cluster) ∧ (⋃ I, cluster I) = Ω ∧
        (∀ I, 0 < μ.real (cluster I)) := Iff.rfl
private lemma IsClusterPartition.eq_of_mem (h : IsClusterPartition μ Ω k cluster) {I J : Fin k}
    {x : X} (hxI : x ∈ cluster I) (hxJ : x ∈ cluster J) : I = J := by
  by_contra hne; exact Set.disjoint_left.mp (h.2.2.2.2.2.1 hne) hxI hxJ
/-- Characteristic indicator function $\chi^I : Y \to \mathbb{R}$ of cluster $I$. -/
noncomputable def clusterIndicator {Y : Type*} {k : ℕ} (cluster : Fin k → Set Y) (I : Fin k)
    (x : Y) : ℝ := (cluster I).indicator (fun _ ↦ (1 : ℝ)) x
lemma clusterIndicator_def {Y : Type*} {k : ℕ} (cluster : Fin k → Set Y) (I : Fin k) (x : Y) :
    clusterIndicator cluster I x = (cluster I).indicator (fun _ ↦ (1 : ℝ)) x := by rfl
@[simp, grind =] lemma clusterIndicator_of_mem {Y : Type*} {k : ℕ} {cluster : Fin k → Set Y}
    {I : Fin k} {x : Y} (hx : x ∈ cluster I) :
    clusterIndicator cluster I x = 1 := Set.indicator_of_mem hx _
@[simp, grind =] lemma clusterIndicator_of_notMem {Y : Type*} {k : ℕ} {cluster : Fin k → Set Y}
    {I : Fin k} {x : Y} (hx : x ∉ cluster I) :
    clusterIndicator cluster I x = 0 := Set.indicator_of_notMem hx _
/-- Piecewise-constant cluster expansion $\sum_{J = 1}^k \chi^J(x) \cdot v_J$. -/
noncomputable def clusterPiecewise {Y F : Type*} [AddCommMonoid F] [Module ℝ F] {k : ℕ}
    (cluster : Fin k → Set Y) (v : Fin k → F) (x : Y) : F :=
  ∑ J : Fin k, clusterIndicator cluster J x • v J
lemma clusterPiecewise_def {Y F : Type*} [AddCommMonoid F] [Module ℝ F] {k : ℕ}
    (cluster : Fin k → Set Y) (v : Fin k → F) (x : Y) :
    clusterPiecewise cluster v x = ∑ J : Fin k, clusterIndicator cluster J x • v J := by rfl
@[simp, grind =] lemma clusterPiecewise_zero {Y F : Type*} [AddCommMonoid F] [Module ℝ F] {k : ℕ}
    (cluster : Fin k → Set Y) (x : Y) :
    clusterPiecewise cluster (0 : Fin k → F) x = 0 := by simp [clusterPiecewise]
/-- On `cluster I` of a cluster partition, `clusterPiecewise cluster v` evaluates to `v I`. -/
theorem clusterPiecewise_of_mem {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (h : IsClusterPartition μ Ω k cluster) (v : Fin k → F) {I : Fin k} {x : X}
    (hx : x ∈ cluster I) : clusterPiecewise cluster v x = v I := by
  rw [clusterPiecewise, Finset.sum_eq_single I]
  · simp [hx]
  · intro J _ hJI; simp [show x ∉ cluster J from fun hxJ ↦ hJI (h.eq_of_mem hxJ hx)]
  · exact fun hI ↦ absurd (Finset.mem_univ I) hI
/-- Volume fraction $c^I = \mu.\mathrm{real}(\Omega_I) / \mu.\mathrm{real}(\Omega)$. -/
noncomputable def clusterVolFrac (μ : Measure X) (Ω : Set X) {k : ℕ} (cluster : Fin k → Set X)
    (I : Fin k) : ℝ := μ.real (cluster I) / μ.real Ω
lemma clusterVolFrac_def (μ : Measure X) (Ω : Set X) {k : ℕ} (cluster : Fin k → Set X)
    (I : Fin k) : clusterVolFrac μ Ω cluster I = μ.real (cluster I) / μ.real Ω := by rfl
@[simp, grind =] lemma clusterVolFrac_empty_omega (μ : Measure X) {k : ℕ}
    (cluster : Fin k → Set X) (I : Fin k) :
    clusterVolFrac μ ∅ cluster I = 0 := by simp [clusterVolFrac]
/-- Strict positivity of every cluster volume fraction $c^I$ under `IsClusterPartition`. -/
theorem clusterVolFrac_pos (h : IsClusterPartition μ Ω k cluster) (I : Fin k) :
    0 < clusterVolFrac μ Ω cluster I := div_pos (h.2.2.2.2.2.2.2 I) h.2.2.1
/-- Integral identity $c^I = \frac{1}{|\Omega|} \int_\Omega \chi^I(x) \, d\mu(x)$. -/
theorem clusterVolFrac_eq_integral_clusterIndicator (h : IsClusterPartition μ Ω k cluster)
    (I : Fin k) :
    clusterVolFrac μ Ω cluster I = (1 / μ.real Ω) * ∫ x in Ω, clusterIndicator cluster I x ∂μ := by
  change μ.real (cluster I) / μ.real Ω =
    (1 / μ.real Ω) * ∫ x in Ω, (cluster I).indicator (fun _ ↦ (1 : ℝ)) x ∂μ
  rw [setIntegral_indicator (h.2.2.2.1 I), Set.inter_eq_self_of_subset_right (h.2.2.2.2.1 I),
    setIntegral_const, smul_eq_mul, mul_one, one_div_mul_eq_div]
/-- The cluster volume fractions of a measurable cluster partition sum to $1$. -/
theorem sum_clusterVolFrac (h : IsClusterPartition μ Ω k cluster) :
    ∑ I : Fin k, clusterVolFrac μ Ω cluster I = 1 := by
  have hsum_ind : ∀ x ∈ Ω, ∑ I : Fin k, clusterIndicator cluster I x = 1 := fun x hx ↦ by
    obtain ⟨I, hxI⟩ := mem_iUnion.mp (h.2.2.2.2.2.2.1.symm ▸ hx)
    simpa [clusterPiecewise] using clusterPiecewise_of_mem h (fun _ ↦ (1 : ℝ)) hxI
  have hint : ∀ I : Fin k, IntegrableOn (clusterIndicator cluster I) Ω μ := fun I ↦
    (integrableOn_const h.2.1).indicator (h.2.2.2.1 I)
  have h1 : (∫ x in Ω, ∑ I : Fin k, clusterIndicator cluster I x ∂μ) = μ.real Ω := by
    rw [setIntegral_congr_fun h.1 hsum_ind, setIntegral_const, smul_eq_mul, mul_one]
  have h2 : (∫ x in Ω, ∑ I : Fin k, clusterIndicator cluster I x ∂μ) =
      ∑ I : Fin k, μ.real (cluster I) := by
    rw [integral_finsetSum _ (fun I _ ↦ hint I)]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    change (∫ x in Ω, (cluster I).indicator (fun _ ↦ (1 : ℝ)) x ∂μ) = μ.real (cluster I)
    rw [setIntegral_indicator (h.2.2.2.1 I), Set.inter_eq_self_of_subset_right (h.2.2.2.2.1 I),
      setIntegral_const, smul_eq_mul, mul_one]
  simp only [clusterVolFrac, ← Finset.sum_div, h2.symm.trans h1, div_self h.2.2.1.ne']
/-- SCA interaction tensor $D^{IJ} = \frac{1}{c^I |\Omega|} \int_\Omega \int_\Omega
\chi^I(x) \chi^J(y) G(x, y) \, d\mu(y) \, d\mu(x)$. -/
noncomputable def scaInteractionTensor (μ : Measure X) (Ω : Set X) {k : ℕ}
    (cluster : Fin k → Set X) (G : X → X → (E →L[ℝ] E)) (I J : Fin k) : E →L[ℝ] E :=
  (1 / (clusterVolFrac μ Ω cluster I * μ.real Ω)) •
    ∫ x in Ω, ∫ y in Ω, (clusterIndicator cluster I x * clusterIndicator cluster J y) • G x y ∂μ ∂μ
lemma scaInteractionTensor_def (μ : Measure X) (Ω : Set X) {k : ℕ} (cluster : Fin k → Set X)
    (G : X → X → (E →L[ℝ] E)) (I J : Fin k) : scaInteractionTensor μ Ω cluster G I J =
      (1 / (clusterVolFrac μ Ω cluster I * μ.real Ω)) • ∫ x in Ω, ∫ y in Ω,
        (clusterIndicator cluster I x * clusterIndicator cluster J y) • G x y ∂μ ∂μ := by rfl
@[simp, grind =] lemma scaInteractionTensor_zero (μ : Measure X) (Ω : Set X) {k : ℕ}
    (cluster : Fin k → Set X) (I J : Fin k) :
    scaInteractionTensor μ Ω cluster (0 : X → X → (E →L[ℝ] E)) I J = 0 := by
  simp [scaInteractionTensor]
/-- Simplification of `scaInteractionTensor` to the cluster-restricted double integral. -/
theorem scaInteractionTensor_eq_setIntegral (h : IsClusterPartition μ Ω k cluster)
    (G : X → X → (E →L[ℝ] E)) (I J : Fin k) : scaInteractionTensor μ Ω cluster G I J =
      (1 / μ.real (cluster I)) • ∫ x in cluster I, ∫ y in cluster J, G x y ∂μ ∂μ := by
  rw [scaInteractionTensor, clusterVolFrac, div_mul_cancel₀ _ h.2.2.1.ne']; congr 1
  have hinner : (fun x ↦ ∫ y in Ω,
        (clusterIndicator cluster I x * clusterIndicator cluster J y) • G x y ∂μ) =
      (cluster I).indicator (fun x ↦ ∫ y in cluster J, G x y ∂μ) := by
    ext x; by_cases hxI : x ∈ cluster I
    · rw [Set.indicator_of_mem hxI, clusterIndicator_of_mem hxI]
      have hind : (fun y ↦ (1 * clusterIndicator cluster J y) • G x y) =
          (cluster J).indicator (fun y ↦ G x y) := by
        ext y; by_cases hy : y ∈ cluster J <;> simp [hy]
      rw [hind, setIntegral_indicator (h.2.2.2.1 J),
        Set.inter_eq_self_of_subset_right (h.2.2.2.2.1 J)]
    · simp [hxI]
  rw [hinner, setIntegral_indicator (h.2.2.2.1 I),
    Set.inter_eq_self_of_subset_right (h.2.2.2.2.1 I)]
/-- Discrete SCA right-hand side evaluating $\Delta\sigma_I$ on cluster $I$ inside the $J$-sum. -/
def scaPaperEq18RHS {k : ℕ} (D : Fin k → Fin k → (E →L[ℝ] E)) (C₀ : E →L[ℝ] E) (Δε₀ : E)
    (Δσ Δε : Fin k → E) (I : Fin k) : E := Δε₀ - ∑ J : Fin k, D I J (Δσ I - C₀ (Δε J))
lemma scaPaperEq18RHS_def {k : ℕ} (D : Fin k → Fin k → (E →L[ℝ] E)) (C₀ : E →L[ℝ] E) (Δε₀ : E)
    (Δσ Δε : Fin k → E) (I : Fin k) :
    scaPaperEq18RHS D C₀ Δε₀ Δσ Δε I = Δε₀ - ∑ J : Fin k, D I J (Δσ I - C₀ (Δε J)) := by rfl
@[simp, grind =] lemma scaPaperEq18RHS_zero_interaction {k : ℕ} (C₀ : E →L[ℝ] E) (Δε₀ : E)
    (Δσ Δε : Fin k → E) (I : Fin k) :
    scaPaperEq18RHS (0 : Fin k → Fin k → (E →L[ℝ] E)) C₀ Δε₀ Δσ Δε I = Δε₀ := by
  simp [scaPaperEq18RHS]
/-- Cluster-consistent SCA Lippmann–Schwinger right-hand side (evaluating $\Delta\sigma_J$). -/
def scaClusteredRHS {k : ℕ} (D : Fin k → Fin k → (E →L[ℝ] E)) (C₀ : E →L[ℝ] E) (Δε₀ : E)
    (Δσ Δε : Fin k → E) (I : Fin k) : E := Δε₀ - ∑ J : Fin k, D I J (Δσ J - C₀ (Δε J))
lemma scaClusteredRHS_def {k : ℕ} (D : Fin k → Fin k → (E →L[ℝ] E)) (C₀ : E →L[ℝ] E) (Δε₀ : E)
    (Δσ Δε : Fin k → E) (I : Fin k) :
    scaClusteredRHS D C₀ Δε₀ Δσ Δε I = Δε₀ - ∑ J : Fin k, D I J (Δσ J - C₀ (Δε J)) := by rfl
@[simp, grind =] lemma scaClusteredRHS_zero_interaction {k : ℕ} (C₀ : E →L[ℝ] E) (Δε₀ : E)
    (Δσ Δε : Fin k → E) (I : Fin k) :
    scaClusteredRHS (0 : Fin k → Fin k → (E →L[ℝ] E)) C₀ Δε₀ Δσ Δε I = Δε₀ := by
  simp [scaClusteredRHS]
/-- **Exact cluster-averaging derivation of the repaired SCA equation** on cluster $I$. -/
theorem scaClusteredRHS_eq_of_lippmannSchwinger [CompleteSpace E]
    (h : IsClusterPartition μ Ω k cluster) {G : X → X → (E →L[ℝ] E)} {C₀ : E →L[ℝ] E} {Δε₀ : E}
    {ΔσCluster ΔεCluster : Fin k → E}
    (hG_inner : ∀ x ∈ Ω, ∀ J : Fin k, IntegrableOn (fun y ↦ G x y) (cluster J) μ)
    (hG_outer : ∀ I J : Fin k, IntegrableOn (fun x ↦ ∫ y in cluster J, G x y ∂μ) (cluster I) μ)
    (hLS : ∀ x ∈ Ω, clusterPiecewise cluster ΔεCluster x =
      lippmannSchwingerRHS μ Ω G (fun _ ↦ C₀) (fun _ ↦ Δε₀)
        (clusterPiecewise cluster ΔσCluster) (clusterPiecewise cluster ΔεCluster) x)
    (I : Fin k) : ΔεCluster I =
      scaClusteredRHS (scaInteractionTensor μ Ω cluster G) C₀ Δε₀ ΔσCluster ΔεCluster I := by
  set τC : Fin k → E := fun J ↦ ΔσCluster J - C₀ (ΔεCluster J)
  set τF : X → E := fun y ↦
    clusterPiecewise cluster ΔσCluster y - C₀ (clusterPiecewise cluster ΔεCluster y)
  have hpoint : ∀ x ∈ cluster I,
      ΔεCluster I = Δε₀ - ∑ J : Fin k, (∫ y in cluster J, G x y ∂μ) (τC J) := fun x hxI ↦ by
    have hxΩ : x ∈ Ω := h.2.2.2.2.1 I hxI; have h_eq := hLS x hxΩ
    rw [clusterPiecewise_of_mem h ΔεCluster hxI, lippmannSchwingerRHS] at h_eq
    have hτ_on : ∀ J : Fin k, ∀ y ∈ cluster J, G x y (τF y) = G x y (τC J) := fun J y hyJ ↦ by
      simp only [τF, τC, clusterPiecewise_of_mem h ΔσCluster hyJ,
        clusterPiecewise_of_mem h ΔεCluster hyJ]
    have hint_J : ∀ J : Fin k, IntegrableOn (fun y ↦ G x y (τF y)) (cluster J) μ := fun J ↦
      IntegrableOn.congr_fun
        ((ContinuousLinearMap.apply ℝ E (τC J)).integrable_comp (hG_inner x hxΩ J))
        (fun y hyJ ↦ (hτ_on J y hyJ).symm) (h.2.2.2.1 J)
    have hdecomp : (∫ y in Ω, G x y (τF y) ∂μ) =
        ∑ J : Fin k, (∫ y in cluster J, G x y ∂μ) (τC J) := by
      rw [← h.2.2.2.2.2.2.1, integral_iUnion_fintype h.2.2.2.1 h.2.2.2.2.2.1 hint_J]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [setIntegral_congr_fun (h.2.2.2.1 J) (hτ_on J),
        ← ContinuousLinearMap.integral_apply (hG_inner x hxΩ J) (τC J)]
    change ΔεCluster I = Δε₀ - ∫ y in Ω, G x y (τF y) ∂μ at h_eq; rwa [hdecomp] at h_eq
  have hμI_pos : 0 < μ.real (cluster I) := h.2.2.2.2.2.2.2 I
  have hμI_ne : μ (cluster I) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (h.2.2.2.2.1 I)) h.2.1.lt_top).ne
  have hsum_int : ∀ J : Fin k,
      IntegrableOn (fun x ↦ (∫ y in cluster J, G x y ∂μ) (τC J)) (cluster I) μ := fun J ↦
    (ContinuousLinearMap.apply ℝ E (τC J)).integrable_comp (hG_outer I J)
  have havg_lhs : (1 / μ.real (cluster I)) • (∫ _ in cluster I, ΔεCluster I ∂μ) = ΔεCluster I := by
    rw [setIntegral_const, smul_smul, one_div_mul_cancel hμI_pos.ne', one_smul]
  rw [← havg_lhs, setIntegral_congr_fun (h.2.2.2.1 I) hpoint,
    integral_sub (integrableOn_const hμI_ne) (integrable_finsetSum _ (fun J _ ↦ hsum_int J)),
    setIntegral_const, integral_finsetSum _ (fun J _ ↦ hsum_int J), smul_sub,
    smul_smul, one_div_mul_cancel hμI_pos.ne', one_smul, scaClusteredRHS]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [scaInteractionTensor_eq_setIntegral h G I J, smul_apply,
    ContinuousLinearMap.integral_apply (hG_outer I J) (τC J)]
/-- **Two-cluster counterexample refuting `scaPaperEq18RHS`** on $\Omega = [0, 1]$ with strictly
positive stiffness $C_0 = 2$, macroscopic/cluster strain $1$, and cluster stresses $(3, 1)$. -/
theorem erratum_eq18_counterexample :
    let Ω : Set ℝ := Icc 0 1; let cluster : Fin 2 → Set ℝ := ![Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1]
    let G : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let C₀ : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Δε₀ : ℝ := 1; let ΔεCluster : Fin 2 → ℝ := ![1, 1]; let ΔσCluster : Fin 2 → ℝ := ![3, 1]
    let D := scaInteractionTensor volume Ω cluster G
    IsClusterPartition volume Ω 2 cluster ∧
      (∀ x ∈ Ω, clusterPiecewise cluster ΔεCluster x =
        lippmannSchwingerRHS volume Ω G (fun _ ↦ C₀) (fun _ ↦ Δε₀)
          (clusterPiecewise cluster ΔσCluster) (clusterPiecewise cluster ΔεCluster) x) ∧
      (∀ I : Fin 2, scaClusteredRHS D C₀ Δε₀ ΔσCluster ΔεCluster I = ΔεCluster I) ∧
      scaPaperEq18RHS D C₀ Δε₀ ΔσCluster ΔεCluster 0 = 0 ∧
      scaPaperEq18RHS D C₀ Δε₀ ΔσCluster ΔεCluster 0 ≠ ΔεCluster 0 ∧
      scaPaperEq18RHS D C₀ Δε₀ ΔσCluster ΔεCluster 1 = 2 ∧
      scaPaperEq18RHS D C₀ Δε₀ ΔσCluster ΔεCluster 1 ≠ ΔεCluster 1 := by
  intro Ω cluster G C₀ Δε₀ ΔεCluster ΔσCluster D
  have hvol0 : volume.real (cluster 0) = 1 / 2 := by simp [cluster]
  have hvol1 : volume.real (cluster 1) = 1 / 2 := by norm_num [cluster, Real.volume_real_Icc_of_le]
  have hpart : IsClusterPartition volume Ω 2 cluster := by
    refine ⟨measurableSet_Icc, by simp [Ω, Real.volume_Icc], by simp [Ω], ?_, ?_, ?_, ?_, ?_⟩
    · intro I; fin_cases I; exacts [measurableSet_Ico, measurableSet_Icc]
    · intro I x hx; fin_cases I; exacts [⟨hx.1, hx.2.le.trans (by norm_num)⟩,
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩]
    · intro I J hIJ; fin_cases I <;> fin_cases J
      · exact absurd rfl hIJ
      · exact Set.disjoint_left.mpr fun _ hx0 hx1 ↦ not_lt.mpr hx1.1 hx0.2
      · exact Set.disjoint_left.mpr fun _ hx1 hx0 ↦ not_lt.mpr hx1.1 hx0.2
      · exact absurd rfl hIJ
    · ext x; simp only [mem_iUnion, Fin.exists_fin_two, cluster, Ω, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_Ico, mem_Icc]
      exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith,
        fun ⟨h1, h2⟩ ↦ if hy : x < 1 / 2 then Or.inl ⟨h1, hy⟩ else Or.inr ⟨not_lt.mp hy, h2⟩⟩
    · intro I; fin_cases I <;> dsimp <;> linarith
  have hLS : ∀ x ∈ Ω, clusterPiecewise cluster ΔεCluster x =
      lippmannSchwingerRHS volume Ω G (fun _ ↦ C₀) (fun _ ↦ Δε₀)
        (clusterPiecewise cluster ΔσCluster) (clusterPiecewise cluster ΔεCluster) x := by
    intro x hxΩ; obtain ⟨I, hxI⟩ := mem_iUnion.mp (hpart.2.2.2.2.2.2.1.symm ▸ hxΩ)
    rw [clusterPiecewise_of_mem hpart ΔεCluster hxI, show ΔεCluster I = 1 by fin_cases I <;> rfl,
      lippmannSchwingerRHS]
    set τ : ℝ → ℝ := fun y ↦
      clusterPiecewise cluster ΔσCluster y - C₀ (clusterPiecewise cluster ΔεCluster y)
    have hτ0 : ∀ y ∈ cluster 0, τ y = 1 := fun y hy ↦ by
      norm_num [τ, C₀, clusterPiecewise_of_mem hpart ΔσCluster hy,
        clusterPiecewise_of_mem hpart ΔεCluster hy, ΔσCluster, ΔεCluster]
    have hτ1 : ∀ y ∈ cluster 1, τ y = -1 := fun y hy ↦ by
      norm_num [τ, C₀, clusterPiecewise_of_mem hpart ΔσCluster hy,
        clusterPiecewise_of_mem hpart ΔεCluster hy, ΔσCluster, ΔεCluster]
    have hint0 : IntegrableOn τ (cluster 0) volume :=
      (integrableOn_const (by simp [cluster, Real.volume_Ico])).congr_fun
        (fun y hy ↦ (hτ0 y hy).symm) (hpart.2.2.2.1 0)
    have hint1 : IntegrableOn τ (cluster 1) volume :=
      (integrableOn_const (by simp [cluster, Real.volume_Icc])).congr_fun
        (fun y hy ↦ (hτ1 y hy).symm) (hpart.2.2.2.1 1)
    change (1 : ℝ) = Δε₀ - ∫ y in Ω, τ y
    rw [← hpart.2.2.2.2.2.2.1, integral_iUnion_fintype hpart.2.2.2.1 hpart.2.2.2.2.2.1
      (fun I ↦ by fin_cases I; exacts [hint0, hint1]), Fin.sum_univ_two,
      setIntegral_congr_fun (hpart.2.2.2.1 0) hτ0, setIntegral_congr_fun (hpart.2.2.2.1 1) hτ1,
      setIntegral_const, setIntegral_const, hvol0, hvol1]; norm_num [Δε₀]
  have hμ_ne : ∀ I : Fin 2, volume (cluster I) ≠ ⊤ := fun I ↦
    (lt_of_le_of_lt (measure_mono (hpart.2.2.2.2.1 I)) hpart.2.1.lt_top).ne
  have hG_inner : ∀ x ∈ Ω, ∀ J : Fin 2, IntegrableOn (fun y ↦ G x y) (cluster J) volume :=
    fun _ _ J ↦ integrableOn_const (hμ_ne J)
  have hG_outer : ∀ I J : Fin 2,
      IntegrableOn (fun x ↦ ∫ y in cluster J, G x y ∂volume) (cluster I) volume :=
    fun I J ↦ integrableOn_const (C := ∫ _ in cluster J, ContinuousLinearMap.id ℝ ℝ) (hμ_ne I)
  have hCl : ∀ I : Fin 2, scaClusteredRHS D C₀ Δε₀ ΔσCluster ΔεCluster I = ΔεCluster I := fun I ↦
    (scaClusteredRHS_eq_of_lippmannSchwinger hpart hG_inner hG_outer hLS I).symm
  have hD : ∀ I J : Fin 2, D I J = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := fun I J ↦ by
    dsimp only [D]; rw [scaInteractionTensor_eq_setIntegral hpart G I J]
    have hvolI : volume.real (cluster I) = 1 / 2 := by fin_cases I <;> assumption
    have hvolJ : volume.real (cluster J) = 1 / 2 := by fin_cases J <;> assumption
    simp only [G, setIntegral_const, hvolI, hvolJ, smul_smul]; norm_num
  have hP0 : scaPaperEq18RHS D C₀ Δε₀ ΔσCluster ΔεCluster 0 = 0 := by
    rw [scaPaperEq18RHS, Fin.sum_univ_two, hD 0 0, hD 0 1]; norm_num [C₀, Δε₀, ΔσCluster, ΔεCluster]
  have hP1 : scaPaperEq18RHS D C₀ Δε₀ ΔσCluster ΔεCluster 1 = 2 := by
    rw [scaPaperEq18RHS, Fin.sum_univ_two, hD 1 0, hD 1 1]; norm_num [C₀, Δε₀, ΔσCluster, ΔεCluster]
  refine ⟨hpart, hLS, hCl, hP0, ?_, hP1, ?_⟩ <;> [rw [hP0]; rw [hP1]] <;> norm_num [ΔεCluster]
end LippmannSchwingerSCA

/-! ### 3. Graph Kernel Network Layers and Global-Radius Bridge to SCA -/
section GraphKernelNetwork
variable {Y A V : Type*} [PseudoMetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
/-- Continuous Graph Kernel Network (GKN) iterative layer update on $\Omega$. -/
noncomputable def gknContLayer {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω : Set X)
    (act : V → V) (W : V →L[ℝ] V) (K : X → X → A → A → (V →L[ℝ] V)) (a : X → A) (v : X → V)
    (x : X) : V := act (W (v x) + ∫ y in Ω, K x y (a x) (a y) (v y) ∂μ)
lemma gknContLayer_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω : Set X)
    (act : V → V) (W : V →L[ℝ] V) (K : X → X → A → A → (V →L[ℝ] V)) (a : X → A) (v : X → V)
    (x : X) :
    gknContLayer μ Ω act W K a v x = act (W (v x) + ∫ y in Ω, K x y (a x) (a y) (v y) ∂μ) := by rfl
@[simp, grind =] lemma gknContLayer_zero_feature {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ω : Set X) (act : V → V) (W : V →L[ℝ] V) (K : X → X → A → A → (V →L[ℝ] V)) (a : X → A)
    (x : X) : gknContLayer μ Ω act W K a 0 x = act 0 := by simp [gknContLayer]
/-- **Continuous GKN-to-Lippmann–Schwinger bridge**: with linear activation `id`, zero self-weight
`W = 0`, and negated Green kernel `-G(x, y)` acting on polarization stress
`v(y) = σ(y) - C₀(y) (ε(y))`, `ε₀ x + gknContLayer` reproduces `lippmannSchwingerRHS`. -/
theorem gknContLayer_eq_lippmannSchwingerRHS {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Ω : Set X) (G : X → X → (V →L[ℝ] V)) (C₀ : X → (V →L[ℝ] V))
    (a : X → A) (ε₀ σ ε : X → V) (x : X) :
    ε₀ x + gknContLayer μ Ω id 0 (fun x y _ _ ↦ -(G x y)) a
      (fun y ↦ σ y - C₀ y (ε y)) x = lippmannSchwingerRHS μ Ω G C₀ ε₀ σ ε x := by
  simp only [gknContLayer, lippmannSchwingerRHS, id_eq, zero_apply, zero_add,
    neg_apply, integral_neg, sub_eq_add_neg]
/-- **Continuous GKN-to-Fredholm bridge**: on `Ioc a b` ($a \le b$), `gknContLayer` with linear
activation `id`, zero self-weight `W = 0`, and scalar kernel `K x y • id` reproduces
`fredholmFirstKind a b K u x`. -/
theorem gknContLayer_linear_eq_fredholmFirstKind {a b : ℝ} (hab : a ≤ b)
    (K : ℝ → ℝ → ℝ) (feat : ℝ → A) (u : ℝ → ℝ) (x : ℝ) :
    gknContLayer volume (Ioc a b) id 0
      (fun x y _ _ ↦ K x y • ContinuousLinearMap.id ℝ ℝ) feat u x =
      fredholmFirstKind a b K u x := by
  simp only [gknContLayer, fredholmFirstKind, id_eq, zero_apply, zero_add,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  exact (intervalIntegral.integral_of_le hab).symm
/-- **Continuous GKN-to-Green convolution bridge**: on `Set.univ` over $\mathbb{R}$, `gknContLayer`
with linear activation `id`, zero self-weight `W = 0`, and translation kernel `G (x - y) • id`
reproduces `greenConvOp G f x`. -/
theorem gknContLayer_eq_greenConvOp (G : ℝ → ℝ) (feat : ℝ → A) (f : ℝ → ℝ) (x : ℝ) :
    gknContLayer volume Set.univ id 0
      (fun x y _ _ ↦ G (x - y) • ContinuousLinearMap.id ℝ ℝ) feat f x =
      greenConvOp G f x := by
  simp only [gknContLayer, greenConvOp, id_eq, zero_apply, zero_add,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, setIntegral_univ]
/-- Closed metric $r$-ball neighborhood of node $i$ in a pseudo-metric space. -/
noncomputable def gknNbrhd (nodes : Fin k → Y) (r : ℝ) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ dist (nodes i) (nodes j) ≤ r
lemma gknNbrhd_def (nodes : Fin k → Y) (r : ℝ) (i : Fin k) :
    gknNbrhd nodes r i = Finset.univ.filter fun j ↦ dist (nodes i) (nodes j) ≤ r := by rfl
@[simp, grind =] lemma mem_gknNbrhd {nodes : Fin k → Y} {r : ℝ} {i j : Fin k} :
    j ∈ gknNbrhd nodes r i ↔ dist (nodes i) (nodes j) ≤ r := by simp [gknNbrhd]
/-- Every node belongs to its own closed $r$-ball neighborhood whenever $0 \le r$. -/
theorem self_mem_gknNbrhd (nodes : Fin k → Y) {r : ℝ} (hr : 0 ≤ r) (i : Fin k) :
    i ∈ gknNbrhd nodes r i := by simp [hr]
/-- For $0 \le r$, `gknNbrhd nodes r i` has strictly positive cardinality. -/
theorem card_gknNbrhd_pos (nodes : Fin k → Y) {r : ℝ} (hr : 0 ≤ r) (i : Fin k) :
    0 < (gknNbrhd nodes r i).card := Finset.card_pos.mpr ⟨i, self_mem_gknNbrhd nodes hr i⟩
/-- In the global-radius regime, `gknNbrhd nodes r i` equals `Finset.univ`. -/
theorem gknNbrhd_eq_univ_of_forall_dist_le {nodes : Fin k → Y} {r : ℝ} {i : Fin k}
    (h : ∀ j : Fin k, dist (nodes i) (nodes j) ≤ r) :
    gknNbrhd nodes r i = Finset.univ := by ext j; simp [h j]
/-- In the global-radius regime, `gknNbrhd nodes r i` has cardinality $k$. -/
theorem card_gknNbrhd_eq_of_forall_dist_le {nodes : Fin k → Y} {r : ℝ} {i : Fin k}
    (h : ∀ j : Fin k, dist (nodes i) (nodes j) ≤ r) : (gknNbrhd nodes r i).card = k := by
  rw [gknNbrhd_eq_univ_of_forall_dist_le h, Finset.card_fin]
/-- Discretized Graph Kernel Network (GKN) layer update over $r$-ball node neighborhoods. -/
noncomputable def gknDiscLayer (nodes : Fin k → Y) (r : ℝ) (act : V → V) (W : V →L[ℝ] V)
    (K : Fin k → Fin k → A → A → (V →L[ℝ] V)) (a : Fin k → A) (v : Fin k → V) (i : Fin k) : V :=
  act (W (v i) + ((1 : ℝ) / ((gknNbrhd nodes r i).card : ℝ)) •
    ∑ j ∈ gknNbrhd nodes r i, K i j (a i) (a j) (v j))
lemma gknDiscLayer_def (nodes : Fin k → Y) (r : ℝ) (act : V → V) (W : V →L[ℝ] V)
    (K : Fin k → Fin k → A → A → (V →L[ℝ] V)) (a : Fin k → A) (v : Fin k → V) (i : Fin k) :
    gknDiscLayer nodes r act W K a v i =
      act (W (v i) + ((1 : ℝ) / ((gknNbrhd nodes r i).card : ℝ)) •
        ∑ j ∈ gknNbrhd nodes r i, K i j (a i) (a j) (v j)) := by rfl
@[simp, grind =] lemma gknDiscLayer_zero_feature (nodes : Fin k → Y) (r : ℝ) (act : V → V)
    (W : V →L[ℝ] V) (K : Fin k → Fin k → A → A → (V →L[ℝ] V)) (a : Fin k → A) (i : Fin k) :
    gknDiscLayer nodes r act W K a 0 i = act 0 := by simp [gknDiscLayer]
/-- Mechanistic GKN edge kernel $\mathcal{K}_{IJ}(a_I, a_J) = -k \, D^{IJ} \circ (a_J - C_0)$. -/
def scaGknKernel (k : ℕ) (D : Fin k → Fin k → (V →L[ℝ] V)) (C₀ : V →L[ℝ] V) :
    Fin k → Fin k → (V →L[ℝ] V) → (V →L[ℝ] V) → (V →L[ℝ] V) :=
  fun I J _ aJ ↦ -((k : ℝ) • (D I J).comp (aJ - C₀))
lemma scaGknKernel_def (k : ℕ) (D : Fin k → Fin k → (V →L[ℝ] V)) (C₀ : V →L[ℝ] V) :
    scaGknKernel k D C₀ = fun I J _ aJ ↦ -((k : ℝ) • (D I J).comp (aJ - C₀)) := by rfl
@[simp, grind =] lemma scaGknKernel_apply (k : ℕ) (D : Fin k → Fin k → (V →L[ℝ] V)) (C₀ : V →L[ℝ] V)
    (I J : Fin k) (aI aJ : V →L[ℝ] V) (v : V) :
    scaGknKernel k D C₀ I J aI aJ v = -(k : ℝ) • D I J (aJ v - C₀ v) := by simp [scaGknKernel]
/-- **Global-radius GKN-to-SCA bridge**: when $0 < k$ and all pairwise node distances are $\le r$,
`gknDiscLayer` + background shift $\Delta\epsilon_0$ reproduces `scaClusteredRHS` identically. -/
theorem gknDiscLayer_eq_scaClusteredRHS_of_forall_dist_le (hk : 0 < k) {nodes : Fin k → Y} {r : ℝ}
    (hdist : ∀ i j : Fin k, dist (nodes i) (nodes j) ≤ r)
    (D : Fin k → Fin k → (V →L[ℝ] V)) (C₀ : V →L[ℝ] V) (C : Fin k → (V →L[ℝ] V))
    (Δε₀ : V) (Δε : Fin k → V) (I : Fin k) :
    Δε₀ + gknDiscLayer nodes r id 0 (scaGknKernel k D C₀) C Δε I =
      scaClusteredRHS D C₀ Δε₀ (fun J ↦ C J (Δε J)) Δε I := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [gknDiscLayer, gknNbrhd_eq_univ_of_forall_dist_le (hdist I), Finset.card_fin]
  simp only [id_eq, zero_apply, zero_add, scaGknKernel_apply, scaClusteredRHS]
  have hsum : ((1 : ℝ) / (k : ℝ)) • (∑ j : Fin k, -(k : ℝ) • D I j (C j (Δε j) - C₀ (Δε j))) =
      -∑ j : Fin k, D I j (C j (Δε j) - C₀ (Δε j)) := by
    simp_rw [neg_smul]; rw [Finset.sum_neg_distrib, smul_neg, ← Finset.smul_sum, smul_smul,
      one_div_mul_cancel hk_ne, one_smul]
  rw [hsum, sub_eq_add_neg]
end GraphKernelNetwork

/-! ### 4. 1D Heterogeneous Elastic Bar Benchmark ($C(x) = 1 / (1 + x^2)$ on $[0, 10]$) -/
section HeterogeneousBarBenchmark
/-- Local elastic stiffness $C(x) = \frac{1}{1 + x^2}$ of the 1D heterogeneous bar on $[0, 10]$. -/
noncomputable def rveBarStiffness (x : ℝ) : ℝ := 1 / (1 + x ^ 2)
lemma rveBarStiffness_def (x : ℝ) : rveBarStiffness x = 1 / (1 + x ^ 2) := by rfl
@[simp, grind =] lemma rveBarStiffness_zero : rveBarStiffness 0 = 1 := by norm_num [rveBarStiffness]
/-- Strict positivity of `rveBarStiffness x` for all $x \in \mathbb{R}$. -/
theorem rveBarStiffness_pos (x : ℝ) : 0 < rveBarStiffness x := by rw [rveBarStiffness]; positivity
/-- Exact homogenized effective modulus $\bar{C} = \frac{3}{103}$ of the 1D bar on $[0, 10]$. -/
noncomputable def rveBarEffectiveModulus : ℝ := 3 / 103
lemma rveBarEffectiveModulus_def : rveBarEffectiveModulus = 3 / 103 := by rfl
@[simp, grind =] lemma rveBarEffectiveModulus_inv :
    rveBarEffectiveModulus⁻¹ = 103 / 3 := by norm_num [rveBarEffectiveModulus]
/-- Exact local strain field $\epsilon(x) = \frac{3(1 + x^2)}{103} \bar{\epsilon}$ on $[0, 10]$. -/
noncomputable def rveBarExactStrain (εBar x : ℝ) : ℝ := (3 * (1 + x ^ 2) / 103) * εBar
lemma rveBarExactStrain_def (εBar x : ℝ) :
    rveBarExactStrain εBar x = (3 * (1 + x ^ 2) / 103) * εBar := by rfl
@[simp, grind =] lemma rveBarExactStrain_zero_left (x : ℝ) :
    rveBarExactStrain 0 x = 0 := by simp [rveBarExactStrain]
/-- Uniform axial stress identity $C(x) \epsilon(x) = \bar{C} \bar{\epsilon}$ across the bar. -/
@[simp, grind =] theorem rveBarStiffness_mul_rveBarExactStrain (εBar x : ℝ) :
    rveBarStiffness x * rveBarExactStrain εBar x = rveBarEffectiveModulus * εBar := by
  rw [rveBarStiffness, rveBarExactStrain, rveBarEffectiveModulus]
  have hpos : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
/-- Static 1D equilibrium $\frac{d}{dx}(C(x) \epsilon(x)) = 0$ at every $x \in \mathbb{R}$. -/
theorem deriv_rveBarExactStress_eq_zero (εBar x : ℝ) :
    deriv (fun y ↦ rveBarStiffness y * rveBarExactStrain εBar y) x = 0 := by
  simp only [rveBarStiffness_mul_rveBarExactStrain, deriv_const]
/-- Average strain condition $\frac{1}{10} \int_0^{10} \epsilon(x)\,dx = \bar{\epsilon}$. -/
theorem rveBarExactStrain_average (εBar : ℝ) :
    (1 / 10 : ℝ) * (∫ x in (0 : ℝ)..10, rveBarExactStrain εBar x) = εBar := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 10,
      HasDerivAt (fun t ↦ ((3 * t + t ^ 3) / 103) * εBar) (rveBarExactStrain εBar x) x := by
    intro x _
    have ht3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
      convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul (hasDerivAt_id' x)) using 1
        <;> [ext t; skip] <;> dsimp <;> ring
    have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t + t ^ 3) (3 + 3 * x ^ 2) x :=
      (((hasDerivAt_id' x).const_mul 3).congr_deriv (by ring)).add ht3
    exact ((hlin.div_const 103).mul_const εBar).congr_deriv (by rw [rveBarExactStrain]; ring)
  have hcont : Continuous (rveBarExactStrain εBar) := by unfold rveBarExactStrain; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 10)]; ring
/-- **Exact 1D Lippmann–Schwinger homogenization identity** on $[0, 10]$ for every $C_0 > 0$. -/
theorem rveBarExactStrain_lippmannSchwinger {C₀ : ℝ} (hC₀ : 0 < C₀) (εBar x : ℝ) :
    let τ : ℝ → ℝ := fun y ↦ (rveBarStiffness y - C₀) * rveBarExactStrain εBar y
    rveBarExactStrain εBar x =
      εBar - (1 / C₀) * (τ x - (1 / 10 : ℝ) * ∫ y in (0 : ℝ)..10, τ y) := by
  intro τ
  have hτ_eq : ∀ y : ℝ, τ y = rveBarEffectiveModulus * εBar - C₀ * rveBarExactStrain εBar y :=
    fun y ↦ by simp only [τ, sub_mul, rveBarStiffness_mul_rveBarExactStrain]
  have hε_cont : Continuous (rveBarExactStrain εBar) := by unfold rveBarExactStrain; fun_prop
  have havg10 : (∫ y in (0 : ℝ)..10, rveBarExactStrain εBar y) = 10 * εBar := by
    linarith [rveBarExactStrain_average εBar]
  have hint : (∫ y in (0 : ℝ)..10, τ y) = 10 * rveBarEffectiveModulus * εBar - 10 * C₀ * εBar := by
    simp_rw [hτ_eq]; rw [intervalIntegral.integral_sub (f := fun _ ↦ rveBarEffectiveModulus * εBar)
      (g := fun y ↦ C₀ * rveBarExactStrain εBar y) intervalIntegrable_const
      ((continuous_const.mul hε_cont).intervalIntegrable 0 10),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, havg10, smul_eq_mul]
    ring
  have hC₀_ne : C₀ ≠ 0 := hC₀.ne'; rw [hτ_eq x, hint]; field_simp [hC₀_ne]; ring
/-- Uniform $k$-cluster subinterval partition of $[0, 10]$. -/
noncomputable def rveBarUniformCluster (k : ℕ) (I : Fin k) : Set ℝ :=
  if (I : ℕ) + 1 = k then Icc (10 * (I : ℝ) / (k : ℝ)) 10
  else Ico (10 * (I : ℝ) / (k : ℝ)) (10 * ((I : ℝ) + 1) / (k : ℝ))
lemma rveBarUniformCluster_def (k : ℕ) (I : Fin k) : rveBarUniformCluster k I =
    if (I : ℕ) + 1 = k then Icc (10 * (I : ℝ) / (k : ℝ)) 10
    else Ico (10 * (I : ℝ) / (k : ℝ)) (10 * ((I : ℝ) + 1) / (k : ℝ)) := by rfl
@[simp, grind =] lemma rveBarUniformCluster_one (I : Fin 1) :
    rveBarUniformCluster 1 I = Icc 0 10 := by fin_cases I; simp [rveBarUniformCluster]
private lemma mem_Icc_of_mem_rveBarUniformCluster {k : ℕ} (hk : 0 < k) {I : Fin k} {x : ℝ}
    (hx : x ∈ rveBarUniformCluster k I) :
    x ∈ Icc (10 * (I : ℝ) / (k : ℝ)) (10 * ((I : ℝ) + 1) / (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [rveBarUniformCluster] at hx; split_ifs at hx with hlast
  · have hk_eq : ((I : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hlast
    rwa [hk_eq, mul_div_cancel_right₀ 10 hkR.ne']
  · exact ⟨hx.1, hx.2.le⟩
/-- For every $k > 0$ (covering $k = 2 \dots 128$, $k = 33$, and $k = 300$),
`rveBarUniformCluster k` forms a measurable positive-measure cluster partition of $[0, 10]$. -/
theorem isClusterPartition_rveBarUniformCluster {k : ℕ} (hk : 0 < k) :
    IsClusterPartition volume (Icc (0 : ℝ) 10) k (rveBarUniformCluster k) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsub : ∀ I : Fin k, rveBarUniformCluster k I ⊆ Icc 0 10 := fun I x hx ↦ by
    have hxIcc := mem_Icc_of_mem_rveBarUniformCluster hk hx
    have hIk : (I : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt I.isLt
    exact ⟨le_trans (by positivity) hxIcc.1, hxIcc.2.trans ((div_le_iff₀ hkR).mpr (by linarith))⟩
  refine ⟨measurableSet_Icc, by simp [Real.volume_Icc],
    by norm_num [Real.volume_real_Icc_of_le], ?_, hsub, ?_, ?_, ?_⟩
  · intro I; rw [rveBarUniformCluster]; split_ifs; exacts [measurableSet_Icc, measurableSet_Ico]
  · intro I J hIJ; wlog hlt : (I : ℕ) < (J : ℕ) generalizing I J
    · exact (this hIJ.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hIJ.symm))).symm
    refine Set.disjoint_left.mpr fun x hxI hxJ ↦ ?_
    have hInot : ¬((I : ℕ) + 1 = k) := by omega
    simp only [rveBarUniformCluster, hInot, ↓reduceIte] at hxI
    have hxJIcc := mem_Icc_of_mem_rveBarUniformCluster hk hxJ
    have hnat : (I : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxI.2, hxJIcc.1, div_le_div_of_nonneg_right
      (show 10 * ((I : ℝ) + 1) ≤ 10 * (J : ℝ) by linarith) hkR.le]
  · refine Set.Subset.antisymm (iUnion_subset hsub) fun x hx ↦ mem_iUnion.mpr ?_
    rcases eq_or_lt_of_le hx.2 with rfl | hxlt
    · refine ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ?_⟩
      simp only [rveBarUniformCluster, Nat.sub_add_cancel hk, ↓reduceIte, mem_Icc, le_refl,
        and_true]
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      exact (div_le_iff₀ hkR).mpr (by linarith)
    · set n : ℕ := ⌊x * (k : ℝ) / 10⌋₊
      have hxnn : 0 ≤ x * (k : ℝ) / 10 := div_nonneg (mul_nonneg hx.1 hkR.le) (by norm_num)
      have hn_lt : n < k := by
        rw [Nat.floor_lt hxnn, div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)]; nlinarith
      have hlo : 10 * (n : ℝ) / (k : ℝ) ≤ x :=
        (div_le_iff₀ hkR).mpr (by linarith [Nat.floor_le hxnn])
      have hhi : x < 10 * ((n : ℝ) + 1) / (k : ℝ) :=
        (lt_div_iff₀ hkR).mpr (by linarith [Nat.lt_floor_add_one (x * (k : ℝ) / 10)])
      refine ⟨⟨n, hn_lt⟩, ?_⟩; simp only [rveBarUniformCluster]
      split_ifs; exacts [⟨hlo, hxlt.le⟩, ⟨hlo, hhi⟩]
  · intro I; rw [rveBarUniformCluster]; split_ifs with hlast
    · have hk_eq : ((I : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hlast
      rw [Real.volume_real_Icc_of_le ((div_le_iff₀ hkR).mpr (by linarith)),
        show (I : ℝ) = (k : ℝ) - 1 by linarith, show (10 : ℝ) - 10 * ((k : ℝ) - 1) / (k : ℝ) =
          10 / (k : ℝ) by field_simp [hkR.ne']; ring]; positivity
    · rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hkR.le),
        show 10 * ((I : ℝ) + 1) / (k : ℝ) - 10 * (I : ℝ) / (k : ℝ) = 10 / (k : ℝ) by ring]
      positivity
/-- Midpoint centroid $m_I = \frac{10(I + 1/2)}{k}$ of the $I$-th uniform cluster on $[0, 10]$. -/
noncomputable def rveBarMidpoint (k : ℕ) (I : Fin k) : ℝ := 10 * ((I : ℝ) + 1 / 2) / (k : ℝ)
lemma rveBarMidpoint_def (k : ℕ) (I : Fin k) :
    rveBarMidpoint k I = 10 * ((I : ℝ) + 1 / 2) / (k : ℝ) := by rfl
@[simp, grind =] lemma rveBarMidpoint_one (I : Fin 1) :
    rveBarMidpoint 1 I = 5 := by fin_cases I; norm_num [rveBarMidpoint]
private lemma rveBarMidpoint_mem_Icc {k : ℕ} (hk : 0 < k) (I : Fin k) :
    rveBarMidpoint k I ∈ Icc (0 : ℝ) 10 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hIk : (I : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt I.isLt
  exact ⟨by rw [rveBarMidpoint]; positivity, by rw [rveBarMidpoint, div_le_iff₀ hkR]; linarith⟩
/-- 1D Eshelby–Green $k$-cluster interaction operator on $\mathbb{R}$. -/
noncomputable def rveBarInteractionCLM (k : ℕ) (C₀ : ℝ) (I J : Fin k) : ℝ →L[ℝ] ℝ :=
  ((1 / C₀) * ((if I = J then (1 : ℝ) else 0) - 1 / (k : ℝ))) • ContinuousLinearMap.id ℝ ℝ
lemma rveBarInteractionCLM_def (k : ℕ) (C₀ : ℝ) (I J : Fin k) : rveBarInteractionCLM k C₀ I J =
    ((1 / C₀) * ((if I = J then (1 : ℝ) else 0) - 1 / (k : ℝ))) • ContinuousLinearMap.id ℝ ℝ := by
      rfl
@[simp, grind =] lemma rveBarInteractionCLM_apply (k : ℕ) (C₀ : ℝ) (I J : Fin k) (v : ℝ) :
    rveBarInteractionCLM k C₀ I J v =
      (1 / C₀) * ((if I = J then (1 : ℝ) else 0) - 1 / (k : ℝ)) * v := by
  simp [rveBarInteractionCLM]
private lemma sum_shifted_half_sq (k : ℕ) :
    ∑ I : Fin k, ((I : ℝ) + 1 / 2) ^ 2 = (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 12 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add,
      Nat.cast_one]; ring
/-- Mean midpoint compliance $\bar{S}_k = \frac{1}{k} \sum_{J = 0}^{k - 1} (1 + m_J^2)$. -/
noncomputable def rveBarMeanCompliance (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ J : Fin k, (1 + rveBarMidpoint k J ^ 2)
lemma rveBarMeanCompliance_def (k : ℕ) :
    rveBarMeanCompliance k = (1 / (k : ℝ)) * ∑ J : Fin k, (1 + rveBarMidpoint k J ^ 2) := by rfl
@[simp, grind =] lemma rveBarMeanCompliance_zero :
    rveBarMeanCompliance 0 = 0 := by simp [rveBarMeanCompliance]
/-- **Closed-form midpoint compliance identity**: $\bar{S}_k = \frac{103}{3} - \frac{25}{3 k^2}$. -/
theorem rveBarMeanCompliance_closed_form {k : ℕ} (hk : 0 < k) :
    rveBarMeanCompliance k = 103 / 3 - 25 / (3 * (k : ℝ) ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsum : (∑ J : Fin k, (1 + rveBarMidpoint k J ^ 2)) =
      (k : ℝ) + (100 / (k : ℝ) ^ 2) * ∑ J : Fin k, ((J : ℝ) + 1 / 2) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [rveBarMidpoint]; field_simp [hk_ne]; ring
  rw [rveBarMeanCompliance, hsum, sum_shifted_half_sq k]; field_simp [hk_ne]; ring
/-- Strict positivity of `rveBarMeanCompliance k` ($\bar{S}_k \ge 26 > 0$) for $k > 0$. -/
theorem rveBarMeanCompliance_pos {k : ℕ} (hk : 0 < k) : 0 < rveBarMeanCompliance k := by
  rw [rveBarMeanCompliance_closed_form hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiv : 25 / (3 * (k : ℝ) ^ 2) ≤ 25 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith
/-- Effective modulus $\bar{C}_k^{\mathrm{SCA}} = (\bar{S}_k)^{-1}$ of $k$-cluster SCA. -/
noncomputable def rveBarSCAEffectiveModulus (k : ℕ) : ℝ := 1 / rveBarMeanCompliance k
lemma rveBarSCAEffectiveModulus_def (k : ℕ) :
    rveBarSCAEffectiveModulus k = 1 / rveBarMeanCompliance k := by rfl
@[simp, grind =] lemma rveBarSCAEffectiveModulus_zero :
    rveBarSCAEffectiveModulus 0 = 0 := by simp [rveBarSCAEffectiveModulus]
/-- Exact error formula $\bar{C}_k^{\mathrm{SCA}} - \bar{C} = \frac{75}{103 (103 k^2 - 25)}$. -/
theorem rveBarSCAEffectiveModulus_sub_rveBarEffectiveModulus {k : ℕ} (hk : 0 < k) :
    rveBarSCAEffectiveModulus k - rveBarEffectiveModulus =
      75 / (103 * (103 * (k : ℝ) ^ 2 - 25)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 103 * (k : ℝ) ^ 2 - 25 ≠ 0 := by nlinarith
  rw [rveBarSCAEffectiveModulus, rveBarMeanCompliance_closed_form hk, rveBarEffectiveModulus]
  field_simp [hk_ne, hden]; ring
/-- **$O(1 / k^2)$ effective-modulus convergence bound**: $|\bar{C}_k^{\mathrm{SCA}} - \bar{C}| \le
\frac{25}{2678 \, k^2}$ for $k > 0$. -/
theorem abs_rveBarSCAEffectiveModulus_sub_le {k : ℕ} (hk : 0 < k) :
    |rveBarSCAEffectiveModulus k - rveBarEffectiveModulus| ≤ (25 / 2678) / (k : ℝ) ^ 2 := by
  rw [rveBarSCAEffectiveModulus_sub_rveBarEffectiveModulus hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  rw [abs_of_pos (div_pos (by norm_num) (by linarith))]
  exact (div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0 < 103 * (78 * (k : ℝ) ^ 2)) (by linarith)).trans_eq (by ring)
/-- Convergence $\bar{C}_k^{\mathrm{SCA}} \to \bar{C} = 3 / 103$ as $k \to \infty$. -/
theorem tendsto_rveBarSCAEffectiveModulus :
    Tendsto rveBarSCAEffectiveModulus atTop (𝓝 rveBarEffectiveModulus) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((25 / 2678) / ε)
  refine Filter.eventually_atTop.mpr ⟨max 1 N, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos ((le_max_left 1 N).trans hk)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right 1 N).trans hk
  have hk_gt : (25 / 2678) / ε < (k : ℝ) ^ 2 := by nlinarith
  rw [Real.dist_eq]; refine (abs_rveBarSCAEffectiveModulus_sub_le hk_pos).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hk_gt]
/-- Unique $C_0$-independent cluster strain solution $\epsilon_I^{\mathrm{SCA}} =
\frac{1 + m_I^2}{\bar{S}_k} \bar{\epsilon}$ of the $k$-cluster 1D SCA system. -/
noncomputable def rveBarSCAStrain (k : ℕ) (εBar : ℝ) (I : Fin k) : ℝ :=
  ((1 + rveBarMidpoint k I ^ 2) / rveBarMeanCompliance k) * εBar
lemma rveBarSCAStrain_def (k : ℕ) (εBar : ℝ) (I : Fin k) : rveBarSCAStrain k εBar I =
    ((1 + rveBarMidpoint k I ^ 2) / rveBarMeanCompliance k) * εBar := by rfl
@[simp, grind =] lemma rveBarSCAStrain_zero_strain (k : ℕ) (I : Fin k) :
    rveBarSCAStrain k 0 I = 0 := by simp [rveBarSCAStrain]
/-- Discrete macroscopic average $\frac{1}{k} \sum_J \epsilon_J^{\mathrm{SCA}} = \bar{\epsilon}$. -/
theorem rveBarSCAStrain_average {k : ℕ} (hk : 0 < k) (εBar : ℝ) :
    (1 / (k : ℝ)) * (∑ J : Fin k, rveBarSCAStrain k εBar J) = εBar := by
  have hS_ne : rveBarMeanCompliance k ≠ 0 := (rveBarMeanCompliance_pos hk).ne'
  have hpull : (∑ J : Fin k, rveBarSCAStrain k εBar J) =
      (∑ J : Fin k, (1 + rveBarMidpoint k J ^ 2)) * (εBar / rveBarMeanCompliance k) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ ↦ by rw [rveBarSCAStrain]; ring
  rw [hpull, show 1 / (k : ℝ) * ((∑ J : Fin k, (1 + rveBarMidpoint k J ^ 2)) *
      (εBar / rveBarMeanCompliance k)) = rveBarMeanCompliance k * (εBar / rveBarMeanCompliance k)
    by rw [rveBarMeanCompliance]; ring, mul_div_cancel₀ εBar hS_ne]
/-- **Existence, uniqueness, and $C_0$-independence of the $k$-cluster 1D SCA solution**: for
$k > 0$ and $C_0 > 0$, $\epsilon$ satisfies `scaClusteredRHS` with midpoint stiffnesses $C(m_J)$
if and only if $\epsilon = \mathrm{rveBarSCAStrain}\; k\; \bar{\epsilon}$. -/
theorem rveBarSCAStrain_unique_iff {k : ℕ} (hk : 0 < k) {C₀ : ℝ} (hC₀ : 0 < C₀) (εBar : ℝ)
    (ε : Fin k → ℝ) : (∀ I : Fin k, ε I =
      scaClusteredRHS (rveBarInteractionCLM k C₀) (C₀ • ContinuousLinearMap.id ℝ ℝ) εBar
        (fun J ↦ rveBarStiffness (rveBarMidpoint k J) * ε J) ε I) ↔
      ε = rveBarSCAStrain k εBar := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; have hC₀_ne : C₀ ≠ 0 := hC₀.ne'
  have hS_ne : rveBarMeanCompliance k ≠ 0 := (rveBarMeanCompliance_pos hk).ne'
  set C : Fin k → ℝ := fun J ↦ rveBarStiffness (rveBarMidpoint k J)
  have hrhs_simp : ∀ (v : Fin k → ℝ) (I : Fin k),
      scaClusteredRHS (rveBarInteractionCLM k C₀) (C₀ • ContinuousLinearMap.id ℝ ℝ) εBar
        (fun J ↦ C J * v J) v I = v I + (1 / C₀) * ((1 / (k : ℝ)) * (∑ J : Fin k, C J * v J) +
          C₀ * (εBar - (1 / (k : ℝ)) * ∑ J : Fin k, v J) - C I * v I) := fun v I ↦ by
    rw [scaClusteredRHS]
    simp only [rveBarInteractionCLM_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have hterm : ∀ J : Fin k, 1 / C₀ * ((if I = J then (1 : ℝ) else 0) - 1 / (k : ℝ)) *
        (C J * v J - C₀ * v J) = (if I = J then (1 / C₀) * (C J * v J - C₀ * v J) else 0) -
        (1 / (C₀ * (k : ℝ))) * (C J * v J) + (1 / (k : ℝ)) * v J := fun J ↦ by
      split_ifs <;> field_simp [hC₀_ne, hk_ne] <;> ring
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; field_simp [hC₀_ne, hk_ne]; ring
  refine ⟨fun hsol ↦ ?_, ?_⟩
  · set α : ℝ := (1 / (k : ℝ)) * (∑ J : Fin k, C J * ε J) +
      C₀ * (εBar - (1 / (k : ℝ)) * ∑ J : Fin k, ε J)
    have hCI : ∀ I : Fin k, C I * ε I = α := fun I ↦ by
      have hI := hsol I; rw [hrhs_simp ε I] at hI
      rcases mul_eq_zero.mp (show (1 / C₀) * (α - C I * ε I) = 0 by linarith) with h0 | hsub
      · exact absurd h0 (one_div_ne_zero hC₀_ne)
      · linarith
    have havg_stress : (1 / (k : ℝ)) * (∑ J : Fin k, C J * ε J) = α := by
      simp only [hCI, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hk_ne]
    have havg_strain : (1 / (k : ℝ)) * (∑ J : Fin k, ε J) = εBar := by
      rcases mul_eq_zero.mp (show C₀ * (εBar - (1 / (k : ℝ)) * ∑ J : Fin k, ε J) = 0 by
        dsimp only [α] at havg_stress; linarith) with h0 | hsub
      · exact absurd h0 hC₀_ne
      · linarith
    have hε_expr : ∀ J : Fin k, ε J = α * (1 + rveBarMidpoint k J ^ 2) := fun J ↦ by
      have hJ := hCI J; dsimp only [C] at hJ; rw [rveBarStiffness] at hJ
      have hpos : 1 + rveBarMidpoint k J ^ 2 ≠ 0 := by positivity
      field_simp [hpos] at hJ; linarith
    have hsum_ε : (1 / (k : ℝ)) * (∑ J : Fin k, ε J) = α * rveBarMeanCompliance k := by
      simp only [hε_expr, ← Finset.mul_sum, rveBarMeanCompliance]; ring
    have hα_val : α = εBar / rveBarMeanCompliance k :=
      eq_div_of_mul_eq hS_ne (havg_strain ▸ hsum_ε).symm
    ext I; rw [hε_expr I, hα_val, rveBarSCAStrain]; ring
  · rintro rfl I
    have hC_mul : ∀ J : Fin k, C J * rveBarSCAStrain k εBar J =
        rveBarSCAEffectiveModulus k * εBar := fun J ↦ by
      dsimp only [C]; rw [rveBarStiffness, rveBarSCAStrain, rveBarSCAEffectiveModulus]
      have hpos : 1 + rveBarMidpoint k J ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
    rw [hrhs_simp (rveBarSCAStrain k εBar) I, rveBarSCAStrain_average hk εBar]
    simp only [hC_mul, sub_self, mul_zero, add_zero, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]; field_simp [hk_ne]; ring
/-- Superconvergence $O(1 / k^2)$ of the SCA strain at every cluster midpoint $m_I$. -/
theorem abs_rveBarSCAStrain_sub_midpoint_le {k : ℕ} (hk : 0 < k) (εBar : ℝ) (I : Fin k) :
    |rveBarSCAStrain k εBar I - rveBarExactStrain εBar (rveBarMidpoint k I)| ≤
      |εBar| / (k : ℝ) ^ 2 := by
  obtain ⟨hm0, hm10⟩ := rveBarMidpoint_mem_Icc hk I
  have hm_sq : 1 + rveBarMidpoint k I ^ 2 ≤ 101 := by nlinarith
  rw [show rveBarSCAStrain k εBar I - rveBarExactStrain εBar (rveBarMidpoint k I) =
      (1 + rveBarMidpoint k I ^ 2) * (rveBarSCAEffectiveModulus k - rveBarEffectiveModulus) * εBar
    by rw [rveBarSCAStrain, rveBarExactStrain, rveBarSCAEffectiveModulus, rveBarEffectiveModulus]
       ring, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + rveBarMidpoint k I ^ 2)]
  have hmod := abs_rveBarSCAEffectiveModulus_sub_le hk
  calc
    (1 + rveBarMidpoint k I ^ 2) * |rveBarSCAEffectiveModulus k - rveBarEffectiveModulus| * |εBar|
      ≤ 101 * ((25 / 2678) / (k : ℝ) ^ 2) * |εBar| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm_sq hmod (abs_nonneg _) (by norm_num))
          (abs_nonneg _)
    _ = (2525 / 2678) * (|εBar| / (k : ℝ) ^ 2) := by ring
    _ ≤ 1 * (|εBar| / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = |εBar| / (k : ℝ) ^ 2 := one_mul _
/-- **Uniform $O(1 / k)$ strain convergence on every subinterval** $[10 I / k, 10 (I + 1) / k]$. -/
theorem abs_rveBarSCAStrain_sub_rveBarExactStrain_le {k : ℕ} (hk : 0 < k) (εBar : ℝ) (I : Fin k)
    {x : ℝ} (hx : x ∈ Icc (10 * (I : ℝ) / (k : ℝ)) (10 * ((I : ℝ) + 1) / (k : ℝ))) :
    |rveBarSCAStrain k εBar I - rveBarExactStrain εBar x| ≤ 4 * |εBar| / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hIk : (I : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt I.isLt
  have hx10 : x ≤ 10 := hx.2.trans ((div_le_iff₀ hkR).mpr (by linarith))
  obtain ⟨hm0, hm10⟩ := rveBarMidpoint_mem_Icc hk I
  have hdist : |rveBarMidpoint k I - x| ≤ 5 / (k : ℝ) := abs_le.mpr
    ⟨by have h := hx.2; rw [rveBarMidpoint]; linarith [show 10 * ((I : ℝ) + 1) / (k : ℝ) -
        10 * ((I : ℝ) + 1 / 2) / (k : ℝ) = 5 / (k : ℝ) by ring],
     by have h := hx.1; rw [rveBarMidpoint]; linarith [show 10 * (I : ℝ) / (k : ℝ) -
        10 * ((I : ℝ) + 1 / 2) / (k : ℝ) = -(5 / (k : ℝ)) by ring]⟩
  have hosc : |rveBarExactStrain εBar (rveBarMidpoint k I) - rveBarExactStrain εBar x| ≤
      (300 / 103) * (|εBar| / (k : ℝ)) := by
    rw [show rveBarExactStrain εBar (rveBarMidpoint k I) - rveBarExactStrain εBar x =
        (3 / 103) * (rveBarMidpoint k I - x) * (rveBarMidpoint k I + x) * εBar by
      rw [rveBarExactStrain, rveBarExactStrain]; ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 103),
      abs_of_nonneg (by linarith : 0 ≤ rveBarMidpoint k I + x)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hdist (by norm_num))
      (by linarith : rveBarMidpoint k I + x ≤ 20) (by linarith) (by positivity))
      (abs_nonneg _)).trans_eq (by ring)
  have hmid : |rveBarSCAStrain k εBar I - rveBarExactStrain εBar (rveBarMidpoint k I)| ≤
      |εBar| / (k : ℝ) := (abs_rveBarSCAStrain_sub_midpoint_le hk εBar I).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hkR (by nlinarith))
  have htri := abs_add_le (rveBarSCAStrain k εBar I - rveBarExactStrain εBar (rveBarMidpoint k I))
    (rveBarExactStrain εBar (rveBarMidpoint k I) - rveBarExactStrain εBar x)
  rw [sub_add_sub_cancel] at htri
  have hnn : 0 ≤ |εBar| / (k : ℝ) := by positivity
  linarith [show 4 * |εBar| / (k : ℝ) = 4 * (|εBar| / (k : ℝ)) by ring]

/-- **Global uniform $O(1 / k)$ convergence of the piecewise-constant SCA strain on $[0, 10]$**. -/
theorem abs_clusterPiecewise_rveBarSCAStrain_sub_le {k : ℕ} (hk : 0 < k) (εBar : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) :
    |clusterPiecewise (rveBarUniformCluster k) (rveBarSCAStrain k εBar) x -
        rveBarExactStrain εBar x| ≤ 4 * |εBar| / (k : ℝ) := by
  have hpart := isClusterPartition_rveBarUniformCluster hk
  obtain ⟨I, hxI⟩ := mem_iUnion.mp (hpart.2.2.2.2.2.2.1.symm ▸ hx)
  rw [clusterPiecewise_of_mem hpart (rveBarSCAStrain k εBar) hxI]
  exact abs_rveBarSCAStrain_sub_rveBarExactStrain_le hk εBar I
    (mem_Icc_of_mem_rveBarUniformCluster hk hxI)
end HeterogeneousBarBenchmark
end Papers.arxiv_2211_16610
