module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.ContinuousProblem
public import Papers.arxiv_2203_06829.SpatialConsistency

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# First-Order Stabilized Exponential-SAV Scheme (`sESAV1`)

Formulation and unconditional stability analysis of the first-order stabilized exponential scalar
auxiliary variable (`sESAV1`) scheme for the two-dimensional periodic Allen–Cahn equation on
$\Omega = (0, L)^2$, following Ju–Li–Qiao (`arXiv:2203.06829v2`, Section 3 and Section 3.1).

All regularity hypotheses on the nonlinear potential $F$ and reaction $f = -F'$ are stated locally
on $[-\beta, \beta]$ (`ContinuousOn F (Set.Icc (-β) β)`,
`∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x`, and `∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x`) so
that every theorem applies directly both to globally smooth potentials (such as the polynomial
double-well potential) and to singular potentials defined only on $(-1, 1)$ (such as the
Flory–Huggins logarithmic potential with $0 < \beta < 1$).

## Main declarations

* **Initial mesh approximation**: `SatisfiesInitMeshApprox`,
  `initMeshThreshold`, `contDiff_comp_of_contDiffAt_Icc`,
  `exists_initMeshApprox_bound`, `initMeshThreshold_pos`,
  `initMeshThreshold_pos_of_contDiffAt_Icc`,
  `satisfiesInitMeshApprox_of_meshStep_le`,
  `half_div_le_initMeshThreshold_of_forall`.
* **Exponential SAV weight, modified energy, and space-discrete system**:
  `savWeight`, `savModifiedEnergy`,
  `IsSemidiscreteSAVSolution`,
  `IsSemidiscreteSAVSolution.s_eq_discretePotentialEnergy`,
  `IsSemidiscreteSAVSolution.savWeight_eq_one`,
  `IsSemidiscreteSAVSolution.hasDerivAt_savModifiedEnergy`,
  `IsSemidiscreteSAVSolution.savModifiedEnergy_antitoneOn`.
* **First-order `sESAV1` scheme, unique solvability, and unstabilized `ESAV1` equivalence**:
  `IsSESAV1Step`, `isSESAV1Step_iff_var`,
  `sESAV1Step`, `sESAV1Step_spec`,
  `sESAV1Step_eq`, `existsUnique_sESAV1Step`,
  `IsSESAV1Rollout`, `sESAV1Seq`,
  `isSESAV1Rollout_sESAV1Seq`, `existsUnique_isSESAV1Rollout`,
  `isSESAV1Step_zero_iff_esav1`.
* **Modified-energy dissipation and discrete maximum bound principle**:
  `savModifiedEnergy_sub_of_isSESAV1Step`,
  `savModifiedEnergy_le_of_isSESAV1Step`,
  `savModifiedEnergy_antitone_of_isSESAV1Rollout`,
  `s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout`,
  `norm_uNext_le_of_isSESAV1Step_of_inv_dt_cond`,
  `norm_le_of_isSESAV1Rollout_of_inv_dt_cond`,
  `norm_le_of_isSESAV1Rollout_zero_stab`,
  `norm_uNext_le_of_isSESAV1Step`,
  `norm_le_of_isSESAV1Rollout`.
## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Eq. (3.1) (lines 558–565): `SatisfiesInitMeshApprox`, `initMeshThreshold`,
    `exists_initMeshApprox_bound`, `initMeshThreshold_pos_of_contDiffAt_Icc`,
    `satisfiesInitMeshApprox_of_meshStep_le`.
  * Section 3 (lines 590–608, 658–662):
    `savWeight`, `savModifiedEnergy`, `IsSemidiscreteSAVSolution`,
    `IsSemidiscreteSAVSolution.s_eq_discretePotentialEnergy`,
    `IsSemidiscreteSAVSolution.savWeight_eq_one`,
    `IsSemidiscreteSAVSolution.savModifiedEnergy_antitoneOn`.
  * Section 3.1 (lines 618–654): `IsSESAV1Step`,
    `isSESAV1Step_iff_var`, `existsUnique_sESAV1Step`, `IsSESAV1Rollout`,
    `existsUnique_isSESAV1Rollout`, `isSESAV1Step_zero_iff_esav1`.
  * Theorem 3.1 and Corollary 1 (lines 666–715):
    `savModifiedEnergy_sub_of_isSESAV1Step`, `savModifiedEnergy_le_of_isSESAV1Step`,
    `savModifiedEnergy_antitone_of_isSESAV1Rollout`,
    `s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout`.
  * Theorem 3.2 and Remark 1 (lines 717–760):
    `norm_uNext_le_of_isSESAV1Step_of_inv_dt_cond`,
    `norm_le_of_isSESAV1Rollout_of_inv_dt_cond`, `norm_le_of_isSESAV1Rollout_zero_stab`,
    `norm_uNext_le_of_isSESAV1Step`, `norm_le_of_isSESAV1Rollout`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2203_06829

/-! ### 1. Initial Mesh Approximation and Canonical Threshold `h_0` -/

section InitMeshApprox

/-- Spatial mesh-approximation condition on the nodal restriction $I_h u_{\mathrm{init}}$:
$E_h(I_h u_{\mathrm{init}}) \le E(u_{\mathrm{init}}) + 1$ and
$\|\Delta_h (I_h u_{\mathrm{init}})\| \le \|\Delta u_{\mathrm{init}}\|_{L^2(\Omega)} + 1$. -/
@[expose]
def SatisfiesInitMeshApprox (L ε : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : Prop :=
  discreteAllenCahnEnergy L M ε F (gridRestrict L M uInit) ≤ allenCahnEnergy L ε F uInit + 1 ∧
    discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit)) ≤
      continuousL2Norm L (continuousLaplacian uInit) + 1

/-- Definitional unfolding of `SatisfiesInitMeshApprox`. -/
theorem satisfiesInitMeshApprox_def (L ε : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    SatisfiesInitMeshApprox L ε M F uInit ↔
      discreteAllenCahnEnergy L M ε F (gridRestrict L M uInit) ≤ allenCahnEnergy L ε F uInit + 1 ∧
        discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit)) ≤
          continuousL2Norm L (continuousLaplacian uInit) + 1 := Iff.rfl

/-- Canonical choice-free initial mesh threshold
$h_0 = \frac{1}{2} \sup \{\delta \in [0, L] \mid \forall M \neq 0,\,
\mathrm{meshStep}(L, M) \le \delta \Rightarrow
\mathrm{SatisfiesInitMeshApprox}(L, \varepsilon, M, F, u_{\mathrm{init}})\}$. -/
@[expose]
noncomputable def initMeshThreshold (L ε : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2) * sSup {δ ∈ Set.Icc 0 L | ∀ (M : ℕ) [NeZero M],
    meshStep L M ≤ δ → SatisfiesInitMeshApprox L ε M F uInit}

/-- Definitional unfolding of `initMeshThreshold`. -/
theorem initMeshThreshold_def (L ε : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    initMeshThreshold L ε F uInit = (1 / 2) * sSup {δ ∈ Set.Icc 0 L |
      ∀ (M : ℕ) [NeZero M], meshStep L M ≤ δ → SatisfiesInitMeshApprox L ε M F uInit} := rfl

/-- `initMeshThreshold` is always nonnegative. -/
theorem initMeshThreshold_nonneg (L ε : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    0 ≤ initMeshThreshold L ε F uInit := by
  rw [initMeshThreshold_def]; exact mul_nonneg (by norm_num) (Real.sSup_nonneg fun _ hδ ↦ hδ.1.1)

/-- If $F$ is $C^2$ at every point of $[-\beta, \beta]$ and $|u_{\mathrm{init}}(p)| \le \beta$
everywhere on $\mathbb{R}^2$ with $u_{\mathrm{init}} \in C^2(\mathbb{R}^2)$, then the composite
$p \mapsto F(u_{\mathrm{init}}(p))$ belongs to $C^2(\mathbb{R}^2)$. -/
theorem contDiff_comp_of_contDiffAt_Icc {β : ℝ} {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 uInit) (hbound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hF : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) :
    ContDiff ℝ 2 (fun p ↦ F (uInit p)) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ (hF (uInit p) (abs_le.mp (hbound p))).comp p hu.contDiffAt

private lemma slice_fst_deriv {ψ : ℝ × ℝ → ℝ} (hψ : Differentiable ℝ ψ) (w : ℝ × ℝ) :
    deriv (fun x ↦ ψ (x, w.2)) w.1 = fderiv ℝ ψ w (1, 0) :=
  (((hψ w).hasFDerivAt : HasFDerivAt ψ _ (w.1, w.2)).comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)) :
      HasDerivAt (fun x ↦ ψ (x, w.2)) (fderiv ℝ ψ w (1, 0)) w.1).deriv

private lemma slice_snd_deriv {ψ : ℝ × ℝ → ℝ} (hψ : Differentiable ℝ ψ) (w : ℝ × ℝ) :
    deriv (fun y ↦ ψ (w.1, y)) w.2 = fderiv ℝ ψ w (0, 1) :=
  (((hψ w).hasFDerivAt : HasFDerivAt ψ _ (w.1, w.2)).comp_hasDerivAt w.2
    ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)) :
      HasDerivAt (fun y ↦ ψ (w.1, y)) (fderiv ℝ ψ w (0, 1)) w.2).deriv

private lemma continuousLaplacian_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    continuousLaplacian φ = fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ φ w (1, 0)) z (1, 0) +
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (0, 1)) z (0, 1) := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hpx : partialX φ = fun w ↦ fderiv ℝ φ w (1, 0) :=
    funext fun w ↦ (partialX_def φ w).trans (slice_fst_deriv hφ_diff w)
  have hpy : partialY φ = fun w ↦ fderiv ℝ φ w (0, 1) :=
    funext fun w ↦ (partialY_def φ w).trans (slice_snd_deriv hφ_diff w)
  have hpx_diff : Differentiable ℝ (partialX φ) :=
    (contDiff_partialX_of_succ (n := 1) (by simpa using hφ)).differentiable (by simp)
  have hpy_diff : Differentiable ℝ (partialY φ) :=
    (contDiff_partialY_of_succ (n := 1) (by simpa using hφ)).differentiable (by simp)
  ext z
  rw [continuousLaplacian_def, partialXX_def, partialYY_def,
    slice_fst_deriv hpx_diff z, slice_snd_deriv hpy_diff z, hpx, hpy]

private lemma contDiff_continuousLaplacian_of_four {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) :
    ContDiff ℝ 2 (continuousLaplacian φ) :=
  (contDiff_partialX_of_succ (n := 2)
    (by simpa using contDiff_partialX_of_succ (n := 3) (by simpa using hφ))).add
    (contDiff_partialY_of_succ (n := 2)
      (by simpa using contDiff_partialY_of_succ (n := 3) (by simpa using hφ)))

/-- **Existence of a positive initial mesh threshold**: for $0 < L$, $L$-periodic
$u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$, and $F \circ u_{\mathrm{init}} \in C^2(\mathbb{R}^2)$,
there exists $h_0 \in (0, L]$ such that `SatisfiesInitMeshApprox L ε M F uInit` holds whenever
$\mathrm{meshStep}(L, M) \le h_0$. -/
theorem exists_initMeshApprox_bound {L ε : ℝ} {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hu : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hFu : ContDiff ℝ 2 (fun p ↦ F (uInit p))) :
    ∃ h0 ∈ Set.Ioc 0 L, ∀ (M : ℕ) [NeZero M],
      meshStep L M ≤ h0 → SatisfiesInitMeshApprox L ε M F uInit := by
  have hu2 : ContDiff ℝ 2 uInit := hu.of_le (by norm_cast)
  have hu1 : ContDiff ℝ 1 uInit := hu.of_le (by norm_cast)
  have hlap_c2 : ContDiff ℝ 2 (continuousLaplacian uInit) :=
    contDiff_continuousLaplacian_of_four hu
  have hlap_per : IsPeriodic2D L (continuousLaplacian uInit) := hper.continuousLaplacian
  obtain ⟨C_lap, hC_lap0, hC_lap⟩ :=
    exists_discreteLaplacian_consistency_bound hL hu (fun x y ↦ hper x y)
  rw [← continuousLaplacian_eq_fderiv hu2] at hC_lap
  obtain ⟨C_F, hC_F0, hC_F⟩ :=
    exists_periodic_trapezoidal_bound hL hFu (fun x y ↦ hper.comp F x y)
  obtain ⟨C_ul, hC_ul0, hC_ul⟩ :=
    exists_periodic_trapezoidal_bound hL (hu2.mul hlap_c2) (fun x y ↦ (hper.mul hlap_per) x y)
  obtain ⟨C_ll, hC_ll0, hC_ll⟩ :=
    exists_periodic_trapezoidal_bound hL (hlap_c2.pow 2) (fun x y ↦ hlap_per.comp (· ^ 2) x y)
  obtain ⟨B_u, hB_u0, hB_u⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, |uInit p| ≤ B := by
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := uInit) hu.continuous.continuousOn
    refine ⟨max 0 B₀, le_max_left 0 B₀, fun p ↦ ?_⟩
    obtain ⟨q, hq, hqp⟩ := hper.exists_mem_Icc hL p
    exact hqp ▸ (Real.norm_eq_abs _ ▸ hB₀ q hq).trans (le_max_right 0 B₀)
  let K₁ : ℝ := (ε ^ 2 / 2) * (L ^ 2 * B_u * C_lap + C_ul) + C_F + 1
  let K₂ : ℝ := Real.sqrt (C_ll + 1) + L * C_lap + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  let h0 : ℝ := min L (min (min 1 (1 / K₁)) (1 / K₂))
  have hh0_one : h0 ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hh0_K₁ : h0 ≤ 1 / K₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hh0_K₂ : h0 ≤ 1 / K₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h0, ⟨by positivity, min_le_left _ _⟩, fun M _ hM ↦ ?_⟩
  let h := meshStep L M
  have hh_pos : 0 < h := meshStep_pos hL
  have hh_sq_le_h : h ^ 2 ≤ h := by nlinarith [hM.trans hh0_one]
  have hK₁_h : K₁ * h ^ 2 ≤ 1 := by
    nlinarith [(le_div_iff₀' hK₁_pos).mp (hM.trans hh0_K₁),
      mul_le_mul_of_nonneg_left hh_sq_le_h hK₁_pos.le]
  have hK₂_h : K₂ * h ≤ 1 := (le_div_iff₀' hK₂_pos).mp (hM.trans hh0_K₂)
  rw [satisfiesInitMeshApprox_def]
  constructor
  · have hgreen := boxIntegral_grad_mul_eq_neg_laplacian hu2 hu1 hper hper
    have hgrad_sq : boxIntegral L (fun p ↦ (partialX uInit p) ^ 2 + (partialY uInit p) ^ 2) =
        -boxIntegral L (fun p ↦ uInit p * continuousLaplacian uInit p) := by
      calc boxIntegral L (fun p ↦ (partialX uInit p) ^ 2 + (partialY uInit p) ^ 2)
          = boxIntegral L (fun p ↦ partialX uInit p * partialX uInit p +
              partialY uInit p * partialY uInit p) := by congr 1; ext p; ring
        _ = -boxIntegral L (fun p ↦ continuousLaplacian uInit p * uInit p) := hgreen
        _ = -boxIntegral L (fun p ↦ uInit p * continuousLaplacian uInit p) := by
            congr 2; ext p; ring
    have hdgrad_sq : (discreteVecL2Norm L M (discreteGrad L M (gridRestrict L M uInit))) ^ 2 =
        -discreteInner L M (gridRestrict L M uInit)
          (discreteLaplacian L M (gridRestrict L M uInit)) := by
      linarith [discreteInner_discreteLaplacian_self L M (gridRestrict L M uInit)]
    have hu_norm : ‖gridRestrict L M uInit‖ ≤ B_u :=
      norm_gridRestrict_le fun p ↦ hB_u (gridPoint L M p)
    have hdiff_lap : |discreteInner L M (gridRestrict L M uInit)
          (discreteLaplacian L M (gridRestrict L M uInit)) -
        discreteInner L M (gridRestrict L M uInit)
          (gridRestrict L M (continuousLaplacian uInit))| ≤ L ^ 2 * B_u * C_lap * h ^ 2 := by
      rw [← discreteInner_sub_right]
      refine (abs_discreteInner_le L M _ _).trans ((mul_le_mul
        ((discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left hu_norm hL.le))
        ((discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left (hC_lap M) hL.le))
        (discreteL2Norm_nonneg L M _) (by positivity)).trans_eq (by ring))
    have hprod_eq : discreteInner L M (gridRestrict L M uInit)
          (gridRestrict L M (continuousLaplacian uInit)) =
        discreteInner L M (gridRestrict L M (fun p ↦ uInit p * continuousLaplacian uInit p))
          (fun _ ↦ 1) := by simp only [discreteInner_def, gridRestrict_apply, mul_one]
    have htrap_ul : |discreteInner L M
          (gridRestrict L M (fun p ↦ uInit p * continuousLaplacian uInit p)) (fun _ ↦ 1) -
        boxIntegral L (fun p ↦ uInit p * continuousLaplacian uInit p)| ≤ C_ul * h ^ 2 := by
      simpa only [boxIntegral_def] using hC_ul M
    have hdir_diff : (discreteVecL2Norm L M (discreteGrad L M (gridRestrict L M uInit))) ^ 2 -
        boxIntegral L (fun p ↦ (partialX uInit p) ^ 2 + (partialY uInit p) ^ 2) ≤
        (L ^ 2 * B_u * C_lap + C_ul) * h ^ 2 := by
      rw [hdgrad_sq, hgrad_sq]
      linarith [(abs_le.mp hdiff_lap).1, (abs_le.mp htrap_ul).1, hprod_eq]
    have hpot_diff : discretePotentialEnergy L M F (gridRestrict L M uInit) -
        allenCahnPotentialEnergy L F uInit ≤ C_F * h ^ 2 := by
      rw [discretePotentialEnergy_def, allenCahnPotentialEnergy_def, boxIntegral_def,
        gridRestrict_comp L M F uInit]
      exact (le_abs_self _).trans (hC_F M)
    have hmul_dir := mul_le_mul_of_nonneg_left hdir_diff (by positivity : 0 ≤ ε ^ 2 / 2)
    have hsum_le : discreteAllenCahnEnergy L M ε F (gridRestrict L M uInit) -
        allenCahnEnergy L ε F uInit ≤ K₁ * h ^ 2 := by
      rw [discreteAllenCahnEnergy_def, allenCahnEnergy_def]; dsimp only [K₁]; nlinarith
    linarith [hsum_le, hK₁_h]
  · have htri : discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit)) ≤
        discreteL2Norm L M (gridRestrict L M (continuousLaplacian uInit)) +
          discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit) -
            gridRestrict L M (continuousLaplacian uInit)) := by
      simpa only [add_sub_cancel] using discreteL2Norm_add_le L M
        (gridRestrict L M (continuousLaplacian uInit))
        (discreteLaplacian L M (gridRestrict L M uInit) -
          gridRestrict L M (continuousLaplacian uInit))
    have herr_lap : discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit) -
        gridRestrict L M (continuousLaplacian uInit)) ≤ L * C_lap * h :=
      ((discreteL2Norm_le_mul_norm hL.le _).trans
        (mul_le_mul_of_nonneg_left (hC_lap M) hL.le)).trans
        (by nlinarith [mul_nonneg hL.le hC_lap0])
    have htrap_ll : discreteInner L M (gridRestrict L M (continuousLaplacian uInit))
          (gridRestrict L M (continuousLaplacian uInit)) ≤
        continuousL2NormSq L (continuousLaplacian uInit) + C_ll * h ^ 2 := by
      have hll_eq : discreteInner L M (gridRestrict L M (continuousLaplacian uInit))
            (gridRestrict L M (continuousLaplacian uInit)) =
          discreteInner L M (gridRestrict L M (fun p ↦ (continuousLaplacian uInit p) ^ 2))
            (fun _ ↦ 1) := by simp only [discreteInner_def, gridRestrict_apply, mul_one, sq]
      rw [hll_eq, continuousL2NormSq_def, boxIntegral_def]
      linarith [(le_abs_self _).trans (hC_ll M)]
    have hsqrt_sub : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
      fun {a b} ha hb ↦ by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
        exact Real.sqrt_le_sqrt (by
          rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
          nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    have hnorm_lap : discreteL2Norm L M (gridRestrict L M (continuousLaplacian uInit)) ≤
        continuousL2Norm L (continuousLaplacian uInit) + Real.sqrt (C_ll + 1) * h := by
      rw [discreteL2Norm_def, continuousL2Norm_def]
      calc Real.sqrt (discreteInner L M (gridRestrict L M (continuousLaplacian uInit))
              (gridRestrict L M (continuousLaplacian uInit)))
          ≤ Real.sqrt (continuousL2NormSq L (continuousLaplacian uInit) + C_ll * h ^ 2) :=
            Real.sqrt_le_sqrt htrap_ll
        _ ≤ Real.sqrt (continuousL2NormSq L (continuousLaplacian uInit)) +
              Real.sqrt (C_ll * h ^ 2) :=
            hsqrt_sub (continuousL2NormSq_nonneg hL.le _) (by positivity)
        _ ≤ Real.sqrt (continuousL2NormSq L (continuousLaplacian uInit)) +
              Real.sqrt ((C_ll + 1) * h ^ 2) := by gcongr; nlinarith
        _ = Real.sqrt (continuousL2NormSq L (continuousLaplacian uInit)) +
              Real.sqrt (C_ll + 1) * h := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh_pos.le]
    have htot : discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit)) ≤
        continuousL2Norm L (continuousLaplacian uInit) + K₂ * h := by dsimp only [K₂]; linarith
    linarith [htot, hK₂_h]

private lemma bddAbove_initMeshSet (L ε : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    BddAbove {δ ∈ Set.Icc 0 L | ∀ (M : ℕ) [NeZero M],
      meshStep L M ≤ δ → SatisfiesInitMeshApprox L ε M F uInit} :=
  ⟨L, fun _ hδ ↦ hδ.1.2⟩

/-- Strict positivity $0 < \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$ when
$0 < L$, $u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$ is $L$-periodic, and
$F \circ u_{\mathrm{init}} \in C^2(\mathbb{R}^2)$. -/
theorem initMeshThreshold_pos {L ε : ℝ} {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hu : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hFu : ContDiff ℝ 2 (fun p ↦ F (uInit p))) : 0 < initMeshThreshold L ε F uInit := by
  obtain ⟨h0, ⟨hh0_pos, hh0_le⟩, hh0_spec⟩ := exists_initMeshApprox_bound hL hu hper hFu
  rw [initMeshThreshold_def]
  linarith [le_csSup (bddAbove_initMeshSet L ε F uInit) ⟨⟨hh0_pos.le, hh0_le⟩, hh0_spec⟩]

/-- Strict positivity $0 < \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$ when
$0 < L$, $u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$ is $L$-periodic with
$|u_{\mathrm{init}}| \le \beta$, and $F$ is $C^2$ at every point of $[-\beta, \beta]$. -/
theorem initMeshThreshold_pos_of_contDiffAt_Icc {L ε β : ℝ} {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hu : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hbound : ∀ p : ℝ × ℝ, |uInit p| ≤ β) (hF : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) :
    0 < initMeshThreshold L ε F uInit :=
  initMeshThreshold_pos hL hu hper
    (contDiff_comp_of_contDiffAt_Icc (hu.of_le (by norm_cast)) hbound hF)

/-- Whenever $0 < \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$ and
$\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$,
the initial mesh-approximation bounds `SatisfiesInitMeshApprox L ε M F uInit` hold. -/
theorem satisfiesInitMeshApprox_of_pos_initMeshThreshold
    {L ε : ℝ} {M : ℕ} [NeZero M] {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    (hpos : 0 < initMeshThreshold L ε F uInit)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit) :
    SatisfiesInitMeshApprox L ε M F uInit := by
  let S := {δ ∈ Set.Icc 0 L | ∀ (N : ℕ) [NeZero N],
    meshStep L N ≤ δ → SatisfiesInitMeshApprox L ε N F uInit}
  have hsSup_pos : 0 < sSup S := by rw [initMeshThreshold_def] at hpos; linarith
  have hne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hsSup_pos
    exact lt_irrefl 0 hsSup_pos
  obtain ⟨δ, hδS, hδ_gt⟩ := (lt_csSup_iff (bddAbove_initMeshSet L ε F uInit) hne).mp
    (by rw [initMeshThreshold_def]; linarith : initMeshThreshold L ε F uInit < sSup S)
  exact hδS.2 M (hM.trans hδ_gt.le)

/-- For $0 < L$, $L$-periodic $u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$, and
$F \circ u_{\mathrm{init}} \in C^2(\mathbb{R}^2)$, every mesh with
$\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$
satisfies `SatisfiesInitMeshApprox L ε M F uInit`. -/
theorem satisfiesInitMeshApprox_of_meshStep_le
    {L ε : ℝ} {M : ℕ} [NeZero M] {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hu : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hFu : ContDiff ℝ 2 (fun p ↦ F (uInit p)))
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit) :
    SatisfiesInitMeshApprox L ε M F uInit :=
  satisfiesInitMeshApprox_of_pos_initMeshThreshold (initMeshThreshold_pos hL hu hper hFu) hM

/-- Lower bound $L / 2 \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$ when
`SatisfiesInitMeshApprox` holds for every nonzero mesh size $M$. -/
theorem half_div_le_initMeshThreshold_of_forall
    {L ε : ℝ} {F : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} (hL : 0 ≤ L)
    (hall : ∀ (M : ℕ) [NeZero M], SatisfiesInitMeshApprox L ε M F uInit) :
    L / 2 ≤ initMeshThreshold L ε F uInit := by
  rw [initMeshThreshold_def]
  linarith [le_csSup (bddAbove_initMeshSet L ε F uInit) ⟨⟨hL, le_rfl⟩, fun M _ _ ↦ hall M⟩]

end InitMeshApprox

/-! ### 2. Exponential SAV Weight, Modified Energy, and Space-Discrete System -/

section SAVWeightAndSemidiscrete

/-- Exponential scalar auxiliary variable weight $g(v, s) = \exp(s) / \exp(E_{1h}(v)) > 0$. -/
@[expose]
noncomputable def savWeight (L : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) : ℝ :=
  Real.exp s / Real.exp (discretePotentialEnergy L M F v)

/-- Definitional unfolding of `savWeight`. -/
theorem savWeight_def (L : ℝ) (M : ℕ) [NeZero M] (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) :
    savWeight L M F v s = Real.exp s / Real.exp (discretePotentialEnergy L M F v) := rfl

/-- Strict positivity $0 < g(v, s)$ for every grid state $v$ and scalar $s$. -/
theorem savWeight_pos (L : ℝ) (M : ℕ) [NeZero M] (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) :
    0 < savWeight L M F v s := div_pos (Real.exp_pos s) (Real.exp_pos _)

/-- Exponential-difference representation $g(v, s) = \exp(s - E_{1h}(v))$. -/
theorem savWeight_eq_exp_sub (L : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) :
    savWeight L M F v s = Real.exp (s - discretePotentialEnergy L M F v) :=
  (Real.exp_sub s _).symm

/-- Consistency identity $g(v, E_{1h}(v)) = 1$. -/
@[simp, grind =] theorem savWeight_discretePotentialEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    savWeight L M F v (discretePotentialEnergy L M F v) = 1 := div_self (Real.exp_ne_zero _)

/-- Discrete modified energy $\widehat{E}_h(v, s) = \frac{\varepsilon^2}{2} \|\nabla_h v\|^2 + s$.
-/
@[expose]
noncomputable def savModifiedEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (ε : ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) : ℝ :=
  (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 + s

/-- Definitional unfolding of `savModifiedEnergy`. -/
theorem savModifiedEnergy_def (L : ℝ) (M : ℕ) [NeZero M]
    (ε : ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) :
    savModifiedEnergy L M ε v s =
      (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 + s := rfl

/-- Consistency identity $\widehat{E}_h(v, E_{1h}(v)) = E_h(v)$. -/
@[simp, grind =] theorem savModifiedEnergy_discretePotentialEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (ε : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    savModifiedEnergy L M ε v (discretePotentialEnergy L M F v) =
      discreteAllenCahnEnergy L M ε F v := (discreteAllenCahnEnergy_def L M ε F v).symm

/-- Lower bound $s \le \widehat{E}_h(v, s)$ obtained by dropping the nonnegative gradient term. -/
theorem le_savModifiedEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (ε : ℝ) (v : ZMod M × ZMod M → ℝ) (s : ℝ) : s ≤ savModifiedEnergy L M ε v s := by
  rw [savModifiedEnergy_def]
  linarith [mul_nonneg (div_nonneg (sq_nonneg ε) (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg (discreteVecL2Norm L M (discreteGrad L M v)))]

/-- Uniform upper bound $E_{1h}(v) \le L^2 \|F\|_{C[-\beta, \beta]}$ when $\|v\|_\infty \le \beta$
and $F$ is continuous on $[-\beta, \beta]$. -/
theorem discretePotentialEnergy_le_mul_supNormIcc (L : ℝ) {β : ℝ} {M : ℕ} [NeZero M] {F : ℝ → ℝ}
    {v : ZMod M × ZMod M → ℝ} (hF : ContinuousOn F (Set.Icc (-β) β)) (hv : ‖v‖ ≤ β) :
    discretePotentialEnergy L M F v ≤ L ^ 2 * supNormIcc β F := by
  have hpt : ∀ p : ZMod M × ZMod M, F (v p) * 1 ≤ supNormIcc β F := fun p ↦ by
    rw [mul_one]
    exact (le_abs_self _).trans
      (abs_le_supNormIcc hF (abs_le.mp ((abs_apply_le_norm v p).trans hv)))
  have hsum : ∑ p : ZMod M × ZMod M, F (v p) * 1 ≤ ∑ _p : ZMod M × ZMod M, supNormIcc β F :=
    Finset.sum_le_sum fun p _ ↦ hpt p
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (meshStep L M))
  rw [discretePotentialEnergy_def, discreteInner_def]
  refine hmul.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  calc (meshStep L M) ^ 2 * ((M * M : ℕ) * supNormIcc β F)
      = ((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * supNormIcc β F := by push_cast; ring
    _ = L ^ 2 * supNormIcc β F := by rw [sq_mul_meshStep_sq]

/-- Differentiable trajectory $(u_h, s_h)$ solving the space-discrete exponential-SAV system
$$\frac{\mathrm{d}u_h}{\mathrm{d}t} = \varepsilon^2 \Delta_h u_h + g(u_h, s_h) f(u_h), \qquad
  \frac{\mathrm{d}s_h}{\mathrm{d}t} = -g(u_h, s_h)
    \Bigl\langle f(u_h), \frac{\mathrm{d}u_h}{\mathrm{d}t} \Bigr\rangle$$
on $[0, T]$ with consistent initial data $u_h(0) = u_0$ and $s_h(0) = E_{1h}(u_0)$. -/
structure IsSemidiscreteSAVSolution (L T ε : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) (s : ℝ → ℝ) : Prop where
  /-- Pointwise time differentiability of every grid node on $[0, T]$. -/
  diffU : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, DifferentiableAt ℝ (fun τ ↦ u τ p) t
  /-- Time differentiability of the scalar auxiliary variable $s_h$ on $[0, T]$. -/
  diffS : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ s t
  /-- Initial grid state $u_h(0) = u_0$. -/
  initU : u 0 = u0
  /-- Consistent auxiliary-variable initialization $s_h(0) = E_{1h}(u_0)$. -/
  initS : s 0 = discretePotentialEnergy L M F u0
  /-- Nodal reaction-diffusion ODE on $[0, T]$. -/
  eqU : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M,
    deriv (fun τ ↦ u τ p) t =
      ε ^ 2 * discreteLaplacian L M (u t) p + savWeight L M F (u t) (s t) * f (u t p)
  /-- Auxiliary-variable evolution ODE on $[0, T]$. -/
  eqS : ∀ t ∈ Set.Icc 0 T,
    deriv s t =
      -savWeight L M F (u t) (s t) *
        discreteInner L M (fun p ↦ f (u t p)) (fun p ↦ deriv (fun τ ↦ u τ p) t)

/-- **Exact invariant of the space-discrete exponential-SAV system**: if $F' = -f$ on a set $U$
containing the nodal values of $u_h$ on $[0, T]$, then $s_h(t) = E_{1h}(u_h(t))$ for all
$t \in [0, T]$. -/
theorem IsSemidiscreteSAVSolution.s_eq_discretePotentialEnergy
    {L T ε : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hsol : IsSemidiscreteSAVSolution L T ε M F f u0 u s)
    (hFf : ∀ ξ ∈ U, HasDerivAt F (-f ξ) ξ)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    s t = discretePotentialEnergy L M F (u t) := by
  let E1 : ℝ → ℝ := fun τ ↦ discretePotentialEnergy L M F (u τ)
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-s τ) - Real.exp (-E1 τ)
  have hΦ_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt Φ 0 τ := fun τ hτ ↦ by
    have hdE1 : HasDerivAt E1
        (-discreteInner L M (fun p ↦ f (u τ p)) (fun p ↦ deriv (fun r ↦ u r p) τ)) τ := by
      have hpt : ∀ p : ZMod M × ZMod M,
          HasDerivAt (fun r ↦ F (u r p) * 1)
            ((-f (u τ p) * deriv (fun r ↦ u r p) τ) * 1) τ := fun p ↦
        ((hFf (u τ p) (hu_mem τ hτ p)).comp τ (hsol.diffU τ hτ p).hasDerivAt).mul_const 1
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hpt p
      refine (hsum.const_mul ((meshStep L M) ^ 2)).congr_deriv ?_
      rw [discreteInner_def]
      simp only [mul_one, neg_mul, Finset.sum_neg_distrib, mul_neg]
    have hexp_s : HasDerivAt (fun r ↦ Real.exp (-s r))
        (Real.exp (-E1 τ) *
          discreteInner L M (fun p ↦ f (u τ p)) (fun p ↦ deriv (fun r ↦ u r p) τ)) τ := by
      refine (hsol.diffS τ hτ).hasDerivAt.neg.exp.congr_deriv ?_
      rw [hsol.eqS τ hτ, savWeight_eq_exp_sub]
      have hexp_add : Real.exp (-s τ) * Real.exp (s τ - E1 τ) = Real.exp (-E1 τ) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination
        (discreteInner L M (fun p ↦ f (u τ p)) (fun p ↦ deriv (fun r ↦ u r p) τ)) * hexp_add
    have hexp_E1 : HasDerivAt (fun r ↦ Real.exp (-E1 r))
        (Real.exp (-E1 τ) *
          discreteInner L M (fun p ↦ f (u τ p)) (fun p ↦ deriv (fun r ↦ u r p) τ)) τ :=
      hdE1.neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)
    exact (hexp_s.sub hexp_E1).congr_deriv (sub_self _)
  let Ψ : ℝ → ℝ := fun τ ↦ -Φ τ
  have hΨ_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt Ψ 0 τ :=
    fun τ hτ ↦ (hΦ_deriv τ hτ).neg.congr_deriv neg_zero
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle1 : Φ t ≤ Φ 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun τ hτ ↦ (hΦ_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hΦ_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ ((hΦ_deriv τ (interior_subset hτ)).deriv).le) h0T ht ht.1
  have hle2 : Ψ t ≤ Ψ 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun τ hτ ↦ (hΨ_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hΨ_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ ((hΨ_deriv τ (interior_subset hτ)).deriv).le) h0T ht ht.1
  have hΦ0 : Φ 0 = 0 := by simp only [Φ, E1, hsol.initU, hsol.initS, sub_self]
  dsimp only [Ψ] at hle2
  linarith [Real.exp_injective (sub_eq_zero.mp (by linarith : Φ t = 0))]

/-- Along any space-discrete exponential-SAV solution where $F' = -f$ on the range of $u_h$,
the auxiliary weight satisfies $g(u_h(t), s_h(t)) = 1$ identically on $[0, T]$. -/
theorem IsSemidiscreteSAVSolution.savWeight_eq_one
    {L T ε : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hsol : IsSemidiscreteSAVSolution L T ε M F f u0 u s) (hFf : ∀ ξ ∈ U, HasDerivAt F (-f ξ) ξ)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    savWeight L M F (u t) (s t) = 1 := by
  rw [hsol.s_eq_discretePotentialEnergy hFf hu_mem ht, savWeight_discretePotentialEnergy]

/-- **Exact modified-energy dissipation rate for the space-discrete SAV system**:
$\frac{\mathrm{d}}{\mathrm{d}t} \widehat{E}_h(u_h(t), s_h(t)) = -\|\partial_t u_h(t)\|^2$. -/
theorem IsSemidiscreteSAVSolution.hasDerivAt_savModifiedEnergy
    {L T ε : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hsol : IsSemidiscreteSAVSolution L T ε M F f u0 u s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun τ ↦ savModifiedEnergy L M ε (u τ) (s τ))
      (-(discreteL2Norm L M (fun p ↦ deriv (fun τ ↦ u τ p) t)) ^ 2) t := by
  let ut : ZMod M × ZMod M → ℝ := fun p ↦ deriv (fun τ ↦ u τ p) t
  have hshift_deriv : ∀ shift : ZMod M × ZMod M → ZMod M × ZMod M,
      HasDerivAt
        (fun τ ↦ (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M,
          ((u τ (shift p) - u τ p) / meshStep L M) * ((u τ (shift p) - u τ p) / meshStep L M))
        (2 * ((meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M,
          ((u t (shift p) - u t p) / meshStep L M) * ((ut (shift p) - ut p) / meshStep L M))) t :=
    fun shift ↦ by
      have hpt : ∀ p : ZMod M × ZMod M,
          HasDerivAt
            (fun τ ↦ ((u τ (shift p) - u τ p) / meshStep L M) *
              ((u τ (shift p) - u τ p) / meshStep L M))
            (2 * (((u t (shift p) - u t p) / meshStep L M) *
              ((ut (shift p) - ut p) / meshStep L M))) t := fun p ↦ by
        have hd_diff : HasDerivAt (fun τ ↦ (u τ (shift p) - u τ p) / meshStep L M)
            ((ut (shift p) - ut p) / meshStep L M) t :=
          (((hsol.diffU t ht (shift p)).hasDerivAt : HasDerivAt (fun τ ↦ u τ (shift p)) _ t).sub
            ((hsol.diffU t ht p).hasDerivAt : HasDerivAt (fun τ ↦ u τ p) _ t)).div_const _
        exact (hd_diff.mul hd_diff).congr_deriv (by ring)
      exact ((HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hpt p).const_mul
        ((meshStep L M) ^ 2)).congr_deriv (by rw [← Finset.mul_sum]; ring)
  have hgrad_deriv : HasDerivAt
      (fun τ ↦ (discreteVecL2Norm L M (discreteGrad L M (u τ))) ^ 2)
      (2 * discreteVecInner L M (discreteGrad L M (u t)) (discreteGrad L M ut)) t := by
    rw [funext fun τ ↦ (discreteVecInner_self_eq_sq L M (discreteGrad L M (u τ))).symm]
    exact ((hshift_deriv (fun p ↦ (p.1 + 1, p.2))).add
      (hshift_deriv (fun p ↦ (p.1, p.2 + 1)))).congr_deriv
      (by simp only [discreteVecInner_def, discreteInner_def, discreteGrad_fst,
        discreteGrad_snd]; ring)
  refine ((hgrad_deriv.const_mul (ε ^ 2 / 2)).add (hsol.diffS t ht).hasDerivAt).congr_deriv ?_
  have hsbp : discreteVecInner L M (discreteGrad L M (u t)) (discreteGrad L M ut) =
      -discreteInner L M (discreteLaplacian L M (u t)) ut := by
    linarith [discreteInner_discreteLaplacian_left L M (u t) ut]
  have hut_eq : ut = ε ^ 2 • discreteLaplacian L M (u t) +
      savWeight L M F (u t) (s t) • (fun p ↦ f (u t p)) := funext fun p ↦ hsol.eqU t ht p
  rw [hsbp, hsol.eqS t ht]
  calc (ε ^ 2 / 2) * (2 * -discreteInner L M (discreteLaplacian L M (u t)) ut) +
        -savWeight L M F (u t) (s t) * discreteInner L M (fun p ↦ f (u t p)) ut
      = -discreteInner L M (ε ^ 2 • discreteLaplacian L M (u t) +
          savWeight L M F (u t) (s t) • (fun p ↦ f (u t p))) ut := by
        rw [discreteInner_add_left, discreteInner_smul_left, discreteInner_smul_left]; ring
    _ = -discreteInner L M ut ut := by rw [← hut_eq]
    _ = -(discreteL2Norm L M ut) ^ 2 := by rw [discreteInner_self_eq_sq]

/-- Monotonicity of `savModifiedEnergy` on $[0, T]$ along any space-discrete SAV solution. -/
theorem IsSemidiscreteSAVSolution.savModifiedEnergy_antitoneOn
    {L T ε : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ} {s : ℝ → ℝ}
    (hsol : IsSemidiscreteSAVSolution L T ε M F f u0 u s) :
    AntitoneOn (fun τ ↦ savModifiedEnergy L M ε (u τ) (s τ)) (Set.Icc 0 T) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun τ hτ ↦ (hsol.hasDerivAt_savModifiedEnergy hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hsol.hasDerivAt_savModifiedEnergy
      (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [(hsol.hasDerivAt_savModifiedEnergy (interior_subset hτ)).deriv]
      exact neg_nonpos.mpr (sq_nonneg _))

end SAVWeightAndSemidiscrete

/-! ### 3. First-Order Stabilized Exponential-SAV Scheme (`sESAV1`) -/

section SESAV1Scheme

/-- One time step $(u^n, s^n) \mapsto (u^{n+1}, s^{n+1})$ of the first-order stabilized
exponential-SAV (`sESAV1`) scheme:
$$\delta_t u^{n+1} = \varepsilon^2 \Delta_h u^{n+1} + g(u^n, s^n) f(u^n)
    - \kappa g(u^n, s^n)(u^{n+1} - u^n),$$
$$\frac{s^{n+1} - s^n}{\tau} = -g(u^n, s^n) \langle f(u^n), \delta_t u^{n+1} \rangle.$$ -/
structure IsSESAV1Step (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ)
    (uNext : ZMod M × ZMod M → ℝ) (sNext : ℝ) : Prop where
  /-- Stabilized backward-Euler equation for $u^{n+1}$. -/
  eqU : discreteTimeDiff τ uNext uCurr =
    ε ^ 2 • discreteLaplacian L M uNext +
      savWeight L M F uCurr sCurr • (fun p ↦ f (uCurr p)) -
      (κ * savWeight L M F uCurr sCurr) • (uNext - uCurr)
  /-- Explicit scalar auxiliary variable update for $s^{n+1}$. -/
  eqS : (sNext - sCurr) / τ =
    -savWeight L M F uCurr sCurr *
      discreteInner L M (fun p ↦ f (uCurr p)) (discreteTimeDiff τ uNext uCurr)

/-- Equivalence between `IsSESAV1Step` and the linearly decoupled operator-vector form
`[(τ⁻¹ + κ g) I - ε² Δ_h] u^{n+1} = τ⁻¹ u^n + g f(u^n) + κ g u^n` and
`s^{n+1} = s^n - g ⟨f(u^n), u^{n+1} - u^n⟩` for any $\tau > 0$. -/
theorem isSESAV1Step_iff_var {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hτ : 0 < τ) :
    IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext ↔
      ((τ⁻¹ + κ * savWeight L M F uCurr sCurr) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uNext =
        τ⁻¹ • uCurr + savWeight L M F uCurr sCurr • (fun p ↦ f (uCurr p)) +
          (κ * savWeight L M F uCurr sCurr) • uCurr ∧
      sNext = sCurr - savWeight L M F uCurr sCurr *
        discreteInner L M (fun p ↦ f (uCurr p)) (uNext - uCurr) := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  let g := savWeight L M F uCurr sCurr
  have heqU : (discreteTimeDiff τ uNext uCurr =
        ε ^ 2 • discreteLaplacian L M uNext + g • (fun p ↦ f (uCurr p)) -
          (κ * g) • (uNext - uCurr)) ↔
      (((τ⁻¹ + κ * g) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ uNext =
        τ⁻¹ • uCurr + g • (fun p ↦ f (uCurr p)) + (κ * g) • uCurr) := by
    rw [discreteTimeDiff_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← discreteLaplacian_def]
    constructor <;> intro h <;> ext p <;> have hp := congrFun h p <;>
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hp ⊢ <;> linarith
  have heqS : ((sNext - sCurr) / τ =
        -g * discreteInner L M (fun p ↦ f (uCurr p)) (discreteTimeDiff τ uNext uCurr)) ↔
      (sNext = sCurr - g * discreteInner L M (fun p ↦ f (uCurr p)) (uNext - uCurr)) := by
    rw [discreteTimeDiff_def, discreteInner_smul_right, div_eq_iff hτ_ne]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : sNext - sCurr = -g * discreteInner L M (fun p ↦ f (uCurr p)) (uNext - uCurr) := by
        rw [h]; field_simp [hτ_ne]
      linarith
    · rw [show sNext - sCurr = -g * discreteInner L M (fun p ↦ f (uCurr p)) (uNext - uCurr) by
        linarith]
      field_simp [hτ_ne]
  exact ⟨fun ⟨hu, hs⟩ ↦ ⟨heqU.mp hu, heqS.mp hs⟩, fun ⟨hu, hs⟩ ↦ ⟨heqU.mpr hu, heqS.mpr hs⟩⟩

/-- Canonical closed-form single step $(u^{n+1}, s^{n+1})$ of the `sESAV1` scheme obtained by
inverting $(\tau^{-1} + \kappa g) I - \varepsilon^2 \Delta_h$. -/
@[expose]
noncomputable def sESAV1Step (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  let g := savWeight L M F uCurr sCurr
  let A := (τ⁻¹ + κ * g) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  let rhs := τ⁻¹ • uCurr + g • (fun p ↦ f (uCurr p)) + (κ * g) • uCurr
  let uNext := A⁻¹ *ᵥ rhs
  (uNext, sCurr - g * discreteInner L M (fun p ↦ f (uCurr p)) (uNext - uCurr))

/-- Definitional unfolding of the state component `(sESAV1Step ...).1`. -/
theorem sESAV1Step_fst (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) :
    (sESAV1Step L ε κ τ M F f uCurr sCurr).1 =
      (((τ⁻¹ + κ * savWeight L M F uCurr sCurr) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacianMatrix L M)⁻¹ *ᵥ
        (τ⁻¹ • uCurr + savWeight L M F uCurr sCurr • (fun p ↦ f (uCurr p)) +
          (κ * savWeight L M F uCurr sCurr) • uCurr)) := rfl

/-- Definitional unfolding of the auxiliary component `(sESAV1Step ...).2`. -/
theorem sESAV1Step_snd (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) :
    (sESAV1Step L ε κ τ M F f uCurr sCurr).2 =
      sCurr - savWeight L M F uCurr sCurr *
        discreteInner L M (fun p ↦ f (uCurr p))
          ((sESAV1Step L ε κ τ M F f uCurr sCurr).1 - uCurr) := rfl

/-- For $0 < L$, $0 \le \kappa$, and $0 < \tau$, `sESAV1Step` satisfies `IsSESAV1Step`. -/
theorem sESAV1Step_spec {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    IsSESAV1Step L ε κ τ M F f uCurr sCurr
      (sESAV1Step L ε κ τ M F f uCurr sCurr).1 (sESAV1Step L ε κ τ M F f uCurr sCurr).2 := by
  classical
  rw [isSESAV1Step_iff_var hτ]
  let a := τ⁻¹ + κ * savWeight L M F uCurr sCurr
  have ha : 0 < a := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ)
    (mul_nonneg hκ (savWeight_pos L M F uCurr sCurr).le)
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha (sq_nonneg ε))
  refine ⟨?_, rfl⟩
  rw [sESAV1Step_fst]; change A *ᵥ (A⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]

/-- Uniqueness of the `sESAV1` step: for $0 < L$, $0 \le \kappa$, and $0 < \tau$, any pair
`(uNext, sNext)` satisfying `IsSESAV1Step` coincides with `sESAV1Step`. -/
theorem sESAV1Step_eq {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    (uNext, sNext) = sESAV1Step L ε κ τ M F f uCurr sCurr := by
  classical
  obtain ⟨hu, hs⟩ := (isSESAV1Step_iff_var hτ).mp hstep
  let a := τ⁻¹ + κ * savWeight L M F uCurr sCurr
  have ha : 0 < a := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ)
    (mul_nonneg hκ (savWeight_pos L M F uCurr sCurr).le)
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    ε ^ 2 • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha (sq_nonneg ε))
  have hu_eq : uNext = (sESAV1Step L ε κ τ M F f uCurr sCurr).1 := by
    rw [sESAV1Step_fst]; change uNext = A⁻¹ *ᵥ _
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  ext1; · exact hu_eq
  · rw [hs, sESAV1Step_snd, hu_eq]

/-- **Unique solvability of `sESAV1`**: for any $0 < L$, $0 \le \kappa$, and $0 < \tau$, every
current state $(u^n, s^n)$ admits a unique next state $(u^{n+1}, s^{n+1})$ satisfying
`IsSESAV1Step`. -/
theorem existsUnique_sESAV1Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (sCurr : ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    ∃! next : (ZMod M × ZMod M → ℝ) × ℝ,
      IsSESAV1Step L ε κ τ M F f uCurr sCurr next.1 next.2 :=
  ⟨sESAV1Step L ε κ τ M F f uCurr sCurr, sESAV1Step_spec F f uCurr sCurr hL hκ hτ,
    fun ⟨_, _⟩ h ↦ sESAV1Step_eq hL hκ hτ h⟩

/-- Multi-step sequence $(u^n, s^n)_{n \in \mathbb{N}}$ generated by the `sESAV1` scheme starting
from $u^0 = u_0$ and $s^0 = E_{1h}(u_0)$. -/
structure IsSESAV1Rollout (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (u : ℕ → ZMod M × ZMod M → ℝ) (s : ℕ → ℝ) : Prop where
  /-- Initial grid state $u^0 = u_0$. -/
  initU : u 0 = u0
  /-- Consistent auxiliary-variable initialization $s^0 = E_{1h}(u_0)$. -/
  initS : s 0 = discretePotentialEnergy L M F u0
  /-- Stepwise `sESAV1` recurrence for all $n \in \mathbb{N}$. -/
  step : ∀ n : ℕ, IsSESAV1Step L ε κ τ M F f (u n) (s n) (u (n + 1)) (s (n + 1))

/-- Canonical `sESAV1` rollout sequence $(u^n, s^n)$ defined recursively from `u0` via
`sESAV1Step`. -/
@[expose]
noncomputable def sESAV1Seq (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) : ℕ → (ZMod M × ZMod M → ℝ) × ℝ
  | 0 => (u0, discretePotentialEnergy L M F u0)
  | n + 1 => sESAV1Step L ε κ τ M F f
      (sESAV1Seq L ε κ τ M F f u0 n).1 (sESAV1Seq L ε κ τ M F f u0 n).2

@[simp, grind =] theorem sESAV1Seq_zero (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) :
    sESAV1Seq L ε κ τ M F f u0 0 = (u0, discretePotentialEnergy L M F u0) := rfl

@[simp, grind =] theorem sESAV1Seq_succ (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (n : ℕ) :
    sESAV1Seq L ε κ τ M F f u0 (n + 1) = sESAV1Step L ε κ τ M F f
      (sESAV1Seq L ε κ τ M F f u0 n).1 (sESAV1Seq L ε κ τ M F f u0 n).2 := rfl

/-- For $0 < L$, $0 \le \kappa$, and $0 < \tau$, `sESAV1Seq` forms an `IsSESAV1Rollout`. -/
theorem isSESAV1Rollout_sESAV1Seq {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    IsSESAV1Rollout L ε κ τ M F f u0
      (fun n ↦ (sESAV1Seq L ε κ τ M F f u0 n).1) (fun n ↦ (sESAV1Seq L ε κ τ M F f u0 n).2) :=
  ⟨rfl, rfl, fun n ↦ sESAV1Step_spec F f
    (sESAV1Seq L ε κ τ M F f u0 n).1 (sESAV1Seq L ε κ τ M F f u0 n).2 hL hκ hτ⟩

/-- Uniqueness of `IsSESAV1Rollout` for $0 < L$, $0 \le \kappa$, and $0 < \tau$. -/
theorem isSESAV1Rollout_eq {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s) (n : ℕ) :
    (u n, s n) = sESAV1Seq L ε κ τ M F f u0 n := by
  induction n with
  | zero => simp [hroll.initU, hroll.initS]
  | succ n ih =>
    have hst := hroll.step n
    rw [show u n = (sESAV1Seq L ε κ τ M F f u0 n).1 from congrArg Prod.fst ih,
      show s n = (sESAV1Seq L ε κ τ M F f u0 n).2 from congrArg Prod.snd ih] at hst
    exact sESAV1Step_eq hL hκ hτ hst

/-- **Existence and uniqueness of the `sESAV1` rollout** from any initial grid state `u0` when
$0 < L$, $0 \le \kappa$, and $0 < \tau$. -/
theorem existsUnique_isSESAV1Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M] (F f : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    ∃! seq : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      IsSESAV1Rollout L ε κ τ M F f u0 seq.1 seq.2 := by
  refine ⟨(fun n ↦ (sESAV1Seq L ε κ τ M F f u0 n).1, fun n ↦ (sESAV1Seq L ε κ τ M F f u0 n).2),
    isSESAV1Rollout_sESAV1Seq F f u0 hL hκ hτ, fun ⟨u, s⟩ hroll ↦ ?_⟩
  exact Prod.ext (funext fun n ↦ congrArg Prod.fst (isSESAV1Rollout_eq hL hκ hτ hroll n))
    (funext fun n ↦ congrArg Prod.snd (isSESAV1Rollout_eq hL hκ hτ hroll n))

/-- **Equivalence with unstabilized `ESAV1` at $\kappa = 0$**: under the change of variables
$r^n = \exp(s^n)$ and $r^{n+1} = \exp(s^{n+1})$ (so $s^n = \ln r^n$), `IsSESAV1Step` with
$\kappa = 0$ is equivalent to the unstabilized first-order `ESAV1` system. -/
theorem isSESAV1Step_zero_iff_esav1 {L ε τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ} :
    IsSESAV1Step L ε 0 τ M F f uCurr sCurr uNext sNext ↔
      discreteTimeDiff τ uNext uCurr =
        ε ^ 2 • discreteLaplacian L M uNext +
          (Real.exp sCurr / Real.exp (discreteSplitPotentialEnergy L M 0 F uCurr)) •
            (fun p ↦ f (uCurr p)) ∧
      (Real.log (Real.exp sNext) - Real.log (Real.exp sCurr)) / τ =
        -(Real.exp sCurr / Real.exp (discreteSplitPotentialEnergy L M 0 F uCurr)) *
          discreteInner L M (fun p ↦ f (uCurr p)) (discreteTimeDiff τ uNext uCurr) := by
  have hsplit : discreteSplitPotentialEnergy L M 0 F uCurr =
      discretePotentialEnergy L M F uCurr := by
    rw [discreteSplitPotentialEnergy_def, discretePotentialEnergy_def]; congr 1; ext p; ring
  rw [hsplit, ← savWeight_def, Real.log_exp, Real.log_exp]
  exact ⟨fun ⟨hu, hs⟩ ↦ ⟨by simpa only [zero_mul, zero_smul, sub_zero] using hu, hs⟩,
    fun ⟨hu, hs⟩ ↦ ⟨by simpa only [zero_mul, zero_smul, sub_zero] using hu, hs⟩⟩

end SESAV1Scheme

/-! ### 4. Modified-Energy Dissipation Law and Discrete Maximum Bound Principle -/

section EnergyDissipationAndMBP

/-- **Exact single-step modified-energy dissipation identity for `sESAV1`**: for any $\tau > 0$,
$$\widehat{E}_h(u^{n+1}, s^{n+1}) - \widehat{E}_h(u^n, s^n)
  = -\bigl(\tau^{-1} + \kappa g(u^n, s^n)\bigr) \|u^{n+1} - u^n\|^2
    - \frac{\varepsilon^2}{2} \|\nabla_h (u^{n+1} - u^n)\|^2.$$ -/
theorem savModifiedEnergy_sub_of_isSESAV1Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ}
    {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ} (hτ : 0 < τ)
    (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    savModifiedEnergy L M ε uNext sNext - savModifiedEnergy L M ε uCurr sCurr =
      -(τ⁻¹ + κ * savWeight L M F uCurr sCurr) * (discreteL2Norm L M (uNext - uCurr)) ^ 2 -
        (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))) ^ 2 := by
  obtain ⟨_, hs⟩ := (isSESAV1Step_iff_var hτ).mp hstep
  have hinner := congrArg (fun v ↦ discreteInner L M v (uNext - uCurr)) hstep.eqU
  rw [discreteTimeDiff_def, discreteInner_smul_left, discreteInner_self_eq_sq,
    discreteInner_sub_left, discreteInner_add_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left, discreteInner_self_eq_sq,
    discreteInner_discreteLaplacian_sub] at hinner
  rw [savModifiedEnergy_def, savModifiedEnergy_def, hs]; linarith

/-- **Unconditional modified-energy dissipation of `sESAV1` (single step)**: for any
$\kappa \ge 0$ and $\tau > 0$, $\widehat{E}_h(u^{n+1}, s^{n+1}) \le \widehat{E}_h(u^n, s^n)$. -/
theorem savModifiedEnergy_le_of_isSESAV1Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    savModifiedEnergy L M ε uNext sNext ≤ savModifiedEnergy L M ε uCurr sCurr := by
  have hsub := savModifiedEnergy_sub_of_isSESAV1Step hτ hstep
  have ha : 0 ≤ τ⁻¹ + κ * savWeight L M F uCurr sCurr :=
    add_nonneg (inv_nonneg.mpr hτ.le) (mul_nonneg hκ (savWeight_pos L M F uCurr sCurr).le)
  linarith [mul_nonneg ha (sq_nonneg (discreteL2Norm L M (uNext - uCurr))),
    mul_nonneg (div_nonneg (sq_nonneg ε) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))))]

/-- **Unconditional modified-energy dissipation along any `sESAV1` rollout**: for $\kappa \ge 0$
and $\tau > 0$, $n \mapsto \widehat{E}_h(u^n, s^n)$ is antitone on $\mathbb{N}$. -/
theorem savModifiedEnergy_antitone_of_isSESAV1Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s) :
    Antitone (fun n ↦ savModifiedEnergy L M ε (u n) (s n)) :=
  antitone_nat_of_succ_le fun n ↦ savModifiedEnergy_le_of_isSESAV1Step hκ hτ (hroll.step n)

/-- **Uniform upper bound on the auxiliary variable $s^n$**: for any $\kappa \ge 0$ and
$\tau > 0$, every `sESAV1` rollout satisfies $s^n \le E_h(u_0)$ for all $n \in \mathbb{N}$. -/
theorem s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s) (n : ℕ) :
    s n ≤ discreteAllenCahnEnergy L M ε F u0 := by
  have hanti : savModifiedEnergy L M ε (u n) (s n) ≤ savModifiedEnergy L M ε (u 0) (s 0) :=
    savModifiedEnergy_antitone_of_isSESAV1Rollout hκ hτ hroll (Nat.zero_le n)
  rw [hroll.initU, hroll.initS, savModifiedEnergy_discretePotentialEnergy] at hanti
  exact (le_savModifiedEnergy L M ε (u n) (s n)).trans hanti

/-- **Generalized single-step discrete MBP for `sESAV1`**: if $0 < L$, $0 \le \kappa$, $0 < \tau$,
$f$ satisfies $f(\beta) \le 0 \le f(-\beta)$ and is $C^1$ at every point of $[-\beta, \beta]$,
$(\tau g(u^n, s^n))^{-1} + \kappa \ge \|f'\|_{C[-\beta, \beta]}$, and $\|u^n\|_\infty \le \beta$,
then $\|u^{n+1}\|_\infty \le \beta$. -/
theorem norm_uNext_le_of_isSESAV1Step_of_inv_dt_cond
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hstab : (τ * savWeight L M F uCurr sCurr)⁻¹ + κ ≥ derivSupNorm β f)
    (huCurr : ‖uCurr‖ ≤ β) (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    ‖uNext‖ ≤ β := by
  rw [show uNext = (sESAV1Step L ε κ τ M F f uCurr sCurr).1 from
    congrArg Prod.fst (sESAV1Step_eq hL hκ hτ hstep), sESAV1Step_fst]
  let g := savWeight L M F uCurr sCurr
  have hg : 0 < g := savWeight_pos L M F uCurr sCurr
  let a := τ⁻¹ + κ * g
  have ha : 0 < a := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ) (mul_nonneg hκ hg.le)
  let rhs : ZMod M × ZMod M → ℝ := τ⁻¹ • uCurr + g • (fun p ↦ f (uCurr p)) + (κ * g) • uCurr
  have hrhs : ‖rhs‖ ≤ a * β := norm_grid_le_iff.mpr fun p ↦ by
    have hpt := abs_inv_dt_add_weight_reaction_le hmbp hf_reg hτ hg hstab
      (abs_le.mp ((abs_apply_le_norm uCurr p).trans huCurr))
    exact (by simp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring :
      rhs p = τ⁻¹ * uCurr p + g * (f (uCurr p) + κ * uCurr p)) ▸ hpt
  calc ‖(a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          ε ^ 2 • discreteLaplacianMatrix L M)⁻¹ *ᵥ rhs‖
      ≤ a⁻¹ * ‖rhs‖ :=
        norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_mulVec_le hL ha (sq_nonneg ε) rhs
    _ ≤ a⁻¹ * (a * β) := mul_le_mul_of_nonneg_left hrhs (inv_nonneg.mpr ha.le)
    _ = β := inv_mul_cancel_left₀ ha.ne' β

/-- **Generalized rollout discrete MBP for `sESAV1`** under the step-wise condition
$(\tau g(u^n, s^n))^{-1} + \kappa \ge \|f'\|_{C[-\beta, \beta]}$. -/
theorem norm_le_of_isSESAV1Rollout_of_inv_dt_cond
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hstab : ∀ n : ℕ, (τ * savWeight L M F (u n) (s n))⁻¹ + κ ≥ derivSupNorm β f)
    (hu0 : ‖u0‖ ≤ β) (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s) (n : ℕ) : ‖u n‖ ≤ β := by
  induction n with
  | zero => rwa [hroll.initU]
  | succ n ih =>
    exact norm_uNext_le_of_isSESAV1Step_of_inv_dt_cond hL hκ hτ hmbp hf_reg
      (hstab n) ih (hroll.step n)

/-- **Unstabilized ($\kappa = 0$) discrete MBP under time-step constraint**: when $\kappa = 0$ and
$\tau g(u^n, s^n) \|f'\|_{C[-\beta, \beta]} \le 1$ for all $n$, the `sESAV1` rollout preserves
$\|u^n\|_\infty \le \beta$ for all $n \in \mathbb{N}$. -/
theorem norm_le_of_isSESAV1Rollout_zero_stab
    {L ε β τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hdt : ∀ n : ℕ, τ * savWeight L M F (u n) (s n) * derivSupNorm β f ≤ 1)
    (hu0 : ‖u0‖ ≤ β) (hroll : IsSESAV1Rollout L ε 0 τ M F f u0 u s) (n : ℕ) : ‖u n‖ ≤ β := by
  refine norm_le_of_isSESAV1Rollout_of_inv_dt_cond hL le_rfl hτ hmbp hf_reg (fun k ↦ ?_)
    hu0 hroll n
  rw [add_zero]
  have hpos : 0 < τ * savWeight L M F (u k) (s k) :=
    mul_pos hτ (savWeight_pos L M F (u k) (s k))
  exact le_of_mul_le_mul_left
    (by rw [mul_inv_cancel₀ hpos.ne']; linarith [hdt k]) hpos

/-- **Unconditional single-step discrete MBP for `sESAV1`**: if $0 < L$, $0 < \tau$, $f$ satisfies
$f(\beta) \le 0 \le f(-\beta)$ and is $C^1$ at every point of $[-\beta, \beta]$,
$\|f'\|_{C[-\beta, \beta]} \le \kappa$, and $\|u^n\|_\infty \le \beta$, then
$\|u^{n+1}\|_\infty \le \beta$. -/
theorem norm_uNext_le_of_isSESAV1Step
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (huCurr : ‖uCurr‖ ≤ β) (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    ‖uNext‖ ≤ β := by
  have hpos : 0 ≤ (τ * savWeight L M F uCurr sCurr)⁻¹ :=
    inv_nonneg.mpr (mul_pos hτ (savWeight_pos L M F uCurr sCurr)).le
  exact norm_uNext_le_of_isSESAV1Step_of_inv_dt_cond hL ((derivSupNorm_nonneg β f).trans hκ)
    hτ hmbp hf_reg (by linarith) huCurr hstep

/-- **Unconditional discrete maximum bound principle for `sESAV1`**: for any $0 < L$, $0 < \tau$,
$f$ satisfying $f(\beta) \le 0 \le f(-\beta)$ and $C^1$ at every point of $[-\beta, \beta]$, and
$\kappa \ge \|f'\|_{C[-\beta, \beta]}$, if $\|u_0\|_\infty \le \beta$, then
$\|u^n\|_\infty \le \beta$ for all $n \in \mathbb{N}$. -/
theorem norm_le_of_isSESAV1Rollout
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s) (n : ℕ) : ‖u n‖ ≤ β := by
  induction n with
  | zero => rwa [hroll.initU]
  | succ n ih => exact norm_uNext_le_of_isSESAV1Step hL hτ hmbp hf_reg hκ ih (hroll.step n)

end EnergyDissipationAndMBP

end Papers.arxiv_2203_06829
