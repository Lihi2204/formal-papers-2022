module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2204_05740.FredholmTikhonov

/-!
# Morozov Discrepancy Principle and Asymptotic Convergence for General-Form Tikhonov

Formalization of the Morozov discrepancy principle for general-form Tikhonov regularization and
zero-noise asymptotic convergence to the `L`-minimal-norm solution from Section 1 of Thomas Mach,
Lothar Reichel, and Marc Van Barel, *Adaptive cross approximation for Tikhonov regularization in
general form*, `arXiv:2204.05740v1`. All results are proved under standard Lean axioms.

## Main declarations

- **Regularization path continuity and monotonicity**:
  `Papers.arxiv_2204_05740.continuousOn_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.ofLp_acaTikhonovSol_eq_genTikhonovSol_inv`,
  `Papers.arxiv_2204_05740.antitoneOn_regNorm_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.monotoneOn_residualNorm_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.strictMonoOn_residualNorm_acaTikhonovSol_iff`.
- **Endpoint limits and unique solvability of the general-form discrepancy equation**:
  `Papers.arxiv_2204_05740.tendsto_residualNorm_acaTikhonovSol_zero`,
  `Papers.arxiv_2204_05740.exists_ker_min_and_tendsto_acaTikhonovSol_atTop`,
  `Papers.arxiv_2204_05740.exists_ker_min_and_tendsto_residualNorm_atTop`,
  `Papers.arxiv_2204_05740.existsUnique_discrepancy_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.existsUnique_discrepancy_acaTikhonovSol_iff`,
  `Papers.arxiv_2204_05740.existsUnique_discrepancy_acaTikhonovSol_one`,
  `Papers.arxiv_2204_05740.existsUnique_discrepancy_of_noisy_consistent`.
- **`L`-minimal-norm exact solution and asymptotic convergence as `δ → 0⁺`**:
  `Papers.arxiv_2204_05740.IsLMinimalNormSol`,
  `Papers.arxiv_2204_05740.existsUnique_isLMinimalNormSol`,
  `Papers.arxiv_2204_05740.isLMinimalNormSol_one_pinv`,
  `Papers.arxiv_2204_05740.tendsto_acaTikhonovSol_of_discrepancy`,
  `Papers.arxiv_2204_05740.tendsto_acaTikhonovSol_one_of_discrepancy`.

## Source correspondence

- `paper15.tex`, Section 1 (, lines 183–188 and
  214–233, `\eqref{tiksol}`, `\eqref{exsys}`, `\eqref{discrp}`):
  - Regularization path continuity, monotonicity, and strict monotonicity characterization:
    `Papers.arxiv_2204_05740.continuousOn_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.ofLp_acaTikhonovSol_eq_genTikhonovSol_inv`,
    `Papers.arxiv_2204_05740.antitoneOn_regNorm_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.monotoneOn_residualNorm_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.strictMonoOn_residualNorm_acaTikhonovSol_iff`.
  - Discrepancy endpoint limits and unique parameter determination (`\eqref{exsys}`,
    `\eqref{discrp}`, lines 214–228):
    `Papers.arxiv_2204_05740.tendsto_residualNorm_acaTikhonovSol_zero`,
    `Papers.arxiv_2204_05740.exists_ker_min_and_tendsto_acaTikhonovSol_atTop`,
    `Papers.arxiv_2204_05740.exists_ker_min_and_tendsto_residualNorm_atTop`,
    `Papers.arxiv_2204_05740.existsUnique_discrepancy_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.existsUnique_discrepancy_acaTikhonovSol_iff`,
    `Papers.arxiv_2204_05740.existsUnique_discrepancy_acaTikhonovSol_one`,
    `Papers.arxiv_2204_05740.existsUnique_discrepancy_of_noisy_consistent`.
  - Zero-noise convergence to the minimal-norm solution (`lines 228–230`):
    `Papers.arxiv_2204_05740.IsLMinimalNormSol`,
    `Papers.arxiv_2204_05740.isLMinimalNormSol_def`,
    `Papers.arxiv_2204_05740.isLMinimalNormSol_iff`,
    `Papers.arxiv_2204_05740.isLMinimalNormSol_zero_rhs`,
    `Papers.arxiv_2204_05740.existsUnique_isLMinimalNormSol`,
    `Papers.arxiv_2204_05740.isLMinimalNormSol_one_pinv`,
    `Papers.arxiv_2204_05740.tendsto_acaTikhonovSol_of_discrepancy`,
    `Papers.arxiv_2204_05740.tendsto_acaTikhonovSol_one_of_discrepancy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Filter Set Matrix
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def)
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Private Euclidean, coercivity, and ultrafilter compactness helpers -/

section Helpers

private lemma norm_sq_eq_vecL2NormSq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 = vecL2NormSq u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma exists_euclidean_coercivity {m n p : Type*} [Fintype m] [Fintype p]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ n,
      c * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 + ‖L.toEuclideanLin x‖ ^ 2 := by
  obtain ⟨c, hc, hcoer⟩ := exists_coercivity_const_of_hasJointTrivialKernel hker zero_lt_one
  refine ⟨c, hc, fun x ↦ ?_⟩
  have hx := hcoer x.ofLp; rw [one_mul] at hx
  simpa only [norm_sq_eq_vecL2NormSq, toLpLin_apply, WithLp.ofLp_toLp] using hx

private lemma tendsto_of_eventually_norm_le {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {l : Filter ι} {f : ι → E} {xStar : E} {R : ℝ} (hbdd : ∀ᶠ i in l, ‖f i‖ ≤ R)
    (huniq : ∀ (u : Ultrafilter ι) (y : E), ↑u ≤ l → Tendsto f u (𝓝 y) → y = xStar) :
    Tendsto f l (𝓝 xStar) := by
  rw [tendsto_iff_ultrafilter]; intro u hu
  have hmem : Metric.closedBall (0 : E) R ∈ u.map f := by
    rw [Ultrafilter.mem_map]; refine hu (hbdd.mono fun i hi ↦ ?_)
    rwa [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : E) R).ultrafilter_le_nhds' (u.map f) hmem
  have hy_tend : Tendsto f u (𝓝 y) := hy
  rwa [huniq u y hu hy_tend] at hy

private lemma norm_one_sub_mul_pinv_eq_residual {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (g : EuclideanSpace ℝ m) :
    ‖(1 - A * A.pinv).toEuclideanLin g‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin g) - g‖ := by
  have hvec : A.toEuclideanLin (A.pinv.toEuclideanLin g) - g =
      -((1 - A * A.pinv).toEuclideanLin g) := by
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      ← LinearMap.comp_apply, ← toLpLin_mul_same]; abel
  rw [hvec, norm_neg]

private lemma residualNorm_le_of_ker {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ)
    {z : EuclideanSpace ℝ n} (hz : L.toEuclideanLin z = 0) :
    ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ ≤ ‖A.toEuclideanLin z - g‖ := by
  have hmin := isMinOn_univ_iff.mp (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g) z
  rw [acaTikhonovObj_def, acaTikhonovObj_def, hz, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero] at hmin
  have hnn := mul_nonneg hμ.le (sq_nonneg ‖L.toEuclideanLin (acaTikhonovSol A L g μ)‖)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma residualNorm_pinv_le {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) :
    ‖(1 - A * A.pinv).toEuclideanLin g‖ ≤ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ := by
  rw [norm_one_sub_mul_pinv_eq_residual]; exact isLeastSquaresSol_pinv A g (acaTikhonovSol A L g μ)

end Helpers

/-! ### 2. Regularization path continuity and monotonicity on `(0, ∞)` -/

section RegularizationPath

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Continuity of the general-form Tikhonov regularization path**: under
`HasJointTrivialKernel A L`, `μ ↦ acaTikhonovSol A L g μ` is continuous on `(0, ∞)`. -/
theorem continuousOn_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    ContinuousOn (fun μ : ℝ ↦ acaTikhonovSol A L g μ) (Set.Ioi 0) := by
  have hfun : (fun μ : ℝ ↦ acaTikhonovSol A L g μ) =
      (WithLp.toLp 2) ∘ (fun μ : ℝ ↦ genTikhonovSol L A 0 g.ofLp μ) := by
    ext μ j; exact congrFun (ofLp_acaTikhonovSol_eq_genTikhonovSol A L g μ) j
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp_continuousOn
    (continuousOn_genTikhonovSol hker.symm 0 g.ofLp)

/-- **Reciprocal-parameter bridge**: under `HasJointTrivialKernel A L` and `0 < μ`, the Euclidean
Tikhonov solution `acaTikhonovSol A L g μ` minimizing `‖A x - g‖² + μ ‖L x‖²` equals
`genTikhonovSol A L g.ofLp 0 μ⁻¹` minimizing `(μ⁻¹ / 2) ‖A x - g‖² + (1 / 2) ‖L x‖²`. -/
theorem ofLp_acaTikhonovSol_eq_genTikhonovSol_inv {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    (acaTikhonovSol A L g μ).ofLp = genTikhonovSol A L g.ofLp 0 μ⁻¹ := by
  have hscale : ∀ x : EuclideanSpace ℝ n,
      acaTikhonovObj A L g μ x = 2 * μ * genTikhonovObj A L g.ofLp 0 μ⁻¹ x.ofLp := fun x ↦ by
    rw [acaTikhonovObj_def, genTikhonovObj_def, norm_sq_eq_vecL2NormSq, norm_sq_eq_vecL2NormSq]
    simp only [toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp, sub_zero]; field_simp [hμ.ne']
  have hmin_aca := isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g
  have hmin_gen : IsMinOn (genTikhonovObj A L g.ofLp 0 μ⁻¹) Set.univ
      (acaTikhonovSol A L g μ).ofLp := by
    rw [isMinOn_univ_iff] at hmin_aca ⊢; intro v
    have hv := hmin_aca (WithLp.toLp 2 v)
    rw [hscale, hscale, WithLp.ofLp_toLp] at hv
    exact le_of_mul_le_mul_left hv (by positivity : 0 < 2 * μ)
  exact (isMinOn_genTikhonovObj_iff_eq_sol hker (inv_pos.mpr hμ) g.ofLp 0 _).mp hmin_gen

/-- **Antitonicity of the seminorm penalty**: under `HasJointTrivialKernel A L`,
`μ ↦ ‖L (acaTikhonovSol A L g μ)‖` is antitone on `(0, ∞)`. -/
theorem antitoneOn_regNorm_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    AntitoneOn (fun μ : ℝ ↦ ‖L.toEuclideanLin (acaTikhonovSol A L g μ)‖) (Set.Ioi 0) := by
  let F : EuclideanSpace ℝ n → ℝ := fun x ↦ ‖L.toEuclideanLin x‖ ^ 2
  let G : EuclideanSpace ℝ n → ℝ := fun x ↦ ‖A.toEuclideanLin x - g‖ ^ 2
  have hmin : ∀ μ ∈ Set.Ioi (0 : ℝ),
      IsMinOn (fun x ↦ μ * F x + G x) Set.univ (acaTikhonovSol A L g μ) := fun μ hμ ↦ by
    have hobj : (fun x ↦ μ * F x + G x) = acaTikhonovObj A L g μ := by
      ext x; rw [acaTikhonovObj_def, add_comm]
    rw [hobj]; exact isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g
  have hanti_sq := antitoneOn_of_isMinOn_weighted_add F G hmin
  exact fun _ hμ₁ _ hμ₂ hle ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hanti_sq hμ₁ hμ₂ hle)

/-- **Monotonicity of the discrepancy residual norm**: under `HasJointTrivialKernel A L`,
`μ ↦ ‖A (acaTikhonovSol A L g μ) - g‖` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_residualNorm_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    MonotoneOn (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖) (Set.Ioi 0) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  have hμ₁_pos : 0 < μ₁ := hμ₁
  have hreg_le : ‖L.toEuclideanLin (acaTikhonovSol A L g μ₂)‖ ^ 2 ≤
      ‖L.toEuclideanLin (acaTikhonovSol A L g μ₁)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (antitoneOn_regNorm_acaTikhonovSol hker g hμ₁ hμ₂ hle) 2
  have hopt := isMinOn_univ_iff.mp (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ₁_pos g)
    (acaTikhonovSol A L g μ₂)
  rw [acaTikhonovObj_def, acaTikhonovObj_def] at hopt
  have hmul_le : μ₁ * ‖L.toEuclideanLin (acaTikhonovSol A L g μ₂)‖ ^ 2 ≤
      μ₁ * ‖L.toEuclideanLin (acaTikhonovSol A L g μ₁)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hreg_le hμ₁_pos.le
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Exact strict monotonicity characterization of the discrepancy curve**: under
`HasJointTrivialKernel A L`, `μ ↦ ‖A (acaTikhonovSol A L g μ) - g‖` is strictly increasing on
`(0, ∞)` if and only if no normal-equation least-squares solution of `A x ≈ g` lies in `ker L`. -/
theorem strictMonoOn_residualNorm_acaTikhonovSol_iff {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    StrictMonoOn (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖) (Set.Ioi 0) ↔
      ¬ ∃ x : EuclideanSpace ℝ n,
        Aᵀ.toEuclideanLin (A.toEuclideanLin x - g) = 0 ∧ L.toEuclideanLin x = 0 := by
  let φ : ℝ → ℝ := fun t ↦ vecL2NormSq (A *ᵥ genTikhonovSol A L g.ofLp 0 t - g.ofLp)
  have hsq_eq : ∀ {μ : ℝ}, 0 < μ →
      ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ ^ 2 = φ μ⁻¹ := fun hμ ↦ by
    rw [norm_sq_eq_vecL2NormSq]
    simp only [φ, toLpLin_apply, WithLp.ofLp_sub,
      ofLp_acaTikhonovSol_eq_genTikhonovSol_inv hker g hμ]
  have hmono_iff :
      StrictMonoOn (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖) (Set.Ioi 0) ↔
        StrictAntiOn φ (Set.Ioi 0) := by
    refine ⟨fun hmono t₁ ht₁ t₂ ht₂ hlt ↦ ?_, fun hanti μ₁ hμ₁ μ₂ hμ₂ hlt ↦ ?_⟩
    · have ht₁_pos : 0 < t₁ := ht₁
      have ht₂_pos : 0 < t₂ := ht₂
      have hinv_lt : t₂⁻¹ < t₁⁻¹ := (inv_lt_inv₀ ht₂_pos ht₁_pos).mpr hlt
      have hres_lt := hmono (Set.mem_Ioi.mpr (inv_pos.mpr ht₂_pos))
        (Set.mem_Ioi.mpr (inv_pos.mpr ht₁_pos)) hinv_lt
      have hsq_lt : ‖A.toEuclideanLin (acaTikhonovSol A L g t₂⁻¹) - g‖ ^ 2 <
          ‖A.toEuclideanLin (acaTikhonovSol A L g t₁⁻¹) - g‖ ^ 2 :=
        pow_lt_pow_left₀ hres_lt (norm_nonneg _) two_ne_zero
      rw [hsq_eq (inv_pos.mpr ht₂_pos), hsq_eq (inv_pos.mpr ht₁_pos), inv_inv, inv_inv] at hsq_lt
      exact hsq_lt
    · have hμ₁_pos : 0 < μ₁ := hμ₁
      have hμ₂_pos : 0 < μ₂ := hμ₂
      have hinv_lt : μ₂⁻¹ < μ₁⁻¹ := (inv_lt_inv₀ hμ₂_pos hμ₁_pos).mpr hlt
      have hφ_lt : φ μ₁⁻¹ < φ μ₂⁻¹ :=
        hanti (Set.mem_Ioi.mpr (inv_pos.mpr hμ₂_pos))
          (Set.mem_Ioi.mpr (inv_pos.mpr hμ₁_pos)) hinv_lt
      rw [← hsq_eq hμ₁_pos, ← hsq_eq hμ₂_pos] at hφ_lt
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hφ_lt
  rw [hmono_iff, strictAntiOn_residualNormSq_genTikhonovSol_zero_iff hker g.ofLp]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨v, hAv, hLv⟩
    refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hAv
    · apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hLv
  · rintro ⟨x, hAx, hLx⟩
    refine ⟨x.ofLp, ?_, ?_⟩
    · simpa only [toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_zero] using congrArg WithLp.ofLp hAx
    · simpa only [toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hLx

end RegularizationPath

/-! ### 3. Endpoint limits (`μ → 0⁺` and `μ → +∞`) and unique discrepancy solvability -/

section EndpointLimitsAndSolvability

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Zero-regularization residual limit (`μ → 0⁺`)**: under `HasJointTrivialKernel A L`, the
Tikhonov residual norm `‖A (acaTikhonovSol A L g μ) - g‖` converges as `μ → 0⁺` to the minimum
least-squares residual norm `‖(1 - A * A.pinv) g‖`. -/
theorem tendsto_residualNorm_acaTikhonovSol_zero {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    Tendsto (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖)
      (𝓝[>] 0) (𝓝 ‖(1 - A * A.pinv).toEuclideanLin g‖) := by
  let x₀ : EuclideanSpace ℝ n := A.pinv.toEuclideanLin g
  let r₀ : ℝ := ‖(1 - A * A.pinv).toEuclideanLin g‖
  have hx₀_sq : ‖A.toEuclideanLin x₀ - g‖ ^ 2 = r₀ ^ 2 := by
    dsimp only [x₀, r₀]
    rw [norm_one_sub_mul_pinv_eq_residual]
  have hup_tend : Tendsto (fun μ : ℝ ↦ r₀ ^ 2 + μ * ‖L.toEuclideanLin x₀‖ ^ 2)
      (𝓝[>] 0) (𝓝 (r₀ ^ 2)) := by
    have hcont : Continuous (fun μ : ℝ ↦ r₀ ^ 2 + μ * ‖L.toEuclideanLin x₀‖ ^ 2) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsq_tend : Tendsto (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ ^ 2)
      (𝓝[>] 0) (𝓝 (r₀ ^ 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun μ _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (residualNorm_pinv_le A L g μ) 2
    · refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun μ hμ ↦ ?_)
      have hμ_pos : 0 < μ := hμ
      have hopt := isMinOn_univ_iff.mp (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ_pos g) x₀
      rw [acaTikhonovObj_def, acaTikhonovObj_def, hx₀_sq] at hopt
      have hnn : 0 ≤ μ * ‖L.toEuclideanLin (acaTikhonovSol A L g μ)‖ ^ 2 :=
        mul_nonneg hμ_pos.le (sq_nonneg _)
      linarith
  have hsqrt := (Real.continuous_sqrt.tendsto (r₀ ^ 2)).comp hsq_tend
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ r₀)] using hsqrt

/-- **Infinite-regularization limit (`μ → +∞`) of `acaTikhonovSol`**: under
`HasJointTrivialKernel A L`, there exists a unique least-squares minimizer `xInf` restricted to
`ker L`, and `acaTikhonovSol A L g μ` converges to `xInf` as `μ → +∞`. -/
theorem exists_ker_min_and_tendsto_acaTikhonovSol_atTop {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    ∃ xInf : EuclideanSpace ℝ n,
      L.toEuclideanLin xInf = 0 ∧
      (∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
        ‖A.toEuclideanLin xInf - g‖ ≤ ‖A.toEuclideanLin z - g‖) ∧
      Tendsto (fun μ : ℝ ↦ acaTikhonovSol A L g μ) atTop (𝓝 xInf) := by
  let K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker L.toEuclideanLin
  let W : Submodule ℝ (EuclideanSpace ℝ m) := K.map A.toEuclideanLin
  have hW_complete : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨xInf, hxInf_K, hxInf_A⟩ := W.starProjection_apply_mem g
  have hxInf_L : L.toEuclideanLin xInf = 0 := hxInf_K
  have hpyth : ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
      ‖A.toEuclideanLin z - g‖ ^ 2 =
        ‖A.toEuclideanLin (z - xInf)‖ ^ 2 + ‖A.toEuclideanLin xInf - g‖ ^ 2 := by
    intro z hz
    have hmem : A.toEuclideanLin (z - xInf) ∈ W :=
      ⟨z - xInf, K.sub_mem hz hxInf_K, rfl⟩
    have horth0 := W.starProjection_inner_eq_zero g (A.toEuclideanLin (z - xInf)) hmem
    rw [← hxInf_A] at horth0
    have horth : ⟪A.toEuclideanLin (z - xInf), A.toEuclideanLin xInf - g⟫_ℝ = 0 := by
      have hneg : A.toEuclideanLin xInf - g = -(g - A.toEuclideanLin xInf) := by abel
      rw [hneg, inner_neg_right, real_inner_comm, horth0, neg_zero]
    have hsplit : A.toEuclideanLin z - g =
        A.toEuclideanLin (z - xInf) + (A.toEuclideanLin xInf - g) := by
      rw [map_sub]
      abel
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  have hxInf_min : ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
      ‖A.toEuclideanLin xInf - g‖ ≤ ‖A.toEuclideanLin z - g‖ := fun z hz ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hpyth z hz]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hxInf_uniq : ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
      ‖A.toEuclideanLin z - g‖ ≤ ‖A.toEuclideanLin xInf - g‖ → z = xInf := by
    intro z hz hle
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hpyth z hz] at hsq_le
    have hAz0 : ‖A.toEuclideanLin (z - xInf)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hA_mul : A *ᵥ (z - xInf).ofLp = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hAz0))
    have hL_diff : L.toEuclideanLin (z - xInf) = 0 := by rw [map_sub, hz, hxInf_L, sub_self]
    have hL_mul : L *ᵥ (z - xInf).ofLp = 0 := congrArg WithLp.ofLp hL_diff
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (hker _ hA_mul hL_mul))
  obtain ⟨c, hc, hcoer⟩ := exists_euclidean_coercivity hker
  let M : ℝ := ‖A.toEuclideanLin xInf - g‖ + ‖g‖
  let R : ℝ := Real.sqrt ((M ^ 2 + ‖A.toEuclideanLin xInf - g‖ ^ 2) / c)
  have hbdd : ∀ᶠ μ : ℝ in atTop, ‖acaTikhonovSol A L g μ‖ ≤ R := by
    refine (eventually_ge_atTop (1 : ℝ)).mono fun μ hμ1 ↦ ?_
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
    set x_μ := acaTikhonovSol A L g μ
    have hopt := isMinOn_univ_iff.mp (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ_pos g) xInf
    rw [acaTikhonovObj_def, acaTikhonovObj_def, hxInf_L, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero] at hopt
    have hres_le : ‖A.toEuclideanLin x_μ - g‖ ≤ ‖A.toEuclideanLin xInf - g‖ :=
      residualNorm_le_of_ker hker g hμ_pos hxInf_L
    have hAx_le : ‖A.toEuclideanLin x_μ‖ ≤ M := by
      calc ‖A.toEuclideanLin x_μ‖
          = ‖(A.toEuclideanLin x_μ - g) + g‖ := by abel_nf
        _ ≤ ‖A.toEuclideanLin x_μ - g‖ + ‖g‖ := norm_add_le _ _
        _ ≤ ‖A.toEuclideanLin xInf - g‖ + ‖g‖ := by linarith
    have hLx_sq : ‖L.toEuclideanLin x_μ‖ ^ 2 ≤ ‖A.toEuclideanLin xInf - g‖ ^ 2 := by
      have h1 : 1 * ‖L.toEuclideanLin x_μ‖ ^ 2 ≤ μ * ‖L.toEuclideanLin x_μ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hμ1 (sq_nonneg _)
      have h2 : 0 ≤ ‖A.toEuclideanLin x_μ - g‖ ^ 2 := sq_nonneg _
      linarith
    have hcx : c * ‖x_μ‖ ^ 2 ≤ M ^ 2 + ‖A.toEuclideanLin xInf - g‖ ^ 2 :=
      (hcoer x_μ).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hAx_le 2) hLx_sq)
    have hx_sq : ‖x_μ‖ ^ 2 ≤ (M ^ 2 + ‖A.toEuclideanLin xInf - g‖ ^ 2) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    simpa only [R, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hx_sq
  have htend : Tendsto (fun μ : ℝ ↦ acaTikhonovSol A L g μ) atTop (𝓝 xInf) := by
    refine tendsto_of_eventually_norm_le hbdd fun u y hu hy ↦ ?_
    have hL_cont : Continuous (fun x : EuclideanSpace ℝ n ↦ ‖L.toEuclideanLin x‖ ^ 2) :=
      (continuous_norm.comp L.toEuclideanLin.continuous_of_finiteDimensional).pow 2
    have hLy_tend : Tendsto (fun μ : ℝ ↦ ‖L.toEuclideanLin (acaTikhonovSol A L g μ)‖ ^ 2)
        u (𝓝 (‖L.toEuclideanLin y‖ ^ 2)) :=
      (hL_cont.tendsto y).comp hy
    have hL_zero_atTop : Tendsto (fun μ : ℝ ↦ ‖L.toEuclideanLin (acaTikhonovSol A L g μ)‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (g := fun μ : ℝ ↦ ‖A.toEuclideanLin xInf - g‖ ^ 2 * μ⁻¹) ?_ ?_
      · refine (eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_
        have hopt := isMinOn_univ_iff.mp (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g) xInf
        rw [acaTikhonovObj_def, acaTikhonovObj_def, hxInf_L, norm_zero, zero_pow two_ne_zero,
          mul_zero, add_zero] at hopt
        have hnn : 0 ≤ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ ^ 2 := sq_nonneg _
        exact (le_mul_inv_iff₀ hμ).mpr (by linarith)
      · have hinv0 : Tendsto (fun μ : ℝ ↦ μ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        simpa only [mul_zero] using tendsto_const_nhds.mul hinv0
    have hLy_eq : ‖L.toEuclideanLin y‖ ^ 2 = 0 :=
      tendsto_nhds_unique hLy_tend (hL_zero_atTop.mono_left hu)
    have hLy : L.toEuclideanLin y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hLy_eq)
    have hres_cont : Continuous (fun x : EuclideanSpace ℝ n ↦ ‖A.toEuclideanLin x - g‖) :=
      continuous_norm.comp
        (A.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const)
    have hres_tend : Tendsto (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖)
        u (𝓝 ‖A.toEuclideanLin y - g‖) :=
      (hres_cont.tendsto y).comp hy
    have hres_ev : ∀ᶠ μ : ℝ in u,
        ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ ≤ ‖A.toEuclideanLin xInf - g‖ :=
      hu ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ residualNorm_le_of_ker hker g hμ hxInf_L)
    exact hxInf_uniq y hLy (le_of_tendsto hres_tend hres_ev)
  exact ⟨xInf, hxInf_L, hxInf_min, htend⟩

/-- **Infinite-regularization residual limit (`μ → +∞`)**: under `HasJointTrivialKernel A L`, there
exists `xInf ∈ ker L` minimizing `‖A z - g‖` over `ker L`, and
`‖A (acaTikhonovSol A L g μ) - g‖` converges to `‖A xInf - g‖` as `μ → +∞`. -/
theorem exists_ker_min_and_tendsto_residualNorm_atTop {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) :
    ∃ xInf : EuclideanSpace ℝ n,
      L.toEuclideanLin xInf = 0 ∧
      (∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
        ‖A.toEuclideanLin xInf - g‖ ≤ ‖A.toEuclideanLin z - g‖) ∧
      Tendsto (fun μ : ℝ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖)
        atTop (𝓝 ‖A.toEuclideanLin xInf - g‖) := by
  obtain ⟨xInf, hxInf_L, hxInf_min, htend⟩ := exists_ker_min_and_tendsto_acaTikhonovSol_atTop hker g
  have hcont : Continuous (fun x : EuclideanSpace ℝ n ↦ ‖A.toEuclideanLin x - g‖) :=
    continuous_norm.comp (A.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const)
  exact ⟨xInf, hxInf_L, hxInf_min, (hcont.tendsto xInf).comp htend⟩

/-- **General-form Morozov discrepancy solvability**: under `HasJointTrivialKernel A L`, if the
target discrepancy level `η * δ` lies strictly above the unregularized least-squares residual
`‖(1 - A * A.pinv) g‖` and strictly below `‖A z - g‖` for every `z ∈ ker L`, there exists a unique
regularization parameter `μ > 0` solving `‖A (acaTikhonovSol A L g μ) - g‖ = η * δ`. -/
theorem existsUnique_discrepancy_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {g : EuclideanSpace ℝ m} {η δ : ℝ} (hker : HasJointTrivialKernel A L)
    (hlow : ‖(1 - A * A.pinv).toEuclideanLin g‖ < η * δ)
    (hhigh : ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
      η * δ < ‖A.toEuclideanLin z - g‖) :
    ∃! μ : ℝ, 0 < μ ∧ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ = η * δ := by
  let f : ℝ → ℝ := fun μ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    (continuous_norm.comp
      (A.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const)).comp_continuousOn
      (continuousOn_acaTikhonovSol hker g)
  have hstrict : StrictMonoOn f (Set.Ioi 0) := by
    rw [strictMonoOn_residualNorm_acaTikhonovSol_iff hker g]
    rintro ⟨z, hAz, hLz⟩
    have hnorm_eq : (Aᴴ * A).toEuclideanLin z = Aᴴ.toEuclideanLin g := by
      rw [conjTranspose_eq_transpose_of_trivial, toEuclideanLin, toLpLin_mul_same,
        LinearMap.comp_apply]
      exact sub_eq_zero.mp (by rwa [← map_sub])
    have hAz_pinv : A.toEuclideanLin z = (A * A.pinv).toEuclideanLin g :=
      isLeastSquaresSol_iff_toEuclideanLin_eq.mp (isLeastSquaresSol_iff_normal_eq.mpr hnorm_eq)
    have hres_z : ‖A.toEuclideanLin z - g‖ = ‖(1 - A * A.pinv).toEuclideanLin g‖ := by
      have hvec : A.toEuclideanLin z - g = -((1 - A * A.pinv).toEuclideanLin g) := by
        rw [hAz_pinv, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one,
          LinearMap.id_apply]
        abel
      rw [hvec, norm_neg]
    exact lt_asymm hlow (hres_z ▸ hhigh z hLz)
  have hzero_ev : ∀ᶠ μ : ℝ in 𝓝[>] 0, f μ < η * δ ∧ 0 < μ :=
    ((tendsto_residualNorm_acaTikhonovSol_zero hker g).eventually (Iio_mem_nhds hlow)).and
      self_mem_nhdsWithin
  obtain ⟨μ₁, hμ₁_lt, hμ₁_pos⟩ := hzero_ev.exists
  obtain ⟨xInf, hxInf_L, _, hatTop⟩ := exists_ker_min_and_tendsto_residualNorm_atTop hker g
  have hatTop_ev : ∀ᶠ μ : ℝ in atTop, η * δ < f μ ∧ μ₁ ≤ μ :=
    (hatTop.eventually (Ioi_mem_nhds (hhigh xInf hxInf_L))).and (eventually_ge_atTop μ₁)
  obtain ⟨μ₂, hμ₂_gt, hμ₁₂⟩ := hatTop_ev.exists
  have hsub : Set.Icc μ₁ μ₂ ⊆ Set.Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le hμ₁_pos hμ.1
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := intermediate_value_Icc hμ₁₂ (hf_cont.mono hsub)
    ⟨hμ₁_lt.le, hμ₂_gt.le⟩
  refine ⟨μ₀, ⟨hsub hμ₀_mem, hμ₀_eq⟩, ?_⟩
  rintro μ' ⟨hμ'_pos, hμ'_eq⟩
  exact hstrict.injOn hμ'_pos (hsub hμ₀_mem) (hμ'_eq.trans hμ₀_eq.symm)

/-- **Necessary and sufficient bracket characterization for unique discrepancy solvability**: under
`HasJointTrivialKernel A L`, `‖A (acaTikhonovSol A L g μ) - g‖ = η * δ` admits a unique positive
solution `μ > 0` if and only if `‖(1 - A * A.pinv) g‖ < η * δ` and `η * δ < ‖A z - g‖` for every
`z ∈ ker L`. -/
theorem existsUnique_discrepancy_acaTikhonovSol_iff {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : HasJointTrivialKernel A L) (g : EuclideanSpace ℝ m) (η δ : ℝ) :
    (∃! μ : ℝ, 0 < μ ∧ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ = η * δ) ↔
      ‖(1 - A * A.pinv).toEuclideanLin g‖ < η * δ ∧
        ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 → η * δ < ‖A.toEuclideanLin z - g‖ := by
  refine ⟨?_, fun ⟨hlow, hhigh⟩ ↦ existsUnique_discrepancy_acaTikhonovSol hker hlow hhigh⟩
  rintro ⟨μ₀, ⟨hμ₀_pos, hμ₀_eq⟩, huniq⟩
  let f : ℝ → ℝ := fun μ ↦ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖
  have hno_sim : ¬ ∃ z : EuclideanSpace ℝ n,
      Aᵀ.toEuclideanLin (A.toEuclideanLin z - g) = 0 ∧ L.toEuclideanLin z = 0 := by
    rintro ⟨z, hAz, hLz⟩
    have hconst : ∀ {μ : ℝ}, 0 < μ → acaTikhonovSol A L g μ = z := fun {μ} hμ ↦ by
      have hnorm : (acaTikhonovNormal A L μ).toEuclideanLin z = Aᵀ.toEuclideanLin g := by
        classical
        have hAz' : (Aᵀ * A).toEuclideanLin z = Aᵀ.toEuclideanLin g :=
          sub_eq_zero.mp (by simpa only [map_sub, toEuclideanLin, toLpLin_mul_same,
            LinearMap.comp_apply] using hAz)
        have hLz' : (Lᵀ * L).toEuclideanLin z = 0 := by
          rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hLz, map_zero]
        rw [acaTikhonovNormal_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          hAz', hLz', smul_zero, add_zero]
      exact ((isMinOn_acaTikhonovObj_iff_eq_sol hker hμ g z).mp
        ((isMinOn_acaTikhonovObj_iff_normal_eq A L g hμ.le z).mpr hnorm)).symm
    have h2_pos : 0 < 2 * μ₀ := by linarith
    have h2_eq : f (2 * μ₀) = η * δ := by
      dsimp only [f]
      rw [hconst h2_pos, ← hconst hμ₀_pos, hμ₀_eq]
    have heq : 2 * μ₀ = μ₀ := huniq (2 * μ₀) ⟨h2_pos, h2_eq⟩
    linarith
  have hstrict : StrictMonoOn f (Set.Ioi 0) :=
    (strictMonoOn_residualNorm_acaTikhonovSol_iff hker g).mpr hno_sim
  have hhalf_pos : 0 < μ₀ / 2 := half_pos hμ₀_pos
  have hlow : ‖(1 - A * A.pinv).toEuclideanLin g‖ < η * δ := by
    calc ‖(1 - A * A.pinv).toEuclideanLin g‖
        ≤ f (μ₀ / 2) := residualNorm_pinv_le A L g (μ₀ / 2)
      _ < f μ₀ := hstrict hhalf_pos hμ₀_pos (half_lt_self hμ₀_pos)
      _ = η * δ := hμ₀_eq
  refine ⟨hlow, fun z hz ↦ ?_⟩
  have htwo_pos : 0 < 2 * μ₀ := by linarith
  calc η * δ = f μ₀ := hμ₀_eq.symm
    _ < f (2 * μ₀) := hstrict hμ₀_pos htwo_pos (by linarith)
    _ ≤ ‖A.toEuclideanLin z - g‖ := residualNorm_le_of_ker hker g htwo_pos hz

/-- **Standard-form Morozov discrepancy solvability (`L = 1`)**: when
`‖(1 - A * A.pinv) g‖ < η * δ < ‖g‖`, there exists a unique `μ > 0` solving
`‖A (acaTikhonovSol A 1 g μ) - g‖ = η * δ`. -/
theorem existsUnique_discrepancy_acaTikhonovSol_one {A : Matrix m n ℝ} {g : EuclideanSpace ℝ m}
    {η δ : ℝ} (hlow : ‖(1 - A * A.pinv).toEuclideanLin g‖ < η * δ)
    (hhigh : η * δ < ‖g‖) :
    ∃! μ : ℝ, 0 < μ ∧
      ‖A.toEuclideanLin (acaTikhonovSol A (1 : Matrix n n ℝ) g μ) - g‖ = η * δ := by
  have hker : HasJointTrivialKernel A (1 : Matrix n n ℝ) :=
    HasJointTrivialKernel.of_right_injective A fun x y hxy ↦ by simpa using hxy
  refine existsUnique_discrepancy_acaTikhonovSol hker hlow fun z hz ↦ ?_
  have hz0 : z = 0 := by simpa [toEuclideanLin, toLpLin_one] using hz
  simpa [hz0] using hhigh

/-- **Morozov discrepancy solvability for consistent noisy linear systems**: under
`HasJointTrivialKernel A L`, if the error-free system `A xHat = gHat` is consistent, the noise
satisfies `‖g - gHat‖ ≤ δ` with `0 < δ` and `1 < η`, and `η * δ < ‖A z - g‖` for all `z ∈ ker L`,
there exists a unique `μ > 0` solving `‖A (acaTikhonovSol A L g μ) - g‖ = η * δ`. -/
theorem existsUnique_discrepancy_of_noisy_consistent {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {g gHat : EuclideanSpace ℝ m} {xHat : EuclideanSpace ℝ n} {η δ : ℝ}
    (hker : HasJointTrivialKernel A L) (hxHat : A.toEuclideanLin xHat = gHat)
    (hnoise : ‖g - gHat‖ ≤ δ) (hδ : 0 < δ) (hη : 1 < η)
    (hhigh : ∀ z : EuclideanSpace ℝ n, L.toEuclideanLin z = 0 →
      η * δ < ‖A.toEuclideanLin z - g‖) :
    ∃! μ : ℝ, 0 < μ ∧ ‖A.toEuclideanLin (acaTikhonovSol A L g μ) - g‖ = η * δ := by
  have hlow : ‖(1 - A * A.pinv).toEuclideanLin g‖ < η * δ := by
    calc ‖(1 - A * A.pinv).toEuclideanLin g‖
        = ‖A.toEuclideanLin (A.pinv.toEuclideanLin g) - g‖ :=
          norm_one_sub_mul_pinv_eq_residual A g
      _ ≤ ‖A.toEuclideanLin xHat - g‖ := isLeastSquaresSol_pinv A g xHat
      _ = ‖g - gHat‖ := by rw [hxHat, norm_sub_rev]
      _ ≤ δ := hnoise
      _ < η * δ := lt_mul_of_one_lt_left hδ hη
  exact existsUnique_discrepancy_acaTikhonovSol hker hlow hhigh

end EndpointLimitsAndSolvability

/-! ### 4. `L`-minimal-norm exact solution and asymptotic convergence as `δ → 0⁺` -/

section LMinimalNormDef

variable {m n p : Type*} [Fintype p] [Fintype n] [DecidableEq n]

/-- Predicate expressing that `xHat` is an **`L`-minimal-norm solution** of the consistent system
`A x = gHat`: `A xHat = gHat` and `‖L xHat‖ ≤ ‖L x‖` for every `x` satisfying `A x = gHat`. -/
def IsLMinimalNormSol (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (gHat : EuclideanSpace ℝ m) (xHat : EuclideanSpace ℝ n) : Prop :=
  A.toEuclideanLin xHat = gHat ∧
    ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = gHat →
      ‖L.toEuclideanLin xHat‖ ≤ ‖L.toEuclideanLin x‖

/-- Definitional expansion of `Papers.arxiv_2204_05740.IsLMinimalNormSol`. -/
theorem isLMinimalNormSol_def (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (gHat : EuclideanSpace ℝ m) (xHat : EuclideanSpace ℝ n) :
    IsLMinimalNormSol A L gHat xHat ↔
      A.toEuclideanLin xHat = gHat ∧
        ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = gHat →
          ‖L.toEuclideanLin xHat‖ ≤ ‖L.toEuclideanLin x‖ := by
  rfl

/-- Characterization of `Papers.arxiv_2204_05740.IsLMinimalNormSol`. -/
@[simp, grind =] theorem isLMinimalNormSol_iff {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {gHat : EuclideanSpace ℝ m} {xHat : EuclideanSpace ℝ n} :
    IsLMinimalNormSol A L gHat xHat ↔
      A.toEuclideanLin xHat = gHat ∧
        ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = gHat →
          ‖L.toEuclideanLin xHat‖ ≤ ‖L.toEuclideanLin x‖ := by
  rfl

/-- `0` is an `L`-minimal-norm solution for the homogeneous right-hand side `gHat = 0`. -/
theorem isLMinimalNormSol_zero_rhs (A : Matrix m n ℝ) (L : Matrix p n ℝ) :
    IsLMinimalNormSol A L 0 0 :=
  ⟨map_zero _, fun x _ ↦ by rw [map_zero, norm_zero]; exact norm_nonneg _⟩

/-- **Existence and uniqueness of the `L`-minimal-norm solution**: under
`HasJointTrivialKernel A L`, every consistent right-hand side
`gHat ∈ LinearMap.range A.toEuclideanLin` admits a unique `L`-minimal-norm solution `xHat`. -/
theorem existsUnique_isLMinimalNormSol {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {gHat : EuclideanSpace ℝ m} (hker : HasJointTrivialKernel A L)
    (hrange : gHat ∈ LinearMap.range A.toEuclideanLin) :
    ∃! xHat : EuclideanSpace ℝ n, IsLMinimalNormSol A L gHat xHat := by
  obtain ⟨x₀, hx₀⟩ := hrange
  let K_A : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker A.toEuclideanLin
  let V : Submodule ℝ (EuclideanSpace ℝ p) := K_A.map L.toEuclideanLin
  have hV_complete : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨k₀, hk₀_ker, hk₀_L⟩ := V.starProjection_apply_mem (L.toEuclideanLin x₀)
  let xHat : EuclideanSpace ℝ n := x₀ - k₀
  have hxHat_A : A.toEuclideanLin xHat = gHat := by
    have hk₀_A : A.toEuclideanLin k₀ = 0 := hk₀_ker
    rw [map_sub, hx₀, hk₀_A, sub_zero]
  have hpyth : ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = gHat →
      ‖L.toEuclideanLin x‖ ^ 2 =
        ‖L.toEuclideanLin xHat‖ ^ 2 + ‖L.toEuclideanLin (x - xHat)‖ ^ 2 := by
    intro x hx
    have hdiff_ker : x - xHat ∈ K_A := by
      rw [LinearMap.mem_ker, map_sub, hx, hxHat_A, sub_self]
    have hmem : L.toEuclideanLin (x - xHat) ∈ V := ⟨x - xHat, hdiff_ker, rfl⟩
    have horth0 := V.starProjection_inner_eq_zero (L.toEuclideanLin x₀)
      (L.toEuclideanLin (x - xHat)) hmem
    have hLxHat : L.toEuclideanLin xHat =
        L.toEuclideanLin x₀ - V.starProjection (L.toEuclideanLin x₀) := by
      dsimp [xHat]
      rw [map_sub, hk₀_L]
    rw [← hLxHat] at horth0
    have hsplit : L.toEuclideanLin x = L.toEuclideanLin xHat + L.toEuclideanLin (x - xHat) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth0, ← sq, ← sq]
  refine ⟨xHat, ⟨hxHat_A, fun x hx ↦ ?_⟩, ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hpyth x hx]; exact le_add_of_nonneg_right (sq_nonneg _))
  · rintro y ⟨hy_A, hy_min⟩
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hy_min xHat hxHat_A) 2
    rw [hpyth y hy_A] at hle
    have hL_sq0 : ‖L.toEuclideanLin (y - xHat)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hL_mul : L *ᵥ (y - xHat).ofLp = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hL_sq0))
    have hA_diff : A.toEuclideanLin (y - xHat) = 0 := by rw [map_sub, hy_A, hxHat_A, sub_self]
    have hA_mul : A *ᵥ (y - xHat).ofLp = 0 := congrArg WithLp.ofLp hA_diff
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (hker _ hA_mul hL_mul))

end LMinimalNormDef

section AsymptoticConvergence

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Standard-form `L = 1` minimal-norm identification**: when `gHat ∈ LinearMap.range A`, the
Moore–Penrose pseudoinverse solution `A.pinv gHat` is the `(1 : Matrix n n ℝ)`-minimal-norm
solution of `A x = gHat`. -/
theorem isLMinimalNormSol_one_pinv {A : Matrix m n ℝ} {gHat : EuclideanSpace ℝ m}
    (hrange : gHat ∈ LinearMap.range A.toEuclideanLin) :
    IsLMinimalNormSol A (1 : Matrix n n ℝ) gHat (A.pinv.toEuclideanLin gHat) := by
  obtain ⟨x₀, hx₀⟩ := hrange
  have hle0 := isLeastSquaresSol_pinv A gHat x₀
  rw [hx₀, sub_self, norm_zero] at hle0
  have hpinv_eq : A.toEuclideanLin (A.pinv.toEuclideanLin gHat) = gHat :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  refine ⟨hpinv_eq, fun x hx ↦ ?_⟩
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] using
    norm_pinv_toEuclideanLin_le (isLeastSquaresSol_of_toEuclideanLin_eq hx)

/-- **Zero-noise asymptotic convergence under the Morozov discrepancy principle**: under
`HasJointTrivialKernel A L`, `IsLMinimalNormSol A L gHat xHat`, and `1 < η`, for any filter `l`
along which `0 < δ i`, `δ i → 0`, `‖g_δ i - gHat‖ ≤ δ i`, `0 < μ i`, and
`‖A (acaTikhonovSol A L (g_δ i) (μ i)) - g_δ i‖ = η * δ i`, the Tikhonov solutions
`acaTikhonovSol A L (g_δ i) (μ i)` converge along `l` to `xHat`. -/
theorem tendsto_acaTikhonovSol_of_discrepancy {ι : Type*} {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {gHat : EuclideanSpace ℝ m} {xHat : EuclideanSpace ℝ n} {η : ℝ}
    (hker : HasJointTrivialKernel A L) (hxHat : IsLMinimalNormSol A L gHat xHat) (hη : 1 < η)
    {l : Filter ι} {δ : ι → ℝ} {g_δ : ι → EuclideanSpace ℝ m} {μ : ι → ℝ}
    (hδ_pos : ∀ᶠ i in l, 0 < δ i)
    (hδ_zero : Tendsto δ l (𝓝 0))
    (hnoise : ∀ᶠ i in l, ‖g_δ i - gHat‖ ≤ δ i)
    (hμ_pos : ∀ᶠ i in l, 0 < μ i)
    (hdiscr : ∀ᶠ i in l,
      ‖A.toEuclideanLin (acaTikhonovSol A L (g_δ i) (μ i)) - g_δ i‖ = η * δ i) :
    Tendsto (fun i ↦ acaTikhonovSol A L (g_δ i) (μ i)) l (𝓝 xHat) := by
  let xSol : ι → EuclideanSpace ℝ n := fun i ↦ acaTikhonovSol A L (g_δ i) (μ i)
  have hδ_lt1 : ∀ᶠ i in l, δ i < 1 := hδ_zero.eventually (Iio_mem_nhds zero_lt_one)
  have hev : ∀ᶠ i in l, 0 < δ i ∧ δ i < 1 ∧ ‖g_δ i - gHat‖ ≤ δ i ∧ 0 < μ i ∧
      ‖A.toEuclideanLin (xSol i) - g_δ i‖ = η * δ i :=
    hδ_pos.and (hδ_lt1.and (hnoise.and (hμ_pos.and hdiscr)))
  have hreg_and_err : ∀ᶠ i in l,
      ‖L.toEuclideanLin (xSol i)‖ ≤ ‖L.toEuclideanLin xHat‖ ∧
        ‖A.toEuclideanLin (xSol i) - gHat‖ ≤ (η + 1) * δ i := by
    refine hev.mono fun i ⟨hδi_pos, _, hni, hμi_pos, hdi⟩ ↦ ?_
    have hopt := isMinOn_univ_iff.mp
      (isMinOn_acaTikhonovObj_acaTikhonovSol hker hμi_pos (g_δ i)) xHat
    rw [acaTikhonovObj_def, acaTikhonovObj_def] at hopt
    change ‖A.toEuclideanLin (xSol i) - g_δ i‖ ^ 2 + μ i * ‖L.toEuclideanLin (xSol i)‖ ^ 2 ≤ _
      at hopt
    rw [hdi, hxHat.1, norm_sub_rev (gHat) (g_δ i)] at hopt
    have hni_sq : ‖g_δ i - gHat‖ ^ 2 ≤ (δ i) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hni 2
    have hηδ_gt : δ i < η * δ i := lt_mul_of_one_lt_left hδi_pos hη
    have hηδ_sq : (δ i) ^ 2 < (η * δ i) ^ 2 :=
      pow_lt_pow_left₀ hηδ_gt hδi_pos.le two_ne_zero
    have hμL_le : μ i * ‖L.toEuclideanLin (xSol i)‖ ^ 2 ≤ μ i * ‖L.toEuclideanLin xHat‖ ^ 2 := by
      linarith
    have hL_le : ‖L.toEuclideanLin (xSol i)‖ ≤ ‖L.toEuclideanLin xHat‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hμL_le hμi_pos)
    have herr : ‖A.toEuclideanLin (xSol i) - gHat‖ ≤ (η + 1) * δ i := by
      calc ‖A.toEuclideanLin (xSol i) - gHat‖
          = ‖(A.toEuclideanLin (xSol i) - g_δ i) + (g_δ i - gHat)‖ := by abel_nf
        _ ≤ ‖A.toEuclideanLin (xSol i) - g_δ i‖ + ‖g_δ i - gHat‖ := norm_add_le _ _
        _ ≤ η * δ i + δ i := by rw [hdi]; linarith
        _ = (η + 1) * δ i := by ring
    exact ⟨hL_le, herr⟩
  obtain ⟨c, hc, hcoer⟩ := exists_euclidean_coercivity hker
  let M : ℝ := (η + 1) + ‖gHat‖
  let R : ℝ := Real.sqrt ((M ^ 2 + ‖L.toEuclideanLin xHat‖ ^ 2) / c)
  have hbdd : ∀ᶠ i in l, ‖xSol i‖ ≤ R := by
    refine (hreg_and_err.and hδ_lt1).mono fun i ⟨⟨hLi, herri⟩, hδi_lt1⟩ ↦ ?_
    have hAx_le : ‖A.toEuclideanLin (xSol i)‖ ≤ M := by
      have hη1_pos : 0 < η + 1 := by linarith
      calc ‖A.toEuclideanLin (xSol i)‖
          = ‖(A.toEuclideanLin (xSol i) - gHat) + gHat‖ := by abel_nf
        _ ≤ ‖A.toEuclideanLin (xSol i) - gHat‖ + ‖gHat‖ := norm_add_le _ _
        _ ≤ (η + 1) * δ i + ‖gHat‖ := by linarith
        _ ≤ (η + 1) + ‖gHat‖ := by nlinarith
    have hcx : c * ‖xSol i‖ ^ 2 ≤ M ^ 2 + ‖L.toEuclideanLin xHat‖ ^ 2 :=
      (hcoer (xSol i)).trans
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hAx_le 2)
          (pow_le_pow_left₀ (norm_nonneg _) hLi 2))
    have hx_sq : ‖xSol i‖ ^ 2 ≤ (M ^ 2 + ‖L.toEuclideanLin xHat‖ ^ 2) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    simpa only [R, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hx_sq
  have huniq_sol := existsUnique_isLMinimalNormSol hker ⟨xHat, hxHat.1⟩
  refine tendsto_of_eventually_norm_le hbdd fun u y hu hy ↦ ?_
  have hA_cont : Continuous (fun x : EuclideanSpace ℝ n ↦ ‖A.toEuclideanLin x - gHat‖) :=
    continuous_norm.comp (A.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const)
  have hAy_tend : Tendsto (fun i ↦ ‖A.toEuclideanLin (xSol i) - gHat‖)
      u (𝓝 ‖A.toEuclideanLin y - gHat‖) :=
    (hA_cont.tendsto y).comp hy
  have hAy_zero : Tendsto (fun i ↦ ‖A.toEuclideanLin (xSol i) - gHat‖) u (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hu (hreg_and_err.mono fun _ h ↦ h.2)) ?_
    simpa only [mul_zero] using (tendsto_const_nhds.mul hδ_zero).mono_left hu
  have hAy_eq : A.toEuclideanLin y = gHat :=
    sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hAy_tend hAy_zero))
  have hL_cont : Continuous (fun x : EuclideanSpace ℝ n ↦ ‖L.toEuclideanLin x‖) :=
    continuous_norm.comp L.toEuclideanLin.continuous_of_finiteDimensional
  have hLy_le : ‖L.toEuclideanLin y‖ ≤ ‖L.toEuclideanLin xHat‖ :=
    le_of_tendsto ((hL_cont.tendsto y).comp hy) (hu (hreg_and_err.mono fun _ h ↦ h.1))
  have hy_min : IsLMinimalNormSol A L gHat y :=
    ⟨hAy_eq, fun x hx ↦ hLy_le.trans (hxHat.2 x hx)⟩
  exact huniq_sol.unique hy_min hxHat

/-- **Standard-form zero-noise convergence (`L = 1`)**: when `gHat ∈ LinearMap.range A` and
`1 < η`, the discrepancy-selected standard-form Tikhonov solutions
`acaTikhonovSol A 1 (g_δ i) (μ i)` converge to the Moore–Penrose minimal-norm solution
`A.pinv gHat` as `δ → 0⁺`. -/
theorem tendsto_acaTikhonovSol_one_of_discrepancy {ι : Type*} {A : Matrix m n ℝ}
    {gHat : EuclideanSpace ℝ m} {η : ℝ}
    (hrange : gHat ∈ LinearMap.range A.toEuclideanLin) (hη : 1 < η)
    {l : Filter ι} {δ : ι → ℝ} {g_δ : ι → EuclideanSpace ℝ m} {μ : ι → ℝ}
    (hδ_pos : ∀ᶠ i in l, 0 < δ i)
    (hδ_zero : Tendsto δ l (𝓝 0))
    (hnoise : ∀ᶠ i in l, ‖g_δ i - gHat‖ ≤ δ i)
    (hμ_pos : ∀ᶠ i in l, 0 < μ i)
    (hdiscr : ∀ᶠ i in l,
      ‖A.toEuclideanLin (acaTikhonovSol A (1 : Matrix n n ℝ) (g_δ i) (μ i)) - g_δ i‖ = η * δ i) :
    Tendsto (fun i ↦ acaTikhonovSol A (1 : Matrix n n ℝ) (g_δ i) (μ i))
      l (𝓝 (A.pinv.toEuclideanLin gHat)) := by
  have hker : HasJointTrivialKernel A (1 : Matrix n n ℝ) :=
    HasJointTrivialKernel.of_right_injective A fun x y hxy ↦ by simpa using hxy
  exact tendsto_acaTikhonovSol_of_discrepancy hker (isLMinimalNormSol_one_pinv hrange) hη
    hδ_pos hδ_zero hnoise hμ_pos hdiscr

end AsymptoticConvergence

end Papers.arxiv_2204_05740
