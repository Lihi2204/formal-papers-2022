module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v1),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.FirstOrderScheme

/-!
# First-Order `sESAV1` Uniform Weight, Discrete $H^2$, and Time-Difference Bounds

Uniform upper and lower bounds on the exponential-SAV weight `savWeight`, single-step and
global discrete $H^2$ / time-difference stability (`sESAV1H2Bound`), and joint intended-domain
non-vacuity witness for the first-order stabilized exponential-SAV (`sESAV1`) scheme on
$\Omega = (0, L)^2$, following Ju–Li–Qiao (`arXiv:2203.06829v1`, Section 3.1.1) under standard
Lean axioms.

## Main declarations

* **Uniform bounds on `savWeight` and discrete $H^2$ / time-difference norms**:
  `savWeightUpperBound`, `savWeight_le_savWeightUpperBound`,
  `discreteLaplacian_sq_le_of_isSESAV1Step`, `discreteTimeDiff_l2_le_of_isSESAV1Step`,
  `sESAV1H2Bound`, `sESAV1_h2_and_timeDiff_le`, `savWeightLowerBound`,
  `savWeightLowerBound_le_savWeight`, `savWeightUpperBoundFixedMesh`,
  `sESAV1H2BoundFixedMesh`, `sESAV1_h2_and_timeDiff_le_fixedMesh`,
  `savWeightLowerBoundFixedMesh`, `savWeightLowerBoundFixedMesh_le_savWeight`.
* **Joint intended-domain non-vacuity witness**:
  `exists_doubleWell_sESAV1_joint_witness`.

## Source correspondence

* `sESAV_MBP_rev1.tex` (`arXiv:2203.06829v1`):
  * Corollary 2, Lemma 3, and Corollary 3 (lines 805–911): `savWeightUpperBound`,
    `savWeight_le_savWeightUpperBound`, `discreteLaplacian_sq_le_of_isSESAV1Step`,
    `sESAV1H2Bound`, `sESAV1_h2_and_timeDiff_le`, `savWeightLowerBound`,
    `savWeightLowerBound_le_savWeight`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2203_06829

/-! ### 1. Uniform `savWeight` Bounds and Discrete $H^2$ / Time-Difference Stability -/

section UniformWeightAndH2Bounds

/-- Mesh-independent upper bound constant $G^* = \exp(E(u_{\mathrm{init}}) + 1 + C_*) > 0$
for the exponential-SAV weight $g(u^n, s^n)$. -/
@[expose]
noncomputable def savWeightUpperBound (L ε β : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  Real.exp (allenCahnEnergy L ε F uInit + 1 + potentialLowerBound L β F)

/-- Definitional unfolding of `savWeightUpperBound`. -/
theorem savWeightUpperBound_def (L ε β : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    savWeightUpperBound L ε β F uInit =
      Real.exp (allenCahnEnergy L ε F uInit + 1 + potentialLowerBound L β F) := rfl

/-- Strict positivity $0 < G^*$. -/
theorem savWeightUpperBound_pos (L ε β : ℝ) (F : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    0 < savWeightUpperBound L ε β F uInit := Real.exp_pos _

/-- Mesh-level upper bound $g(u^n, s^n) \le \exp(E_h(u_0) + C_*)$ along any `sESAV1` rollout
preserving the discrete MBP. -/
theorem savWeight_le_exp_discreteAllenCahnEnergy
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hF_cont : ContinuousOn F (Set.Icc (-β) β))
    (hmbp : SatisfiesMBPCondition β f) (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hκ : derivSupNorm β f ≤ κ) (hu0 : ‖u0‖ ≤ β)
    (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s) (n : ℕ) :
    savWeight L M F (u n) (s n) ≤
      Real.exp (discreteAllenCahnEnergy L M ε F u0 + potentialLowerBound L β F) := by
  have hs_le := s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout
    ((derivSupNorm_nonneg β f).trans hκ) hτ hroll n
  have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (u n) := by
    rw [potentialLowerBound_def]
    exact discretePotentialEnergy_ge_neg hF_cont
      (norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll n)
  rw [savWeight_eq_exp_sub]; exact Real.exp_le_exp.mpr (by linarith)

/-- **Uniform upper bound on `savWeight` along an `sESAV1` rollout**: when $0 < L$, $0 < \tau$,
$u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$ is $L$-periodic with $|u_{\mathrm{init}}| \le \beta$,
$F$ is $C^2$ at every point of $[-\beta, \beta]$, $f$ satisfies $f(\beta) \le 0 \le f(-\beta)$ and
is $C^1$ at every point of $[-\beta, \beta]$, $\|f'\|_{C[-\beta, \beta]} \le \kappa$, and
$\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$,
every iterate satisfies $0 < g(u^n, s^n) \le G^*$. -/
theorem savWeight_le_savWeightUpperBound
    {L ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s) (n : ℕ) :
    0 < savWeight L M F (u n) (s n) ∧
      savWeight L M F (u n) (s n) ≤ savWeightUpperBound L ε β F uInit := by
  refine ⟨savWeight_pos L M F (u n) (s n), (savWeight_le_exp_discreteAllenCahnEnergy hL hτ
    (fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt) hmbp hf_reg hκ
    (norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint L M p)) hroll n).trans ?_⟩
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit hper
    (contDiff_comp_of_contDiffAt_Icc (huInit.of_le (by norm_cast)) hInit_bound hF_reg) hM).1
  rw [savWeightUpperBound_def]; exact Real.exp_le_exp.mpr (by linarith)

/-- **Single-step discrete $H^2$ growth inequality for `sESAV1`**: if $0 < L$, $0 < \varepsilon$,
$0 \le \kappa$, $0 < \tau$, $f$ is $C^1$ at every point of $[-\beta, \beta]$,
$\|u^n\|_\infty \le \beta$, and $g(u^n, s^n) \le G$, then
$$\|\Delta_h u^{n+1}\|^2 \le
  \left[1 + \left(\kappa G + \frac{(2 L G \|f'\|_{C[-\beta, \beta]})^2}{2 \varepsilon^2}\right)
    \tau\right] \|\Delta_h u^n\|^2.$$ -/
theorem discreteLaplacian_sq_le_of_isSESAV1Step
    {L ε β κ τ G : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (huCurr : ‖uCurr‖ ≤ β) (hG : savWeight L M F uCurr sCurr ≤ G)
    (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    (discreteL2Norm L M (discreteLaplacian L M uNext)) ^ 2 ≤
      (1 + (κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) * τ) *
        (discreteL2Norm L M (discreteLaplacian L M uCurr)) ^ 2 := by
  let g := savWeight L M F uCurr sCurr
  have hg : 0 < g := savWeight_pos L M F uCurr sCurr
  have h2ε2_pos : 0 < 2 * ε ^ 2 := by positivity
  let lapNext := discreteLaplacian L M uNext
  let lapCurr := discreteLaplacian L M uCurr
  let biharm := discreteLaplacian L M lapNext
  have hscaled : (1 + κ * g * τ) • (uNext - uCurr) =
      (ε ^ 2 * τ) • lapNext + (g * τ) • (fun p ↦ f (uCurr p)) := by
    ext p; have hp := congrFun hstep.eqU p
    simp only [discreteTimeDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      g, lapNext] at hp ⊢
    linarith [(div_eq_iff hτ.ne').mp hp]
  have hpair := congrArg (fun v ↦ 2 * discreteInner L M v biharm) hscaled
  have hlhs : 2 * discreteInner L M ((1 + κ * g * τ) • (uNext - uCurr)) biharm =
      (1 + κ * g * τ) * ((discreteL2Norm L M lapNext) ^ 2 - (discreteL2Norm L M lapCurr) ^ 2 +
        (discreteL2Norm L M (lapNext - lapCurr)) ^ 2) := by
    rw [discreteInner_smul_left]
    have hcomm : discreteInner L M (uNext - uCurr) biharm =
        discreteInner L M (lapNext - lapCurr) lapNext := by
      dsimp only [biharm, lapNext, lapCurr]
      rw [discreteInner_discreteLaplacian_comm, discreteLaplacian_sub]
    rw [hcomm, ← mul_assoc, mul_comm 2 (1 + κ * g * τ), mul_assoc, two_mul_discreteInner_sub_left]
  have hrhs : 2 * discreteInner L M
        ((ε ^ 2 * τ) • lapNext + (g * τ) • (fun p ↦ f (uCurr p))) biharm =
      -2 * ε ^ 2 * τ * (discreteVecL2Norm L M (discreteGrad L M lapNext)) ^ 2 -
        2 * g * τ * discreteVecInner L M (discreteGrad L M (fun p ↦ f (uCurr p)))
          (discreteGrad L M lapNext) := by
    rw [discreteInner_add_left, discreteInner_smul_left, discreteInner_smul_left]
    dsimp only [biharm]
    rw [discreteInner_discreteLaplacian_self, discreteInner_discreteLaplacian_right]; ring
  let A_norm := discreteVecL2Norm L M (discreteGrad L M (fun p ↦ f (uCurr p)))
  let B_norm := discreteVecL2Norm L M (discreteGrad L M lapNext)
  have hcs : -2 * g * τ * discreteVecInner L M (discreteGrad L M (fun p ↦ f (uCurr p)))
        (discreteGrad L M lapNext) ≤ 2 * g * τ * (A_norm * B_norm) := by
    have h2 := mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (abs_discreteVecInner_le L M (discreteGrad L M (fun p ↦ f (uCurr p)))
        (discreteGrad L M lapNext))) (by positivity : 0 ≤ 2 * g * τ)
    linarith
  have hyoung : 2 * g * τ * (A_norm * B_norm) ≤
      (g ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 + 2 * ε ^ 2 * τ * B_norm ^ 2 := by
    have hid : (g ^ 2 / (2 * ε ^ 2)) * A_norm ^ 2 + 2 * ε ^ 2 * B_norm ^ 2 -
        2 * g * (A_norm * B_norm) = (g * A_norm - 2 * ε ^ 2 * B_norm) ^ 2 / (2 * ε ^ 2) := by
      field_simp [h2ε2_pos.ne']; ring
    have hbase : 2 * g * (A_norm * B_norm) ≤
        (g ^ 2 / (2 * ε ^ 2)) * A_norm ^ 2 + 2 * ε ^ 2 * B_norm ^ 2 := by
      linarith [div_nonneg (sq_nonneg (g * A_norm - 2 * ε ^ 2 * B_norm)) h2ε2_pos.le]
    linarith [mul_le_mul_of_nonneg_right hbase hτ.le]
  have h111 : (1 + κ * g * τ) *
      ((discreteL2Norm L M lapNext) ^ 2 - (discreteL2Norm L M lapCurr) ^ 2) ≤
      (g ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 := by
    rw [hlhs, hrhs] at hpair; dsimp only [B_norm] at hcs hyoung
    linarith [mul_nonneg (by positivity : 0 ≤ 1 + κ * g * τ)
      (sq_nonneg (discreteL2Norm L M (lapNext - lapCurr)))]
  have hcomp_le : A_norm ≤ derivSupNorm β f * discreteVecL2Norm L M (discreteGrad L M uCurr) :=
    discreteVecL2Norm_discreteGrad_comp_le hL (derivSupNorm_nonneg β f)
      (fun p ↦ abs_le.mp ((abs_apply_le_norm uCurr p).trans huCurr))
      (fun x hx y hy ↦ abs_sub_le_derivSupNorm_mul hf_reg hx hy)
  have hgA : g * A_norm ≤ (2 * L * G * derivSupNorm β f) * discreteL2Norm L M lapCurr := by
    calc g * A_norm ≤ G * A_norm := mul_le_mul_of_nonneg_right hG (discreteVecL2Norm_nonneg L M _)
      _ ≤ G * (derivSupNorm β f * (2 * L * discreteL2Norm L M lapCurr)) :=
          mul_le_mul_of_nonneg_left (hcomp_le.trans (mul_le_mul_of_nonneg_left
            (discreteVecL2Norm_discreteGrad_le_discreteLaplacian hL uCurr)
            (derivSupNorm_nonneg β f))) (hg.le.trans hG)
      _ = (2 * L * G * derivSupNorm β f) * discreteL2Norm L M lapCurr := by ring
  have hgA_sq : g ^ 2 * A_norm ^ 2 ≤
      (2 * L * G * derivSupNorm β f) ^ 2 * (discreteL2Norm L M lapCurr) ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg hg.le (discreteVecL2Norm_nonneg L M _)) hgA 2
  have hrhs_bound : (g ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 ≤
      ((2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) * τ *
        (discreteL2Norm L M lapCurr) ^ 2 := by
    calc (g ^ 2 / (2 * ε ^ 2)) * τ * A_norm ^ 2 = (g ^ 2 * A_norm ^ 2) / (2 * ε ^ 2) * τ := by ring
      _ ≤ ((2 * L * G * derivSupNorm β f) ^ 2 * (discreteL2Norm L M lapCurr) ^ 2) /
            (2 * ε ^ 2) * τ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hgA_sq h2ε2_pos.le) hτ.le
      _ = ((2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) * τ *
            (discreteL2Norm L M lapCurr) ^ 2 := by ring
  have hkg_le : κ * g * τ * (discreteL2Norm L M lapCurr) ^ 2 ≤
      κ * G * τ * (discreteL2Norm L M lapCurr) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hκ) hτ.le) (sq_nonneg _)
  linarith [show 0 ≤ κ * g * τ * (discreteL2Norm L M lapNext) ^ 2 by positivity]

/-- **Single-step discrete $L^2$ time-difference bound for `sESAV1`**:
$$\|\delta_t u^{n+1}\| \le \varepsilon^2 \|\Delta_h u^{n+1}\| + G L \|f\|_{C[-\beta, \beta]}.$$ -/
theorem discreteTimeDiff_l2_le_of_isSESAV1Step
    {L ε β κ τ G : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uCurr : ZMod M × ZMod M → ℝ} {sCurr : ℝ} {uNext : ZMod M × ZMod M → ℝ} {sNext : ℝ}
    (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hf_cont : ContinuousOn f (Set.Icc (-β) β))
    (huCurr : ‖uCurr‖ ≤ β) (hG : savWeight L M F uCurr sCurr ≤ G)
    (hstep : IsSESAV1Step L ε κ τ M F f uCurr sCurr uNext sNext) :
    discreteL2Norm L M (discreteTimeDiff τ uNext uCurr) ≤
      ε ^ 2 * discreteL2Norm L M (discreteLaplacian L M uNext) + G * L * supNormIcc β f := by
  let g := savWeight L M F uCurr sCurr
  have hg : 0 < g := savWeight_pos L M F uCurr sCurr
  have hrel : (1 + κ * g * τ) • discreteTimeDiff τ uNext uCurr =
      ε ^ 2 • discreteLaplacian L M uNext + g • (fun p ↦ f (uCurr p)) := by
    ext p; have hp := congrFun hstep.eqU p
    simp only [discreteTimeDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      g] at hp ⊢
    calc (1 + κ * g * τ) * ((uNext p - uCurr p) / τ)
        = (uNext p - uCurr p) / τ + κ * g * ((uNext p - uCurr p) / τ * τ) := by ring
      _ = (uNext p - uCurr p) / τ + κ * g * (uNext p - uCurr p) := by rw [div_mul_cancel₀ _ hτ.ne']
      _ = ε ^ 2 * discreteLaplacian L M uNext p + g * f (uCurr p) := by linarith
  have hnorm_eq := congrArg (discreteL2Norm L M) hrel
  rw [discreteL2Norm_smul, abs_of_pos (by positivity : 0 < 1 + κ * g * τ)] at hnorm_eq
  have hf_l2 : discreteL2Norm L M (fun p ↦ f (uCurr p)) ≤ L * supNormIcc β f :=
    (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
        (abs_le.mp ((abs_apply_le_norm uCurr p).trans huCurr))) hL)
  have hrhs : discreteL2Norm L M
        (ε ^ 2 • discreteLaplacian L M uNext + g • (fun p ↦ f (uCurr p))) ≤
      ε ^ 2 * discreteL2Norm L M (discreteLaplacian L M uNext) + G * L * supNormIcc β f := by
    refine (discreteL2Norm_add_le L M _ _).trans ?_
    rw [discreteL2Norm_smul, discreteL2Norm_smul, abs_of_nonneg (sq_nonneg ε), abs_of_pos hg]
    linarith [mul_le_mul hG hf_l2 (discreteL2Norm_nonneg L M _) (hg.le.trans hG)]
  linarith [mul_nonneg (by positivity : 0 ≤ κ * g * τ)
    (discreteL2Norm_nonneg L M (discreteTimeDiff τ uNext uCurr))]

/-- Explicit positive constant $M > 0$ bounding $\|\delta_t u^{n+1}\| + \|\Delta_h u^{n+1}\|$ on
$0 \le n < \lfloor T / \tau \rfloor$, depending only on $L$, $T$, $\varepsilon$, $\beta$,
$\kappa$, $C_*$, $\|f\|_{C^1[-\beta, \beta]}$, $E(u_{\mathrm{init}})$, and
$\|\Delta u_{\mathrm{init}}\|_{L^2(\Omega)}$. -/
@[expose]
noncomputable def sESAV1H2Bound (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  let G := savWeightUpperBound L ε β F uInit
  let rate := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  (1 + ε ^ 2) * Real.exp (rate * T / 2) * (continuousL2Norm L (continuousLaplacian uInit) + 1) +
    G * |L| * supNormIcc β f

/-- Definitional unfolding of `sESAV1H2Bound`. -/
theorem sESAV1H2Bound_def (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    sESAV1H2Bound L T ε β κ F f uInit =
      (1 + ε ^ 2) * Real.exp ((κ * savWeightUpperBound L ε β F uInit +
        (2 * L * savWeightUpperBound L ε β F uInit * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) *
        T / 2) * (continuousL2Norm L (continuousLaplacian uInit) + 1) +
      savWeightUpperBound L ε β F uInit * |L| * supNormIcc β f := rfl

/-- Strict positivity $0 < \mathrm{sESAV1H2Bound}$. -/
theorem sESAV1H2Bound_pos (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    0 < sESAV1H2Bound L T ε β κ F f uInit := by
  rw [sESAV1H2Bound_def]
  have h1 : 0 < 1 + ε ^ 2 := by positivity
  have h2 : 0 < Real.exp ((κ * savWeightUpperBound L ε β F uInit +
      (2 * L * savWeightUpperBound L ε β F uInit * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)) *
      T / 2) := Real.exp_pos _
  have h3 : 0 < continuousL2Norm L (continuousLaplacian uInit) + 1 :=
    add_pos_of_nonneg_of_pos (continuousL2Norm_nonneg L _) zero_lt_one
  have h4 : 0 ≤ savWeightUpperBound L ε β F uInit * |L| * supNormIcc β f :=
    mul_nonneg (mul_nonneg (savWeightUpperBound_pos L ε β F uInit).le (abs_nonneg L))
      (supNormIcc_nonneg β f)
  positivity

/-- **Uniform discrete $H^2$ and time-difference stability of `sESAV1`**: for fixed $T > 0$,
$0 < L$, $0 < \varepsilon$, $0 < \tau$, $L$-periodic $u_{\mathrm{init}} \in C^4(\mathbb{R}^2)$
with $|u_{\mathrm{init}}| \le \beta$, $F$ $C^2$ at every point of $[-\beta, \beta]$, $f$
satisfying $f(\beta) \le 0 \le f(-\beta)$ and $C^1$ at every point of $[-\beta, \beta]$,
$\|f'\|_{C[-\beta, \beta]} \le \kappa$, and
$\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$,
every step with $n + 1 \le \lfloor T / \tau \rfloor$ satisfies
$$\|\delta_t u^{n+1}\| + \|\Delta_h u^{n+1}\| \le \mathrm{sESAV1H2Bound}.$$ -/
theorem sESAV1_h2_and_timeDiff_le
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ)
    (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s)
    {n : ℕ} (hn : n + 1 ≤ Nat.floor (T / τ)) :
    discreteL2Norm L M (discreteTimeDiff τ (u (n + 1)) (u n)) +
      discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) ≤
      sESAV1H2Bound L T ε β κ F f uInit := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hu0 : ‖gridRestrict L M uInit‖ ≤ β :=
    norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint L M p)
  let G := savWeightUpperBound L ε β F uInit
  let rate := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  have hrate0 : 0 ≤ rate := add_nonneg (mul_nonneg hκ0 (savWeightUpperBound_pos L ε β F uInit).le)
    (div_nonneg (sq_nonneg _) (by positivity))
  have hrec : ∀ k : ℕ, (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 ≤
      (1 + rate * τ) ^ k *
        (discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit))) ^ 2 := fun k ↦ by
    induction k with
    | zero => simp [hroll.initU]
    | succ k ih =>
      have hu_k := norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll k
      have hg_k := (savWeight_le_savWeightUpperBound hL hτ huInit hper hF_reg hmbp hf_reg hκ
        hInit_bound hM hroll k).2
      exact (discreteLaplacian_sq_le_of_isSESAV1Step hL hε hκ0 hτ hf_reg hu_k hg_k
        (hroll.step k)).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
        (by rw [pow_succ']; ring))
  have hpow_exp : (1 + rate * τ) ^ (n + 1) ≤ (Real.exp (rate * T / 2)) ^ 2 := by
    have h2 : (1 + rate * τ) ^ (n + 1) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (rate * τ)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (rate * τ)]) (n + 1)
    have hnτ : ((n + 1 : ℕ) : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
      ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
    exact h2.trans ((Real.exp_le_exp.mpr (by
      calc ((n + 1 : ℕ) : ℝ) * (rate * τ) = rate * (((n + 1 : ℕ) : ℝ) * τ) := by ring
        _ ≤ rate * T := mul_le_mul_of_nonneg_left hnτ hrate0)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring))
  have hinit_lap := (satisfiesInitMeshApprox_of_meshStep_le hL huInit hper
    (contDiff_comp_of_contDiffAt_Icc (huInit.of_le (by norm_cast)) hInit_bound hF_reg) hM).2
  have hlap_bound : discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) ≤
      Real.exp (rate * T / 2) * (continuousL2Norm L (continuousLaplacian uInit) + 1) := by
    have hsqrt := Real.sqrt_le_sqrt
      ((hrec (n + 1)).trans (mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)))
    rw [Real.sqrt_sq (discreteL2Norm_nonneg L M _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (discreteL2Norm_nonneg L M _))] at hsqrt
    exact hsqrt.trans (mul_le_mul_of_nonneg_left hinit_lap (Real.exp_pos _).le)
  have htd := discreteTimeDiff_l2_le_of_isSESAV1Step hL.le hκ0 hτ
    (fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt)
    (norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll n)
    (savWeight_le_savWeightUpperBound hL hτ huInit hper hF_reg hmbp hf_reg hκ
      hInit_bound hM hroll n).2 (hroll.step n)
  rw [sESAV1H2Bound_def, abs_of_pos hL]
  have hmul_lap := mul_le_mul_of_nonneg_left hlap_bound (by positivity : 0 ≤ 1 + ε ^ 2)
  dsimp only [G, rate] at htd hmul_lap; linarith

/-- Explicit positive uniform lower bound constant $G_* > 0$ on `savWeight` up to terminal time
$T > 0$:
$$G_* = \exp\!\bigl(-C_* - G^* \|f\|_{C[-\beta, \beta]} |L| M T
  - L^2 \|F\|_{C[-\beta, \beta]}\bigr).$$ -/
@[expose]
noncomputable def savWeightLowerBound (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) : ℝ :=
  Real.exp (-potentialLowerBound L β F -
    savWeightUpperBound L ε β F uInit * supNormIcc β f * |L| *
      sESAV1H2Bound L T ε β κ F f uInit * T - L ^ 2 * supNormIcc β F)

/-- Definitional unfolding of `savWeightLowerBound`. -/
theorem savWeightLowerBound_def (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    savWeightLowerBound L T ε β κ F f uInit =
      Real.exp (-potentialLowerBound L β F -
        savWeightUpperBound L ε β F uInit * supNormIcc β f * |L| *
          sESAV1H2Bound L T ε β κ F f uInit * T - L ^ 2 * supNormIcc β F) := rfl

/-- Strict positivity $0 < G_*$. -/
theorem savWeightLowerBound_pos (L T ε β κ : ℝ) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) :
    0 < savWeightLowerBound L T ε β κ F f uInit := Real.exp_pos _

/-- **Uniform positive lower bound on `savWeight` up to terminal time $T > 0$**: under the
hypotheses of `sESAV1_h2_and_timeDiff_le`, for all $n \le \lfloor T / \tau \rfloor$,
$$0 < G_* \le g(u^n, s^n).$$ -/
theorem savWeightLowerBound_le_savWeight
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ)
    (huInit : ContDiff ℝ 4 uInit) (hper : IsPeriodic2D L uInit)
    (hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    savWeightLowerBound L T ε β κ F f uInit ≤ savWeight L M F (u n) (s n) := by
  have hu0 : ‖gridRestrict L M uInit‖ ≤ β :=
    norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint L M p)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  let G := savWeightUpperBound L ε β F uInit
  let F0 := supNormIcc β f
  let MH2 := sESAV1H2Bound L T ε β κ F f uInit
  have hG_pos : 0 < G := savWeightUpperBound_pos L ε β F uInit
  have hF0_nn : 0 ≤ F0 := supNormIcc_nonneg β f
  have hMH2_pos : 0 < MH2 := sESAV1H2Bound_pos L T ε β κ F f uInit
  have hs_rec : ∀ k : ℕ, k ≤ Nat.floor (T / τ) →
      s 0 - G * F0 * L * MH2 * (k : ℝ) * τ ≤ s k := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hih := ih (Nat.le_of_succ_le hk1)
      obtain ⟨_, hs_step⟩ := (isSESAV1Step_iff_var hτ).mp (hroll.step k)
      have hsub_eq : u (k + 1) - u k = τ • discreteTimeDiff τ (u (k + 1)) (u k) := by
        ext p; simp only [Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
          mul_div_cancel₀ _ hτ.ne']
      have hu_k := norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll k
      have hf_l2 : discreteL2Norm L M (fun p ↦ f (u k p)) ≤ L * F0 :=
        (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
          (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
            (abs_le.mp ((abs_apply_le_norm (u k) p).trans hu_k))) hL.le)
      have hh2 := sESAV1_h2_and_timeDiff_le hL hT hε hτ huInit hper hF_reg hmbp hf_reg hκ
        hInit_bound hM hroll hk1
      have htd_le : discreteL2Norm L M (discreteTimeDiff τ (u (k + 1)) (u k)) ≤ MH2 := by
        linarith [discreteL2Norm_nonneg L M (discreteLaplacian L M (u (k + 1)))]
      have hinner_le : discreteInner L M (fun p ↦ f (u k p)) (u (k + 1) - u k) ≤
          F0 * L * MH2 * τ := by
        rw [hsub_eq, discreteInner_smul_right]
        have hcs := ((le_abs_self _).trans
          (abs_discreteInner_le L M (fun p ↦ f (u k p))
            (discreteTimeDiff τ (u (k + 1)) (u k)))).trans
          (mul_le_mul hf_l2 htd_le (discreteL2Norm_nonneg L M _) (mul_nonneg hL.le hF0_nn))
        linarith [mul_le_mul_of_nonneg_left hcs hτ.le]
      obtain ⟨hg_pos, hg_le⟩ := savWeight_le_savWeightUpperBound hL hτ huInit hper hF_reg hmbp
        hf_reg hκ hInit_bound hM hroll k
      have hterm_le : savWeight L M F (u k) (s k) *
          discreteInner L M (fun p ↦ f (u k p)) (u (k + 1) - u k) ≤ G * F0 * L * MH2 * τ := by
        rcases le_or_gt 0 (discreteInner L M (fun p ↦ f (u k p)) (u (k + 1) - u k)) with hnn | hneg
        · exact (mul_le_mul hg_le hinner_le hnn hG_pos.le).trans_eq (by ring)
        · exact (mul_nonpos_of_nonneg_of_nonpos hg_pos.le hneg.le).trans (by positivity)
      rw [hs_step, Nat.cast_add, Nat.cast_one]; linarith
  have hs_n := hs_rec n hn
  have hnτ : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have hprod_le : (G * F0 * L * MH2) * ((n : ℝ) * τ) ≤ (G * F0 * L * MH2) * T :=
    mul_le_mul_of_nonneg_left hnτ (by positivity)
  have hs0_ge : -potentialLowerBound L β F ≤ s 0 := by
    rw [hroll.initS, potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu0
  have hE1_le := discretePotentialEnergy_le_mul_supNormIcc L hF_cont
    (norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll n)
  rw [savWeightLowerBound_def, abs_of_pos hL, savWeight_eq_exp_sub]
  dsimp only [G, F0, MH2] at hs_n hprod_le
  exact Real.exp_le_exp.mpr (by linarith)

/-- Fixed-mesh upper bound constant $G_h^* = \exp(E_h(u_0) + C_*) > 0$ on `savWeight`
for an arbitrary discrete initial datum $u_0$ without assuming $h \le h_0$. -/
@[expose]
noncomputable def savWeightUpperBoundFixedMesh (L ε β : ℝ) (M : ℕ) [NeZero M] (F : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  Real.exp (discreteAllenCahnEnergy L M ε F u0 + potentialLowerBound L β F)

/-- Definitional unfolding of `savWeightUpperBoundFixedMesh`. -/
theorem savWeightUpperBoundFixedMesh_def (L ε β : ℝ) (M : ℕ) [NeZero M] (F : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) :
    savWeightUpperBoundFixedMesh L ε β M F u0 =
      Real.exp (discreteAllenCahnEnergy L M ε F u0 + potentialLowerBound L β F) := rfl

/-- Strict positivity $0 < \mathrm{savWeightUpperBoundFixedMesh}$. -/
theorem savWeightUpperBoundFixedMesh_pos (L ε β : ℝ) (M : ℕ) [NeZero M] (F : ℝ → ℝ)
    (u0 : ZMod M × ZMod M → ℝ) :
    0 < savWeightUpperBoundFixedMesh L ε β M F u0 := Real.exp_pos _

/-- Fixed-mesh positive constant bounding $\|\delta_t u^{n+1}\| + \|\Delta_h u^{n+1}\|$ on
$0 \le n < \lfloor T / \tau \rfloor$ for arbitrary `[NeZero M]` and discrete initial datum $u_0$. -/
@[expose]
noncomputable def sESAV1H2BoundFixedMesh (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  let rate := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  (1 + ε ^ 2) * Real.exp (rate * T / 2) * discreteL2Norm L M (discreteLaplacian L M u0) +
    G * |L| * supNormIcc β f

/-- Definitional unfolding of `sESAV1H2BoundFixedMesh`. -/
theorem sESAV1H2BoundFixedMesh_def (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) :
    sESAV1H2BoundFixedMesh L T ε β κ M F f u0 =
      (1 + ε ^ 2) * Real.exp ((κ * savWeightUpperBoundFixedMesh L ε β M F u0 +
        (2 * L * savWeightUpperBoundFixedMesh L ε β M F u0 * derivSupNorm β f) ^ 2 /
          (2 * ε ^ 2)) * T / 2) * discreteL2Norm L M (discreteLaplacian L M u0) +
      savWeightUpperBoundFixedMesh L ε β M F u0 * |L| * supNormIcc β f := rfl

/-- Nonnegativity $0 \le \mathrm{sESAV1H2BoundFixedMesh}$. -/
theorem sESAV1H2BoundFixedMesh_nonneg (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) :
    0 ≤ sESAV1H2BoundFixedMesh L T ε β κ M F f u0 := by
  rw [sESAV1H2BoundFixedMesh_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (discreteL2Norm_nonneg L M _))
    (mul_nonneg (mul_nonneg (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le (abs_nonneg L))
      (supNormIcc_nonneg β f))

/-- **Fixed-mesh discrete $H^2$ and time-difference stability of `sESAV1`**: holds for every
`[NeZero M]` and every discrete initial state `u0` with `‖u0‖ ≤ β`, without `h ≤ h₀`. -/
theorem sESAV1_h2_and_timeDiff_le_fixedMesh
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ)
    (hF_cont : ContinuousOn F (Set.Icc (-β) β)) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s)
    {n : ℕ} (hn : n + 1 ≤ Nat.floor (T / τ)) :
    discreteL2Norm L M (discreteTimeDiff τ (u (n + 1)) (u n)) +
      discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) ≤
      sESAV1H2BoundFixedMesh L T ε β κ M F f u0 := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  let rate := κ * G + (2 * L * G * derivSupNorm β f) ^ 2 / (2 * ε ^ 2)
  have hrate0 : 0 ≤ rate := add_nonneg
    (mul_nonneg hκ0 (savWeightUpperBoundFixedMesh_pos L ε β M F u0).le)
    (div_nonneg (sq_nonneg _) (by positivity))
  have hg_all : ∀ k : ℕ, savWeight L M F (u k) (s k) ≤ G := fun k ↦
    savWeight_le_exp_discreteAllenCahnEnergy hL hτ hF_cont hmbp hf_reg hκ hu0 hroll k
  have hrec : ∀ k : ℕ, (discreteL2Norm L M (discreteLaplacian L M (u k))) ^ 2 ≤
      (1 + rate * τ) ^ k * (discreteL2Norm L M (discreteLaplacian L M u0)) ^ 2 := fun k ↦ by
    induction k with
    | zero => simp [hroll.initU]
    | succ k ih =>
      have hu_k := norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll k
      exact (discreteLaplacian_sq_le_of_isSESAV1Step hL hε hκ0 hτ hf_reg hu_k (hg_all k)
        (hroll.step k)).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
        (by rw [pow_succ']; ring))
  have hpow_exp : (1 + rate * τ) ^ (n + 1) ≤ (Real.exp (rate * T / 2)) ^ 2 := by
    have h2 : (1 + rate * τ) ^ (n + 1) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (rate * τ)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (rate * τ)]) (n + 1)
    have hnτ : ((n + 1 : ℕ) : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
      ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
    exact h2.trans ((Real.exp_le_exp.mpr (by
      calc ((n + 1 : ℕ) : ℝ) * (rate * τ) = rate * (((n + 1 : ℕ) : ℝ) * τ) := by ring
        _ ≤ rate * T := mul_le_mul_of_nonneg_left hnτ hrate0)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring))
  have hlap_bound : discreteL2Norm L M (discreteLaplacian L M (u (n + 1))) ≤
      Real.exp (rate * T / 2) * discreteL2Norm L M (discreteLaplacian L M u0) := by
    have hsqrt := Real.sqrt_le_sqrt
      ((hrec (n + 1)).trans (mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)))
    rwa [Real.sqrt_sq (discreteL2Norm_nonneg L M _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (discreteL2Norm_nonneg L M _))] at hsqrt
  have htd := discreteTimeDiff_l2_le_of_isSESAV1Step hL.le hκ0 hτ
    (fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt)
    (norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll n) (hg_all n) (hroll.step n)
  rw [sESAV1H2BoundFixedMesh_def, abs_of_pos hL]
  have hmul_lap := mul_le_mul_of_nonneg_left hlap_bound (by positivity : 0 ≤ 1 + ε ^ 2)
  dsimp only [G, rate] at htd hmul_lap; linarith

/-- Fixed-mesh positive lower bound on `savWeight` up to terminal time $T > 0$ for any
`[NeZero M]` and discrete initial datum $u_0$. -/
@[expose]
noncomputable def savWeightLowerBoundFixedMesh (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) : ℝ :=
  Real.exp (-potentialLowerBound L β F -
    savWeightUpperBoundFixedMesh L ε β M F u0 * supNormIcc β f * |L| *
      sESAV1H2BoundFixedMesh L T ε β κ M F f u0 * T - L ^ 2 * supNormIcc β F)

/-- Definitional unfolding of `savWeightLowerBoundFixedMesh`. -/
theorem savWeightLowerBoundFixedMesh_def (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) :
    savWeightLowerBoundFixedMesh L T ε β κ M F f u0 =
      Real.exp (-potentialLowerBound L β F -
        savWeightUpperBoundFixedMesh L ε β M F u0 * supNormIcc β f * |L| *
          sESAV1H2BoundFixedMesh L T ε β κ M F f u0 * T - L ^ 2 * supNormIcc β F) := rfl

/-- Strict positivity $0 < \mathrm{savWeightLowerBoundFixedMesh}$. -/
theorem savWeightLowerBoundFixedMesh_pos (L T ε β κ : ℝ) (M : ℕ) [NeZero M]
    (F f : ℝ → ℝ) (u0 : ZMod M × ZMod M → ℝ) :
    0 < savWeightLowerBoundFixedMesh L T ε β κ M F f u0 := Real.exp_pos _

/-- **Fixed-mesh positive lower bound on `savWeight` up to terminal time $T > 0$**: for every
`[NeZero M]` and discrete initial datum $u_0$ with $\|u_0\|_\infty \le \beta$ (no $h \le h_0$
hypothesis), $0 < G_{*,h} \le g(u^n, s^n)$ for $n \le \lfloor T / \tau \rfloor$. -/
theorem savWeightLowerBoundFixedMesh_le_savWeight
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hτ : 0 < τ)
    (hF_cont : ContinuousOn F (Set.Icc (-β) β)) (hmbp : SatisfiesMBPCondition β f)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x) (hκ : derivSupNorm β f ≤ κ)
    (hu0 : ‖u0‖ ≤ β) (hroll : IsSESAV1Rollout L ε κ τ M F f u0 u s)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    savWeightLowerBoundFixedMesh L T ε β κ M F f u0 ≤ savWeight L M F (u n) (s n) := by
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  let G := savWeightUpperBoundFixedMesh L ε β M F u0
  let F0 := supNormIcc β f
  let MH2 := sESAV1H2BoundFixedMesh L T ε β κ M F f u0
  have hG_pos : 0 < G := savWeightUpperBoundFixedMesh_pos L ε β M F u0
  have hF0_nn : 0 ≤ F0 := supNormIcc_nonneg β f
  have hMH2_nn : 0 ≤ MH2 := sESAV1H2BoundFixedMesh_nonneg L T ε β κ M F f u0
  have hs_rec : ∀ k : ℕ, k ≤ Nat.floor (T / τ) →
      s 0 - G * F0 * L * MH2 * (k : ℝ) * τ ≤ s k := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hih := ih (Nat.le_of_succ_le hk1)
      obtain ⟨_, hs_step⟩ := (isSESAV1Step_iff_var hτ).mp (hroll.step k)
      have hsub_eq : u (k + 1) - u k = τ • discreteTimeDiff τ (u (k + 1)) (u k) := by
        ext p; simp only [Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
          mul_div_cancel₀ _ hτ.ne']
      have hu_k := norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll k
      have hf_l2 : discreteL2Norm L M (fun p ↦ f (u k p)) ≤ L * F0 :=
        (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
          (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
            (abs_le.mp ((abs_apply_le_norm (u k) p).trans hu_k))) hL.le)
      have hh2 := sESAV1_h2_and_timeDiff_le_fixedMesh hL hT hε hτ hF_cont hmbp hf_reg hκ
        hu0 hroll hk1
      have htd_le : discreteL2Norm L M (discreteTimeDiff τ (u (k + 1)) (u k)) ≤ MH2 := by
        linarith [discreteL2Norm_nonneg L M (discreteLaplacian L M (u (k + 1)))]
      have hinner_le : discreteInner L M (fun p ↦ f (u k p)) (u (k + 1) - u k) ≤
          F0 * L * MH2 * τ := by
        rw [hsub_eq, discreteInner_smul_right]
        have hcs := ((le_abs_self _).trans
          (abs_discreteInner_le L M (fun p ↦ f (u k p))
            (discreteTimeDiff τ (u (k + 1)) (u k)))).trans
          (mul_le_mul hf_l2 htd_le (discreteL2Norm_nonneg L M _) (mul_nonneg hL.le hF0_nn))
        linarith [mul_le_mul_of_nonneg_left hcs hτ.le]
      have hg_pos : 0 < savWeight L M F (u k) (s k) := savWeight_pos L M F (u k) (s k)
      have hg_le : savWeight L M F (u k) (s k) ≤ G :=
        savWeight_le_exp_discreteAllenCahnEnergy hL hτ hF_cont hmbp hf_reg hκ hu0 hroll k
      have hterm_le : savWeight L M F (u k) (s k) *
          discreteInner L M (fun p ↦ f (u k p)) (u (k + 1) - u k) ≤ G * F0 * L * MH2 * τ := by
        rcases le_or_gt 0 (discreteInner L M (fun p ↦ f (u k p)) (u (k + 1) - u k)) with hnn | hneg
        · exact (mul_le_mul hg_le hinner_le hnn hG_pos.le).trans_eq (by ring)
        · exact (mul_nonpos_of_nonneg_of_nonpos hg_pos.le hneg.le).trans (by positivity)
      rw [hs_step, Nat.cast_add, Nat.cast_one]; linarith
  have hs_n := hs_rec n hn
  have hnτ : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have hprod_le : (G * F0 * L * MH2) * ((n : ℝ) * τ) ≤ (G * F0 * L * MH2) * T :=
    mul_le_mul_of_nonneg_left hnτ (by positivity)
  have hs0_ge : -potentialLowerBound L β F ≤ s 0 := by
    rw [hroll.initS, potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu0
  have hE1_le := discretePotentialEnergy_le_mul_supNormIcc L hF_cont
    (norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll n)
  rw [savWeightLowerBoundFixedMesh_def, abs_of_pos hL, savWeight_eq_exp_sub]
  dsimp only [G, F0, MH2] at hs_n hprod_le
  exact Real.exp_le_exp.mpr (by linarith)

end UniformWeightAndH2Bounds

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness** on the cubic double-well Allen–Cahn equation
($F(u) = \frac{1}{4}(u^2 - 1)^2$, $f(u) = u - u^3$, $\beta = 1$, $\kappa = 2 = \|f'\|_{C[-1, 1]}$,
$L = 1$, $T = 1$, $\varepsilon = 1$, $\tau = 1/10$) with spatially non-constant smooth periodic
initial datum $u_{\mathrm{init}}(x, y) = \frac{1}{2}\cos(2\pi x)\cos(2\pi y)$: there exists a
non-degenerate 2D periodic mesh (`M ≥ 4`) whose nodal initial state is spatially non-constant and
whose canonical `sESAV1` rollout simultaneously satisfies modified-energy dissipation, the discrete
MBP, uniform two-sided `savWeight` bounds, and the discrete $H^2$ / time-difference bound. -/
theorem exists_doubleWell_sESAV1_joint_witness :
    let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
    let f : ℝ → ℝ := fun u ↦ u - u ^ 3
    let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
    ∃ (M : ℕ) (_ : NeZero M), 4 ≤ M ∧ meshStep 1 M ≤ initMeshThreshold 1 1 F uInit ∧
      (∃ p q : ZMod M × ZMod M, gridRestrict 1 M uInit p ≠ gridRestrict 1 M uInit q) ∧
      let u : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) n).1
      let s : ℕ → ℝ := fun n ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) n).2
      IsSESAV1Rollout 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) u s ∧
      Antitone (fun n ↦ savModifiedEnergy 1 M 1 (u n) (s n)) ∧ (∀ n : ℕ, ‖u n‖ ≤ 1) ∧
      (∀ n : ℕ, n ≤ 10 → savWeightLowerBound 1 1 1 1 2 F f uInit ≤ savWeight 1 M F (u n) (s n) ∧
        savWeight 1 M F (u n) (s n) ≤ savWeightUpperBound 1 1 1 F uInit) ∧
      (∀ n : ℕ, n + 1 ≤ 10 →
        discreteL2Norm 1 M (discreteTimeDiff (1 / 10) (u (n + 1)) (u n)) +
          discreteL2Norm 1 M (discreteLaplacian 1 M (u (n + 1))) ≤
          sESAV1H2Bound 1 1 1 1 2 F f uInit) := by
  dsimp only
  let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
  let f : ℝ → ℝ := fun u ↦ u - u ^ 3
  let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hτ : (0 : ℝ) < 1 / 10 := by norm_num
  have huInit_c4 : ContDiff ℝ 4 uInit := by
    have heq : uInit = fun p : ℝ × ℝ ↦
        (1 / 2) * Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2) := by
      ext p; simp [uInit, decayingMode2D_def]
    rw [heq]; fun_prop
  have hper : IsPeriodic2D 1 uInit :=
    (isClassicalAllenCahnSolution_decayingMode2D zero_lt_one 1 1).periodic 0 ⟨le_rfl, zero_le_one⟩
  have hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ 1 :=
    (decayingMode2D_energy_and_mbp zero_lt_one zero_le_one).2.2 0 ⟨le_rfl, zero_le_one⟩
  have hF_reg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 F x := fun _ _ ↦ by
    dsimp only [F]; fun_prop
  have hf_reg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 f x := fun _ _ ↦ by
    dsimp only [f]; fun_prop
  have hmbp : SatisfiesMBPCondition 1 f := by
    rw [satisfiesMBPCondition_def]; dsimp only [f]; norm_num
  have hκ : derivSupNorm 1 f ≤ 2 := derivSupNorm_doubleWell_one.le
  have hh0_pos : 0 < initMeshThreshold 1 1 F uInit :=
    initMeshThreshold_pos_of_contDiffAt_Icc hL huInit_c4 hper hInit_bound hF_reg
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / initMeshThreshold 1 1 F uInit)
  let K : ℕ := max 1 K₀
  have hK_pos : 1 ≤ K := le_max_left 1 K₀
  let M : ℕ := 4 * K
  let instM : NeZero M := ⟨by omega⟩
  have hM_step : meshStep 1 M ≤ initMeshThreshold 1 1 F uInit := by
    rw [meshStep_def]
    have hgt : 1 / initMeshThreshold 1 1 F uInit < (M : ℝ) :=
      hK₀.trans_le ((Nat.cast_le.mpr (le_max_right 1 K₀)).trans (Nat.cast_le.mpr (by omega)))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr ((div_lt_iff₀' hh0_pos).mp hgt).le
  have hnonconst : ∃ p q : ZMod M × ZMod M,
      gridRestrict 1 M uInit p ≠ gridRestrict 1 M uInit q := by
    refine ⟨(0, 0), (((2 * K : ℕ) : ZMod M), 0), ?_⟩
    have hp0 : gridRestrict 1 M uInit (0, 0) = 1 / 2 := by
      simp [gridRestrict_apply, uInit, decayingMode2D_def]
    have hval : (((2 * K : ℕ) : ZMod M)).val = 2 * K := ZMod.val_natCast_of_lt (by omega)
    have hcoord : ((2 * K : ℕ) : ℝ) * meshStep 1 M = 1 / 2 := by
      rw [meshStep_def, show (M : ℝ) = 4 * (K : ℝ) by dsimp only [M]; push_cast; ring]
      have hK0_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hK0_ne]; ring
    have hq0 : gridRestrict 1 M uInit (((2 * K : ℕ) : ZMod M), 0) = -1 / 2 := by
      simp only [gridRestrict_apply, gridPoint_def, hval, ZMod.val_zero, Nat.cast_zero, zero_mul,
        hcoord, uInit, decayingMode2D_def, mul_zero, zero_div, Real.exp_zero, Real.cos_zero,
        div_one, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      ring
    rw [hp0, hq0]; norm_num
  refine ⟨M, instM, by omega, hM_step, hnonconst, ?_⟩
  let u : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) n).1
  let s : ℕ → ℝ :=
    fun n ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) n).2
  have hroll : IsSESAV1Rollout 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) u s :=
    isSESAV1Rollout_sESAV1Seq F f (gridRestrict 1 M uInit) hL (by norm_num) hτ
  have hfloor : Nat.floor ((1 : ℝ) / (1 / 10 : ℝ)) = 10 := by norm_num
  have hu0 : ‖gridRestrict 1 M uInit‖ ≤ 1 :=
    norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint 1 M p)
  refine ⟨hroll, savModifiedEnergy_antitone_of_isSESAV1Rollout (by norm_num) hτ hroll,
    norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0 hroll, ?_, ?_⟩
  · intro n hn
    have hn' : n ≤ Nat.floor ((1 : ℝ) / (1 / 10 : ℝ)) := by rwa [hfloor]
    exact ⟨savWeightLowerBound_le_savWeight hL hL hL hτ huInit_c4 hper hF_reg hmbp hf_reg hκ
      hInit_bound hM_step hroll hn',
      (savWeight_le_savWeightUpperBound hL hτ huInit_c4 hper hF_reg hmbp hf_reg hκ
        hInit_bound hM_step hroll n).2⟩
  · intro n hn
    have hn' : n + 1 ≤ Nat.floor ((1 : ℝ) / (1 / 10 : ℝ)) := by rwa [hfloor]
    exact sESAV1_h2_and_timeDiff_le hL hL hL hτ huInit_c4 hper hF_reg hmbp hf_reg hκ
      hInit_bound hM_step hroll hn'

end JointWitness

end Papers.arxiv_2203_06829
