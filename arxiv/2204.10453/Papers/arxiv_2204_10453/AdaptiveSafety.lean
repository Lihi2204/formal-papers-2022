module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2204_10453.AdaptationBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Robust-Adaptive Control Barrier Functions and Adaptive Safety

This module formalizes under standard Lean axioms the robust-adaptive control barrier function
(raCBF) forward-invariance theory (Section 2, Eqs. (4)–(5), and Section 4, `Theorem 4`) from Black,
Arabi, and Panagou, *Fixed-Time Parameter Adaptation for Safe Control Synthesis*
(`arXiv:2204.10453v2`). The trajectory-level counterexamples continue in
`Papers.arxiv_2204_10453.SafetyCounterexamples`. See `Papers/arxiv_2204_10453/README.md` for
detailed formalization notes.

## Main declarations

- **Global differentiability of `cor1Eta` and time-varying shrunken barrier chain rule**:
  `hasDerivAt_cor1Eta_of_two_lt`, `hasDerivWithinAt_cor1Eta_of_two_lt`, `continuousOn_cor1Eta`,
  `shrunkenBarrier_diagonal_onesVec`, `hasDerivWithinAt_shrunkenBarrier_diagonal`,
  `hasDerivWithinAt_shrunkenBarrier`, `raCBF_trajectory_safeSet`.
- **Admissible parameter slice, worst-case Lie derivative bounds, and Theorem 4**:
  `admissibleParamSlice`, `isCompact_admissibleParamSlice`, `convex_admissibleParamSlice`,
  `mem_admissibleParamSlice_thetaStar`, `raCBFInfNu`, `exists_min_admissibleParamSlice`,
  `raCBFInfNu_le_lieDerivMat`, `raCBFBoxProjectedNu`, `raCBFBoxProjectedNu_le_lieDerivMat`,
  `raCBFUnprojectedNu`, `raCBFUnprojectedNu_le_lieDerivMat`, `raCBFMargin`,
  `cor1DiagEta`, `cor1DiagEtaDot`, `fxtDiagTimeBound`, `adaptive_safety_forward_invariance`,
  `adaptive_safety_raCBFInfNu`, `adaptive_safety_raCBFUnprojectedNu`,
  `adaptive_safety_raCBFBoxProjectedNu`.

## Source correspondence

- Source file: `root_colorless.tex` (`arXiv:2204.10453v2`):
  - Section 2, Eqs. (4)–(5) (time-varying shrunken safe set; `Remark 1` in `v1`):
    `hasDerivWithinAt_shrunkenBarrier`, `raCBF_trajectory_safeSet`.
  - Section 4, Theorem 4 (Eqs. (28)–(32)): `admissibleParamSlice`, `raCBFInfNu`,
    `raCBFBoxProjectedNu`, `raCBFUnprojectedNu`, `raCBFMargin`, `cor1DiagEta`, `cor1DiagEtaDot`,
    `adaptive_safety_forward_invariance`, and its specializations (`adaptive_safety_raCBFInfNu`,
    `adaptive_safety_raCBFUnprojectedNu`, `adaptive_safety_raCBFBoxProjectedNu`).
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2204_10453

/-! ## 1. Global Differentiability of `cor1Eta` and Time-Varying Barrier Chain Rule -/

section EtaDifferentiabilityAndChainRule

/-- For `2 < μ`, `cor1Eta` has two-sided derivative `cor1EtaDot` at every `t ≥ 0`, including at
the settling corner $t_0 = \mu\,\Xi / \sqrt{c_1 c_2}$ where both `cor1Eta` and `cor1EtaDot`
vanish. -/
theorem hasDerivAt_cor1Eta_of_two_lt {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {c₁ c₂ μ Veta0 t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 2 < μ)
    (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) (cor1EtaDot hΓ c₁ c₂ μ Veta0 t) t := by
  have hμ_pos : 0 < μ := by linarith
  let t₀ : ℝ := μ * cor1Xi c₁ c₂ μ Veta0 / √(c₁ * c₂)
  by_cases hne : t ≠ t₀
  · exact hasDerivAt_cor1Eta hΓ hc₁ hc₂ hμ_pos ht hne
  · push Not at hne
    subst hne
    have hsq_pos : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
    let r : ℝ := √(c₁ * c₂) / μ
    have hr_pos : 0 < r := div_pos hsq_pos hμ_pos
    have hxi_eq : cor1Xi c₁ c₂ μ Veta0 = r * t₀ := by
      dsimp only [r, t₀]; field_simp [hμ_pos.ne', hsq_pos.ne']
    have hA0 : cor1Angle c₁ c₂ μ Veta0 t₀ = 0 := by
      rw [cor1Angle_def, hxi_eq, sub_self, max_self]
    have hη0 : cor1Eta hΓ c₁ c₂ μ Veta0 t₀ = 0 := by
      rw [cor1Eta_def, hA0, Real.tan_zero, mul_zero, Real.zero_rpow hμ_pos.ne', mul_zero,
        Real.sqrt_zero]
    have hdot0 : cor1EtaDot hΓ c₁ c₂ μ Veta0 t₀ = 0 := by
      rw [cor1EtaDot_def, ite_eq_left hA0]
    rw [hdot0]
    have hright : HasDerivWithinAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) 0 (Ici t₀) t₀ := by
      refine (hasDerivWithinAt_const t₀ (Ici t₀) (0 : ℝ)).congr (fun τ (hτ : t₀ ≤ τ) ↦ ?_) hη0
      have hle : cor1Xi c₁ c₂ μ Veta0 - r * τ ≤ 0 := by
        rw [hxi_eq]; nlinarith [mul_le_mul_of_nonneg_left hτ hr_pos.le]
      rw [cor1Eta_def, cor1Angle_def]
      change √(2 * lambdaMax hΓ.isHermitian *
        (√(c₂ / c₁) * Real.tan (max (cor1Xi c₁ c₂ μ Veta0 - r * τ) 0)) ^ μ) = 0
      rw [max_eq_right hle, Real.tan_zero, mul_zero, Real.zero_rpow hμ_pos.ne', mul_zero,
        Real.sqrt_zero]
    have hleft : HasDerivWithinAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) 0 (Iic t₀) t₀ := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hlmax : 0 < lambdaMax hΓ.isHermitian := lambdaMax_pos_of_posDef hΓ
      let C : ℝ := √(2 * lambdaMax hΓ.isHermitian) * (2 * √(c₂ / c₁) * r) ^ (μ / 2)
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      have hexp_pos : 0 < μ / 2 - 1 := by linarith
      let maj : ℝ → ℝ := fun τ ↦ C * |t₀ - τ| ^ (μ / 2 - 1)
      have hmaj_cont : Continuous maj :=
        continuous_const.mul (((continuous_const.sub continuous_id).abs).rpow_const
          fun _ ↦ Or.inr hexp_pos.le)
      have hmaj0 : maj t₀ = 0 := by
        simp [maj, Real.zero_rpow hexp_pos.ne']
      have hlim_maj : Tendsto maj (𝓝[Iic t₀ \ {t₀}] t₀) (𝓝 0) :=
        (hmaj0 ▸ hmaj_cont.tendsto t₀).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim_maj
      have hopen : IsOpen {τ : ℝ | r * (t₀ - τ) < Real.pi / 3} :=
        isOpen_lt (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const
      have hmem : {τ : ℝ | r * (t₀ - τ) < Real.pi / 3} ∈ 𝓝 t₀ :=
        hopen.mem_nhds (by simp [Real.pi_pos])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with τ hτ hlt_pi3
      have hτ_lt : τ < t₀ := lt_of_le_of_ne hτ.1 hτ.2
      have hsub_pos : 0 < t₀ - τ := sub_pos.mpr hτ_lt
      let θ : ℝ := r * (t₀ - τ)
      have hθ_pos : 0 < θ := mul_pos hr_pos hsub_pos
      have hθ_lt : θ < Real.pi / 3 := hlt_pi3
      have hA_eq : cor1Angle c₁ c₂ μ Veta0 τ = θ := by
        rw [cor1Angle_def, hxi_eq, show r * t₀ - r * τ = θ by ring, max_eq_left hθ_pos.le]
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lt.le
        rwa [Real.cos_pi_div_three] at hanti
      have hcos_pos : 0 < Real.cos θ := by linarith
      have htan_nn : 0 ≤ Real.tan θ :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ_pos.le (by linarith [Real.pi_pos])
      have htan_le : Real.tan θ ≤ 2 * θ := by
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
        have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
        nlinarith
      have hbase_le : √(c₂ / c₁) * Real.tan θ ≤ (2 * √(c₂ / c₁) * r) * (t₀ - τ) := by
        calc √(c₂ / c₁) * Real.tan θ
            ≤ √(c₂ / c₁) * (2 * θ) := mul_le_mul_of_nonneg_left htan_le (Real.sqrt_nonneg _)
          _ = (2 * √(c₂ / c₁) * r) * (t₀ - τ) := by dsimp only [θ]; ring
      have hη_le : cor1Eta hΓ c₁ c₂ μ Veta0 τ ≤ C * (t₀ - τ) ^ (μ / 2) := by
        rw [cor1Eta_def, hA_eq, Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((√(c₂ / c₁) * Real.tan θ) ^ μ),
          ← Real.rpow_mul (by positivity), show μ * (1 / 2 : ℝ) = μ / 2 by ring]
        have hrpow_le := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : 0 ≤ μ / 2)
        rw [Real.mul_rpow (by positivity) hsub_pos.le] at hrpow_le
        calc √(2 * lambdaMax hΓ.isHermitian) * (√(c₂ / c₁) * Real.tan θ) ^ (μ / 2)
            ≤ √(2 * lambdaMax hΓ.isHermitian) *
                ((2 * √(c₂ / c₁) * r) ^ (μ / 2) * (t₀ - τ) ^ (μ / 2)) :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)
          _ = C * (t₀ - τ) ^ (μ / 2) := by dsimp only [C]; ring
      rw [slope_def_field, hη0, sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (cor1Eta_nonneg hΓ c₁ c₂ μ Veta0 τ),
        show |τ - t₀| = t₀ - τ by rw [abs_sub_comm, abs_of_pos hsub_pos]]
      calc cor1Eta hΓ c₁ c₂ μ Veta0 τ / (t₀ - τ)
          ≤ (C * (t₀ - τ) ^ (μ / 2)) / (t₀ - τ) :=
            div_le_div_of_nonneg_right hη_le hsub_pos.le
        _ = C * ((t₀ - τ) ^ (μ / 2) / (t₀ - τ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_div_assoc]
        _ = maj τ := by
            dsimp only [maj]
            rw [← Real.rpow_sub hsub_pos, abs_of_pos hsub_pos]
    have hunion := hright.union hleft
    have huniv : Ici t₀ ∪ Iic t₀ = Set.univ :=
      Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt t₀ s |>.imp id le_of_lt⟩
    rwa [huniv, hasDerivWithinAt_univ] at hunion

/-- Right-hand derivative of `cor1Eta` at every `t ≥ 0` when `2 < μ` (no corner exclusion). -/
theorem hasDerivWithinAt_cor1Eta_of_two_lt {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {c₁ c₂ μ Veta0 t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 2 < μ)
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ)
      (cor1EtaDot hΓ c₁ c₂ μ Veta0 t) (Ici t) t :=
  (hasDerivAt_cor1Eta_of_two_lt hΓ hc₁ hc₂ hμ ht).hasDerivWithinAt

/-- Strict positivity `t > 0` specialization of `hasDerivAt_cor1Eta_of_two_lt`. -/
theorem hasDerivAt_cor1Eta_of_two_lt_of_pos {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {c₁ c₂ μ Veta0 t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 2 < μ)
    (ht : 0 < t) :
    HasDerivAt (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) (cor1EtaDot hΓ c₁ c₂ μ Veta0 t) t :=
  hasDerivAt_cor1Eta_of_two_lt hΓ hc₁ hc₂ hμ ht.le

/-- Continuity of `cor1Eta` on `[0, ∞)` when `2 < μ`, `0 < c₁`, and `0 < c₂`. -/
theorem continuousOn_cor1Eta {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {c₁ c₂ μ Veta0 : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 2 < μ) :
    ContinuousOn (fun τ ↦ cor1Eta hΓ c₁ c₂ μ Veta0 τ) (Ici 0) :=
  fun _ ht ↦ (hasDerivAt_cor1Eta_of_two_lt hΓ hc₁ hc₂ hμ ht).continuousAt.continuousWithinAt

/-- Explicit trace formula for `shrunkenBarrier` along `η • onesVec p` with diagonal `Γ`. -/
theorem shrunkenBarrier_diagonal_onesVec {n p : ℕ} (h : Euc n → ℝ) (d : Fin p → ℝ)
    (x : Euc n) (c : ℝ) :
    shrunkenBarrier h (Matrix.diagonal d) x (c • onesVec p) =
      h x - (1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal d)⁻¹ * c ^ 2 := by
  rw [shrunkenBarrier_def, inner_smul_onesVec_inv_diagonal_eq_trace]
  ring

/-- Time-varying shrunken barrier chain rule along `(x(t), η(t) • onesVec p)` for diagonal gain
$\Gamma = \mathrm{diag}(d)$:
$\dot{h}_r = L_f h(x) + L_g h(x) u + L_\Delta h(x) \theta^* -
\mathrm{Tr}(\Gamma^{-1})\,\eta\,\dot{\eta}$. -/
theorem hasDerivWithinAt_shrunkenBarrier_diagonal {n m p : ℕ}
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {h : Euc n → ℝ}
    {d : Fin p → ℝ} {x : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p}
    {η ηDot : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t))
    (hx : HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) s t)
    (hη : HasDerivWithinAt η (ηDot t) s t) :
    HasDerivWithinAt
      (fun τ ↦ shrunkenBarrier h (Matrix.diagonal d) (x τ) (η τ • onesVec p))
      (lieDeriv h f (x t) + lieDerivMat h g (x t) (u t) + lieDerivMat h Δ (x t) θStar -
        Matrix.trace (Matrix.diagonal d)⁻¹ * η t * ηDot t) s t := by
  have hrew : (fun τ ↦ shrunkenBarrier h (Matrix.diagonal d) (x τ) (η τ • onesVec p)) =
      fun τ ↦ h (x τ) - (1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal d)⁻¹ * (η τ * η τ) := by
    ext τ
    rw [shrunkenBarrier_diagonal_onesVec, sq]
  rw [hrew]
  have hhx : HasDerivWithinAt (fun τ ↦ h (x τ))
      (lieDeriv h f (x t) + lieDerivMat h g (x t) (u t) + lieDerivMat h Δ (x t) θStar) s t := by
    simpa only [Function.comp_def, fderiv_uncertainField] using
      hh.hasFDerivAt.comp_hasDerivWithinAt t hx
  have hη_sq : HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal d)⁻¹ * (η τ * η τ))
      ((1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal d)⁻¹ *
        (ηDot t * η t + η t * ηDot t)) s t :=
    (hη.mul hη).const_mul ((1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal d)⁻¹)
  refine (hhx.sub hη_sq).congr_deriv ?_
  ring

end EtaDifferentiabilityAndChainRule

/-! ## 2. Admissible Parameter Slice, Worst-Case Lie Derivative Bounds, and Theorem 4 -/

section AdaptiveSafetyTheorem

private lemma continuous_supNorm {p : ℕ} : Continuous (supNorm (p := p)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  calc |supNorm u - supNorm v|
      = |‖u.ofLp‖ - ‖v.ofLp‖| := rfl
    _ ≤ ‖u.ofLp - v.ofLp‖ := abs_norm_sub_norm_le u.ofLp v.ofLp
    _ = supNorm (u - v) := rfl
    _ ≤ ‖u - v‖ := supNorm_le_norm (u - v)

private lemma continuous_lieDerivMat_right {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (z : Euc n) :
    Continuous (fun φ : Euc p ↦ lieDerivMat h Δ z φ) :=
  (fderiv ℝ h z).continuous.comp ((Δ z).toEuclideanLin.toContinuousLinearMap).continuous

/-- Admissible unknown-parameter slice
$\Phi(t) = \{\varphi \in \Theta : \|P_{\mathrm{row}(\Delta(x(t)))}(\varphi -
\hat{\theta}(t))\|_\infty \le \eta(t)\}$ at time $t$. -/
noncomputable def admissibleParamSlice {n p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (Θ : Set (Euc p)) (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (t : ℝ) : Set (Euc p) :=
  {φ ∈ Θ | supNorm (rowProj (Δ (x t)) (φ - θHat t)) ≤ η t}

/-- Definitional equality for `admissibleParamSlice`. -/
theorem admissibleParamSlice_def {n p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (Θ : Set (Euc p)) (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (t : ℝ) :
    admissibleParamSlice Δ Θ x θHat η t =
      {φ ∈ Θ | supNorm (rowProj (Δ (x t)) (φ - θHat t)) ≤ η t} := rfl

@[simp, grind =]
theorem mem_admissibleParamSlice_iff {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {Θ : Set (Euc p)} {x : ℝ → Euc n} {θHat : ℝ → Euc p} {η : ℝ → ℝ} {t : ℝ} {φ : Euc p} :
    φ ∈ admissibleParamSlice Δ Θ x θHat η t ↔
      φ ∈ Θ ∧ supNorm (rowProj (Δ (x t)) (φ - θHat t)) ≤ η t := Iff.rfl

/-- Compactness of `admissibleParamSlice` when $\Theta$ is compact. -/
theorem isCompact_admissibleParamSlice {n p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    {Θ : Set (Euc p)} (hΘ : IsCompact Θ) (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ)
    (t : ℝ) :
    IsCompact (admissibleParamSlice Δ Θ x θHat η t) := by
  refine hΘ.inter_right (isClosed_le ?_ (continuous_const (y := η t)))
  exact continuous_supNorm.comp
    ((rowProj (Δ (x t))).continuous.comp
      ((continuous_id (X := Euc p)).sub (continuous_const (y := θHat t))))

/-- Convexity of `admissibleParamSlice` when $\Theta$ is convex. -/
theorem convex_admissibleParamSlice {n p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    {Θ : Set (Euc p)} (hΘ : Convex ℝ Θ) (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ)
    (t : ℝ) :
    Convex ℝ (admissibleParamSlice Δ Θ x θHat η t) := by
  intro φ₁ h₁ φ₂ h₂ a b ha hb hab
  refine ⟨hΘ h₁.1 h₂.1 ha hb hab, ?_⟩
  have hcomb : (a • φ₁ + b • φ₂) - θHat t = a • (φ₁ - θHat t) + b • (φ₂ - θHat t) := by
    calc (a • φ₁ + b • φ₂) - θHat t
        = (a • φ₁ + b • φ₂) - (a + b) • θHat t := by rw [hab, one_smul]
      _ = a • (φ₁ - θHat t) + b • (φ₂ - θHat t) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb, map_add, map_smul, map_smul]
  calc supNorm (a • rowProj (Δ (x t)) (φ₁ - θHat t) + b • rowProj (Δ (x t)) (φ₂ - θHat t))
      ≤ supNorm (a • rowProj (Δ (x t)) (φ₁ - θHat t)) +
          supNorm (b • rowProj (Δ (x t)) (φ₂ - θHat t)) := supNorm_triangle _ _
    _ = a * supNorm (rowProj (Δ (x t)) (φ₁ - θHat t)) +
          b * supNorm (rowProj (Δ (x t)) (φ₂ - θHat t)) := by
        rw [supNorm_smul, supNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * η t + b * η t :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
    _ = (a + b) * η t := (add_mul a b (η t)).symm
    _ = η t := by rw [hab, one_mul]

/-- Under the hypotheses of Corollary 1, $\theta^* \in \Phi(t)$ for all $t \ge 0$. -/
theorem mem_admissibleParamSlice_thetaStar {n q p : ℕ} [NeZero p]
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {Θ : Set (Euc p)} {θStar : Euc p} {θHat : ℝ → Euc p} {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hΘ : Bornology.IsBounded Θ) (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t) :
    ∀ t ≥ 0, θStar ∈ admissibleParamSlice Δ Θ x θHat
      (cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd)
        (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ))) t := by
  intro t ht
  refine ⟨hθStar, ?_⟩
  rw [← paramError_def]
  exact supNorm_rowProj_paramError_le_cor1Eta hd ha hb hμ hs hΘ hθStar hθHat0 hreg hnullM
    hnullΔ hsing hcont hderiv t ht

/-- Worst-case Lie derivative value $J_\phi(t) = \inf_{\varphi \in \Phi(t)} L_\Delta h(x(t))\varphi$
over `admissibleParamSlice`. -/
noncomputable def raCBFInfNu {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (Θ : Set (Euc p))
    (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun φ ↦ lieDerivMat h Δ (x t) φ) '' admissibleParamSlice Δ Θ x θHat η t)

/-- Definitional equality for `raCBFInfNu`. -/
theorem raCBFInfNu_def {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (Θ : Set (Euc p))
    (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (t : ℝ) :
    raCBFInfNu h Δ Θ x θHat η t =
      sInf ((fun φ ↦ lieDerivMat h Δ (x t) φ) '' admissibleParamSlice Δ Θ x θHat η t) := rfl

/-- When $\Theta$ is compact and $\Phi(t)$ is nonempty, the linear program `raCBFInfNu` attains its
minimum at some $\varphi^* \in \Phi(t)$. -/
theorem exists_min_admissibleParamSlice {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) {Θ : Set (Euc p)} (hΘ : IsCompact Θ)
    (x : ℝ → Euc n) (θHat : ℝ → Euc p) (η : ℝ → ℝ) (t : ℝ)
    (hne : (admissibleParamSlice Δ Θ x θHat η t).Nonempty) :
    ∃ φStar ∈ admissibleParamSlice Δ Θ x θHat η t,
      lieDerivMat h Δ (x t) φStar = raCBFInfNu h Δ Θ x θHat η t ∧
      ∀ φ ∈ admissibleParamSlice Δ Θ x θHat η t,
        lieDerivMat h Δ (x t) φStar ≤ lieDerivMat h Δ (x t) φ := by
  have hK : IsCompact ((fun φ ↦ lieDerivMat h Δ (x t) φ) ''
      admissibleParamSlice Δ Θ x θHat η t) :=
    (isCompact_admissibleParamSlice Δ hΘ x θHat η t).image
      (continuous_lieDerivMat_right h Δ (x t))
  obtain ⟨φStar, hφ_mem, hφ_eq⟩ := hK.sInf_mem (hne.image _)
  exact ⟨φStar, hφ_mem, hφ_eq, fun φ hφ ↦ hφ_eq.trans_le (csInf_le hK.bddBelow ⟨φ, hφ, rfl⟩)⟩

/-- For any bounded $\Theta$ (arbitrary rank of $\Delta$), if $\theta^* \in \Phi(t)$ then
`raCBFInfNu h Δ Θ x θHat η t ≤ lieDerivMat h Δ (x t) θStar`. -/
theorem raCBFInfNu_le_lieDerivMat {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) {Θ : Set (Euc p)} (hΘ : Bornology.IsBounded Θ)
    {x : ℝ → Euc n} {θHat : ℝ → Euc p} {η : ℝ → ℝ} {θStar : Euc p} {t : ℝ}
    (hmem : θStar ∈ admissibleParamSlice Δ Θ x θHat η t) :
    raCBFInfNu h Δ Θ x θHat η t ≤ lieDerivMat h Δ (x t) θStar := by
  rw [raCBFInfNu_def]
  refine csInf_le ?_ ⟨θStar, hmem, rfl⟩
  obtain ⟨R, hR⟩ := hΘ.subset_closedBall 0
  let R' : ℝ := max R 0
  let B : ℝ := (∑ i : Fin p, |lieDerivCol h Δ (x t) i|) * R'
  refine ⟨-B, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hφ_norm : ‖φ‖ ≤ R' :=
    (mem_closedBall_zero_iff.mp (hR hφ.1)).trans (le_max_left _ _)
  have habs : |lieDerivMat h Δ (x t) φ| ≤ B := by
    rw [lieDerivMat_eq_sum_lieDerivCol]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [B]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le φ i).trans hφ_norm) (abs_nonneg _)
  exact neg_le_of_abs_le habs

/-- Coordinatewise box-projected disturbance bound
$\nu_{\mathrm{box}}(\hat{\theta}) = \sum_{i=1}^p \min\{C_i P_\Theta(\hat{\theta}_i - \eta),
C_i P_\Theta(\hat{\theta}_i + \eta)\}$ for $\Theta = \prod_i [\theta_{\min,i}, \theta_{\max,i}]$. -/
noncomputable def raCBFBoxProjectedNu {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θMin θMax : Fin p → ℝ)
    (hBox : ∀ i, θMin i ≤ θMax i) (x : Euc n) (θHat : Euc p) (η : ℝ) : ℝ :=
  ∑ i : Fin p,
    min (lieDerivCol h Δ x i *
        (Set.projIcc (θMin i) (θMax i) (hBox i) (θHat.ofLp i - η) : ℝ))
      (lieDerivCol h Δ x i *
        (Set.projIcc (θMin i) (θMax i) (hBox i) (θHat.ofLp i + η) : ℝ))

/-- Definitional equality for `raCBFBoxProjectedNu`. -/
theorem raCBFBoxProjectedNu_def {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θMin θMax : Fin p → ℝ)
    (hBox : ∀ i, θMin i ≤ θMax i) (x : Euc n) (θHat : Euc p) (η : ℝ) :
    raCBFBoxProjectedNu h Δ θMin θMax hBox x θHat η =
      ∑ i : Fin p,
        min (lieDerivCol h Δ x i *
            (Set.projIcc (θMin i) (θMax i) (hBox i) (θHat.ofLp i - η) : ℝ))
          (lieDerivCol h Δ x i *
            (Set.projIcc (θMin i) (θMax i) (hBox i) (θHat.ofLp i + η) : ℝ)) := rfl

/-- When `supNorm (paramError θStar θHat) ≤ η` and $\theta^*$ lies in the box
$\prod_i [\theta_{\min,i}, \theta_{\max,i}]$, `raCBFBoxProjectedNu` lower-bounds
$L_\Delta h(x)\theta^*$. -/
theorem raCBFBoxProjectedNu_le_of_supNorm_paramError_le {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θMin θMax : Fin p → ℝ)
    (hBox : ∀ i, θMin i ≤ θMax i) {x : Euc n} {θStar θHat : Euc p} {η : ℝ}
    (hBoxStar : ∀ i, θMin i ≤ θStar.ofLp i ∧ θStar.ofLp i ≤ θMax i)
    (herr : supNorm (paramError θStar θHat) ≤ η) :
    raCBFBoxProjectedNu h Δ θMin θMax hBox x θHat η ≤ lieDerivMat h Δ x θStar := by
  rw [raCBFBoxProjectedNu_def, lieDerivMat_eq_sum_lieDerivCol]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi_abs : |θStar.ofLp i - θHat.ofLp i| ≤ η := by
    have h1 := (abs_ofLp_le_supNorm (paramError θStar θHat) i).trans herr
    simpa only [paramError_def, WithLp.ofLp_sub, Pi.sub_apply] using h1
  rw [abs_le] at hi_abs
  have hproj_star :
      (Set.projIcc (θMin i) (θMax i) (hBox i) (θStar.ofLp i) : ℝ) = θStar.ofLp i := by
    rw [Set.projIcc_of_mem (hBox i) (hBoxStar i)]
  have hlow : (Set.projIcc (θMin i) (θMax i) (hBox i) (θHat.ofLp i - η) : ℝ) ≤ θStar.ofLp i := by
    rw [← hproj_star]
    exact Subtype.coe_le_coe.mpr (Set.monotone_projIcc (hBox i) (by linarith))
  have hhigh : θStar.ofLp i ≤ (Set.projIcc (θMin i) (θMax i) (hBox i) (θHat.ofLp i + η) : ℝ) := by
    rw [← hproj_star]
    exact Subtype.coe_le_coe.mpr (Set.monotone_projIcc (hBox i) (by linarith))
  rcases le_or_gt 0 (lieDerivCol h Δ x i) with hC_nn | hC_neg
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlow hC_nn)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhigh hC_neg.le)

/-- Under full column rank (`nullSpace (Δ x) = ⊥`), `rowProj (Δ x)` is the identity, so the
rowspace bound `supNorm (rowProj (Δ x) (paramError θStar θHat)) ≤ η` implies
`raCBFBoxProjectedNu h Δ θMin θMax hBox x θHat η ≤ lieDerivMat h Δ x θStar`. -/
theorem raCBFBoxProjectedNu_le_lieDerivMat {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θMin θMax : Fin p → ℝ)
    (hBox : ∀ i, θMin i ≤ θMax i) {x : Euc n} {θStar θHat : Euc p} {η : ℝ}
    (hnull : nullSpace (Δ x) = ⊥)
    (hBoxStar : ∀ i, θMin i ≤ θStar.ofLp i ∧ θStar.ofLp i ≤ θMax i)
    (herr : supNorm (rowProj (Δ x) (paramError θStar θHat)) ≤ η) :
    raCBFBoxProjectedNu h Δ θMin θMax hBox x θHat η ≤ lieDerivMat h Δ x θStar := by
  have hrow_top : rowSpace (Δ x) = ⊤ := by rw [rowSpace_def, hnull, Submodule.bot_orthogonal_eq_top]
  have hid : rowProj (Δ x) (paramError θStar θHat) = paramError θStar θHat := by
    change (rowSpace (Δ x)).starProjection (paramError θStar θHat) = _
    rw [hrow_top, Submodule.starProjection_top]; rfl
  rw [hid] at herr
  exact raCBFBoxProjectedNu_le_of_supNorm_paramError_le h Δ θMin θMax hBox hBoxStar herr

/-- Explicit coordinatewise rowspace disturbance bound
$\nu_{\mathrm{row}}(\hat{\theta}) = \sum_{i=1}^p \bigl(C_i (P_{\mathrm{row}(\Delta(x))}
\hat{\theta})_i - |C_i|\,\eta\bigr)$, valid for arbitrary (including rank-deficient) $\Delta$. -/
noncomputable def raCBFUnprojectedNu {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (θHat : Euc p) (η : ℝ) : ℝ :=
  ∑ i : Fin p, (lieDerivCol h Δ x i * (rowProj (Δ x) θHat).ofLp i - |lieDerivCol h Δ x i| * η)

/-- Definitional equality for `raCBFUnprojectedNu`. -/
theorem raCBFUnprojectedNu_def {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (θHat : Euc p) (η : ℝ) :
    raCBFUnprojectedNu h Δ x θHat η =
      ∑ i : Fin p,
        (lieDerivCol h Δ x i * (rowProj (Δ x) θHat).ofLp i - |lieDerivCol h Δ x i| * η) := rfl

/-- For ANY (possibly rank-deficient) regressor $\Delta$, `raCBFUnprojectedNu` lower-bounds
$L_\Delta h(x)\theta^*$ whenever $\|\tilde{\theta}_R\|_\infty \le \eta$. -/
theorem raCBFUnprojectedNu_le_lieDerivMat {n p : ℕ} (h : Euc n → ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) {x : Euc n} {θStar θHat : Euc p} {η : ℝ}
    (herr : supNorm (rowProj (Δ x) (paramError θStar θHat)) ≤ η) :
    raCBFUnprojectedNu h Δ x θHat η ≤ lieDerivMat h Δ x θStar := by
  have hlie_row : lieDerivMat h Δ x θStar = lieDerivMat h Δ x (rowProj (Δ x) θStar) := by
    rw [lieDerivMat_def, lieDerivMat_def, toEuclideanLin_rowProj]
  rw [raCBFUnprojectedNu_def, hlie_row, lieDerivMat_eq_sum_lieDerivCol]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let w : Euc p := rowProj (Δ x) (paramError θStar θHat)
  have hw_eq : w.ofLp i = (rowProj (Δ x) θStar).ofLp i - (rowProj (Δ x) θHat).ofLp i := by
    dsimp only [w]; rw [paramError_def, map_sub, WithLp.ofLp_sub, Pi.sub_apply]
  have hw_le : |w.ofLp i| ≤ η := (abs_ofLp_le_supNorm w i).trans herr
  have hprod : -lieDerivCol h Δ x i * w.ofLp i ≤ |lieDerivCol h Δ x i| * η := by
    calc -lieDerivCol h Δ x i * w.ofLp i
        ≤ |-lieDerivCol h Δ x i * w.ofLp i| := le_abs_self _
      _ = |lieDerivCol h Δ x i| * |w.ofLp i| := by rw [abs_mul, abs_neg]
      _ ≤ |lieDerivCol h Δ x i| * η := mul_le_mul_of_nonneg_left hw_le (abs_nonneg _)
  rw [hw_eq] at hprod; linarith

/-- Repaired robust-adaptive CBF safety margin
$r(t, \hat{\theta}) = \mathrm{Tr}(\Gamma^{-1})\,\eta\,\dot{\eta} - \nu$
(subtracting the worst-case Lie derivative lower bound $\nu \le L_\Delta h(x)\theta^*$). -/
noncomputable def raCBFMargin {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (η ηDot ν : ℝ) : ℝ :=
  Matrix.trace Γ⁻¹ * η * ηDot - ν

/-- Definitional equality for `raCBFMargin`. -/
theorem raCBFMargin_def {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (η ηDot ν : ℝ) :
    raCBFMargin Γ η ηDot ν = Matrix.trace Γ⁻¹ * η * ηDot - ν := rfl

/-- Scalar barrier nonnegativity comparison on `[0, ∞)` when `α` is Lipschitz on `(-∞, 0]` with
`α 0 = 0`: if `0 ≤ B 0` and `B'(t) ≥ -α(B(t))` whenever `B(t) < 0`, then `0 ≤ B(t)` for all
`t ≥ 0`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_lipschitz {B B' α : ℝ → ℝ} {L : ℝ≥0}
    (hB_cont : ContinuousOn B (Ici 0)) (hB0 : 0 ≤ B 0)
    (hα0 : α 0 = 0) (hαLip : LipschitzOnWith L α (Iic 0))
    (hB_deriv : ∀ t ≥ 0, B t < 0 →
      HasDerivWithinAt B (B' t) (Ici t) t ∧ -α (B t) ≤ B' t) :
    ∀ t ≥ 0, 0 ≤ B t := by
  let W : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * t) * max (-B t) 0
  have hW_cont : ContinuousOn W (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hB_cont.neg.sup continuousOn_const)
  have hW_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ W t := fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hW_anti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_pos_hasDerivWithinAt_nonpos hW_cont hW_nn fun t ht hW_pos ↦ ?_
    have hexp_pos : 0 < Real.exp (-(L : ℝ) * t) := Real.exp_pos _
    have hmax_pos : 0 < max (-B t) 0 := pos_of_mul_pos_right hW_pos hexp_pos.le
    have hBt_neg : B t < 0 := by
      by_contra hge; push Not at hge
      rw [max_eq_right (by linarith : -B t ≤ 0)] at hmax_pos
      exact lt_irrefl 0 hmax_pos
    obtain ⟨hdB, hineq⟩ := hB_deriv t ht hBt_neg
    have hev_neg : ∀ᶠ τ in 𝓝[Ici t] t, B τ < 0 :=
      hdB.continuousWithinAt.eventually (Iio_mem_nhds hBt_neg)
    have hev_max : (fun τ ↦ max (-B τ) 0) =ᶠ[𝓝[Ici t] t] fun τ ↦ -B τ :=
      hev_neg.mono fun τ hτ ↦ max_eq_left (by linarith)
    have hmax_t : max (-B t) 0 = -B t := max_eq_left (by linarith)
    have hd_max : HasDerivWithinAt (fun τ ↦ max (-B τ) 0) (-B' t) (Ici t) t :=
      hdB.neg.congr_of_eventuallyEq hev_max hmax_t
    have hd_exp : HasDerivWithinAt (fun τ ↦ Real.exp (-(L : ℝ) * τ))
        (-(L : ℝ) * Real.exp (-(L : ℝ) * t)) (Ici t) t := by
      refine ((((hasDerivAt_id t).const_mul (-(L : ℝ))).exp).hasDerivWithinAt).congr_deriv ?_
      simp only [id, mul_comm (-(L : ℝ)), one_mul]
    refine ⟨_, hd_exp.mul hd_max, ?_⟩
    rw [hmax_t]
    have hlip_ineq : α (B t) ≤ (L : ℝ) * (-B t) := by
      have hd := hαLip.dist_le_mul (B t) hBt_neg.le 0 le_rfl
      rw [hα0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_neg hBt_neg] at hd
      exact (le_abs_self _).trans hd
    have hrate : -(L : ℝ) * (-B t) + (-B' t) ≤ 0 := by linarith
    nlinarith
  intro t ht
  have hWt : W t ≤ W 0 := hW_anti le_rfl ht ht
  have hW0 : W 0 = 0 := by
    dsimp only [W]; rw [max_eq_right (by linarith : -B 0 ≤ 0), mul_zero]
  have hWt0 : W t = 0 := le_antisymm (hWt.trans_eq hW0) (hW_nn t ht)
  have hmax0 : max (-B t) 0 = 0 := (mul_eq_zero.mp hWt0).resolve_left (Real.exp_pos _).ne'
  linarith [(le_max_left (-B t) 0).trans_eq hmax0]

/-- Scalar barrier nonnegativity comparison on `[0, ∞)` when `α` is nonpositive on `(-∞, 0)` (in
particular for every `IsExtendedClassK α`). -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_nonpos {B B' α : ℝ → ℝ}
    (hB_cont : ContinuousOn B (Ici 0)) (hB0 : 0 ≤ B 0)
    (hα_neg : ∀ r < 0, α r ≤ 0)
    (hB_deriv : ∀ t ≥ 0, B t < 0 →
      HasDerivWithinAt B (B' t) (Ici t) t ∧ -α (B t) ≤ B' t) :
    ∀ t ≥ 0, 0 ≤ B t :=
  nonneg_of_hasDerivWithinAt_ge_neg_lipschitz (α := fun _ ↦ 0) (L := 0) hB_cont hB0 rfl
    (LipschitzWith.const 0).lipschitzOnWith fun t ht hBt ↦ by
      obtain ⟨hd, hle⟩ := hB_deriv t ht hBt
      exact ⟨hd, by linarith [hα_neg (B t) hBt]⟩

private lemma inner_toEuclideanLin_symm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (x y : Euc p) :
    inner ℝ x (M.toEuclideanLin y) = inner ℝ y (M.toEuclideanLin x) := by
  have hMT : Mᵀ = M := by simpa using hM.eq
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT]

/-- General time-varying shrunken barrier chain rule along `(x(t), ϑ(t))` for any positive-definite
gain matrix $\Gamma \succ 0$:
$\dot{h}_r(x(t), \vartheta(t)) = L_f h(x(t)) + L_g h(x(t))u(t) + L_\Delta h(x(t))\theta^* -
\langle \vartheta(t), \Gamma^{-1}\dot{\vartheta}(t)\rangle$. -/
theorem hasDerivWithinAt_shrunkenBarrier {n m p : ℕ}
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {h : Euc n → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {x : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p}
    {ϑ ϑDot : ℝ → Euc p} {s : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t))
    (hx : HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) s t)
    (hϑ : HasDerivWithinAt ϑ (ϑDot t) s t) :
    HasDerivWithinAt (fun τ ↦ shrunkenBarrier h Γ (x τ) (ϑ τ))
      (lieDeriv h f (x t) + lieDerivMat h g (x t) (u t) + lieDerivMat h Δ (x t) θStar -
        inner ℝ (ϑ t) (Γ⁻¹.toEuclideanLin (ϑDot t))) s t := by
  let L : Euc p →L[ℝ] Euc p := Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  have hhx : HasDerivWithinAt (fun τ ↦ h (x τ))
      (lieDeriv h f (x t) + lieDerivMat h g (x t) (u t) + lieDerivMat h Δ (x t) θStar) s t := by
    simpa only [Function.comp_def, fderiv_uncertainField] using
      hh.hasFDerivAt.comp_hasDerivWithinAt t hx
  have hLϑ : HasDerivWithinAt (fun τ ↦ Γ⁻¹.toEuclideanLin (ϑ τ))
      (Γ⁻¹.toEuclideanLin (ϑDot t)) s t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hϑ
  have hquad : HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * inner ℝ (ϑ τ) (Γ⁻¹.toEuclideanLin (ϑ τ)))
      ((1 / 2 : ℝ) * (inner ℝ (ϑ t) (Γ⁻¹.toEuclideanLin (ϑDot t)) +
        inner ℝ (ϑDot t) (Γ⁻¹.toEuclideanLin (ϑ t)))) s t :=
    (hϑ.inner ℝ hLϑ).const_mul (1 / 2 : ℝ)
  have hsym := inner_toEuclideanLin_symm hΓ.inv.isHermitian (ϑDot t) (ϑ t)
  refine (hhx.sub hquad).congr_deriv ?_
  linarith

/-- **Trajectory-level time-varying shrunken safe-set invariance (Section 2, Eqs. (4)–(5); Remark 1
in `v1`)**: for any positive-definite gain $\Gamma \succ 0$, differentiable barrier $h$, extended
class $\mathcal{K}$ function $\alpha$, and continuous trajectories
$x : \mathbb{R} \to \mathrm{Euc}\;n$ and $\vartheta : \mathbb{R} \to \mathrm{Euc}\;p$ on
$[0, \infty)$ satisfying $\dot{x}(t) = f(x(t)) + g(x(t))u(t) + \Delta(x(t))\theta^*$,
$x(0) \in S_r(\vartheta(0))$, and the closed-loop raCBF inequality Eq. (5) on $[0, \infty)$, the
state stays in $S_r(\vartheta(t))$ and hence in $S = \mathrm{safeSet}\;h$ for all $t \ge 0$. -/
theorem raCBF_trajectory_safeSet {n m p : ℕ}
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {h : Euc n → ℝ} (hh : Differentiable ℝ h)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {x : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p} {ϑ ϑDot : ℝ → Euc p}
    {α : ℝ → ℝ} (hα : IsExtendedClassK α)
    (hx_cont : ContinuousOn x (Ici 0)) (hϑ_cont : ContinuousOn ϑ (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hϑ_deriv : ∀ t ≥ 0, HasDerivWithinAt ϑ (ϑDot t) (Ici t) t)
    (hx0 : x 0 ∈ shrunkenSafeSet h Γ (ϑ 0))
    (hcbf : ∀ t ≥ 0,
      -α (shrunkenBarrier h Γ (x t) (ϑ t)) + inner ℝ (ϑ t) (Γ⁻¹.toEuclideanLin (ϑDot t)) ≤
        lieDeriv h f (x t) + lieDerivMat h Δ (x t) θStar + lieDerivMat h g (x t) (u t)) :
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h Γ (ϑ t)) ∧ ∀ t ≥ 0, x t ∈ safeSet h := by
  let L : Euc p →L[ℝ] Euc p := Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  let B : ℝ → ℝ := fun t ↦ shrunkenBarrier h Γ (x t) (ϑ t)
  have hB_cont : ContinuousOn B (Ici 0) :=
    (hh.continuous.comp_continuousOn hx_cont).sub
      (continuousOn_const.mul (hϑ_cont.inner (L.continuous.comp_continuousOn hϑ_cont)))
  have hB0 : 0 ≤ B 0 := by dsimp only [B]; rw [shrunkenBarrier_def]; exact sub_nonneg.mpr hx0
  have hα_neg : ∀ r < 0, α r ≤ 0 := fun r hr ↦ by rw [← hα.2.1]; exact (hα.2.2 hr).le
  have hB_nn : ∀ t ≥ 0, 0 ≤ B t :=
    nonneg_of_hasDerivWithinAt_ge_neg_nonpos
      (B' := fun t ↦ lieDeriv h f (x t) + lieDerivMat h g (x t) (u t) +
        lieDerivMat h Δ (x t) θStar - inner ℝ (ϑ t) (Γ⁻¹.toEuclideanLin (ϑDot t)))
      hB_cont hB0 hα_neg fun t ht _ ↦
        ⟨hasDerivWithinAt_shrunkenBarrier hΓ (hh (x t)) (hx_deriv t ht) (hϑ_deriv t ht),
          by linarith [hcbf t ht]⟩
  have hshrunk : ∀ t ≥ 0, x t ∈ shrunkenSafeSet h Γ (ϑ t) := fun t ht ↦ by
    have hBt := hB_nn t ht; dsimp only [B] at hBt; rw [shrunkenBarrier_def] at hBt
    rw [mem_shrunkenSafeSet_iff]; linarith
  exact ⟨hshrunk, fun t ht ↦ shrunkenSafeSet_subset_safeSet h hΓ (ϑ t) (hshrunk t ht)⟩

/-- **Theorem 4 (Adaptive Safety, general lower-bound compensator form)**:
for diagonal gain $\Gamma = \mathrm{diag}(d) \succ 0$, fixed-time parameters $a, b > 0$, $\mu > 2$,
$s > 0$, initial energy bound $V_{\eta,0}$, differentiable barrier $h$, extended class $\mathcal{K}$
function $\alpha$, and any compensator $\nu(t) \le L_\Delta h(x(t))\theta^*$, if
$x(0) \in S_r(\eta(0))$ and $u(t)$ satisfies the repaired raCBF condition on $[0, \infty)$, then:
1. $x(t) \in S_r(\eta(t)\mathbf{1}_p)$ for all $t \ge 0$,
2. $x(t) \in S = \mathrm{safeSet}\;h$ for all $t \ge 0$, and
3. $S_r(\eta(t)\mathbf{1}_p) = S$ for all $t \ge T = \mathrm{fxtTimeBound}\;a\;b\;\mu\;k_V$. -/
theorem adaptive_safety_forward_invariance {n m p : ℕ} [NeZero p]
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {h : Euc n → ℝ} (hh : Differentiable ℝ h)
    {x : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p}
    {α : ℝ → ℝ} (hα : IsExtendedClassK α)
    {a b μ s Veta0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    {ν : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hx0 : x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd)
        (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)) μ Veta0 0 • onesVec p))
    (hν : ∀ t ≥ 0, ν t ≤ lieDerivMat h Δ (x t) θStar)
    (hcbf : ∀ t ≥ 0,
      let hΓ := (Matrix.posDef_diagonal_iff).mpr hd; let kV := fxtKV hΓ s;
      let c₁ := fxtC1 a μ kV; let c₂ := fxtC2 b μ kV;
      let η := cor1Eta hΓ c₁ c₂ μ Veta0; let ηDot := cor1EtaDot hΓ c₁ c₂ μ Veta0;
      -α (shrunkenBarrier h (Matrix.diagonal d) (x t) (η t • onesVec p)) +
        raCBFMargin (Matrix.diagonal d) (η t) (ηDot t) (ν t) ≤
        lieDeriv h f (x t) + lieDerivMat h g (x t) (u t)) :
    let hΓ := (Matrix.posDef_diagonal_iff).mpr hd; let kV := fxtKV hΓ s;
    let c₁ := fxtC1 a μ kV; let c₂ := fxtC2 b μ kV;
    let η := cor1Eta hΓ c₁ c₂ μ Veta0;
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d) (η t • onesVec p)) ∧
    (∀ t ≥ 0, x t ∈ safeSet h) ∧
    (∀ t ≥ fxtTimeBound a b μ kV,
      shrunkenSafeSet h (Matrix.diagonal d) (η t • onesVec p) = safeSet h) := by
  intro hΓ kV c₁ c₂ η
  let ηDot := cor1EtaDot hΓ c₁ c₂ μ Veta0
  have hkV_pos : 0 < kV := fxtKV_pos hΓ hs
  have hc₁_pos : 0 < c₁ := fxtC1_pos ha hkV_pos
  have hc₂_pos : 0 < c₂ := fxtC2_pos hb hkV_pos
  let B : ℝ → ℝ := fun t ↦ shrunkenBarrier h (Matrix.diagonal d) (x t) (η t • onesVec p)
  have hB_cont : ContinuousOn B (Ici 0) := by
    have hrew : B = fun t ↦ h (x t) -
        (1 / 2 : ℝ) * Matrix.trace (Matrix.diagonal d)⁻¹ * (η t) ^ 2 :=
      funext fun t ↦ shrunkenBarrier_diagonal_onesVec h d (x t) (η t)
    rw [hrew]
    exact (hh.continuous.comp_continuousOn hx_cont).sub
      (continuousOn_const.mul ((continuousOn_cor1Eta hΓ hc₁_pos hc₂_pos hμ).pow 2))
  have hB0 : 0 ≤ B 0 := by
    dsimp only [B]; rw [shrunkenBarrier_def]; exact sub_nonneg.mpr hx0
  have hα_neg : ∀ r < 0, α r ≤ 0 := fun r hr ↦ by rw [← hα.2.1]; exact (hα.2.2 hr).le
  have hB_nonneg : ∀ t ≥ 0, 0 ≤ B t :=
    nonneg_of_hasDerivWithinAt_ge_neg_nonpos
      (B' := fun t ↦ lieDeriv h f (x t) + lieDerivMat h g (x t) (u t) +
        lieDerivMat h Δ (x t) θStar - Matrix.trace (Matrix.diagonal d)⁻¹ * η t * ηDot t)
      hB_cont hB0 hα_neg fun t ht _ ↦ by
        have hd_η := hasDerivWithinAt_cor1Eta_of_two_lt (Veta0 := Veta0) hΓ hc₁_pos hc₂_pos hμ ht
        have hd_B := hasDerivWithinAt_shrunkenBarrier_diagonal (d := d) (hh (x t))
          (hx_deriv t ht) hd_η
        have hc := hcbf t ht; dsimp only at hc; rw [raCBFMargin_def] at hc
        exact ⟨hd_B, by linarith [hν t ht]⟩
  have hshrunk : ∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d) (η t • onesVec p) :=
    fun t ht ↦ by
      have hBt := hB_nonneg t ht; dsimp only [B] at hBt; rw [shrunkenBarrier_def] at hBt
      rw [mem_shrunkenSafeSet_iff]; linarith
  refine ⟨hshrunk, fun t ht ↦ shrunkenSafeSet_subset_safeSet h hΓ (η t • onesVec p) (hshrunk t ht),
    fun t ht ↦ ?_⟩
  have hT_eq : parsegovTimeBound c₁ c₂ μ = fxtTimeBound a b μ kV :=
    parsegovTimeBound_fxtC1_fxtC2 ha hb hkV_pos
  have hη_zero : η t = 0 :=
    cor1Eta_eq_zero_of_ge_parsegovTimeBound hΓ hc₁_pos hc₂_pos (by linarith) (hT_eq.symm ▸ ht)
  ext y; simp [hη_zero]

/-- Diagonal-gain Corollary 1 supremum error envelope $\eta(t)$ for parameter set $\Theta$. -/
noncomputable def cor1DiagEta {p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (a b μ s : ℝ) (Θ : Set (Euc p)) (t : ℝ) : ℝ :=
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let kV := fxtKV hΓ s
  cor1Eta hΓ (fxtC1 a μ kV) (fxtC2 b μ kV) μ
    (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t

/-- Definitional equality for `cor1DiagEta`. -/
theorem cor1DiagEta_def {p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (a b μ s : ℝ) (Θ : Set (Euc p)) (t : ℝ) :
    cor1DiagEta hd a b μ s Θ t =
      cor1Eta ((Matrix.posDef_diagonal_iff).mpr hd)
        (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t := rfl

/-- Time derivative of `cor1DiagEta`. -/
noncomputable def cor1DiagEtaDot {p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (a b μ s : ℝ) (Θ : Set (Euc p)) (t : ℝ) : ℝ :=
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let kV := fxtKV hΓ s
  cor1EtaDot hΓ (fxtC1 a μ kV) (fxtC2 b μ kV) μ
    (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t

/-- Definitional equality for `cor1DiagEtaDot`. -/
theorem cor1DiagEtaDot_def {p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (a b μ s : ℝ) (Θ : Set (Euc p)) (t : ℝ) :
    cor1DiagEtaDot hd a b μ s Θ t =
      cor1EtaDot ((Matrix.posDef_diagonal_iff).mpr hd)
        (fxtC1 a μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        (fxtC2 b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s))
        μ (cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)) t := rfl

/-- Diagonal-gain fixed-time convergence bound for `cor1DiagEta`. -/
noncomputable def fxtDiagTimeBound {p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (a b μ s : ℝ) : ℝ :=
  fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s)

/-- Definitional equality for `fxtDiagTimeBound`. -/
theorem fxtDiagTimeBound_def {p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (a b μ s : ℝ) :
    fxtDiagTimeBound hd a b μ s =
      fxtTimeBound a b μ (fxtKV ((Matrix.posDef_diagonal_iff).mpr hd) s) := rfl

/-- **Theorem 4 specialized to `raCBFInfNu`** (valid for arbitrary rank-deficient $\Delta$). -/
theorem adaptive_safety_raCBFInfNu {n m q p : ℕ} [NeZero p] {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {h : Euc n → ℝ} (hh : Differentiable ℝ h)
    {x : ℝ → Euc n} {u : ℝ → Euc m} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {Θ : Set (Euc p)} {θStar : Euc p} {θHat : ℝ → Euc p} {α : ℝ → ℝ} (hα : IsExtendedClassK α)
    {a b μ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hΘ : Bornology.IsBounded Θ) (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hθ_cont : ContinuousOn θHat (Ici 0))
    (hθ_deriv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hx0 : x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd a b μ s Θ 0 • onesVec p))
    (hcbf : ∀ t ≥ 0,
      let η := cor1DiagEta hd a b μ s Θ; let ηDot := cor1DiagEtaDot hd a b μ s Θ;
      -α (shrunkenBarrier h (Matrix.diagonal d) (x t) (η t • onesVec p)) +
        raCBFMargin (Matrix.diagonal d) (η t) (ηDot t) (raCBFInfNu h Δ Θ x θHat η t) ≤
        lieDeriv h f (x t) + lieDerivMat h g (x t) (u t)) :
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd a b μ s Θ t • onesVec p)) ∧
    (∀ t ≥ 0, x t ∈ safeSet h) ∧ ∀ t ≥ fxtDiagTimeBound hd a b μ s,
      shrunkenSafeSet h (Matrix.diagonal d) (cor1DiagEta hd a b μ s Θ t • onesVec p) =
        safeSet h := by
  have hmem := mem_admissibleParamSlice_thetaStar hd ha hb hμ hs hΘ hθStar hθHat0 hreg hnullM
    hnullΔ hsing hθ_cont hθ_deriv
  simpa only [cor1DiagEta_def, cor1DiagEtaDot_def, fxtDiagTimeBound_def] using
    adaptive_safety_forward_invariance hd hh hα ha hb hμ hs hx_cont hx_deriv hx0
      (fun t ht ↦ raCBFInfNu_le_lieDerivMat h Δ hΘ (hmem t ht)) hcbf

/-- **Theorem 4 specialized to `raCBFUnprojectedNu`** (closed-form compensator valid for arbitrary
rank-deficient $\Delta$). -/
theorem adaptive_safety_raCBFUnprojectedNu {n m q p : ℕ} [NeZero p] {d : Fin p → ℝ}
    (hd : ∀ i, 0 < d i) {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {h : Euc n → ℝ} (hh : Differentiable ℝ h)
    {x : ℝ → Euc n} {u : ℝ → Euc m} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {Θ : Set (Euc p)} {θStar : Euc p} {θHat : ℝ → Euc p} {α : ℝ → ℝ} (hα : IsExtendedClassK α)
    {a b μ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hΘ : Bornology.IsBounded Θ) (hθStar : θStar ∈ Θ) (hθHat0 : θHat 0 ∈ Θ)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hθ_cont : ContinuousOn θHat (Ici 0))
    (hθ_deriv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hx0 : x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd a b μ s Θ 0 • onesVec p))
    (hcbf : ∀ t ≥ 0,
      let η := cor1DiagEta hd a b μ s Θ; let ηDot := cor1DiagEtaDot hd a b μ s Θ;
      -α (shrunkenBarrier h (Matrix.diagonal d) (x t) (η t • onesVec p)) +
        raCBFMargin (Matrix.diagonal d) (η t) (ηDot t)
          (raCBFUnprojectedNu h Δ (x t) (θHat t) (η t)) ≤
        lieDeriv h f (x t) + lieDerivMat h g (x t) (u t)) :
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd a b μ s Θ t • onesVec p)) ∧
    (∀ t ≥ 0, x t ∈ safeSet h) ∧ ∀ t ≥ fxtDiagTimeBound hd a b μ s,
      shrunkenSafeSet h (Matrix.diagonal d) (cor1DiagEta hd a b μ s Θ t • onesVec p) =
        safeSet h := by
  have herr := supNorm_rowProj_paramError_le_cor1Eta hd ha hb hμ hs hΘ hθStar hθHat0 hreg hnullM
    hnullΔ hsing hθ_cont hθ_deriv
  simpa only [cor1DiagEta_def, cor1DiagEtaDot_def, fxtDiagTimeBound_def] using
    adaptive_safety_forward_invariance hd hh hα ha hb hμ hs hx_cont hx_deriv hx0
      (fun t ht ↦ raCBFUnprojectedNu_le_lieDerivMat h Δ (herr t ht)) hcbf

/-- **Theorem 4 specialized to `raCBFBoxProjectedNu`** (Eq. (29) under full
column rank `nullSpace (Δ (x 0)) = ⊥` on a box $\Theta = \prod_i [\theta_{\min,i},
\theta_{\max,i}]$). -/
theorem adaptive_safety_raCBFBoxProjectedNu {n m q p : ℕ} [NeZero p] {d : Fin p → ℝ}
    (hd : ∀ i, 0 < d i) {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {h : Euc n → ℝ} (hh : Differentiable ℝ h)
    {x : ℝ → Euc n} {u : ℝ → Euc m} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {θMin θMax : Fin p → ℝ} (hBox : ∀ i, θMin i ≤ θMax i) {θStar : Euc p} {θHat : ℝ → Euc p}
    {α : ℝ → ℝ} (hα : IsExtendedClassK α) {a b μ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (hθStar : ∀ i, θMin i ≤ θStar.ofLp i ∧ θStar.ofLp i ≤ θMax i)
    (hθHat0 : ∀ i, θMin i ≤ (θHat 0).ofLp i ∧ (θHat 0).ofLp i ≤ θMax i)
    (hnull0 : nullSpace (Δ (x 0)) = ⊥)
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hnullM : ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))
    (hnullΔ : ∀ t ≥ 0, nullSpace (Δ (x t)) = nullSpace (Δ (x 0)))
    (hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      s ≤ minNonzeroSingularValue (M t))
    (hθ_cont : ContinuousOn θHat (Ici 0))
    (hθ_deriv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) a b μ (M t) (v t)) (Ici t) t)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hx0 : x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd a b μ s {θ : Euc p | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i} 0 •
        onesVec p))
    (hcbf : ∀ t ≥ 0,
      let Θ : Set (Euc p) := {θ : Euc p | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i};
      let η := cor1DiagEta hd a b μ s Θ; let ηDot := cor1DiagEtaDot hd a b μ s Θ;
      -α (shrunkenBarrier h (Matrix.diagonal d) (x t) (η t • onesVec p)) +
        raCBFMargin (Matrix.diagonal d) (η t) (ηDot t)
          (raCBFBoxProjectedNu h Δ θMin θMax hBox (x t) (θHat t) (η t)) ≤
        lieDeriv h f (x t) + lieDerivMat h g (x t) (u t)) :
    let Θ : Set (Euc p) := {θ : Euc p | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i};
    let η := cor1DiagEta hd a b μ s Θ;
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d) (η t • onesVec p)) ∧
    (∀ t ≥ 0, x t ∈ safeSet h) ∧ ∀ t ≥ fxtDiagTimeBound hd a b μ s,
      shrunkenSafeSet h (Matrix.diagonal d) (η t • onesVec p) = safeSet h := by
  let Θ : Set (Euc p) := {θ : Euc p | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i}
  have hΘ_bdd : Bornology.IsBounded Θ := by
    let B : ℝ := ∑ i : Fin p, max |θMin i| |θMax i|
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨√p * B, fun θ hθ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_le_sqrt_card_mul_supNorm θ).trans (mul_le_mul_of_nonneg_left ?_
      (Real.sqrt_nonneg _))
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
    rw [supNorm_le_iff hB_nn]; intro i
    have hi : |θ.ofLp i| ≤ max |θMin i| |θMax i| := by
      rw [abs_le]
      exact ⟨by linarith [(hθ i).1, neg_abs_le (θMin i), le_max_left |θMin i| |θMax i|],
        by linarith [(hθ i).2, le_abs_self (θMax i), le_max_right |θMin i| |θMax i|]⟩
    exact hi.trans (Finset.single_le_sum (f := fun j ↦ max |θMin j| |θMax j|)
      (fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)) (Finset.mem_univ i))
  have herr := supNorm_rowProj_paramError_le_cor1Eta hd ha hb hμ hs hΘ_bdd hθStar hθHat0 hreg
    hnullM hnullΔ hsing hθ_cont hθ_deriv
  simpa only [cor1DiagEta_def, cor1DiagEtaDot_def, fxtDiagTimeBound_def] using
    adaptive_safety_forward_invariance hd hh hα ha hb hμ hs hx_cont hx_deriv hx0
      (fun t ht ↦ raCBFBoxProjectedNu_le_lieDerivMat h Δ θMin θMax hBox
        ((hnullΔ t ht).trans hnull0) hθStar (herr t ht)) hcbf

end AdaptiveSafetyTheorem

end Papers.arxiv_2204_10453
