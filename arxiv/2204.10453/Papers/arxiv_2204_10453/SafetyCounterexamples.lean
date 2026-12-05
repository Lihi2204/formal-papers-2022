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

public import Papers.arxiv_2204_10453.AdaptiveSafety

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Adaptive Safety and Trajectory-Level Counterexamples

This module formalizes under standard Lean axioms the closed-form single-mode fixed-time adaptation
ODE solver (`tanSqDecay`, `hasDerivAt_fxt_const_mode`), the counterexamples for the compensation
sign and rank-deficient coordinatewise box projection in Theorem 5, and the global $C^1$
trajectory-level counterexamples for Section 3 from Black, Arabi, and Panagou, *Fixed-Time
Parameter Adaptation for Safe Control Synthesis* (`arXiv:2204.10453v1`).

## Main declarations

- **Exact single-mode fixed-time ODE profile**: `tanSqDecay`, `tanSqDecay_def`,
  `hasDerivAt_fxt_const_mode`.
- **Theorem 5 erratum counterexamples**: `adaptive_safety_plus_nu_counterexample`,
  `raCBFBoxProjectedNu_rankDef_counterexample`.
- **Trajectory-level Section 3 counterexamples**:
  `fxt_adaptation_omegaSet_inside_init_counterexample`,
  `cor1_swapped_constants_trajectory_counterexample`.

## Source correspondence

- Source file: `root.tex`:
  - Section 3.3 (`\label{Thm: FxT Parameter Adaptation}`,
    `\label{Cor: upper bound parameter error}`, lines 516–675) and Section 4
    (`\label{Thm: Adaptive Safety}`, lines 849–913).

## Formalization notes

1. **Disturbance compensation sign and rank-deficient coordinatewise projection in Theorem 5**
   (`arXiv:2204.10453v1`, Section 4, `\eqref{RaCBF Condition}`–`\eqref{eq: safety projection}`,
   lines 855–905): Adding $+\nu(\hat{\theta})$ in $r(t, \hat{\theta}) = \mathrm{Tr}(\Gamma^{-1})
   \eta \dot{\eta} + \nu(\hat{\theta})$ reverses the worst-case sign when $\nu(\hat{\theta}) < 0$
   (`adaptive_safety_plus_nu_counterexample`), while coordinatewise box projection around
   $\hat{\theta}_i \pm \eta$ can overestimate $L_\Delta h(x)\theta^*$ when $\Delta(x)$ is
   rank-deficient (`raCBFBoxProjectedNu_rankDef_counterexample`).
2. **Trajectory-level witnesses for Section 3 errata** (`arXiv:2204.10453v1`, Section 3):
   `fxt_adaptation_omegaSet_inside_init_counterexample` exhibits a global $C^1$ adaptation
   trajectory initialized inside a compact convex polytope $\Theta$ that exits $\Theta$, and
   `cor1_swapped_constants_trajectory_counterexample` exhibits a global $C^1$ adaptation trajectory
   violating the swapped-$c_1/c_2$ envelope of `\eqref{eq.err_bound}`.
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2204_10453

/-! ## Exact Single-Mode Fixed-Time Profile and Trajectory Counterexamples -/

section Counterexamples

/-- Clamped squared-tangent fixed-time decay profile $\tan^2(\max\{a_0 - r t, 0\})$. -/
noncomputable def tanSqDecay (a₀ r t : ℝ) : ℝ :=
  (Real.tan (max (a₀ - r * t) 0)) ^ 2

/-- Definitional equality for `tanSqDecay`. -/
theorem tanSqDecay_def (a₀ r t : ℝ) :
    tanSqDecay a₀ r t = (Real.tan (max (a₀ - r * t) 0)) ^ 2 := rfl

private lemma hasDerivAt_tanSqDecay {a₀ r t : ℝ} (ha₀_lt : a₀ < Real.pi / 2)
    (hr : 0 < r) (ht : 0 ≤ t) :
    HasDerivAt (tanSqDecay a₀ r)
      (-2 * r * (Real.tan (max (a₀ - r * t) 0) ^ 3 + Real.tan (max (a₀ - r * t) 0))) t := by
  let t₀ : ℝ := a₀ / r
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hdiff_pos : 0 < a₀ - r * t := by
      have : t * r < a₀ := (lt_div_iff₀ hr).mp hlt
      linarith
    have hθ_lt : a₀ - r * t < Real.pi / 2 := by linarith [mul_nonneg hr.le ht]
    have hcos_pos : 0 < Real.cos (a₀ - r * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hθ_lt⟩
    have hlin : HasDerivAt (fun τ ↦ a₀ - r * τ) (-r) t :=
      (((hasDerivAt_id t).const_mul r).const_sub a₀).congr_deriv (by ring)
    have htan_d : HasDerivAt (fun τ ↦ Real.tan (a₀ - r * τ))
        (1 / Real.cos (a₀ - r * t) ^ 2 * (-r)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_tan hcos_pos.ne') hlin
    have hsq_d : HasDerivAt (fun τ ↦ Real.tan (a₀ - r * τ) * Real.tan (a₀ - r * τ))
        (2 * Real.tan (a₀ - r * t) * (1 / Real.cos (a₀ - r * t) ^ 2 * (-r))) t :=
      (htan_d.mul htan_d).congr_deriv (by ring)
    have hev : tanSqDecay a₀ r =ᶠ[𝓝 t] fun τ ↦ Real.tan (a₀ - r * τ) * Real.tan (a₀ - r * τ) := by
      have hopen : IsOpen {τ : ℝ | 0 < a₀ - r * τ} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
      filter_upwards [hopen.mem_nhds hdiff_pos] with τ hτ
      rw [tanSqDecay_def, max_eq_left hτ.le, sq]
    refine (hsq_d.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_left hdiff_pos.le]
    have hsec : 1 / Real.cos (a₀ - r * t) ^ 2 = 1 + Real.tan (a₀ - r * t) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
        Real.cos_sq_add_sin_sq]
    rw [hsec]; ring
  · have ha₀_eq : a₀ = r * t₀ := by dsimp only [t₀]; field_simp [hr.ne']
    have hmax0 : max (a₀ - r * t₀) 0 = 0 := by rw [ha₀_eq, sub_self, max_self]
    rw [hmax0, Real.tan_zero]; norm_num
    have hφ0 : tanSqDecay a₀ r t₀ = 0 := by rw [tanSqDecay_def, hmax0, Real.tan_zero]; simp
    have hright : HasDerivWithinAt (tanSqDecay a₀ r) 0 (Ici t₀) t₀ := by
      refine (hasDerivWithinAt_const t₀ (Ici t₀) (0 : ℝ)).congr (fun τ (hτ : t₀ ≤ τ) ↦ ?_) hφ0
      have hle : a₀ - r * τ ≤ 0 := by rw [ha₀_eq]; nlinarith [mul_le_mul_of_nonneg_left hτ hr.le]
      rw [tanSqDecay_def, max_eq_right hle, Real.tan_zero]; simp
    have hleft : HasDerivWithinAt (tanSqDecay a₀ r) 0 (Iic t₀) t₀ := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      let maj : ℝ → ℝ := fun τ ↦ 4 * r ^ 2 * |t₀ - τ|
      have hmaj_lim : Tendsto maj (𝓝[Iic t₀ \ {t₀}] t₀) (𝓝 0) := by
        have hc : Continuous maj := continuous_const.mul (continuous_const.sub continuous_id).abs
        exact ((by simp [maj] : maj t₀ = 0) ▸ hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hmaj_lim
      have hopen : IsOpen {τ : ℝ | r * (t₀ - τ) < Real.pi / 3} :=
        isOpen_lt (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hopen.mem_nhds (by simp [Real.pi_pos]))] with τ hτ hlt3
      have hτ_lt : τ < t₀ := lt_of_le_of_ne hτ.1 hτ.2
      have hsub_pos : 0 < t₀ - τ := sub_pos.mpr hτ_lt
      let θ : ℝ := r * (t₀ - τ)
      have hθ_pos : 0 < θ := mul_pos hr hsub_pos
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt3.le
        rwa [Real.cos_pi_div_three] at hanti
      have htan_nn : 0 ≤ Real.tan θ :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ_pos.le (by linarith [Real.pi_pos])
      have htan_le : Real.tan θ ≤ 2 * θ := by
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
        nlinarith [Real.sin_le hθ_pos.le]
      have hφ_eq : tanSqDecay a₀ r τ = Real.tan θ ^ 2 := by
        dsimp only [θ]
        rw [tanSqDecay_def, ha₀_eq, show r * t₀ - r * τ = r * (t₀ - τ) by ring,
          max_eq_left hθ_pos.le]
      have hφ_le : tanSqDecay a₀ r τ ≤ 4 * r ^ 2 * (t₀ - τ) ^ 2 := by
        rw [hφ_eq]
        calc Real.tan θ ^ 2 ≤ (2 * θ) ^ 2 := pow_le_pow_left₀ htan_nn htan_le 2
          _ = 4 * r ^ 2 * (t₀ - τ) ^ 2 := by dsimp only [θ]; ring
      rw [slope_def_field, hφ0, sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg _),
        show |τ - t₀| = t₀ - τ by rw [abs_sub_comm, abs_of_pos hsub_pos]]
      calc tanSqDecay a₀ r τ / (t₀ - τ)
          ≤ (4 * r ^ 2 * (t₀ - τ) ^ 2) / (t₀ - τ) :=
            div_le_div_of_nonneg_right hφ_le hsub_pos.le
        _ = maj τ := by dsimp only [maj]; rw [abs_of_pos hsub_pos]; field_simp [hsub_pos.ne']
    have hunion := hright.union hleft
    have huniv : Ici t₀ ∪ Iic t₀ = Set.univ :=
      Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt t₀ s |>.imp id le_of_lt⟩
    rwa [huniv, hasDerivWithinAt_univ] at hunion
  · have hdiff_neg : a₀ - r * t < 0 := by
      have : a₀ < t * r := (div_lt_iff₀ hr).mp hgt
      linarith
    have hmax0 : max (a₀ - r * t) 0 = 0 := max_eq_right hdiff_neg.le
    rw [hmax0, Real.tan_zero]; norm_num
    have hev : tanSqDecay a₀ r =ᶠ[𝓝 t] fun _ ↦ 0 := by
      have hopen : IsOpen {τ : ℝ | a₀ - r * τ < 0} :=
        isOpen_lt (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
      filter_upwards [hopen.mem_nhds hdiff_neg] with τ hτ
      rw [tanSqDecay_def, max_eq_right hτ.le, Real.tan_zero]; simp
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Single-mode exact global $C^1$ solution of `fxtUpdateLaw` ($\mu = 4$) along an eigenmode $e$ of
$\Gamma M_0^\top M_0$ with nullspace offset $w_0 \in \mathcal{N}(M_0)$. -/
theorem hasDerivAt_fxt_const_mode {q p : ℕ}
    (Γ : Matrix (Fin p) (Fin p) ℝ) (M₀ : Matrix (Fin q) (Fin p) ℝ)
    (θStar w₀ e : Euc p) {a b s κ c a₀ r : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hr : 0 < r) (ha₀ : a₀ < Real.pi / 2)
    (hw₀ : M₀.toEuclideanLin w₀ = 0)
    (hMe : ‖M₀.toEuclideanLin e‖ = s)
    (heig : Γ.toEuclideanLin (M₀ᵀ.toEuclideanLin (M₀.toEuclideanLin e)) = κ • e)
    (ha_eq : a * κ * c * √(c * s) = 2 * c * r)
    (hb_eq : b * κ * c = 2 * c * r * √(c * s))
    {t : ℝ} (ht : 0 ≤ t) :
    let θHat : ℝ → Euc p := fun τ ↦ θStar + w₀ - (c * tanSqDecay a₀ r τ) • e
    HasDerivAt θHat
      (fxtUpdateLaw Γ a b 4 M₀ (M₀.toEuclideanLin (paramError θStar (θHat t)))) t := by
  intro θHat
  set θ := max (a₀ - r * t) 0
  have hθ_nn : 0 ≤ θ := le_max_right _ _
  have hθ_lt : θ < Real.pi / 2 :=
    max_lt (by linarith [mul_nonneg hr.le ht]) Real.pi_div_two_pos
  have htan_nn : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ_nn hθ_lt.le
  have hd_φ := hasDerivAt_tanSqDecay ha₀ hr ht
  have hd_θ : HasDerivAt θHat ((2 * c * r * (Real.tan θ ^ 3 + Real.tan θ)) • e) t := by
    have hd1 := ((hasDerivAt_const t (θStar + w₀)).sub ((hd_φ.const_mul c).smul_const e))
    refine hd1.congr_deriv ?_
    rw [zero_sub, ← neg_smul]
    congr 1; dsimp only [θ]; ring
  refine hd_θ.congr_deriv ?_
  have herr_eq : paramError θStar (θHat t) = -w₀ + (c * Real.tan θ ^ 2) • e := by
    dsimp only [θHat, θ]
    rw [paramError_def, tanSqDecay_def]; abel
  have hv_eq : M₀.toEuclideanLin (paramError θStar (θHat t)) =
      (c * Real.tan θ ^ 2) • M₀.toEuclideanLin e := by
    rw [herr_eq, map_add, map_neg, hw₀, neg_zero, zero_add, map_smul]
  rw [hv_eq]
  rcases eq_or_lt_of_le htan_nn with htan0 | htan_pos
  · rw [← htan0]; simp [fxtUpdateLaw_zero_right]
  · have hv_norm : ‖(c * Real.tan θ ^ 2) • M₀.toEuclideanLin e‖ = c * s * Real.tan θ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hMe]; ring
    have hrpow : (c * s * Real.tan θ ^ 2) ^ (2 / (4 : ℝ)) = √(c * s) * Real.tan θ := by
      rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity), Real.sqrt_sq htan_pos.le]
    have hcs_pos : 0 < √(c * s) := Real.sqrt_pos.mpr (mul_pos hc hs)
    rw [fxtUpdateLaw_def, hv_norm, hrpow, map_smul, map_smul, heig, smul_smul, smul_smul]
    congr 1
    have hb_div : b * κ * c / √(c * s) = 2 * c * r :=
      (div_eq_iff hcs_pos.ne').mpr hb_eq
    calc (2 * c * r) * (Real.tan θ ^ 3 + Real.tan θ)
        = (a * κ * c * √(c * s)) * Real.tan θ ^ 3 + (b * κ * c / √(c * s)) * Real.tan θ := by
          rw [ha_eq, hb_div]; ring
      _ = (a * (√(c * s) * Real.tan θ) + b / (√(c * s) * Real.tan θ)) *
            (c * Real.tan θ ^ 2) * κ := by
          field_simp [hcs_pos.ne', htan_pos.ne']

private lemma hasDerivAt_euc1_fn {φ : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun τ ↦ (!₂[φ τ] : Euc 1)) (!₂[d] : Euc 1) t := by
  let emb : ℝ →L[ℝ] Euc 1 :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have heq : (fun τ ↦ (!₂[φ τ] : Euc 1)) = fun τ ↦ emb (φ τ) := by
    ext τ i; fin_cases i; simp [emb]
  have hd : (!₂[d] : Euc 1) = emb d := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [emb]
  rw [heq, hd]; exact emb.hasFDerivAt.comp_hasDerivAt t h

/-- **Erratum 8a (`adaptive_safety_plus_nu_counterexample`)**:
On $n = m = p = 1$ with $h(x) = x_0$, $f = 0$, $g = \Delta = 1$, $\Theta = [-10, -5]$,
$\theta^* = \hat{\theta}(t) = -10 \in \Theta$, $\Gamma = 1$, and $\alpha = \mathrm{id}$, the
constant control $u(t) = -5$ satisfies the source's $+\nu$ inequality
$L_f h_r(z) + L_g h_r(z) u \ge -\alpha(h_r(z)) + (\mathrm{Tr}(\Gamma^{-1})\eta\dot{\eta} + \nu)$
for every $z \in S_r$ and every $t \ge 0$, yet $x(t) = -15 t$ starts at $x(0) = 0 \in S_r$ and
satisfies $h(x(t)) < 0$ ($x(t) \notin S$) for **every** $t > 0$. -/
theorem adaptive_safety_plus_nu_counterexample :
    let d : Fin 1 → ℝ := ![1]
    let hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i; simp [d]
    let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
    let f : Euc 1 → Euc 1 := fun _ ↦ 0
    let g : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Δ : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let h : Euc 1 → ℝ := fun x ↦ x.ofLp 0
    let θMin : Fin 1 → ℝ := ![-10]
    let θMax : Fin 1 → ℝ := ![-5]
    let hBox : ∀ i, θMin i ≤ θMax i := fun i ↦ by fin_cases i; simp [θMin, θMax]; norm_num
    let Θ : Set (Euc 1) := {θ | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i}
    let θStar : Euc 1 := !₂[-10]
    let θHat : ℝ → Euc 1 := fun _ ↦ !₂[-10]
    let u : ℝ → Euc 1 := fun _ ↦ !₂[-5]
    let x : ℝ → Euc 1 := fun t ↦ !₂[-15 * t]
    let η := cor1Eta hΓ (fxtC1 1 4 (fxtKV hΓ 1)) (fxtC2 1 4 (fxtKV hΓ 1)) 4 0
    let ηDot := cor1EtaDot hΓ (fxtC1 1 4 (fxtKV hΓ 1)) (fxtC2 1 4 (fxtKV hΓ 1)) 4 0
    Differentiable ℝ h ∧ IsExtendedClassK (id : ℝ → ℝ) ∧ θStar ∈ Θ ∧ θHat 0 ∈ Θ ∧
    (∀ t ≥ 0, HasDerivAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) 1 1 4 (Δ (x t))
        ((Δ (x t)).toEuclideanLin (paramError θStar (θHat t)))) t) ∧
    x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d) (η 0 • onesVec 1) ∧
    (∀ t ≥ 0, HasDerivAt x (uncertainField f g Δ (u t) θStar (x t)) t) ∧
    (∀ t ≥ 0, ∀ z ∈ shrunkenSafeSet h (Matrix.diagonal d) (η t • onesVec 1),
      -(shrunkenBarrier h (Matrix.diagonal d) z (η t • onesVec 1)) +
        (Matrix.trace (Matrix.diagonal d)⁻¹ * η t * ηDot t +
          raCBFBoxProjectedNu h Δ θMin θMax hBox z (θHat t) (η t)) ≤
        lieDeriv h f z + lieDerivMat h g z (u t)) ∧
    (∀ t > 0, h (x t) < 0 ∧ x t ∉ safeSet h) := by
  intro d hd hΓ f g Δ h θMin θMax hBox Θ θStar θHat u x η ηDot
  have hh_fd : ∀ z : Euc 1, HasFDerivAt h (EuclideanSpace.proj (𝕜 := ℝ) 0) z :=
    fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have htr_inv : Matrix.trace (Matrix.diagonal d)⁻¹ = 1 := by
    have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal d := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [d]
    rw [hinv]; simp [d]
  have hkV : 0 < fxtKV hΓ 1 := fxtKV_pos hΓ zero_lt_one
  have hc₁ : 0 < fxtC1 1 4 (fxtKV hΓ 1) := fxtC1_pos zero_lt_one hkV
  have hc₂ : 0 < fxtC2 1 4 (fxtKV hΓ 1) := fxtC2_pos zero_lt_one hkV
  have hη0_zero : η 0 = 0 := by
    dsimp only [η]; rw [cor1Eta_def, cor1Angle_def, cor1Xi_def]; simp
  refine ⟨fun z ↦ (hh_fd z).differentiableAt, ⟨continuous_id, rfl, strictMono_id⟩,
    fun i ↦ by fin_cases i; simp [θStar, θMin, θMax]; norm_num,
    fun i ↦ by fin_cases i; simp [θHat, θMin, θMax]; norm_num,
    fun t _ ↦ by
      have hv0 : (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) = 0 := by
        simp [paramError_def, θStar, θHat]
      rw [hv0, fxtUpdateLaw_zero_right]; exact hasDerivAt_const t _,
    by rw [mem_shrunkenSafeSet_iff, hη0_zero, zero_smul]; simp [x, h],
    fun t _ ↦ by
      have hf_eq : uncertainField f g Δ (u t) θStar (x t) = !₂[-15] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i
        simp [uncertainField_def, f, g, Δ, u, θStar]; norm_num
      rw [hf_eq]
      exact hasDerivAt_euc1_fn (((hasDerivAt_id t).const_mul (-15)).congr_deriv (by ring)),
    fun t ht z hz ↦ ?_,
    fun t ht ↦ by
      have hlt : h (x t) < 0 := by dsimp only [h, x]; simp; linarith
      exact ⟨hlt, fun hs ↦ not_le_of_gt hlt hs⟩⟩
  have hbar_nn : 0 ≤ shrunkenBarrier h (Matrix.diagonal d) z (η t • onesVec 1) := by
    rw [shrunkenBarrier_def]; exact sub_nonneg.mpr hz
  have hη_nn : 0 ≤ η t := cor1Eta_nonneg hΓ _ _ _ _ _
  have hdot_np : ηDot t ≤ 0 := cor1EtaDot_nonpos hΓ hc₁ hc₂ (by norm_num) ht
  have hprod_np : Matrix.trace (Matrix.diagonal d)⁻¹ * η t * ηDot t ≤ 0 := by
    rw [htr_inv, one_mul]; exact mul_nonpos_of_nonneg_of_nonpos hη_nn hdot_np
  have hnu : raCBFBoxProjectedNu h Δ θMin θMax hBox z (θHat t) (η t) = -10 := by
    rw [raCBFBoxProjectedNu_def, Fin.sum_univ_one]
    have hc0 : lieDerivCol h Δ z 0 = 1 := by rw [lieDerivCol_def, (hh_fd z).fderiv]; simp [Δ]
    rw [hc0, one_mul, one_mul]
    have h1 : (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 - η t) : ℝ) = -10 := by
      rw [Set.projIcc_of_le_left (hBox 0) (by simp [θHat, θMin]; linarith)]; simp [θMin]
    have h2 : (-10 : ℝ) ≤ (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 + η t) : ℝ) := by
      simpa [θMin] using (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 + η t)).2.1
    rw [h1]; exact min_eq_left h2
  have hlf : lieDeriv h f z = 0 := by rw [lieDeriv_def, (hh_fd z).fderiv]; simp [f]
  have hlg : lieDerivMat h g z (u t) = -5 := by rw [lieDerivMat_def, (hh_fd z).fderiv]; simp [g, u]
  rw [hnu, hlf, hlg]; linarith

/-- **Erratum 8b (`raCBFBoxProjectedNu_rankDef_counterexample`)**:
On $n = 1, p = 2$ with rank-deficient $\Delta \equiv [1, 1]$, $h(x) = -x_0$, box
$\Theta = [-1, 1]^2$, $\theta^* = [1, 1]^\top \in \Theta$, and $\Gamma = I_2$, the global $C^1$
adaptation trajectory $\hat{\theta}(t)$ starting inside $\Theta$ at $\hat{\theta}(0) = [1, -1]^\top$
converges by $t = \pi / 2$ to $[2, 0]^\top$, where $\tilde{\theta}(t) = [-1, 1]^\top \in
\mathcal{N}(\Delta)$ and $\|\tilde{\theta}_R(t)\|_\infty = 0$, yet `raCBFBoxProjectedNu` evaluates
to $-1 > -2 = L_\Delta h(x)\theta^*$. -/
theorem raCBFBoxProjectedNu_rankDef_counterexample :
    let Δ : Euc 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1]]
    let h : Euc 1 → ℝ := fun x ↦ -x.ofLp 0
    let θMin : Fin 2 → ℝ := ![-1, -1]
    let θMax : Fin 2 → ℝ := ![1, 1]
    let hBox : ∀ i, θMin i ≤ θMax i := fun i ↦ by fin_cases i <;> simp [θMin, θMax]
    let Θ : Set (Euc 2) := {θ | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i}
    let θStar : Euc 2 := !₂[1, 1]
    let a : ℝ := 1 / (2 * √2)
    let b : ℝ := 1 / √2
    let θHat : ℝ → Euc 2 := fun t ↦
      !₂[2 - tanSqDecay (Real.pi / 4) (1 / 2) t, -tanSqDecay (Real.pi / 4) (1 / 2) t]
    0 < a ∧ 0 < b ∧ θStar ∈ Θ ∧ θHat 0 ∈ Θ ∧
    (∀ t ≥ 0, HasDerivAt θHat
      (fxtUpdateLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) a b 4 (Δ 0)
        ((Δ 0).toEuclideanLin (paramError θStar (θHat t)))) t) ∧
    ∀ t ≥ Real.pi / 2,
      θHat t = !₂[2, 0] ∧
      paramError θStar (θHat t) ∈ nullSpace (Δ 0) ∧
      supNorm (rowProj (Δ 0) (paramError θStar (θHat t))) = 0 ∧
      lieDerivMat h Δ 0 θStar = -2 ∧
      raCBFBoxProjectedNu h Δ θMin θMax hBox 0 (θHat t) 0 = -1 ∧
      lieDerivMat h Δ 0 θStar < raCBFBoxProjectedNu h Δ θMin θMax hBox 0 (θHat t) 0 ∧
      raCBFUnprojectedNu h Δ 0 (θHat t) 0 ≤ lieDerivMat h Δ 0 θStar := by
  intro Δ h θMin θMax hBox Θ θStar a b θHat
  have htan_pi4 : tanSqDecay (Real.pi / 4) (1 / 2) 0 = 1 := by
    rw [tanSqDecay_def, mul_zero, sub_zero, max_eq_left (by linarith [Real.pi_pos]),
      Real.tan_pi_div_four, one_pow]
  have hh_fd : HasFDerivAt h (-(EuclideanSpace.proj (𝕜 := ℝ) 0 : Euc 1 →L[ℝ] ℝ)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.neg
  have hcol : ∀ j : Fin 2, lieDerivCol h Δ 0 j = -1 := fun j ↦ by
    rw [lieDerivCol_def, hh_fd.fderiv]; fin_cases j <;> simp [Δ, Matrix.toLpLin_apply]
  refine ⟨by dsimp only [a]; positivity, by dsimp only [b]; positivity,
    fun i ↦ by fin_cases i <;> simp [θStar, θMin, θMax],
    fun i ↦ by dsimp only [θHat]; rw [htan_pi4]; fin_cases i <;> simp [θMin, θMax]; norm_num,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmode := hasDerivAt_fxt_const_mode (1 : Matrix (Fin 2) (Fin 2) ℝ) (Δ 0) θStar
      !₂[1, -1] !₂[1, 1] (a := a) (b := b) (s := 2) (κ := 2) (c := 1)
      (a₀ := Real.pi / 4) (r := 1 / 2) zero_lt_two zero_lt_one (by norm_num)
      (by linarith [Real.pi_pos])
      (by apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [Δ, Matrix.toLpLin_apply])
      (by rw [EuclideanSpace.norm_eq]; simp [Δ, Matrix.toLpLin_apply]; norm_num)
      (by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
            simp [Δ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] <;> norm_num)
      (by dsimp only [a]; have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne';
          field_simp [hs2])
      (by dsimp only [b]; have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne';
          field_simp [hs2]; nlinarith [Real.mul_self_sqrt zero_le_two]) ht
    have hfn : θHat = fun τ ↦ θStar + !₂[1, -1] - (1 * tanSqDecay (Real.pi / 4) (1 / 2) τ) •
        !₂[1, 1] := by
      ext τ i; fin_cases i <;> simp [θHat, θStar]; ring
    dsimp only at hmode
    rwa [← hfn, ← congrFun hfn t] at hmode
  · have hφ0 : tanSqDecay (Real.pi / 4) (1 / 2) t = 0 := by
      rw [tanSqDecay_def, max_eq_right (by linarith), Real.tan_zero, sq, mul_zero]
    have hθ_eq : θHat t = !₂[2, 0] := by
      dsimp only [θHat]; rw [hφ0]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    have hnull : paramError θStar (θHat t) ∈ nullSpace (Δ 0) := by
      rw [mem_nullSpace_iff, hθ_eq]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [Δ, paramError_def, θStar, Matrix.toLpLin_apply]; ring
    have hsup0 : supNorm (rowProj (Δ 0) (paramError θStar (θHat t))) = 0 := by
      rw [rowProj_eq_zero_iff_mem_nullSpace.mpr hnull, supNorm_zero]
    have hlie : lieDerivMat h Δ 0 θStar = -2 := by
      rw [lieDerivMat_eq_sum_lieDerivCol, Fin.sum_univ_two, hcol 0, hcol 1]
      simp [θStar]; norm_num
    have hbox_val : raCBFBoxProjectedNu h Δ θMin θMax hBox 0 (θHat t) 0 = -1 := by
      rw [hθ_eq, raCBFBoxProjectedNu_def, Fin.sum_univ_two, hcol 0, hcol 1]
      have hp0 : (Set.projIcc (θMin 0) (θMax 0) (hBox 0) 2 : ℝ) = 1 := by
        rw [Set.projIcc_of_right_le (hBox 0) (by simp [θMax])]; simp [θMax]
      have hp1 : (Set.projIcc (θMin 1) (θMax 1) (hBox 1) 0 : ℝ) = 0 := by
        rw [Set.projIcc_of_mem (hBox 1) ⟨by simp [θMin], by simp [θMax]⟩]
      simp [hp0, hp1]
    exact ⟨hθ_eq, hnull, hsup0, hlie, hbox_val, by linarith,
      raCBFUnprojectedNu_le_lieDerivMat h Δ (by rw [hsup0])⟩

/-- **Inside-Polytope Trajectory Counterexample for Theorem 3 (`\eqref{set: Omega}` /
`README.md#formalization-notes`
Item 1)**:
On $p = q = n = 2$ with compact convex $\ell_1$-diamond $\Theta = \{\theta : |\theta_0| + |\theta_1|
\le 1\}$, $M = \Delta \equiv \mathrm{diag}(1, 0)$, $\Gamma = I_2$, $a = b = 1, \mu = 4$, both
$\theta^* = [1, 0]^\top \in \Theta$ and $\hat{\theta}(0) = [0, 1]^\top \in \Theta$, yet the global
$C^1$ trajectory $\hat{\theta}(t) = [1 - \tan^2(\max\{\pi/4 - t/2, 0\}), 1]^\top$ exits $\Theta$ to
$[1, 1]^\top \notin \Omega(x(t), \theta^*)$ for all $t \ge \pi / 2$. -/
theorem fxt_adaptation_omegaSet_inside_init_counterexample :
    let V : Finset (Euc 2) := {!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]}
    let Θ : Set (Euc 2) := {θ | |θ.ofLp 0| + |θ.ofLp 1| ≤ 1}
    let Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
    let θStar : Euc 2 := !₂[1, 0]
    let θHat : ℝ → Euc 2 := fun t ↦ !₂[1 - tanSqDecay (Real.pi / 4) (1 / 2) t, 1]
    IsCompact Θ ∧ Convex ℝ Θ ∧ (V : Set (Euc 2)) ⊆ Θ ∧
    θStar ∈ Θ ∧ θHat 0 ∈ Θ ∧
    (∀ t ≥ 0, HasDerivAt θHat
      (fxtUpdateLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 4 (Δ 0)
        ((Δ 0).toEuclideanLin (paramError θStar (θHat t)))) t) ∧
    ∀ t ≥ Real.pi / 2,
      θHat t ∈ paramCoset Δ 0 θStar ∧ θHat t ∉ Θ ∧ θHat t ∉ omegaSet Δ Θ 0 θStar := by
  intro V Θ Δ θStar θHat
  have hΘ_closed : IsClosed Θ := isClosed_le
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.abs).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs)) continuous_const
  have hΘ_bdd : Bornology.IsBounded Θ := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun θ hθ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    change |θ.ofLp 0| + |θ.ofLp 1| ≤ 1 at hθ
    have hsup : supNorm θ ≤ 1 := by
      rw [supNorm_le_iff zero_le_one]; intro i; fin_cases i
      · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hθ
      · exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hθ
    calc ‖θ‖ ≤ √(2 : ℝ) * supNorm θ := by simpa using norm_le_sqrt_card_mul_supNorm θ
      _ ≤ 2 * 1 := mul_le_mul (by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)) hsup (supNorm_nonneg _) zero_le_two
      _ = 2 := mul_one 2
  have hΘ_conv : Convex ℝ Θ := fun u hu v hv a b ha hb hab ↦ by
    change |u.ofLp 0| + |u.ofLp 1| ≤ 1 at hu
    change |v.ofLp 0| + |v.ofLp 1| ≤ 1 at hv
    change |(a • u + b • v).ofLp 0| + |(a • u + b • v).ofLp 1| ≤ 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := abs_add_le (a * u.ofLp 0) (b * v.ofLp 0)
    have h1 := abs_add_le (a * u.ofLp 1) (b * v.ofLp 1)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
    nlinarith
  have hV_sub : (V : Set (Euc 2)) ⊆ Θ := fun v hv ↦ by
    simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [Θ]
  have htan0 : tanSqDecay (Real.pi / 4) (1 / 2) 0 = 1 := by
    rw [tanSqDecay_def, mul_zero, sub_zero, max_eq_left (by linarith [Real.pi_pos]),
      Real.tan_pi_div_four, one_pow]
  refine ⟨Metric.isCompact_of_isClosed_isBounded hΘ_closed hΘ_bdd, hΘ_conv, hV_sub,
    by simp [Θ, θStar],
    by change |(θHat 0).ofLp 0| + |(θHat 0).ofLp 1| ≤ 1; dsimp only [θHat]; rw [htan0]; simp,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmode := hasDerivAt_fxt_const_mode (1 : Matrix (Fin 2) (Fin 2) ℝ) (Δ 0) θStar
      !₂[0, 1] !₂[1, 0] (a := 1) (b := 1) (s := 1) (κ := 1) (c := 1)
      (a₀ := Real.pi / 4) (r := 1 / 2) zero_lt_one zero_lt_one (by norm_num)
      (by linarith [Real.pi_pos])
      (by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
            simp [Δ, Matrix.toLpLin_apply, Matrix.mulVec_diagonal])
      (by rw [EuclideanSpace.norm_eq]; simp [Δ, Matrix.toLpLin_apply, Matrix.mulVec_diagonal])
      (by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
            simp [Δ, Matrix.toLpLin_apply, Matrix.mulVec_diagonal])
      (by norm_num) (by norm_num) ht
    have hfn : θHat = fun τ ↦ θStar + !₂[0, 1] - (1 * tanSqDecay (Real.pi / 4) (1 / 2) τ) •
        !₂[1, 0] := by
      ext τ i; fin_cases i <;> simp [θHat, θStar]
    dsimp only at hmode
    rwa [← hfn, ← congrFun hfn t] at hmode
  · have hφ0 : tanSqDecay (Real.pi / 4) (1 / 2) t = 0 := by
      rw [tanSqDecay_def, max_eq_right (by linarith), Real.tan_zero, sq, mul_zero]
    have hθ_eq : θHat t = !₂[1, 1] := by
      dsimp only [θHat]; rw [hφ0]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    have hcoset : θHat t ∈ paramCoset Δ 0 θStar := by
      rw [mem_paramCoset_iff, mem_nullSpace_iff, hθ_eq]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [Δ, θStar, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hnot_Θ : θHat t ∉ Θ := by rw [hθ_eq]; simp [Θ]
    exact ⟨hcoset, hnot_Θ, fun hω ↦ hnot_Θ hω.1⟩

/-- **Trajectory Counterexample for Corollary 1 Swapped Constants (`\eqref{eq.err_bound}` /
`README.md#formalization-notes` Item 6)**:
On $p = q = n = 1$ with $M = \Delta \equiv 1$, $\Gamma = \mathrm{diag}(1/2)$, $\Theta = [0, 1]$,
$\theta^* = 1 \in \Theta$, $\hat{\theta}(0) = 0 \in \Theta$, and $a = 16, b = 1, \mu = 4$, the
exact global $C^1$ adaptation trajectory $\hat{\theta}(t) = 1 - \frac{1}{16}\tan^2(\max\{\arctan 4
- t, 0\})$ satisfies every hypothesis of Corollary 1, yet at $t_0 = \arctan(1/4) \in (0, T)$ the
source's swapped-$c_1/c_2$ envelope vanishes ($\eta_{\mathrm{swapped}}(t_0) = 0$) while
$\|\tilde{\theta}_R(t_0)\|_\infty > 0$. -/
theorem cor1_swapped_constants_trajectory_counterexample :
    let d : Fin 1 → ℝ := ![1 / 2]
    let hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i; simp [d]
    let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
    let Δ : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Θ : Set (Euc 1) := {θ | 0 ≤ θ.ofLp 0 ∧ θ.ofLp 0 ≤ 1}
    let θStar : Euc 1 := !₂[1]
    let θHat : ℝ → Euc 1 := fun t ↦ !₂[1 - (1 / 16 : ℝ) * tanSqDecay (Real.arctan 4) 1 t]
    let kV := fxtKV hΓ 1
    let c₁ := fxtC1 16 4 kV
    let c₂ := fxtC2 1 4 kV
    let Veta0 := cor1InitEnergy (Matrix.diagonal d) (paramSetDiam Θ)
    let T := fxtTimeBound 16 1 4 kV
    Bornology.IsBounded Θ ∧ θStar ∈ Θ ∧ θHat 0 ∈ Θ ∧
    (∀ t ≥ 0, HasDerivAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) 16 1 4 (Δ 0)
        ((Δ 0).toEuclideanLin (paramError θStar (θHat t)))) t) ∧
    ∃ t₀ ∈ Ioo 0 T,
      let xiSwapped := Real.arctan (√(c₂ / c₁) * Veta0 ^ (1 / (4 : ℝ)))
      let ASwapped := max (xiSwapped - √(c₁ * c₂) / 4 * t₀) 0
      let etaSwapped := √(2 * lambdaMax hΓ.isHermitian * (√(c₁ / c₂) * Real.tan ASwapped) ^ (4 : ℝ))
      etaSwapped < supNorm (rowProj (Δ 0) (paramError θStar (θHat t₀))) := by
  intro d hd hΓ Δ Θ θStar θHat kV c₁ c₂ Veta0 T
  have hΘ_bdd : Bornology.IsBounded Θ := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun θ hθ ↦ ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hθ.1]
    exact hθ.2
  have hlmin : lambdaMin hΓ.isHermitian = 1 / 2 := by
    let u : Euc 1 := hΓ.isHermitian.eigenvectorBasis 0
    have hu_norm : ‖u‖ = 1 := hΓ.isHermitian.eigenvectorBasis.norm_eq_one 0
    have hu_sq : u.ofLp 0 ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) hu_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn
      simpa using hn
    have hmul := congrFun (hΓ.isHermitian.mulVec_eigenvectorBasis 0) 0
    simp only [Matrix.mulVec_diagonal, d, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at hmul
    have hev0 : hΓ.isHermitian.eigenvalues 0 = 1 / 2 := by
      have hsq_eq := congrArg (· * u.ofLp 0) hmul
      nlinarith [hu_sq]
    rw [lambdaMin_def]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq hev0
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i; exact hev0.ge
  have hkV_eq : kV = 1 := by dsimp only [kV]; rw [fxtKV_def, hlmin]; norm_num
  have hc₁_eq : c₁ = 16 := by dsimp only [c₁]; rw [fxtC1_def, hkV_eq]; norm_num
  have hc₂_eq : c₂ = 1 := by dsimp only [c₂]; rw [fxtC2_def, hkV_eq]; norm_num
  have hT_eq : T = Real.pi / 2 := by
    dsimp only [T]; rw [fxtTimeBound_def, hkV_eq]
    rw [show (16 : ℝ) * 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hdiam_ub : ∀ s ∈ {r : ℝ | ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, r = supNorm (θ₁ - θ₂)}, s ≤ 1 := by
    rintro _ ⟨θ₁, h₁, θ₂, h₂, rfl⟩
    change 0 ≤ θ₁.ofLp 0 ∧ θ₁.ofLp 0 ≤ 1 at h₁
    change 0 ≤ θ₂.ofLp 0 ∧ θ₂.ofLp 0 ≤ 1 at h₂
    rw [supNorm_le_iff zero_le_one]; intro i; fin_cases i
    change |θ₁.ofLp 0 - θ₂.ofLp 0| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  have hdiam_eq : paramSetDiam Θ = 1 := by
    rw [paramSetDiam_def]
    refine le_antisymm (csSup_le ⟨0, θStar, ⟨by simp [θStar], by simp [θStar]⟩, θStar,
      ⟨by simp [θStar], by simp [θStar]⟩, by rw [sub_self, supNorm_zero]⟩ hdiam_ub) ?_
    refine le_csSup ⟨1, hdiam_ub⟩ ⟨(!₂[1] : Euc 1), ⟨by simp, by simp⟩, (0 : Euc 1),
      ⟨by simp, by simp⟩, ?_⟩
    have hle1 : supNorm ((!₂[1] : Euc 1) - (0 : Euc 1)) ≤ 1 := by
      rw [supNorm_le_iff zero_le_one]; intro i; fin_cases i; simp
    have hge1 : (1 : ℝ) ≤ supNorm ((!₂[1] : Euc 1) - (0 : Euc 1)) := by
      simpa using abs_ofLp_le_supNorm ((!₂[1] : Euc 1) - (0 : Euc 1)) 0
    linarith
  have hVeta0_eq : Veta0 = 1 := by
    dsimp only [Veta0]; rw [hdiam_eq, cor1InitEnergy_def, inner_smul_onesVec_inv_diagonal_eq_trace]
    have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal ![2] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [d]
    rw [hinv]; simp
  have htan0 : tanSqDecay (Real.arctan 4) 1 0 = 16 := by
    rw [tanSqDecay_def, mul_zero, sub_zero, max_eq_left (Real.arctan_nonneg.mpr (by norm_num)),
      Real.tan_arctan]
    norm_num
  refine ⟨hΘ_bdd, ⟨by simp [θStar], by simp [θStar]⟩,
    by change 0 ≤ (θHat 0).ofLp 0 ∧ (θHat 0).ofLp 0 ≤ 1; dsimp only [θHat]; rw [htan0]; simp,
    fun t ht ↦ ?_, ?_⟩
  · have hmode := hasDerivAt_fxt_const_mode (Matrix.diagonal d) (Δ 0) θStar 0 (!₂[1] : Euc 1)
      (a := 16) (b := 1) (s := 1) (κ := 1 / 2) (c := 1 / 16) (a₀ := Real.arctan 4) (r := 1)
      zero_lt_one (by norm_num) zero_lt_one (Real.arctan_lt_pi_div_two 4) (by simp)
      (by rw [EuclideanSpace.norm_eq]; simp [Δ])
      (by apply WithLp.ofLp_injective 2; ext i; fin_cases i
          simp [d, Δ, Matrix.toLpLin_apply, Matrix.mulVec_diagonal])
      (by rw [show √((1 / 16 : ℝ) * 1) = 1 / 4 by
            rw [mul_one, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]];
          norm_num)
      (by rw [show √((1 / 16 : ℝ) * 1) = 1 / 4 by
            rw [mul_one, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]];
          norm_num) ht
    have hfn : θHat = fun τ ↦ θStar + 0 - ((1 / 16 : ℝ) * tanSqDecay (Real.arctan 4) 1 τ) •
        (!₂[1] : Euc 1) := by
      ext τ i; fin_cases i; simp [θHat, θStar]
    dsimp only at hmode
    rwa [← hfn, ← congrFun hfn t] at hmode
  · refine ⟨Real.arctan (1 / 4), ⟨Real.arctan_pos.mpr (by norm_num),
      hT_eq ▸ Real.arctan_lt_pi_div_two (1 / 4)⟩, ?_⟩
    dsimp only
    have hxi_sw : Real.arctan (√(c₂ / c₁) * Veta0 ^ (1 / (4 : ℝ))) = Real.arctan (1 / 4) := by
      rw [hc₁_eq, hc₂_eq, hVeta0_eq, Real.one_rpow, mul_one,
        show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrate : √(c₁ * c₂) / 4 = 1 := by
      rw [hc₁_eq, hc₂_eq, show (16 * 1 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    rw [hxi_sw, hrate, one_mul, sub_self, max_self, Real.tan_zero, mul_zero,
      Real.zero_rpow (by norm_num), mul_zero, Real.sqrt_zero]
    have hnull0 : nullSpace (Δ 0) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw; simpa [Δ] using mem_nullSpace_iff.mp hw
    have hrow_id : rowProj (Δ 0) (paramError θStar (θHat (Real.arctan (1 / 4)))) =
        paramError θStar (θHat (Real.arctan (1 / 4))) := by
      have htop : rowSpace (Δ 0) = ⊤ := by
        rw [rowSpace_def, hnull0, Submodule.bot_orthogonal_eq_top]
      change (rowSpace (Δ 0)).starProjection _ = _
      rw [htop, Submodule.starProjection_top]; rfl
    rw [hrow_id]
    have hlt_atan : Real.arctan (1 / 4) < Real.arctan 4 :=
      Real.arctan_lt_arctan_iff.mpr (by norm_num)
    have hθ_pos : 0 < max (Real.arctan 4 - 1 * Real.arctan (1 / 4)) 0 :=
      lt_max_of_lt_left (by linarith)
    have hθ_lt : max (Real.arctan 4 - 1 * Real.arctan (1 / 4)) 0 < Real.pi / 2 :=
      max_lt (by linarith [Real.arctan_lt_pi_div_two 4,
        Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)]) Real.pi_div_two_pos
    have htan_pos : 0 < Real.tan (max (Real.arctan 4 - 1 * Real.arctan (1 / 4)) 0) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
    have hc0_pos : 0 < (paramError θStar (θHat (Real.arctan (1 / 4)))).ofLp 0 := by
      dsimp only [θStar, θHat]
      rw [paramError_def, tanSqDecay_def]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero]
      have hsq : 0 < Real.tan (max (Real.arctan 4 - 1 * Real.arctan (1 / 4)) 0) ^ 2 :=
        sq_pos_of_pos htan_pos
      linarith
    exact lt_of_lt_of_le (abs_pos.mpr hc0_pos.ne') (abs_ofLp_le_supNorm _ 0)

end Counterexamples

end Papers.arxiv_2204_10453
