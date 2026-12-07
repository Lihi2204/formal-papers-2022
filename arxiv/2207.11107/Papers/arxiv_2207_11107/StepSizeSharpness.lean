module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11107.TsengExtrapolation

import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
import Mathlib.Analysis.Complex.Basic

/-!
# Step-Size Sharpness Counterexample for Error-Free Extrapolated Tseng (Remark 11(iii))

Explicit Hilbert-space counterexample demonstrating that Remark 11(iii) of Buris Tongnoi,
*Tseng's Algorithm with Extrapolation from the Past Endowed with Variable Metrics and Error Terms*
(`arXiv:2207.11107v1`, line 349) fails if the uniform strict step-size ceiling
$\gamma_n \le \lambda < (2\mu\beta)^{-1}$ is weakened to $0 < \gamma_n < (2\mu\beta)^{-1}$ with
$\liminf_{n \to \infty} \gamma_n > 0$.

## Main declarations

- `tsengEP_remark11_iii_counterexample`: concrete instance on `EuclideanSpace ℝ (Fin 2)` with
  maximally monotone $A = \mathrm{ofFun}(\mathrm{tsengSkewRot})$, $1$-Lipschitz monotone
  $B = \mathrm{tsengSkewRot}$, $U_n \equiv \mathrm{Id}$ ($\alpha = \mu = \beta = 1$),
  $\gamma_n = \frac{1}{2} - \frac{1}{400} 2^{-n}$ satisfying $0 < \gamma_n < (2\mu\beta)^{-1}$
  and $\liminf_n \gamma_n = \frac{1}{2} > 0$, and zero errors, whose iterates diverge from the
  unique zero $0 \in \mathrm{zer}(A + B)$ and fail residual square-summability.

## Source correspondence & formalization notes

Anchored to `arXiv_Upload_var_metric_Tseng.tex` (Remark 11(iii), line 349). See
`README.md#formalization-notes` (§3).
-/

public section

namespace Papers.arxiv_2207_11107

open ContinuousLinearMap Filter MonotoneOperator Set Topology
open scoped InnerProductSpace

section Remark11Counterexample

private def toC (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

private def ofC (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re else z.im

private lemma toC_inj {x y : EuclideanSpace ℝ (Fin 2)} (h : toC x = toC y) : x = y := by
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

@[simp] private lemma toC_zero : toC 0 = 0 := by
  apply Complex.ext <;> simp [toC]

@[simp] private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

@[simp] private lemma toC_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

@[simp] private lemma toC_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

@[simp] private lemma toC_smul (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toC (a • x) = (a : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

@[simp] private lemma toC_skewRot (x : EuclideanSpace ℝ (Fin 2)) :
    toC (tsengSkewRot x) = Complex.I * toC x := by
  apply Complex.ext <;> simp [toC, tsengSkewRot_apply]

private lemma norm_toC (x : EuclideanSpace ℝ (Fin 2)) : ‖toC x‖ = ‖x‖ := by
  have hsq : ‖toC x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toC, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma skewRot_continuous : Continuous tsengSkewRot := by
  have hL : LipschitzWith 1 tsengSkewRot := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    have ⟨_, _, hB_lip, _⟩ := tsengEP_noncocoercive_witness
    simpa [dist_eq_norm] using hB_lip x y
  exact hL.continuous

private lemma resolvent_skewRot_eq {γ : ℝ} (hγ : 0 < γ)
    (hA : IsMaximalMonotone (ofFun tsengSkewRot)) (y : EuclideanSpace ℝ (Fin 2)) :
    toC (resolvent (fun z ↦ (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ''
        ofFun tsengSkewRot z) 1 y) =
      ((1 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ * toC y := by
  have him : resolvent (fun z ↦ (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ''
      ofFun tsengSkewRot z) 1 y = resolvent (ofFun tsengSkewRot) γ y := by
    simpa using resolvent_smul_image_one_eq
      ⟨ContinuousLinearMap.id ℝ _, 1, zero_lt_one, inPosSelfAdjointCone_id⟩ hA hγ y
  have hne : (1 : ℂ) + (γ : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  let p := ofC (((1 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ * toC y)
  have hp_eq : p = resolvent (ofFun tsengSkewRot) γ y :=
    (hA.eq_resolvent_iff hγ).mpr ⟨tsengSkewRot p, rfl, toC_inj <| by
      rw [toC_add, toC_smul, toC_skewRot]; simp only [p, toC_ofC]
      calc ((1 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ * toC y +
            (γ : ℂ) * (Complex.I * (((1 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ * toC y))
          = ((1 : ℂ) + (γ : ℂ) * Complex.I) *
              (((1 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ * toC y) := by ring
        _ = toC y := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]⟩
  rw [him, ← hp_eq]; simp [p]

private lemma norm_one_add_I_real_mul (r : ℝ) : 1 ≤ ‖(1 : ℂ) + (r : ℂ) * Complex.I‖ := by
  simpa using Complex.abs_re_le_norm ((1 : ℂ) + (r : ℂ) * Complex.I)

private lemma norm_two_sub_I_div_five : ‖((2 : ℂ) - Complex.I) / 5‖ ≤ 1 / 2 := by
  have hsq : ‖((2 : ℂ) - Complex.I) / 5‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
  exact (norm_add_le _ _).trans (by norm_num)

private lemma norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by norm_num)

private lemma norm_seven_sub_I_div_five : ‖((7 : ℂ) - Complex.I) / 5‖ ≤ 2 := by
  rw [norm_div, show ‖(5 : ℂ)‖ = 5 by norm_num, div_le_iff₀ (by norm_num)]
  exact (norm_sub_le _ _).trans (by norm_num)

private lemma norm_neg_three_sub_I_div_five : ‖((-3 : ℂ) - Complex.I) / 5‖ ≤ 1 := by
  rw [norm_div, show ‖(5 : ℂ)‖ = 5 by norm_num, div_le_iff₀ (by norm_num)]
  exact (norm_sub_le _ _).trans (by norm_num)

private lemma norm_one_add_I_sq : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]; norm_num

private lemma one_lt_norm_one_add_three_I : (3 : ℝ) < ‖(1 : ℂ) + 3 * Complex.I‖ := by
  have hsq : (3 : ℝ) ^ 2 < ‖(1 : ℂ) + 3 * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp hsq

private lemma norm_one_sub_three_I_lt_four : ‖(1 : ℂ) - 3 * Complex.I‖ < 4 := by
  have hsq : ‖(1 : ℂ) - 3 * Complex.I‖ ^ 2 < (4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Explicit counterexample to the literal un-uniformized step-size condition of Remark 11(iii)
(`0 < γ_n < (2 μ β)⁻¹` and `liminf γ_n > 0` without `∃ λ < (2 μ β)⁻¹, ∀ n, γ_n ≤ λ`):
on $H = \mathbb{R}^2$ with $A = \mathrm{ofFun}(\mathrm{tsengSkewRot})$, $B = \mathrm{tsengSkewRot}$
($\beta = 1$), $U_n \equiv \mathrm{Id}$ ($\alpha = \mu = 1$, $(2\mu\beta)^{-1} = 1/2$), zero errors,
and $\gamma_n = \frac{1}{2} - \frac{1}{400} 2^{-n}$, all literal hypotheses hold while
$\|x_n - p_n\| \ge 1/8$, $\|x_n\| \ge 1/4$, and $\|p_n\| \ge 7/10$ for all $n$, so residual
square-summability and convergence to the unique zero $0 \in \mathrm{zer}(A + B)$ both fail. -/
theorem tsengEP_remark11_iii_counterexample :
    (let H := EuclideanSpace ℝ (Fin 2)
    let A : H → Set H := ofFun tsengSkewRot
    let B : H → H := tsengSkewRot
    let U : ℕ → H →L[ℝ] H := fun _ ↦ ContinuousLinearMap.id ℝ H
    let γ : ℕ → ℝ := fun n ↦ 1 / 2 - (1 / 400 : ℝ) * (2⁻¹ : ℝ) ^ n
    let x₀ : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else -1 / 2
    let p_init : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
    let x := tsengEPX A B U γ 0 0 0 x₀ p_init
    let p := tsengEPP A B U γ 0 0 0 x₀ p_init
    IsMaximalMonotone A ∧ IsMonotoneOperator B ∧ (∀ u v : H, ‖B u - B v‖ ≤ 1 * ‖u - v‖) ∧
      zeroSet (opAdd A (ofFun B)) = {0} ∧ (∀ n, InPosSelfAdjointCone 1 (U n)) ∧
      (BddAbove (Set.range fun n ↦ ‖U n‖)) ∧ (⨆ n, ‖U n‖ = (1 : ℝ)) ∧
      (∀ n, LoewnerLE (U n) ((1 + (0 : ℕ → ℝ) n) • U (n + 1))) ∧
      (∀ n, 0 < γ n ∧ γ n < 1 / (2 * (⨆ n, ‖U n‖) * 1)) ∧ (0 < Filter.liminf γ atTop) ∧
      ¬ Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧
      (¬ ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
      (¬ ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)))) := by
  intro H A B U γ x₀ p_init x p
  have ⟨_, hB_mono, hB_lip, _⟩ := tsengEP_noncocoercive_witness
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_ofFun_of_continuous hB_mono skewRot_continuous
  have hzer_eq : zeroSet (opAdd A (ofFun B)) = {0} := by
    ext z; constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      have hu' : u = B z := hu; have hv' : v = B z := hv
      rw [hu', hv'] at huv
      have hc : (2 : ℂ) * Complex.I * toC z = 0 := by
        have hz := congrArg toC huv
        dsimp only [B, H] at hz
        rw [toC_add, toC_skewRot, toC_zero] at hz
        linear_combination hz
      have hz0 : toC z = 0 := (mul_eq_zero.mp hc).resolve_left (by simp [Complex.ext_iff])
      exact toC_inj (by simpa using hz0)
    · intro hz; rw [hz]; refine ⟨0, ?_, 0, ?_, add_zero 0⟩
      · change (0 : H) = B 0; dsimp only [H]; apply toC_inj; simp [B]
      · change (0 : H) = B 0; dsimp only [H]; apply toC_inj; simp [B]
  have hU_cone : ∀ n, InPosSelfAdjointCone 1 (U n) := fun _ ↦ inPosSelfAdjointCone_id
  have hU_bdd : BddAbove (Set.range fun n ↦ ‖U n‖) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact ContinuousLinearMap.norm_id_le⟩
  have hU_sup : ⨆ n, ‖U n‖ = (1 : ℝ) := by
    have h1 : ∀ n, ‖U n‖ = (1 : ℝ) := fun _ ↦ by
      dsimp only [U, H]; exact ContinuousLinearMap.norm_id
    simp [h1]
  have hU_step : ∀ n, LoewnerLE (U n) ((1 + (0 : ℕ → ℝ) n) • U (n + 1)) := fun _ ↦ by
    dsimp only [U]; rw [Pi.zero_apply, add_zero, one_smul]; exact loewnerLE_refl _
  have hε_pos : ∀ n, 0 < (1 / 400 : ℝ) * (2⁻¹ : ℝ) ^ n := fun _ ↦ by positivity
  have hε_le : ∀ n, (1 / 400 : ℝ) * (2⁻¹ : ℝ) ^ n ≤ 1 / 400 := fun n ↦ by
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (n := n))
      (by positivity : (0 : ℝ) ≤ 1 / 400)
  have hγ_cond : ∀ n, 0 < γ n ∧ γ n < 1 / (2 * (⨆ n, ‖U n‖) * 1) := fun n ↦ by
    rw [hU_sup]; dsimp only [γ]; constructor <;> linarith [hε_pos n, hε_le n]
  have hγ_lim : Tendsto γ atTop (𝓝 (1 / 2 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 400 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 400 : ℝ)
    simpa [γ] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  have hγ_liminf : 0 < Filter.liminf γ atTop := by rw [hγ_lim.liminf_eq]; norm_num
  let pPrev := tsengEPPPrev A B U γ 0 0 0 x₀ p_init
  let ε : ℕ → ℝ := fun n ↦ (1 / 400 : ℝ) * (2⁻¹ : ℝ) ^ n
  let ψ : ℕ → ℂ := fun n ↦ toC (x n) - ((1 + Complex.I) / 2) * toC (pPrev n)
  let φ : ℕ → ℂ := fun n ↦ toC (x n) - ((1 - Complex.I) / 2) * toC (pPrev n)
  have hx_eq_p : ∀ n, toC (x n) =
      (1 + (γ n : ℂ) * Complex.I) * toC (p n) + (γ n : ℂ) * Complex.I * toC (pPrev n) := by
    intro n
    have hp_eq : toC (p n) =
        ((1 : ℂ) + (γ n : ℂ) * Complex.I)⁻¹ *
          (toC (x n) - (γ n : ℂ) * Complex.I * toC (pPrev n)) := by
      dsimp only [p]
      simp only [tsengEPP_apply, tsengEPY_apply, Pi.zero_apply, add_zero]
      change toC (resolvent (fun z ↦ (γ n • U n) '' A z) 1
          (x n - γ n • U n (B (pPrev n)))) = _
      have hres := resolvent_skewRot_eq (hγ_cond n).1 hA (x n - γ n • U n (B (pPrev n)))
      dsimp only [A, U, B, H] at hres ⊢
      rw [hres, ContinuousLinearMap.id_apply, toC_sub, toC_smul, toC_skewRot]
      ring
    have hne : (1 : ℂ) + (γ n : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    have hmul := congrArg ((1 + (γ n : ℂ) * Complex.I) * ·) hp_eq
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    linear_combination -hmul
  have hxnext_eq_p : ∀ n, toC (x (n + 1)) =
      (1 - (γ n : ℂ) * Complex.I) * toC (p n) + (γ n : ℂ) * Complex.I * toC (pPrev n) := by
    intro n
    change toC (tsengEPX A B U γ 0 0 0 x₀ p_init (n + 1)) = _
    rw [tsengEPX_succ_eq]
    simp only [Pi.zero_apply, add_zero]
    change toC (p n + γ n • (tsengSkewRot (pPrev n) - tsengSkewRot (p n))) = _
    dsimp only [H]
    rw [toC_add, toC_smul, toC_sub, toC_skewRot, toC_skewRot]
    ring
  have hψ_rec : ∀ n, ψ (n + 1) = -Complex.I * ψ n +
      (ε n : ℂ) * ((1 + Complex.I) * toC (p n) + (1 - Complex.I) * toC (pPrev n)) := by
    intro n
    have hp_sh : pPrev (n + 1) = p n := tsengEPPPrev_succ A B U γ 0 0 0 x₀ p_init n
    have hγ_sub : (γ n : ℂ) = 1 / 2 - (ε n : ℂ) := by dsimp only [γ, ε]; push_cast; ring
    dsimp only [ψ]; rw [hp_sh, hxnext_eq_p n, hx_eq_p n, hγ_sub]
    ring_nf; rw [Complex.I_sq]; ring
  have hφ_rec : ∀ n, φ (n + 1) = ((2 - Complex.I) / 5) * φ n +
      (ε n : ℂ) * Complex.I *
        (((7 - Complex.I) / 5) * toC (p n) + ((-3 - Complex.I) / 5) * toC (pPrev n)) := by
    intro n
    have hp_sh : pPrev (n + 1) = p n := tsengEPPPrev_succ A B U γ 0 0 0 x₀ p_init n
    have hγ_sub : (γ n : ℂ) = 1 / 2 - (ε n : ℂ) := by dsimp only [γ, ε]; push_cast; ring
    dsimp only [φ]; rw [hp_sh, hxnext_eq_p n, hx_eq_p n, hγ_sub]
    ring_nf; rw [Complex.I_sq]; ring
  have hpPrev_ident : ∀ n, toC (pPrev n) = Complex.I * (ψ n - φ n) := fun n ↦ by
    dsimp only [ψ, φ]; ring_nf; rw [Complex.I_sq]; ring
  have hx_ident : ∀ n, 2 * toC (x n) = (1 + Complex.I) * ψ n + (1 - Complex.I) * φ n :=
    fun n ↦ by dsimp only [ψ, φ]; ring_nf; rw [Complex.I_sq]; ring
  have hx₀C : toC x₀ = (1 - Complex.I) / 2 := by
    apply Complex.ext <;> simp [toC, x₀]
  have hp₀C : toC p_init = 1 := by
    apply Complex.ext <;> simp [toC, p_init]
  have hinv : ∀ n, (1 - 1 / 20 + (1 / 20) * (2⁻¹ : ℝ) ^ n ≤ ‖ψ n‖ ∧
      ‖ψ n‖ ≤ 1 + 1 / 20 - (1 / 20) * (2⁻¹ : ℝ) ^ n) ∧ ‖φ n‖ ≤ 1 / 4 := by
    intro n; induction n with
    | zero =>
      have hψ0 : ψ 0 = -Complex.I := by
        dsimp only [ψ, x, pPrev]; rw [tsengEPX_zero, tsengEPPPrev_zero, hx₀C, hp₀C]; ring
      have hφ0 : φ 0 = 0 := by
        dsimp only [φ, x, pPrev]; rw [tsengEPX_zero, tsengEPPPrev_zero, hx₀C, hp₀C]; ring
      rw [hψ0, hφ0, norm_neg, Complex.norm_I, norm_zero]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    | succ n ih =>
      obtain ⟨⟨hψ_lo, hψ_hi⟩, hφ_hi⟩ := ih
      have hpow_le : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hψ_ub : ‖ψ n‖ ≤ 3 / 2 :=
        hψ_hi.trans (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity])
      have hpPrev_bd : ‖toC (pPrev n)‖ ≤ 7 / 4 := by
        rw [hpPrev_ident, norm_mul, Complex.norm_I, one_mul]
        exact (norm_sub_le _ _).trans (by linarith)
      have hx_bd : ‖toC (x n)‖ ≤ 7 / 4 := by
        have h2 : 2 * ‖toC (x n)‖ ≤ 2 * (3 / 2 + 1 / 4) := by
          have := congrArg (‖·‖) (hx_ident n)
          rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
          calc 2 * ‖toC (x n)‖ = ‖(1 + Complex.I) * ψ n + (1 - Complex.I) * φ n‖ := this
            _ ≤ ‖(1 + Complex.I) * ψ n‖ + ‖(1 - Complex.I) * φ n‖ := norm_add_le _ _
            _ = ‖(1 : ℂ) + Complex.I‖ * ‖ψ n‖ + ‖(1 : ℂ) - Complex.I‖ * ‖φ n‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ 2 * ‖ψ n‖ + 2 * ‖φ n‖ := add_le_add
                (mul_le_mul_of_nonneg_right norm_one_add_I (norm_nonneg _))
                (mul_le_mul_of_nonneg_right norm_one_sub_I (norm_nonneg _))
            _ ≤ 2 * (3 / 2 + 1 / 4) := by linarith
        linarith
      have hp_bd : ‖toC (p n)‖ ≤ 3 := by
        have h1 : ‖(1 + (γ n : ℂ) * Complex.I) * toC (p n)‖ =
            ‖toC (x n) - (γ n : ℂ) * Complex.I * toC (pPrev n)‖ := by
          congr 1; linear_combination -hx_eq_p n
        rw [norm_mul] at h1
        have hle1 : ‖toC (p n)‖ ≤ ‖(1 : ℂ) + (γ n : ℂ) * Complex.I‖ * ‖toC (p n)‖ := by
          simpa using mul_le_mul_of_nonneg_right (norm_one_add_I_real_mul (γ n)) (norm_nonneg _)
        have hγ_le_half : ‖((γ n : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (hγ_cond n).1.le]
          exact ((hU_sup ▸ (hγ_cond n).2)).le.trans_eq (by norm_num)
        have hrhs : ‖toC (x n) - (γ n : ℂ) * Complex.I * toC (pPrev n)‖ ≤
            ‖toC (x n)‖ + (1 / 2) * ‖toC (pPrev n)‖ := by
          calc ‖toC (x n) - (γ n : ℂ) * Complex.I * toC (pPrev n)‖
              ≤ ‖toC (x n)‖ + ‖(γ n : ℂ) * Complex.I * toC (pPrev n)‖ := norm_sub_le _ _
            _ = ‖toC (x n)‖ + ‖(γ n : ℂ) * Complex.I‖ * ‖toC (pPrev n)‖ := by rw [norm_mul]
            _ ≤ ‖toC (x n)‖ + (1 / 2) * ‖toC (pPrev n)‖ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hγ_le_half (norm_nonneg _))
        linarith
      have hψ_err : ‖ψ (n + 1) - (-Complex.I * ψ n)‖ ≤ 10 * ε n := by
        rw [show ψ (n + 1) - (-Complex.I * ψ n) =
            (ε n : ℂ) * ((1 + Complex.I) * toC (p n) + (1 - Complex.I) * toC (pPrev n)) by
          linear_combination hψ_rec n]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hε_pos n).le]
        have hsum : ‖(1 + Complex.I) * toC (p n) + (1 - Complex.I) * toC (pPrev n)‖ ≤ 10 := by
          calc ‖(1 + Complex.I) * toC (p n) + (1 - Complex.I) * toC (pPrev n)‖
              ≤ ‖(1 + Complex.I) * toC (p n)‖ + ‖(1 - Complex.I) * toC (pPrev n)‖ :=
                norm_add_le _ _
            _ = ‖(1 : ℂ) + Complex.I‖ * ‖toC (p n)‖ +
                  ‖(1 : ℂ) - Complex.I‖ * ‖toC (pPrev n)‖ := by rw [norm_mul, norm_mul]
            _ ≤ 2 * 3 + 2 * (7 / 4) := add_le_add
                (mul_le_mul norm_one_add_I hp_bd (norm_nonneg _) (by norm_num))
                (mul_le_mul norm_one_sub_I hpPrev_bd (norm_nonneg _) (by norm_num))
            _ ≤ 10 := by norm_num
        exact (mul_le_mul_of_nonneg_left hsum (hε_pos n).le).trans_eq (by ring)
      have hφ_err : ‖φ (n + 1) - ((2 - Complex.I) / 5) * φ n‖ ≤ 8 * ε n := by
        rw [show φ (n + 1) - ((2 - Complex.I) / 5) * φ n = (ε n : ℂ) * Complex.I *
            (((7 - Complex.I) / 5) * toC (p n) + ((-3 - Complex.I) / 5) * toC (pPrev n)) by
          linear_combination hφ_rec n]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hε_pos n).le,
          Complex.norm_I, mul_one]
        have hsum : ‖((7 - Complex.I) / 5) * toC (p n) +
            ((-3 - Complex.I) / 5) * toC (pPrev n)‖ ≤ 8 := by
          calc ‖((7 - Complex.I) / 5) * toC (p n) + ((-3 - Complex.I) / 5) * toC (pPrev n)‖
              ≤ ‖((7 - Complex.I) / 5) * toC (p n)‖ +
                  ‖((-3 - Complex.I) / 5) * toC (pPrev n)‖ := norm_add_le _ _
            _ = ‖((7 : ℂ) - Complex.I) / 5‖ * ‖toC (p n)‖ +
                  ‖((-3 : ℂ) - Complex.I) / 5‖ * ‖toC (pPrev n)‖ := by rw [norm_mul, norm_mul]
            _ ≤ 2 * 3 + 1 * (7 / 4) := add_le_add
                (mul_le_mul norm_seven_sub_I_div_five hp_bd (norm_nonneg _) (by norm_num))
                (mul_le_mul norm_neg_three_sub_I_div_five hpPrev_bd (norm_nonneg _) (by norm_num))
            _ ≤ 8 := by norm_num
        exact (mul_le_mul_of_nonneg_left hsum (hε_pos n).le).trans_eq (by ring)
      have hpow_step :
          (10 : ℝ) * ε n = (1 / 20 : ℝ) * ((2⁻¹ : ℝ) ^ n - (2⁻¹ : ℝ) ^ (n + 1)) := by
        dsimp only [ε]; rw [pow_succ]; ring
      have hψ_rev : ‖ψ n‖ - 10 * ε n ≤ ‖ψ (n + 1)‖ := by
        have htri := norm_sub_norm_le (-Complex.I * ψ n) (ψ (n + 1))
        rw [norm_sub_rev (-Complex.I * ψ n) (ψ (n + 1)), norm_mul, norm_neg, Complex.norm_I,
          one_mul] at htri
        linarith
      have hψ_fwd : ‖ψ (n + 1)‖ ≤ ‖ψ n‖ + 10 * ε n := by
        have htri := norm_add_le (-Complex.I * ψ n) (ψ (n + 1) - (-Complex.I * ψ n))
        rw [add_sub_cancel, norm_mul, norm_neg, Complex.norm_I, one_mul] at htri
        linarith
      have hφ_fwd : ‖φ (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖φ n‖ + 8 * ε n := by
        have htri := norm_add_le (((2 - Complex.I) / 5) * φ n)
          (φ (n + 1) - ((2 - Complex.I) / 5) * φ n)
        rw [add_sub_cancel, norm_mul] at htri
        have hm := mul_le_mul_of_nonneg_right norm_two_sub_I_div_five (norm_nonneg (φ n))
        linarith
      have hε_hi : ε n ≤ 1 / 400 := hε_le n
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hψ_low : ∀ n, (19 / 20 : ℝ) ≤ ‖ψ n‖ := fun n ↦ by
    have := (hinv n).1.1; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]
  have hφ_low : ∀ n, ‖φ n‖ ≤ 1 / 4 := fun n ↦ (hinv n).2
  have hx_lb : ∀ n, (1 / 4 : ℝ) ≤ ‖x n‖ := fun n ↦ by
    rw [← norm_toC (x n)]
    have htri : ‖(1 + Complex.I) * ψ n‖ ≤ 2 * ‖toC (x n)‖ + ‖(1 - Complex.I) * φ n‖ := by
      have h1 : (1 + Complex.I) * ψ n = 2 * toC (x n) - (1 - Complex.I) * φ n := by
        linear_combination -(hx_ident n)
      rw [h1]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num])
    rw [norm_mul, norm_mul, norm_one_add_I_sq] at htri
    have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsub1 : (133 / 100 : ℝ) ≤ Real.sqrt 2 * ‖ψ n‖ := by nlinarith [hsqrt, hψ_low n]
    have hsub2 : ‖(1 : ℂ) - Complex.I‖ * ‖φ n‖ ≤ 1 / 2 := by
      have := mul_le_mul norm_one_sub_I (hφ_low n) (norm_nonneg _) (by norm_num)
      linarith
    linarith
  have hp_lb : ∀ n, (7 / 10 : ℝ) ≤ ‖p n‖ := fun n ↦ by
    rw [← norm_toC (p n)]
    change (7 / 10 : ℝ) ≤ ‖toC (tsengEPP A B U γ 0 0 0 x₀ p_init n)‖
    rw [← tsengEPPPrev_succ A B U γ 0 0 0 x₀ p_init n]
    change (7 / 10 : ℝ) ≤ ‖toC (pPrev (n + 1))‖
    have htri : ‖ψ (n + 1)‖ ≤ ‖toC (pPrev (n + 1))‖ + ‖φ (n + 1)‖ := by
      have h1 : ψ (n + 1) = -Complex.I * toC (pPrev (n + 1)) + φ (n + 1) := by
        rw [hpPrev_ident (n + 1)]; ring_nf; rw [Complex.I_sq]; ring
      calc ‖ψ (n + 1)‖
          ≤ ‖-Complex.I * toC (pPrev (n + 1))‖ + ‖φ (n + 1)‖ := h1 ▸ norm_add_le _ _
        _ = ‖toC (pPrev (n + 1))‖ + ‖φ (n + 1)‖ := by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith [hψ_low (n + 1), hφ_low (n + 1)]
  have hxp_lb : ∀ n, (1 / 8 : ℝ) ≤ ‖x n - p n‖ := fun n ↦ by
    rw [← norm_toC (x n - p n)]
    dsimp only [H]
    rw [toC_sub]
    have hid1 : (1 + (γ n : ℂ) * Complex.I) * (toC (x n) - toC (p n)) =
        (γ n : ℂ) * Complex.I * (toC (x n) + toC (pPrev n)) := by
      linear_combination hx_eq_p n
    have hid2 : 2 * (toC (x n) + toC (pPrev n)) =
        (1 + 3 * Complex.I) * ψ n + (1 - 3 * Complex.I) * φ n := by
      linear_combination hx_ident n + 2 * hpPrev_ident n
    have hsum_lb : (37 / 40 : ℝ) ≤ ‖toC (x n) + toC (pPrev n)‖ := by
      have htri : ‖(1 + 3 * Complex.I) * ψ n‖ ≤
          2 * ‖toC (x n) + toC (pPrev n)‖ + ‖(1 - 3 * Complex.I) * φ n‖ := by
        have h1 : (1 + 3 * Complex.I) * ψ n =
            2 * (toC (x n) + toC (pPrev n)) - (1 - 3 * Complex.I) * φ n := by
          linear_combination -hid2
        rw [h1]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num])
      rw [norm_mul, norm_mul] at htri
      have h1 : 3 * (19 / 20 : ℝ) ≤ ‖(1 : ℂ) + 3 * Complex.I‖ * ‖ψ n‖ := by
        nlinarith [one_lt_norm_one_add_three_I, hψ_low n]
      have h2 : ‖(1 : ℂ) - 3 * Complex.I‖ * ‖φ n‖ ≤ 1 := by
        calc ‖(1 : ℂ) - 3 * Complex.I‖ * ‖φ n‖
            ≤ 4 * (1 / 4) :=
              mul_le_mul norm_one_sub_three_I_lt_four.le (hφ_low n) (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      linarith
    have hlhs_ub : ‖1 + (γ n : ℂ) * Complex.I‖ * ‖toC (x n) - toC (p n)‖ ≤
        (3 / 2 : ℝ) * ‖toC (x n) - toC (p n)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hγ_le_half : γ n ≤ 1 / 2 := (hU_sup ▸ (hγ_cond n).2).le.trans_eq (by norm_num)
      calc ‖(1 : ℂ) + (γ n : ℂ) * Complex.I‖
          ≤ ‖(1 : ℂ)‖ + ‖(γ n : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + γ n := by
            rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_of_nonneg (hγ_cond n).1.le]
        _ ≤ 3 / 2 := by linarith
    have hrhs_lb : (1 / 4 : ℝ) * (37 / 40) ≤
        ‖(γ n : ℂ) * Complex.I * (toC (x n) + toC (pPrev n))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (hγ_cond n).1.le]
      have hγ_low : (1 / 4 : ℝ) ≤ γ n := by dsimp only [γ]; linarith [hε_le n]
      exact mul_le_mul hγ_low hsum_lb (by norm_num) (by linarith)
    have hnm := congrArg (‖·‖) hid1
    rw [norm_mul] at hnm
    linarith
  refine ⟨hA, hB_mono, hB_lip, hzer_eq, hU_cone, hU_bdd, hU_sup, hU_step, hγ_cond, hγ_liminf,
    ?_, ?_, ?_⟩
  · intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hev := (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 8) ^ 2))).and
      (Eventually.of_forall hxp_lb)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    nlinarith [norm_nonneg (x n - p n)]
  · rintro ⟨x_bar, hx_bar, hx_w⟩
    rw [hzer_eq, mem_singleton_iff] at hx_bar; subst hx_bar
    have hx_nrm := (tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w).norm
    rw [norm_zero] at hx_nrm
    have hev := (hx_nrm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (Eventually.of_forall hx_lb)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    linarith
  · rintro ⟨x_bar, hx_bar, hp_w⟩
    rw [hzer_eq, mem_singleton_iff] at hx_bar; subst hx_bar
    have hp_nrm := (tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp_w).norm
    rw [norm_zero] at hp_nrm
    have hev := (hp_nrm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 7 / 10))).and
      (Eventually.of_forall hp_lb)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    linarith

end Remark11Counterexample

end Papers.arxiv_2207_11107
