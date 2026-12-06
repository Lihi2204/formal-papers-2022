module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Papers.arxiv_2205_04576.Defs
public import Papers.arxiv_2205_04576.ZetaZeroPhase

import Papers.arxiv_2205_04576.ExplicitFormula
import Papers.arxiv_2205_04576.IntegralBounds
import Papers.arxiv_2205_04576.StationaryPhase

/-!
# Twisting the von Mangoldt Function by Additive Characters (Section 4)

Assuming the Riemann Hypothesis, this module proves the asymptotic identity expressing the
additively twisted smooth von Mangoldt sum
$\sum_{n \ge 1} \Lambda(n) \mathbf{e}(-n \xi) B(n / X)$ as minus the weighted sum over nontrivial
zeros $\rho = \frac{1}{2} + i \gamma$ of $\zeta(s)$:
$$-\sum_{\rho = \frac{1}{2} + i \gamma} \xi^{-1/2 - i\gamma} \mathcal{Z}(\rho)
  B\!\left(\frac{\gamma}{2\pi \xi X}\right) + O_{\xi, B}(X^{9/10}).$$

The proof combines the smooth explicit formula (`smooth_explicit_formula_twist`), the background
integral bound (`exists_norm_integral_one_sub_inv_cube_sub_le`), the off-stationary and
strengthened $O_{\xi, B}(X^{-1/8})$ stationary-phase bounds
(`exists_norm_oscIntegral_le_of_notMem_Icc`,
`exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth`), the zero-counting bound
(`exists_card_zetaZeroIdx_im_mem_Icc_le`), and the asymptotic phase approximation
(`exists_norm_fourierChar_main_sub_zetaZeroPhase_le`).

## Main declarations

- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_twist_add_zetaZero_sum_le`:
  under `RiemannHypothesis`, for every $\xi > 0$ and $B \in C_c^\infty(\mathbb{R}^+)$,
  $\sum_{n \ge 1} \Lambda(n) \mathbf{e}(-n \xi) B(n / X)
   + \sum_{\rho} \xi^{-1/2 - i\gamma} \mathcal{Z}(\rho) B(\gamma / (2\pi \xi X))
   = O_{\xi, B}(X^{9/10})$ for all $X > X_B$.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 4 (`\label{sec:vonMangoldt-twist}`, `\label{thm:vonMangoldt-twist}`, lines 636–739):
  `exists_norm_vonMangoldt_twist_add_zetaZero_sum_le`.

## Formalization notes

- In the proof of `\label{thm:vonMangoldt-twist}` (lines 701–704), summing the $O(X^{-1/10})$ error
  from `\label{lem:the-child}` over the $\asymp_{\xi, B} X \log X$ zeros with
  $\gamma_\star \in [a_\star, b_\star]$ yields $O(X^{9/10} \log X)$ rather than $O(X^{9/10})$.
  Using the strengthened $O_{\xi, B}(X^{-1/8})$ stationary-phase bound
  `exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth` gives $O_{\xi, B}(X^{7/8} \log X)
  \le O_{\xi, B}(X^{9/10})$, so the theorem statement holds verbatim.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped Distributions ContDiff

private lemma zetaZeroVal_re_eq_half_of_RH (hRH : RiemannHypothesis) (i : Complex.ZetaZeroIdx) :
    (Complex.zetaZeroVal i).re = 1 / 2 := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hne1 : Complex.zetaZeroVal i ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [hstrip.2.1]
  have hζ : riemannZeta (Complex.zetaZeroVal i) = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp
      (Complex.zetaEntireCompletion_zetaZeroVal i)
  have hnot_triv : ¬∃ n : ℕ, Complex.zetaZeroVal i = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [mul_re, neg_re, re_ofNat, add_re, natCast_re, one_re, neg_im, im_ofNat, neg_zero,
      add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hstrip.1]
  exact hRH (Complex.zetaZeroVal i) hζ hnot_triv hne1

private lemma mellin_testFunctionTwist_eq_oscIntegral
    (hRH : RiemannHypothesis) (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {X : ℝ} (hX : 0 < X) (i : Complex.ZetaZeroIdx) :
    mellin (testFunctionTwist ξ B hX : ℝ → ℂ) (Complex.zetaZeroVal i) =
      oscIntegral ξ B X (Complex.zetaZeroVal i).im := by
  have hre : (Complex.zetaZeroVal i).re = 1 / 2 := zetaZeroVal_re_eq_half_of_RH hRH i
  have hexp : Complex.zetaZeroVal i - 1 =
      (-1 / 2 : ℂ) + ((Complex.zetaZeroVal i).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]; norm_num
    · simp
  rw [mellin, oscIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [smul_eq_mul, testFunctionTwist_apply, hexp, mul_comm]

private lemma exists_card_zetaZeroIdx_in_window_le
    {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 10 ≤ X →
      ((Complex.finite_zetaZeroIdx_im_mem_Icc
          (2 * Real.pi * ξ * aStar a * X) (2 * Real.pi * ξ * bStar b * X)).toFinset.card : ℝ) ≤
        C * X ^ (41 / 40 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_card_zetaZeroIdx_im_mem_Icc_le
  have haStar_pos : 0 < aStar a := aStar_pos ha
  have hbStar_pos : 0 < bStar b := hb.trans (lt_bStar hb)
  let K : ℝ := max 2 (2 * Real.pi * ξ * bStar b)
  have hK_pos : 0 < K := lt_max_of_lt_left (by norm_num)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  refine ⟨40 * C₀ * K ^ (41 / 40 : ℝ), by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hKX_ge2 : 2 ≤ K * X := by nlinarith
  have hT_le : 2 * Real.pi * ξ * bStar b * X ≤ K * X :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hX_pos.le
  have hsub :
      (Complex.finite_zetaZeroIdx_im_mem_Icc
          (2 * Real.pi * ξ * aStar a * X) (2 * Real.pi * ξ * bStar b * X)).toFinset ⊆
        (Complex.finite_zetaZeroIdx_im_mem_Icc 0 (K * X)).toFinset := by
    intro i hi
    rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi ⊢
    have hlow : 0 ≤ 2 * Real.pi * ξ * aStar a * X := by positivity
    exact ⟨hlow.trans hi.1, hi.2.trans hT_le⟩
  have hcard1 :
      ((Complex.finite_zetaZeroIdx_im_mem_Icc
          (2 * Real.pi * ξ * aStar a * X) (2 * Real.pi * ξ * bStar b * X)).toFinset.card : ℝ) ≤
        ((Complex.finite_zetaZeroIdx_im_mem_Icc 0 (K * X)).toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlog_le : Real.log (K * X) ≤ 40 * (K * X) ^ (1 / 40 : ℝ) := by
    have h1 : Real.log ((K * X) ^ (1 / 40 : ℝ)) ≤ (K * X) ^ (1 / 40 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < K * X)
        (1 / 40 : ℝ))]
    rw [Real.log_rpow (by positivity)] at h1
    linarith
  have hpow_mul : (K * X) * (K * X) ^ (1 / 40 : ℝ) = K ^ (41 / 40 : ℝ) * X ^ (41 / 40 : ℝ) := by
    have h1 : (K * X) * (K * X) ^ (1 / 40 : ℝ) = (K * X) ^ (41 / 40 : ℝ) := by
      rw [show (41 / 40 : ℝ) = 1 + 1 / 40 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]
    rw [h1, Real.mul_rpow hK_pos.le hX_pos.le]
  calc ((Complex.finite_zetaZeroIdx_im_mem_Icc
          (2 * Real.pi * ξ * aStar a * X) (2 * Real.pi * ξ * bStar b * X)).toFinset.card : ℝ)
      ≤ ((Complex.finite_zetaZeroIdx_im_mem_Icc 0 (K * X)).toFinset.card : ℝ) := hcard1
    _ ≤ C₀ * (K * X) * Real.log (K * X) := hC₀ (K * X) hKX_ge2
    _ ≤ C₀ * (K * X) * (40 * (K * X) ^ (1 / 40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 40 * C₀ * ((K * X) * (K * X) ^ (1 / 40 : ℝ)) := by ring
    _ = 40 * C₀ * K ^ (41 / 40 : ℝ) * X ^ (41 / 40 : ℝ) := by rw [hpow_mul]; ring

private lemma norm_cpow_neg_half_sub_im_I {ξ : ℝ} (hξ : 0 < ξ) (γ : ℝ) :
    ‖(ξ : ℂ) ^ ((-1 / 2 : ℂ) - (γ : ℂ) * Complex.I)‖ = ξ ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ]
  congr 1
  simp

/-- Assuming the Riemann Hypothesis, for every $\xi > 0$ and every smooth compactly supported test
function $B \in C_c^\infty(\mathbb{R}^+)$, there exists a constant $C > 0$ (depending only on
$\xi$ and $B$) such that for all $X > X_B$,
$$\left\|\sum_{n \ge 1} \Lambda(n)\,\mathbf{e}(-n \xi)\,B\!\left(\frac{n}{X}\right)
  + \sum_{\rho} \xi^{-1/2 - i \mathrm{Im}\,\rho}\,\mathcal{Z}(\rho)\,
      B\!\left(\frac{\mathrm{Im}\,\rho}{2\pi \xi X}\right)\right\|
  \le C X^{9 / 10}.$$ -/
theorem exists_norm_vonMangoldt_twist_add_zetaZero_sum_le
    (hRH : RiemannHypothesis) {ξ : ℝ} (hξ : 0 < ξ)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ξ) : ℂ) * B ((n : ℝ) / X)) +
          ∑' i : Complex.ZetaZeroIdx,
            (ξ : ℂ) ^ ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
              zetaZeroPhase (Complex.zetaZeroVal i) *
              B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ξ * X))‖ ≤
        C * X ^ (9 / 10 : ℝ) := by
  classical
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_Icc_tsupport_subset B
  have hb : 0 < b := ha.trans hab
  have haStar_pos : 0 < aStar a := aStar_pos ha
  obtain ⟨C_bg, hC_bg_pos, hC_bg⟩ := exists_norm_integral_one_sub_inv_cube_sub_le ξ hξ B
  obtain ⟨C_out, hC_out_pos, hC_out⟩ :=
    exists_norm_oscIntegral_le_of_notMem_Icc hξ ha hab B hsupp
  obtain ⟨C_in, hC_in_pos, hC_in⟩ :=
    exists_norm_oscIntegral_sub_main_le_rpow_neg_one_eighth hξ ha hab B hsupp
  obtain ⟨C_cnt, hC_cnt_pos, hC_cnt⟩ := exists_card_zetaZeroIdx_in_window_le hξ ha hb
  obtain ⟨C_ph, hC_ph_pos, hC_ph⟩ := exists_norm_fourierChar_main_sub_zetaZeroPhase_le
  obtain ⟨MB, hMB⟩ := B.continuous.bounded_above_of_compact_support B.hasCompactSupport
  let M : ℝ := max 0 MB
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM : ∀ u : ℝ, ‖B u‖ ≤ M := fun u ↦ (hMB u).trans (le_max_right _ _)
  have hsum2 : Summable (fun i : Complex.ZetaZeroIdx ↦ |(Complex.zetaZeroVal i).im| ^ (-2 : ℝ)) :=
    summable_abs_zetaZeroVal_im_rpow (by norm_num)
  have hsum4 : Summable (fun i : Complex.ZetaZeroIdx ↦ |(Complex.zetaZeroVal i).im| ^ (-4 : ℝ)) :=
    summable_abs_zetaZeroVal_im_rpow (by norm_num)
  let S_tail : ℝ := (∑' i : Complex.ZetaZeroIdx, |(Complex.zetaZeroVal i).im| ^ (-2 : ℝ)) +
      ∑' i : Complex.ZetaZeroIdx, |(Complex.zetaZeroVal i).im| ^ (-4 : ℝ)
  have hS_tail_nn : 0 ≤ S_tail :=
    add_nonneg (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)
  let C_ph_tot : ℝ :=
    C_cnt * (ξ ^ (-1 / 2 : ℝ) * C_ph * (2 * Real.pi * ξ * aStar a)⁻¹ * M)
  have hC_ph_tot_nn : 0 ≤ C_ph_tot := by positivity
  let C_tot : ℝ := C_bg + C_out * S_tail + C_cnt * C_in + C_ph_tot
  refine ⟨C_tot, by positivity, fun X hX ↦ ?_⟩
  have hX_ge10 : 10 ≤ X := (ten_le_cutoffX B).trans hX.le
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  have hX_ge1 : 1 ≤ X := by linarith
  have hden_pos : 0 < 2 * Real.pi * ξ * X := by positivity
  -- Step 1: Smooth explicit formula
  have hexpl := smooth_explicit_formula_twist ξ B hX
  let φ := testFunctionTwist ξ B hX_pos
  have hsum_mellin : Summable (fun i : Complex.ZetaZeroIdx ↦
      mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) :=
    summable_mellin_zetaZeroVal φ
  let W : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_im_mem_Icc
      (2 * Real.pi * ξ * aStar a * X) (2 * Real.pi * ξ * bStar b * X)).toFinset
  have hmem_W_iff : ∀ i : Complex.ZetaZeroIdx,
      i ∈ W ↔ gammaStar ξ X (Complex.zetaZeroVal i).im ∈ Set.Icc (aStar a) (bStar b) := by
    intro i
    simp only [W, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc, gammaStar_def]
    rw [le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let termZ : Complex.ZetaZeroIdx → ℂ := fun i ↦
    (ξ : ℂ) ^ ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
      zetaZeroPhase (Complex.zetaZeroVal i) *
      B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ξ * X))
  let termM : Complex.ZetaZeroIdx → ℂ := fun i ↦
    (ξ : ℂ) ^ ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
      (Real.fourierChar (riemannVonMangoldtMain (Complex.zetaZeroVal i).im) : ℂ) *
      B (gammaStar ξ X (Complex.zetaZeroVal i).im)
  -- `termZ` vanishes outside `W` because `aStar a < a < b < bStar b`
  have htermZ_tsum : (∑' i : Complex.ZetaZeroIdx, termZ i) = ∑ i ∈ W, termZ i := by
    refine tsum_eq_sum fun i hi ↦ ?_
    have hnot_star : gammaStar ξ X (Complex.zetaZeroVal i).im ∉ Set.Icc (aStar a) (bStar b) :=
      fun hm ↦ hi ((hmem_W_iff i).mpr hm)
    have hnot_supp : (Complex.zetaZeroVal i).im / (2 * Real.pi * ξ * X) ∉ tsupport (B : ℝ → ℂ) := by
      intro hmem
      have hab_mem := hsupp hmem
      apply hnot_star
      rw [gammaStar_def]
      exact ⟨(aStar_lt ha).le.trans hab_mem.1, hab_mem.2.trans (lt_bStar hb).le⟩
    dsimp only [termZ]
    rw [image_eq_zero_of_notMem_tsupport hnot_supp, mul_zero]
  -- Split `∑' i, mellin φ (zetaZeroVal i)` into `W` and its complement
  have hsplit_mellin :
      (∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) =
        (∑ i ∈ W, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) +
          ∑' i : Complex.ZetaZeroIdx,
            if i ∈ W then (0 : ℂ) else mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) := by
    have hsum_in : Summable (fun i : Complex.ZetaZeroIdx ↦
        if i ∈ W then mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) else 0) :=
      summable_of_ne_finset_zero (s := W) fun i hi ↦ ite_eq_right hi
    have hsum_out : Summable (fun i : Complex.ZetaZeroIdx ↦
        if i ∈ W then (0 : ℂ) else mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) := by
      have heq : (fun i : Complex.ZetaZeroIdx ↦
            if i ∈ W then (0 : ℂ) else mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) =
          fun i ↦ mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) -
            if i ∈ W then mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) else 0 := by
        ext i; by_cases hi : i ∈ W <;> simp [hi]
      rw [heq]
      exact hsum_mellin.sub hsum_in
    have hadd := hsum_in.tsum_add hsum_out
    have hfun : (fun i : Complex.ZetaZeroIdx ↦
          (if i ∈ W then mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) else 0) +
            (if i ∈ W then (0 : ℂ) else mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i))) =
        fun i ↦ mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) := by
      ext i; by_cases hi : i ∈ W <;> simp [hi]
    rw [hfun] at hadd
    rw [hadd]
    congr 1
    rw [tsum_eq_sum (s := W) fun i hi ↦ ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
  -- Algebraic identity for the target difference
  let I_bg : ℂ := ∫ u in Set.Ioi (0 : ℝ),
    (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * (Real.fourierChar (-u * ξ) : ℂ) * B (u / X)
  let T_out : ℂ := ∑' i : Complex.ZetaZeroIdx,
    if i ∈ W then (0 : ℂ) else mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)
  let T_sp : ℂ := ∑ i ∈ W, (termM i - mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i))
  let T_ph : ℂ := ∑ i ∈ W, (termZ i - termM i)
  have hdecomp :
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ξ) : ℂ) * B ((n : ℝ) / X)) +
          (∑' i : Complex.ZetaZeroIdx, termZ i) =
        I_bg - T_out + T_sp + T_ph := by
    rw [hexpl, htermZ_tsum, hsplit_mellin]
    dsimp only [I_bg, T_out, T_sp, T_ph]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  -- Bound 1: background integral `I_bg`
  have hbg_le : ‖I_bg‖ ≤ C_bg * X ^ (9 / 10 : ℝ) := by
    have h1 := hC_bg X hX
    have hpow : X⁻¹ ≤ X ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_neg_one X]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hC_bg_pos.le)
  -- Bound 2: off-stationary zeros `T_out`
  have hout_le : ‖T_out‖ ≤ C_out * S_tail * X ^ (9 / 10 : ℝ) := by
    let f_out : Complex.ZetaZeroIdx → ℂ :=
      fun i ↦ if i ∈ W then (0 : ℂ) else mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)
    have hdom_sum : Summable (fun i : Complex.ZetaZeroIdx ↦
        C_out * X ^ (1 / 2 : ℝ) *
          (|(Complex.zetaZeroVal i).im| ^ (-2 : ℝ) + |(Complex.zetaZeroVal i).im| ^ (-4 : ℝ))) :=
      (hsum2.add hsum4).mul_left (C_out * X ^ (1 / 2 : ℝ))
    have hpt : ∀ i : Complex.ZetaZeroIdx,
        ‖f_out i‖ ≤
          C_out * X ^ (1 / 2 : ℝ) *
            (|(Complex.zetaZeroVal i).im| ^ (-2 : ℝ) +
              |(Complex.zetaZeroVal i).im| ^ (-4 : ℝ)) := by
      intro i
      dsimp only [f_out]
      by_cases hi : i ∈ W
      · rw [ite_eq_left hi, norm_zero]
        positivity
      · rw [ite_eq_right hi, mellin_testFunctionTwist_eq_oscIntegral hRH ξ B hX_pos i]
        have hγ_ne : (Complex.zetaZeroVal i).im ≠ 0 :=
          (Complex.zetaZeroVal_mem_criticalStrip i).2.2
        have hnot_star : gammaStar ξ X (Complex.zetaZeroVal i).im ∉ Set.Icc (aStar a) (bStar b) :=
          fun hm ↦ hi ((hmem_W_iff i).mpr hm)
        have hbd := hC_out X hX (Complex.zetaZeroVal i).im hγ_ne hnot_star
        have hX_neg2 : X ^ (-2 : ℝ) ≤ 1 := by
          rw [← Real.rpow_zero X]
          exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        have hmax_le :
            max (X ^ (-2 : ℝ) * |(Complex.zetaZeroVal i).im| ^ (-2 : ℝ))
              (|(Complex.zetaZeroVal i).im| ^ (-4 : ℝ)) ≤
              |(Complex.zetaZeroVal i).im| ^ (-2 : ℝ) +
                |(Complex.zetaZeroVal i).im| ^ (-4 : ℝ) := by
          refine max_le ?_ (le_add_of_nonneg_left (by positivity))
          have h1 : X ^ (-2 : ℝ) * |(Complex.zetaZeroVal i).im| ^ (-2 : ℝ) ≤
              1 * |(Complex.zetaZeroVal i).im| ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right hX_neg2 (by positivity)
          linarith [Real.rpow_nonneg (abs_nonneg (Complex.zetaZeroVal i).im) (-4 : ℝ)]
        exact hbd.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    have hsum_out_norm : Summable (fun i : Complex.ZetaZeroIdx ↦ ‖f_out i‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom_sum
    have hnorm_sum : ‖∑' i : Complex.ZetaZeroIdx, f_out i‖ ≤
        ∑' i : Complex.ZetaZeroIdx, ‖f_out i‖ :=
      norm_tsum_le_tsum_norm hsum_out_norm
    have htsum_le := Summable.tsum_le_tsum hpt hsum_out_norm hdom_sum
    have htsum_eq :
        (∑' i : Complex.ZetaZeroIdx,
            C_out * X ^ (1 / 2 : ℝ) *
              (|(Complex.zetaZeroVal i).im| ^ (-2 : ℝ) +
                |(Complex.zetaZeroVal i).im| ^ (-4 : ℝ))) =
          C_out * S_tail * X ^ (1 / 2 : ℝ) := by
      rw [tsum_mul_left, hsum2.tsum_add hsum4]
      dsimp only [S_tail]
      ring
    have hpow : X ^ (1 / 2 : ℝ) ≤ X ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    calc ‖T_out‖
        ≤ ∑' i : Complex.ZetaZeroIdx, ‖f_out i‖ := hnorm_sum
      _ ≤ C_out * S_tail * X ^ (1 / 2 : ℝ) := htsum_le.trans_eq htsum_eq
      _ ≤ C_out * S_tail * X ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_out_pos.le hS_tail_nn)
  -- Bound 3: stationary-phase error `T_sp`
  have hsp_le : ‖T_sp‖ ≤ C_cnt * C_in * X ^ (9 / 10 : ℝ) := by
    have hterm : ∀ i ∈ W,
        ‖termM i - mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖ ≤ C_in * X ^ (-1 / 8 : ℝ) := by
      intro i hi
      rw [norm_sub_rev, mellin_testFunctionTwist_eq_oscIntegral hRH ξ B hX_pos i]
      have hγ_ne : (Complex.zetaZeroVal i).im ≠ 0 := (Complex.zetaZeroVal_mem_criticalStrip i).2.2
      have hstar := (hmem_W_iff i).mp hi
      have hbd := hC_in X hX (Complex.zetaZeroVal i).im hγ_ne hstar
      simpa only [termM, riemannVonMangoldtMain_eq] using hbd
    have hcard := hC_cnt X hX_ge10
    have hexp : X ^ (41 / 40 : ℝ) * X ^ (-1 / 8 : ℝ) = X ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    calc ‖T_sp‖
        ≤ ∑ i ∈ W, ‖termM i - mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ W, C_in * X ^ (-1 / 8 : ℝ) := Finset.sum_le_sum hterm
      _ = (W.card : ℝ) * (C_in * X ^ (-1 / 8 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_cnt * X ^ (41 / 40 : ℝ)) * (C_in * X ^ (-1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_cnt * C_in * (X ^ (41 / 40 : ℝ) * X ^ (-1 / 8 : ℝ)) := by ring
      _ = C_cnt * C_in * X ^ (9 / 10 : ℝ) := by rw [hexp]
  -- Bound 4: phase approximation `T_ph`
  have hph_le : ‖T_ph‖ ≤ C_ph_tot * X ^ (9 / 10 : ℝ) := by
    have hterm : ∀ i ∈ W,
        ‖termZ i - termM i‖ ≤
          (ξ ^ (-1 / 2 : ℝ) * C_ph * (2 * Real.pi * ξ * aStar a)⁻¹ * M) * X⁻¹ := by
      intro i hi
      have hmem : (Complex.zetaZeroVal i).im ∈
          Set.Icc (2 * Real.pi * ξ * aStar a * X) (2 * Real.pi * ξ * bStar b * X) := by
        simpa only [W, Finite.mem_toFinset, Set.mem_ofPred_eq] using hi
      have hγ_pos : 0 < (Complex.zetaZeroVal i).im :=
        lt_of_lt_of_le (by positivity) hmem.1
      have hinv_le : ((Complex.zetaZeroVal i).im)⁻¹ ≤
          (2 * Real.pi * ξ * aStar a)⁻¹ * X⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (by positivity) hmem.1
      have hfact : termZ i - termM i =
          (ξ : ℂ) ^ ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
            (zetaZeroPhase (Complex.zetaZeroVal i) -
              (Real.fourierChar (riemannVonMangoldtMain (Complex.zetaZeroVal i).im) : ℂ)) *
            B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ξ * X)) := by
        dsimp only [termZ, termM]
        rw [gammaStar_def]
        ring
      rw [hfact, norm_mul, norm_mul, norm_cpow_neg_half_sub_im_I hξ, norm_sub_rev]
      have hph_i := hC_ph (Complex.zetaZeroVal i) hγ_pos
      calc ξ ^ (-1 / 2 : ℝ) *
              ‖(Real.fourierChar (riemannVonMangoldtMain (Complex.zetaZeroVal i).im) : ℂ) -
                zetaZeroPhase (Complex.zetaZeroVal i)‖ *
              ‖B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ξ * X))‖
          ≤ ξ ^ (-1 / 2 : ℝ) * (C_ph * ((Complex.zetaZeroVal i).im)⁻¹) * M := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hph_i (by positivity))
              (hM _) (norm_nonneg _) (by positivity)
        _ ≤ ξ ^ (-1 / 2 : ℝ) * (C_ph * ((2 * Real.pi * ξ * aStar a)⁻¹ * X⁻¹)) * M := by
            gcongr
        _ = (ξ ^ (-1 / 2 : ℝ) * C_ph * (2 * Real.pi * ξ * aStar a)⁻¹ * M) * X⁻¹ := by ring
    have hcard := hC_cnt X hX_ge10
    have hexp : X ^ (41 / 40 : ℝ) * X⁻¹ ≤ X ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_neg_one X, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    calc ‖T_ph‖
        ≤ ∑ i ∈ W, ‖termZ i - termM i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ W, (ξ ^ (-1 / 2 : ℝ) * C_ph * (2 * Real.pi * ξ * aStar a)⁻¹ * M) * X⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (W.card : ℝ) *
            ((ξ ^ (-1 / 2 : ℝ) * C_ph * (2 * Real.pi * ξ * aStar a)⁻¹ * M) * X⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_cnt * X ^ (41 / 40 : ℝ)) *
            ((ξ ^ (-1 / 2 : ℝ) * C_ph * (2 * Real.pi * ξ * aStar a)⁻¹ * M) * X⁻¹) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_ph_tot * (X ^ (41 / 40 : ℝ) * X⁻¹) := by dsimp only [C_ph_tot]; ring
      _ ≤ C_ph_tot * X ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left hexp hC_ph_tot_nn
  -- Combine all four bounds
  change ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ξ) : ℂ) * B ((n : ℝ) / X)) +
          ∑' i : Complex.ZetaZeroIdx, termZ i‖ ≤ C_tot * X ^ (9 / 10 : ℝ)
  rw [hdecomp]
  have htri1 := norm_add_le (I_bg - T_out + T_sp) T_ph
  have htri2 := norm_add_le (I_bg - T_out) T_sp
  have htri3 := norm_sub_le I_bg T_out
  dsimp only [C_tot]
  linarith

end Papers.arxiv_2205_04576
