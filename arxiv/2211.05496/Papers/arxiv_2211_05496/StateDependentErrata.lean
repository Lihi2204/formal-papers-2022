module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05496.SamplingMoments
public import Papers.arxiv_2211_05496.StateIndependent

/-!
# Literal State-Dependent Error-Bound Formulas and Counterexamples

This module records the literal published right-hand-side expressions for the state-dependent
stochastic parareal (SParareal) maximal mean-square error bounds of Pentland, Tamborrino, and
Sullivan (arXiv:2211.05496, Section 4.2) and proves four end-to-end compiling counterexamples
satisfying every original hypothesis while strictly violating those literal bounds:

1. **Literal published bounds**: `Papers.arxiv_2211_05496.paperLiteralSR24Bound` (rules 2 and 4)
   and `Papers.arxiv_2211_05496.paperLiteralSR13Bound` (rules 1 and 3), expressed via
   `spararealConstA` and `spararealConstB`.
2. **Multidimensional sup-norm moment counterexamples ($d \ge 2$, affine propagators)**:
   `Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_multidim` ($d = 2$, rule 4) and
   `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_multidim` ($d \ge 2$, rule 1).
3. **Scalar Peter–Paul factor counterexamples ($d = 1$)**:
   `Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_scalar_nonlinear` ($d = 1$, rule 4,
   nonlinear $F$) and `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_scalar` ($d = 1$,
   rule 3, affine $G$ and $F$).

## Main declarations

- `Papers.arxiv_2211_05496.paperLiteralSR24Bound`,
  `Papers.arxiv_2211_05496.paperLiteralSR24Bound_def`: literal published upper-bound expression
  for state-dependent sampling rules 2 and 4.
- `Papers.arxiv_2211_05496.paperLiteralSR13Bound`,
  `Papers.arxiv_2211_05496.paperLiteralSR13Bound_def`: literal published upper-bound expression
  for state-dependent sampling rules 1 and 3.
- `Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_multidim`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_multidim`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_scalar_nonlinear`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_scalar`: end-to-end compiling
  counterexamples.

## Source correspondence

- Corollary 4.13 (`4_Convergence.tex:207–250`):
  `Papers.arxiv_2211_05496.paperLiteralSR24Bound`,
  `Papers.arxiv_2211_05496.paperLiteralSR24Bound_def`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_multidim`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_scalar_nonlinear`.
- Corollary 4.14 (`4_Convergence.tex:252–302`):
  `Papers.arxiv_2211_05496.paperLiteralSR13Bound`,
  `Papers.arxiv_2211_05496.paperLiteralSR13Bound_def`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_multidim`,
  `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_scalar`.

## Formalization notes

- **Multi-dimensional $L^\infty$ moment factor (Corollaries 4.13 and 4.14,
  `4_Convergence.tex:223–227, 249, 275, 301`)**: in $\mathbb{R}^d$ under the $L^\infty$ norm
  (`Fin d → ℝ`), $\kappa_{\mathrm{rule}, d} > 1$ for all $d \ge 2$ ($\kappa_{\mathrm{rule4}, 2} =
  3 / 2$, $\sup_d \kappa_{\mathrm{rule1}, d} = +\infty$), refuted by
  `exists_counterexample_corr_sr24_multidim` and `exists_counterexample_corr_sr13_multidim`.
- **Peter–Paul $(2 + \Delta T^{-1})$ factor (Corollaries 4.13 and 4.14,
  `4_Convergence.tex:232–236, 284–288`)**: substituting the bound on $\mathbb{E}[\|W_3\|^2]$ into
  the three-term Peter–Paul estimate drops the factor $(2 + \Delta T^{-1})$, refuted at $d = 1$
  ($\kappa_{\mathrm{rule}, 1} = 1$) by `exists_counterexample_corr_sr24_scalar_nonlinear` and
  `exists_counterexample_corr_sr13_scalar`; see `Papers/arxiv_2211_05496/README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2211_05496

/-! ### 1. Literal Published Upper-Bound Expressions -/

section LiteralBounds

/-- Literal published upper-bound expression for the maximal mean-square error of state-dependent
SParareal under sampling rules 2 and 4:
$$e_0 \left(\frac{A + \Lambda_1 +
  \sqrt{(A + \Lambda_1)^2 + 4 \Lambda_2 (1 - B)}}{2 (1 - B)}\right)^k$$
with $A = \mathrm{spararealConstA}(C_1, \Delta T, p)$,
$B = \mathrm{spararealConstB}(L_G, \Delta T)$,
$\Lambda_1 = C_1^2 \Delta T^{2p+2} L_G^2 (1 + \Delta T^{-1})$, and
$\Lambda_2 = C_1^2 \Delta T^{2p+2} L_G^2 (1 + \Delta T)$. -/
def paperLiteralSR24Bound (e₀ C₁ L_G ΔT : ℝ) (p k : ℕ) : ℝ :=
  let A := spararealConstA C₁ ΔT p
  let B := spararealConstB L_G ΔT
  let Λ₁ := C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)
  let Λ₂ := C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT)
  e₀ * ((A + Λ₁ + Real.sqrt ((A + Λ₁) ^ 2 + 4 * Λ₂ * (1 - B))) / (2 * (1 - B))) ^ k

/-- Definitional unfolding lemma for `Papers.arxiv_2211_05496.paperLiteralSR24Bound`. -/
lemma paperLiteralSR24Bound_def (e₀ C₁ L_G ΔT : ℝ) (p k : ℕ) :
    paperLiteralSR24Bound e₀ C₁ L_G ΔT p k =
      let A := spararealConstA C₁ ΔT p
      let B := spararealConstB L_G ΔT
      let Λ₁ := C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)
      let Λ₂ := C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT)
      e₀ * ((A + Λ₁ + Real.sqrt ((A + Λ₁) ^ 2 + 4 * Λ₂ * (1 - B))) / (2 * (1 - B))) ^ k :=
  by rfl

@[simp, grind =]
lemma paperLiteralSR24Bound_zero (e₀ C₁ L_G ΔT : ℝ) (p : ℕ) :
    paperLiteralSR24Bound e₀ C₁ L_G ΔT p 0 = e₀ := by simp [paperLiteralSR24Bound]

@[simp, grind =]
lemma paperLiteralSR24Bound_zero_left (C₁ L_G ΔT : ℝ) (p k : ℕ) :
    paperLiteralSR24Bound 0 C₁ L_G ΔT p k = 0 := by simp [paperLiteralSR24Bound]

/-- Literal published upper-bound expression for the maximal mean-square error of state-dependent
SParareal under sampling rules 1 and 3:
$$e_0 \left(\frac{A + \Lambda_1 + \Lambda_3 +
  \sqrt{(A + \Lambda_1 + \Lambda_3)^2 + 4 \Lambda_2 (1 - B)}}{2 (1 - B)}\right)^k$$
with $A = \mathrm{spararealConstA}(C_1, \Delta T, p)$,
$B = \mathrm{spararealConstB}(L_G, \Delta T)$,
$\Lambda_1 = 2 C_1^2 \Delta T^{2p+2} L_G^2 (1 + \Delta T^{-1})$,
$\Lambda_2 = 2 C_1^2 \Delta T^{2p+2} (L_G^2 (1 + \Delta T) + 2 L_F^2)$, and
$\Lambda_3 = 4 C_1^2 \Delta T^{2p+2}$. -/
def paperLiteralSR13Bound (e₀ C₁ L_G L_F ΔT : ℝ) (p k : ℕ) : ℝ :=
  let A := spararealConstA C₁ ΔT p
  let B := spararealConstB L_G ΔT
  let Λ₁ := 2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)
  let Λ₂ := 2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * (L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2)
  let Λ₃ := 4 * C₁ ^ 2 * ΔT ^ (2 * p + 2)
  e₀ * ((A + Λ₁ + Λ₃ + Real.sqrt ((A + Λ₁ + Λ₃) ^ 2 + 4 * Λ₂ * (1 - B))) / (2 * (1 - B))) ^ k

/-- Definitional unfolding lemma for `Papers.arxiv_2211_05496.paperLiteralSR13Bound`. -/
lemma paperLiteralSR13Bound_def (e₀ C₁ L_G L_F ΔT : ℝ) (p k : ℕ) :
    paperLiteralSR13Bound e₀ C₁ L_G L_F ΔT p k =
      let A := spararealConstA C₁ ΔT p
      let B := spararealConstB L_G ΔT
      let Λ₁ := 2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * L_G ^ 2 * (1 + ΔT⁻¹)
      let Λ₂ := 2 * C₁ ^ 2 * ΔT ^ (2 * p + 2) * (L_G ^ 2 * (1 + ΔT) + 2 * L_F ^ 2)
      let Λ₃ := 4 * C₁ ^ 2 * ΔT ^ (2 * p + 2)
      e₀ * ((A + Λ₁ + Λ₃ + Real.sqrt ((A + Λ₁ + Λ₃) ^ 2 + 4 * Λ₂ * (1 - B))) /
        (2 * (1 - B))) ^ k :=
  by rfl

@[simp, grind =]
lemma paperLiteralSR13Bound_zero (e₀ C₁ L_G L_F ΔT : ℝ) (p : ℕ) :
    paperLiteralSR13Bound e₀ C₁ L_G L_F ΔT p 0 = e₀ := by simp [paperLiteralSR13Bound]

@[simp, grind =]
lemma paperLiteralSR13Bound_zero_left (C₁ L_G L_F ΔT : ℝ) (p k : ℕ) :
    paperLiteralSR13Bound 0 C₁ L_G L_F ΔT p k = 0 := by simp [paperLiteralSR13Bound]

end LiteralBounds

/-! ### 2. Private Algebraic, Rollout, and Moment Helpers -/

section Helpers

private lemma norm_one_pi {d : ℕ} (hd : 1 ≤ d) : ‖(1 : Fin d → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa using norm_le_pi_norm (1 : Fin d → ℝ) ⟨0, hd⟩

private lemma norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0)
  rw [Subsingleton.elim i 0, Real.norm_eq_abs]

private lemma nine_tenths_norm_sq_sub_le {E : Type*} [SeminormedAddCommGroup E] (c z : E) :
    (9 / 10 : ℝ) * ‖z‖ ^ 2 - 9 * ‖c‖ ^ 2 ≤ ‖c + z‖ ^ 2 := by
  have h := norm_add_sq_le (c + z) (-c) (by norm_num : (0 : ℝ) < 9)
  rw [add_neg_cancel_comm, norm_neg] at h; linarith

private lemma half_norm_sq_sub_le {E : Type*} [SeminormedAddCommGroup E] (c z : E) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 - ‖c‖ ^ 2 ≤ ‖c + z‖ ^ 2 := by
  have h := norm_add_sq_le_two_mul (c + z) (-c)
  rw [add_neg_cancel_comm, norm_neg] at h; linarith

private lemma mul_sq_div_add_sqrt_lt {e₀ x D y s z : ℝ} (he₀ : 0 < e₀) (hx : 0 ≤ x)
    (hy : 0 < y) (hs : 0 < s) (hD : D < s ^ 2) (hval : e₀ * ((x + s) / y) ^ 2 < z) :
    e₀ * ((x + Real.sqrt D) / y) ^ 2 < z := by
  have hsqrt : Real.sqrt D < s := (Real.sqrt_lt' hs).mpr hD
  have hdiv : (x + Real.sqrt D) / y < (x + s) / y := div_lt_div_of_pos_right (by linarith) hy
  have hnn : 0 ≤ (x + Real.sqrt D) / y := div_nonneg (add_nonneg hx (Real.sqrt_nonneg D)) hy.le
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hdiv hnn two_ne_zero) he₀).trans hval

private lemma hasPropagatorLipschitz_affine {d : ℕ} (c : Fin d → ℝ) {a L : ℝ}
    (hL : 0 < L) (ha : |a| ≤ L) :
    HasPropagatorLipschitz (fun x : Fin d → ℝ ↦ c + a • x) L := by
  rw [hasPropagatorLipschitz_iff]
  refine ⟨hL, fun u v ↦ ?_⟩
  rw [show (c + a • u) - (c + a • v) = a • u - a • v by abel, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

private lemma hasCoarseDefectBound_of_affine_defect {d : ℕ} {G F : (Fin d → ℝ) → (Fin d → ℝ)}
    (c₀ : Fin d → ℝ) {δ' C₁ ΔT : ℝ} {p : ℕ} (hC₁ : 0 < C₁) (hΔT : 0 < ΔT) (hp : 1 ≤ p)
    (hdef : ∀ x, F x - G x = c₀ + δ' • x) (hδ' : |δ'| ≤ C₁ * ΔT ^ (p + 1)) :
    HasCoarseDefectBound G F C₁ ΔT p := by
  rw [hasCoarseDefectBound_iff]
  refine ⟨hC₁, hΔT, hp, fun u v ↦ ?_⟩
  rw [hdef u, hdef v, show (c₀ + δ' • u) - (c₀ + δ' • v) = δ' • u - δ' • v by abel, ← smul_sub,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hδ' (norm_nonneg _)

private lemma seqTraj_zero_of_map_zero {E : Type*} [Zero E] {F : E → E} (hF : F 0 = 0) (n : ℕ) :
    seqTraj (fun _ ↦ F) 0 n = 0 := by
  induction n with | zero => rfl | succ _ ih => rw [seqTraj_succ, ih, hF]

private def multidimCoarse (d : ℕ) (L_G : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := 1 + (-L_G) • x

private def multidimFine (d : ℕ) (L_G δ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := (δ - L_G) • x

private lemma multidimFine_sub_coarse {d : ℕ} (L_G δ : ℝ) (x : Fin d → ℝ) :
    multidimFine d L_G δ x - multidimCoarse d L_G x = (-1 : Fin d → ℝ) + δ • x := by
  ext i; simp only [multidimFine, multidimCoarse, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Pi.one_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma maxMse_multidim_zero_eq_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (rule : SamplingRule)
    {L_G : ℝ} (δ : ℝ) (hd : 1 ≤ d) (hLG0 : 0 ≤ L_G) (hLG1 : L_G ≤ 1)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) :
    maxMse P 0 (spararealSamplingIter rule (multidimCoarse d L_G)
      (multidimFine d L_G δ) 0 raw) 3 0 = 1 := by
  let G := multidimCoarse d L_G; let F := multidimFine d L_G δ
  let U := spararealSamplingIter rule G F 0 raw
  have hmse (n : ℕ) : mse P 0 U 0 n = ‖seqTraj (fun _ ↦ G) 0 n‖ ^ 2 := by
    rw [mse_def]; dsimp only [U]
    simp_rw [Pi.zero_apply, zero_sub, spararealSamplingIter_zero_iter, norm_neg]
    rw [integral_const, probReal_univ, one_smul]
  have hs1 : seqTraj (fun _ ↦ G) 0 1 = 1 := by
    rw [seqTraj_succ, seqTraj_zero]; simp [G, multidimCoarse]
  have hs2 : seqTraj (fun _ ↦ G) 0 2 = (1 - L_G) • (1 : Fin d → ℝ) := by
    rw [seqTraj_succ, hs1]; ext i; simp [G, multidimCoarse]; ring
  have hs3 : seqTraj (fun _ ↦ G) 0 3 = (1 - L_G + L_G ^ 2) • (1 : Fin d → ℝ) := by
    rw [seqTraj_succ, hs2]; ext i; simp [G, multidimCoarse]; ring
  have hm1 : mse P 0 U 0 1 = 1 := by rw [hmse 1, hs1, norm_one_pi hd, one_pow]
  refine le_antisymm ?_ (hm1 ▸ mse_le_maxMse P 0 U le_rfl (by decide) 0)
  rw [maxMse_le_iff P 0 U (by decide : 1 ≤ 3) 0 1]; intro n hn1 hn3
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · exact hm1.le
  · rw [hmse 2, hs2, norm_smul, norm_one_pi hd, mul_one, Real.norm_eq_abs, sq_abs]; nlinarith
  · rw [hmse 3, hs3, norm_smul, norm_one_pi hd, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [show 0 ≤ 1 - L_G + L_G ^ 2 by nlinarith, show 1 - L_G + L_G ^ 2 ≤ 1 by nlinarith]

private lemma iter_multidim_two_three_eq {d : ℕ} {Ω : Type*} (rule : SamplingRule)
    (L_G δ : ℝ) (hLG0 : 0 ≤ L_G) (raw : ℕ → ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    let G := multidimCoarse d L_G
    let F := multidimFine d L_G δ
    spararealSamplingIter rule G F 0 raw 2 3 ω =
      δ • sampledAlpha rule G F 1 0 (δ • 1) (raw 1 2 ω) ∧
      samplingStd G 0 1 * samplingNoiseVec rule (raw 1 2 ω) =
        L_G • samplingNoiseVec rule (raw 1 2 ω) := by
  intro G F
  have hF0 : F 0 = 0 := by simp [F, multidimFine]
  have hU01 : spararealSamplingIter rule G F 0 raw 0 1 ω = 1 := by
    rw [spararealSamplingIter_zero_iter, seqTraj_succ, seqTraj_zero]; simp [G, multidimCoarse]
  have hU11 : spararealSamplingIter rule G F 0 raw 1 1 ω = 0 := by
    rw [spararealSamplingIter_eq_seqTraj_of_le rule G F 0 raw le_rfl ω,
      seqTraj_zero_of_map_zero hF0]
  have hU22 : spararealSamplingIter rule G F 0 raw 2 2 ω = 0 := by
    rw [spararealSamplingIter_eq_seqTraj_of_le rule G F 0 raw le_rfl ω,
      seqTraj_zero_of_map_zero hF0]
  have hU12 : spararealSamplingIter rule G F 0 raw 1 2 ω = δ • 1 := by
    rw [spararealSamplingIter_one_succ_slice rule G F 0 raw 1 ω, hU11, hU01,
      multidimFine_sub_coarse]; ext i; simp [G, multidimCoarse]
  have hstd : samplingStd G 0 1 * samplingNoiseVec rule (raw 1 2 ω) =
      L_G • samplingNoiseVec rule (raw 1 2 ω) := by
    ext i; rw [Pi.mul_apply, samplingStd_apply, Pi.smul_apply, smul_eq_mul]
    simp [G, multidimCoarse, abs_of_nonneg hLG0]
  refine ⟨?_, hstd⟩
  have hstep := spararealSamplingIter_succ_iter_succ_slice rule G F 0 raw (le_rfl : 1 ≤ 1) 2 ω
  simp only [Nat.reduceAdd, Nat.one_lt_ofNat, ↓reduceIte] at hstep
  rw [hstep, ← coarse_add_defect_eq_add_sampledPerturbation, hU22, hU01, hU11, hU12,
    multidimFine_sub_coarse]; ext i; simp [G, multidimCoarse]

private lemma maxMse_ge_of_pointwise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)}
    {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT a b : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw)
    (hpw : ∀ ω, a * ‖samplingNoiseVec rule (raw 1 2 ω)‖ ^ 2 - b ≤
      ‖(0 : Fin d → ℝ) - spararealSamplingIter rule G F 0 raw 2 3 ω‖ ^ 2) :
    a * samplingMomentFactor rule d - b ≤
      maxMse P 0 (spararealSamplingIter rule G F 0 raw) 3 2 := by
  have hlaw := hDraws.hasSamplingNoiseLaw 1 2
  have hZ_int := hlaw.integrable_norm_samplingNoiseVec_sq
  have hmono := integral_mono (f := fun ω ↦ a * ‖samplingNoiseVec rule (raw 1 2 ω)‖ ^ 2 - b)
    (g := fun ω ↦ ‖(0 : ℕ → Fin d → ℝ) 3 - spararealSamplingIter rule G F 0 raw 2 3 ω‖ ^ 2)
    ((hZ_int.const_mul a).sub (integrable_const b))
    (integrable_norm_sub_sq_spararealSamplingIter (u := 0) hDefect hLipG hDraws 2 3) hpw
  rw [integral_sub (f := fun ω ↦ a * ‖samplingNoiseVec rule (raw 1 2 ω)‖ ^ 2) (g := fun _ ↦ b)
      (hZ_int.const_mul a) (integrable_const b),
    integral_const_mul, hlaw.integral_norm_samplingNoiseVec_sq, integral_const, probReal_univ,
    one_smul] at hmono
  exact hmono.trans (mse_le_maxMse P 0 _ (by decide) le_rfl 2)

private lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_m : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) : Integrable f P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf2) hf_m (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω), abs_nonneg (f ω)]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_m : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  have hf : Integrable f P := integrable_of_integrable_sq hf_m hf2
  set μ : ℝ := ∫ ω, f ω ∂P
  have hnn : 0 ≤ ∫ ω, ((f ω) ^ 2 - 2 * μ * f ω + μ ^ 2) ∂P :=
    integral_nonneg fun ω ↦ by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (f ω - μ)]
  rw [integral_add (f := fun ω ↦ (f ω) ^ 2 - 2 * μ * f ω) (g := fun _ ↦ μ ^ 2)
      (hf2.sub (hf.const_mul (2 * μ))) (integrable_const (μ ^ 2)),
    integral_sub (f := fun ω ↦ (f ω) ^ 2) (g := fun ω ↦ 2 * μ * f ω) hf2 (hf.const_mul (2 * μ)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  nlinarith

private lemma integrable_and_integral_aff_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (a b c d : ℝ) :
    Integrable (fun ω ↦ a * f ω - b * (c * g ω - d)) P ∧
      (∫ ω, (a * f ω - b * (c * g ω - d)) ∂P) =
        a * (∫ ω, f ω ∂P) - b * (c * (∫ ω, g ω ∂P) - d) := by
  have heq : (fun ω ↦ a * f ω - b * (c * g ω - d)) =
      fun ω ↦ (a * f ω - (b * c) * g ω) + b * d := by ext ω; ring
  have hint : Integrable (fun ω ↦ (a * f ω - (b * c) * g ω) + b * d) P :=
    ((hf.const_mul a).sub (hg.const_mul (b * c))).add (integrable_const (b * d))
  rw [heq]; refine ⟨hint, ?_⟩
  rw [integral_add (f := fun ω ↦ a * f ω - (b * c) * g ω) (g := fun _ ↦ b * d)
      ((hf.const_mul a).sub (hg.const_mul (b * c))) (integrable_const (b * d)),
    integral_sub (f := fun ω ↦ a * f ω) (g := fun ω ↦ (b * c) * g ω)
      (hf.const_mul a) (hg.const_mul (b * c)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

private lemma mse_scalar_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rule : SamplingRule} {G F : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {raw : ℕ → ℕ → Ω → Fin 1 → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    let U := spararealSamplingIter rule G F 0 raw
    Integrable (fun ω ↦ U k n ω 0) P ∧ (∫ ω, U k n ω 0 ∂P) ^ 2 ≤ mse P 0 U k n := by
  intro U
  have hm : Measurable (fun ω ↦ U k n ω 0) :=
    (measurable_pi_apply 0).comp (measurable_spararealSamplingIter 0 hDefect hLipG hDraws k n)
  have hsq_eq : (fun ω ↦ (U k n ω 0) ^ 2) = fun ω ↦ ‖(0 : ℕ → Fin 1 → ℝ) n - U k n ω‖ ^ 2 := by
    ext ω; rw [Pi.zero_apply, zero_sub, norm_neg, norm_fin_one, sq_abs]
  have hsq_int : Integrable (fun ω ↦ (U k n ω 0) ^ 2) P := by
    rw [hsq_eq]
    exact integrable_norm_sub_sq_spararealSamplingIter (u := 0) hDefect hLipG hDraws k n
  refine ⟨integrable_of_integrable_sq hm.aestronglyMeasurable hsq_int, ?_⟩
  rw [mse_def, ← hsq_eq]; exact sq_integral_le_integral_sq hm.aestronglyMeasurable hsq_int

private lemma integral_uniformRescale_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Fin 1 → ℝ} (hW : IsUnitUniformVec P W) :
    (∫ ω, uniformRescale (W ω) 0 ∂P) = 0 := by
  have hm0 : Measurable (fun ω ↦ W ω 0) := hW.measurable_coord 0
  have hg_cont : Continuous (fun x : ℝ ↦ Real.sqrt 3 * (2 * x - 1)) := by fun_prop
  simp_rw [uniformRescale_apply]
  rw [← integral_map hm0.aemeasurable hg_cont.aestronglyMeasurable, hW.map_coord 0,
    TauCeti.Probability.integral_uniformMeasure zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun x : ℝ ↦ 2 * x) (g := fun _ : ℝ ↦ 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num

private lemma integrable_and_integral_abs_uniformRescale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Fin 1 → ℝ} (hW : IsUnitUniformVec P W) :
    Integrable (fun ω ↦ |uniformRescale (W ω) 0|) P ∧
      (∫ ω, |uniformRescale (W ω) 0| ∂P) = Real.sqrt 3 / 2 := by
  have hm0 : Measurable (fun ω ↦ W ω 0) := hW.measurable_coord 0
  have hlaw : HasSamplingNoiseLaw P .rule4 W := (hasSamplingNoiseLaw_rule4 P W).mpr hW
  have hsq : Integrable (fun ω ↦ (|uniformRescale (W ω) 0|) ^ 2) P := by
    refine hlaw.integrable_norm_samplingNoiseVec_sq.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only; rw [samplingNoiseVec_rule4, norm_fin_one]
  have habs_m : Measurable (fun ω ↦ |uniformRescale (W ω) 0|) := by
    simp_rw [uniformRescale_apply]; fun_prop
  refine ⟨integrable_of_integrable_sq habs_m.aestronglyMeasurable hsq, ?_⟩
  have hfun : (fun ω ↦ |uniformRescale (W ω) 0|) = fun ω ↦ Real.sqrt 3 * |2 * W ω 0 - 1| := by
    ext ω; rw [uniformRescale_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hg_cont : Continuous (fun x : ℝ ↦ Real.sqrt 3 * |2 * x - 1|) := by fun_prop
  have habs_cont : Continuous (fun x : ℝ ↦ |2 * x - 1|) := by fun_prop
  rw [hfun, ← integral_map hm0.aemeasurable hg_cont.aestronglyMeasurable, hW.map_coord 0,
    TauCeti.Probability.integral_uniformMeasure zero_le_one, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (habs_cont.intervalIntegrable 0 (1 / 2)) (habs_cont.intervalIntegrable (1 / 2) 1)]
  have hleft : (∫ x in (0 : ℝ)..(1 / 2), |2 * x - 1|) = 1 / 4 := by
    have hcongr : (∫ x in (0 : ℝ)..(1 / 2), |2 * x - 1|) = ∫ x in (0 : ℝ)..(1 / 2), (1 - 2 * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hx
        exact (abs_of_nonpos (by linarith [hx.2])).trans (by ring)
    rw [hcongr, intervalIntegral.integral_sub (f := fun _ : ℝ ↦ 1) (g := fun x : ℝ ↦ 2 * x)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 (1 / 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hright : (∫ x in (1 / 2 : ℝ)..1, |2 * x - 1|) = 1 / 4 := by
    have hcongr : (∫ x in (1 / 2 : ℝ)..1, |2 * x - 1|) = ∫ x in (1 / 2 : ℝ)..1, (2 * x - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.mem_Icc] at hx
        exact abs_of_nonneg (by linarith [hx.1])
    rw [hcongr, intervalIntegral.integral_sub (f := fun x : ℝ ↦ 2 * x) (g := fun _ : ℝ ↦ 1)
      ((continuous_const.mul continuous_id).intervalIntegrable (1 / 2) 1) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  rw [hleft, hright, smul_eq_mul]; ring

private def scalarCoarse (L_G : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := (1 - L_G) • 1 + L_G • x

private lemma seqTraj_scalarCoarse_zero (L_G : ℝ) (n : ℕ) :
    seqTraj (fun _ ↦ scalarCoarse L_G) 0 n = (1 - L_G ^ n) • (1 : Fin 1 → ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [seqTraj_succ, ih]; ext i
    simp only [scalarCoarse, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, pow_succ]
    ring

private lemma maxMse_scalarCoarse_zero_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rule : SamplingRule) {L_G : ℝ} (F : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    {N : ℕ} (hN : 1 ≤ N) (hLG0 : 0 ≤ L_G) (hLG1 : L_G ≤ 1)
    (raw : ℕ → ℕ → Ω → Fin 1 → ℝ) :
    maxMse P 0 (spararealSamplingIter rule (scalarCoarse L_G) F 0 raw) N 0 =
      (1 - L_G ^ N) ^ 2 := by
  let U := spararealSamplingIter rule (scalarCoarse L_G) F 0 raw
  have hmse (n : ℕ) : mse P 0 U 0 n = (1 - L_G ^ n) ^ 2 := by
    rw [mse_def]; dsimp only [U]
    simp_rw [Pi.zero_apply, zero_sub, spararealSamplingIter_zero_iter, norm_neg,
      seqTraj_scalarCoarse_zero, norm_fin_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      sq_abs]
    rw [integral_const, probReal_univ, one_smul]
  refine le_antisymm ?_ (hmse N ▸ mse_le_maxMse P 0 U hN le_rfl 0)
  rw [maxMse_le_iff P 0 U hN 0 ((1 - L_G ^ N) ^ 2)]
  intro n _ hnN; rw [hmse n]
  have hpow_le : L_G ^ N ≤ L_G ^ n := pow_le_pow_of_le_one hLG0 hLG1 hnN
  have hpow_one : L_G ^ n ≤ 1 := pow_le_one₀ hLG0 hLG1
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

private lemma integral_iter_two_two_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rule : SamplingRule) (G : (Fin 1 → ℝ) → (Fin 1 → ℝ)) {F : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hF0 : F 0 = 0) (raw : ℕ → ℕ → Ω → Fin 1 → ℝ) :
    (∫ ω, spararealSamplingIter rule G F 0 raw 2 2 ω 0 ∂P) = 0 := by
  have hz : (fun ω ↦ spararealSamplingIter rule G F 0 raw 2 2 ω 0) = fun _ ↦ 0 := by
    ext ω
    rw [spararealSamplingIter_eq_seqTraj_of_le rule G F 0 raw le_rfl ω,
      seqTraj_zero_of_map_zero hF0]; rfl
  rw [hz, integral_zero]

private lemma geom_lin_rec_eq {e : ℕ → ℝ} {a c : ℝ} (ha : 1 - a ≠ 0) (he0 : e 0 = 0)
    (hstep : ∀ r, e (r + 1) = a * e r - c * (1 - a ^ (r + 1))) (r : ℕ) :
    e r = -c * ((1 - a ^ r) / (1 - a) - (r : ℝ) * a ^ r) := by
  induction r with
  | zero => simp [he0]
  | succ r ih => rw [hstep r, ih, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [ha]; ring

end Helpers

/-! ### 3. End-to-End Counterexamples to the Literal State-Dependent Bounds -/

section Counterexamples

/-- **Multidimensional ($d = 2$) affine-propagator counterexample** to `paperLiteralSR24Bound`:
there exist $d \ge 2$, $2 \le k \le N$, $p \ge 1$, constants $C_1, L_G, \Delta T$, a sampling rule
in `{rule2, rule4}`, affine propagators $G, F : \mathbb{R}^d \to \mathbb{R}^d$, an exact reference
trajectory $u$ with $u(0) = u_0$, and a probability measure $P$ with independent sampling draws
satisfying all hypotheses of the state-dependent error bound for rules 2 and 4 (including
`spararealConstB L_G ΔT < 1`), yet `paperLiteralSR24Bound` strictly underestimates `maxMse` at
sweep $k$. -/
theorem exists_counterexample_corr_sr24_multidim :
    ∃ (d N k p : ℕ) (C₁ L_G ΔT : ℝ) (rule : SamplingRule)
      (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ) (G F : (Fin d → ℝ) → (Fin d → ℝ))
      (P : Measure (ℕ × ℕ → Fin d → ℝ))
      (raw : ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ),
      (rule = .rule2 ∨ rule = .rule4) ∧ IsProbabilityMeasure P ∧ 2 ≤ d ∧
      (∃ cG : Fin d → ℝ, ∃ aG : ℝ, ∀ x, G x = cG + aG • x) ∧
      (∃ cF : Fin d → ℝ, ∃ aF : ℝ, ∀ x, F x = cF + aF • x) ∧
      2 ≤ k ∧ k ≤ N ∧ u 0 = u₀ ∧ IsExactFlowOn F N u ∧
      HasCoarseDefectBound G F C₁ ΔT p ∧ HasPropagatorLipschitz G L_G ∧
      HasIndependentSamplingDraws P rule raw ∧ spararealConstB L_G ΔT < 1 ∧
      paperLiteralSR24Bound (maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0)
        C₁ L_G ΔT p k < maxMse P u (spararealSamplingIter rule G F u₀ raw) N k := by
  let C₁ : ℝ := 1 / 100; let L_G : ℝ := 1 / 10; let ΔT : ℝ := 1 / 10; let δ : ℝ := C₁ * ΔT ^ 2
  let G := multidimCoarse 2 L_G; let F := multidimFine 2 L_G δ
  let P := samplingDrawMeasure .rule4 2
  let raw : ℕ → ℕ → (ℕ × ℕ → Fin 2 → ℝ) → Fin 2 → ℝ := fun k n ω ↦ ω (k, n)
  have hDefect : HasCoarseDefectBound G F C₁ ΔT 1 :=
    hasCoarseDefectBound_of_affine_defect (-1) (by norm_num) (by norm_num) le_rfl
      (multidimFine_sub_coarse L_G δ) (by norm_num [δ, C₁, ΔT])
  have hLipG : HasPropagatorLipschitz G L_G :=
    hasPropagatorLipschitz_affine 1 (by norm_num) (by norm_num [L_G])
  have hDraws : HasIndependentSamplingDraws P .rule4 raw :=
    hasIndependentSamplingDraws_eval .rule4 2
  refine ⟨2, 3, 2, 1, C₁, L_G, ΔT, .rule4, 0, 0, G, F, P, raw,
    Or.inr rfl, inferInstance, le_rfl, ⟨1, -L_G, fun _ ↦ rfl⟩,
    ⟨0, δ - L_G, fun x ↦ by simp [F, multidimFine]⟩, le_rfl, by decide, rfl, ?_, hDefect, hLipG,
    hDraws, ?_, ?_⟩
  · rw [isExactFlowOn_iff]; intro _ _; simp [F, multidimFine]
  · rw [spararealConstB_def]; norm_num [L_G, ΔT]
  · let U := spararealSamplingIter .rule4 G F 0 raw
    have he0 : maxMse P 0 U 3 0 = 1 :=
      maxMse_multidim_zero_eq_one P .rule4 δ (by decide) (by norm_num [L_G]) (by norm_num [L_G]) raw
    have hmax_ge := maxMse_ge_of_pointwise (a := δ ^ 2 * ((9 / 10 : ℝ) * L_G ^ 2))
        (b := 9 * δ ^ 4) hDefect hLipG hDraws fun ω ↦ by
      obtain ⟨hiter, hstd⟩ := iter_multidim_two_three_eq .rule4 L_G δ (by norm_num [L_G]) raw ω
      have hα : sampledAlpha .rule4 G F 1 0 (δ • 1) (raw 1 2 ω) =
          δ • 1 + L_G • samplingNoiseVec .rule4 (raw 1 2 ω) := by
        rw [sampledAlpha_rule4, ← samplingNoiseVec_rule4, hstd]
      rw [zero_sub, norm_neg, hiter, hα, norm_smul, Real.norm_eq_abs, mul_pow |δ|, sq_abs]
      have hrev := nine_tenths_norm_sq_sub_le (δ • (1 : Fin 2 → ℝ))
        (L_G • samplingNoiseVec .rule4 (raw 1 2 ω))
      rw [norm_smul L_G, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_smul δ, norm_one_pi (by decide), mul_one, Real.norm_eq_abs, sq_abs] at hrev
      dsimp only [δ] at hrev ⊢; nlinarith [sq_nonneg (C₁ * ΔT ^ 2)]
    rw [samplingMomentFactor_uniform_eq (Or.inr rfl) 2] at hmax_ge
    rw [he0, paperLiteralSR24Bound_def, spararealConstA_def, spararealConstB_def]
    dsimp only [C₁, L_G, ΔT]
    exact (mul_sq_div_add_sqrt_lt (s := 21 / 1000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [δ, C₁, L_G, ΔT])).trans_le hmax_ge

/-- **Multidimensional ($d \ge 2$) affine-propagator counterexample** to `paperLiteralSR13Bound`:
because $\sup_d \kappa_{\mathrm{rule1}, d} = +\infty$, there exist $d \ge 2$, $2 \le k \le N$,
$p \ge 1$, constants $C_1, L_G, L_F, \Delta T$, a sampling rule in `{rule1, rule3}`, affine
propagators $G, F : \mathbb{R}^d \to \mathbb{R}^d$, an exact reference trajectory $u$ with
$u(0) = u_0$, and a probability measure $P$ with independent sampling draws satisfying all
hypotheses of the state-dependent error bound for rules 1 and 3 (including Lipschitz continuity of
both $G$ and $F$ and `spararealConstB L_G ΔT < 1`), yet `paperLiteralSR13Bound` strictly
underestimates `maxMse` at sweep $k$. -/
theorem exists_counterexample_corr_sr13_multidim :
    ∃ (d N k p : ℕ) (C₁ L_G L_F ΔT : ℝ) (rule : SamplingRule)
      (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ) (G F : (Fin d → ℝ) → (Fin d → ℝ))
      (P : Measure (ℕ × ℕ → Fin d → ℝ))
      (raw : ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ),
      (rule = .rule1 ∨ rule = .rule3) ∧ IsProbabilityMeasure P ∧ 2 ≤ d ∧
      (∃ cG : Fin d → ℝ, ∃ aG : ℝ, ∀ x, G x = cG + aG • x) ∧
      (∃ cF : Fin d → ℝ, ∃ aF : ℝ, ∀ x, F x = cF + aF • x) ∧
      2 ≤ k ∧ k ≤ N ∧ u 0 = u₀ ∧ IsExactFlowOn F N u ∧
      HasCoarseDefectBound G F C₁ ΔT p ∧ HasPropagatorLipschitz G L_G ∧
      HasPropagatorLipschitz F L_F ∧ HasIndependentSamplingDraws P rule raw ∧
      spararealConstB L_G ΔT < 1 ∧
      paperLiteralSR13Bound (maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0)
        C₁ L_G L_F ΔT p k < maxMse P u (spararealSamplingIter rule G F u₀ raw) N k := by
  obtain ⟨d, hd2, hκ⟩ := exists_gt_samplingMomentFactor_rule1 20
  have hd1 : 1 ≤ d := by omega
  let C₁ : ℝ := 1 / 100; let L_G : ℝ := 1 / 2; let ΔT : ℝ := 1 / 10
  let δ : ℝ := C₁ * ΔT ^ 2; let L_F : ℝ := L_G - δ
  let G := multidimCoarse d L_G; let F := multidimFine d L_G δ
  let P := samplingDrawMeasure .rule1 d
  let raw : ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ := fun k n ω ↦ ω (k, n)
  have hDefect : HasCoarseDefectBound G F C₁ ΔT 1 :=
    hasCoarseDefectBound_of_affine_defect (-1) (by norm_num) (by norm_num) le_rfl
      (multidimFine_sub_coarse L_G δ) (by norm_num [δ, C₁, ΔT])
  have hLipG : HasPropagatorLipschitz G L_G :=
    hasPropagatorLipschitz_affine 1 (by norm_num) (by norm_num [L_G])
  have hLipF : HasPropagatorLipschitz F L_F := by
    have hF_eq : F = fun x : Fin d → ℝ ↦ (0 : Fin d → ℝ) + (δ - L_G) • x := by
      ext x i; simp [F, multidimFine]
    rw [hF_eq]; exact hasPropagatorLipschitz_affine 0 (by norm_num [L_F, L_G, δ, C₁, ΔT])
      (by norm_num [L_F, L_G, δ, C₁, ΔT])
  have hDraws : HasIndependentSamplingDraws P .rule1 raw :=
    hasIndependentSamplingDraws_eval .rule1 d
  refine ⟨d, 3, 2, 1, C₁, L_G, L_F, ΔT, .rule1, 0, 0, G, F, P, raw,
    Or.inl rfl, inferInstance, hd2, ⟨1, -L_G, fun _ ↦ rfl⟩,
    ⟨0, δ - L_G, fun x ↦ by simp [F, multidimFine]⟩, le_rfl, by decide, rfl, ?_, hDefect, hLipG,
    hLipF, hDraws, ?_, ?_⟩
  · rw [isExactFlowOn_iff]; intro _ _; simp [F, multidimFine]
  · rw [spararealConstB_def]; norm_num [L_G, ΔT]
  · let U := spararealSamplingIter .rule1 G F 0 raw
    have he0 : maxMse P 0 U 3 0 = 1 :=
      maxMse_multidim_zero_eq_one P .rule1 δ hd1 (by norm_num [L_G]) (by norm_num [L_G]) raw
    have hmono := maxMse_ge_of_pointwise (a := δ ^ 2 * ((1 / 2 : ℝ) * L_G ^ 2))
        (b := δ ^ 2 * L_F ^ 2) hDefect hLipG hDraws fun ω ↦ by
      obtain ⟨hiter, hstd⟩ := iter_multidim_two_three_eq .rule1 L_G δ (by norm_num [L_G]) raw ω
      have hF1 : F 1 = (-L_F) • (1 : Fin d → ℝ) := by ext i; simp [F, multidimFine, L_F]
      rw [samplingNoiseVec_rule1] at hstd
      have hα : sampledAlpha .rule1 G F 1 0 (δ • 1) (raw 1 2 ω) =
          (-L_F) • 1 + L_G • samplingNoiseVec .rule1 (raw 1 2 ω) := by
        rw [sampledAlpha_rule1, samplingNoiseVec_rule1, hstd, hF1]
      rw [zero_sub, norm_neg, hiter, hα, norm_smul, Real.norm_eq_abs, mul_pow |δ|, sq_abs]
      have hrev := half_norm_sq_sub_le ((-L_F) • (1 : Fin d → ℝ))
        (L_G • samplingNoiseVec .rule1 (raw 1 2 ω))
      rw [norm_smul L_G, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_smul (-L_F), norm_one_pi hd1, mul_one, Real.norm_eq_abs, sq_abs, neg_sq] at hrev
      dsimp only [δ] at hrev ⊢; nlinarith [sq_nonneg (C₁ * ΔT ^ 2)]
    have hmax_ge : δ ^ 2 * ((1 / 2 : ℝ) * L_G ^ 2) * 20 - δ ^ 2 * L_F ^ 2 ≤ maxMse P 0 U 3 2 :=
      (by nlinarith [sq_nonneg δ, sq_nonneg L_G] : _ ≤
        δ ^ 2 * ((1 / 2 : ℝ) * L_G ^ 2) * samplingMomentFactor .rule1 d -
          δ ^ 2 * L_F ^ 2).trans hmono
    rw [he0, paperLiteralSR13Bound_def, spararealConstA_def, spararealConstB_def]
    dsimp only [C₁, L_G, L_F, ΔT]
    exact (mul_sq_div_add_sqrt_lt (s := 209 / 1000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [δ, C₁, L_G, L_F, ΔT])).trans_le hmax_ge

/-- **Scalar ($d = 1$) nonlinear-defect counterexample** to `paperLiteralSR24Bound`:
even in scalar dimension $d = 1$ (where $\kappa_{\mathrm{rule}, 1} = 1$), omitting the
$(2 + \Delta T^{-1})$ Peter–Paul factor on $\mathbb{E}[\|W_3\|^2]$ invalidates the literal bound:
there exist $d = 1$, $2 \le k \le N$, $p \ge 1$, constants $C_1, L_G, \Delta T$, a sampling rule in
`{rule2, rule4}`, propagators $G, F : \mathbb{R}^d \to \mathbb{R}^d$, an exact reference trajectory
$u$ with $u(0) = u_0$, and a probability measure $P$ with independent sampling draws satisfying all
hypotheses of the state-dependent error bound for rules 2 and 4 (including
`spararealConstB L_G ΔT < 1`), yet `paperLiteralSR24Bound` strictly underestimates `maxMse` at
sweep $k$. -/
theorem exists_counterexample_corr_sr24_scalar_nonlinear :
    ∃ (d N k p : ℕ) (C₁ L_G ΔT : ℝ) (rule : SamplingRule)
      (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ) (G F : (Fin d → ℝ) → (Fin d → ℝ))
      (P : Measure (ℕ × ℕ → Fin d → ℝ))
      (raw : ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ),
      (rule = .rule2 ∨ rule = .rule4) ∧ IsProbabilityMeasure P ∧ d = 1 ∧
      2 ≤ k ∧ k ≤ N ∧ u 0 = u₀ ∧ IsExactFlowOn F N u ∧
      HasCoarseDefectBound G F C₁ ΔT p ∧ HasPropagatorLipschitz G L_G ∧
      HasIndependentSamplingDraws P rule raw ∧ spararealConstB L_G ΔT < 1 ∧
      paperLiteralSR24Bound (maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0)
        C₁ L_G ΔT p k < maxMse P u (spararealSamplingIter rule G F u₀ raw) N k := by
  let C₁ : ℝ := 1 / 10; let L_G : ℝ := 1 / 2; let ΔT : ℝ := 1 / 100; let δ : ℝ := C₁ * ΔT ^ 2
  let G := scalarCoarse L_G
  let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ L_G * x 0 - δ * |x 0|
  let P := samplingDrawMeasure .rule4 1
  let raw : ℕ → ℕ → (ℕ × ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k n ω ↦ ω (k, n)
  have hDefect : HasCoarseDefectBound G F C₁ ΔT 1 := by
    rw [hasCoarseDefectBound_iff]
    refine ⟨by norm_num [C₁], by norm_num [ΔT], le_rfl, fun x y ↦ ?_⟩
    rw [norm_fin_one, norm_fin_one]
    simp only [G, F, scalarCoarse, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    have hsub : (L_G * x 0 - δ * |x 0| - (1 - L_G + L_G * x 0)) -
        (L_G * y 0 - δ * |y 0| - (1 - L_G + L_G * y 0)) = -δ * (|x 0| - |y 0|) := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num [δ, C₁, ΔT] : 0 < δ),
      show (1 + 1 : ℕ) = 2 from rfl, show C₁ * ΔT ^ 2 = δ from rfl]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (x 0) (y 0))
      (by norm_num [δ, C₁, ΔT])
  have hLipG : HasPropagatorLipschitz G L_G :=
    hasPropagatorLipschitz_affine ((1 - L_G) • 1) (by norm_num [L_G]) (by norm_num [L_G])
  have hDraws : HasIndependentSamplingDraws P .rule4 raw :=
    hasIndependentSamplingDraws_eval .rule4 1
  have hF0 : F 0 = 0 := by ext i; simp [F]
  refine ⟨1, 6, 2, 1, C₁, L_G, ΔT, .rule4, 0, 0, G, F, P, raw,
    Or.inr rfl, inferInstance, rfl, le_rfl, by decide, rfl, ?_, hDefect, hLipG, hDraws, ?_, ?_⟩
  · rw [isExactFlowOn_iff]; intro _ _; exact hF0.symm
  · rw [spararealConstB_def]; norm_num [L_G, ΔT]
  · let U := spararealSamplingIter .rule4 G F 0 raw
    have he0 : maxMse P 0 U 6 0 = (1 - L_G ^ 6) ^ 2 :=
      maxMse_scalarCoarse_zero_eq P .rule4 F (by decide) (by norm_num [L_G]) (by norm_num [L_G]) raw
    have hstep_comb (v α : Fin 1 → ℝ) : (G v + (F α - G α)) 0 = L_G * v 0 - δ * |α 0| := by
      simp only [G, F, scalarCoarse, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one]; ring
    let ω₀ : ℕ × ℕ → Fin 1 → ℝ := 0
    have hU0_eq (n : ℕ) (ω : ℕ × ℕ → Fin 1 → ℝ) : U 0 n ω 0 = 1 - L_G ^ n := by
      change spararealSamplingIter .rule4 G F 0 raw 0 n ω 0 = _
      rw [spararealSamplingIter_zero_iter, seqTraj_scalarCoarse_zero]; simp
    have hU1_const (n : ℕ) (ω : ℕ × ℕ → Fin 1 → ℝ) : U 1 n ω 0 = U 1 n ω₀ 0 := by
      dsimp only [U]; rw [spararealSamplingIter_one_iter, spararealSamplingIter_one_iter]
    have hU1_closed (r : ℕ) :
        U 1 (r + 1) ω₀ 0 = -δ * ((1 - L_G ^ r) / (1 - L_G) - (r : ℝ) * L_G ^ r) := by
      refine geom_lin_rec_eq (e := fun j ↦ U 1 (j + 1) ω₀ 0) (by norm_num [L_G]) ?_ (fun j ↦ ?_) r
      · change spararealSamplingIter .rule4 G F 0 raw 1 1 ω₀ 0 = 0
        rw [spararealSamplingIter_eq_seqTraj_of_le .rule4 G F 0 raw le_rfl ω₀,
          seqTraj_zero_of_map_zero hF0]; rfl
      · change spararealSamplingIter .rule4 G F 0 raw 1 (j + 1 + 1) ω₀ 0 = _
        rw [spararealSamplingIter_one_succ_slice, hstep_comb]
        have hpos : 0 ≤ 1 - L_G ^ (j + 1) :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num [L_G]) (by norm_num [L_G]))
        change L_G * U 1 (j + 1) ω₀ 0 - δ * |U 0 (j + 1) ω₀ 0| = _
        rw [hU0_eq, abs_of_nonneg hpos]
    have hU2_step (r : ℕ) :
        ∫ ω, U 2 (r + 3) ω 0 ∂P ≤
          L_G * (∫ ω, U 2 (r + 2) ω 0 ∂P) -
            δ * ((L_G * |U 1 (r + 1) ω₀ 0 - (1 - L_G ^ (r + 1))|) * (433 / 500 : ℝ) -
              |U 1 (r + 2) ω₀ 0|) := by
      let m := r + 2; let σ : ℝ := L_G * |U 1 (r + 1) ω₀ 0 - (1 - L_G ^ (r + 1))|
      have hσ_nn : 0 ≤ σ := mul_nonneg (by norm_num [L_G]) (abs_nonneg _)
      have hW : IsUnitUniformVec P (raw 1 m) :=
        (hasSamplingNoiseLaw_rule4 P (raw 1 m)).mp (hDraws.hasSamplingNoiseLaw 1 m)
      obtain ⟨habs_int, habs_eq⟩ := integrable_and_integral_abs_uniformRescale hW
      have hU2_m_int := (mse_scalar_ge_sq_integral hDefect hLipG hDraws 2 m).1
      have hU2_m1_int := (mse_scalar_ge_sq_integral hDefect hLipG hDraws 2 (m + 1)).1
      have hpw (ω : ℕ × ℕ → Fin 1 → ℝ) :
          U 2 (m + 1) ω 0 ≤
            L_G * U 2 m ω 0 - δ * (σ * |uniformRescale (raw 1 m ω) 0| - |U 1 m ω₀ 0|) := by
        have hrec := spararealSamplingIter_succ_iter_succ_slice .rule4 G F 0 raw (le_rfl : 1 ≤ 1)
          m ω
        have hlt : 1 < m := by omega
        simp only [Nat.reduceAdd, hlt, ↓reduceIte] at hrec
        change spararealSamplingIter .rule4 G F 0 raw 2 (m + 1) ω 0 ≤ _
        rw [hrec, ← coarse_add_defect_eq_add_sampledPerturbation, hstep_comb]
        let α := sampledAlpha .rule4 G F (U 0 (r + 1) ω) (U 1 (r + 1) ω) (U 1 m ω) (raw 1 m ω)
        have hα0 : α 0 = U 1 m ω₀ 0 + σ * uniformRescale (raw 1 m ω) 0 := by
          dsimp only [α, σ]
          rw [sampledAlpha_rule4, Pi.add_apply, Pi.mul_apply, samplingStd_apply, hU1_const m ω]
          have hsubG : G (U 1 (r + 1) ω) 0 - G (U 0 (r + 1) ω) 0 =
              L_G * (U 1 (r + 1) ω₀ 0 - (1 - L_G ^ (r + 1))) := by
            rw [← hU1_const (r + 1) ω, ← hU0_eq (r + 1) ω]
            simp only [G, scalarCoarse, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
              mul_one]; ring
          rw [hsubG, abs_mul, abs_of_pos (by norm_num [L_G])]
        have htri : σ * |uniformRescale (raw 1 m ω) 0| - |U 1 m ω₀ 0| ≤ |α 0| := by
          have h := abs_sub_abs_le_abs_sub (σ * uniformRescale (raw 1 m ω) 0) (-U 1 m ω₀ 0)
          rw [abs_mul, abs_of_nonneg hσ_nn, abs_neg, sub_neg_eq_add, add_comm] at h; rwa [hα0]
        change L_G * U 2 m ω 0 - δ * |α 0| ≤ _
        nlinarith [show 0 < δ by norm_num [δ, C₁, ΔT]]
      obtain ⟨hrhs_int, hrhs_eq⟩ :=
        integrable_and_integral_aff_sub hU2_m_int habs_int L_G δ σ |U 1 m ω₀ 0|
      have hmono := (integral_mono hU2_m1_int hrhs_int hpw).trans_eq (by rw [hrhs_eq, habs_eq])
      have hs3 : (433 / 500 : ℝ) < Real.sqrt 3 / 2 := by
        rw [lt_div_iff₀ (by norm_num), show (433 / 500 : ℝ) * 2 = 433 / 250 by ring,
          Real.lt_sqrt (by norm_num)]; norm_num
      have hδ_prod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs3.le hσ_nn)
        (by norm_num [δ, C₁, ΔT] : 0 ≤ δ)
      have hsub_le : L_G * (∫ ω, U 2 m ω 0 ∂P) - δ * (σ * (Real.sqrt 3 / 2) - |U 1 m ω₀ 0|) ≤
          L_G * (∫ ω, U 2 m ω 0 ∂P) - δ * (σ * (433 / 500 : ℝ) - |U 1 m ω₀ 0|) := by
        linarith
      exact hmono.trans hsub_le
    have hs0 := hU2_step 0; have hs1 := hU2_step 1; have hs2 := hU2_step 2; have hs3 := hU2_step 3
    rw [integral_iter_two_two_eq_zero P .rule4 G hF0 raw, hU1_closed 0, hU1_closed 1] at hs0
    rw [hU1_closed 1, hU1_closed 2] at hs1; rw [hU1_closed 2, hU1_closed 3] at hs2
    rw [hU1_closed 3, hU1_closed 4] at hs3
    have hEU26 : ∫ ω, U 2 6 ω 0 ∂P ≤ -70360741 / 10000000000000 := by
      dsimp only [L_G, δ, C₁, ΔT] at hs0 hs1 hs2 hs3; norm_num at hs0 hs1 hs2 hs3; linarith
    have hsq_ge : (70360741 / 10000000000000 : ℝ) ^ 2 ≤ maxMse P 0 U 6 2 := by
      have hjensen := (mse_scalar_ge_sq_integral hDefect hLipG hDraws 2 6).2
      exact ((by nlinarith : _ ≤ (∫ ω, U 2 6 ω 0 ∂P) ^ 2).trans hjensen).trans
        (mse_le_maxMse P 0 U (by decide) le_rfl 2)
    rw [he0, paperLiteralSR24Bound_def, spararealConstA_def, spararealConstB_def]
    dsimp only [C₁, L_G, ΔT]
    exact (mul_sq_div_add_sqrt_lt (s := 9 / 1000000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans_le hsq_ge

/-- **Scalar ($d = 1$) affine-propagator counterexample** to `paperLiteralSR13Bound`:
even in scalar dimension $d = 1$ (where $\kappa_{\mathrm{rule}, 1} = 1$) and even when both $G$ and
$F$ are affine maps, omitting the $(2 + \Delta T^{-1})$ Peter–Paul factor on $\mathbb{E}[\|W_3\|^2]$
invalidates the literal bound: there exist $d = 1$, $2 \le k \le N$, $p \ge 1$, constants
$C_1, L_G, L_F, \Delta T$, a sampling rule in `{rule1, rule3}`, affine propagators
$G, F : \mathbb{R}^d \to \mathbb{R}^d$, an exact reference trajectory $u$ with $u(0) = u_0$, and a
probability measure $P$ with independent sampling draws satisfying all hypotheses of the
state-dependent error bound for rules 1 and 3 (including Lipschitz continuity of both $G$ and $F$
and `spararealConstB L_G ΔT < 1`), yet `paperLiteralSR13Bound` strictly underestimates `maxMse` at
sweep $k$. -/
theorem exists_counterexample_corr_sr13_scalar :
    ∃ (d N k p : ℕ) (C₁ L_G L_F ΔT : ℝ) (rule : SamplingRule)
      (u₀ : Fin d → ℝ) (u : ℕ → Fin d → ℝ) (G F : (Fin d → ℝ) → (Fin d → ℝ))
      (P : Measure (ℕ × ℕ → Fin d → ℝ))
      (raw : ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ),
      (rule = .rule1 ∨ rule = .rule3) ∧ IsProbabilityMeasure P ∧ d = 1 ∧
      (∃ cG : Fin d → ℝ, ∃ aG : ℝ, ∀ x, G x = cG + aG • x) ∧
      (∃ cF : Fin d → ℝ, ∃ aF : ℝ, ∀ x, F x = cF + aF • x) ∧
      2 ≤ k ∧ k ≤ N ∧ u 0 = u₀ ∧ IsExactFlowOn F N u ∧
      HasCoarseDefectBound G F C₁ ΔT p ∧ HasPropagatorLipschitz G L_G ∧
      HasPropagatorLipschitz F L_F ∧ HasIndependentSamplingDraws P rule raw ∧
      spararealConstB L_G ΔT < 1 ∧
      paperLiteralSR13Bound (maxMse P u (spararealSamplingIter rule G F u₀ raw) N 0)
        C₁ L_G L_F ΔT p k < maxMse P u (spararealSamplingIter rule G F u₀ raw) N k := by
  let C₁ : ℝ := 1 / 10; let L_G : ℝ := 4 / 5; let ΔT : ℝ := 1 / 100
  let δ : ℝ := C₁ * ΔT ^ 2; let L_F : ℝ := L_G - δ
  let G := scalarCoarse L_G; let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ L_F • x
  let P := samplingDrawMeasure .rule3 1
  let raw : ℕ → ℕ → (ℕ × ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k n ω ↦ ω (k, n)
  have hDefect : HasCoarseDefectBound G F C₁ ΔT 1 := by
    refine hasCoarseDefectBound_of_affine_defect (-(1 - L_G) • (1 : Fin 1 → ℝ))
      (δ' := -δ) (by norm_num [C₁]) (by norm_num [ΔT]) le_rfl (fun x ↦ ?_)
      (by norm_num [δ, C₁, ΔT])
    ext i
    simp only [G, F, L_F, scalarCoarse, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]; ring
  have hLipG : HasPropagatorLipschitz G L_G :=
    hasPropagatorLipschitz_affine ((1 - L_G) • 1) (by norm_num [L_G]) (by norm_num [L_G])
  have hLipF : HasPropagatorLipschitz F L_F := by
    have hF_eq : F = fun x : Fin 1 → ℝ ↦ (0 : Fin 1 → ℝ) + L_F • x := by ext x i; simp [F]
    rw [hF_eq]; exact hasPropagatorLipschitz_affine 0 (by norm_num [L_F, L_G, δ, C₁, ΔT])
      (by norm_num [L_F, L_G, δ, C₁, ΔT])
  have hDraws : HasIndependentSamplingDraws P .rule3 raw :=
    hasIndependentSamplingDraws_eval .rule3 1
  have hF0 : F 0 = 0 := by simp [F]
  refine ⟨1, 16, 2, 1, C₁, L_G, L_F, ΔT, .rule3, 0, 0, G, F, P, raw,
    Or.inr rfl, inferInstance, rfl, ⟨(1 - L_G) • 1, L_G, fun _ ↦ rfl⟩,
    ⟨0, L_F, fun x ↦ by simp [F]⟩, le_rfl, by decide, rfl, ?_, hDefect, hLipG, hLipF, hDraws,
    ?_, ?_⟩
  · rw [isExactFlowOn_iff]; intro _ _; simp [F]
  · rw [spararealConstB_def]; norm_num [L_G, ΔT]
  · let U := spararealSamplingIter .rule3 G F 0 raw
    have he0 : maxMse P 0 U 16 0 = (1 - L_G ^ 16) ^ 2 :=
      maxMse_scalarCoarse_zero_eq P .rule3 F (by decide) (by norm_num [L_G]) (by norm_num [L_G]) raw
    have hstep_comb (v α : Fin 1 → ℝ) : (G v + (F α - G α)) 0 = L_G * v 0 - δ * α 0 := by
      simp only [G, F, L_F, scalarCoarse, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one]; ring
    let ω₀ : ℕ × ℕ → Fin 1 → ℝ := 0
    have hEU2_closed (r : ℕ) :
        (∫ ω, U 2 (r + 2) ω 0 ∂P) = -δ * L_F * ((1 - L_G ^ r) / (1 - L_G) - (r : ℝ) * L_G ^ r) := by
      have hrec (j : ℕ) : (∫ ω, U 2 (j + 1 + 2) ω 0 ∂P) =
          L_G * (∫ ω, U 2 (j + 2) ω 0 ∂P) - (δ * L_F) * (1 - L_G ^ (j + 1)) := by
        let m := j + 2; let σ : ℝ := samplingStd G (U 1 (j + 1) ω₀) (U 0 (j + 1) ω₀) 0
        have hW : IsUnitUniformVec P (raw 1 m) :=
          (hasSamplingNoiseLaw_rule3 P (raw 1 m)).mp (hDraws.hasSamplingNoiseLaw 1 m)
        have hW_int : Integrable (fun ω ↦ uniformRescale (raw 1 m ω) 0) P := by
          have hm0 : Measurable (fun ω ↦ uniformRescale (raw 1 m ω) 0) := by
            simp_rw [uniformRescale_apply]; have := hW.measurable_coord 0; fun_prop
          exact (integrable_and_integral_abs_uniformRescale hW).1.mono hm0.aestronglyMeasurable
            (ae_of_all P fun ω ↦ by simp)
        have hU2_m_int := (mse_scalar_ge_sq_integral hDefect hLipG hDraws 2 m).1
        have hpw : (fun ω ↦ U 2 (m + 1) ω 0) = fun ω ↦
            L_G * U 2 m ω 0 - δ * (σ * uniformRescale (raw 1 m ω) 0 -
              (-L_F * (1 - L_G ^ (j + 1)))) := by
          ext ω
          have hstep := spararealSamplingIter_succ_iter_succ_slice .rule3 G F 0 raw (le_rfl : 1 ≤ 1)
            m ω
          have hlt : 1 < m := by omega
          simp only [Nat.reduceAdd, hlt, ↓reduceIte] at hstep
          change spararealSamplingIter .rule3 G F 0 raw 2 (m + 1) ω 0 = _
          rw [hstep, ← coarse_add_defect_eq_add_sampledPerturbation, hstep_comb]
          have hU0_eq : U 0 (j + 1) ω = U 0 (j + 1) ω₀ := by
            dsimp only [U]; rw [spararealSamplingIter_zero_iter, spararealSamplingIter_zero_iter]
          have hU1_eq : U 1 (j + 1) ω = U 1 (j + 1) ω₀ := by
            dsimp only [U]; rw [spararealSamplingIter_one_iter, spararealSamplingIter_one_iter]
          have hFU0 : F (U 0 (j + 1) ω₀) 0 = L_F * (1 - L_G ^ (j + 1)) := by
            change (L_F • spararealSamplingIter .rule3 G F 0 raw 0 (j + 1) ω₀) 0 = _
            rw [spararealSamplingIter_zero_iter, seqTraj_scalarCoarse_zero]; simp
          change L_G * U 2 m ω 0 -
              δ * sampledAlpha .rule3 G F (U 0 (j + 1) ω) (U 1 (j + 1) ω) (U 1 m ω)
                (raw 1 m ω) 0 = _
          rw [hU0_eq, hU1_eq, sampledAlpha_rule3, Pi.add_apply, Pi.mul_apply, hFU0]
          dsimp only [σ]; ring
        change (∫ ω, U 2 (m + 1) ω 0 ∂P) = _
        rw [hpw, (integrable_and_integral_aff_sub hU2_m_int hW_int L_G δ σ
            (-L_F * (1 - L_G ^ (j + 1)))).2,
          integral_uniformRescale_eq_zero hW]; ring
      simpa only [neg_mul] using geom_lin_rec_eq (e := fun j ↦ ∫ ω, U 2 (j + 2) ω 0 ∂P)
        (by norm_num [L_G]) (integral_iter_two_two_eq_zero P .rule3 G hF0 raw) hrec r
    have hEU2_16 : (∫ ω, U 2 16 ω 0 ∂P) =
        -δ * L_F * ((1 - L_G ^ 14) / (1 - L_G) - 14 * L_G ^ 14) := by
      simpa using hEU2_closed 14
    have hjensen := (mse_scalar_ge_sq_integral hDefect hLipG hDraws 2 16).2
    have hmax_ge : (-δ * L_F * ((1 - L_G ^ 14) / (1 - L_G) - 14 * L_G ^ 14)) ^ 2 ≤
        maxMse P 0 U 16 2 := by
      rw [← hEU2_16]
      exact hjensen.trans (mse_le_maxMse P 0 U (by decide) le_rfl 2)
    rw [he0, paperLiteralSR13Bound_def, spararealConstA_def, spararealConstB_def]
    dsimp only [C₁, L_G, L_F, ΔT]
    exact (mul_sq_div_add_sqrt_lt (s := 29 / 1250000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [δ, C₁, L_G, L_F, ΔT])).trans_le hmax_ge

end Counterexamples

end Papers.arxiv_2211_05496

end
