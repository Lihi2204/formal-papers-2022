module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v4), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12277.Assumptions
public import Papers.arxiv_2210_12277.ProximalDistance
public import Papers.arxiv_2210_12277.StochasticProcess
public import Papers.arxiv_2210_12277.Recurrence
public import Papers.arxiv_2210_12277.Convergence

import Mathlib.Data.Finset.Powerset

/-!
# Finite-Sample Parameter and Objective Error Bounds (`arXiv:2210.12277v4`)

Non-asymptotic parameter-error and objective-gap bounds (Theorems `\ref{finite_para}` and
`\ref{finite_F}`), asymptotic convergence rate regimes (Table `\ref{cov_rates}`), and
without-replacement mini-batch transfer properties (Algorithm `\ref{stoalgo}`) for
*The Stochastic Proximal Distance Algorithm* (`arXiv:2210.12277v4`).

## Main declarations

* `Papers.«arxiv-2210.12277».finiteParaConstM`,
  `Papers.«arxiv-2210.12277».finiteParaConstA`,
  `Papers.«arxiv-2210.12277».expected_proj_dist_sq_contraction_le`,
  `Papers.«arxiv-2210.12277».expected_proj_dist_sq_bound`: **Theorem 2 (`\label{finite_para}`)**,
  establishing the single-step strong-convexity contraction recursion and the explicit finite-sample
  parameter error bound on `𝔼[‖P_C(θ_k) - θ_*‖^2]`.
* `Papers.«arxiv-2210.12277».finiteObjConstB`,
  `Papers.«arxiv-2210.12277».expected_obj_gap_le_dist_sq`,
  `Papers.«arxiv-2210.12277».expected_obj_gap_bound`: **Theorem 3 (`\label{finite_F}`)**,
  establishing the single-step objective gap inequality and the explicit finite-sample objective
  error bound on `𝔼[F(P_C(θ_k)) - F(θ_*)]`.
* `Papers.«arxiv-2210.12277».isBigO_expected_proj_dist_sq`,
  `Papers.«arxiv-2210.12277».isBigO_expected_obj_gap`: asymptotic Big-O convergence rates across
  the regimes `1 / 2 < γ < 1` and `γ = 1` (`main.tex` Table `\label{cov_rates}`).
* `Papers.«arxiv-2210.12277».miniBatchLoss`,
  `Papers.«arxiv-2210.12277».miniBatchGrad`,
  `Papers.«arxiv-2210.12277».batchSubsetEquiv`,
  `Papers.«arxiv-2210.12277».hasConvexDiffComponents_miniBatch`,
  `Papers.«arxiv-2210.12277».hasUniformLipschitzGrad_miniBatch`,
  `Papers.«arxiv-2210.12277».finiteSumAvg_miniBatch_eq`: without-replacement mini-batch objective
  and gradient definitions and preservation of standing assumptions (`main.tex` Algorithm
  `\label{stoalgo}`, line 324).

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v4`):

* Theorem `\ref{finite_para}` (lines 278–287, proof lines 753–872): `finiteParaConstM`,
  `finiteParaConstA`, `expected_proj_dist_sq_contraction_le`, `expected_proj_dist_sq_bound`.
* Theorem `\ref{finite_F}` (lines 293–304, proof lines 876–935): `finiteObjConstB`,
  `expected_obj_gap_le_dist_sq`, `expected_obj_gap_bound`.
* Table `\ref{cov_rates}` & lines 289–290, 306–322: `isBigO_expected_proj_dist_sq`,
  `isBigO_expected_obj_gap`.
* Algorithm `\ref{stoalgo}` (line 158) & line 324: `miniBatchLoss`, `miniBatchGrad`,
  `batchSubsetEquiv`, `hasConvexDiffComponents_miniBatch`, `hasUniformLipschitzGrad_miniBatch`,
  `finiteSumAvg_miniBatch_eq`.

## Formalization notes

See `Papers/arxiv_2210_12277/Recurrence.lean` and `README.md#formalization-notes` regarding
Lemma 4 (`\label{lemma_toulis}`); Theorems 2 and 3 (`\ref{finite_para}` and `\ref{finite_F}`)
themselves hold unconditionally for all `1 / 2 < γ ≤ 1` and `μ, ρ₁ > 0` via
`toulis_rec_bound_param`.
-/

public section

open Filter Finset MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_12277

/-! ### Auxiliary Cauchy–Schwarz and square-root inequalities -/

section ProbabilityHelpers

/-- Cauchy–Schwarz moment inequality `(∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P` on a probability
space. -/
private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, X ω ∂P
  have hlin_int : Integrable (fun ω ↦ 2 * c * X ω - c ^ 2) P :=
    (hX.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have heq : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ X ω ^ 2 - (2 * c * X ω - c ^ 2) := by
    ext ω; ring
  have hdev_int : Integrable (fun ω ↦ (X ω - c) ^ 2) P := heq ▸ hX2.sub hlin_int
  have hnonneg : 0 ≤ ∫ ω, (X ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : ∫ ω, (X ω ^ 2 - (2 * c * X ω - c ^ 2)) ∂P =
      (∫ ω, X ω ^ 2 ∂P) - ∫ ω, (2 * c * X ω - c ^ 2) ∂P := integral_sub hX2 hlin_int
  have hlin : ∫ ω, (2 * c * X ω - c ^ 2) ∂P = 2 * c * c - c ^ 2 := by
    rw [integral_sub (hX.const_mul (2 * c)) (integrable_const (c ^ 2)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [heq, hsub, hlin] at hnonneg
  linarith

/-- Square-root moment bound `∫ ω, ‖X ω‖ ∂P ≤ Real.sqrt B` from `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ B`. -/
private lemma integral_norm_le_sqrt_of_integral_norm_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {X : Ω → E}
    (hX : Integrable (fun ω ↦ ‖X ω‖) P) (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    {B : ℝ} (hB : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ B) :
    ∫ ω, ‖X ω‖ ∂P ≤ Real.sqrt B := by
  calc ∫ ω, ‖X ω‖ ∂P = Real.sqrt ((∫ ω, ‖X ω‖ ∂P) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt B := Real.sqrt_le_sqrt ((sq_integral_le_integral_sq hX hX2).trans hB)

/-- Elementary finite-sum Cauchy–Schwarz inequality
`(∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, a i ^ 2`. -/
private lemma sq_sum_le_card_mul_sum_sq_finset {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add,
      Nat.cast_one]
    have hcross : 2 * a x * ∑ i ∈ s, a i ≤ (s.card : ℝ) * a x ^ 2 + ∑ i ∈ s, a i ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ s, 2 * a x * a i
          ≤ ∑ i ∈ s, (a x ^ 2 + a i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a x - a i)]
        _ = (s.card : ℝ) * a x ^ 2 + ∑ i ∈ s, a i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith [sq_nonneg (a x), Finset.sum_nonneg (s := s) (fun i _ ↦ sq_nonneg (a i))]

/-- Discrete Cauchy–Schwarz average bound `(n : ℝ)⁻¹ * ∑ i : Fin n, a i ≤ Real.sqrt B`. -/
private lemma fin_avg_le_sqrt_of_avg_sq_le {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B : ℝ} (hB : (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 ≤ B) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, a i ≤ Real.sqrt B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.sqrt_nonneg]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_sq := sq_sum_le_card_mul_sum_sq_finset Finset.univ a
    simp only [Finset.card_univ, Fintype.card_fin] at hsum_sq
    have havg_sq : ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2 ≤ B := by
      have hmul : ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 := by
        rw [mul_pow, inv_pow]
        calc ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, a i) ^ 2
            ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i : Fin n, a i ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_sq (by positivity)
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 := by field_simp [hn_pos.ne']
      exact hmul.trans hB
    have havg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ha i)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, a i = Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2) :=
          (Real.sqrt_sq havg_nn).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt havg_sq

/-- Subadditivity of `Real.sqrt` on nonnegative reals (`main.tex:934`). -/
private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

end ProbabilityHelpers

/-! ### Finite-sample parameter error bound (`Theorem \ref{finite_para}`) -/

section FiniteParaBound

variable {Ω E : Type*}

/-- Constant `m := 5 c^2 + 2 L^2 r^2 + 2 L G r` from `main.tex` Theorem `\ref{finite_para}`
(line 282). -/
noncomputable def finiteParaConstM (L Gsq rSq cSq : ℝ) : ℝ :=
  5 * cSq + 2 * L ^ 2 * rSq + 2 * L * Real.sqrt Gsq * Real.sqrt rSq

/-- Definitional formula for `finiteParaConstM`. -/
theorem finiteParaConstM_def (L Gsq rSq cSq : ℝ) :
    finiteParaConstM L Gsq rSq cSq =
      5 * cSq + 2 * L ^ 2 * rSq + 2 * L * Real.sqrt Gsq * Real.sqrt rSq := (rfl)

/-- Nonnegativity of `finiteParaConstM L Gsq rSq cSq`. -/
theorem finiteParaConstM_nonneg {L Gsq rSq cSq : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ rSq) (hc : 0 ≤ cSq) :
    0 ≤ finiteParaConstM L Gsq rSq cSq := by
  rw [finiteParaConstM_def]; positivity

/-- Constant `A := (m s / ρ₁^2) (1 + μ / ρ₁)^{k₀}` from `main.tex` Theorem `\ref{finite_para}`
(line 282), where `s = invTwoGammaSum γ`. -/
noncomputable def finiteParaConstA (ρ₁ γ μ m : ℝ) (k₀ : ℕ) : ℝ :=
  (m * invTwoGammaSum γ / ρ₁ ^ 2) * (1 + μ / ρ₁) ^ k₀

/-- Definitional formula for `finiteParaConstA`. -/
theorem finiteParaConstA_def (ρ₁ γ μ m : ℝ) (k₀ : ℕ) :
    finiteParaConstA ρ₁ γ μ m k₀ = (m * invTwoGammaSum γ / ρ₁ ^ 2) * (1 + μ / ρ₁) ^ k₀ := (rfl)

/-- Nonnegativity of `finiteParaConstA ρ₁ γ μ m k₀`. -/
theorem finiteParaConstA_nonneg {ρ₁ γ μ m : ℝ} (hρ₁ : 0 < ρ₁) (hγ : 1 / 2 < γ)
    (hμ : 0 ≤ μ) (hm : 0 ≤ m) (k₀ : ℕ) :
    0 ≤ finiteParaConstA ρ₁ γ μ m k₀ := by
  have hs : 0 ≤ invTwoGammaSum γ := (invTwoGammaSum_pos hγ).le
  rw [finiteParaConstA_def]; positivity

/-- Nonnegativity of the problem-instantiated constant `finiteParaConstM`. -/
private lemma finiteParaConstM_problem_nonneg [NormedAddCommGroup E]
    (ρ₁ : ℝ) {γ L : ℝ} (hγ : 1 / 2 < γ) (hL : 0 ≤ L) {n : ℕ} (g : Fin n → E → E) (θstar : E)
    (d₀Sq : ℝ) (hd₀ : 0 ≤ d₀Sq) :
    let Gsq := sqGradAtMinAvg g θstar
    let rSq := iterSqBoundConst ρ₁ γ L Gsq d₀Sq
    0 ≤ finiteParaConstM L Gsq rSq (gradSqBoundConst L Gsq rSq) := by
  have hG := sqGradAtMinAvg_nonneg g θstar
  have hr : 0 ≤ iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g θstar) d₀Sq :=
    iterSqBoundConst_nonneg hγ hG hd₀
  exact finiteParaConstM_nonneg hL hr (gradSqBoundConst_nonneg hG hr)

/-- Pointwise inner-product expansion for the implicit-to-explicit decomposition
`θNext - θstar = (pPrev - θstar - ρ⁻¹ • gPrev) + R` (`main.tex` lines 785–790). -/
private lemma norm_sub_sq_implicit_decomp [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (pPrev θstar gPrev R : E) :
    ‖(pPrev - ρ⁻¹ • gPrev + R) - θstar‖ ^ 2 =
      ‖pPrev - θstar‖ ^ 2 + (ρ ^ 2)⁻¹ * ‖gPrev‖ ^ 2 + ‖R‖ ^ 2 -
        (2 / ρ) * ⟪gPrev, pPrev - θstar⟫ - (2 / ρ) * ⟪gPrev, R⟫ + 2 * ⟪pPrev - θstar, R⟫ := by
  have hrew : (pPrev - ρ⁻¹ • gPrev + R) - θstar = ((pPrev - θstar) - ρ⁻¹ • gPrev) + R := by abel
  rw [hrew, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, inner_sub_left (pPrev - θstar) (ρ⁻¹ • gPrev) R, real_inner_smul_right,
    real_inner_smul_left, real_inner_comm (pPrev - θstar) gPrev]
  ring

/-- Pointwise upper bound on the six decomposition terms of `main.tex` lines 785–860. -/
private lemma pointwise_contraction_decomp_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ L : ℝ} (hρ : 0 < ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {θstar : E} (hθstar : θstar ∈ C) {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    {θPrev θ : E} (hθ : θ = Optimization.convexProj C θPrev - ρ⁻¹ • g θ) :
    ‖Optimization.convexProj C θ - θstar‖ ^ 2 ≤
      ‖Optimization.convexProj C θPrev - θstar‖ ^ 2 +
        (5 / ρ ^ 2) * ‖g (Optimization.convexProj C θPrev)‖ ^ 2 -
        (2 / ρ) * ⟪g (Optimization.convexProj C θPrev),
          Optimization.convexProj C θPrev - θstar⟫ +
        (2 * L ^ 2 / ρ ^ 2) * ‖Optimization.convexProj C θPrev - θstar‖ ^ 2 +
        (2 * L / ρ ^ 2) * (‖g θstar‖ * ‖Optimization.convexProj C θPrev - θstar‖) := by
  set pPrev := Optimization.convexProj C θPrev
  set p := Optimization.convexProj C θ
  set R := ρ⁻¹ • (g pPrev - g θ)
  have hproj_ne : ‖p - θstar‖ ^ 2 ≤ ‖θ - θstar‖ ^ 2 := by
    have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hCconv θ hθstar
    linarith [sq_nonneg ‖p - θ‖]
  have hθ_eq : θ = pPrev - ρ⁻¹ • g pPrev + R := by
    simp only [R, smul_sub]
    calc θ = pPrev - ρ⁻¹ • g θ := hθ
      _ = pPrev - ρ⁻¹ • g pPrev + (ρ⁻¹ • g pPrev - ρ⁻¹ • g θ) := by abel
  have hexp := norm_sub_sq_implicit_decomp ρ pPrev θstar (g pPrev) R
  rw [← hθ_eq] at hexp
  have hprog_a : ‖g θ‖ ≤ ‖g pPrev‖ :=
    grad_norm_le_of_implicit_prox hρ hφ_conv hLip.hasFDerivAt hθ
  have hR_norm : ‖R‖ ≤ ρ⁻¹ * ‖g pPrev - g θ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  have hR_sq : ‖R‖ ^ 2 ≤ (4 / ρ ^ 2) * ‖g pPrev‖ ^ 2 := by
    have hdiff : ‖g pPrev - g θ‖ ≤ 2 * ‖g pPrev‖ := by linarith [norm_sub_le (g pPrev) (g θ)]
    have hR1 : ‖R‖ ≤ ρ⁻¹ * (2 * ‖g pPrev‖) :=
      hR_norm.trans (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hρ.le))
    have hR2 : ‖R‖ ^ 2 ≤ (ρ⁻¹ * (2 * ‖g pPrev‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR1 2
    have hid : (ρ⁻¹ * (2 * ‖g pPrev‖)) ^ 2 = (4 / ρ ^ 2) * ‖g pPrev‖ ^ 2 := by
      field_simp [hρ.ne']; ring
    rwa [hid] at hR2
  have hterm5_nn : 0 ≤ (2 / ρ) * ⟪g pPrev, R⟫ := by
    have hcs : ⟪g pPrev, g θ⟫ ≤ ‖g pPrev‖ ^ 2 :=
      (real_inner_le_norm (g pPrev) (g θ)).trans (by nlinarith [norm_nonneg (g pPrev)])
    have hin : ⟪g pPrev, R⟫ = ρ⁻¹ * (‖g pPrev‖ ^ 2 - ⟪g pPrev, g θ⟫) := by
      simp only [R, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hin]
    exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith))
  have hpPrev_sub : pPrev - θ = ρ⁻¹ • g θ := by
    calc pPrev - θ = (θ + ρ⁻¹ • g θ) - θ := by rw [← sub_eq_iff_eq_add.mp hθ.symm]
      _ = ρ⁻¹ • g θ := add_sub_cancel_left _ _
  have hR_lip : ‖R‖ ≤ (L / ρ ^ 2) * ‖g pPrev‖ := by
    have h2 : ‖pPrev - θ‖ = ρ⁻¹ * ‖g θ‖ := by
      rw [hpPrev_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    have h3 : ‖R‖ ≤ ρ⁻¹ * (L * (ρ⁻¹ * ‖g pPrev‖)) := by
      calc ‖R‖ ≤ ρ⁻¹ * ‖g pPrev - g θ‖ := hR_norm
        _ ≤ ρ⁻¹ * (L * ‖pPrev - θ‖) :=
            mul_le_mul_of_nonneg_left (hLip.lipschitz pPrev θ) (inv_nonneg.mpr hρ.le)
        _ = ρ⁻¹ * (L * (ρ⁻¹ * ‖g θ‖)) := by rw [h2]
        _ ≤ ρ⁻¹ * (L * (ρ⁻¹ * ‖g pPrev‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprog_a (inv_nonneg.mpr hρ.le)) hLip.nonneg)
              (inv_nonneg.mpr hρ.le)
    have hid : ρ⁻¹ * (L * (ρ⁻¹ * ‖g pPrev‖)) = (L / ρ ^ 2) * ‖g pPrev‖ := by field_simp [hρ.ne']
    rwa [hid] at h3
  have hg_tri : ‖g pPrev‖ ≤ L * ‖pPrev - θstar‖ + ‖g θstar‖ := by
    have h1 := norm_add_le (g pPrev - g θstar) (g θstar)
    rw [sub_add_cancel] at h1
    linarith [hLip.lipschitz pPrev θstar]
  have hterm6 : 2 * ⟪pPrev - θstar, R⟫ ≤
      (2 * L ^ 2 / ρ ^ 2) * ‖pPrev - θstar‖ ^ 2 +
        (2 * L / ρ ^ 2) * (‖g θstar‖ * ‖pPrev - θstar‖) := by
    have hcs : ⟪pPrev - θstar, R⟫ ≤ ‖pPrev - θstar‖ * ‖R‖ := real_inner_le_norm _ _
    have h1 : 2 * ⟪pPrev - θstar, R⟫ ≤ 2 * (‖pPrev - θstar‖ * ((L / ρ ^ 2) * ‖g pPrev‖)) := by
      have hmul := mul_le_mul_of_nonneg_left hR_lip (norm_nonneg (pPrev - θstar))
      linarith
    have hcoeff : 0 ≤ 2 * (‖pPrev - θstar‖ * (L / ρ ^ 2)) := by
      have hL := hLip.nonneg; positivity
    have hmul := mul_le_mul_of_nonneg_left hg_tri hcoeff
    linarith [show (2 * (‖pPrev - θstar‖ * (L / ρ ^ 2))) * ‖g pPrev‖ =
        2 * (‖pPrev - θstar‖ * ((L / ρ ^ 2) * ‖g pPrev‖)) by ring,
      show (2 * (‖pPrev - θstar‖ * (L / ρ ^ 2))) * (L * ‖pPrev - θstar‖ + ‖g θstar‖) =
        (2 * L ^ 2 / ρ ^ 2) * ‖pPrev - θstar‖ ^ 2 +
          (2 * L / ρ ^ 2) * (‖g θstar‖ * ‖pPrev - θstar‖) by ring]
  have hinv_sq : (ρ ^ 2)⁻¹ * ‖g pPrev‖ ^ 2 + (4 / ρ ^ 2) * ‖g pPrev‖ ^ 2 =
      (5 / ρ ^ 2) * ‖g pPrev‖ ^ 2 := by ring
  linarith

/-- **Single-step strong-convexity contraction recursion (`main.tex` line 868)**:
under Assumptions `\ref{rm_cond}`, `\ref{conv_FC}`, `\ref{conv_com}`, `\ref{lsmooth}`, and
`\ref{strong_conv}`, for every `k : ℕ`,
`δ_{k+1} ≤ (1 + μ / ρ_{k+1})⁻¹ * δ_k + m / ρ_{k+1}^2`. -/
theorem expected_proj_dist_sq_contraction_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [ProperSpace E] {ρ₁ γ L μ : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    (hSC : IsStronglyConvexAtMin C (finiteSumAvg f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i x) (constrainedMin hFC) μ)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling P ξ) (k : ℕ) :
    ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ (k + 1) ω) - constrainedMin hFC‖ ^ 2 ∂P ≤
      (1 + μ / penaltySchedule ρ₁ γ (k + 1))⁻¹ *
        (∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
          constrainedMin hFC‖ ^ 2 ∂P) +
      finiteParaConstM L (sqGradAtMinAvg g (constrainedMin hFC))
        (iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g (constrainedMin hFC))
          (‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2))
        (gradSqBoundConst L (sqGradAtMinAvg g (constrainedMin hFC))
          (iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g (constrainedMin hFC))
            (‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2))) /
        (penaltySchedule ρ₁ γ (k + 1)) ^ 2 := by
  rcases isConvexCoerciveProblem_iff.mp hFC with ⟨hCne, hCcl, hCconv, _, _, _⟩
  rcases isStronglyConvexAtMin_iff.mp hSC with ⟨hμ, hSC_ineq⟩
  set θstar : E := constrainedMin hFC
  have hθstar_mem : θstar ∈ C := constrainedMin_mem hFC
  have hθstar_min : IsMinOn (finiteSumAvg f) C θstar := isMinOn_constrainedMin hFC
  set ρ : ℝ := penaltySchedule ρ₁ γ (k + 1)
  have hρ : 0 < ρ := penaltySchedule_pos (isRobbinsMonroPenalty_iff.mp hRM).1 (Nat.succ_pos k)
  set Gsq : ℝ := sqGradAtMinAvg g θstar
  set rSq : ℝ := iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2)
  set cSq : ℝ := gradSqBoundConst L Gsq rSq
  let V : ℕ → Ω → ℝ := fun m ω ↦
    ‖Optimization.convexProj C (spdIterate step θ₀ ξ m ω) - θstar‖ ^ 2
  let D : Ω → ℝ := fun ω ↦ ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖
  let Gp : Ω → ℝ := fun ω ↦
    ‖g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2
  let Ip : Ω → ℝ := fun ω ↦
    ⟪g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)),
      Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar⟫
  let G0D : Ω → ℝ := fun ω ↦ ‖g (ξ (k + 1) ω) θstar‖ * D ω
  have hpt : ∀ ω : Ω, V (k + 1) ω ≤
      V k ω + (5 / ρ ^ 2) * Gp ω - (2 / ρ) * Ip ω +
        (2 * L ^ 2 / ρ ^ 2) * V k ω + (2 * L / ρ ^ 2) * G0D ω := by
    intro ω
    have hrec_step : spdIterate step θ₀ ξ (k + 1) ω =
        Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
          ρ⁻¹ • g (ξ (k + 1) ω) (spdIterate step θ₀ ξ (k + 1) ω) := by
      rw [spdIterate_succ_apply]; exact hstep k (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω)
    exact pointwise_contraction_decomp_le hρ hCne hCcl hCconv hθstar_mem
      ((hasConvexDiffComponents_iff.mp hcom).2 (ξ (k + 1) ω)).1
      ((hasUniformLipschitzGrad_iff.mp hLip) (ξ (k + 1) ω)) hrec_step
  have hint_Vk1 : Integrable (V (k + 1)) P :=
    integrable_comp_spdIterate step θ₀ hξ
      (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) (k + 1)
  have hint_Vk : Integrable (V k) P :=
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) k
  have hint_D : Integrable D P :=
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖) k
  have hint_Gp : Integrable Gp P :=
    integrable_comp_spdIterate_succ step θ₀ hξ (fun x i ↦ ‖g i (Optimization.convexProj C x)‖ ^ 2) k
  have hint_Ip : Integrable Ip P :=
    integrable_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ ⟪g i (Optimization.convexProj C x), Optimization.convexProj C x - θstar⟫) k
  have hint_G0D : Integrable G0D P :=
    integrable_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ ‖g i θstar‖ * ‖Optimization.convexProj C x - θstar‖) k
  have hint_rhs : Integrable
      (fun ω ↦ V k ω + (5 / ρ ^ 2) * Gp ω - (2 / ρ) * Ip ω +
        (2 * L ^ 2 / ρ ^ 2) * V k ω + (2 * L / ρ ^ 2) * G0D ω) P :=
    (((hint_Vk.add (hint_Gp.const_mul _)).sub (hint_Ip.const_mul _)).add
      (hint_Vk.const_mul _)).add (hint_G0D.const_mul _)
  have hint_mono := integral_mono hint_Vk1 hint_rhs hpt
  have hint_lin :
      (∫ ω, (V k ω + (5 / ρ ^ 2) * Gp ω - (2 / ρ) * Ip ω +
        (2 * L ^ 2 / ρ ^ 2) * V k ω + (2 * L / ρ ^ 2) * G0D ω) ∂P) =
      (∫ ω, V k ω ∂P) + (5 / ρ ^ 2) * (∫ ω, Gp ω ∂P) - (2 / ρ) * (∫ ω, Ip ω ∂P) +
        (2 * L ^ 2 / ρ ^ 2) * (∫ ω, V k ω ∂P) + (2 * L / ρ ^ 2) * (∫ ω, G0D ω ∂P) := by
    have h1 := integral_add
      (((hint_Vk.add (hint_Gp.const_mul (5 / ρ ^ 2))).sub (hint_Ip.const_mul (2 / ρ))).add
        (hint_Vk.const_mul (2 * L ^ 2 / ρ ^ 2)))
      (hint_G0D.const_mul (2 * L / ρ ^ 2))
    have h2 := integral_add
      ((hint_Vk.add (hint_Gp.const_mul (5 / ρ ^ 2))).sub (hint_Ip.const_mul (2 / ρ)))
      (hint_Vk.const_mul (2 * L ^ 2 / ρ ^ 2))
    have h3 := integral_sub
      (hint_Vk.add (hint_Gp.const_mul (5 / ρ ^ 2))) (hint_Ip.const_mul (2 / ρ))
    have h4 := integral_add hint_Vk (hint_Gp.const_mul (5 / ρ ^ 2))
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have hGp_bound : (5 / ρ ^ 2) * (∫ ω, Gp ω ∂P) ≤ 5 * cSq / ρ ^ 2 := by
    have hb := expected_grad_proj_sq_le hRM hFC hcom hLip hstep θ₀ hξ k
    calc (5 / ρ ^ 2) * (∫ ω, Gp ω ∂P) ≤ (5 / ρ ^ 2) * cSq :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 5 * cSq / ρ ^ 2 := by ring
  have hIp_int : ∫ ω, Ip ω ∂P =
      ∫ ω, ⟪(n : ℝ)⁻¹ • ∑ i : Fin n,
          g i (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)),
        Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar⟫ ∂P := by
    rw [integral_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ ⟪g i (Optimization.convexProj C x), Optimization.convexProj C x - θstar⟫) k]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [real_inner_smul_left, sum_inner]
  have hIp_lower : (μ / 2) * (∫ ω, V k ω ∂P) ≤ ∫ ω, Ip ω ∂P := by
    rw [hIp_int, ← integral_const_mul]
    refine integral_mono (hint_Vk.const_mul (μ / 2)) ?_ fun ω ↦ ?_
    · exact integrable_comp_spdIterate step θ₀ hξ
        (fun x ↦ ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, g i (Optimization.convexProj C x),
          Optimization.convexProj C x - θstar⟫) k
    · have hp_mem := Optimization.convexProj_mem hCne hCcl hCconv (spdIterate step θ₀ ξ k ω)
      have hsc := hSC_ineq _ hp_mem
      have hgap_nn : 0 ≤ finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
          finiteSumAvg f θstar := sub_nonneg.mpr (hθstar_min hp_mem)
      dsimp only [V]; linarith
  have hIp_bound : (μ / ρ) * (∫ ω, V k ω ∂P) ≤ (2 / ρ) * (∫ ω, Ip ω ∂P) := by
    have hmul := mul_le_mul_of_nonneg_left hIp_lower (by positivity : 0 ≤ 2 / ρ)
    have hid : (2 / ρ) * ((μ / 2) * (∫ ω, V k ω ∂P)) = (μ / ρ) * (∫ ω, V k ω ∂P) := by
      field_simp [hρ.ne']
    rwa [hid] at hmul
  have hVk_bound : (2 * L ^ 2 / ρ ^ 2) * (∫ ω, V k ω ∂P) ≤ 2 * L ^ 2 * rSq / ρ ^ 2 := by
    have hb := expected_proj_dist_sq_le hRM hFC hcom hLip hstep θ₀ hξ k
    calc (2 * L ^ 2 / ρ ^ 2) * (∫ ω, V k ω ∂P) ≤ (2 * L ^ 2 / ρ ^ 2) * rSq :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * L ^ 2 * rSq / ρ ^ 2 := by ring
  have hG0D_bound : (2 * L / ρ ^ 2) * (∫ ω, G0D ω ∂P) ≤
      2 * L * Real.sqrt Gsq * Real.sqrt rSq / ρ ^ 2 := by
    have hsep := integral_mul_comp_spdIterate_succ step θ₀ hξ
      (fun i ↦ ‖g i θstar‖) (fun x ↦ ‖Optimization.convexProj C x - θstar‖) k
    have hg0_avg : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i θstar‖ ≤ Real.sqrt Gsq :=
      fin_avg_le_sqrt_of_avg_sq_le (fun _ ↦ norm_nonneg _) (sqGradAtMinAvg_def g θstar).symm.le
    have hD_avg : ∫ ω, D ω ∂P ≤ Real.sqrt rSq :=
      integral_norm_le_sqrt_of_integral_norm_sq_le hint_D hint_Vk
        (expected_proj_dist_sq_le hRM hFC hcom hLip hstep θ₀ hξ k)
    have hprod : (∫ ω, G0D ω ∂P) ≤ Real.sqrt Gsq * Real.sqrt rSq := by
      rw [hsep]
      exact mul_le_mul hg0_avg hD_avg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
    have hL : 0 ≤ L := ((hasUniformLipschitzGrad_iff.mp hLip) ⟨0, hξ.pos⟩).nonneg
    calc (2 * L / ρ ^ 2) * (∫ ω, G0D ω ∂P)
        ≤ (2 * L / ρ ^ 2) * (Real.sqrt Gsq * Real.sqrt rSq) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * L * Real.sqrt Gsq * Real.sqrt rSq / ρ ^ 2 := by ring
  have hVk_nn : 0 ≤ ∫ ω, V k ω ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hcontr : (1 - μ / ρ) * (∫ ω, V k ω ∂P) ≤ (1 + μ / ρ)⁻¹ * (∫ ω, V k ω ∂P) := by
    have h1x : 0 < 1 + μ / ρ := by linarith [div_pos hμ hρ]
    have hinv : 1 - μ / ρ ≤ (1 + μ / ρ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1x]
      nlinarith [sq_nonneg (μ / ρ)]
    exact mul_le_mul_of_nonneg_right hinv hVk_nn
  have hcombine :
      (∫ ω, V k ω ∂P) + 5 * cSq / ρ ^ 2 - (μ / ρ) * (∫ ω, V k ω ∂P) +
        2 * L ^ 2 * rSq / ρ ^ 2 + 2 * L * Real.sqrt Gsq * Real.sqrt rSq / ρ ^ 2 =
      (1 - μ / ρ) * (∫ ω, V k ω ∂P) + finiteParaConstM L Gsq rSq cSq / ρ ^ 2 := by
    rw [finiteParaConstM_def]; ring
  linarith

/-- **Theorem 2 (`main.tex` `\label{finite_para}`)**: under Assumptions `\ref{rm_cond}`,
`\ref{conv_FC}`, `\ref{conv_com}`, `\ref{lsmooth}`, and `\ref{strong_conv}`, there exists
`k₀ : ℕ` with `0 < k₀` such that for all `k : ℕ`,
`δ_k ≤ (2 m (1 + μ / ρ₁) / (μ ρ₁)) k^(-γ) + (1 + μ / ρ₁)^(-phiRate γ k) (δ_0 + A)`. -/
theorem expected_proj_dist_sq_bound [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L μ : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    (hSC : IsStronglyConvexAtMin C (finiteSumAvg f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i x) (constrainedMin hFC) μ)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling P ξ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ,
      let θstar := constrainedMin hFC
      let Gsq := sqGradAtMinAvg g θstar
      let rSq := iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2)
      let cSq := gradSqBoundConst L Gsq rSq
      let m := finiteParaConstM L Gsq rSq cSq
      let δ₀ := ‖Optimization.convexProj C θ₀ - θstar‖ ^ 2
      ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2 ∂P ≤
        (2 * m * (1 + μ / ρ₁) / (μ * ρ₁)) * (k : ℝ) ^ (-γ) +
          (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + finiteParaConstA ρ₁ γ μ m k₀) := by
  rcases isRobbinsMonroPenalty_iff.mp hRM with ⟨hρ₁, hγ0, hγ1⟩
  have hμ : 0 < μ := (isStronglyConvexAtMin_iff.mp hSC).1
  have hL : 0 ≤ L := ((hasUniformLipschitzGrad_iff.mp hLip) ⟨0, hξ.pos⟩).nonneg
  set θstar : E := constrainedMin hFC
  set Gsq : ℝ := sqGradAtMinAvg g θstar
  set rSq : ℝ := iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2)
  set m : ℝ := finiteParaConstM L Gsq rSq (gradSqBoundConst L Gsq rSq)
  have hm_nn : 0 ≤ m := finiteParaConstM_problem_nonneg ρ₁ hγ0 hL g θstar _ (sq_nonneg _)
  let y : ℕ → ℝ := fun k ↦
    ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2 ∂P
  have hrec : ∀ k : ℕ, 1 ≤ k →
      y k ≤ (1 + (μ / ρ₁) * (k : ℝ) ^ (-γ))⁻¹ * y (k - 1) +
        (m / ρ₁ ^ 2) * (k : ℝ) ^ (-(2 * γ)) := by
    intro k hk
    cases k with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have hstep_c := expected_proj_dist_sq_contraction_le hRM hFC hcom hLip hSC hstep θ₀ hξ j
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      have hb_eq : μ / penaltySchedule ρ₁ γ (j + 1) = (μ / ρ₁) * ((j + 1 : ℕ) : ℝ) ^ (-γ) := by
        rw [penaltySchedule_apply, Real.rpow_neg hj_pos.le]; ring
      have ha_eq : m / (penaltySchedule ρ₁ γ (j + 1)) ^ 2 =
          (m / ρ₁ ^ 2) * ((j + 1 : ℕ) : ℝ) ^ (-(2 * γ)) := by
        rw [penaltySchedule_apply, mul_pow, Real.rpow_neg hj_pos.le,
          ← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) ^ γ) 2, ← Real.rpow_mul hj_pos.le,
          show (2 : ℝ) * γ = γ * (2 : ℕ) by norm_num [mul_comm]]; ring
      rwa [hb_eq, ha_eq] at hstep_c
  obtain ⟨k₀, hk₀, hbound⟩ := toulis_rec_bound_param hγ0 hγ1 (by positivity) (div_pos hμ hρ₁)
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hrec
  refine ⟨k₀, hk₀, fun k ↦ ?_⟩
  have hk := hbound k
  have hcoeff1 : 2 * ((m / ρ₁ ^ 2) * (1 + μ / ρ₁) / (μ / ρ₁)) =
      2 * m * (1 + μ / ρ₁) / (μ * ρ₁) := by field_simp [hρ₁.ne', hμ.ne']
  have hcoeff2 : (1 + μ / ρ₁) ^ k₀ *
      ((m / ρ₁ ^ 2) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(2 * γ))) =
      finiteParaConstA ρ₁ γ μ m k₀ := by rw [finiteParaConstA_def, invTwoGammaSum_def]; ring
  rw [hcoeff1, hcoeff2] at hk
  simpa only [spdIterate_zero_apply, integral_const, probReal_univ, one_smul] using hk

end FiniteParaBound

/-! ### Finite-sample objective error bound (`Theorem \ref{finite_F}`) -/

section FiniteObjBound

variable {Ω E : Type*}

/-- Constant `B := (μ c^2 + 2 L m (1 + μ / ρ₁)) / (μ ρ₁)` from `main.tex` Theorem
`\ref{finite_F}` (line 303). -/
noncomputable def finiteObjConstB (ρ₁ μ L cSq m : ℝ) : ℝ :=
  (μ * cSq + 2 * L * m * (1 + μ / ρ₁)) / (μ * ρ₁)

/-- Definitional formula for `finiteObjConstB`. -/
theorem finiteObjConstB_def (ρ₁ μ L cSq m : ℝ) :
    finiteObjConstB ρ₁ μ L cSq m = (μ * cSq + 2 * L * m * (1 + μ / ρ₁)) / (μ * ρ₁) := (rfl)

/-- Nonnegativity of `finiteObjConstB ρ₁ μ L cSq m`. -/
theorem finiteObjConstB_nonneg {ρ₁ μ L cSq m : ℝ} (hρ₁ : 0 < ρ₁) (hμ : 0 < μ)
    (hL : 0 ≤ L) (hc : 0 ≤ cSq) (hm : 0 ≤ m) :
    0 ≤ finiteObjConstB ρ₁ μ L cSq m := by
  rw [finiteObjConstB_def]; positivity

/-- Pointwise single-step component objective gap bound (`main.tex` lines 888–906). -/
private lemma pointwise_component_gap_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ L : ℝ} (hρ : 0 < ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {θstar : E} (hθstar : θstar ∈ C) {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    {θPrev θ : E} (hθ : θ = Optimization.convexProj C θPrev - ρ⁻¹ • g θ) :
    φ (Optimization.convexProj C θPrev) - φ θstar ≤
      L * ‖Optimization.convexProj C θPrev - θstar‖ ^ 2 +
        ‖g θstar‖ * ‖Optimization.convexProj C θPrev - θstar‖ +
        ρ⁻¹ * ‖g (Optimization.convexProj C θPrev)‖ ^ 2 := by
  set pPrev := Optimization.convexProj C θPrev
  set p := Optimization.convexProj C θ
  have hrec := proj_norm_sub_sq_step_le hρ hCne hCcl hCconv hθstar hφ_conv hLip.hasFDerivAt hθ
  have hprog_a : ‖g θ‖ ≤ ‖g pPrev‖ :=
    grad_norm_le_of_implicit_prox hρ hφ_conv hLip.hasFDerivAt hθ
  have hproj_lip : ‖p - pPrev‖ ≤ ‖θ - pPrev‖ := by
    have h1 := (Optimization.lipschitzWith_one_convexProj hCne hCcl hCconv).dist_le_mul θ pPrev
    rw [Optimization.convexProj_idem hCne hCcl hCconv θPrev] at h1
    simpa [p, pPrev, dist_eq_norm] using h1
  have hpPrev_sub : θ - pPrev = -(ρ⁻¹ • g θ) := by
    calc θ - pPrev = θ - (θ + ρ⁻¹ • g θ) := by rw [← sub_eq_iff_eq_add.mp hθ.symm]
      _ = -(ρ⁻¹ • g θ) := by abel
  have hdiff_p : ‖p - pPrev‖ ≤ ρ⁻¹ * ‖g pPrev‖ := by
    calc ‖p - pPrev‖ ≤ ‖θ - pPrev‖ := hproj_lip
      _ = ρ⁻¹ * ‖g θ‖ := by
          rw [hpPrev_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      _ ≤ ρ⁻¹ * ‖g pPrev‖ := mul_le_mul_of_nonneg_left hprog_a (inv_nonneg.mpr hρ.le)
  have hsq_diff : ‖pPrev - θstar‖ ^ 2 - ‖p - θstar‖ ^ 2 ≤ 2 * ‖p - pPrev‖ * ‖pPrev - θstar‖ := by
    have hexp : ‖p - θstar‖ ^ 2 =
        ‖p - pPrev‖ ^ 2 + 2 * ⟪p - pPrev, pPrev - θstar⟫ + ‖pPrev - θstar‖ ^ 2 := by
      rw [show p - θstar = (p - pPrev) + (pPrev - θstar) by abel, norm_add_sq_real]
    have hcs : -⟪p - pPrev, pPrev - θstar⟫ ≤ ‖p - pPrev‖ * ‖pPrev - θstar‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-(p - pPrev)) (pPrev - θstar)).trans_eq (by rw [norm_neg])
    linarith [sq_nonneg ‖p - pPrev‖]
  have hscaled : (2 / ρ) * (φ pPrev - φ θstar) ≤
      (2 / ρ) * (‖g pPrev‖ * ‖pPrev - θstar‖ + ρ⁻¹ * ‖g pPrev‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hdiff_p (norm_nonneg (pPrev - θstar))
    have hid : 2 * (ρ⁻¹ * ‖g pPrev‖) * ‖pPrev - θstar‖ + (2 / ρ ^ 2) * ‖g pPrev‖ ^ 2 =
        (2 / ρ) * (‖g pPrev‖ * ‖pPrev - θstar‖ + ρ⁻¹ * ‖g pPrev‖ ^ 2) := by field_simp [hρ.ne']
    linarith
  have hgap1 : φ pPrev - φ θstar ≤ ‖g pPrev‖ * ‖pPrev - θstar‖ + ρ⁻¹ * ‖g pPrev‖ ^ 2 :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < 2 / ρ)).mp hscaled
  have hg_tri : ‖g pPrev‖ ≤ L * ‖pPrev - θstar‖ + ‖g θstar‖ := by
    have h1 := norm_add_le (g pPrev - g θstar) (g θstar)
    rw [sub_add_cancel] at h1
    linarith [hLip.lipschitz pPrev θstar]
  have hmul_tri : ‖g pPrev‖ * ‖pPrev - θstar‖ ≤
      L * ‖pPrev - θstar‖ ^ 2 + ‖g θstar‖ * ‖pPrev - θstar‖ := by
    have h1 := mul_le_mul_of_nonneg_right hg_tri (norm_nonneg (pPrev - θstar))
    linarith [show (L * ‖pPrev - θstar‖ + ‖g θstar‖) * ‖pPrev - θstar‖ =
        L * ‖pPrev - θstar‖ ^ 2 + ‖g θstar‖ * ‖pPrev - θstar‖ by ring]
  linarith

/-- **Single-step objective gap inequality (`main.tex` lines 921–928)**:
`ζ_k ≤ L * δ_k + Real.sqrt Gsq * Real.sqrt δ_k + cSq / penaltySchedule ρ₁ γ (k + 1)`. -/
theorem expected_obj_gap_le_dist_sq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling P ξ) (k : ℕ) :
    ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        finiteSumAvg f (constrainedMin hFC)) ∂P ≤
      L * (∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
          constrainedMin hFC‖ ^ 2 ∂P) +
        Real.sqrt (sqGradAtMinAvg g (constrainedMin hFC)) *
          Real.sqrt (∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
            constrainedMin hFC‖ ^ 2 ∂P) +
        gradSqBoundConst L (sqGradAtMinAvg g (constrainedMin hFC))
            (iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g (constrainedMin hFC))
              (‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2)) /
          penaltySchedule ρ₁ γ (k + 1) := by
  rcases isConvexCoerciveProblem_iff.mp hFC with ⟨hCne, hCcl, hCconv, _, _, _⟩
  set θstar : E := constrainedMin hFC
  set ρ : ℝ := penaltySchedule ρ₁ γ (k + 1)
  have hρ : 0 < ρ := penaltySchedule_pos (isRobbinsMonroPenalty_iff.mp hRM).1 (Nat.succ_pos k)
  set Gsq : ℝ := sqGradAtMinAvg g θstar
  set cSq : ℝ := gradSqBoundConst L Gsq
    (iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2))
  let gap : Ω → ℝ := fun ω ↦
    f (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) - f (ξ (k + 1) ω) θstar
  let V : Ω → ℝ := fun ω ↦ ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2
  let D : Ω → ℝ := fun ω ↦ ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖
  let G0D : Ω → ℝ := fun ω ↦ ‖g (ξ (k + 1) ω) θstar‖ * D ω
  let Gp : Ω → ℝ := fun ω ↦
    ‖g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2
  have hpt : ∀ ω : Ω, gap ω ≤ L * V ω + G0D ω + ρ⁻¹ * Gp ω := by
    intro ω
    have hrec_step : spdIterate step θ₀ ξ (k + 1) ω =
        Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
          ρ⁻¹ • g (ξ (k + 1) ω) (spdIterate step θ₀ ξ (k + 1) ω) := by
      rw [spdIterate_succ_apply]; exact hstep k (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω)
    exact pointwise_component_gap_le hρ hCne hCcl hCconv (constrainedMin_mem hFC)
      ((hasConvexDiffComponents_iff.mp hcom).2 (ξ (k + 1) ω)).1
      ((hasUniformLipschitzGrad_iff.mp hLip) (ξ (k + 1) ω)) hrec_step
  have hint_gap : Integrable gap P :=
    integrable_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ f i (Optimization.convexProj C x) - f i θstar) k
  have hint_V : Integrable V P :=
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) k
  have hint_D : Integrable D P :=
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖) k
  have hint_G0D : Integrable G0D P :=
    integrable_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ ‖g i θstar‖ * ‖Optimization.convexProj C x - θstar‖) k
  have hint_Gp : Integrable Gp P :=
    integrable_comp_spdIterate_succ step θ₀ hξ (fun x i ↦ ‖g i (Optimization.convexProj C x)‖ ^ 2) k
  have hint_mono :=
    integral_mono hint_gap (((hint_V.const_mul L).add hint_G0D).add (hint_Gp.const_mul ρ⁻¹)) hpt
  simp only [Pi.add_apply] at hint_mono
  have hint_lin : (∫ ω, (L * V ω + G0D ω + ρ⁻¹ * Gp ω) ∂P) =
      L * (∫ ω, V ω ∂P) + (∫ ω, G0D ω ∂P) + ρ⁻¹ * (∫ ω, Gp ω ∂P) := by
    have h1 := integral_add ((hint_V.const_mul L).add hint_G0D) (hint_Gp.const_mul ρ⁻¹)
    have h2 := integral_add (hint_V.const_mul L) hint_G0D
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
  have hgap_int : ∫ ω, gap ω ∂P =
      ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        finiteSumAvg f θstar) ∂P := by
    rw [integral_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ f i (Optimization.convexProj C x) - f i θstar) k]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_sub_distrib, mul_sub, finiteSumAvg_apply]
  have hG0D_bound : ∫ ω, G0D ω ∂P ≤ Real.sqrt Gsq * Real.sqrt (∫ ω, V ω ∂P) := by
    have hsep := integral_mul_comp_spdIterate_succ step θ₀ hξ
      (fun i ↦ ‖g i θstar‖) (fun x ↦ ‖Optimization.convexProj C x - θstar‖) k
    have hg0_avg : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i θstar‖ ≤ Real.sqrt Gsq :=
      fin_avg_le_sqrt_of_avg_sq_le (fun _ ↦ norm_nonneg _) (sqGradAtMinAvg_def g θstar).symm.le
    have hD_avg : ∫ ω, D ω ∂P ≤ Real.sqrt (∫ ω, V ω ∂P) :=
      integral_norm_le_sqrt_of_integral_norm_sq_le hint_D hint_V le_rfl
    rw [hsep]
    exact mul_le_mul hg0_avg hD_avg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
  have hGp_bound : ρ⁻¹ * (∫ ω, Gp ω ∂P) ≤ cSq / ρ := by
    have hb := expected_grad_proj_sq_le hRM hFC hcom hLip hstep θ₀ hξ k
    calc ρ⁻¹ * (∫ ω, Gp ω ∂P) ≤ ρ⁻¹ * cSq := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = cSq / ρ := by ring
  linarith

/-- **Theorem 3 (`main.tex` `\label{finite_F}`)**: under Assumptions `\ref{rm_cond}`,
`\ref{conv_FC}`, `\ref{conv_com}`, `\ref{lsmooth}`, and `\ref{strong_conv}`, there exists
`k₀ : ℕ` with `0 < k₀` such that for all `k : ℕ` with `1 ≤ k`,
`ζ_k ≤ G √(2 m (1 + μ / ρ₁) / (μ ρ₁)) k^(-γ/2) + G (1 + μ / ρ₁)^(-phiRate γ k / 2) √(δ_0 + A) +`
`B k^(-γ) + L (1 + μ / ρ₁)^(-phiRate γ k) (δ_0 + A)`. -/
theorem expected_obj_gap_bound [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L μ : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    (hSC : IsStronglyConvexAtMin C (finiteSumAvg f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i x) (constrainedMin hFC) μ)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling P ξ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, 1 ≤ k →
      let θstar := constrainedMin hFC
      let Gsq := sqGradAtMinAvg g θstar
      let rSq := iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2)
      let cSq := gradSqBoundConst L Gsq rSq
      let m := finiteParaConstM L Gsq rSq cSq
      let δ₀ := ‖Optimization.convexProj C θ₀ - θstar‖ ^ 2
      let A := finiteParaConstA ρ₁ γ μ m k₀
      let B := finiteObjConstB ρ₁ μ L cSq m
      ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
          finiteSumAvg f θstar) ∂P ≤
        Real.sqrt Gsq * Real.sqrt (2 * m * (1 + μ / ρ₁) / (μ * ρ₁)) * (k : ℝ) ^ (-(γ / 2)) +
          Real.sqrt Gsq * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt (δ₀ + A) +
          B * (k : ℝ) ^ (-γ) +
          L * (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A) := by
  rcases isRobbinsMonroPenalty_iff.mp hRM with ⟨hρ₁, hγ0, _⟩
  have hμ : 0 < μ := (isStronglyConvexAtMin_iff.mp hSC).1
  have hL : 0 ≤ L := ((hasUniformLipschitzGrad_iff.mp hLip) ⟨0, hξ.pos⟩).nonneg
  obtain ⟨k₀, hk₀, hpara⟩ := expected_proj_dist_sq_bound hRM hFC hcom hLip hSC hstep θ₀ hξ
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  set θstar : E := constrainedMin hFC
  set Gsq : ℝ := sqGradAtMinAvg g θstar
  set rSq : ℝ := iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2)
  set cSq : ℝ := gradSqBoundConst L Gsq rSq
  set m : ℝ := finiteParaConstM L Gsq rSq cSq
  set δ₀ : ℝ := ‖Optimization.convexProj C θ₀ - θstar‖ ^ 2
  set A : ℝ := finiteParaConstA ρ₁ γ μ m k₀
  set B : ℝ := finiteObjConstB ρ₁ μ L cSq m
  set C₁ : ℝ := 2 * m * (1 + μ / ρ₁) / (μ * ρ₁)
  set δk : ℝ := ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2 ∂P
  have hcSq_nn : 0 ≤ cSq := gradSqBoundConst_nonneg (sqGradAtMinAvg_nonneg g θstar)
    (iterSqBoundConst_nonneg hγ0 (sqGradAtMinAvg_nonneg g θstar) (sq_nonneg _))
  have hm_nn : 0 ≤ m := finiteParaConstM_problem_nonneg ρ₁ hγ0 hL g θstar _ (sq_nonneg _)
  have hA_nn : 0 ≤ A := finiteParaConstA_nonneg hρ₁ hγ0 hμ.le hm_nn k₀
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb1_pos : 0 < 1 + μ / ρ₁ := by linarith [div_pos hμ hρ₁]
  have hδk_le : δk ≤ C₁ * (k : ℝ) ^ (-γ) + (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A) := hpara k
  have hsqrt_δk : Real.sqrt δk ≤
      Real.sqrt C₁ * (k : ℝ) ^ (-(γ / 2)) +
        (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt (δ₀ + A) := by
    have h1 := Real.sqrt_le_sqrt hδk_le
    have h2 := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ C₁ * (k : ℝ) ^ (-γ))
      (by positivity : 0 ≤ (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A))
    have ht1 : Real.sqrt (C₁ * (k : ℝ) ^ (-γ)) = Real.sqrt C₁ * (k : ℝ) ^ (-(γ / 2)) := by
      rw [Real.sqrt_mul hC₁_nn, Real.sqrt_eq_rpow ((k : ℝ) ^ (-γ)), ← Real.rpow_mul hk_pos.le,
        show (-γ) * (1 / 2 : ℝ) = -(γ / 2) by ring]
    have ht2 : Real.sqrt ((1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A)) =
        (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt (δ₀ + A) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((1 + μ / ρ₁) ^ (-phiRate γ k)),
        ← Real.rpow_mul hb1_pos.le, show (-phiRate γ k) * (1 / 2 : ℝ) = -(phiRate γ k / 2) by ring]
    linarith
  have hpen_le : cSq / penaltySchedule ρ₁ γ (k + 1) ≤ (cSq / ρ₁) * (k : ℝ) ^ (-γ) := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow_le : ((k + 1 : ℕ) : ℝ) ^ (-γ) ≤ (k : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by push_cast; linarith) (by linarith)
    have heq : cSq / penaltySchedule ρ₁ γ (k + 1) = (cSq / ρ₁) * ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
      rw [penaltySchedule_apply, Real.rpow_neg hk1_pos.le]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hrpow_le (div_nonneg hcSq_nn hρ₁.le)
  have hstep1 :
      ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        finiteSumAvg f θstar) ∂P ≤
      L * δk + Real.sqrt Gsq * Real.sqrt δk + cSq / penaltySchedule ρ₁ γ (k + 1) :=
    expected_obj_gap_le_dist_sq hRM hFC hcom hLip hstep θ₀ hξ k
  have hmul_L := mul_le_mul_of_nonneg_left hδk_le hL
  have hmul_G := mul_le_mul_of_nonneg_left hsqrt_δk (Real.sqrt_nonneg Gsq)
  have hB_eq : L * C₁ + cSq / ρ₁ = B := by
    simp only [B, C₁, finiteObjConstB_def]; field_simp [hρ₁.ne', hμ.ne']; ring
  change ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
      finiteSumAvg f θstar) ∂P ≤
    Real.sqrt Gsq * Real.sqrt C₁ * (k : ℝ) ^ (-(γ / 2)) +
      Real.sqrt Gsq * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt (δ₀ + A) +
      B * (k : ℝ) ^ (-γ) +
      L * (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A)
  linarith [show L * (C₁ * (k : ℝ) ^ (-γ) + (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A)) +
      Real.sqrt Gsq * (Real.sqrt C₁ * (k : ℝ) ^ (-(γ / 2)) +
        (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt (δ₀ + A)) +
      (cSq / ρ₁) * (k : ℝ) ^ (-γ) =
      Real.sqrt Gsq * Real.sqrt C₁ * (k : ℝ) ^ (-(γ / 2)) +
        Real.sqrt Gsq * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt (δ₀ + A) +
        (L * C₁ + cSq / ρ₁) * (k : ℝ) ^ (-γ) +
        L * (1 + μ / ρ₁) ^ (-phiRate γ k) * (δ₀ + A) by ring,
    show (L * C₁ + cSq / ρ₁) * (k : ℝ) ^ (-γ) = B * (k : ℝ) ^ (-γ) by rw [hB_eq]]

end FiniteObjBound

/-! ### Asymptotic convergence rate corollaries (`Table \ref{cov_rates}`) -/

section AsymptoticRates

variable {Ω E : Type*}

/-- **Asymptotic parameter-error convergence rate (`main.tex` Table `\ref{cov_rates}`, row 1)**:
`𝔼[‖P_C(θ_k) - θ_*‖^2]` is `O(k^(-γ))` for `1 / 2 < γ < 1` and
`O(k^(-min 1 (log (1 + μ / ρ₁))))` for `γ = 1`. -/
theorem isBigO_expected_proj_dist_sq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L μ : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    (hSC : IsStronglyConvexAtMin C (finiteSumAvg f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i x) (constrainedMin hFC) μ)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling P ξ) :
    (fun k : ℕ ↦
      ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - constrainedMin hFC‖ ^ 2 ∂P)
      =O[atTop]
    fun k : ℕ ↦ (k : ℝ) ^ (if γ < 1 then -γ else -min 1 (Real.log (1 + μ / ρ₁))) := by
  rcases isRobbinsMonroPenalty_iff.mp hRM with ⟨hρ₁, _, hγ1⟩
  have hμ : 0 < μ := (isStronglyConvexAtMin_iff.mp hSC).1
  obtain ⟨k₀, _, hpara⟩ := expected_proj_dist_sq_bound hRM hFC hcom hLip hSC hstep θ₀ hξ
  set θstar : E := constrainedMin hFC
  set Gsq : ℝ := sqGradAtMinAvg g θstar
  set rSq : ℝ := iterSqBoundConst ρ₁ γ L Gsq (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2)
  set m : ℝ := finiteParaConstM L Gsq rSq (gradSqBoundConst L Gsq rSq)
  set C₁ : ℝ := 2 * m * (1 + μ / ρ₁) / (μ * ρ₁)
  set C₂ : ℝ := ‖Optimization.convexProj C θ₀ - θstar‖ ^ 2 + finiteParaConstA ρ₁ γ μ m k₀
  have hdom :
      (fun k : ℕ ↦ ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2 ∂P)
        =O[atTop]
      fun k : ℕ ↦ C₁ * (k : ℝ) ^ (-γ) + C₂ * (1 + μ / ρ₁) ^ (-phiRate γ k) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_)
    have hnn : 0 ≤ ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle : ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2 ∂P ≤
        C₁ * (k : ℝ) ^ (-γ) + C₂ * (1 + μ / ρ₁) ^ (-phiRate γ k) := by
      simpa [C₁, C₂, mul_comm C₂] using hpara k
    rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
    exact hle
  exact hdom.trans (isBigO_rpow_neg_add_phiRate hγ1 (div_pos hμ hρ₁))

/-- **Asymptotic objective-gap convergence rate (`main.tex` Table `\ref{cov_rates}`, row 2)**:
`𝔼[F(P_C(θ_k)) - F(θ_*)]` is `O(k^(-γ/2))` for `1 / 2 < γ < 1` and
`O(k^(-min (1/2) (1/2 * log (1 + μ / ρ₁))))` for `γ = 1`. -/
theorem isBigO_expected_obj_gap [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L μ : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    (hSC : IsStronglyConvexAtMin C (finiteSumAvg f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i x) (constrainedMin hFC) μ)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling P ξ) :
    (fun k : ℕ ↦
      ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        finiteSumAvg f (constrainedMin hFC)) ∂P)
      =O[atTop]
    fun k : ℕ ↦ (k : ℝ) ^
      (if γ < 1 then -(γ / 2) else -min (1 / 2 : ℝ) (1 / 2 * Real.log (1 + μ / ρ₁))) := by
  rcases isRobbinsMonroPenalty_iff.mp hRM with ⟨hρ₁, hγ0, hγ1⟩
  rcases isConvexCoerciveProblem_iff.mp hFC with ⟨hCne, hCcl, hCconv, _, _, _⟩
  have hμ : 0 < μ := (isStronglyConvexAtMin_iff.mp hSC).1
  obtain ⟨k₀, _, hobj⟩ := expected_obj_gap_bound hRM hFC hcom hLip hSC hstep θ₀ hξ
  let Gsq : ℝ := sqGradAtMinAvg g (constrainedMin hFC)
  let rSq : ℝ := iterSqBoundConst ρ₁ γ L Gsq
    (‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2)
  let cSq : ℝ := gradSqBoundConst L Gsq rSq
  let m : ℝ := finiteParaConstM L Gsq rSq cSq
  let off : ℝ := ‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2 +
    finiteParaConstA ρ₁ γ μ m k₀
  have hdom :
      (fun k : ℕ ↦
        ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
          finiteSumAvg f (constrainedMin hFC)) ∂P)
        =O[atTop]
      fun k : ℕ ↦
        (Real.sqrt Gsq * Real.sqrt (2 * m * (1 + μ / ρ₁) / (μ * ρ₁))) * (k : ℝ) ^ (-(γ / 2)) +
        (Real.sqrt Gsq * Real.sqrt off) * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) +
        finiteObjConstB ρ₁ μ L cSq m * (k : ℝ) ^ (-γ) +
        (L * off) * (1 + μ / ρ₁) ^ (-phiRate γ k) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnn : 0 ≤
        ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
          finiteSumAvg f (constrainedMin hFC)) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr ((isMinOn_constrainedMin hFC)
        (Optimization.convexProj_mem hCne hCcl hCconv (spdIterate step θ₀ ξ k ω)))
    have hle :
        ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
          finiteSumAvg f (constrainedMin hFC)) ∂P ≤
        (Real.sqrt Gsq * Real.sqrt (2 * m * (1 + μ / ρ₁) / (μ * ρ₁))) * (k : ℝ) ^ (-(γ / 2)) +
        (Real.sqrt Gsq * Real.sqrt off) * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) +
        finiteObjConstB ρ₁ μ L cSq m * (k : ℝ) ^ (-γ) +
        (L * off) * (1 + μ / ρ₁) ^ (-phiRate γ k) := by
      have h1 := hobj k hk
      dsimp only at h1
      linarith [show Real.sqrt Gsq * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) * Real.sqrt off =
          (Real.sqrt Gsq * Real.sqrt off) * (1 + μ / ρ₁) ^ (-(phiRate γ k / 2)) by ring,
        show L * (1 + μ / ρ₁) ^ (-phiRate γ k) * off =
          (L * off) * (1 + μ / ρ₁) ^ (-phiRate γ k) by ring]
    rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
    exact hle
  exact hdom.trans (isBigO_rpow_neg_half_add_phiRate (by linarith) hγ1 (div_pos hμ hρ₁))

end AsymptoticRates

/-! ### Mini-batch without-replacement transfer (`Algorithm \ref{stoalgo}`, line 324) -/

section MiniBatchTransfer

variable {E : Type*}

/-- Mini-batch average objective `b⁻¹ * ∑ i ∈ I, f i θ` over a batch `I : Finset (Fin n)` of
size `b` (`main.tex` Algorithm `\ref{stoalgo}`, line 159). -/
noncomputable def miniBatchLoss {n b : ℕ} (f : Fin n → E → ℝ)
    (I : Finset (Fin n)) (θ : E) : ℝ :=
  (b : ℝ)⁻¹ * ∑ i ∈ I, f i θ

/-- Definitional formula for `miniBatchLoss`. -/
theorem miniBatchLoss_def {n b : ℕ} (f : Fin n → E → ℝ)
    (I : Finset (Fin n)) (θ : E) :
    miniBatchLoss (b := b) f I θ = (b : ℝ)⁻¹ * ∑ i ∈ I, f i θ := (rfl)

/-- Evaluation formula for `miniBatchLoss`. -/
@[simp, grind =]
theorem miniBatchLoss_apply {n b : ℕ} (f : Fin n → E → ℝ)
    (I : Finset (Fin n)) (θ : E) :
    miniBatchLoss (b := b) f I θ = (b : ℝ)⁻¹ * ∑ i ∈ I, f i θ := (rfl)

/-- Mini-batch average gradient `b⁻¹ • ∑ i ∈ I, g i θ` over a batch `I : Finset (Fin n)` of
size `b` (`main.tex` line 324). -/
noncomputable def miniBatchGrad [AddCommMonoid E] [Module ℝ E] {n b : ℕ} (g : Fin n → E → E)
    (I : Finset (Fin n)) (θ : E) : E :=
  (b : ℝ)⁻¹ • ∑ i ∈ I, g i θ

/-- Definitional formula for `miniBatchGrad`. -/
theorem miniBatchGrad_def [AddCommMonoid E] [Module ℝ E] {n b : ℕ} (g : Fin n → E → E)
    (I : Finset (Fin n)) (θ : E) :
    miniBatchGrad (b := b) g I θ = (b : ℝ)⁻¹ • ∑ i ∈ I, g i θ := (rfl)

/-- Evaluation formula for `miniBatchGrad`. -/
@[simp, grind =]
theorem miniBatchGrad_apply [AddCommMonoid E] [Module ℝ E] {n b : ℕ} (g : Fin n → E → E)
    (I : Finset (Fin n)) (θ : E) :
    miniBatchGrad (b := b) g I θ = (b : ℝ)⁻¹ • ∑ i ∈ I, g i θ := (rfl)

/-- Canonical enumeration of all `Nat.choose n b` subsets of `Fin n` of cardinality `b`
(`main.tex` Algorithm `\ref{stoalgo}` line 158: without-replacement sampling of `b` indices). -/
noncomputable def batchSubsetEquiv (n b : ℕ) :
    Fin (Nat.choose n b) ≃
      {I : Finset (Fin n) // I ∈ (Finset.univ : Finset (Fin n)).powersetCard b} :=
  (Finset.equivFinOfCardEq (by simp [Finset.card_powersetCard])).symm

/-- Fréchet gradient of `miniBatchLoss f I` when each `f i` has gradient `g i`. -/
private lemma hasFDerivAt_miniBatchLoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hd : ∀ i : Fin n, ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (I : Finset (Fin n)) (x : E) :
    HasFDerivAt (miniBatchLoss (b := b) f I)
      (innerSL ℝ (miniBatchGrad (b := b) g I x)) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ I, f i z) (∑ i ∈ I, innerSL ℝ (g i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hd i x
  have hsmul : HasFDerivAt (fun z ↦ (b : ℝ)⁻¹ • ∑ i ∈ I, f i z)
      ((b : ℝ)⁻¹ • ∑ i ∈ I, innerSL ℝ (g i x)) x := hsum.const_smul (b : ℝ)⁻¹
  have heq : miniBatchLoss (b := b) f I = fun z ↦ (b : ℝ)⁻¹ • ∑ i ∈ I, f i z := by
    ext z; simp [smul_eq_mul]
  rw [heq]
  refine hsmul.congr_fderiv ?_
  ext v
  simp only [miniBatchGrad_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, sum_inner]

/-- Transfer of `HasConvexDiffComponents` to the family of all `Nat.choose n b` without-replacement
mini-batches of size `b` (`0 < b ≤ n`) (`main.tex` line 324). -/
theorem hasConvexDiffComponents_miniBatch [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hcom : HasConvexDiffComponents f g) :
    HasConvexDiffComponents
      (fun j : Fin (Nat.choose n b) ↦ miniBatchLoss (b := b) f (batchSubsetEquiv n b j).1)
      (fun j : Fin (Nat.choose n b) ↦ miniBatchGrad (b := b) g (batchSubsetEquiv n b j).1) := by
  have hc := (hasConvexDiffComponents_iff.mp hcom).2
  refine hasConvexDiffComponents_iff.mpr ⟨Nat.choose_pos hbn, fun j ↦ ?_⟩
  set I := (batchSubsetEquiv n b j).1
  refine ⟨⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩, fun x ↦
    hasFDerivAt_miniBatchLoss (fun i ↦ (hc i).2) I x⟩
  simp only [miniBatchLoss_apply, smul_eq_mul]
  have hsum : ∑ i ∈ I, f i (u • x + v • y) ≤ u * ∑ i ∈ I, f i x + v * ∑ i ∈ I, f i y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [smul_eq_mul] using (hc i).1.2 (mem_univ x) (mem_univ y) hu hv huv
  calc (b : ℝ)⁻¹ * ∑ i ∈ I, f i (u • x + v • y)
      ≤ (b : ℝ)⁻¹ * (u * ∑ i ∈ I, f i x + v * ∑ i ∈ I, f i y) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = u * ((b : ℝ)⁻¹ * ∑ i ∈ I, f i x) + v * ((b : ℝ)⁻¹ * ∑ i ∈ I, f i y) := by ring

/-- Transfer of `HasUniformLipschitzGrad L` with the exact same Lipschitz constant `L` to the
family of all `Nat.choose n b` without-replacement mini-batches of size `b` (`0 < b ≤ n`)
(`main.tex` line 324). -/
theorem hasUniformLipschitzGrad_miniBatch [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hLip : HasUniformLipschitzGrad L f g) :
    HasUniformLipschitzGrad L
      (fun j : Fin (Nat.choose n b) ↦ miniBatchLoss (b := b) f (batchSubsetEquiv n b j).1)
      (fun j : Fin (Nat.choose n b) ↦ miniBatchGrad (b := b) g (batchSubsetEquiv n b j).1) := by
  have hu := hasUniformLipschitzGrad_iff.mp hLip
  have hL : 0 ≤ L := (hu ⟨0, lt_of_lt_of_le hb hbn⟩).nonneg
  refine hasUniformLipschitzGrad_iff.mpr fun j ↦ ?_
  set I := (batchSubsetEquiv n b j).1
  have hI_card : I.card = b := (Finset.mem_powersetCard.mp (batchSubsetEquiv n b j).2).2
  refine ⟨hL, fun x ↦ hasFDerivAt_miniBatchLoss (fun i ↦ (hu i).hasFDerivAt) I x, fun x y ↦ ?_⟩
  simp only [miniBatchGrad_apply]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  calc (b : ℝ)⁻¹ * ‖∑ i ∈ I, (g i x - g i y)‖
      ≤ (b : ℝ)⁻¹ * ∑ i ∈ I, ‖g i x - g i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (b : ℝ)⁻¹ * ∑ _i ∈ I, (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hu i).lipschitz x y) (by positivity)
    _ = L * ‖x - y‖ := by
        have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        simp only [Finset.sum_const, hI_card, nsmul_eq_mul]; field_simp [hb_ne]

/-- Number of `b`-element subsets of `Fin n` containing a fixed index `i : Fin n` equals
`Nat.choose (n - 1) (b - 1)` for `1 ≤ b`. -/
private lemma card_powersetCard_filter_mem {n b : ℕ} (hb : 1 ≤ b) (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard b).filter (fun I ↦ i ∈ I)).card =
      Nat.choose (n - 1) (b - 1) := by
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard b).filter (fun I ↦ i ∈ I)).card =
        (((Finset.univ : Finset (Fin n)).erase i).powersetCard (b - 1)).card := by
    refine Finset.card_bij (fun I _ ↦ I.erase i) ?_ ?_ ?_
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hI_pow, hiI⟩
      rw [Finset.mem_powersetCard] at hI_pow ⊢
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
        by rw [Finset.card_erase_of_mem hiI, hI_pow.2]⟩
    · intro I₁ hI₁ I₂ hI₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hI₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hI₂).2, heq]
    · intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      have hiJ : i ∉ J := fun hi ↦ (Finset.mem_erase.mp (hJ.1 hi)).1 rfl
      refine ⟨insert i J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i J⟩, Finset.erase_insert hiJ⟩
      rw [Finset.card_insert_of_notMem hiJ, hJ.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Binomial absorption identity `Nat.choose (m + 1) (k + 1) * (k + 1) = (m + 1) * Nat.choose m k`.
-/
private lemma choose_succ_mul_succ :
    ∀ m k : ℕ, Nat.choose (m + 1) (k + 1) * (k + 1) = (m + 1) * Nat.choose m k
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | m + 1, 0 => by simp
  | m + 1, k + 1 => by
      rw [Nat.choose_succ_succ (m + 1) (k + 1)]
      have ih1 := choose_succ_mul_succ m k
      have ih2 := choose_succ_mul_succ m (k + 1)
      calc (Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2)) * (k + 1 + 1)
          = Nat.choose (m + 1) (k + 1) * (k + 1) + Nat.choose (m + 1) (k + 1) +
              Nat.choose (m + 1) (k + 2) * (k + 1 + 1) := by ring
        _ = (m + 1) * Nat.choose m k + Nat.choose (m + 1) (k + 1) +
              (m + 1) * Nat.choose m (k + 1) := by rw [ih1, ih2]
        _ = (m + 1) * (Nat.choose m k + Nat.choose m (k + 1)) +
              Nat.choose (m + 1) (k + 1) := by ring
        _ = (m + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) := by
              rw [← Nat.choose_succ_succ]
        _ = (m + 1 + 1) * Nat.choose (m + 1) (k + 1) := by ring

/-- Exact average preservation (`main.tex` line 324): the uniform average of `miniBatchLoss f I`
over all `Nat.choose n b` subsets `I ⊆ Fin n` of size `b` (`0 < b ≤ n`) equals `finiteSumAvg f`.
-/
theorem finiteSumAvg_miniBatch_eq {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (θ : E) :
    finiteSumAvg
        (fun j : Fin (Nat.choose n b) ↦ miniBatchLoss (b := b) f (batchSubsetEquiv n b j).1) θ =
      finiteSumAvg f θ := by
  have hn : 0 < n := lt_of_lt_of_le hb hbn
  rw [finiteSumAvg_apply, finiteSumAvg_apply]
  have hsum_eq :
      ∑ j : Fin (Nat.choose n b), miniBatchLoss (b := b) f (batchSubsetEquiv n b j).1 θ =
        (b : ℝ)⁻¹ * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard b, ∑ i ∈ I, f i θ := by
    rw [Equiv.sum_comp (batchSubsetEquiv n b)
      (fun s : {I : Finset (Fin n) // I ∈ (Finset.univ : Finset (Fin n)).powersetCard b} ↦
        miniBatchLoss (b := b) f s.1 θ),
      Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard b)
        (fun I ↦ miniBatchLoss (b := b) f I θ)]
    simp only [miniBatchLoss_apply, Finset.mul_sum]
  have hdouble :
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard b, ∑ i ∈ I, f i θ =
        (Nat.choose (n - 1) (b - 1) : ℝ) * ∑ i : Fin n, f i θ := by
    have h1 : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        ∑ i ∈ I, f i θ = ∑ i : Fin n, if i ∈ I then f i θ else 0 := fun I _ ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard b, ∑ i ∈ I, f i θ
        = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            ∑ i : Fin n, if i ∈ I then f i θ else 0 := Finset.sum_congr rfl h1
      _ = ∑ i : Fin n, ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            if i ∈ I then f i θ else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (Nat.choose (n - 1) (b - 1) : ℝ) * f i θ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_powersetCard_filter_mem hb i]
      _ = (Nat.choose (n - 1) (b - 1) : ℝ) * ∑ i : Fin n, f i θ := (Finset.mul_sum _ _ _).symm
  have hbinom_nat : Nat.choose n b * b = n * Nat.choose (n - 1) (b - 1) := by
    have hmul := choose_succ_mul_succ (n - 1) (b - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hb] at hmul
  have hbinom : (Nat.choose n b : ℝ) * (b : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (b - 1) : ℝ) := by
    exact_mod_cast hbinom_nat
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsub_ne : (Nat.choose (n - 1) (b - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le_sub_right hbn 1)).ne'
  rw [hsum_eq, hdouble]
  calc (Nat.choose n b : ℝ)⁻¹ *
        ((b : ℝ)⁻¹ * ((Nat.choose (n - 1) (b - 1) : ℝ) * ∑ i : Fin n, f i θ))
      = ((Nat.choose (n - 1) (b - 1) : ℝ) / ((Nat.choose n b : ℝ) * (b : ℝ))) *
          ∑ i : Fin n, f i θ := by ring
    _ = ((Nat.choose (n - 1) (b - 1) : ℝ) / ((n : ℝ) * (Nat.choose (n - 1) (b - 1) : ℝ))) *
          ∑ i : Fin n, f i θ := by rw [hbinom]
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ := by field_simp [hn_ne, hsub_ne]

end MiniBatchTransfer

end Papers.arxiv_2210_12277
