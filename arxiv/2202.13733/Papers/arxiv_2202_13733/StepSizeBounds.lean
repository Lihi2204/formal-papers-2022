module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v1),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13733.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Directional Residual Bounds, Stopping Times, and Complexity Scaling

Spectral coordinate trajectories, directional residual ratios, first-hitting stopping times,
large- and small-step concentration bounds on `(α / 2, α)` empirical-loss level sets, and
computational complexity lower bounds with `1 / gap` scaling for `arXiv:2202.13733v1` under
standard Lean axioms.

## Main declarations
- `gdCoord`, `inner_gdIter_eq_gdCoord`, `gdIter_sub_eq_sum_gdCoord`,
  `inner_gdIter_succ_mul_lt_zero`, `epsBigSq`, `epsSmallSq`: spectral coordinates, Hilbert-space
  bridges, sign oscillation, and directional residual ratios.
- `tendsto_empiricalQuadLoss_gdIter_zero`, `exists_gdIter_empiricalQuadLoss_le`, `stoppingTime`,
  `stoppedEstimator`, `empiricalQuadLoss_stoppedEstimator_le`: early-stopped GD estimator.
- `epsBigSq_gdCoord_le`, `technical_bound_big_lr`, `hilbert_technical_bound_big_lr`,
  `epsSmallSq_gdCoord_le`, `technical_bound_small_lr`, `hilbert_technical_bound_small_lr`:
  arbitrary-`δ` decay and large- and small-step bounds on the `(α / 2, α)` level set.
- `computational_complexity_bounds`, `barAs_eq_of_mul_first_le_one`, `barAb_eq_max_sub`,
  `barAb_eq_iff`, `barAb_pos_of_three_le`, `barAs_pos_of_three_le`,
  `small_step_complexity_inv_gap`, `big_step_complexity_inv_gap`: step-count and `1 / gap` bounds.

## Source correspondence
- `arXiv:2202.13733v1`, `main.tex` (Remark 4 line 280, `\label{thm:main_body}`,
  `\label{lem:computational_complexity_ts_tb}`, `\label{sec:sketch_of_proof}`);
  `sections/new_proof.tex` (`\label{def:notation_estimator}`, `\label{eq:def_attenuation}`,
  `\label{lem:technical_bound_big_lr}`, `\label{eq:lower_bound_t_big}`,
  `\label{eq:proof_big_lr_delta}`, `\label{lem:technical_bound_small_lr}`,
  `\label{eq:lower_bound_t_small}`).

## Formalization notes
1. **Small-step attenuation (`sections/new_proof.tex` lines 42, 72, 196, `arXiv:2202.13733v1`)**:
   uses repaired `barAs`, matching `1 - η_s σ_{n-2}` when `η_s * σ₀ ≤ 1`.
2. **Target accuracy bound (`sections/new_proof.tex` `\label{def:alpha_1}`, `arXiv:2202.13733v1`)**:
   uses repaired `alpha1Big` and `alpha1Small` (`alpha1`).
3. **Complexity log display (`main.tex` `\label{lem:computational_complexity_ts_tb}` line 360,
   `arXiv:2202.13733v1`)**: writes `O(log(...))` in the numerator rather than `1 / log(...)` in
   the denominator from `\label{eq:lower_bound_t_big}` and `\label{eq:lower_bound_t_small}`
   (`computational_complexity_bounds`, `small_step_complexity_inv_gap`,
   `big_step_complexity_inv_gap`), guarding `0 < barAs` and `0 < barAb` at `n = 2` deadbeat step
   sizes (automatic for `3 ≤ n` via `barAs_pos_of_three_le` and `barAb_pos_of_three_le`).
-/

public section
open scoped InnerProductSpace
namespace Papers.arxiv_2202_13733

section SpectralCoordinatesAndRatios
/-- Spectral coordinate `μ_i^(η, t) = ι_i * (1 - η * σ_i) ^ t` after `t` gradient descent steps. -/
def gdCoord {n : ℕ} (σ ι : Fin n → ℝ) (η : ℝ) (t : ℕ) (i : Fin n) : ℝ := ι i * (1 - η * σ i) ^ t
/-- Definitional unfolding of `gdCoord`. -/
theorem gdCoord_def {n : ℕ} (σ ι : Fin n → ℝ) (η : ℝ) (t : ℕ) (i : Fin n) :
    gdCoord σ ι η t i = ι i * (1 - η * σ i) ^ t := by rfl
/-- Initial spectral coordinate at `t = 0`. -/
@[simp, grind =] theorem gdCoord_zero {n : ℕ} (σ ι : Fin n → ℝ) (η : ℝ) (i : Fin n) :
    gdCoord σ ι η 0 i = ι i := by simp [gdCoord_def]
/-- Squared coordinate formula in terms of `attenuation η (σ i) ^ (2 * t)`. -/
theorem gdCoord_sq {n : ℕ} (σ ι : Fin n → ℝ) (η : ℝ) (t : ℕ) (i : Fin n) :
    gdCoord σ ι η t i ^ 2 = ι i ^ 2 * attenuation η (σ i) ^ (2 * t) := by
  rw [gdCoord_def, mul_pow, sq_one_sub_mul_pow]
section HilbertBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
  (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL)) (hInv : ∀ v ∈ H_n, T v ∈ H_n)
  {n : ℕ} (hn : Module.finrank ℝ H_n = n) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n)
include hInv h₀
/-- Under `T`-invariance of `H_n`, the `i`-th eigencomponent of `θ_t - θStar` equals `gdCoord`. -/
theorem inner_gdIter_eq_gdCoord (η : ℝ) (t : ℕ) (i : Fin n) :
    ⟪gdIter T θStar η θ₀ t - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ =
      gdCoord (subspaceEigenvalues T H_n hT hn)
        (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) η t i := by
  rw [inner_gdIter_sub_ambientEigenvec hT hInv hn h₀ η t i, gdCoord_def, mul_comm]
/-- Spectral basis expansion of `gdIter T θStar η θ₀ t - θStar` with coefficients `gdCoord`. -/
theorem gdIter_sub_eq_sum_gdCoord (η : ℝ) (t : ℕ) : gdIter T θStar η θ₀ t - θStar =
    ∑ i : Fin n, gdCoord (subspaceEigenvalues T H_n hT hn)
      (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) η t i •
        ambientEigenvec T H_n hT hn i := by
  conv_lhs => rw [eq_sum_ambientEigenvec T H_n hT hn (gdIter_sub_mem_subspace hInv h₀ η t)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gdIter_eq_gdCoord hT hInv hn h₀ η t i]
/-- Spectral sum formula for `empiricalQuadLoss` along `gdIter T θStar η θ₀ t` via `gdCoord`. -/
theorem empiricalQuadLoss_gdIter_eq_sum_gdCoord (η : ℝ) (t : ℕ) :
    empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t) = (1 / 2 : ℝ) * ∑ i : Fin n,
      subspaceEigenvalues T H_n hT hn i * gdCoord (subspaceEigenvalues T H_n hT hn)
        (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) η t i ^ 2 := by
  rw [empiricalQuadLoss_eq_sum_eigen T H_n hT hn (gdIter_sub_mem_subspace hInv h₀ η t)]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gdIter_eq_gdCoord hT hInv hn h₀ η t i]
/-- Sign-alternation of the `i`-th eigencomponent at every step when `1 / σ_i < η`. -/
theorem inner_gdIter_succ_mul_lt_zero (η : ℝ) (t : ℕ) {i : Fin n}
    (hη : 1 / subspaceEigenvalues T H_n hT hn i < η)
    (hι : ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ ≠ 0) :
    ⟪gdIter T θStar η θ₀ (t + 1) - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ *
      ⟪gdIter T θStar η θ₀ t - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ < 0 := by
  have hσ := subspaceEigenvalues_pos T H_n hT hn i
  have hneg : 1 - η * subspaceEigenvalues T H_n hT hn i < 0 := by
    linarith [(div_lt_iff₀ hσ).mp hη]
  rw [inner_gdIter_sub_ambientEigenvec hT hInv hn h₀ η (t + 1) i,
    inner_gdIter_sub_ambientEigenvec hT hInv hn h₀ η t i, pow_succ']
  have hsq : 0 < ((1 - η * subspaceEigenvalues T H_n hT hn i) ^ t *
      ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero t hneg.ne) hι)
  nlinarith
end HilbertBridge
section Ratios
variable {n : ℕ} (hn : 0 < n)
/-- Under `StepSizeRange`, a nonzero initial leading coordinate stays nonzero for all `t`. -/
theorem gdCoord_big_first_ne_zero {σ ι : Fin n → ℝ} (hAnti : Antitone σ) (hpos : ∀ i, 0 < σ i)
    {η_s η_b : ℝ} (hStep : StepSizeRange hn σ η_s η_b) (hι0 : ι ⟨0, hn⟩ ≠ 0) (t : ℕ) :
    gdCoord σ ι η_b t ⟨0, hn⟩ ≠ 0 := by
  rw [gdCoord_def]; rw [stepSizeRange_iff] at hStep
  have hle : σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤ σ ⟨0, hn⟩ :=
    hAnti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h2lt := (div_lt_iff₀ (add_pos (hpos _) (hpos _))).mp hStep.2.2.1
  exact mul_ne_zero hι0 (pow_ne_zero t (by nlinarith [hStep.1, hStep.2.1, hStep.2.2.1]))
/-- Under `StepSizeRange`, a nonzero initial trailing coordinate stays nonzero for all `t`. -/
theorem gdCoord_small_last_ne_zero {σ ι : Fin n → ℝ} (hAnti : Antitone σ) (hpos : ∀ i, 0 < σ i)
    {η_s η_b : ℝ} (hStep : StepSizeRange hn σ η_s η_b)
    (hιn : ι ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠ 0) (t : ℕ) :
    gdCoord σ ι η_s t ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠ 0 := by
  rw [gdCoord_def]; rw [stepSizeRange_iff] at hStep
  have hle : σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤ σ ⟨0, hn⟩ :=
    hAnti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hprod := (lt_div_iff₀ (add_pos (hpos _) (hpos _))).mp hStep.2.1
  exact mul_ne_zero hιn (pow_ne_zero t (by nlinarith [hStep.1]))
/-- Directional residual ratio `(∑_{i ≠ 0} μ_i ^ 2) / μ_0 ^ 2` relative to the leading mode. -/
noncomputable def epsBigSq (μ : Fin n → ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≠ 0), μ i ^ 2) / μ ⟨0, hn⟩ ^ 2
/-- Definitional unfolding of `epsBigSq`. -/
theorem epsBigSq_def (μ : Fin n → ℝ) : epsBigSq hn μ =
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≠ 0), μ i ^ 2) / μ ⟨0, hn⟩ ^ 2 := by rfl
/-- Nonnegativity of `epsBigSq`. -/
@[simp] theorem epsBigSq_nonneg (μ : Fin n → ℝ) : 0 ≤ epsBigSq hn μ := by
  rw [epsBigSq_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
private lemma filter_ne_zero_eq_erase :
    Finset.univ.filter (fun i : Fin n ↦ i.1 ≠ 0) = Finset.univ.erase ⟨0, hn⟩ := by
  ext ⟨i, hi⟩; simp [Fin.mk.injEq]
/-- Decomposition `∑ i, μ i ^ 2 = μ_0 ^ 2 * (1 + epsBigSq hn μ)` when `μ_0 ≠ 0`. -/
theorem sum_sq_eq_one_add_epsBigSq {μ : Fin n → ℝ} (hμ : μ ⟨0, hn⟩ ≠ 0) :
    (∑ i : Fin n, μ i ^ 2) = μ ⟨0, hn⟩ ^ 2 * (1 + epsBigSq hn μ) := by
  rw [epsBigSq_def, filter_ne_zero_eq_erase hn, ← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ μ i ^ 2) (Finset.mem_univ ⟨0, hn⟩)]; field_simp [pow_ne_zero 2 hμ]
/-- Directional residual ratio `(∑_{i < n - 1} μ_i ^ 2) / μ_{n-1} ^ 2` relative to the last mode. -/
noncomputable def epsSmallSq (μ : Fin n → ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1), μ i ^ 2) /
    μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ^ 2
/-- Definitional unfolding of `epsSmallSq`. -/
theorem epsSmallSq_def (μ : Fin n → ℝ) : epsSmallSq hn μ =
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1), μ i ^ 2) /
      μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ^ 2 := by rfl
/-- Nonnegativity of `epsSmallSq`. -/
@[simp] theorem epsSmallSq_nonneg (μ : Fin n → ℝ) : 0 ≤ epsSmallSq hn μ := by
  rw [epsSmallSq_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
private lemma filter_lt_pred_eq_erase :
    Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1) =
      Finset.univ.erase ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, ne_eq, Fin.mk.injEq]
  exact ⟨fun h ↦ ⟨by omega, trivial⟩, fun h ↦ ⟨trivial, by omega⟩⟩
/-- Decomposition `∑ i, μ i ^ 2 = μ_{n-1} ^ 2 * (1 + epsSmallSq hn μ)` when `μ_{n-1} ≠ 0`. -/
theorem sum_sq_eq_one_add_epsSmallSq {μ : Fin n → ℝ}
    (hμ : μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠ 0) :
    (∑ i : Fin n, μ i ^ 2) =
      μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ^ 2 * (1 + epsSmallSq hn μ) := by
  rw [epsSmallSq_def, filter_lt_pred_eq_erase hn, ← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ μ i ^ 2) (Finset.mem_univ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)]
  field_simp [pow_ne_zero 2 hμ]
/-- Upper quadratic-loss bound `(1 / 2) * ∑ σ_i μ_i^2 ≤ (1 / 2) * σ_0 μ_0^2 * (1 + epsBigSq)`. -/
theorem quadLoss_le_mul_one_add_epsBigSq {σ μ : Fin n → ℝ} (hAnti : Antitone σ)
    (hμ : μ ⟨0, hn⟩ ≠ 0) : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * μ i ^ 2 ≤
      (1 / 2 : ℝ) * σ ⟨0, hn⟩ * μ ⟨0, hn⟩ ^ 2 * (1 + epsBigSq hn μ) := by
  have hle : (∑ i : Fin n, σ i * μ i ^ 2) ≤ σ ⟨0, hn⟩ * ∑ i : Fin n, μ i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hAnti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) (sq_nonneg _)
  rw [sum_sq_eq_one_add_epsBigSq hn hμ] at hle; linarith
/-- Upper quadratic-loss bound via `condNum` and `epsSmallSq` around the smallest eigenvalue. -/
theorem quadLoss_le_mul_one_add_condNum_epsSmallSq {σ μ : Fin n → ℝ} (hAnti : Antitone σ)
    (hpos : ∀ i, 0 < σ i) (hμ : μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≠ 0) :
    (1 / 2 : ℝ) * ∑ i : Fin n, σ i * μ i ^ 2 ≤
      (1 / 2 : ℝ) * σ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ *
        μ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ^ 2 * (1 + condNum hn σ * epsSmallSq hn μ) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ σ i * μ i ^ 2) (Finset.mem_univ last),
    ← filter_lt_pred_eq_erase hn]
  have herase : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1), σ i * μ i ^ 2) ≤
      σ ⟨0, hn⟩ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1), μ i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hAnti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) (sq_nonneg _)
  have hμ' : μ last ≠ 0 := hμ
  have hident : σ ⟨0, hn⟩ * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1), μ i ^ 2) =
      σ last * μ last ^ 2 * (condNum hn σ * epsSmallSq hn μ) := by
    rw [condNum_def, epsSmallSq_def]
    change σ ⟨0, hn⟩ * _ = σ last * μ last ^ 2 * ((σ ⟨0, hn⟩ / σ last) * (_ / μ last ^ 2))
    field_simp [(hpos last).ne', hμ']
  linarith
end Ratios
end SpectralCoordinatesAndRatios

section StoppingTime
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
section Convergence
variable [CompleteSpace H] {T : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
  (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL)) (hInv : ∀ v ∈ H_n, T v ∈ H_n)
  {n : ℕ} (hn : Module.finrank ℝ H_n = n) (hn_pos : 0 < n) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n)
include hInv h₀
/-- Geometric convergence to zero of `empiricalQuadLoss` when `0 < η < 2 / σ₀`. -/
theorem tendsto_empiricalQuadLoss_gdIter_zero {η : ℝ} (hη0 : 0 < η)
    (hη2 : η < 2 / subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩) :
    Filter.Tendsto (fun t ↦ empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t))
      Filter.atTop (nhds 0) := by
  let σ := subspaceEigenvalues T H_n hT hn
  let ι : Fin n → ℝ := fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ
  have hfun : (fun t ↦ empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t)) =
      fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (σ i * ι i ^ 2) * (attenuation η (σ i) ^ 2) ^ t := by
    ext t; rw [empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η t]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [gdCoord_sq, pow_mul]; ring
  rw [hfun, show (0 : ℝ) = (1 / 2 : ℝ) * 0 by ring]
  refine Filter.Tendsto.const_mul (1 / 2 : ℝ) (tendsto_sum_zero Finset.univ fun i _ ↦ ?_)
  have hle : σ i ≤ σ ⟨0, hn_pos⟩ :=
    subspaceEigenvalues_antitone T H_n hT hn (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hprod := (lt_div_iff₀ (subspaceEigenvalues_pos T H_n hT hn ⟨0, hn_pos⟩)).mp hη2
  have hatt : attenuation η (σ i) < 1 := by
    rw [attenuation_def, abs_lt]; exact ⟨by nlinarith [subspaceEigenvalues_pos T H_n hT hn i],
      by nlinarith [subspaceEigenvalues_pos T H_n hT hn i]⟩
  have hsq_lt : attenuation η (σ i) ^ 2 < 1 := by nlinarith [attenuation_nonneg η (σ i)]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq_lt).const_mul (σ i * ι i ^ 2)
/-- Existence of a finite iteration reaching any positive empirical-loss threshold `α > 0`. -/
theorem exists_gdIter_empiricalQuadLoss_le {η : ℝ} (hη0 : 0 < η)
    (hη2 : η < 2 / subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩) {α : ℝ} (hα : 0 < α) :
    ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t) ≤ α :=
  let ⟨t, ht⟩ := ((tendsto_empiricalQuadLoss_gdIter_zero hT hInv hn hn_pos h₀ hη0 hη2).eventually
    (Iio_mem_nhds hα)).exists
  ⟨t, le_of_lt ht⟩
end Convergence
section StoppingDefs
variable (T : H →L[ℝ] H) (θStar : H) (η : ℝ) (θ₀ : H) (α : ℝ)
  (hEx : ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t) ≤ α)
/-- First-hitting stopping time `min {t : ℕ | empiricalQuadLoss T θStar (gdIter ... t) ≤ α}`. -/
noncomputable def stoppingTime : ℕ := @Nat.find _ (Classical.decPred _) hEx
/-- Definitional unfolding of `stoppingTime`. -/
theorem stoppingTime_def :
    stoppingTime T θStar η θ₀ α hEx = @Nat.find _ (Classical.decPred _) hEx := by rfl
/-- Early-stopped gradient descent estimator `gdIter T θStar η θ₀ (stoppingTime ...)`. -/
noncomputable def stoppedEstimator : H := gdIter T θStar η θ₀ (stoppingTime T θStar η θ₀ α hEx)
/-- Definitional unfolding of `stoppedEstimator`. -/
theorem stoppedEstimator_def : stoppedEstimator T θStar η θ₀ α hEx =
    gdIter T θStar η θ₀ (stoppingTime T θStar η θ₀ α hEx) := by rfl
/-- The early-stopped estimator `stoppedEstimator` achieves empirical quadratic loss at most `α`. -/
@[simp] theorem empiricalQuadLoss_stoppedEstimator_le :
    empiricalQuadLoss T θStar (stoppedEstimator T θStar η θ₀ α hEx) ≤ α :=
  @Nat.find_spec _ (Classical.decPred _) hEx
end StoppingDefs
section StoppingMin
variable {T : H →L[ℝ] H} {θStar : H} {η : ℝ} {θ₀ : H} {α : ℝ}
  (hEx : ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t) ≤ α)
/-- Every iterate strictly before `stoppingTime` has empirical quadratic loss strictly above `α`. -/
theorem lt_empiricalQuadLoss_of_lt_stoppingTime {k : ℕ} (hk : k < stoppingTime T θStar η θ₀ α hEx) :
    α < empiricalQuadLoss T θStar (gdIter T θStar η θ₀ k) :=
  not_le.mp (@Nat.find_min _ (Classical.decPred _) hEx k hk)
/-- Minimality of `stoppingTime` among all steps achieving empirical quadratic loss at most `α`. -/
theorem stoppingTime_le_of_le {k : ℕ} (hk : empiricalQuadLoss T θStar (gdIter T θStar η θ₀ k) ≤ α) :
    stoppingTime T θStar η θ₀ α hEx ≤ k := @Nat.find_min' _ (Classical.decPred _) hEx k hk
end StoppingMin
end StoppingTime

section StepSizeTechnicalBounds
private lemma single_sq_le_sum_sq {n : ℕ} (ι : Fin n → ℝ) (i : Fin n) :
    ι i ^ 2 ≤ ∑ j : Fin n, ι j ^ 2 :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (ι j)) (Finset.mem_univ i)
private lemma sum_filter_gdCoord_sq_div_le {n : ℕ} {σ ι : Fin n → ℝ} {η AStar B : ℝ}
    {p : Fin n → Prop} [DecidablePred p] {iStar : Fin n} (hbar : 0 < B) (hB_lt : B < AStar)
    (hAStar : attenuation η (σ iStar) = AStar) (hdom : ∀ j, p j → attenuation η (σ j) ≤ B)
    (hι : ι iStar ≠ 0) {normSq : ℝ} (hnormSq : normSq = ∑ j : Fin n, ι j ^ 2) {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : (1 / 2 : ℝ) * (Real.log (normSq / (δ ^ 2 * ι iStar ^ 2)) /
      Real.log (AStar / B)) ≤ (t : ℝ)) :
    (∑ j ∈ Finset.univ.filter p, gdCoord σ ι η t j ^ 2) / gdCoord σ ι η t iStar ^ 2 ≤ δ ^ 2 := by
  have hA_pos : 0 < AStar := hbar.trans hB_lt; have hι_sq : 0 < ι iStar ^ 2 := sq_pos_of_ne_zero hι
  have hlog_pos : 0 < Real.log (AStar / B) := Real.log_pos ((one_lt_div hbar).mpr hB_lt)
  have hnorm_pos : 0 < normSq := hnormSq ▸ hι_sq.trans_le (single_sq_le_sum_sq ι iStar)
  have hnum : (∑ j ∈ Finset.univ.filter p, gdCoord σ ι η t j ^ 2) ≤ normSq * B ^ (2 * t) := by
    calc (∑ j ∈ Finset.univ.filter p, gdCoord σ ι η t j ^ 2)
        ≤ ∑ j ∈ Finset.univ.filter p, ι j ^ 2 * B ^ (2 * t) := Finset.sum_le_sum fun j hj ↦ by
          rw [gdCoord_sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (attenuation_nonneg _ _) (hdom j (Finset.mem_filter.mp hj).2) _) (sq_nonneg _)
      _ ≤ normSq * B ^ (2 * t) := by
          rw [← Finset.sum_mul, hnormSq]; exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (ι j)) (by positivity)
  have hlog_le : Real.log (normSq / (δ ^ 2 * ι iStar ^ 2)) ≤ Real.log ((AStar / B) ^ (2 * t)) := by
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith [(div_le_iff₀ hlog_pos).mp (by linarith :
      Real.log (normSq / (δ ^ 2 * ι iStar ^ 2)) / Real.log (AStar / B) ≤ 2 * (t : ℝ))]
  have hpow_ge := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hbar _)] at hpow_ge
  rw [gdCoord_sq, hAStar, div_le_iff₀ (mul_pos hι_sq (pow_pos hA_pos _))]; linarith
private lemma mode_step_and_exp_bound {n : ℕ} {σ ι : Fin n → ℝ} (hpos : ∀ j, 0 < σ j)
    {η AStar B K : ℝ} {iStar : Fin n} (hA_eq : attenuation η (σ iStar) = AStar)
    (hA_pos : 0 < AStar) (hA_lt1 : AStar < 1) (hB_nn : 0 ≤ B) (hB_lt : B < AStar)
    (hdom : ∀ j, j ≠ iStar → attenuation η (σ j) ≤ B) (hK : 0 < K) (hι : ι iStar ≠ 0)
    {normSq : ℝ} (hnormSq : normSq = ∑ j : Fin n, ι j ^ 2) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ (1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 * Real.exp (-(Real.log (1 / AStar) /
      Real.log (AStar / B)) * Real.log ((normSq / ι iStar ^ 2) * K))) {t : ℕ}
    (hHigh : (1 / 2 : ℝ) * ∑ j : Fin n, σ j * gdCoord σ ι η t j ^ 2 ≤ α) :
    (1 / 2 : ℝ) * σ iStar * gdCoord σ ι η t iStar ^ 2 ≤ α ∧
      (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α) /
        Real.log (1 / AStar)) ≤ (t : ℝ) ∧
      (0 < B → (1 / 2 : ℝ) * (Real.log ((normSq / ι iStar ^ 2) * K) / Real.log (AStar / B)) ≤
        (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α) /
          Real.log (1 / AStar))) ∧
      (∑ j ∈ Finset.univ.erase iStar, gdCoord σ ι η t j ^ 2) / gdCoord σ ι η t iStar ^ 2 ≤
        1 / K := by
  have hσi : 0 < σ iStar := hpos iStar; have hι_sq : 0 < ι iStar ^ 2 := sq_pos_of_ne_zero hι
  have hlog1 : 0 < Real.log (1 / AStar) := Real.log_pos ((one_lt_div hA_pos).mpr hA_lt1)
  let t1 := (1 / 2 : ℝ) * (Real.log ((normSq / ι iStar ^ 2) * K) / Real.log (AStar / B))
  let t2 := (1 / 2 : ℝ) *
    (Real.log ((1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α) / Real.log (1 / AStar))
  have hmode_le : (1 / 2 : ℝ) * σ iStar * gdCoord σ ι η t iStar ^ 2 ≤ α := by
    refine le_trans ?_ hHigh; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hpos j).le (sq_nonneg _))
        (Finset.mem_univ iStar)) (by positivity)
  have ht_lb : t2 ≤ (t : ℝ) := by
    have hpow : (1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α ≤ (1 / AStar) ^ (2 * t) := by
      have hμ := hmode_le; rw [gdCoord_sq, hA_eq] at hμ
      rw [one_div_pow, div_le_div_iff₀ hα_pos (pow_pos hA_pos _)]; linarith
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
    dsimp only [t2]; linarith [(div_le_iff₀ hlog1).mpr hlog]
  refine ⟨hmode_le, ht_lb, ?_⟩; by_cases hB0 : B = 0
  · have hα_le0 : α ≤ (1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 := by simpa [hB0] using hα
    have hsum0 : (∑ j ∈ Finset.univ.erase iStar, gdCoord σ ι η t j ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_; by_cases ht0 : t = 0
      · subst ht0
        have hsum_le : (1 / 2 : ℝ) * ∑ k : Fin n, σ k * ι k ^ 2 ≤
            (1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 := by simpa using hHigh.trans hα_le0
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ σ k * ι k ^ 2)
          (Finset.mem_univ iStar)] at hsum_le
        have herase0 : (∑ k ∈ Finset.univ.erase iStar, σ k * ι k ^ 2) = 0 := le_antisymm
          (by linarith) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hpos k).le (sq_nonneg _))
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ ↦ mul_nonneg (hpos k).le (sq_nonneg _))).mp herase0 j hj
        simpa using (by nlinarith [hpos j, sq_nonneg (ι j)] : ι j ^ 2 = 0)
      · rw [gdCoord_sq, le_antisymm (hB0 ▸ hdom j (Finset.ne_of_mem_erase hj))
          (attenuation_nonneg _ _), zero_pow (by omega), mul_zero]
    exact ⟨fun hB_pos ↦ absurd hB0 hB_pos.ne', by rw [hsum0, zero_div]; positivity⟩
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    let E := (Real.log (1 / AStar) / Real.log (AStar / B)) * Real.log ((normSq / ι iStar ^ 2) * K)
    have hexp : Real.exp E ≤ (1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α := by
      rw [neg_mul] at hα; change α ≤ (1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 * Real.exp (-E) at hα
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos E)] at hα
      exact (le_div_iff₀ hα_pos).mpr (by linarith)
    have hE_le : E ≤ Real.log ((1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos E) hexp
    have hc2 : t1 ≤ t2 := by
      dsimp only [t1, t2]; refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog1).mpr ?_)
        (by norm_num)
      dsimp only [E] at hE_le
      calc Real.log ((normSq / ι iStar ^ 2) * K) / Real.log (AStar / B) * Real.log (1 / AStar)
          = Real.log (1 / AStar) / Real.log (AStar / B) *
              Real.log ((normSq / ι iStar ^ 2) * K) := by ring
        _ ≤ Real.log ((1 / 2 : ℝ) * σ iStar * ι iStar ^ 2 / α) := hE_le
    let δ := 1 / √K
    have hδ_sq : δ ^ 2 = 1 / K := by dsimp only [δ]; rw [one_div_pow, Real.sq_sqrt hK.le]
    have harg : normSq / (δ ^ 2 * ι iStar ^ 2) = (normSq / ι iStar ^ 2) * K := by
      rw [hδ_sq]; field_simp [hι_sq.ne']
    have ht_δ : (1 / 2 : ℝ) * (Real.log (normSq / (δ ^ 2 * ι iStar ^ 2)) /
        Real.log (AStar / B)) ≤ (t : ℝ) := by rw [harg]; exact le_trans hc2 ht_lb
    rw [show Finset.univ.erase iStar = Finset.univ.filter (fun j : Fin n ↦ j ≠ iStar) by ext; simp]
    have hc3 := sum_filter_gdCoord_sq_div_le hB_pos hB_lt hA_eq hdom hι hnormSq (by positivity) ht_δ
    rw [hδ_sq] at hc3; exact ⟨fun _ ↦ hc2, hc3⟩
/-- Combined threshold `alpha1` is bounded above by `alpha1Big` and `alpha1Small`. -/
theorem alpha1_le_big_and_small {n : ℕ} (hn2 : 2 ≤ n) (σ : Fin n → ℝ) (κ_U η_s η_b : ℝ)
    (ι : Fin n → ℝ) (normSq : ℝ) : alpha1 hn2 σ κ_U η_s η_b ι normSq ≤
      alpha1Big hn2 σ κ_U η_b ι normSq ∧
      alpha1 hn2 σ κ_U η_s η_b ι normSq ≤ alpha1Small hn2 σ κ_U η_s ι normSq := by
  rw [alpha1_def]; exact ⟨min_le_left _ _, min_le_right _ _⟩
section CoordStepBounds
variable {n : ℕ} (hn2 : 2 ≤ n) {σ ι : Fin n → ℝ} (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
  {η_s η_b : ℝ} (hStep : StepSizeRange (by omega) σ η_s η_b)
include hStrict hpos hStep
/-- Arbitrary-`δ` large-step residual decay when `0 < barAb hn2 σ η_b`. -/
theorem epsBigSq_gdCoord_le (hbar : 0 < barAb hn2 σ η_b) (hι0 : ι ⟨0, by omega⟩ ≠ 0) {normSq : ℝ}
    (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : (1 / 2 : ℝ) * (Real.log (normSq / (δ ^ 2 * ι ⟨0, by omega⟩ ^ 2)) /
      Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b)) ≤ (t : ℝ)) :
    epsBigSq (by omega) (gdCoord σ ι η_b t) ≤ δ ^ 2 := by
  have hηb : 0 ≤ η_b := by
    rw [stepSizeRange_iff] at hStep; exact le_of_lt (hStep.1.trans (hStep.2.1.trans hStep.2.2.1))
  rw [epsBigSq_def]
  exact sum_filter_gdCoord_sq_div_le hbar (barAb_lt_attenuation_first hn2 hStrict hpos hStep) rfl
    (fun _ hj ↦ attenuation_le_barAb hn2 hStrict.antitone hηb hj) hι0 hnormSq hδ ht
/-- Large-step coordinate concentration and iteration lower bounds on the `(α / 2, α)` level set. -/
theorem technical_bound_big_lr {κ_U : ℝ} (hκ : 1 ≤ κ_U) (hι0 : ι ⟨0, by omega⟩ ≠ 0) {normSq : ℝ}
    (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ alpha1Big hn2 σ κ_U η_b ι normSq) {t_b : ℕ}
    (hLow : α / 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_b t_b i ^ 2)
    (hHigh : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_b t_b i ^ 2 ≤ α) :
    (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * σ ⟨0, by omega⟩ * ι ⟨0, by omega⟩ ^ 2 / α) /
        Real.log (1 / (η_b * σ ⟨0, by omega⟩ - 1))) ≤ (t_b : ℝ) ∧
      (0 < barAb hn2 σ η_b →
        (1 / 2 : ℝ) * (Real.log ((normSq / ι ⟨0, by omega⟩ ^ 2) * (4 * (n : ℝ) * κ_U)) /
          Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b)) ≤
          (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * σ ⟨0, by omega⟩ * ι ⟨0, by omega⟩ ^ 2 / α) /
            Real.log (1 / (η_b * σ ⟨0, by omega⟩ - 1)))) ∧
      epsBigSq (by omega) (gdCoord σ ι η_b t_b) ≤ 1 / (4 * (n : ℝ) * κ_U) ∧
      ((2 / 5 : ℝ) * α ≤
          (1 / 2 : ℝ) * σ ⟨0, by omega⟩ * gdCoord σ ι η_b t_b ⟨0, by omega⟩ ^ 2 ∧
        (1 / 2 : ℝ) * σ ⟨0, by omega⟩ * gdCoord σ ι η_b t_b ⟨0, by omega⟩ ^ 2 ≤ α) := by
  set i0 : Fin n := ⟨0, by omega⟩; have hatt0 := attenuation_big_first_eq hn2 hStrict hpos hStep
  have hatt_lt1 : η_b * σ i0 - 1 < 1 :=
    hatt0.1 ▸ (attenuation_lt_one_of_stepSizeRange (by omega) hStrict.antitone hpos hStep i0).2
  have hηb : 0 ≤ η_b := by
    rw [stepSizeRange_iff] at hStep; exact le_of_lt (hStep.1.trans (hStep.2.1.trans hStep.2.2.1))
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have h4nκ : 8 ≤ 4 * (n : ℝ) * κ_U := by nlinarith
  have hB_lt : barAb hn2 σ η_b < η_b * σ i0 - 1 :=
    hatt0.1 ▸ barAb_lt_attenuation_first hn2 hStrict hpos hStep
  have hB_nn : 0 ≤ barAb hn2 σ η_b :=
    by rw [barAb_def]; exact le_trans (attenuation_nonneg _ _) (le_max_left _ _)
  have hα' := hα; rw [alpha1Big_def, hatt0.1] at hα'
  obtain ⟨hlead_le, ht_lb, hc2, herase⟩ := mode_step_and_exp_bound hpos hatt0.1 hatt0.2 hatt_lt1
    hB_nn hB_lt (fun j hj ↦ attenuation_le_barAb hn2 hStrict.antitone hηb fun h0 ↦ hj (Fin.ext h0))
    (by linarith) hι0 hnormSq hα_pos hα' hHigh
  have heps : epsBigSq (by omega) (gdCoord σ ι η_b t_b) ≤ 1 / (4 * (n : ℝ) * κ_U) := by
    rw [epsBigSq_def, filter_ne_zero_eq_erase (by omega)]; exact herase
  have hupper := quadLoss_le_mul_one_add_epsBigSq (by omega) hStrict.antitone
    (gdCoord_big_first_ne_zero (by omega) hStrict.antitone hpos hStep hι0 t_b)
  have heps_q : epsBigSq (by omega) (gdCoord σ ι η_b t_b) ≤ 1 / 4 :=
    heps.trans ((one_div_le_one_div (by positivity) (by positivity)).mpr (by linarith))
  have hnn : 0 ≤ (1 / 2 : ℝ) * σ i0 * gdCoord σ ι η_b t_b i0 ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (hpos i0).le) (sq_nonneg _)
  exact ⟨ht_lb, by rw [hatt0.1]; exact hc2, heps, by nlinarith, hlead_le⟩
/-- Arbitrary-`δ` small-step residual decay when `0 < barAs hn2 σ η_s`. -/
theorem epsSmallSq_gdCoord_le (hbar : 0 < barAs hn2 σ η_s) (hιn : ι ⟨n - 1, by omega⟩ ≠ 0)
    {normSq : ℝ} (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : (1 / 2 : ℝ) * (Real.log (normSq / (δ ^ 2 * ι ⟨n - 1, by omega⟩ ^ 2)) /
      Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s)) ≤ (t : ℝ)) :
    epsSmallSq (by omega) (gdCoord σ ι η_s t) ≤ δ ^ 2 := by
  have hatt_n := attenuation_small_last_eq hn2 hStrict hpos hStep
  have hB_lt : barAs hn2 σ η_s < 1 - η_s * σ ⟨n - 1, by omega⟩ := by
    linarith [hatt_n.1, barAs_lt_attenuation_last hn2 hStrict hpos hStep]
  have hηs : 0 ≤ η_s := by rw [stepSizeRange_iff] at hStep; exact hStep.1.le
  rw [epsSmallSq_def]; exact sum_filter_gdCoord_sq_div_le hbar hB_lt hatt_n.1
    (fun _ hj ↦ attenuation_le_barAs hn2 hStrict.antitone hηs hj) hιn hnormSq hδ ht
/-- Small-step coordinate concentration and iteration lower bounds on the `(α / 2, α)` level set. -/
theorem technical_bound_small_lr {κ_U : ℝ} (hκ : 0 < κ_U) (hιn : ι ⟨n - 1, by omega⟩ ≠ 0)
    {normSq : ℝ} (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ alpha1Small hn2 σ κ_U η_s ι normSq) {t_s : ℕ}
    (hLow : α / 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_s t_s i ^ 2)
    (hHigh : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_s t_s i ^ 2 ≤ α) :
    (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ * ι ⟨n - 1, by omega⟩ ^ 2 / α) /
        Real.log (1 / (1 - η_s * σ ⟨n - 1, by omega⟩))) ≤ (t_s : ℝ) ∧
      (0 < barAs hn2 σ η_s →
        (1 / 2 : ℝ) * (Real.log ((normSq / ι ⟨n - 1, by omega⟩ ^ 2) *
            max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ)) /
          Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s)) ≤
          (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ *
            ι ⟨n - 1, by omega⟩ ^ 2 / α) / Real.log (1 / (1 - η_s * σ ⟨n - 1, by omega⟩)))) ∧
      epsSmallSq (by omega) (gdCoord σ ι η_s t_s) ≤ 1 / (16 * (n : ℝ) * κ_U) ∧
      epsSmallSq (by omega) (gdCoord σ ι η_s t_s) ≤ 1 / (4 * condNum (by omega) σ) ∧
      ((2 / 5 : ℝ) * α ≤
          (1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ * gdCoord σ ι η_s t_s ⟨n - 1, by omega⟩ ^ 2 ∧
        (1 / 2 : ℝ) * σ ⟨n - 1, by omega⟩ * gdCoord σ ι η_s t_s ⟨n - 1, by omega⟩ ^ 2 ≤ α) := by
  set last : Fin n := ⟨n - 1, by omega⟩
  let M := max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ)
  have hatt_n := attenuation_small_last_eq hn2 hStrict hpos hStep
  have hatt_lt1 := hatt_n.1 ▸
    (attenuation_lt_one_of_stepSizeRange (by omega) hStrict.antitone hpos hStep last).1
  have hηs : 0 ≤ η_s := by rw [stepSizeRange_iff] at hStep; exact hStep.1.le
  have hcond := condNum_ge_one (by omega) hStrict.antitone (hpos last)
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hB_lt : barAs hn2 σ η_s < 1 - η_s * σ last := by
    linarith [hatt_n.1, barAs_lt_attenuation_last hn2 hStrict hpos hStep]
  have hB_nn : 0 ≤ barAs hn2 σ η_s := by
    rw [barAs_def]; exact le_trans (attenuation_nonneg _ _) (le_max_left _ _)
  have hdom : ∀ j : Fin n, j ≠ last → attenuation η_s (σ j) ≤ barAs hn2 σ η_s := fun j hne ↦
    attenuation_le_barAs hn2 hStrict.antitone hηs
      (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2) fun heq ↦ hne (Fin.ext heq))
  rw [alpha1Small_def] at hα
  obtain ⟨hlast_le, ht_lb, hc2, herase⟩ := mode_step_and_exp_bound hpos hatt_n.1 hatt_n.2 hatt_lt1
    hB_nn hB_lt hdom hM_pos hιn hnormSq hα_pos hα hHigh
  have heps_M : epsSmallSq (by omega) (gdCoord σ ι η_s t_s) ≤ 1 / M := by
    rw [epsSmallSq_def, filter_lt_pred_eq_erase (by omega)]; exact herase
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have heps_κ := heps_M.trans ((one_div_le_one_div hM_pos (by positivity)).mpr (le_max_left _ _))
  have heps_c := heps_M.trans ((one_div_le_one_div hM_pos (by positivity)).mpr (le_max_right _ _))
  have hupper := quadLoss_le_mul_one_add_condNum_epsSmallSq (by omega) hStrict.antitone hpos
    (gdCoord_small_last_ne_zero (by omega) hStrict.antitone hpos hStep hιn t_s)
  have hprod_q : condNum (by omega) σ * epsSmallSq (by omega) (gdCoord σ ι η_s t_s) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left heps_c (by linarith : 0 ≤ condNum (by omega) σ)
    have hne : condNum (by omega) σ ≠ 0 := by linarith
    have heq : condNum (by omega) σ * (1 / (4 * condNum (by omega) σ)) = 1 / 4 := by field_simp
    linarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * σ last * gdCoord σ ι η_s t_s last ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (hpos last).le) (sq_nonneg _)
  exact ⟨ht_lb, hc2, heps_κ, heps_c, by nlinarith, hlast_le⟩
end CoordStepBounds
section HilbertStepSizeBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
  (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL)) (hInv : ∀ v ∈ H_n, T v ∈ H_n)
  {n : ℕ} (hn : Module.finrank ℝ H_n = n) (hn2 : 2 ≤ n)
  (hStrict : StrictAnti (subspaceEigenvalues T H_n hT hn)) {η_s η_b : ℝ}
  (hStep : StepSizeRange (by omega) (subspaceEigenvalues T H_n hT hn) η_s η_b) {κ_U : ℝ}
include hInv hStrict hStep
/-- Hilbert-space large-step concentration and iteration bounds on `(α / 2, α)` level sets. -/
theorem hilbert_technical_bound_big_lr (hκ : 1 ≤ κ_U) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n)
    (hι0 : ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨0, by omega⟩⟫_ℝ ≠ 0) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ alpha1Big hn2 (subspaceEigenvalues T H_n hT hn) κ_U η_b
      (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2)) {t_b : ℕ}
    (hLow : α / 2 ≤ empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t_b))
    (hHigh : empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t_b) ≤ α) :
    (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩ *
        ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨0, by omega⟩⟫_ℝ ^ 2 / α) /
      Real.log (1 / (η_b * subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩ - 1))) ≤ (t_b : ℝ) ∧
    (0 < barAb hn2 (subspaceEigenvalues T H_n hT hn) η_b →
      (1 / 2 : ℝ) * (Real.log ((‖θ₀ - θStar‖ ^ 2 /
          ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨0, by omega⟩⟫_ℝ ^ 2) *
          (4 * (n : ℝ) * κ_U)) / Real.log (attenuation η_b
            (subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩) /
            barAb hn2 (subspaceEigenvalues T H_n hT hn) η_b)) ≤
        (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩ *
          ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨0, by omega⟩⟫_ℝ ^ 2 / α) /
          Real.log (1 / (η_b * subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩ - 1)))) ∧
    epsBigSq (by omega)
      (fun j ↦ ⟪gdIter T θStar η_b θ₀ t_b - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) ≤
      1 / (4 * (n : ℝ) * κ_U) ∧
    ((2 / 5 : ℝ) * α ≤ (1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩ *
        ⟪gdIter T θStar η_b θ₀ t_b - θStar, ambientEigenvec T H_n hT hn ⟨0, by omega⟩⟫_ℝ ^ 2 ∧
      (1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨0, by omega⟩ *
        ⟪gdIter T θStar η_b θ₀ t_b - θStar, ambientEigenvec T H_n hT hn ⟨0, by omega⟩⟫_ℝ ^ 2 ≤
        α) := by
  have hcoord : (fun j ↦ ⟪gdIter T θStar η_b θ₀ t_b - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) =
      gdCoord (subspaceEigenvalues T H_n hT hn)
        (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) η_b t_b :=
    funext fun j ↦ inner_gdIter_eq_gdCoord hT hInv hn h₀ η_b t_b j
  rw [empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η_b t_b] at hLow hHigh
  rw [hcoord, inner_gdIter_eq_gdCoord hT hInv hn h₀ η_b t_b ⟨0, by omega⟩]
  exact technical_bound_big_lr hn2 hStrict (subspaceEigenvalues_pos T H_n hT hn) hStep hκ hι0
    (norm_sq_eq_sum_ambientEigenvec T H_n hT hn h₀) hα_pos hα hLow hHigh
/-- Hilbert-space small-step concentration and iteration bounds on `(α / 2, α)` level sets. -/
theorem hilbert_technical_bound_small_lr (hκ : 0 < κ_U) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n)
    (hιn : ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨n - 1, by omega⟩⟫_ℝ ≠ 0) {α : ℝ}
    (hα_pos : 0 < α) (hα : α ≤ alpha1Small hn2 (subspaceEigenvalues T H_n hT hn) κ_U η_s
      (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2))
    {t_s : ℕ} (hLow : α / 2 ≤ empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t_s))
    (hHigh : empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t_s) ≤ α) :
    (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩ *
        ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨n - 1, by omega⟩⟫_ℝ ^ 2 / α) /
      Real.log (1 / (1 - η_s * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩))) ≤ (t_s : ℝ) ∧
    (0 < barAs hn2 (subspaceEigenvalues T H_n hT hn) η_s →
      (1 / 2 : ℝ) * (Real.log ((‖θ₀ - θStar‖ ^ 2 /
          ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨n - 1, by omega⟩⟫_ℝ ^ 2) *
          max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) (subspaceEigenvalues T H_n hT hn))) /
        Real.log ((1 - η_s * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩) /
          barAs hn2 (subspaceEigenvalues T H_n hT hn) η_s)) ≤
        (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩ *
          ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨n - 1, by omega⟩⟫_ℝ ^ 2 / α) /
        Real.log (1 / (1 - η_s * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩)))) ∧
    epsSmallSq (by omega)
      (fun j ↦ ⟪gdIter T θStar η_s θ₀ t_s - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) ≤
      1 / (16 * (n : ℝ) * κ_U) ∧
    epsSmallSq (by omega)
      (fun j ↦ ⟪gdIter T θStar η_s θ₀ t_s - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) ≤
      1 / (4 * condNum (by omega) (subspaceEigenvalues T H_n hT hn)) ∧
    ((2 / 5 : ℝ) * α ≤ (1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩ *
        ⟪gdIter T θStar η_s θ₀ t_s - θStar,
          ambientEigenvec T H_n hT hn ⟨n - 1, by omega⟩⟫_ℝ ^ 2 ∧
      (1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn ⟨n - 1, by omega⟩ *
        ⟪gdIter T θStar η_s θ₀ t_s - θStar,
          ambientEigenvec T H_n hT hn ⟨n - 1, by omega⟩⟫_ℝ ^ 2 ≤ α) := by
  have hcoord : (fun j ↦ ⟪gdIter T θStar η_s θ₀ t_s - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) =
      gdCoord (subspaceEigenvalues T H_n hT hn)
        (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) η_s t_s :=
    funext fun j ↦ inner_gdIter_eq_gdCoord hT hInv hn h₀ η_s t_s j
  rw [empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η_s t_s] at hLow hHigh
  rw [hcoord, inner_gdIter_eq_gdCoord hT hInv hn h₀ η_s t_s ⟨n - 1, by omega⟩]
  exact technical_bound_small_lr hn2 hStrict (subspaceEigenvalues_pos T H_n hT hn) hStep hκ hιn
    (norm_sq_eq_sum_ambientEigenvec T H_n hT hn h₀) hα_pos hα hLow hHigh
end HilbertStepSizeBounds
end StepSizeTechnicalBounds

section ComputationalComplexity
/-- In the non-overshooting small-step regime `η_s * σ₀ ≤ 1`, `barAs` equals `1 - η_s * σ_{n-2}`. -/
theorem barAs_eq_of_mul_first_le_one {n : ℕ} (hn2 : 2 ≤ n) {σ : Fin n → ℝ} (hAnti : Antitone σ)
    {η_s : ℝ} (hηs : 0 ≤ η_s) (hle : η_s * σ ⟨0, by omega⟩ ≤ 1) :
    barAs hn2 σ η_s = 1 - η_s * σ ⟨n - 2, by omega⟩ := by
  have hord : σ ⟨n - 2, by omega⟩ ≤ σ ⟨0, by omega⟩ := hAnti (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [barAs_def, attenuation_def, attenuation_def, abs_of_nonneg (by nlinarith),
    abs_of_nonneg (by nlinarith), max_eq_right (by nlinarith)]
/-- For any `0 ≤ η_b` and antitone `σ`, `barAb` equals `max (η_b * σ₁ - 1) (1 - η_b * σ_{n-1})`. -/
theorem barAb_eq_max_sub {n : ℕ} (hn2 : 2 ≤ n) {σ : Fin n → ℝ} (hAnti : Antitone σ)
    {η_b : ℝ} (hηb : 0 ≤ η_b) :
    barAb hn2 σ η_b = max (η_b * σ ⟨1, hn2⟩ - 1) (1 - η_b * σ ⟨n - 1, by omega⟩) := by
  have hord := hAnti (Fin.mk_le_mk.mpr (by omega) : (⟨1, hn2⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
  rw [barAb_def, attenuation_def, attenuation_def]
  by_cases h1 : 1 - η_b * σ ⟨1, hn2⟩ ≤ 0
  · rw [abs_of_nonpos h1, show -(1 - η_b * σ ⟨1, hn2⟩) = η_b * σ ⟨1, hn2⟩ - 1 by ring]
    by_cases hn : 0 ≤ 1 - η_b * σ ⟨n - 1, by omega⟩
    · rw [abs_of_nonneg hn]
    · push Not at hn
      rw [abs_of_neg hn, max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
  · push Not at h1
    have hn : 0 < 1 - η_b * σ ⟨n - 1, by omega⟩ := by nlinarith
    rw [abs_of_pos h1, abs_of_pos hn, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
/-- Exact characterization `barAb hn2 σ η_b = η_b * σ₁ - 1 ↔ 2 / (σ₁ + σ_{n-1}) ≤ η_b`. -/
theorem barAb_eq_iff {n : ℕ} (hn2 : 2 ≤ n) {σ : Fin n → ℝ} (hAnti : Antitone σ)
    (hpos : ∀ i, 0 < σ i) {η_b : ℝ} (hηb : 0 ≤ η_b) :
    barAb hn2 σ η_b = η_b * σ ⟨1, hn2⟩ - 1 ↔ 2 / (σ ⟨1, hn2⟩ + σ ⟨n - 1, by omega⟩) ≤ η_b := by
  have hord := hAnti (Fin.mk_le_mk.mpr (by omega) : (⟨1, hn2⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
  have hsum_pos : 0 < σ ⟨1, hn2⟩ + σ ⟨n - 1, by omega⟩ := add_pos (hpos _) (hpos _)
  refine ⟨fun heq ↦ (div_le_iff₀ hsum_pos).mpr ?_, fun hge ↦ ?_⟩
  · have hle2 : 1 - η_b * σ ⟨n - 1, by omega⟩ ≤ η_b * σ ⟨1, hn2⟩ - 1 := by
      calc 1 - η_b * σ ⟨n - 1, by omega⟩
          ≤ attenuation η_b (σ ⟨n - 1, by omega⟩) := by rw [attenuation_def]; exact le_abs_self _
        _ ≤ barAb hn2 σ η_b := by rw [barAb_def]; exact le_max_right _ _
        _ = η_b * σ ⟨1, hn2⟩ - 1 := heq
    linarith
  · have h2le := (div_le_iff₀ hsum_pos).mp hge
    have h1 : attenuation η_b (σ ⟨1, hn2⟩) = η_b * σ ⟨1, hn2⟩ - 1 := by
      rw [attenuation_def, abs_of_nonpos (by nlinarith)]; ring
    have h2 : attenuation η_b (σ ⟨n - 1, by omega⟩) ≤ η_b * σ ⟨1, hn2⟩ - 1 := by
      rw [attenuation_def, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
    rw [barAb_def, h1, max_eq_left h2]
/-- For `3 ≤ n`, strictly decreasing eigenvalues, and `0 < η_b`, `barAb` is strictly positive. -/
theorem barAb_pos_of_three_le {n : ℕ} (hn3 : 3 ≤ n) {σ : Fin n → ℝ} (hStrict : StrictAnti σ)
    {η_b : ℝ} (hηb : 0 < η_b) : 0 < barAb (by omega) σ η_b := by
  have hlt : σ ⟨n - 1, by omega⟩ < σ ⟨1, by omega⟩ := hStrict (Fin.mk_lt_mk.mpr (by omega))
  rw [barAb_def, lt_max_iff, attenuation_def, attenuation_def, abs_pos, abs_pos]
  by_contra h; push Not at h; linarith [mul_lt_mul_of_pos_left hlt hηb, h.1, h.2]
/-- For `3 ≤ n`, strictly decreasing eigenvalues, and `0 < η_s`, `barAs` is strictly positive. -/
theorem barAs_pos_of_three_le {n : ℕ} (hn3 : 3 ≤ n) {σ : Fin n → ℝ} (hStrict : StrictAnti σ)
    {η_s : ℝ} (hηs : 0 < η_s) : 0 < barAs (by omega) σ η_s := by
  have hlt : σ ⟨n - 2, by omega⟩ < σ ⟨0, by omega⟩ := hStrict (Fin.mk_lt_mk.mpr (by omega))
  rw [barAs_def, lt_max_iff, attenuation_def, attenuation_def, abs_pos, abs_pos]
  by_contra h; push Not at h; linarith [mul_lt_mul_of_pos_left hlt hηs, h.1, h.2]
private lemma inv_gap_of_log_bound {L A B g : ℝ} {t : ℕ} (hL : 0 ≤ L) (hB : 0 < B)
    (hBA : B < A) (hg : 0 < g) (hdiff : A - B ≤ g)
    (ht : (1 / 2 : ℝ) * (L / Real.log (A / B)) ≤ (t : ℝ)) :
    Real.log (A / B) ≤ g / B ∧ (1 / 2 : ℝ) * L * B / g ≤ (t : ℝ) := by
  have hA : 0 < A := hB.trans hBA
  have hsub : A / B - 1 ≤ g / B := by
    rw [show A / B - 1 = (A - B) / B by field_simp [hB.ne']]
    exact div_le_div_of_nonneg_right hdiff hB.le
  have hlog_ub : Real.log (A / B) ≤ g / B :=
    (Real.log_le_sub_one_of_pos (div_pos hA hB)).trans hsub
  have hlog_pos : 0 < Real.log (A / B) := Real.log_pos ((one_lt_div hB).mpr hBA)
  refine ⟨hlog_ub, le_trans ?_ ht⟩
  rw [← mul_div_assoc, show (1 / 2 : ℝ) * L * B / g = ((1 / 2 : ℝ) * L) / (g / B) by
    field_simp [hB.ne', hg.ne']]
  exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_ub
section ComplexityTheorems
variable {n : ℕ} (hn2 : 2 ≤ n) {σ ι : Fin n → ℝ} (hStrict : StrictAnti σ) (hpos : ∀ i, 0 < σ i)
  {η_s η_b : ℝ} (hStep : StepSizeRange (by omega) σ η_s η_b)
include hStrict hpos hStep
/-- Simultaneous step-count lower bounds on `t_s` and `t_b` when `α ≤ alpha1` and
`0 < barAs`, `0 < barAb`. -/
theorem computational_complexity_bounds (hbar_s : 0 < barAs hn2 σ η_s)
    (hbar_b : 0 < barAb hn2 σ η_b) {κ_U : ℝ} (hκ : 1 ≤ κ_U) (hι0 : ι ⟨0, by omega⟩ ≠ 0)
    (hιn : ι ⟨n - 1, by omega⟩ ≠ 0) {normSq : ℝ} (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {α : ℝ}
    (hα_pos : 0 < α) (hα : α ≤ alpha1 hn2 σ κ_U η_s η_b ι normSq) {t_s t_b : ℕ}
    (hLow_s : α / 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_s t_s i ^ 2)
    (hHigh_s : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_s t_s i ^ 2 ≤ α)
    (hLow_b : α / 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_b t_b i ^ 2)
    (hHigh_b : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_b t_b i ^ 2 ≤ α) :
    (1 / 2 : ℝ) * (Real.log ((normSq / ι ⟨n - 1, by omega⟩ ^ 2) *
        max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ)) /
      Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s)) ≤ (t_s : ℝ) ∧
    (1 / 2 : ℝ) * (Real.log ((normSq / ι ⟨0, by omega⟩ ^ 2) * (4 * (n : ℝ) * κ_U)) /
      Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b)) ≤ (t_b : ℝ) := by
  have hα_both := alpha1_le_big_and_small hn2 σ κ_U η_s η_b ι normSq
  have hs := technical_bound_small_lr hn2 hStrict hpos hStep (by linarith) hιn hnormSq hα_pos
    (hα.trans hα_both.2) hLow_s hHigh_s
  have hb := technical_bound_big_lr hn2 hStrict hpos hStep hκ hι0 hnormSq hα_pos
    (hα.trans hα_both.1) hLow_b hHigh_b
  exact ⟨(hs.2.1 hbar_s).trans hs.1, (hb.2.1 hbar_b).trans hb.1⟩
/-- Inverse trailing spectral-gap bound `(t_s : ℝ) ≥ C_s * barAs / (η_s * (σ_{n-2} - σ_{n-1}))`
when `0 < barAs`. -/
theorem small_step_complexity_inv_gap (hbar : 0 < barAs hn2 σ η_s) {κ_U : ℝ} (hκ : 0 < κ_U)
    (hιn : ι ⟨n - 1, by omega⟩ ≠ 0) {normSq : ℝ} (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {α : ℝ}
    (hα_pos : 0 < α) (hα : α ≤ alpha1Small hn2 σ κ_U η_s ι normSq) {t_s : ℕ}
    (hLow : α / 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_s t_s i ^ 2)
    (hHigh : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_s t_s i ^ 2 ≤ α) :
    Real.log ((1 - η_s * σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s) ≤
        η_s * (σ ⟨n - 2, by omega⟩ - σ ⟨n - 1, by omega⟩) / barAs hn2 σ η_s ∧
      (1 / 2 : ℝ) * Real.log ((normSq / ι ⟨n - 1, by omega⟩ ^ 2) *
        max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ)) * barAs hn2 σ η_s /
        (η_s * (σ ⟨n - 2, by omega⟩ - σ ⟨n - 1, by omega⟩)) ≤ (t_s : ℝ) := by
  have hs := technical_bound_small_lr hn2 hStrict hpos hStep hκ hιn hnormSq hα_pos hα hLow hHigh
  have ht_log := (hs.2.1 hbar).trans hs.1
  have hηs := ((stepSizeRange_iff (by omega) σ η_s η_b).mp hStep).1
  have hatt_n := attenuation_small_last_eq hn2 hStrict hpos hStep
  have hBA : barAs hn2 σ η_s < 1 - η_s * σ ⟨n - 1, by omega⟩ :=
    hatt_n.1 ▸ barAs_lt_attenuation_last hn2 hStrict hpos hStep
  have hbar_ge : 1 - η_s * σ ⟨n - 2, by omega⟩ ≤ barAs hn2 σ η_s := by
    rw [barAs_def, attenuation_def, attenuation_def]; exact (le_abs_self _).trans (le_max_right _ _)
  have hgap := sub_pos.mpr (hStrict (Fin.mk_lt_mk.mpr (by omega) :
    (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩))
  have hratio : 1 ≤ normSq / ι ⟨n - 1, by omega⟩ ^ 2 := by
    rw [hnormSq, one_le_div (sq_pos_of_ne_zero hιn)]; exact single_sq_le_sum_sq ι _
  have hcond := condNum_ge_one (by omega) hStrict.antitone (hpos ⟨n - 1, by omega⟩)
  have hM_ge1 : 1 ≤ max (16 * (n : ℝ) * κ_U) (4 * condNum (by omega) σ) :=
    le_trans (by linarith) (le_max_right _ _)
  exact inv_gap_of_log_bound (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hratio hM_ge1))
    hbar hBA (mul_pos hηs hgap) (by linarith) ht_log
/-- Inverse leading spectral-gap bound `(t_b : ℝ) ≥ C_b * barAb / (η_b * (σ₀ - σ₁))` when
`0 < barAb`. -/
theorem big_step_complexity_inv_gap (hbar : 0 < barAb hn2 σ η_b)
    {κ_U : ℝ} (hκ : 1 ≤ κ_U) (hι0 : ι ⟨0, by omega⟩ ≠ 0) {normSq : ℝ}
    (hnormSq : normSq = ∑ i : Fin n, ι i ^ 2) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ alpha1Big hn2 σ κ_U η_b ι normSq) {t_b : ℕ}
    (hLow : α / 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_b t_b i ^ 2)
    (hHigh : (1 / 2 : ℝ) * ∑ i : Fin n, σ i * gdCoord σ ι η_b t_b i ^ 2 ≤ α) :
    Real.log (attenuation η_b (σ ⟨0, by omega⟩) / barAb hn2 σ η_b) ≤
        η_b * (σ ⟨0, by omega⟩ - σ ⟨1, hn2⟩) / barAb hn2 σ η_b ∧
      (1 / 2 : ℝ) * Real.log ((normSq / ι ⟨0, by omega⟩ ^ 2) * (4 * (n : ℝ) * κ_U)) *
        barAb hn2 σ η_b / (η_b * (σ ⟨0, by omega⟩ - σ ⟨1, hn2⟩)) ≤ (t_b : ℝ) := by
  have hb := technical_bound_big_lr hn2 hStrict hpos hStep hκ hι0 hnormSq hα_pos hα hLow hHigh
  have ht_log := (hb.2.1 hbar).trans hb.1
  have hStep' := (stepSizeRange_iff (by omega) σ η_s η_b).mp hStep
  have hηb := hStep'.1.trans (hStep'.2.1.trans hStep'.2.2.1)
  have hatt0 := attenuation_big_first_eq hn2 hStrict hpos hStep
  have hBA := barAb_lt_attenuation_first hn2 hStrict hpos hStep
  have hbar_ge : η_b * σ ⟨1, hn2⟩ - 1 ≤ barAb hn2 σ η_b := by
    rw [barAb_def, attenuation_def]
    linarith [neg_abs_le (1 - η_b * σ ⟨1, hn2⟩),
      le_max_left |1 - η_b * σ ⟨1, hn2⟩| (attenuation η_b (σ ⟨n - 1, by omega⟩))]
  have hgap : 0 < σ ⟨0, by omega⟩ - σ ⟨1, hn2⟩ :=
    sub_pos.mpr (hStrict (Fin.mk_lt_mk.mpr (by omega)))
  have hratio : 1 ≤ normSq / ι ⟨0, by omega⟩ ^ 2 := by
    rw [hnormSq, one_le_div (sq_pos_of_ne_zero hι0)]; exact single_sq_le_sum_sq ι _
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have h4nκ_ge1 : 1 ≤ 4 * (n : ℝ) * κ_U := by nlinarith
  exact inv_gap_of_log_bound (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hratio h4nκ_ge1))
    hbar hBA (mul_pos hηb hgap) (by linarith [hatt0.1, hbar_ge]) ht_log
end ComplexityTheorems
end ComputationalComplexity
end Papers.arxiv_2202_13733
