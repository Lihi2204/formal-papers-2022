module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03312.MarkovSDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Telescopic Log-Ratios, Riemann Sums, and Riemannian Geodesic Increment Limits

Asymptotic ingredients for the grid-level relative entropy of martingale diffusions on `[0, 1]`:
1. Telescopic endpoint log-ratio identity, `4 * |Real.log δ|` bound, and `1 / (2 * n)` limit.
2. Pathwise and expected right-endpoint uniform Riemann-sum limits on `C(unitInterval, ℝ)`.
3. Itô increment expansion of `lampertiTransform η 0` and limits of summed squared geodesic
   increments $d_\eta^2$ (`tendsto_half_sum_lampertiDist_sq_solvesMartingaleDiffSDE`,
   `tendsto_sum_lampertiDist_sq_canonicalDiffLaw`, `tendsto_half_sum_lampertiDist_sq_self`).

## Source correspondence
* `arXiv:2207.03312v2` (`Preprint.tex`): Section 2 proof of
  Theorem 1 (ll. 293–370, Equation (9) ll. 332–335) and Remark 2 (ll. 387–394).
-/

public section

namespace Papers.arxiv_2207_03312

open ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma fin_sum_sub_castSucc {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (v k.succ - v k.castSucc) = v (Fin.last n) - v 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl],
      ih (fun j : Fin (m + 1) ↦ v j.castSucc),
      show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl,
      show (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) from Fin.ext rfl]; ring

/-! ### 1. Telescopic endpoint log-ratio identity and scaled limit -/

section TelescopicLogRatio

variable {δ L : ℝ} {σ η : ℝ → ℝ}

/-- Telescoping sum identity for adjacent grid log-cross-ratios along `γ : C(unitInterval, ℝ)`. -/
theorem sum_log_coeff_ratio_telescope (hσ : ∀ u : ℝ, σ u ≠ 0) (hη : ∀ u : ℝ, η u ≠ 0)
    {n : ℕ} (hn : 0 < n) (γ : C(unitInterval, ℝ)) :
    ∑ k : Fin n, Real.log ((σ (γ (gridTime n k.castSucc)) * η (γ (gridTime n k.succ))) /
        (σ (γ (gridTime n k.succ)) * η (γ (gridTime n k.castSucc)))) =
      Real.log ((σ (γ 0) * η (γ 1)) / (σ (γ 1) * η (γ 0))) := by
  let v (j : Fin (n + 1)) : ℝ := Real.log (η (γ (gridTime n j))) - Real.log (σ (γ (gridTime n j)))
  have hterm (k : Fin n) : Real.log ((σ (γ (gridTime n k.castSucc)) * η (γ (gridTime n k.succ))) /
      (σ (γ (gridTime n k.succ)) * η (γ (gridTime n k.castSucc)))) = v k.succ - v k.castSucc := by
    rw [Real.log_div (mul_ne_zero (hσ _) (hη _)) (mul_ne_zero (hσ _) (hη _)),
      Real.log_mul (hσ _) (hη _), Real.log_mul (hσ _) (hη _)]; dsimp only [v]; ring
  simp_rw [hterm]; rw [fin_sum_sub_castSucc]; dsimp only [v]
  rw [gridTime_apply_last hn, gridTime_apply_zero,
    Real.log_div (mul_ne_zero (hσ _) (hη _)) (mul_ne_zero (hσ _) (hη _)),
    Real.log_mul (hσ _) (hη _), Real.log_mul (hσ _) (hη _)]; ring

/-- Uniform bound `|Real.log (σ u)| ≤ |Real.log δ|` under `IsBoundedC2Coeff δ L σ`. -/
theorem abs_log_le_of_isBoundedC2Coeff (hσ : IsBoundedC2Coeff δ L σ) (u : ℝ) :
    |Real.log (σ u)| ≤ |Real.log δ| := by
  rw [abs_of_nonpos (Real.log_nonpos hσ.delta_pos.le hσ.delta_le_one), abs_le]
  exact ⟨by linarith [Real.log_le_log hσ.delta_pos (hσ.delta_lt u).le],
    (Real.log_le_log (hσ.pos u) (hσ.lt_delta_inv u).le).trans_eq (Real.log_inv δ)⟩

/-- Uniform bound `|Real.log (σ a / η b)| ≤ 2 * |Real.log δ|` under `IsRegDiffCoeffPair`. -/
theorem abs_log_div_le_of_isRegDiffCoeffPair (h : IsRegDiffCoeffPair δ L σ η) (a b : ℝ) :
    |Real.log (σ a / η b)| ≤ 2 * |Real.log δ| := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  rw [Real.log_div (hσ.ne_zero a) (hη.ne_zero b)]
  linarith [abs_sub (Real.log (σ a)) (Real.log (η b)),
    abs_log_le_of_isBoundedC2Coeff hσ a, abs_log_le_of_isBoundedC2Coeff hη b]

/-- Uniform bound `|log ((σ a * η b) / (σ b * η a))| ≤ 4 * |log δ|` under `IsRegDiffCoeffPair`. -/
theorem abs_log_cross_ratio_le_of_isRegDiffCoeffPair (h : IsRegDiffCoeffPair δ L σ η) (a b : ℝ) :
    |Real.log ((σ a * η b) / (σ b * η a))| ≤ 4 * |Real.log δ| := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  rw [show (σ a * η b) / (σ b * η a) = (σ a / η a) / (σ b / η b) by
      field_simp [hσ.ne_zero a, hσ.ne_zero b, hη.ne_zero a, hη.ne_zero b],
    Real.log_div (div_ne_zero (hσ.ne_zero a) (hη.ne_zero a))
      (div_ne_zero (hσ.ne_zero b) (hη.ne_zero b))]
  linarith [abs_sub (Real.log (σ a / η a)) (Real.log (σ b / η b)),
    abs_log_div_le_of_isRegDiffCoeffPair h a a, abs_log_div_le_of_isRegDiffCoeffPair h b b]

/-- Integrability of the two-point log-cross-ratio on `C(unitInterval, ℝ)` under any finite `Q`. -/
theorem integrable_log_cross_ratio (h : IsRegDiffCoeffPair δ L σ η)
    (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] (s t : unitInterval) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦
      Real.log ((σ (γ s) * η (γ t)) / (σ (γ t) * η (γ s)))) Q := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hc1 := hσ.continuous.comp (continuous_coordProc s)
  have hc2 := hη.continuous.comp (continuous_coordProc t)
  have hc3 := hσ.continuous.comp (continuous_coordProc t)
  have hc4 := hη.continuous.comp (continuous_coordProc s)
  have hcont := ((hc1.mul hc2).div (hc3.mul hc4) fun _ ↦ mul_ne_zero (hσ.ne_zero _)
    (hη.ne_zero _)).log fun _ ↦ div_ne_zero (mul_ne_zero (hσ.ne_zero _) (hη.ne_zero _))
      (mul_ne_zero (hσ.ne_zero _) (hη.ne_zero _))
  refine Integrable.of_bound hcont.aestronglyMeasurable (4 * |Real.log δ|) (.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_log_cross_ratio_le_of_isRegDiffCoeffPair h (γ s) (γ t)

/-- Vanishing `1 / (2 * n)`-scaled endpoint log-cross-ratio expectation limit as `n → ∞`. -/
theorem tendsto_inv_two_mul_integral_log_endpoint_zero (σ η : ℝ → ℝ)
    (Q : Measure C(unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ (1 / (2 * (n : ℝ))) *
      ∫ γ, Real.log ((σ (γ 0) * η (γ 1)) / (σ (γ 1) * η (γ 0))) ∂Q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) = fun n : ℕ ↦ (2 : ℝ)⁻¹ * (n : ℝ)⁻¹ by ext n; ring,
      show (0 : ℝ) = (2 : ℝ)⁻¹ * 0 by ring]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [zero_mul] using h1.mul tendsto_const_nhds

/-- Scaled vanishing limit of the summed grid log-cross-ratio expectations under any finite `Q`. -/
theorem tendsto_inv_two_mul_sum_integral_log_cross_ratio_zero (h : IsRegDiffCoeffPair δ L σ η)
    (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] :
    Tendsto (fun n : ℕ ↦ (1 / (2 * (n : ℝ))) * ∑ k : Fin n,
      ∫ γ, Real.log ((σ (γ (gridTime n k.castSucc)) * η (γ (gridTime n k.succ))) /
        (σ (γ (gridTime n k.succ)) * η (γ (gridTime n k.castSucc)))) ∂Q) atTop (𝓝 0) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  refine (tendsto_inv_two_mul_integral_log_endpoint_zero σ η Q).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ congrArg ((1 / (2 * (n : ℝ))) * ·) ?_⟩)
  rw [← integral_finset_sum_fun _ fun k _ ↦
    integrable_log_cross_ratio h Q (gridTime n k.castSucc) (gridTime n k.succ)]
  exact (integral_congr_ae (.of_forall fun γ ↦
    sum_log_coeff_ratio_telescope hσ.ne_zero hη.ne_zero hn γ)).symm

end TelescopicLogRatio

/-! ### 2. Uniform right-endpoint Riemann sums and log-ratio expectations -/

section RiemannSumLogRatio

/-- Equality of `∫ s : unitInterval, f (coordProc s γ)` with `∫ s in 0..1` on `unitPathExtend`. -/
theorem integral_unitInterval_eq_intervalIntegral_unitPathExtend (f : ℝ → ℝ)
    (γ : C(unitInterval, ℝ)) :
    (∫ s : unitInterval, f (coordProc s γ)) =
      ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal) := by
  have hmap := unitInterval.measurableEmbedding_coe.integral_map
    (μ := (volume : Measure unitInterval)) (g := fun s : ℝ ↦ f (unitPathExtend γ s.toNNReal))
  rw [unitInterval.measurePreserving_coe.map_eq] at hmap
  have hlhs : (∫ s : unitInterval, f (unitPathExtend γ (s : ℝ).toNNReal)) =
      ∫ s : unitInterval, f (coordProc s γ) := integral_congr_ae (.of_forall fun s ↦ by
    dsimp only; rw [show (s : ℝ).toNNReal = unitInterval.toNNReal s by ext; simp [s.2.1],
      unitPathExtend_of_unitInterval, coordProc_apply])
  rw [← hlhs, ← hmap, intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_Icc_eq_integral_Ioc

/-- Pathwise right-endpoint uniform Riemann-sum limit along `γ : C(unitInterval, ℝ)`. -/
theorem tendsto_riemannSum_unitPathExtend {f : ℝ → ℝ} (hf : Continuous f) (γ : C(unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (γ (gridTime n k.succ))) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal))) := by
  let F (s : ℝ) : ℝ := f (unitPathExtend γ s.toNNReal)
  have hFc : Continuous F := hf.comp ((continuous_unitPathExtend γ).comp continuous_real_toNNReal)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hf.comp γ.continuous)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀_pos
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := (Nat.zero_lt_succ N).trans_le hn
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let a (k : ℕ) : ℝ := (k : ℝ) / n
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume) (a := a)
    (n := n) fun k _ ↦ hFc.intervalIntegrable (μ := volume) _ _
  rw [show a 0 = 0 by simp [a], show a n = 1 by simp [a, hnr_pos.ne']] at hadj
  rw [Real.dist_eq, ← hadj, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (g := fun _ : Fin n ↦ (ε / 2) * (n : ℝ)⁻¹) fun k _ ↦ ?_)).trans_lt ?_
  · have hlen : a (k.val + 1) - a k.val = (n : ℝ)⁻¹ := by
      dsimp only [a]; push_cast; field_simp [hnr_pos.ne']; ring
    rw [show (n : ℝ)⁻¹ * f (γ (gridTime n k.succ)) =
        ∫ _ in a k.val..a (k.val + 1), f (γ (gridTime n k.succ)) by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul],
      ← intervalIntegral.integral_sub intervalIntegrable_const
        (hFc.intervalIntegrable (μ := volume) _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs ↦ ?_).trans_eq
      (by rw [hlen, abs_of_pos (inv_pos.mpr hnr_pos)])
    rw [uIoc_of_le (by linarith [inv_pos.mpr hnr_pos] : a k.val ≤ a (k.val + 1))] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(div_nonneg k.val.cast_nonneg hnr_pos.le).trans hs.1.le,
      hs.2.trans ((div_le_one₀ hnr_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt k.2))⟩
    have hFs : F s = f (γ ⟨s, hs01⟩) := by
      dsimp only [F]; rw [unitPathExtend_apply]; congr 2; ext
      simp [max_eq_left hs01.1, min_eq_left hs01.2]
    rw [hFs, Real.norm_eq_abs, ← Real.dist_eq]; refine (hδ₀ ?_).le
    rw [Subtype.dist_eq, Real.dist_eq, gridTime_coe_of_ne_zero hn_pos.ne',
      Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hlo : (k.val : ℝ) / n < s := hs.1
    have hhi : s ≤ ((k.val : ℝ) + 1) / n := by simpa [a] using hs.2
    have hsub : ((k.val : ℝ) + 1) / n - s ≤ (n : ℝ)⁻¹ := by rw [add_div, one_div]; linarith
    dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
    exact (hsub.trans (one_div (n : ℝ) ▸ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hn))).trans_lt hN
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ hnr_pos.ne', mul_one]; exact half_lt_self hε

private lemma aestronglyMeasurable_intervalIntegral_unitPathExtend {f : ℝ → ℝ} (hf : Continuous f)
    (μ : Measure C(unitInterval, ℝ)) :
    AEStronglyMeasurable
      (fun γ : C(unitInterval, ℝ) ↦ ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal)) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (γ : C(unitInterval, ℝ)) ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (γ (gridTime n k.succ)))
    (fun n ↦ ?_) (.of_forall fun γ ↦ tendsto_riemannSum_unitPathExtend hf γ)
  exact (show Continuous (fun γ : C(unitInterval, ℝ) ↦
    (n : ℝ)⁻¹ * ∑ k : Fin n, f (coordProc (gridTime n k.succ) γ)) by fun_prop).aestronglyMeasurable

private lemma tendsto_integral_riemannSum_of_bdd {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ u : ℝ, |f u| ≤ B) (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ γ, f (γ (gridTime n k.succ)) ∂Q) atTop
      (𝓝 (∫ γ, (∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal)) ∂Q)) := by
  let R (n : ℕ) (γ : C(unitInterval, ℝ)) : ℝ :=
    (n : ℝ)⁻¹ * ∑ k : Fin n, f (coordProc (gridTime n k.succ) γ)
  have hbound (n : ℕ) : ∀ᵐ γ ∂Q, ‖R n γ‖ ≤ B := .of_forall fun γ ↦ by
    by_cases hn : n = 0
    · subst hn; simpa [R] using (abs_nonneg (f 0)).trans (hB 0)
    · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hnr)]
      exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hnr).le).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hB _)
          (inv_pos.mpr hnr).le)).trans_eq (by simp [hn])
  refine (tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ (show Continuous (R n) by fun_prop).aestronglyMeasurable) (integrable_const B) hbound
    (.of_forall fun γ ↦ tendsto_riemannSum_unitPathExtend hf γ)).congr fun n ↦ ?_
  dsimp only [R, coordProc_apply]
  rw [integral_const_mul, integral_finset_sum_fun _ fun k _ ↦
    Integrable.of_bound (hf.comp (continuous_coordProc (gridTime n k.succ))).aestronglyMeasurable B
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hB _)]

private lemma continuous_log_div_of_pair {δ L : ℝ} {σ η : ℝ → ℝ} (h : IsRegDiffCoeffPair δ L σ η) :
    Continuous (fun u : ℝ ↦ Real.log (σ u / η u)) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  exact (hσ.continuous.div hη.continuous hη.ne_zero).log fun u ↦
    div_ne_zero (hσ.ne_zero u) (hη.ne_zero u)

/-- Integrability of `γ ↦ Real.log (σ (γ t) / η (γ t))` under any finite measure `Q`. -/
theorem integrable_log_coeff_div {δ L : ℝ} {σ η : ℝ → ℝ} (h : IsRegDiffCoeffPair δ L σ η)
    (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] (t : unitInterval) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦ Real.log (σ (γ t) / η (γ t))) Q :=
  Integrable.of_bound
    ((continuous_log_div_of_pair h).comp (continuous_coordProc t)).aestronglyMeasurable
    (2 * |Real.log δ|) (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_log_div_le_of_isRegDiffCoeffPair h _ _)

/-- Dominated-convergence limit of expected uniform right-endpoint Riemann sums of `log (σ / η)`. -/
theorem tendsto_integral_riemannSum_log_ratio {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ γ, Real.log (σ (γ (gridTime n k.succ)) / η (γ (gridTime n k.succ))) ∂Q)
      atTop (𝓝 (∫ γ, (∫ s in (0 : ℝ)..1,
        Real.log (σ (unitPathExtend γ s.toNNReal) / η (unitPathExtend γ s.toNNReal))) ∂Q)) :=
  tendsto_integral_riemannSum_of_bdd (continuous_log_div_of_pair h)
    (fun u ↦ abs_log_div_le_of_isRegDiffCoeffPair h u u) Q

/-- Change-of-variables identity for `processUnitLaw S M` expectations of `∫ s in 0..1` observables
along a `SolvesMartingaleDiffSDE` solution `M`. -/
theorem integral_processUnitLaw_intervalIntegral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω}
    {hB : IsFilteredPreBrownianReal ℱ B S} {σ₀ : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ₀ x M) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ γ, (∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal)) ∂(processUnitLaw S M) =
      ∫ ω, (∫ s in (0 : ℝ)..1, f (M s.toNNReal ω)) ∂S := by
  rw [integral_processUnitLaw S hM.ae_continuous
    (fun t ↦ ((hM.adapted t).mono (ℱ.le t) le_rfl).aemeasurable)
    (aestronglyMeasurable_intervalIntegral_unitPathExtend hf (processUnitLaw S M))]
  refine integral_congr_ae (hM.ae_continuous.mono fun ω hcω ↦
    intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hs
  rw [unitPathExtend_of_le_one _ (Real.toNNReal_le_one.mpr hs.2),
    aeUnitIntervalRestrict_apply_of_continuous hcω]; rfl

/-- Filtered-process Riemann-sum log-ratio limit for any `SolvesMartingaleDiffSDE` solution `M`. -/
theorem tendsto_integral_riemannSum_log_ratio_solvesMartingaleDiffSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
    {δ L : ℝ} {σ η σ₀ : ℝ → ℝ} (h : IsRegDiffCoeffPair δ L σ η) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ₀ x M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ ω, Real.log (σ (M (unitInterval.toNNReal (gridTime n k.succ)) ω) /
          η (M (unitInterval.toNNReal (gridTime n k.succ)) ω)) ∂S)
      atTop (𝓝 (∫ ω, (∫ s in (0 : ℝ)..1,
        Real.log (σ (M s.toNNReal ω) / η (M s.toNNReal ω))) ∂S)) := by
  have := hM.isProbabilityMeasure_processUnitLaw
  have hf := continuous_log_div_of_pair h
  have hlim := tendsto_integral_riemannSum_log_ratio h (processUnitLaw S M)
  rw [integral_processUnitLaw_intervalIntegral_eq hM hf] at hlim
  refine hlim.congr fun n ↦ congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_processUnitLaw S hM.ae_continuous
    (fun t ↦ ((hM.adapted t).mono (ℱ.le t) le_rfl).aemeasurable)
    (f := fun γ : C(unitInterval, ℝ) ↦
      Real.log (σ (γ (gridTime n k.succ)) / η (γ (gridTime n k.succ))))
    (hf.comp (continuous_coordProc (gridTime n k.succ))).aestronglyMeasurable]
  exact integral_congr_ae (hM.ae_continuous.mono fun _ hcω ↦ by
    dsimp only; rw [aeUnitIntervalRestrict_apply_toNNReal hcω])

end RiemannSumLogRatio

/-! ### 3. Riemannian geodesic squared-increment sums and quadratic variation -/

section GeodesicIncrementSum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
  {δ₁ L₁ δ₂ L₂ δ L : ℝ} {σ η : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ}

private lemma integral_Ioc_nnvolume_eq_intervalIntegral' {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    (∫ s in Ioc 0 T, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := timeMeasure T) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [map_coe_timeMeasure] at hmap
  rw [show nnvolume.restrict (Ioc 0 T) = timeMeasure T by rw [timeMeasure_def, nnvolume_def],
    intervalIntegral.integral_of_le T.coe_nonneg, hmap]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma brownianIntegrable_stopped_ratio [IsFiniteMeasure S]
    (hσ : IsBoundedC2Coeff δ₁ L₁ σ) (hη : IsBoundedC2Coeff δ₂ L₂ η)
    (hM : IsStronglyPredictable ℱ M) :
    BrownianIntegrable ℱ S (fun s ω ↦ if s ≤ 1 then σ (M s ω) / η (M s ω) else 0) := by
  have hsp : IsStronglyPredictable ℱ (fun s ω ↦ σ (M s ω) / η (M s ω)) :=
    (hσ.continuous.div hη.continuous hη.ne_zero).comp_stronglyMeasurable hM
  refine BrownianIntegrable.ite_le_const ⟨hsp, fun T ↦
    MemLp.of_bound (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable (δ₁⁻¹ / δ₂)
      (.of_forall fun p ↦ ?_)⟩ 1
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_of_pos (div_pos (hσ.pos _) (hη.pos _))]
  exact div_le_div₀ (inv_pos.mpr hσ.delta_pos).le (hσ.lt_delta_inv _).le
    hη.delta_pos (hη.delta_lt _).le

/-- Almost-sure Itô increment identity on `[0, 1]` for `lampertiTransform η 0 (M t ω)`. -/
theorem ae_lampertiTransform_sub_solvesMartingaleDiffSDE (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    let H : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if u ≤ 1 then σ (M u ω') / η (M u ω') else 0
    ∀ᵐ ω ∂S, ∀ s t : ℝ≥0, s ≤ t → t ≤ 1 →
      lampertiTransform η 0 (M t ω) - lampertiTransform η 0 (M s ω) =
        (hB.itoIntegral H t ω - hB.itoIntegral H s ω) -
          (1 / 2 : ℝ) * ∫ u in (s : ℝ)..(t : ℝ),
            (deriv η (M u.toNNReal ω) / (η (M u.toNNReal ω)) ^ 2) * (σ (M u.toNNReal ω)) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro H
  let F := lampertiTransform η 0; let H₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ 1 then σ (M s ω) else 0
  let dr (u : ℝ) : ℝ := (deriv η u / (η u) ^ 2) * (σ u) ^ 2
  have hdr_c : Continuous dr := (hη.continuous_deriv.div (hη.continuous.pow 2) fun _ ↦
    pow_ne_zero 2 (hη.ne_zero _)).mul (hσ.continuous.pow 2)
  have hH₀ : BrownianIntegrable ℱ S H₀ := hM.brownianIntegrable.ite_le_const 1
  have hH := brownianIntegrable_stopped_ratio (S := S) hσ hη hM.isStronglyPredictable
  let Mtilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + hB.itoIntegral H₀ t ω
  have hIto_stop := hB.itoIntegral_indicator_Iic_indist hM.ae_continuous_B hM.brownianIntegrable 1
  have hMtilde_cont : ∀ᵐ ω ∂S, Continuous (fun t ↦ Mtilde t ω) :=
    (hB.ae_continuous_itoIntegral hM.ae_continuous_B hH₀).mono fun _ hω ↦ continuous_const.add hω
  have hM_eq_Mtilde : ∀ᵐ ω ∂S, ∀ t ≤ (1 : ℝ≥0), M t ω = Mtilde t ω := by
    have hae_q : ∀ᵐ ω ∂S, ∀ q : ℚ,
        M (min (q : ℝ).toNNReal 1) ω = Mtilde (min (q : ℝ).toNNReal 1) ω :=
      ae_all_iff.mpr fun q ↦ by
        filter_upwards [hM.ae_eq_itoIntegral (min_le_right (q : ℝ).toNNReal 1),
          hIto_stop.ae_eq_eval (min (q : ℝ).toNNReal 1)] with ω h1 h2
        change M _ ω = x + hB.itoIntegral H₀ _ ω; rw [h1, h2, min_eq_left (min_le_right _ _)]
    filter_upwards [hM.ae_continuous, hMtilde_cont, hae_q] with ω hcM hcMt hq t ht
    have hfun := (Rat.denseRange_cast (𝕜 := ℝ)).equalizer
      (hcM.comp (continuous_real_toNNReal.min continuous_const))
      (hcMt.comp (continuous_real_toNNReal.min continuous_const)) (funext hq)
    simpa [Real.toNNReal_coe, min_eq_left ht] using congrFun hfun (t : ℝ)
  have hMtilde_sp : IsStronglyPredictable ℱ Mtilde := stronglyMeasurable_const.add
    (hB.isStronglyPredictable_itoIntegral hM.ae_continuous_B hH₀)
  have hMtilde_ito : IsItoProcess ℱ B S Mtilde 0 H₀ := by
    refine ⟨hB, hM.ae_continuous_B, hMtilde_sp, hMtilde_cont, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hH₀.locallyBrownianIntegrable, ?_⟩
    filter_upwards [hB.itoIntegral_zero_ae_eq hM.ae_continuous_B hH₀,
      hB.localItoIntegral_eq_itoIntegral_indist hM.ae_continuous_B hH₀] with ω h0 hloc t
    have h0' : hB.itoIntegral H₀ 0 ω = 0 := h0
    have hloc' : hB.localItoIntegral H₀ t ω = hB.itoIntegral H₀ t ω := hloc t
    simp only [Mtilde, Pi.zero_apply, integral_zero, h0', hloc', add_zero]
  have hF_ito := hMtilde_ito.comp_contDiff (contDiff_lampertiTransform hη.contDiff_one hη.pos 0)
  let Gdiff : ℝ≥0 → Ω → ℝ := fun u ω ↦ deriv F (Mtilde u ω) * H₀ u ω
  have hGdiff_bi : BrownianIntegrable ℱ S Gdiff := by
    have hsp : IsStronglyPredictable ℱ Gdiff :=
      (((contDiff_lampertiTransform hη.contDiff_one hη.pos 0).continuous_deriv
        one_le_two).comp_stronglyMeasurable hMtilde_sp).mul hH₀.isStronglyPredictable
    refine ⟨hsp, fun T ↦ MemLp.of_bound (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable
        (δ₂⁻¹ * δ₁⁻¹) (.of_forall fun p ↦ ?_)⟩
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul,
      deriv_lampertiTransform hη.contDiff_one hη.pos 0 (Mtilde p.1 p.2), one_div,
      abs_of_pos (inv_pos.mpr (hη.pos _))]
    have h2 : |H₀ p.1 p.2| ≤ δ₁⁻¹ := by
      dsimp only [H₀]; split_ifs
      · rw [abs_of_pos (hσ.pos _)]; exact (hσ.lt_delta_inv _).le
      · rw [abs_zero]; exact (inv_pos.mpr hσ.delta_pos).le
    exact mul_le_mul (inv_anti₀ hη.delta_pos (hη.delta_lt _).le) h2
      (abs_nonneg _) (inv_pos.mpr hη.delta_pos).le
  have hIto_G : hB.localItoIntegral Gdiff ≡ᵐ[S] hB.itoIntegral H := by
    refine (hB.localItoIntegral_eq_itoIntegral_indist hM.ae_continuous_B hGdiff_bi).trans
      (hB.itoIntegral_congr_indist hM.ae_continuous_B hGdiff_bi hH.isStronglyPredictable fun T ↦ ?_)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hM_eq_Mtilde] with p hp
    change deriv F (Mtilde p.1 p.2) * H₀ p.1 p.2 = H p.1 p.2
    dsimp only [F, H₀, H]; split_ifs with hp1
    · rw [← hp p.1 hp1, deriv_lampertiTransform hη.contDiff_one hη.pos 0, one_div_mul_eq_div]
    · rw [mul_zero]
  filter_upwards [hM.ae_continuous, hM_eq_Mtilde, hF_ito.eq_indist, hIto_G] with
    ω hcM heq hito hG s t hst ht1
  have hpoint (r : ℝ≥0) (hr : r ≤ 1) : F (M r ω) = F (Mtilde 0 ω) -
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(r : ℝ), dr (M u.toNNReal ω)) + hB.itoIntegral H r ω := by
    have hr_ito := hito r; have hGr : hB.localItoIntegral Gdiff r ω = hB.itoIntegral H r ω := hG r
    have hcongr : (∫ u in Ioc 0 r, (deriv F (Mtilde u ω) * (0 : ℝ≥0 → Ω → ℝ) u ω +
          (1 / 2) * deriv (deriv F) (Mtilde u ω) * H₀ u ω ^ 2) ∂nnvolume) =
        ∫ u in Ioc 0 r, (-(1 / 2 : ℝ) * dr (M u ω)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        have hu1 : u ≤ 1 := hu.2.trans hr
        simp only [Pi.zero_apply, mul_zero, zero_add]; dsimp only [F, H₀, dr]
        rw [← heq u hu1, ite_eq_left_iff.mpr fun h ↦ absurd hu1 h,
          deriv_deriv_lampertiTransform hη.contDiff_one hη.pos 0]; ring
    dsimp only [F]; rw [heq r hr, hr_ito, hGr, hcongr, integral_Ioc_nnvolume_eq_intervalIntegral',
      intervalIntegral.integral_const_mul]; ring
  have hc_dr : Continuous (fun u : ℝ ↦ dr (M u.toNNReal ω)) :=
    hdr_c.comp (hcM.comp continuous_real_toNNReal)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc_dr.intervalIntegrable (μ := volume) 0 s) (hc_dr.intervalIntegrable (μ := volume) s t)
  change F (M t ω) - F (M s ω) = (hB.itoIntegral H t ω - hB.itoIntegral H s ω) -
    (1 / 2 : ℝ) * ∫ u in (s : ℝ)..(t : ℝ), dr (M u.toNNReal ω)
  rw [hpoint t ht1, hpoint s (hst.trans ht1)]; linarith [hadj]

private lemma integral_abs_le_sqrt_integral_sq [IsProbabilityMeasure S] {f : Ω → ℝ}
    (hf : MemLp f 2 S) : ∫ ω, |f ω| ∂S ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂S) := by
  let m : ℝ := ∫ ω, |f ω| ∂S
  have hm0 : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have hf1 : Integrable (fun ω ↦ |f ω|) S := (hf.integrable one_le_two).norm
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) S := hf.integrable_sq
  have hnonneg : 0 ≤ ∫ ω, ((f ω ^ 2 - 2 * m * |f ω|) + m ^ 2) ∂S :=
    integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ by nlinarith [sq_nonneg (|f ω| - m), sq_abs (f ω)]
  rw [integral_add (f := fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) (g := fun _ ↦ m ^ 2)
      (hf2.sub (hf1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * m * |f ω|) hf2 (hf1.const_mul (2 * m)),
    integral_const_mul, integral_const] at hnonneg
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  change m ≤ _; rw [← Real.sqrt_sq hm0]
  exact Real.sqrt_le_sqrt (by change 0 ≤ _ - 2 * m * m + _ at hnonneg; nlinarith)

private lemma integral_timeMeasure_prod_stopped_ratio_sq (S : Measure Ω) [IsProbabilityMeasure S]
    (hσ : IsBoundedC2Coeff δ₁ L₁ σ) (hη : IsBoundedC2Coeff δ₂ L₂ η)
    (hMsp : IsStronglyPredictable ℱ M) {t : ℝ≥0} (ht : t ≤ 1) :
    let H : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ 1 then σ (M u ω) / η (M u ω) else 0
    (∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod S)) =
      ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) ∂S ∧
    Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ),
      (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) S := by
  intro H
  have hint_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod S) :=
    ((brownianIntegrable_stopped_ratio (S := S) hσ hη hMsp).memLp_timeMeasure t).integrable_sq
  have hslice : (fun ω : Ω ↦ ∫ s, (H s ω) ^ 2 ∂(timeMeasure t)) =
      fun ω : Ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2 := by
    ext ω
    rw [show timeMeasure t = nnvolume.restrict (Ioc 0 t) by rw [timeMeasure_def, nnvolume_def]]
    have hcongr : (∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 t, (σ (M s ω) / η (M s ω)) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [H, hs.2.trans ht]
    rw [hcongr, integral_Ioc_nnvolume_eq_intervalIntegral']
  exact ⟨by rw [MeasureTheory.integral_prod_symm _ hint_prod, hslice],
    by rw [← hslice]; exact hint_prod.integral_prod_right⟩

private lemma lampertiDist_sq_step_estimate (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    {s t : unitInterval} (hst : s ≤ t) :
    let H : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if u ≤ 1 then σ (M u ω') / η (M u ω') else 0
    let s_nn := unitInterval.toNNReal s; let t_nn := unitInterval.toNNReal t
    let Δ := (t : ℝ) - (s : ℝ); let C_D := L₂ / (δ₂ ^ 2 * δ₁ ^ 2); let C_I := δ₁⁻¹ / δ₂
    Integrable (fun ω ↦ lampertiDist η (M s_nn ω) (M t_nn ω) ^ 2) S ∧
      |(∫ ω, lampertiDist η (M s_nn ω) (M t_nn ω) ^ 2 ∂S) -
          ((∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t_nn).prod S)) -
            (∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure s_nn).prod S)))| ≤
        C_D * C_I * Δ * Real.sqrt Δ + (1 / 4 : ℝ) * C_D ^ 2 * Δ ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro H s_nn t_nn Δ C_D C_I
  have hst_nn : s_nn ≤ t_nn := NNReal.coe_le_coe.mp hst
  have ht1 : t_nn ≤ 1 := NNReal.coe_le_coe.mp t.2.2
  have hs1 : s_nn ≤ 1 := NNReal.coe_le_coe.mp s.2.2
  have hΔ_eq : (t_nn : ℝ) - (s_nn : ℝ) = Δ := rfl; have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hst
  have hCD0 : 0 ≤ C_D := div_nonneg hη.L_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hCI0 : 0 ≤ C_I := div_nonneg (inv_pos.mpr hσ.delta_pos).le hη.delta_pos.le
  have hH := brownianIntegrable_stopped_ratio (S := S) hσ hη hM.isStronglyPredictable
  let I_inc (ω : Ω) : ℝ := hB.itoIntegral H t_nn ω - hB.itoIntegral H s_nn ω
  let D_inc (ω : Ω) : ℝ := ∫ u in (s_nn : ℝ)..(t_nn : ℝ),
    (deriv η (M u.toNNReal ω) / (η (M u.toNNReal ω)) ^ 2) * (σ (M u.toNNReal ω)) ^ 2
  have hI_lp : MemLp I_inc 2 S := (hB.memLp_itoIntegral hM.ae_continuous_B hH t_nn).sub
    (hB.memLp_itoIntegral hM.ae_continuous_B hH s_nn)
  have hFc := (contDiff_lampertiTransform hη.contDiff_one hη.pos 0).continuous
  have hF_meas := (hFc.measurable.comp ((hM.adapted t_nn).mono (ℱ.le t_nn) le_rfl)).sub
    (hFc.measurable.comp ((hM.adapted s_nn).mono (ℱ.le s_nn) le_rfl))
  have hae_sub := ae_lampertiTransform_sub_solvesMartingaleDiffSDE hσ hη hM
  have hD_aesm : AEStronglyMeasurable D_inc S :=
    ((hI_lp.aestronglyMeasurable.sub hF_meas.aestronglyMeasurable).const_mul 2).congr
      (hae_sub.mono fun ω hω ↦ by
        have h1 := hω s_nn t_nn hst_nn ht1
        change 2 * (I_inc ω - (lampertiTransform η 0 (M t_nn ω) -
          lampertiTransform η 0 (M s_nn ω))) = D_inc ω; linarith [h1])
  have hD_bdd (ω : Ω) : |D_inc ω| ≤ C_D * Δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s_nn : ℝ)) (b := (t_nn : ℝ))
      (C := C_D) (f := fun u : ℝ ↦ (deriv η (M u.toNNReal ω) / (η (M u.toNNReal ω)) ^ 2) *
        (σ (M u.toNNReal ω)) ^ 2) fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_pos (hη.pos _), abs_of_pos (hσ.pos _)]
      exact (mul_le_mul (div_le_div₀ hη.L_pos.le (hη.abs_deriv_lt _).le (sq_pos_of_pos hη.delta_pos)
        (pow_le_pow_left₀ hη.delta_pos.le (hη.delta_lt _).le 2))
        (pow_le_pow_left₀ (hσ.pos _).le (hσ.lt_delta_inv _).le 2)
        (sq_nonneg _) (div_nonneg hη.L_pos.le (sq_nonneg _))).trans_eq
        (by dsimp only [C_D]; rw [inv_pow, div_mul_eq_div_div_swap]; ring)
    rwa [Real.norm_eq_abs, hΔ_eq, abs_of_nonneg hΔ0] at h
  have hID_int : Integrable (fun ω ↦ I_inc ω * D_inc ω) S :=
    (((hI_lp.integrable one_le_two).bdd_mul hD_aesm
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hD_bdd ω))).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  have hD2_int : Integrable (fun ω ↦ D_inc ω ^ 2) S :=
    Integrable.of_bound (hD_aesm.pow 2) ((C_D * Δ) ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 2)
  have hae_sq : (fun ω ↦ lampertiDist η (M s_nn ω) (M t_nn ω) ^ 2) =ᵐ[S]
      fun ω ↦ (I_inc ω ^ 2 - I_inc ω * D_inc ω) + (1 / 4 : ℝ) * D_inc ω ^ 2 :=
    hae_sub.mono fun ω hω ↦ by
      have h1 := hω s_nn t_nn hst_nn ht1; dsimp only
      rw [lampertiDist_eq_abs_lampertiTransform hη.continuous hη.pos 0, sq_abs]
      change (lampertiTransform η 0 (M t_nn ω) - lampertiTransform η 0 (M s_nn ω)) ^ 2 = _
      dsimp only [I_inc, D_inc] at h1 ⊢; rw [h1]; ring
  refine ⟨((hI_lp.integrable_sq.sub hID_int).add (hD2_int.const_mul _)).congr hae_sq.symm, ?_⟩
  have hint_eq : (∫ ω, lampertiDist η (M s_nn ω) (M t_nn ω) ^ 2 ∂S) -
        ((∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t_nn).prod S)) -
          (∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure s_nn).prod S))) =
      -(∫ ω, I_inc ω * D_inc ω ∂S) + (1 / 4 : ℝ) * (∫ ω, D_inc ω ^ 2 ∂S) := by
    rw [integral_congr_ae hae_sq, integral_add (f := fun ω ↦ I_inc ω ^ 2 - I_inc ω * D_inc ω)
        (g := fun ω ↦ (1 / 4 : ℝ) * D_inc ω ^ 2) (hI_lp.integrable_sq.sub hID_int)
        (hD2_int.const_mul _),
      integral_sub (f := fun ω ↦ I_inc ω ^ 2) (g := fun ω ↦ I_inc ω * D_inc ω)
        hI_lp.integrable_sq hID_int,
      integral_const_mul, ← hB.integral_sq_itoIntegral_sub hM.ae_continuous_B hH hst_nn]; ring
  have hI2_le : ∫ ω, I_inc ω ^ 2 ∂S ≤ C_I ^ 2 * Δ := by
    obtain ⟨heq_t, hint_t⟩ :=
      integral_timeMeasure_prod_stopped_ratio_sq S hσ hη hM.isStronglyPredictable ht1
    obtain ⟨heq_s, hint_s⟩ :=
      integral_timeMeasure_prod_stopped_ratio_sq S hσ hη hM.isStronglyPredictable hs1
    rw [hB.integral_sq_itoIntegral_sub hM.ae_continuous_B hH hst_nn, heq_t, heq_s,
      ← integral_sub hint_t hint_s]
    refine (integral_mono_ae (hint_t.sub hint_s) (integrable_const (C_I ^ 2 * Δ))
      (hM.ae_continuous.mono fun ω hcω ↦ ?_)).trans_eq (by simp)
    let q (u : ℝ) : ℝ := (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2
    have hqc : Continuous q := (((hσ.continuous.div hη.continuous hη.ne_zero).pow 2).comp
      (hcω.comp continuous_real_toNNReal))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hqc.intervalIntegrable (μ := volume) 0 s_nn) (hqc.intervalIntegrable (μ := volume) s_nn t_nn)
    simp only [Pi.sub_apply]
    change (∫ u in (0 : ℝ)..(t_nn : ℝ), q u) - (∫ u in (0 : ℝ)..(s_nn : ℝ), q u) ≤ C_I ^ 2 * Δ
    rw [show (∫ u in (0 : ℝ)..(t_nn : ℝ), q u) - (∫ u in (0 : ℝ)..(s_nn : ℝ), q u) =
      ∫ u in (s_nn : ℝ)..(t_nn : ℝ), q u by linarith]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s_nn : ℝ))
      (b := (t_nn : ℝ)) (C := C_I ^ 2) (f := q) fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact pow_le_pow_left₀ (div_pos (hσ.pos _) (hη.pos _)).le (div_le_div₀
          (inv_pos.mpr hσ.delta_pos).le (hσ.lt_delta_inv _).le hη.delta_pos (hη.delta_lt _).le) 2
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs, hΔ_eq, abs_of_nonneg hΔ0] at hle)
  have hID_le : |∫ ω, I_inc ω * D_inc ω ∂S| ≤ C_D * C_I * Δ * Real.sqrt Δ := by
    rw [← Real.norm_eq_abs]
    have h1 : ∫ ω, ‖I_inc ω * D_inc ω‖ ∂S ≤ (C_D * Δ) * ∫ ω, |I_inc ω| ∂S := by
      rw [← integral_const_mul]
      exact integral_mono hID_int.norm (((hI_lp.integrable one_le_two).norm).const_mul _) fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hD_bdd ω) (abs_nonneg _)
    exact ((norm_integral_le_integral_norm _).trans h1).trans
      (((mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq hI_lp)
        (mul_nonneg hCD0 hΔ0)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI2_le)
        (mul_nonneg hCD0 hΔ0))).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg C_I), Real.sqrt_sq hCI0]; ring))
  have hD2_le : |(1 / 4 : ℝ) * ∫ ω, D_inc ω ^ 2 ∂S| ≤ (1 / 4 : ℝ) * C_D ^ 2 * Δ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))]
    have h1 : ∫ ω, D_inc ω ^ 2 ∂S ≤ (C_D * Δ) ^ 2 :=
      (integral_mono hD2_int (integrable_const ((C_D * Δ) ^ 2)) fun ω ↦ by
        rw [← sq_abs (D_inc ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 2).trans_eq
        (by simp)
    nlinarith [h1]
  rw [hint_eq]
  linarith [abs_add_le (-(∫ ω, I_inc ω * D_inc ω ∂S)) ((1 / 4 : ℝ) * ∫ ω, D_inc ω ^ 2 ∂S),
    abs_neg (∫ ω, I_inc ω * D_inc ω ∂S), hID_le, hD2_le]

/-- Integrability of `lampertiDist η (M s ω) (M t ω) ^ 2` along `SolvesMartingaleDiffSDE`. -/
theorem integrable_lampertiDist_sq_solvesMartingaleDiffSDE (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    (s t : unitInterval) :
    Integrable (fun ω ↦ lampertiDist η (M (unitInterval.toNNReal s) ω)
      (M (unitInterval.toNNReal t) ω) ^ 2) S := by
  rcases le_total s t with hst | hts
  · exact (lampertiDist_sq_step_estimate hσ hη hM hst).1
  · exact (lampertiDist_sq_step_estimate hσ hη hM hts).1.congr
      (.of_forall fun _ ↦ by dsimp only; rw [lampertiDist_symm])

private lemma continuous_lampertiDist_sq_coordProc (hη : IsBoundedC2Coeff δ L η)
    (s t : unitInterval) :
    Continuous (fun γ : C(unitInterval, ℝ) ↦ lampertiDist η (γ s) (γ t) ^ 2) := by
  have hFc := (contDiff_lampertiTransform hη.contDiff_one hη.pos 0).continuous
  rw [show (fun γ : C(unitInterval, ℝ) ↦ lampertiDist η (γ s) (γ t) ^ 2) =
      fun γ ↦ (lampertiTransform η 0 (γ t) - lampertiTransform η 0 (γ s)) ^ 2 by
    ext γ; rw [lampertiDist_eq_abs_lampertiTransform hη.continuous hη.pos 0, sq_abs]]
  exact ((hFc.comp (continuous_coordProc t)).sub (hFc.comp (continuous_coordProc s))).pow 2

/-- Integrability of `γ ↦ lampertiDist η (γ s) (γ t) ^ 2` under `canonicalDiffLaw σ x`. -/
theorem integrable_lampertiDist_sq_canonicalDiffLaw (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (x : ℝ) (s t : unitInterval) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦ lampertiDist η (γ s) (γ t) ^ 2)
      (canonicalDiffLaw σ x) := by
  have hsol := solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  rw [← processUnitLaw_canonicalDiffProcess hσ x, processUnitLaw_def,
    integrable_map_measure (continuous_lampertiDist_sq_coordProc hη s t).aestronglyMeasurable
      (aemeasurable_aeUnitIntervalRestrict
        (ae_of_all stdWienerInfinitePi (continuous_canonicalDiffProcess hσ x))
        fun r ↦ ((hsol.adapted r).mono ((Filtration.natural _ _).le r) le_rfl).aemeasurable)]
  exact (integrable_lampertiDist_sq_solvesMartingaleDiffSDE hσ hη hsol s t).congr
    (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
        aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)])

private lemma tendsto_sum_lampertiDist_sq_solvesMartingaleDiffSDE (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (∑ k : Fin n,
        lampertiDist η (M (unitInterval.toNNReal (gridTime n k.castSucc)) ω)
          (M (unitInterval.toNNReal (gridTime n k.succ)) ω) ^ 2) ∂S)
      atTop (𝓝 (∫ ω, (∫ u in (0 : ℝ)..1,
        (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) ∂S)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if u ≤ 1 then σ (M u ω') / η (M u ω') else 0
  let C_D : ℝ := L₂ / (δ₂ ^ 2 * δ₁ ^ 2); let C_I : ℝ := δ₁⁻¹ / δ₂
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hinv
  have herr : Tendsto (fun n : ℕ ↦
      C_D * C_I * Real.sqrt ((n : ℝ)⁻¹) + (1 / 4 : ℝ) * C_D ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul hsqrt).add (tendsto_const_nhds.mul hinv)
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))).congr fun n ↦
    (integral_finset_sum_fun _ fun k _ ↦ integrable_lampertiDist_sq_solvesMartingaleDiffSDE hσ hη
      hM (gridTime n k.castSucc) (gridTime n k.succ)).symm
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Φ (j : Fin (n + 1)) : ℝ :=
    ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure (unitInterval.toNNReal (gridTime n j))).prod S)
  have htele : ∑ k : Fin n, (Φ k.succ - Φ k.castSucc) =
      ∫ ω, (∫ u in (0 : ℝ)..1, (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) ∂S := by
    rw [fin_sum_sub_castSucc]; dsimp only [Φ]
    rw [show unitInterval.toNNReal (gridTime n (Fin.last n)) = 1 by
        rw [gridTime_apply_last hn]; rfl,
      show unitInterval.toNNReal (gridTime n 0) = 0 by rw [gridTime_apply_zero]; rfl,
      timeMeasure_zero, Measure.zero_prod, integral_zero_measure, sub_zero,
      (integral_timeMeasure_prod_stopped_ratio_sq S hσ hη hM.isStronglyPredictable le_rfl).1,
      NNReal.coe_one]
  rw [Real.norm_eq_abs, ← htele, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ C_D * C_I * (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹) +
      (1 / 4 : ℝ) * C_D ^ 2 * ((n : ℝ)⁻¹) ^ 2) fun k _ ↦ ?_).trans_eq ?_)
  · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hlen : (gridTime n k.succ : ℝ) - (gridTime n k.castSucc : ℝ) = (n : ℝ)⁻¹ := by
      rw [gridTime_coe_of_ne_zero hn0, gridTime_coe_of_ne_zero hn0, Fin.val_succ, Fin.val_castSucc]
      push_cast; field_simp [hnr_pos.ne']; ring
    simpa only [hlen] using
      (lampertiDist_sq_step_estimate hσ hη hM (monotone_gridTime n k.castSucc_le_succ)).2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnr_pos.ne']

/-- Expected half-sum of squared geodesic increments converges to the expected integrated
half-squared volatility ratio along `SolvesMartingaleDiffSDE`. -/
theorem tendsto_half_sum_lampertiDist_sq_solvesMartingaleDiffSDE (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((1 / 2 : ℝ) * ∑ k : Fin n,
        lampertiDist η (M (unitInterval.toNNReal (gridTime n k.castSucc)) ω)
          (M (unitInterval.toNNReal (gridTime n k.succ)) ω) ^ 2) ∂S)
      atTop (𝓝 (∫ ω, (∫ u in (0 : ℝ)..1,
        (1 / 2 : ℝ) * (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) ∂S)) := by
  rw [show (∫ ω, (∫ u in (0 : ℝ)..1,
        (1 / 2 : ℝ) * (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) ∂S) =
      (1 / 2 : ℝ) * ∫ ω, (∫ u in (0 : ℝ)..1, (σ (M u.toNNReal ω) / η (M u.toNNReal ω)) ^ 2) ∂S by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ intervalIntegral.integral_const_mul _ _)]
  exact ((tendsto_sum_lampertiDist_sq_solvesMartingaleDiffSDE hσ hη hM).const_mul (1 / 2 : ℝ)).congr
    fun _ ↦ (integral_const_mul _ _).symm

/-- Canonical path-law limit of summed squared geodesic increments under `canonicalDiffLaw`. -/
theorem tendsto_sum_lampertiDist_sq_canonicalDiffLaw (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ γ, (∑ k : Fin n, lampertiDist η (coordProc (gridTime n k.castSucc) γ)
      (coordProc (gridTime n k.succ) γ) ^ 2) ∂(canonicalDiffLaw σ x))
      atTop (𝓝 (∫ γ, (∫ u in (0 : ℝ)..1, (σ (unitPathExtend γ u.toNNReal) /
        η (unitPathExtend γ u.toNNReal)) ^ 2) ∂(canonicalDiffLaw σ x))) := by
  have hsol := solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  have hlim := tendsto_sum_lampertiDist_sq_solvesMartingaleDiffSDE hσ hη hsol
  rw [← integral_processUnitLaw_intervalIntegral_eq hsol (f := fun u : ℝ ↦ (σ u / η u) ^ 2)
    ((hσ.continuous.div hη.continuous hη.ne_zero).pow 2), processUnitLaw_canonicalDiffProcess hσ x]
    at hlim
  refine hlim.congr fun n ↦ ?_
  have hterm (k : Fin n) :=
    continuous_lampertiDist_sq_coordProc hη (gridTime n k.castSucc) (gridTime n k.succ)
  have hc : Continuous (fun γ : C(unitInterval, ℝ) ↦ ∑ k : Fin n,
      lampertiDist η (coordProc (gridTime n k.castSucc) γ) (coordProc (gridTime n k.succ) γ) ^ 2) :=
    by fun_prop
  rw [← processUnitLaw_canonicalDiffProcess hσ x, integral_processUnitLaw stdWienerInfinitePi
    (ae_of_all stdWienerInfinitePi (continuous_canonicalDiffProcess hσ x))
    (fun r ↦ ((hsol.adapted r).mono ((Filtration.natural _ _).le r) le_rfl).aemeasurable)
    hc.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun ω ↦ Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [coordProc_apply]
    rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
      aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)])

/-- Half-scaled sum-outside-integral form of `tendsto_sum_lampertiDist_sq_canonicalDiffLaw`. -/
theorem tendsto_half_sum_integral_lampertiDist_sq_canonicalDiffLaw (hσ : IsBoundedC2Coeff δ₁ L₁ σ)
    (hη : IsBoundedC2Coeff δ₂ L₂ η) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ k : Fin n, ∫ γ,
        lampertiDist η (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ^ 2
          ∂(canonicalDiffLaw σ x)) atTop (𝓝 ((1 / 2 : ℝ) * ∫ γ, (∫ u in (0 : ℝ)..1,
        (σ (unitPathExtend γ u.toNNReal) / η (unitPathExtend γ u.toNNReal)) ^ 2)
          ∂(canonicalDiffLaw σ x))) :=
  ((tendsto_sum_lampertiDist_sq_canonicalDiffLaw hσ hη x).const_mul (1 / 2 : ℝ)).congr fun n ↦
    congrArg ((1 / 2 : ℝ) * ·) (integral_finset_sum_fun _ fun k _ ↦
      integrable_lampertiDist_sq_canonicalDiffLaw hσ hη x (gridTime n k.castSucc)
        (gridTime n k.succ))

/-- Intrinsic self-metric limit (`η = σ`) along any `SolvesMartingaleDiffSDE` solution `M`. -/
theorem tendsto_half_sum_lampertiDist_sq_self (hσ : IsBoundedC2Coeff δ L σ)
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((1 / 2 : ℝ) * ∑ k : Fin n,
      lampertiDist σ (M (unitInterval.toNNReal (gridTime n k.castSucc)) ω)
        (M (unitInterval.toNNReal (gridTime n k.succ)) ω) ^ 2) ∂S) atTop (𝓝 (1 / 2 : ℝ)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  simpa [div_self (hσ.ne_zero _)] using
    tendsto_half_sum_lampertiDist_sq_solvesMartingaleDiffSDE hσ hσ hM

/-- Canonical path-space self-metric limit (`η = σ`) under `canonicalDiffLaw σ x`. -/
theorem tendsto_half_sum_lampertiDist_sq_self_canonicalDiffLaw (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ γ, ((1 / 2 : ℝ) * ∑ k : Fin n,
      lampertiDist σ (coordProc (gridTime n k.castSucc) γ) (coordProc (gridTime n k.succ) γ) ^ 2)
        ∂(canonicalDiffLaw σ x)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlim := (tendsto_sum_lampertiDist_sq_canonicalDiffLaw hσ hσ x).const_mul (1 / 2 : ℝ)
  simp only [div_self (hσ.ne_zero _), one_pow, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one] at hlim
  exact hlim.congr fun _ ↦ (integral_const_mul _ _).symm

/-- Sum-outside-integral self-metric limit under `canonicalDiffLaw σ x`. -/
theorem tendsto_half_sum_integral_lampertiDist_sq_self_canonicalDiffLaw
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ k : Fin n, ∫ γ,
        lampertiDist σ (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ^ 2
          ∂(canonicalDiffLaw σ x)) atTop (𝓝 (1 / 2 : ℝ)) :=
  (tendsto_half_sum_lampertiDist_sq_self_canonicalDiffLaw hσ x).congr fun n ↦ by
    rw [integral_const_mul, integral_finset_sum_fun _ fun k _ ↦
      integrable_lampertiDist_sq_canonicalDiffLaw hσ hσ x (gridTime n k.castSucc)
        (gridTime n k.succ)]; rfl

end GeodesicIncrementSum

end

end Papers.arxiv_2207_03312

end
