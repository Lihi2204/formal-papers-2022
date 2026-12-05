module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhang, Zhengtao Liao, Zheng Shi,
   Guanghua Yang, Qingping Dou, Shaodan Ma, "Outage Performance Analysis of Type-I HARQ Aided
   V2V Communications", arXiv:2209.14766 (v1), https://arxiv.org/abs/2209.14766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Papers.arxiv_2209_14766.AsymptoticOutage

/-!
# Diversity Order, Coding Gain, Rate Convexity, and Section VI Verification

Formalization of Sections V and VI (and rate monotonicity/convexity properties from the Abstract,
Section I, Section VI, and Section VII) of Huan Zhang, Zhengtao Liao, Zheng Shi, Guanghua Yang,
Qingping Dou, and Shaodan Ma, *Outage Performance Analysis of Type-I HARQ Aided V2V
Communications* (`arXiv:2209.14766v1`):

1. **Monotonicity, convexity in rate $R$, and Type-I HARQ superiority over No-HARQ**:
   - Strict monotonicity (`strictMonoOn_asympOutageProb_rate`,
     `strictMonoOn_asympOutageProb_rate_of_ne`) and convexity (`convexOn_asympOutageProb_rate`,
     `convexOn_asympOutageProb_rate_of_ne`) of $R \mapsto P_{\mathrm{out}}^{\mathrm{Type-I}}(R)$ on
     $[0, \infty)$, plus monotonicity of the exact outage probability (`monotone_outageProb_rate`).
   - Strict outage reduction as the number of Type-I HARQ transmissions increases
     (`outageProb_strictAnti_rounds`) and strict superiority over No-HARQ ($K = 1$,
     `outageProb_lt_noHARQ`).
2. **Diversity order (Section V.A, Eq. (14))**:
   - Diversity order $d = K \min(N_T, N_R)$ (`diversityOrder`), high-SNR log-log slope theorem
     $-\lim_{\gamma \to \infty} \frac{\log P_{\mathrm{out}}(\gamma)}{\log \gamma}
     = K \min(N_T, N_R)$ (`tendsto_neg_log_asympOutageProb_div_log_snr`,
     `tendsto_neg_log_outageProb_div_log_snr`, and arbitrary-base
     `tendsto_neg_logb_outageProb_div_logb_snr`), and strict spatial diversity loss
     $K \min(N_T, N_R) < K N_T N_R$ whenever $1 < N_T$ or $1 < N_R$ (`diversityOrder_lt_full_mimo`).
3. **Modulation and coding gain (Section V & V.B, Eqs. (13) and (15))**:
   - Equal-antenna modulation and coding gain
     $\mathcal{C}(R) = \frac{1}{N_T (2^R - 1)} (N_T (\Gamma(N_T))^2)^{1/N_T}$ (`codingGain`),
     general antenna-count coding gain (`generalCodingGain`), strict antitonicity in $R$
     (`strictAntiOn_codingGain_rate`, `strictAntiOn_generalCodingGain_rate`), and the asymptotic
     coding-gain expansion
     $P_{\mathrm{out}}(\gamma) = (\mathcal{C}(R)\gamma)^{-d} (\ln \gamma)^{K \mathbb{I}(N_T - N_R)}
     + o(\gamma^{-d} (\ln \gamma)^{K \mathbb{I}(N_T - N_R)})$
     (`asympOutageProb_const_eq_codingGain`, `asympOutageProb_const_eq_generalCodingGain`,
     `isLittleO_outageProb_sub_generalCodingGain`).
4. **Section VI benchmark verification**:
   - Joint verification on all three antenna benchmark configurations
     $(N_T, N_R, K, R) = (2, 2, 3, 3)$, $(3, 2, 3, 3)$, and $(2, 3, 3, 3)$
     (`benchmark_equal_antennas`, `benchmark_unequal_antennas`, `benchmark_unequal_antennas_rx`).

## Main declarations

- `Papers.«arxiv-2209.14766».strictMonoOn_asympOutageProb_rate`
- `Papers.«arxiv-2209.14766».strictMonoOn_asympOutageProb_rate_of_ne`
- `Papers.«arxiv-2209.14766».convexOn_asympOutageProb_rate`
- `Papers.«arxiv-2209.14766».convexOn_asympOutageProb_rate_of_ne`
- `Papers.«arxiv-2209.14766».monotone_outageProb_rate`
- `Papers.«arxiv-2209.14766».outageProb_strictAnti_rounds`
- `Papers.«arxiv-2209.14766».outageProb_lt_noHARQ`
- `Papers.«arxiv-2209.14766».diversityOrder`
- `Papers.«arxiv-2209.14766».diversityOrder_lt_full_mimo`
- `Papers.«arxiv-2209.14766».codingGain`
- `Papers.«arxiv-2209.14766».strictAntiOn_codingGain_rate`
- `Papers.«arxiv-2209.14766».generalCodingGain`
- `Papers.«arxiv-2209.14766».strictAntiOn_generalCodingGain_rate`
- `Papers.«arxiv-2209.14766».asympOutageProb_const_eq_codingGain`
- `Papers.«arxiv-2209.14766».asympOutageProb_const_eq_generalCodingGain`
- `Papers.«arxiv-2209.14766».isLittleO_outageProb_sub_generalCodingGain`
- `Papers.«arxiv-2209.14766».tendsto_neg_log_asympOutageProb_div_log_snr`
- `Papers.«arxiv-2209.14766».tendsto_neg_log_outageProb_div_log_snr`
- `Papers.«arxiv-2209.14766».tendsto_neg_logb_outageProb_div_logb_snr`
- `Papers.«arxiv-2209.14766».benchmark_equal_antennas`
- `Papers.«arxiv-2209.14766».benchmark_unequal_antennas`
- `Papers.«arxiv-2209.14766».benchmark_unequal_antennas_rx`

## Source correspondence

- `main_conference.tex`:
  - Rate monotonicity and convexity (Abstract, Section I, Section VI, Section VII):
    `strictMonoOn_asympOutageProb_rate`, `strictMonoOn_asympOutageProb_rate_of_ne`,
    `convexOn_asympOutageProb_rate`, `convexOn_asympOutageProb_rate_of_ne`,
    `monotone_outageProb_rate`.
  - HARQ superiority over No-HARQ (Section VI, `\label{sec:num}`): `outageProb_strictAnti_rounds`,
    `outageProb_lt_noHARQ`.
  - `\label{sec:div}`, `\label{eqn:pro}` (Eq. (13)): `asympOutageProb_const_eq_codingGain`,
    `asympOutageProb_const_eq_generalCodingGain`, `isLittleO_outageProb_sub_generalCodingGain`.
  - `\label{sec:div_order}`, `\label{eqn:div}` (Eq. (14)): `diversityOrder`,
    `tendsto_neg_log_outageProb_div_log_snr`, `tendsto_neg_log_asympOutageProb_div_log_snr`,
    `tendsto_neg_logb_outageProb_div_logb_snr`, `diversityOrder_lt_full_mimo`.
  - `\label{Coding_gain}`, `\label{eqn:coding_gain}` (Eq. (15)): `codingGain`,
    `generalCodingGain`, `codingGain_pos`, `strictAntiOn_codingGain_rate`,
    `strictAntiOn_generalCodingGain_rate`.
  - `\label{sec:num}` (Section VI Figs. 2–6 parameter settings): `benchmark_equal_antennas`,
    `benchmark_unequal_antennas`, `benchmark_unequal_antennas_rx`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped Topology BigOperators

namespace Papers.arxiv_2209_14766

/-! ### Monotonicity, Convexity in Rate $R$, and Type-I HARQ Superiority -/

private lemma convexOn_two_rpow_sub_one_pow (d : ℕ) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun R : ℝ ↦ ((2 : ℝ) ^ R - 1) ^ d) := by
  have hconv_2pow : ConvexOn ℝ (Ici (0 : ℝ)) (fun R : ℝ ↦ (2 : ℝ) ^ R - 1) := by
    have hexp : ConvexOn ℝ (Ici (0 : ℝ)) (fun R : ℝ ↦ Real.exp (Real.log 2 * R)) :=
      ((convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log 2))).subset
        (subset_univ _) (convex_Ici 0))
    refine (hexp.add_const (-1 : ℝ)).congr fun R _ ↦ ?_
    simp [Real.rpow_def_of_pos two_pos, sub_eq_add_neg]
  exact hconv_2pow.pow (fun R (hR : 0 ≤ R) ↦ sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)) d

/-- **Strict monotonicity of the asymptotic outage probability in transmission rate $R$**:
for $N_T, N_R, K > 0$ and $\gamma_k > 1$, $R \mapsto P_{\mathrm{out}}^{\mathrm{Type-I}}(R)$ is
strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_asympOutageProb_rate {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 1 < γ k) :
    StrictMonoOn (fun R : ℝ ↦ asympOutageProb N_T N_R K γ R) (Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  have hγ_pos : ∀ k : Fin K, 0 < γ k := fun k ↦ zero_lt_one.trans (hγ k)
  dsimp only
  rw [asympOutageProb_eq_const_mul_two_rpow_sub_one_pow N_T N_R K hγ_pos hR₁,
    asympOutageProb_eq_const_mul_two_rpow_sub_one_pow N_T N_R K hγ_pos hR₂]
  have hC : 0 < asympOutageProb N_T N_R K γ 1 := asympOutageProb_pos hNT hNR hγ one_pos
  have hd : 0 < K * min N_T N_R := Nat.mul_pos (NeZero.pos K) (lt_min hNT hNR)
  have hbase_lt : (2 : ℝ) ^ R₁ - 1 < (2 : ℝ) ^ R₂ - 1 :=
    sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt) 1
  have hbase_nn : 0 ≤ (2 : ℝ) ^ R₁ - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR₁)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbase_lt hbase_nn hd.ne') hC

/-- **Strict monotonicity in transmission rate $R$ (unequal-antenna regime)**: when $N_T \ne N_R$,
strict monotonicity on $[0, \infty)$ holds for all positive SNRs $\gamma_k > 0$. -/
theorem strictMonoOn_asympOutageProb_rate_of_ne {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) (hne : N_T ≠ N_R)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) :
    StrictMonoOn (fun R : ℝ ↦ asympOutageProb N_T N_R K γ R) (Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  dsimp only
  rw [asympOutageProb_eq_const_mul_two_rpow_sub_one_pow N_T N_R K hγ hR₁,
    asympOutageProb_eq_const_mul_two_rpow_sub_one_pow N_T N_R K hγ hR₂]
  have hC : 0 < asympOutageProb N_T N_R K γ 1 := asympOutageProb_pos_of_ne hNT hNR hne hγ one_pos
  have hd : 0 < K * min N_T N_R := Nat.mul_pos (NeZero.pos K) (lt_min hNT hNR)
  have hbase_lt : (2 : ℝ) ^ R₁ - 1 < (2 : ℝ) ^ R₂ - 1 :=
    sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt) 1
  have hbase_nn : 0 ≤ (2 : ℝ) ^ R₁ - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR₁)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbase_lt hbase_nn hd.ne') hC

/-- **Convexity of the asymptotic outage probability in transmission rate $R$**:
for $N_T, N_R > 0$ and $\gamma_k \ge 1$, $R \mapsto P_{\mathrm{out}}^{\mathrm{Type-I}}(R)$ is
convex on $[0, \infty)$. -/
theorem convexOn_asympOutageProb_rate {N_T N_R K : ℕ}
    (hNT : 0 < N_T) (hNR : 0 < N_R) {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 1 ≤ γ k) :
    ConvexOn ℝ (Ici 0) (fun R : ℝ ↦ asympOutageProb N_T N_R K γ R) := by
  have hγ_pos : ∀ k : Fin K, 0 < γ k := fun k ↦ zero_lt_one.trans_le (hγ k)
  have hC_nn : 0 ≤ asympOutageProb N_T N_R K γ 1 := by
    by_cases hne : N_T = N_R
    · subst hne
      have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
      rw [asympOutageProb_of_eq]
      refine Finset.prod_nonneg fun k _ ↦ ?_
      have hk : 0 < γ k := hγ_pos k
      have hlog : 0 ≤ Real.log (γ k) := Real.log_nonneg (hγ k)
      have hGam : 0 < (Real.Gamma (N_T : ℝ)) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos)
      have h1 : 0 ≤ (2 : ℝ) ^ (1 : ℝ) - 1 := by norm_num
      positivity
    · exact (asympOutageProb_pos_of_ne hNT hNR hne hγ_pos one_pos).le
  refine ((convexOn_two_rpow_sub_one_pow (K * min N_T N_R)).smul hC_nn).congr
    fun R (hR : 0 ≤ R) ↦ ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]
  exact (asympOutageProb_eq_const_mul_two_rpow_sub_one_pow N_T N_R K hγ_pos hR).symm

/-- **Convexity in transmission rate $R$ (unequal-antenna regime)**: when $N_T \ne N_R$, convexity
on $[0, \infty)$ holds for all positive SNRs $\gamma_k > 0$. -/
theorem convexOn_asympOutageProb_rate_of_ne {N_T N_R K : ℕ}
    (hNT : 0 < N_T) (hNR : 0 < N_R) (hne : N_T ≠ N_R)
    {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 < γ k) :
    ConvexOn ℝ (Ici 0) (fun R : ℝ ↦ asympOutageProb N_T N_R K γ R) := by
  have hC_nn : 0 ≤ asympOutageProb N_T N_R K γ 1 :=
    (asympOutageProb_pos_of_ne hNT hNR hne hγ one_pos).le
  refine ((convexOn_two_rpow_sub_one_pow (K * min N_T N_R)).smul hC_nn).congr
    fun R (hR : 0 ≤ R) ↦ ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]
  exact (asympOutageProb_eq_const_mul_two_rpow_sub_one_pow N_T N_R K hγ hR).symm

/-- **Monotonicity of the exact outage probability in transmission rate $R$**:
for all $N_T, N_R, K$ and $\gamma$, $R \mapsto P_{\mathrm{out}}(R)$ is nondecreasing on
$\mathbb{R}$. -/
theorem monotone_outageProb_rate (N_T N_R K : ℕ) [NeZero K] (γ : Fin K → ℝ) :
    Monotone (outageProb N_T N_R K γ) := by
  intro R₁ R₂ hR
  rw [outageProb_def, outageProb_def]
  exact measureReal_mono (fun ω (hω : accumulatedMutualInfo N_T N_R K γ _ < R₁) ↦ hω.trans_le hR)

/-- **Strict outage reduction with additional Type-I HARQ rounds**: under constant SNR $\gamma > 0$
and rate $R > 0$, increasing the maximum number of transmissions $K_1 < K_2$ strictly reduces the
exact outage probability $P_{\mathrm{out}}$. -/
theorem outageProb_strictAnti_rounds {N_T N_R K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (hK : K₁ < K₂) (hNT : 0 < N_T) (hNR : 0 < N_R) {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    outageProb N_T N_R K₂ (fun _ ↦ γ) R < outageProb N_T N_R K₁ (fun _ ↦ γ) R := by
  rw [(outageProb_eq_prod_round_and_cdf hNT hNR (fun _ ↦ hγ) R).2,
    (outageProb_eq_prod_round_and_cdf hNT hNR (fun _ ↦ hγ) R).2,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  have hu : 0 < (N_T : ℝ) / γ * ((2 : ℝ) ^ R - 1) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hNT) hγ) (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
  exact pow_lt_pow_right_of_lt_one₀ (keyholeGainCDF_pos hNT hNR hu)
    (keyholeGainCDF_lt_one hNT hNR _) hK

/-- **Type-I HARQ outperforms No-HARQ** (Section VI, `\label{sec:num}`): for $K > 1$ transmission
rounds, $N_T, N_R > 0$, $\gamma > 0$, and $R > 0$, Type-I HARQ achieves strictly lower outage
probability than single-transmission No-HARQ ($K = 1$). -/
theorem outageProb_lt_noHARQ {N_T N_R K : ℕ} [NeZero K]
    (hK : 1 < K) (hNT : 0 < N_T) (hNR : 0 < N_R) {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    outageProb N_T N_R K (fun _ ↦ γ) R < outageProb N_T N_R 1 (fun _ ↦ γ) R :=
  outageProb_strictAnti_rounds hK hNT hNR hγ hR

/-! ### Section V: Diversity Order and Modulation and Coding Gain -/

/-- **Diversity order** $d = K \min(N_T, N_R)$ of the $K$-round Type-I HARQ aided MIMO-V2V system
with keyhole effect (`arXiv:2209.14766v1`, Eq. (14) / `\label{eqn:div}`). -/
def diversityOrder (N_T N_R K : ℕ) : ℕ :=
  K * min N_T N_R

/-- Unfolding formula for `diversityOrder`. -/
@[simp, grind =]
theorem diversityOrder_def (N_T N_R K : ℕ) :
    diversityOrder N_T N_R K = K * min N_T N_R := by rfl

/-- **Strict spatial diversity loss due to the keyhole effect** (Section V.A): whenever $K > 0$,
$N_T, N_R > 0$, and at least one side has multiple antennas ($N_T > 1$ or $N_R > 1$), the keyhole
diversity order $K \min(N_T, N_R)$ is strictly smaller than the keyhole-free MIMO diversity order
$K N_T N_R$. -/
theorem diversityOrder_lt_full_mimo {N_T N_R K : ℕ} (hK : 0 < K) (hNT : 0 < N_T) (hNR : 0 < N_R)
    (hmimo : 1 < N_T ∨ 1 < N_R) :
    diversityOrder N_T N_R K < K * N_T * N_R := by
  rw [diversityOrder_def, mul_assoc]
  refine Nat.mul_lt_mul_of_pos_left ?_ hK
  rcases le_total N_T N_R with h | h
  · rw [min_eq_left h]
    have hNR_gt : 1 < N_R := hmimo.elim (fun h1 ↦ h1.trans_le h) id
    exact lt_mul_of_one_lt_right hNT hNR_gt
  · rw [min_eq_right h]
    have hNT_gt : 1 < N_T := hmimo.elim id (fun h1 ↦ h1.trans_le h)
    exact lt_mul_of_one_lt_left hNR hNT_gt

/-- **Modulation and coding gain** $\mathcal{C}(R) = \frac{1}{N_T (2^R - 1)}
(N_T (\Gamma(N_T))^2)^{1 / N_T}$ in the equal-antenna case $N_T = N_R$
(`arXiv:2209.14766v1`, Eq. (15) / `\label{eqn:coding_gain}`). -/
def codingGain (N_T : ℕ) (R : ℝ) : ℝ :=
  1 / ((N_T : ℝ) * ((2 : ℝ) ^ R - 1)) *
    ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) ^ (1 / (N_T : ℝ))

/-- Unfolding formula for `codingGain`. -/
theorem codingGain_def (N_T : ℕ) (R : ℝ) :
    codingGain N_T R =
      1 / ((N_T : ℝ) * ((2 : ℝ) ^ R - 1)) *
        ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) ^ (1 / (N_T : ℝ)) := by rfl

/-- Strict positivity of `codingGain N_T R` for $N_T > 0$ and $R > 0$. -/
theorem codingGain_pos {N_T : ℕ} (hNT : 0 < N_T) {R : ℝ} (hR : 0 < R) :
    0 < codingGain N_T R := by
  rw [codingGain_def]
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hGam : 0 < (Real.Gamma (N_T : ℝ)) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos)
  positivity

/-- **Strict antitonicity of the modulation and coding gain $\mathcal{C}(R)$ in $R$**:
for $N_T > 0$, $R \mapsto \mathcal{C}(R)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_codingGain_rate {N_T : ℕ} (hNT : 0 < N_T) :
    StrictAntiOn (codingGain N_T) (Ioi 0) := by
  intro R₁ (hR₁ : 0 < R₁) R₂ (_ : 0 < R₂) hlt
  rw [codingGain_def, codingGain_def]
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have hGam : 0 < ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) ^ (1 / (N_T : ℝ)) :=
    Real.rpow_pos_of_pos
      (mul_pos hNT_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos))) _
  have h2R₁ : 0 < (2 : ℝ) ^ R₁ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR₁)
  have h2_lt : (2 : ℝ) ^ R₁ - 1 < (2 : ℝ) ^ R₂ - 1 :=
    sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt) 1
  refine mul_lt_mul_of_pos_right ?_ hGam
  exact one_div_lt_one_div_of_lt (mul_pos hNT_pos h2R₁) (mul_lt_mul_of_pos_left h2_lt hNT_pos)

/-- General modulation and coding gain $\mathcal{C}(N_T, N_R, R)$ covering both equal ($N_T = N_R$)
and unequal ($N_T \ne N_R$) antenna configurations in Eq. (13) (`\label{eqn:pro}`). -/
def generalCodingGain (N_T N_R : ℕ) (R : ℝ) : ℝ :=
  if N_T = N_R then
    codingGain N_T R
  else
    let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
    let m : ℝ := ((min N_T N_R : ℕ) : ℝ)
    1 / ((N_T : ℝ) * ((2 : ℝ) ^ R - 1)) *
      (m * Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ) / Real.Gamma τ) ^ (1 / m)

/-- Unfolding formula for `generalCodingGain`. -/
theorem generalCodingGain_def (N_T N_R : ℕ) (R : ℝ) :
    generalCodingGain N_T N_R R =
      if N_T = N_R then
        codingGain N_T R
      else
        let τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
        let m : ℝ := ((min N_T N_R : ℕ) : ℝ)
        1 / ((N_T : ℝ) * ((2 : ℝ) ^ R - 1)) *
          (m * Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ) / Real.Gamma τ) ^ (1 / m) := by rfl

@[simp, grind =]
theorem generalCodingGain_of_eq (N_T : ℕ) (R : ℝ) :
    generalCodingGain N_T N_T R = codingGain N_T R := by
  rw [generalCodingGain_def]
  simp

/-- Strict positivity of `generalCodingGain N_T N_R R` for $N_T, N_R > 0$ and $R > 0$. -/
theorem generalCodingGain_pos {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R)
    {R : ℝ} (hR : 0 < R) :
    0 < generalCodingGain N_T N_R R := by
  by_cases hne : N_T = N_R
  · subst hne
    simpa using codingGain_pos hNT hR
  · rw [generalCodingGain_def, ite_eq_right hne]
    dsimp only
    have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
    have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
    have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
    have hτ : 0 < |(N_T : ℝ) - (N_R : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    have hm : (0 : ℝ) < ((min N_T N_R : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_min hNT hNR)
    have hGamτ : 0 < Real.Gamma |(N_T : ℝ) - (N_R : ℝ)| := Real.Gamma_pos_of_pos hτ
    have hGamT : 0 < Real.Gamma (N_T : ℝ) := Real.Gamma_pos_of_pos hNT_pos
    have hGamR : 0 < Real.Gamma (N_R : ℝ) := Real.Gamma_pos_of_pos hNR_pos
    positivity

/-- **Strict antitonicity of the general modulation and coding gain in $R$**: for all
$N_T, N_R > 0$, $R \mapsto \mathcal{C}(N_T, N_R, R)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_generalCodingGain_rate {N_T N_R : ℕ} (hNT : 0 < N_T) (hNR : 0 < N_R) :
    StrictAntiOn (generalCodingGain N_T N_R) (Ioi 0) := by
  by_cases hne : N_T = N_R
  · subst hne
    intro R₁ hR₁ R₂ hR₂ hlt
    simpa [generalCodingGain_of_eq] using strictAntiOn_codingGain_rate hNT hR₁ hR₂ hlt
  · intro R₁ (hR₁ : 0 < R₁) R₂ (_ : 0 < R₂) hlt
    rw [generalCodingGain_def, generalCodingGain_def, ite_eq_right hne, ite_eq_right hne]
    dsimp only
    have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
    have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
    have hτ : 0 < |(N_T : ℝ) - (N_R : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    have hm : (0 : ℝ) < ((min N_T N_R : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_min hNT hNR)
    have hGam : 0 < (((min N_T N_R : ℕ) : ℝ) * Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ) /
        Real.Gamma |(N_T : ℝ) - (N_R : ℝ)|) ^ (1 / ((min N_T N_R : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos
        (mul_pos (mul_pos hm (Real.Gamma_pos_of_pos hNT_pos)) (Real.Gamma_pos_of_pos hNR_pos))
        (Real.Gamma_pos_of_pos hτ)) _
    have h2R₁ : 0 < (2 : ℝ) ^ R₁ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR₁)
    have h2_lt : (2 : ℝ) ^ R₁ - 1 < (2 : ℝ) ^ R₂ - 1 :=
      sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt) 1
    refine mul_lt_mul_of_pos_right ?_ hGam
    exact one_div_lt_one_div_of_lt (mul_pos hNT_pos h2R₁) (mul_lt_mul_of_pos_left h2_lt hNT_pos)

/-- For equal antennas $N_T = N_R$ and constant average transmit SNR $\gamma > 0$,
$P_{\mathrm{out}}^{\mathrm{Type-I}}(\gamma) = (\mathcal{C}(R) \gamma)^{-d} (\ln \gamma)^K$. -/
theorem asympOutageProb_const_eq_codingGain {N_T K : ℕ} (hNT : 0 < N_T)
    {γ : ℝ} (hγ : 0 < γ) {R : ℝ} (hR : 0 < R) :
    asympOutageProb N_T N_T K (fun _ ↦ γ) R =
      (codingGain N_T R * γ) ^ (-(diversityOrder N_T N_T K : ℝ)) *
        (Real.log γ) ^ K := by
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hGam : 0 < (Real.Gamma (N_T : ℝ)) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hNT_pos)
  have hCG_pos : 0 < codingGain N_T R := codingGain_pos hNT hR
  rw [asympOutageProb_of_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    diversityOrder_def, Nat.min_self, Nat.cast_mul, mul_comm (K : ℝ) (N_T : ℝ),
    show -((N_T : ℝ) * (K : ℝ)) = -(N_T : ℝ) * (K : ℝ) by ring,
    Real.rpow_mul (mul_pos hCG_pos hγ).le, Real.rpow_natCast _ K, ← mul_pow]
  refine congrArg (fun x : ℝ ↦ x ^ K) ?_
  have hsingle : (codingGain N_T R * γ) ^ (-(N_T : ℝ)) =
      ((N_T : ℝ) / γ * ((2 : ℝ) ^ R - 1)) ^ (N_T : ℝ) /
        ((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) := by
    rw [Real.rpow_neg (mul_pos hCG_pos hγ).le, ← Real.inv_rpow (mul_pos hCG_pos hγ).le]
    have hinv : (codingGain N_T R * γ)⁻¹ =
        ((N_T : ℝ) / γ * ((2 : ℝ) ^ R - 1)) *
          (((N_T : ℝ) * (Real.Gamma (N_T : ℝ)) ^ 2) ^ (1 / (N_T : ℝ)))⁻¹ := by
      rw [codingGain_def]
      field_simp [hNT_pos.ne', h2R.ne', hγ.ne']
    rw [hinv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hNT_pos.ne', Real.rpow_one]
    ring
  rw [hsingle]
  ring

/-- **Coding-gain parametrization of the asymptotic outage probability** (`arXiv:2209.14766v1`,
Eq. (13) / `\label{eqn:pro}`): for all $N_T, N_R > 0$, $\gamma > 0$, and $R > 0$,
$P_{\mathrm{out}}^{\mathrm{Type-I}}(\gamma) = (\mathcal{C}(R) \gamma)^{-d}
(\ln \gamma)^{K \mathbb{I}(N_T - N_R)}$. -/
theorem asympOutageProb_const_eq_generalCodingGain {N_T N_R K : ℕ}
    (hNT : 0 < N_T) (hNR : 0 < N_R) {γ : ℝ} (hγ : 0 < γ) {R : ℝ} (hR : 0 < R) :
    asympOutageProb N_T N_R K (fun _ ↦ γ) R =
      (generalCodingGain N_T N_R R * γ) ^ (-(diversityOrder N_T N_R K : ℝ)) *
        (Real.log γ) ^ (if N_T = N_R then K else 0) := by
  by_cases hne : N_T = N_R
  · subst hne
    simpa using asympOutageProb_const_eq_codingGain hNT hγ hR
  · rw [ite_eq_right hne, pow_zero, mul_one, generalCodingGain_def, ite_eq_right hne,
      asympOutageProb_of_ne hne]
    dsimp only
    set τ : ℝ := |(N_T : ℝ) - (N_R : ℝ)|
    set m : ℕ := min N_T N_R
    have hm_pos : 0 < m := lt_min hNT hNR
    have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
    have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
    have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
    have hτ_pos : 0 < τ := abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    have hGamT : 0 < Real.Gamma (N_T : ℝ) := Real.Gamma_pos_of_pos hNT_pos
    have hGamR : 0 < Real.Gamma (N_R : ℝ) := Real.Gamma_pos_of_pos hNR_pos
    have hGamτ : 0 < Real.Gamma τ := Real.Gamma_pos_of_pos hτ_pos
    have hexp : ((N_T : ℝ) + (N_R : ℝ)) / 2 - τ / 2 = (m : ℝ) :=
      half_add_sub_half_abs_eq_min N_T N_R
    rw [hexp, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      diversityOrder_def, Nat.cast_mul, mul_comm (K : ℝ) (m : ℝ),
      show -((m : ℝ) * (K : ℝ)) = -(m : ℝ) * (K : ℝ) by ring,
      Real.rpow_mul (by positivity), Real.rpow_natCast _ K]
    refine congrArg (fun x : ℝ ↦ x ^ K) ?_
    symm
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    have hinv : (1 / ((N_T : ℝ) * ((2 : ℝ) ^ R - 1)) *
        ((m : ℝ) * Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ) / Real.Gamma τ) ^
          (1 / (m : ℝ)) * γ)⁻¹ =
        ((N_T : ℝ) / γ * ((2 : ℝ) ^ R - 1)) *
          (((m : ℝ) * Real.Gamma (N_T : ℝ) * Real.Gamma (N_R : ℝ) / Real.Gamma τ) ^
            (1 / (m : ℝ)))⁻¹ := by
      field_simp [hNT_pos.ne', h2R.ne', hγ.ne']
    rw [hinv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hm_cast_pos.ne', Real.rpow_one]
    field_simp [hm_cast_pos.ne', hGamT.ne', hGamR.ne', hGamτ.ne']

/-- **Asymptotic outage expansion with little-$o$ remainder** (`arXiv:2209.14766v1`, Eq. (13) /
`\label{eqn:pro}`): as $\gamma \to \infty$,
$P_{\mathrm{out}}(\gamma) - (\mathcal{C}(R)\gamma)^{-d} (\ln \gamma)^{K \mathbb{I}(N_T - N_R)}
= o(\gamma^{-d} (\ln \gamma)^{K \mathbb{I}(N_T - N_R)})$. -/
theorem isLittleO_outageProb_sub_generalCodingGain {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) {R : ℝ} (hR : 0 < R) :
    (fun γ : ℝ ↦ outageProb N_T N_R K (fun _ ↦ γ) R -
      (generalCodingGain N_T N_R R * γ) ^ (-(diversityOrder N_T N_R K : ℝ)) *
        (Real.log γ) ^ (if N_T = N_R then K else 0)) =o[atTop]
      (fun γ : ℝ ↦ γ ^ (-(diversityOrder N_T N_R K : ℝ)) *
        (Real.log γ) ^ (if N_T = N_R then K else 0)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hCG : 0 < generalCodingGain N_T N_R R := generalCodingGain_pos hNT hNR hR
    have hratio := tendsto_outageProb_const_div_asympOutageProb (K := K) hNT hNR hR
    have hsub : Tendsto (fun γ : ℝ ↦
        (outageProb N_T N_R K (fun _ ↦ γ) R / asympOutageProb N_T N_R K (fun _ ↦ γ) R - 1) *
          (generalCodingGain N_T N_R R) ^ (-(diversityOrder N_T N_R K : ℝ))) atTop (𝓝 0) := by
      simpa using (hratio.sub_const 1).mul_const
        ((generalCodingGain N_T N_R R) ^ (-(diversityOrder N_T N_R K : ℝ)))
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hγ : 0 < γ := zero_lt_one.trans hγ1
    have hlog : 0 < Real.log γ := Real.log_pos hγ1
    rw [asympOutageProb_const_eq_generalCodingGain hNT hNR hγ hR,
      Real.mul_rpow hCG.le hγ.le]
    have hpow1 : 0 < (generalCodingGain N_T N_R R) ^ (-(diversityOrder N_T N_R K : ℝ)) :=
      Real.rpow_pos_of_pos hCG _
    have hpow2 : 0 < γ ^ (-(diversityOrder N_T N_R K : ℝ)) :=
      Real.rpow_pos_of_pos hγ _
    have hpow3 : 0 < (Real.log γ) ^ (if N_T = N_R then K else 0) :=
      pow_pos hlog _
    field_simp [hpow1.ne', hpow2.ne', hpow3.ne']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1 hzero
    have hγ : 0 < γ := zero_lt_one.trans hγ1
    have hlog : 0 < Real.log γ := Real.log_pos hγ1
    have hpos : 0 < γ ^ (-(diversityOrder N_T N_R K : ℝ)) *
        (Real.log γ) ^ (if N_T = N_R then K else 0) :=
      mul_pos (Real.rpow_pos_of_pos hγ _) (pow_pos hlog _)
    exact absurd hzero hpos.ne'

/-- **High-SNR log-log slope diversity theorem for the asymptotic outage probability**:
$-\lim_{\gamma \to \infty} \frac{\log P_{\mathrm{out}}^{\mathrm{Type-I}}(\gamma)}{\log \gamma}
= K \min(N_T, N_R)$. -/
theorem tendsto_neg_log_asympOutageProb_div_log_snr {N_T N_R K : ℕ}
    (hNT : 0 < N_T) (hNR : 0 < N_R) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun γ : ℝ ↦
      -Real.log (asympOutageProb N_T N_R K (fun _ ↦ γ) R) / Real.log γ)
      atTop (𝓝 (diversityOrder N_T N_R K : ℝ)) := by
  set d : ℝ := (diversityOrder N_T N_R K : ℝ)
  set C : ℝ := generalCodingGain N_T N_R R
  set e : ℕ := if N_T = N_R then K else 0
  have hC : 0 < C := generalCodingGain_pos hNT hNR hR
  have hinv : Tendsto (fun γ : ℝ ↦ (Real.log γ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hloglog : Tendsto (fun γ : ℝ ↦ Real.log (Real.log γ) / Real.log γ) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      Real.tendsto_log_atTop
    simpa [Function.comp_def] using h1
  have hlim : Tendsto (fun γ : ℝ ↦
      d + (d * Real.log C) * (Real.log γ)⁻¹ - (e : ℝ) * (Real.log (Real.log γ) / Real.log γ))
      atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul (d * Real.log C))).sub
      (hloglog.const_mul (e : ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
  have hγ : 0 < γ := zero_lt_one.trans hγ1
  have hlog : 0 < Real.log γ := Real.log_pos hγ1
  rw [asympOutageProb_const_eq_generalCodingGain hNT hNR hγ hR,
    show generalCodingGain N_T N_R R = C from rfl,
    show (if N_T = N_R then K else 0) = e from rfl,
    show (diversityOrder N_T N_R K : ℝ) = d from rfl,
    Real.log_mul (Real.rpow_pos_of_pos (mul_pos hC hγ) _).ne' (pow_pos hlog e).ne',
    Real.log_rpow (mul_pos hC hγ), Real.log_mul hC.ne' hγ.ne', Real.log_pow]
  field_simp [hlog.ne']
  ring

/-- **Diversity order theorem** (`arXiv:2209.14766v1`, Eq. (14) / `\label{eqn:div}`):
for $N_T, N_R, K > 0$ and $R > 0$, the diversity order of the Type-I HARQ aided MIMO-V2V system
with keyhole effect is
$d = -\lim_{\gamma \to \infty} \frac{\log P_{\mathrm{out}}(\gamma)}{\log \gamma}
= K \min(N_T, N_R)$. -/
theorem tendsto_neg_log_outageProb_div_log_snr {N_T N_R K : ℕ} [NeZero K]
    (hNT : 0 < N_T) (hNR : 0 < N_R) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun γ : ℝ ↦
      -Real.log (outageProb N_T N_R K (fun _ ↦ γ) R) / Real.log γ)
      atTop (𝓝 (diversityOrder N_T N_R K : ℝ)) := by
  have hratio := tendsto_outageProb_const_div_asympOutageProb (K := K) hNT hNR hR
  have hlog_ratio : Tendsto (fun γ : ℝ ↦
      Real.log (outageProb N_T N_R K (fun _ ↦ γ) R /
        asympOutageProb N_T N_R K (fun _ ↦ γ) R)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hinv : Tendsto (fun γ : ℝ ↦ (Real.log γ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim := (tendsto_neg_log_asympOutageProb_div_log_snr (K := K) hNT hNR hR).sub
    (hlog_ratio.mul hinv)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  have hev_pos : ∀ᶠ γ : ℝ in atTop,
      0 < outageProb N_T N_R K (fun _ ↦ γ) R /
        asympOutageProb N_T N_R K (fun _ ↦ γ) R :=
    hratio.eventually (lt_mem_nhds one_pos)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_pos] with γ hγ1 hpos
  have hasy_pos : 0 < asympOutageProb N_T N_R K (fun _ ↦ γ) R :=
    asympOutageProb_pos hNT hNR (fun _ ↦ hγ1) hR
  have hout_pos : 0 < outageProb N_T N_R K (fun _ ↦ γ) R :=
    (div_pos_iff_of_pos_right hasy_pos).mp hpos
  have hlog : 0 < Real.log γ := Real.log_pos hγ1
  rw [Real.log_div hout_pos.ne' hasy_pos.ne']
  field_simp [hlog.ne']
  ring

/-- **Base-independent diversity order theorem** (Eq. (14)): for any logarithm base $b > 0$ with
$b \ne 1$, $-\lim_{\gamma \to \infty} \frac{\log_b P_{\mathrm{out}}(\gamma)}{\log_b \gamma}
= K \min(N_T, N_R)$. -/
theorem tendsto_neg_logb_outageProb_div_logb_snr {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1)
    {N_T N_R K : ℕ} [NeZero K] (hNT : 0 < N_T) (hNR : 0 < N_R) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun γ : ℝ ↦
      -Real.logb b (outageProb N_T N_R K (fun _ ↦ γ) R) / Real.logb b γ)
      atTop (𝓝 (diversityOrder N_T N_R K : ℝ)) := by
  have hlogb : Real.log b ≠ 0 := by
    rw [ne_eq, Real.log_eq_zero]
    push Not
    exact ⟨hb.ne', hb1, by linarith⟩
  refine (tendsto_neg_log_outageProb_div_log_snr (K := K) hNT hNR hR).congr fun γ ↦ ?_
  unfold Real.logb
  field_simp [hlogb]

/-! ### Section VI: Numerical Benchmark Verification -/

/-- Joint intended-domain verification on the Section VI equal-antenna benchmark configuration
$(N_T, N_R, K, R) = (2, 2, 3, 3\text{ bps/Hz})$ (Figs. 2, 5, 6). -/
theorem benchmark_equal_antennas :
    diversityOrder 2 2 3 = 6 ∧
      diversityOrder 2 2 3 < 3 * 2 * 2 ∧
      0 < codingGain 2 3 ∧
      outageProb 2 2 3 (fun _ ↦ 10) 3 < outageProb 2 2 1 (fun _ ↦ 10) 3 ∧
      Tendsto (fun γ : ℝ ↦ outageProb 2 2 3 (fun _ ↦ γ) 3 /
        asympOutageProb 2 2 3 (fun _ ↦ γ) 3) atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦ -Real.log (outageProb 2 2 3 (fun _ ↦ γ) 3) / Real.log γ)
        atTop (𝓝 6) ∧
      ConvexOn ℝ (Ici 0) (fun R : ℝ ↦ asympOutageProb 2 2 3 (fun _ ↦ 10) R) := by
  refine ⟨by decide, by decide, codingGain_pos (by decide) (by norm_num),
    outageProb_lt_noHARQ (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    tendsto_outageProb_const_div_asympOutageProb (by decide) (by decide) (by norm_num), ?_,
    convexOn_asympOutageProb_rate (by decide) (by decide) (fun _ ↦ by norm_num)⟩
  simpa [diversityOrder] using
    tendsto_neg_log_outageProb_div_log_snr (N_T := 2) (N_R := 2) (K := 3)
      (by decide) (by decide) (R := 3) (by norm_num)

/-- Joint intended-domain verification on the Section VI unequal-antenna benchmark configuration
$(N_T, N_R, K, R) = (3, 2, 3, 3\text{ bps/Hz})$ (Fig. 3). -/
theorem benchmark_unequal_antennas :
    diversityOrder 3 2 3 = 6 ∧
      diversityOrder 3 2 3 < 3 * 3 * 2 ∧
      0 < generalCodingGain 3 2 3 ∧
      outageProb 3 2 3 (fun _ ↦ 10) 3 < outageProb 3 2 1 (fun _ ↦ 10) 3 ∧
      Tendsto (fun γ : ℝ ↦ outageProb 3 2 3 (fun _ ↦ γ) 3 /
        asympOutageProb 3 2 3 (fun _ ↦ γ) 3) atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦ -Real.log (outageProb 3 2 3 (fun _ ↦ γ) 3) / Real.log γ)
        atTop (𝓝 6) ∧
      ConvexOn ℝ (Ici 0) (fun R : ℝ ↦ asympOutageProb 3 2 3 (fun _ ↦ 10) R) := by
  refine ⟨by decide, by decide, generalCodingGain_pos (by decide) (by decide) (by norm_num),
    outageProb_lt_noHARQ (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    tendsto_outageProb_const_div_asympOutageProb (by decide) (by decide) (by norm_num), ?_,
    convexOn_asympOutageProb_rate (by decide) (by decide) (fun _ ↦ by norm_num)⟩
  simpa [diversityOrder] using
    tendsto_neg_log_outageProb_div_log_snr (N_T := 3) (N_R := 2) (K := 3)
      (by decide) (by decide) (R := 3) (by norm_num)

/-- Joint intended-domain verification on the Section VI unequal-antenna benchmark configuration
$(N_T, N_R, K, R) = (2, 3, 3, 3\text{ bps/Hz})$ (Fig. 4). -/
theorem benchmark_unequal_antennas_rx :
    diversityOrder 2 3 3 = 6 ∧
      diversityOrder 2 3 3 < 3 * 2 * 3 ∧
      0 < generalCodingGain 2 3 3 ∧
      outageProb 2 3 3 (fun _ ↦ 10) 3 < outageProb 2 3 1 (fun _ ↦ 10) 3 ∧
      Tendsto (fun γ : ℝ ↦ outageProb 2 3 3 (fun _ ↦ γ) 3 /
        asympOutageProb 2 3 3 (fun _ ↦ γ) 3) atTop (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦ -Real.log (outageProb 2 3 3 (fun _ ↦ γ) 3) / Real.log γ)
        atTop (𝓝 6) ∧
      ConvexOn ℝ (Ici 0) (fun R : ℝ ↦ asympOutageProb 2 3 3 (fun _ ↦ 10) R) := by
  refine ⟨by decide, by decide, generalCodingGain_pos (by decide) (by decide) (by norm_num),
    outageProb_lt_noHARQ (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    tendsto_outageProb_const_div_asympOutageProb (by decide) (by decide) (by norm_num), ?_,
    convexOn_asympOutageProb_rate (by decide) (by decide) (fun _ ↦ by norm_num)⟩
  simpa [diversityOrder] using
    tendsto_neg_log_outageProb_div_log_snr (N_T := 2) (N_R := 3) (K := 3)
      (by decide) (by decide) (R := 3) (by norm_num)

end Papers.arxiv_2209_14766
