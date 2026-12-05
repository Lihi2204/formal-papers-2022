module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12784.FadingDistribution
public import Papers.arxiv_2209_12784.FadingSpace
public import Papers.arxiv_2209_12784.GammaMixture
public import Papers.arxiv_2209_12784.OutageSeries
public import Papers.arxiv_2209_12784.SystemModel
public import Papers.arxiv_2209_12784.TimeCorrelation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# High-SNR Asymptotic Outage Probability and Time Correlation Impact (Section III-C)

This module formalizes the high-SNR asymptotic outage analysis of Type I HARQ over
time-correlated Rayleigh fading channels from Sections III-C.1 and III-C.3 of
`arXiv:2209.12784v1`:

1. **Zero-Index Isolation (Section III-C.1, Eq. (16), `\label{eqn:out_prob_to_der_asy}`)**:
   factoring $\mathcal{P}_{\mathrm{out}}(K)$ as its $\mathbf{n} = \mathbf{0}$ leading term
   times $1 + \mathrm{tailRatioSum}(\rho, \delta, P, \sigma, R)$, both for `outageProb` and
   directly on any probability space carrying `(h₀, w) ~ i.i.d. CN(0, 1)`.
2. **High-SNR Tail Decay and Leading Expansion (Section III-C.1, Eqs. (19)–(20))**:
   under transmit power scaling $P_k = p_k P_T$ as $P_T \to \infty$, `tailRatioSum` decays as
   $O(P_T^{-1})$ and hence $o(P_T^{-0.5})$, yielding
   $$\mathcal{P}_{\mathrm{out}}(K)
     = W_{\mathbf{0}} F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)
       (1 + o(P_T^{-0.5}))$$
   (Eq. (19), `\label{eqn:out_prob_asym_ind}`) and the leading power-law expansion of Eq. (20)
   (`\label{eqn:asym_out_fin}`).
3. **Decoupled Physical Asymptotic Outage Probability (Section III-C.1, Eq. (21))**:
   $$\mathcal{P}_{\mathrm{out}}^{\mathrm{asymp}}(K)
     = (2^R - 1)^K \left(\prod_{k=1}^K \frac{1}{P_k \sigma_k^2}\right)
       \frac{1}{\ell(\rho, K)}$$
   (`\label{eqn:out_prob_fina_phys}`), proving $\mathcal{P}_{\mathrm{out}}(K) -
   \mathcal{P}_{\mathrm{out}}^{\mathrm{asymp}}(K) = o(P_T^{-K})$ and ratio convergence to $1$,
   both for `outageProb` and directly for `P_meas.real {ω | ∀ k, I_k(ω) < R}`.
4. **Impact of Time Correlation (Section III-C.3, Lemma 3)**:
   monotonicity (`MonotoneOn`) and strict monotonicity (`StrictMonoOn` for $K \ge 2$) of
   $\rho \mapsto \mathcal{P}_{\mathrm{out}}^{\mathrm{asymp}}(K)$ on $[0, 1)$, proving that time
   correlation degrades high-SNR outage performance.

## Main declarations

* `Papers.«arxiv-2209.12784».summable_mixtureWeight_mul_indepGammaJointCdf`: summability of
  $W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(z)$.
* `Papers.«arxiv-2209.12784».tailRatioSum`: normalized nonzero-index tail ratio sum in Eq. (16).
* `Papers.«arxiv-2209.12784».outageProb_eq_zero_term_mul_one_add_tailRatioSum`,
  `Papers.«arxiv-2209.12784».outageProb_eq_zero_term_mul_one_add_tsum_ne_zero`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_eq_zero_term_mul_one_add_tsum_ne_zero`:
  exact $\mathbf{n} = \mathbf{0}$ factorization of $\mathcal{P}_{\mathrm{out}}(K)$ (Eq. (16)).
* `Papers.«arxiv-2209.12784».isBigO_tailRatioSum_inv`,
  `Papers.«arxiv-2209.12784».isLittleO_tailRatioSum_rpow_neg_half`,
  `Papers.«arxiv-2209.12784».tendsto_tailRatioSum_atTop`: tail decay estimates.
* `Papers.«arxiv-2209.12784».isLittleO_outageProb_sub_zero_term`,
  `Papers.«arxiv-2209.12784».tendsto_outageProb_div_zero_term_atTop`,
  `Papers.«arxiv-2209.12784».isLittleO_outageProb_sub_leading`,
  `Papers.«arxiv-2209.12784».isLittleO_measureReal_outageEvent_sub_zero_term`,
  `Papers.«arxiv-2209.12784».tendsto_measureReal_outageEvent_div_zero_term_atTop`,
  `Papers.«arxiv-2209.12784».isLittleO_measureReal_outageEvent_sub_leading`: Eqs. (19)–(20).
* `Papers.«arxiv-2209.12784».asympOutageProb`,
  `Papers.«arxiv-2209.12784».mixtureWeight_zero_div_prod_eq_inv_timeCorrFactor`,
  `Papers.«arxiv-2209.12784».isLittleO_outageProb_sub_asympOutageProb`,
  `Papers.«arxiv-2209.12784».tendsto_outageProb_div_asympOutageProb_atTop`,
  `Papers.«arxiv-2209.12784».isLittleO_measureReal_outageEvent_sub_asympOutageProb`,
  `Papers.«arxiv-2209.12784».tendsto_measureReal_outageEvent_div_asympOutageProb_atTop`: Eq. (21).
* `Papers.«arxiv-2209.12784».monotoneOn_asympOutageProb`,
  `Papers.«arxiv-2209.12784».strictMonoOn_asympOutageProb`,
  `Papers.«arxiv-2209.12784».asympOutageProb_zero_le`,
  `Papers.«arxiv-2209.12784».asympOutageProb_zero_lt`: Section III-C.3 monotonicity.

## Source correspondence

* Section III-C.1, Eq. (16) (`\label{eqn:out_prob_to_der_asy}`) ↔
  `Papers.«arxiv-2209.12784».tailRatioSum`,
  `Papers.«arxiv-2209.12784».outageProb_eq_zero_term_mul_one_add_tailRatioSum`,
  `Papers.«arxiv-2209.12784».outageProb_eq_zero_term_mul_one_add_tsum_ne_zero`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_eq_zero_term_mul_one_add_tsum_ne_zero`
* Section III-C.1, Eq. (19) (`\label{eqn:out_prob_asym_ind}`) ↔
  `Papers.«arxiv-2209.12784».isLittleO_tailRatioSum_rpow_neg_half`,
  `Papers.«arxiv-2209.12784».isLittleO_outageProb_sub_zero_term`,
  `Papers.«arxiv-2209.12784».tendsto_outageProb_div_zero_term_atTop`,
  `Papers.«arxiv-2209.12784».isLittleO_measureReal_outageEvent_sub_zero_term`,
  `Papers.«arxiv-2209.12784».tendsto_measureReal_outageEvent_div_zero_term_atTop`
* Section III-C.1, Eq. (20) (`\label{eqn:asym_out_fin}`) ↔
  `Papers.«arxiv-2209.12784».indepGammaAsympCoeff_zero_snrThreshold`,
  `Papers.«arxiv-2209.12784».isLittleO_outageProb_sub_leading`,
  `Papers.«arxiv-2209.12784».isLittleO_measureReal_outageEvent_sub_leading`
* Section III-C.1, Eq. (21) (`\label{eqn:out_prob_fina_phys}`) ↔
  `Papers.«arxiv-2209.12784».asympOutageProb`,
  `Papers.«arxiv-2209.12784».mixtureWeight_zero_div_prod_eq_inv_timeCorrFactor`,
  `Papers.«arxiv-2209.12784».asympOutageProb_mul_scale_eq_leading`,
  `Papers.«arxiv-2209.12784».isLittleO_outageProb_sub_asympOutageProb`,
  `Papers.«arxiv-2209.12784».tendsto_outageProb_div_asympOutageProb_atTop`,
  `Papers.«arxiv-2209.12784».isLittleO_measureReal_outageEvent_sub_asympOutageProb`,
  `Papers.«arxiv-2209.12784».tendsto_measureReal_outageEvent_div_asympOutageProb_atTop`
* Section III-C.3, Lemma 3 (`\label{lem:lemma_3}`, line 219) ↔
  `Papers.«arxiv-2209.12784».monotoneOn_asympOutageProb`,
  `Papers.«arxiv-2209.12784».strictMonoOn_asympOutageProb`,
  `Papers.«arxiv-2209.12784».asympOutageProb_zero_le`,
  `Papers.«arxiv-2209.12784».asympOutageProb_zero_lt`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### 1. Series Summability and Zero-Index Isolation (Section III-C.1, Eq. (16)) -/

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the weighted independent Gamma joint CDF series
$\sum_{\mathbf{n}} W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ is summable for
any threshold vector $z$. -/
theorem summable_mixtureWeight_mul_indepGammaJointCdf {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (P σ : Fin K → ℝ) (z : Fin K → ℝ) :
    Summable (fun n : Fin K → ℕ ↦ mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_nonneg ρ δ P σ n z))
    (fun n ↦ mul_le_of_le_one_right (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_le_one ρ δ P σ n z))
    (summable_mixtureWeight hρ0 hρ1 hδ)

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the zero-index mixture weight $W_{\mathbf{0}}$ is
strictly positive. -/
theorem mixtureWeight_zero_pos {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    0 < mixtureWeight ρ δ (0 : Fin K → ℕ) := by
  rw [mixtureWeight_zero]
  exact div_pos one_pos (one_add_corrRatioSum_pos hρ0 hρ1 hδ K)

/-- The $\mathbf{n} = \mathbf{0}$ leading term is a lower bound for `outageProb`. -/
theorem zero_term_le_outageProb {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hR : 0 ≤ R) :
    mixtureWeight ρ δ (0 : Fin K → ℕ) *
        indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R) ≤
      outageProb ρ δ P σ R := by
  rw [outageProb_eq_tsum hP hσ hρ0 hρ1 hδ hR]
  exact (summable_mixtureWeight_mul_indepGammaJointCdf hρ0 hρ1 hδ P σ _).le_tsum (0 : Fin K → ℕ)
    (fun n _ ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_nonneg ρ δ P σ n _))

/-- The normalized tail ratio sum
$$\frac{1}{W_{\mathbf{0}}} \sum_{\mathbf{n} \ne \mathbf{0}}
  W_{\mathbf{n}} \frac{F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)}
    {F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)}$$
isolating the contribution of all nonzero multi-indices $\mathbf{n} \ne \mathbf{0}$ relative to
the $\mathbf{n} = \mathbf{0}$ leading term. -/
def tailRatioSum (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) : ℝ :=
  (1 / mixtureWeight ρ δ (0 : Fin K → ℕ)) *
    ∑' n : {n : Fin K → ℕ // n ≠ 0},
      mixtureWeight ρ δ (n : Fin K → ℕ) *
        (indepGammaJointCdf ρ δ P σ (n : Fin K → ℕ) (fun _ ↦ snrThreshold R) /
          indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R))

/-- Definitional expansion of `tailRatioSum`. -/
theorem tailRatioSum_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) :
    tailRatioSum ρ δ P σ R =
      (1 / mixtureWeight ρ δ (0 : Fin K → ℕ)) *
        ∑' n : {n : Fin K → ℕ // n ≠ 0},
          mixtureWeight ρ δ (n : Fin K → ℕ) *
            (indepGammaJointCdf ρ δ P σ (n : Fin K → ℕ) (fun _ ↦ snrThreshold R) /
              indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R)) := by
  rfl

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the normalized tail ratio sum
`tailRatioSum ρ δ P σ R` is nonnegative. -/
theorem tailRatioSum_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (R : ℝ) : 0 ≤ tailRatioSum ρ δ P σ R := by
  rw [tailRatioSum_def]
  refine mul_nonneg (div_nonneg zero_le_one (mixtureWeight_nonneg hρ0 hρ1 hδ (0 : Fin K → ℕ))) ?_
  refine tsum_nonneg fun n ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n.1) ?_
  exact div_nonneg (indepGammaJointCdf_nonneg _ _ _ _ _ _) (indepGammaJointCdf_nonneg _ _ _ _ _ _)

private lemma tsum_eq_zero_add_subtype {f : (Fin K → ℕ) → ℝ} (hf : Summable f) :
    (∑' n : Fin K → ℕ, f n) = f (0 : Fin K → ℕ) + ∑' n : {n : Fin K → ℕ // n ≠ 0}, f n.1 := by
  classical
  rw [hf.tsum_eq_add_tsum_ite (0 : Fin K → ℕ)]
  congr 1
  refine Eq.trans (tsum_congr fun n ↦ ?_) (tsum_subtype (s := {n : Fin K → ℕ | n ≠ 0}) f).symm
  by_cases hn : n = 0 <;> simp [hn]

/-- Exact factorization of `outageProb` isolating the $\mathbf{n} = \mathbf{0}$ leading term and
`tailRatioSum` (Section III-C.1, Eq. (16), `\label{eqn:out_prob_to_der_asy}`):
$$\mathcal{P}_{\mathrm{out}}(K)
  = W_{\mathbf{0}} F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)
    \left(1 + \mathrm{tailRatioSum}(\rho, \delta, P, \sigma, R)\right).$$ -/
theorem outageProb_eq_zero_term_mul_one_add_tailRatioSum
    {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    outageProb ρ δ P σ R =
      mixtureWeight ρ δ (0 : Fin K → ℕ) *
        indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R) *
        (1 + tailRatioSum ρ δ P σ R) := by
  let z : Fin K → ℝ := fun _ ↦ snrThreshold R
  let f : (Fin K → ℕ) → ℝ := fun n ↦ mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z
  have hf : Summable f := summable_mixtureWeight_mul_indepGammaJointCdf hρ0 hρ1 hδ P σ z
  have hW0 : mixtureWeight ρ δ (0 : Fin K → ℕ) ≠ 0 := (mixtureWeight_zero_pos hρ0 hρ1 hδ).ne'
  have hF0 : indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) z ≠ 0 :=
    (indepGammaJointCdf_pos hP hσ hρ0 hρ1 hδ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold_pos hR)).ne'
  have hsplit := tsum_eq_zero_add_subtype hf
  have htail :
      (∑' n : {n : Fin K → ℕ // n ≠ 0},
        mixtureWeight ρ δ (n : Fin K → ℕ) *
          (indepGammaJointCdf ρ δ P σ (n : Fin K → ℕ) z /
            indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) z)) =
        (∑' n : {n : Fin K → ℕ // n ≠ 0}, f n.1) /
          indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) z := by
    rw [← tsum_div_const]
    exact tsum_congr fun n ↦ by dsimp [f]; ring
  rw [outageProb_eq_tsum hP hσ hρ0 hρ1 hδ hR.le, tailRatioSum_def]
  change (∑' n : Fin K → ℕ, f n) =
    mixtureWeight ρ δ (0 : Fin K → ℕ) * indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) z *
      (1 + (1 / mixtureWeight ρ δ (0 : Fin K → ℕ)) *
        ∑' n : {n : Fin K → ℕ // n ≠ 0},
          mixtureWeight ρ δ (n : Fin K → ℕ) *
            (indepGammaJointCdf ρ δ P σ (n : Fin K → ℕ) z /
              indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) z))
  rw [hsplit, htail]
  dsimp [f]
  field_simp [hW0, hF0]

/-- Expanded form of the zero-index factorization of `outageProb` over $\mathbf{n} \ne \mathbf{0}$
(Section III-C.1, Eq. (16), `\label{eqn:out_prob_to_der_asy}`). -/
theorem outageProb_eq_zero_term_mul_one_add_tsum_ne_zero
    {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    outageProb ρ δ P σ R =
      mixtureWeight ρ δ (0 : Fin K → ℕ) *
        indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R) *
        (1 + (1 / mixtureWeight ρ δ (0 : Fin K → ℕ)) *
          ∑' n : {n : Fin K → ℕ // n ≠ 0},
            mixtureWeight ρ δ (n : Fin K → ℕ) *
              (indepGammaJointCdf ρ δ P σ (n : Fin K → ℕ) (fun _ ↦ snrThreshold R) /
                indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R))) :=
  outageProb_eq_zero_term_mul_one_add_tailRatioSum hP hσ hρ0 hρ1 hδ hR

/-- **Eq. (16) (probability-space form)**: on any probability space carrying jointly independent
`h₀, w₁, ..., w_K ~ CN(0, 1)`, the outage probability `P(∀ k, I_k < R)` factors into the
`n = 0` term times `1 + (1 / W₀) ∑'_{n ≠ 0} W_n (F_{A_n} / F_{A_0})`. -/
theorem measureReal_outageEvent_eq_zero_term_mul_one_add_tsum_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    {R : ℝ} (hR : 0 < R) :
    P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo (receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} =
      mixtureWeight ρ δ (0 : Fin K → ℕ) *
        indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R) *
        (1 + (1 / mixtureWeight ρ δ (0 : Fin K → ℕ)) *
          ∑' n : {n : Fin K → ℕ // n ≠ 0},
            mixtureWeight ρ δ (n : Fin K → ℕ) *
              (indepGammaJointCdf ρ δ P σ (n : Fin K → ℕ) (fun _ ↦ snrThreshold R) /
                indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R))) := by
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind R]
  exact outageProb_eq_zero_term_mul_one_add_tsum_ne_zero hP hσ hρ0 hρ1 hδ hR

/-! ### 2. High-SNR Tail Decay and Power-Law Expansion (Section III-C.1, Eqs. (19)–(20)) -/

private lemma summable_mixtureWeight_mul_pow_sum {ρ δ u : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Summable (fun n : Fin K → ℕ ↦ mixtureWeight ρ δ n * u ^ (∑ k : Fin K, n k)) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n) (pow_nonneg hu0 _))
    (fun n ↦ mul_le_of_le_one_right (mixtureWeight_nonneg hρ0 hρ1 hδ n) (pow_le_one₀ hu0 hu1))
    (summable_mixtureWeight hρ0 hρ1 hδ)

private lemma hasSum_mixtureWeight_mul_pow_sum {ρ δ u : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : Fin K → ℕ ↦ mixtureWeight ρ δ n * u ^ (∑ k : Fin K, n k))
      (mixtureWeight ρ δ (0 : Fin K → ℕ) *
        (1 - (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) * u)⁻¹) := by
  let q : ℝ := corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)
  have hS : 0 ≤ corrRatioSum ρ δ K := corrRatioSum_nonneg hρ0 hρ1 hδ K
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  have hq0 : 0 ≤ q := div_nonneg hS h1S.le
  have hq1 : q < 1 := (div_lt_one h1S).mpr (by linarith)
  have hqu0 : 0 ≤ q * u := mul_nonneg hq0 hu0
  have hqu1 : q * u < 1 := (mul_le_of_le_one_right hq0 hu1).trans_lt hq1
  let s : ℕ → Set (Fin K → ℕ) :=
    fun t ↦ ↑(Finset.piAntidiag (Finset.univ : Finset (Fin K)) t)
  have hs : ∀ n : Fin K → ℕ, ∃! t : ℕ, n ∈ s t := fun n ↦
    ⟨∑ k : Fin K, n k, by simp [s], fun t ht ↦ by simpa [s, eq_comm] using ht⟩
  have hslice : ∀ t : ℕ,
      (∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
        mixtureWeight ρ δ n * u ^ (∑ k : Fin K, n k)) =
      mixtureWeight ρ δ (0 : Fin K → ℕ) * (q * u) ^ t := by
    intro t
    have hcongr :
        (∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
          mixtureWeight ρ δ n * u ^ (∑ k : Fin K, n k)) =
        (∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
          mixtureWeight ρ δ n) * u ^ t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_piAntidiag.mp hn).1]
    rw [hcongr, sum_mixtureWeight_degree_eq, mixtureWeight_zero, mul_pow, mul_assoc]
  have hdeg :
      HasSum
        (fun t : ℕ ↦
          ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
            mixtureWeight ρ δ n * u ^ (∑ k : Fin K, n k))
        (mixtureWeight ρ δ (0 : Fin K → ℕ) * (1 - q * u)⁻¹) := by
    simp_rw [hslice]
    exact (hasSum_geometric_of_lt_one hqu0 hqu1).mul_left (mixtureWeight ρ δ (0 : Fin K → ℕ))
  let F : (Fin K → ℕ) → ℝ := fun n ↦ mixtureWeight ρ δ n * u ^ (∑ k : Fin K, n k)
  change HasSum F (mixtureWeight ρ δ (0 : Fin K → ℕ) * (1 - q * u)⁻¹)
  rw [← (Set.sigmaEquiv s hs).hasSum_iff]
  refine HasSum.sigma_of_hasSum hdeg
    (g := fun t ↦ ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t, F n)
    (fun t ↦ ?_)
    ((Set.sigmaEquiv s hs).summable_iff.mpr (summable_mixtureWeight_mul_pow_sum hρ0 hρ1 hδ hu0 hu1))
  have hsum := hasSum_fintype (fun n : s t ↦ F (n : Fin K → ℕ))
  rwa [Finset.sum_finset_coe] at hsum

private lemma tail_mixtureWeight_mul_pow_sum_le {ρ δ u : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    (1 / mixtureWeight ρ δ (0 : Fin K → ℕ)) *
      (∑' n : {n : Fin K → ℕ // n ≠ 0},
        mixtureWeight ρ δ (n : Fin K → ℕ) * u ^ (∑ k : Fin K, (n : Fin K → ℕ) k)) ≤
      2 * u := by
  let q : ℝ := corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)
  have hS : 0 ≤ corrRatioSum ρ δ K := corrRatioSum_nonneg hρ0 hρ1 hδ K
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  have hq1 : q ≤ 1 := (div_le_one h1S).mpr (by linarith)
  have hu1 : u ≤ 1 := hu_half.trans (by norm_num)
  have hf := summable_mixtureWeight_mul_pow_sum (K := K) hρ0 hρ1 hδ hu0 hu1
  have hsum := (hasSum_mixtureWeight_mul_pow_sum (K := K) hρ0 hρ1 hδ hu0 hu1).tsum_eq
  have hsplit := tsum_eq_zero_add_subtype hf
  have h0 : mixtureWeight ρ δ (0 : Fin K → ℕ) * u ^ (∑ k : Fin K, (0 : Fin K → ℕ) k) =
      mixtureWeight ρ δ (0 : Fin K → ℕ) := by simp
  rw [hsum, h0] at hsplit
  have hW0_pos : 0 < mixtureWeight ρ δ (0 : Fin K → ℕ) := mixtureWeight_zero_pos hρ0 hρ1 hδ
  have hsub :
      (∑' n : {n : Fin K → ℕ // n ≠ 0},
        mixtureWeight ρ δ (n : Fin K → ℕ) * u ^ (∑ k : Fin K, (n : Fin K → ℕ) k)) =
      mixtureWeight ρ δ (0 : Fin K → ℕ) * ((1 - q * u)⁻¹ - 1) := by linarith
  rw [hsub, ← mul_assoc, one_div_mul_cancel hW0_pos.ne', one_mul]
  have hqu_le_u : q * u ≤ u := (mul_le_mul_of_nonneg_right hq1 hu0).trans_eq (one_mul u)
  have h1_sub_pos : 0 < 1 - q * u := by linarith
  have hfrac : (1 - q * u)⁻¹ - 1 = (q * u) / (1 - q * u) := by
    rw [inv_eq_one_div, div_sub_one h1_sub_pos.ne']
    ring
  rw [hfrac, div_le_iff₀ h1_sub_pos]
  nlinarith

private lemma one_sub_rpow_delayExp_pos {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (k : Fin K) : 0 < 1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) := by
  rw [← roundDelayExp_def]
  exact one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k

private lemma tailRatioSum_le_two_mul_div {ρ δ P_T : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    let c : Fin K → ℝ := fun k ↦
      snrThreshold R / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))
    let C : ℝ := 1 + ∑ k : Fin K, c k
    2 * C ≤ P_T → tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R ≤ (2 * C) / P_T := by
  intro c C hPT_ge
  have hc_pos : ∀ k : Fin K, 0 < c k := fun k ↦
    div_pos (snrThreshold_pos hR)
      (mul_pos (mul_pos (hp k) (sq_pos_of_ne_zero (hσ k)))
        (one_sub_rpow_delayExp_pos hρ0 hρ1 hδ k))
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ k : Fin K, c k := Finset.sum_nonneg fun k _ ↦ (hc_pos k).le
    linarith
  have hPT : 0 < P_T := by linarith
  have hc_le_C : ∀ k : Fin K, c k ≤ C := fun k ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ (hc_pos j).le) (Finset.mem_univ k)
    linarith
  let u : ℝ := C / P_T
  have hu0 : 0 ≤ u := div_nonneg hC_pos.le hPT.le
  have hu_half : u ≤ 1 / 2 := (div_le_iff₀ hPT).mpr (by linarith)
  have hu1 : u ≤ 1 := hu_half.trans (by norm_num)
  have hP : ∀ k : Fin K, 0 < p k * P_T := fun k ↦ mul_pos (hp k) hPT
  have hterm_le : ∀ n : {n : Fin K → ℕ // n ≠ 0},
      mixtureWeight ρ δ (n : Fin K → ℕ) *
        (indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (n : Fin K → ℕ) (fun _ ↦ snrThreshold R) /
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
            (fun _ ↦ snrThreshold R)) ≤
      mixtureWeight ρ δ (n : Fin K → ℕ) * u ^ (∑ k : Fin K, (n : Fin K → ℕ) k) := by
    intro n
    refine mul_le_mul_of_nonneg_left ?_ (mixtureWeight_nonneg hρ0 hρ1 hδ n.1)
    refine (indepGammaJointCdf_div_zero_le hP hσ hρ0 hρ1 hδ n.1
      (z := fun _ ↦ snrThreshold R) (fun _ ↦ snrThreshold_pos hR)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · have hden := mul_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k)))
        (one_sub_rpow_delayExp_pos hρ0 hρ1 hδ k)
      exact pow_nonneg (div_nonneg (snrThreshold_pos hR).le hden.le) _
    · have hden := mul_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k)))
        (one_sub_rpow_delayExp_pos hρ0 hρ1 hδ k)
      refine pow_le_pow_left₀ (div_nonneg (snrThreshold_pos hR).le hden.le) ?_ (n.1 k)
      have hrew : snrThreshold R /
          (p k * P_T * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) = c k / P_T := by
        dsimp [c]; rw [div_div]; ring_nf
      rw [hrew]
      exact div_le_div_of_nonneg_right (hc_le_C k) hPT.le
  have hsumm_rhs :
      Summable (fun n : {n : Fin K → ℕ // n ≠ 0} ↦
        mixtureWeight ρ δ (n : Fin K → ℕ) * u ^ (∑ k : Fin K, (n : Fin K → ℕ) k)) :=
    (summable_mixtureWeight_mul_pow_sum hρ0 hρ1 hδ hu0 hu1).subtype _
  have hsumm_lhs :
      Summable (fun n : {n : Fin K → ℕ // n ≠ 0} ↦
        mixtureWeight ρ δ (n : Fin K → ℕ) *
          (indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (n : Fin K → ℕ)
              (fun _ ↦ snrThreshold R) /
            indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
              (fun _ ↦ snrThreshold R))) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n.1)
        (div_nonneg (indepGammaJointCdf_nonneg _ _ _ _ _ _)
          (indepGammaJointCdf_nonneg _ _ _ _ _ _)))
      hterm_le hsumm_rhs
  rw [tailRatioSum_def]
  have hW0_nonneg : 0 ≤ 1 / mixtureWeight ρ δ (0 : Fin K → ℕ) :=
    div_nonneg zero_le_one (mixtureWeight_nonneg hρ0 hρ1 hδ (0 : Fin K → ℕ))
  refine (mul_le_mul_of_nonneg_left (hsumm_lhs.tsum_le_tsum hterm_le hsumm_rhs) hW0_nonneg).trans ?_
  exact (tail_mixtureWeight_mul_pow_sum_le hρ0 hρ1 hδ hu0 hu_half).trans_eq (by dsimp [u]; ring)

/-- Under transmit power scaling $P_k = p_k P_T$ as $P_T \to \infty$, the normalized tail ratio
sum `tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R` decays as $O(P_T^{-1})$. -/
theorem isBigO_tailRatioSum_inv {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Asymptotics.IsBigO atTop
      (fun P_T : ℝ ↦ tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R)
      (fun P_T : ℝ ↦ P_T⁻¹) := by
  let c : Fin K → ℝ := fun k ↦
    snrThreshold R / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))
  let C : ℝ := 1 + ∑ k : Fin K, c k
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [eventually_ge_atTop (2 * C), eventually_gt_atTop (0 : ℝ)] with P_T hPT_C hPT0
  rw [Real.norm_of_nonneg (tailRatioSum_nonneg hρ0 hρ1 hδ _ σ R),
    Real.norm_of_nonneg (inv_nonneg.mpr hPT0.le), ← div_eq_mul_inv]
  exact tailRatioSum_le_two_mul_div hp hσ hρ0 hρ1 hδ hR hPT_C

/-- For any exponent $\kappa < 1$, the normalized tail ratio sum under $P_k = p_k P_T$ satisfies
`tailRatioSum` $= o(P_T^{-\kappa})$ as $P_T \to \infty$. -/
theorem isLittleO_tailRatioSum_rpow_neg {ρ δ κ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) (hκ : κ < 1) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦ tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R)
      (fun P_T : ℝ ↦ P_T ^ (-κ)) := by
  let c : Fin K → ℝ := fun k ↦
    snrThreshold R / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))
  let C : ℝ := 1 + ∑ k : Fin K, c k
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun P_T : ℝ ↦ (2 * C) * P_T ^ (-(1 - κ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - κ)).const_mul (2 * C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
      exact div_nonneg (tailRatioSum_nonneg hρ0 hρ1 hδ _ σ R) (Real.rpow_nonneg hPT.le _)
    · filter_upwards [eventually_ge_atTop (2 * C), eventually_gt_atTop (0 : ℝ)] with P_T hPT_C hPT0
      have hle := tailRatioSum_le_two_mul_div hp hσ hρ0 hρ1 hδ hR hPT_C
      have hrpow_pos : 0 < P_T ^ (-κ) := Real.rpow_pos_of_pos hPT0 _
      calc tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R / P_T ^ (-κ)
          ≤ ((2 * C) / P_T) / P_T ^ (-κ) := div_le_div_of_nonneg_right hle hrpow_pos.le
        _ = (2 * C) * (P_T ^ (-(1 : ℝ)) / P_T ^ (-κ)) := by rw [Real.rpow_neg_one]; ring
        _ = (2 * C) * P_T ^ (-(1 - κ)) := by rw [← Real.rpow_sub hPT0]; congr 2; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT hzero
    exact absurd hzero (Real.rpow_pos_of_pos hPT _).ne'

/-- Under transmit power scaling $P_k = p_k P_T$ as $P_T \to \infty$, the normalized tail ratio
sum satisfies `tailRatioSum` $= o(P_T^{-0.5})$. -/
theorem isLittleO_tailRatioSum_rpow_neg_half {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦ tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R)
      (fun P_T : ℝ ↦ P_T ^ (-(0.5 : ℝ))) :=
  isLittleO_tailRatioSum_rpow_neg hp hσ hρ0 hρ1 hδ hR (by norm_num)

/-- As $P_T \to \infty$, the normalized tail ratio sum `tailRatioSum` converges to $0$. -/
theorem tendsto_tailRatioSum_atTop {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Tendsto (fun P_T : ℝ ↦ tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R) atTop (𝓝 0) := by
  have ho := isLittleO_tailRatioSum_rpow_neg hp hσ hρ0 hρ1 hδ hR (κ := 0) zero_lt_one
  have h1 : (fun P_T : ℝ ↦ P_T ^ (-(0 : ℝ))) = fun _ : ℝ ↦ (1 : ℝ) := by ext; simp
  rwa [h1, Asymptotics.isLittleO_one_iff] at ho

/-- High-SNR asymptotic reduction of `outageProb` to the $\mathbf{n} = \mathbf{0}$ term
(Section III-C.1, Eq. (19), `\label{eqn:out_prob_asym_ind}`):
$$\mathcal{P}_{\mathrm{out}}(K)
  - W_{\mathbf{0}} F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)
  = o\left(W_{\mathbf{0}} F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)
    P_T^{-0.5}\right).$$ -/
theorem isLittleO_outageProb_sub_zero_term {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        outageProb ρ δ (fun k ↦ p k * P_T) σ R -
          mixtureWeight ρ δ (0 : Fin K → ℕ) *
            indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
              (fun _ ↦ snrThreshold R))
      (fun P_T : ℝ ↦
        mixtureWeight ρ δ (0 : Fin K → ℕ) *
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
            (fun _ ↦ snrThreshold R) *
          P_T ^ (-(0.5 : ℝ))) := by
  have htail := isLittleO_tailRatioSum_rpow_neg_half hp hσ hρ0 hρ1 hδ hR
  have hlead := Asymptotics.isBigO_refl
    (fun P_T : ℝ ↦
      mixtureWeight ρ δ (0 : Fin K → ℕ) *
        indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R))
    atTop
  refine (hlead.mul_isLittleO htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  have hP : ∀ k, 0 < p k * P_T := fun k ↦ mul_pos (hp k) hPT
  rw [outageProb_eq_zero_term_mul_one_add_tailRatioSum hP hσ hρ0 hρ1 hδ hR]
  ring

/-- As $P_T \to \infty$, the ratio of `outageProb` to its $\mathbf{n} = \mathbf{0}$ leading term
$W_{\mathbf{0}} F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)$ converges to $1$
(Eq. (19)). -/
theorem tendsto_outageProb_div_zero_term_atTop {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Tendsto
      (fun P_T : ℝ ↦
        outageProb ρ δ (fun k ↦ p k * P_T) σ R /
          (mixtureWeight ρ δ (0 : Fin K → ℕ) *
            indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
              (fun _ ↦ snrThreshold R)))
      atTop (𝓝 1) := by
  have hlim :
      Tendsto (fun P_T : ℝ ↦ 1 + tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_tailRatioSum_atTop hp hσ hρ0 hρ1 hδ hR)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  have hP : ∀ k, 0 < p k * P_T := fun k ↦ mul_pos (hp k) hPT
  have hW0 : mixtureWeight ρ δ (0 : Fin K → ℕ) ≠ 0 := (mixtureWeight_zero_pos hρ0 hρ1 hδ).ne'
  have hF0 :
      indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
        (fun _ ↦ snrThreshold R) ≠ 0 :=
    (indepGammaJointCdf_pos hP hσ hρ0 hρ1 hδ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold_pos hR)).ne'
  rw [outageProb_eq_zero_term_mul_one_add_tailRatioSum hP hσ hρ0 hρ1 hδ hR,
    mul_div_cancel_left₀ _ (mul_ne_zero hW0 hF0)]

/-- At the zero multi-index $\mathbf{n} = \mathbf{0}$ and uniform threshold
$z_k = 2^R - 1$, the leading Gamma asymptotic coefficient equals
$$(2^R - 1)^K \prod_{k=1}^K \frac{1}{p_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}.$$ -/
theorem indepGammaAsympCoeff_zero_snrThreshold (ρ δ : ℝ) (p σ : Fin K → ℝ) (R : ℝ) :
    indepGammaAsympCoeff ρ δ p σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R) =
      ((2 : ℝ) ^ R - 1) ^ K *
        ∏ k : Fin K,
          (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
  rw [indepGammaAsympCoeff_def, snrThreshold_def]
  have hprod :
      (∏ k : Fin K,
        (((2 : ℝ) ^ R - 1) /
          (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^
            ((0 : Fin K → ℕ) k + 1) /
          ((((0 : Fin K → ℕ) k).factorial : ℝ) * (((0 : Fin K → ℕ) k : ℝ) + 1))) =
      ∏ k : Fin K,
        (((2 : ℝ) ^ R - 1) *
          (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))))) :=
    Finset.prod_congr rfl fun k _ ↦ by simp [div_eq_mul_inv]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- High-SNR leading-order power-law asymptotic expansion of `outageProb` under $P_k = p_k P_T$
as $P_T \to \infty$ (Section III-C.1, Eq. (20), `\label{eqn:asym_out_fin}`):
$$\mathcal{P}_{\mathrm{out}}(K)
  = \frac{W_{\mathbf{0}} (2^R - 1)^K}{P_T^K}
    \prod_{k=1}^K \frac{1}{p_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}
  + o\left(P_T^{-K}\right).$$ -/
theorem isLittleO_outageProb_sub_leading {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        outageProb ρ δ (fun k ↦ p k * P_T) σ R -
          (mixtureWeight ρ δ (0 : Fin K → ℕ) * ((2 : ℝ) ^ R - 1) ^ K / P_T ^ K) *
            ∏ k : Fin K,
              (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))))
      (fun P_T : ℝ ↦ P_T ^ (-(K : ℝ))) := by
  let z : Fin K → ℝ := fun _ ↦ snrThreshold R
  let C₀ : ℝ := indepGammaAsympCoeff ρ δ p σ (0 : Fin K → ℕ) z
  let W₀ : ℝ := mixtureWeight ρ δ (0 : Fin K → ℕ)
  have hz : ∀ k : Fin K, 0 ≤ z k := fun _ ↦ (snrThreshold_pos hR).le
  have h17 := isLittleO_indepGammaJointCdf_sub_asymp hp hσ hρ0 hρ1 hδ (0 : Fin K → ℕ) hz
  have hsum_zero : (∑ k : Fin K, (((0 : Fin K → ℕ) k : ℝ) + 1)) = (K : ℝ) := by simp
  rw [hsum_zero] at h17
  have hF0_tendsto :
      Tendsto
        (fun P_T : ℝ ↦
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ) z / P_T ^ (-(K : ℝ)))
        atTop (𝓝 C₀) := by
    have hadd := h17.tendsto_div_nhds_zero.add_const C₀
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    have hpow_ne : P_T ^ (-(K : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hPT _).ne'
    rw [sub_div, mul_div_cancel_left₀ _ hpow_ne, sub_add_cancel]
  have h1_add_tail :
      Tendsto (fun P_T : ℝ ↦ 1 + tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_tailRatioSum_atTop hp hσ hρ0 hρ1 hδ hR)
  have hout_tendsto :
      Tendsto
        (fun P_T : ℝ ↦
          (W₀ * (indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ) z /
            P_T ^ (-(K : ℝ)))) *
            (1 + tailRatioSum ρ δ (fun k ↦ p k * P_T) σ R))
        atTop (𝓝 (W₀ * C₀)) := by
    simpa using (hF0_tendsto.const_mul W₀).mul h1_add_tail
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub := hout_tendsto.sub_const (W₀ * C₀)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    have hP : ∀ k, 0 < p k * P_T := fun k ↦ mul_pos (hp k) hPT
    have hpow_eq : P_T ^ (-(K : ℝ)) = (P_T ^ K)⁻¹ := by
      rw [Real.rpow_neg hPT.le, Real.rpow_natCast]
    have hC₀ :
        W₀ * C₀ =
          (W₀ * ((2 : ℝ) ^ R - 1) ^ K) *
            ∏ k : Fin K,
              (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
      dsimp [C₀, z]; rw [indepGammaAsympCoeff_zero_snrThreshold, mul_assoc]
    rw [outageProb_eq_zero_term_mul_one_add_tailRatioSum hP hσ hρ0 hρ1 hδ hR, hC₀]
    dsimp [W₀, z]
    rw [sub_div]
    congr 1
    · ring
    · rw [hpow_eq, div_inv_eq_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero K hPT.ne')]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT hzero
    exact absurd hzero (Real.rpow_pos_of_pos hPT _).ne'

/-- **Eq. (19) (probability-space form)**: on any probability space carrying jointly independent
`h₀, w₁, ..., w_K ~ CN(0, 1)`, the mutual-information outage probability satisfies
`P(∀ k, I_k < R) - W₀ F_{A_0} = o(W₀ F_{A_0} P_T^{-0.5})`. -/
theorem isLittleO_measureReal_outageEvent_sub_zero_term
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        P_meas.real {ω | ∀ k : Fin K,
            roundMutualInfo
              (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} -
          mixtureWeight ρ δ (0 : Fin K → ℕ) *
            indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
              (fun _ ↦ snrThreshold R))
      (fun P_T : ℝ ↦
        mixtureWeight ρ δ (0 : Fin K → ℕ) *
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
            (fun _ ↦ snrThreshold R) *
          P_T ^ (-(0.5 : ℝ))) := by
  refine (isLittleO_outageProb_sub_zero_term hp hσ hρ0 hρ1 hδ hR).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ
    (fun k ↦ p k * P_T) σ (fun k ↦ mul_pos (hp k) hPT) hσ hh₀ hw hind R]

/-- **Eq. (19) ratio form (probability-space)**: on any probability space carrying jointly
independent `h₀, w₁, ..., w_K ~ CN(0, 1)`, `P(∀ k, I_k < R) / (W₀ F_{A_0}) → 1` as
`P_T → ∞`. -/
theorem tendsto_measureReal_outageEvent_div_zero_term_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    Tendsto
      (fun P_T : ℝ ↦
        P_meas.real {ω | ∀ k : Fin K,
            roundMutualInfo
              (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} /
          (mixtureWeight ρ δ (0 : Fin K → ℕ) *
            indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ (0 : Fin K → ℕ)
              (fun _ ↦ snrThreshold R)))
      atTop (𝓝 1) := by
  refine (tendsto_outageProb_div_zero_term_atTop hp hσ hρ0 hρ1 hδ hR).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ
    (fun k ↦ p k * P_T) σ (fun k ↦ mul_pos (hp k) hPT) hσ hh₀ hw hind R]

/-- **Eq. (20) (probability-space form)**: high-SNR leading-order power-law expansion of
`P(∀ k, I_k < R)` on any probability space carrying `h₀, w ~ i.i.d. CN(0, 1)`. -/
theorem isLittleO_measureReal_outageEvent_sub_leading
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        P_meas.real {ω | ∀ k : Fin K,
            roundMutualInfo
              (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} -
          (mixtureWeight ρ δ (0 : Fin K → ℕ) * ((2 : ℝ) ^ R - 1) ^ K / P_T ^ K) *
            ∏ k : Fin K,
              (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))))
      (fun P_T : ℝ ↦ P_T ^ (-(K : ℝ))) := by
  refine (isLittleO_outageProb_sub_leading hp hσ hρ0 hρ1 hδ hR).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ
    (fun k ↦ p k * P_T) σ (fun k ↦ mul_pos (hp k) hPT) hσ hh₀ hw hind R]

/-! ### 3. Decoupled Physical Asymptotic Outage Probability (Section III-C.1, Eq. (21)) -/

/-- The decoupled high-SNR asymptotic outage probability
(Section III-C.1, Eq. (21), `\label{eqn:out_prob_fina_phys}`):
$$\mathcal{P}_{\mathrm{out}}^{\mathrm{asymp}}(K)
  = (2^R - 1)^K \left(\prod_{k=1}^K \frac{1}{P_k \sigma_k^2}\right)
    \frac{1}{\ell(\rho, K)}.$$ -/
def asympOutageProb (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) : ℝ :=
  ((2 : ℝ) ^ R - 1) ^ K * (∏ k : Fin K, (1 / (P k * (σ k) ^ 2))) * (1 / timeCorrFactor ρ δ K)

/-- Definitional expansion of `asympOutageProb`. -/
theorem asympOutageProb_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) :
    asympOutageProb ρ δ P σ R =
      ((2 : ℝ) ^ R - 1) ^ K * (∏ k : Fin K, (1 / (P k * (σ k) ^ 2))) *
        (1 / timeCorrFactor ρ δ K) := by
  rfl

/-- For nonnegative transmit powers $P_k \ge 0$, $\rho \in [0, 1)$, $\delta > 0$, and $R \ge 0$,
`asympOutageProb ρ δ P σ R` is nonnegative. -/
theorem asympOutageProb_nonneg {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hP : ∀ k, 0 ≤ P k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 ≤ R) :
    0 ≤ asympOutageProb ρ δ P σ R := by
  rw [asympOutageProb_def]
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := by rw [← snrThreshold_def]; exact snrThreshold_nonneg hR
  have hprod : 0 ≤ ∏ k : Fin K, (1 / (P k * (σ k) ^ 2)) :=
    Finset.prod_nonneg fun k _ ↦ div_nonneg zero_le_one (mul_nonneg (hP k) (sq_nonneg _))
  have hcorr : 0 < timeCorrFactor ρ δ K := timeCorrFactor_pos hρ0 hρ1 hδ K
  positivity

/-- For positive powers $P_k > 0$, nonzero $\sigma_k$, $\rho \in [0, 1)$, $\delta > 0$, and
$R > 0$, `asympOutageProb ρ δ P σ R` is strictly positive. -/
theorem asympOutageProb_pos {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    0 < asympOutageProb ρ δ P σ R := by
  rw [asympOutageProb_def]
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by rw [← snrThreshold_def]; exact snrThreshold_pos hR
  have hprod : 0 < ∏ k : Fin K, (1 / (P k * (σ k) ^ 2)) :=
    Finset.prod_pos fun k _ ↦ div_pos one_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k)))
  have hcorr : 0 < timeCorrFactor ρ δ K := timeCorrFactor_pos hρ0 hρ1 hδ K
  positivity

/-- Exact algebraic factorization linking the zero-index mixture weight $W_{\mathbf{0}}$ and the
innovation variance product to the reciprocal of the time correlation factor $\ell(\rho, K)$:
$$W_{\mathbf{0}} \prod_{k=1}^K \frac{1}{1 - \rho^{2(k+\delta-1)}} = \frac{1}{\ell(\rho, K)}.$$ -/
theorem mixtureWeight_zero_div_prod_eq_inv_timeCorrFactor (ρ δ : ℝ) :
    mixtureWeight ρ δ (0 : Fin K → ℕ) *
      (∏ k : Fin K, (1 / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) =
      1 / timeCorrFactor ρ δ K := by
  rw [mixtureWeight_zero, timeCorrFactor_def, ← corrRatioSum_def]
  simp only [one_div]
  rw [Finset.prod_inv_distrib, ← mul_inv]

/-- Under transmit power scaling $P_k = p_k P_T$, `asympOutageProb` coincides with the leading
term of Eq. (20). -/
theorem asympOutageProb_mul_scale_eq_leading (ρ δ : ℝ) (p σ : Fin K → ℝ) (P_T R : ℝ) :
    asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R =
      (mixtureWeight ρ δ (0 : Fin K → ℕ) * ((2 : ℝ) ^ R - 1) ^ K / P_T ^ K) *
        ∏ k : Fin K,
          (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
  rw [asympOutageProb_def, ← mixtureWeight_zero_div_prod_eq_inv_timeCorrFactor]
  have hprod_P :
      (∏ k : Fin K, (1 / (p k * P_T * (σ k) ^ 2))) =
        (1 / P_T ^ K) * ∏ k : Fin K, (1 / (p k * (σ k) ^ 2)) := by
    have hsplit : ∀ k : Fin K,
        (1 : ℝ) / (p k * P_T * (σ k) ^ 2) = (1 / P_T) * (1 / (p k * (σ k) ^ 2)) := by
      intro k; simp only [one_div, ← mul_inv]; congr 1; ring
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div,
      inv_pow, ← one_div]
  have hprod_comb :
      (∏ k : Fin K, (1 / (p k * (σ k) ^ 2))) *
        (∏ k : Fin K, (1 / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) =
        ∏ k : Fin K,
          (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by simp only [one_div, ← mul_inv]
  rw [hprod_P]
  calc ((2 : ℝ) ^ R - 1) ^ K *
        ((1 / P_T ^ K) * ∏ k : Fin K, (1 / (p k * (σ k) ^ 2))) *
        (mixtureWeight ρ δ (0 : Fin K → ℕ) *
          ∏ k : Fin K, (1 / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))))
      = (mixtureWeight ρ δ (0 : Fin K → ℕ) * ((2 : ℝ) ^ R - 1) ^ K / P_T ^ K) *
          ((∏ k : Fin K, (1 / (p k * (σ k) ^ 2))) *
            ∏ k : Fin K, (1 / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by ring
    _ = (mixtureWeight ρ δ (0 : Fin K → ℕ) * ((2 : ℝ) ^ R - 1) ^ K / P_T ^ K) *
          ∏ k : Fin K,
            (1 / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
        rw [hprod_comb]

/-- Homogeneity of `asympOutageProb` under transmit power scaling $P_k = p_k P_T$ for $P_T > 0$:
`asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R = asympOutageProb ρ δ p σ R * P_T ^ (-K)`. -/
theorem asympOutageProb_mul_scale_eq_const_mul_rpow
    (ρ δ : ℝ) (p σ : Fin K → ℝ) {P_T : ℝ} (hPT : 0 < P_T) (R : ℝ) :
    asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R =
      asympOutageProb ρ δ p σ R * P_T ^ (-(K : ℝ)) := by
  have h1 := asympOutageProb_mul_scale_eq_leading ρ δ p σ P_T R
  have h2 := asympOutageProb_mul_scale_eq_leading ρ δ p σ 1 R
  simp only [mul_one, one_pow, div_one] at h2
  rw [h1, h2, Real.rpow_neg hPT.le, Real.rpow_natCast]
  ring

/-- High-SNR asymptotic expansion of `outageProb` in terms of `asympOutageProb`
(Section III-C.1, Eq. (21), `\label{eqn:out_prob_fina_phys}`):
$\mathcal{P}_{\mathrm{out}}(K) - \mathcal{P}_{\mathrm{out}}^{\mathrm{asymp}}(K) = o(P_T^{-K})$. -/
theorem isLittleO_outageProb_sub_asympOutageProb {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        outageProb ρ δ (fun k ↦ p k * P_T) σ R -
          asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R)
      (fun P_T : ℝ ↦ P_T ^ (-(K : ℝ))) := by
  simp_rw [asympOutageProb_mul_scale_eq_leading]
  exact isLittleO_outageProb_sub_leading hp hσ hρ0 hρ1 hδ hR

/-- As $P_T \to \infty$, the ratio of `outageProb` to `asympOutageProb` converges to $1$
(Eq. (21)). -/
theorem tendsto_outageProb_div_asympOutageProb_atTop {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    Tendsto
      (fun P_T : ℝ ↦
        outageProb ρ δ (fun k ↦ p k * P_T) σ R /
          asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R)
      atTop (𝓝 1) := by
  let c : ℝ := asympOutageProb ρ δ p σ R
  have hc_pos : 0 < c := asympOutageProb_pos hp hσ hρ0 hρ1 hδ hR
  have ho :=
    (isLittleO_outageProb_sub_asympOutageProb hp hσ hρ0 hρ1 hδ hR).tendsto_div_nhds_zero
  have hdiv := (ho.div_const c).add_const 1
  rw [zero_div, zero_add] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  have hrpow_ne : P_T ^ (-(K : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hPT _).ne'
  rw [asympOutageProb_mul_scale_eq_const_mul_rpow ρ δ p σ hPT R]
  dsimp [c]
  rw [div_div, sub_div, mul_comm c (P_T ^ (-(K : ℝ))),
    div_self (mul_ne_zero hrpow_ne hc_pos.ne'), sub_add_cancel]

/-- **Eq. (21) (probability-space form)**: on any probability space carrying jointly independent
`h₀, w₁, ..., w_K ~ CN(0, 1)`, `P(∀ k, I_k < R) - asympOutageProb = o(P_T^{-K})`. -/
theorem isLittleO_measureReal_outageEvent_sub_asympOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        P_meas.real {ω | ∀ k : Fin K,
            roundMutualInfo
              (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} -
          asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R)
      (fun P_T : ℝ ↦ P_T ^ (-(K : ℝ))) := by
  refine (isLittleO_outageProb_sub_asympOutageProb hp hσ hρ0 hρ1 hδ hR).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ
    (fun k ↦ p k * P_T) σ (fun k ↦ mul_pos (hp k) hPT) hσ hh₀ hw hind R]

/-- **Eq. (21) ratio form (probability-space)**: on any probability space carrying jointly
independent `h₀, w₁, ..., w_K ~ CN(0, 1)`, `P(∀ k, I_k < R) / asympOutageProb → 1` as
`P_T → ∞`. -/
theorem tendsto_measureReal_outageEvent_div_asympOutageProb_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {p σ : Fin K → ℝ} {R : ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    Tendsto
      (fun P_T : ℝ ↦
        P_meas.real {ω | ∀ k : Fin K,
            roundMutualInfo
              (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} /
          asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R)
      atTop (𝓝 1) := by
  refine (tendsto_outageProb_div_asympOutageProb_atTop hp hσ hρ0 hρ1 hδ hR).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ
    (fun k ↦ p k * P_T) σ (fun k ↦ mul_pos (hp k) hPT) hσ hh₀ hw hind R]

/-! ### 4. Impact of Time Correlation on Asymptotic Outage Probability (Section III-C.3) -/

/-- Under uncorrelated Rayleigh fading ($\rho = 0$) with $\delta > 0$, $\ell(0, K) = 1$ and the
asymptotic outage probability simplifies to $(2^R - 1)^K \prod_{k=1}^K (P_k \sigma_k^2)^{-1}$. -/
theorem asympOutageProb_zero_eq {δ : ℝ} (hδ : 0 < δ) (P σ : Fin K → ℝ) (R : ℝ) :
    asympOutageProb 0 δ P σ R =
      ((2 : ℝ) ^ R - 1) ^ K * ∏ k : Fin K, (1 / (P k * (σ k) ^ 2)) := by
  rw [asympOutageProb_def, timeCorrFactor_zero_left hδ K, div_one, mul_one]

/-- For a single transmission ($K = 1$) with $\rho \in [0, 1)$ and $\delta > 0$, the asymptotic
outage probability is independent of $\rho$:
$\mathrm{asympOutageProb}(\rho, \delta, P, \sigma, R) = (2^R - 1) / (P_0 \sigma_0^2)$. -/
theorem asympOutageProb_one_round_eq {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin 1 → ℝ) (R : ℝ) :
    asympOutageProb ρ δ P σ R = ((2 : ℝ) ^ R - 1) * (1 / (P 0 * (σ 0) ^ 2)) := by
  rw [asympOutageProb_def, timeCorrFactor_one_right hρ0 hρ1 hδ, pow_one, Fin.prod_univ_one,
    div_one, mul_one]

/-- For nonnegative transmit powers $P_k \ge 0$, $\delta > 0$, and $R \ge 0$, the high-SNR
asymptotic outage probability $\rho \mapsto \mathrm{asympOutageProb}(\rho, \delta, P, \sigma, R)$
is monotone increasing on $\rho \in [0, 1)$ (Section III-C.3, Lemma 3). -/
theorem monotoneOn_asympOutageProb {δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hP : ∀ k, 0 ≤ P k) (hδ : 0 < δ) (hR : 0 ≤ R) :
    MonotoneOn (fun ρ ↦ asympOutageProb ρ δ P σ R) (Set.Ico 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h₁₂
  dsimp only
  rw [asympOutageProb_def, asympOutageProb_def]
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := by rw [← snrThreshold_def]; exact snrThreshold_nonneg hR
  have hprod : 0 ≤ ∏ k : Fin K, (1 / (P k * (σ k) ^ 2)) :=
    Finset.prod_nonneg fun k _ ↦ div_nonneg zero_le_one (mul_nonneg (hP k) (sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg h2R K) hprod)
  exact one_div_le_one_div_of_le (timeCorrFactor_pos hρ₂.1 hρ₂.2 hδ K)
    (antitoneOn_timeCorrFactor hδ K hρ₁ hρ₂ h₁₂)

/-- For $K \ge 2$ transmissions, positive powers $P_k > 0$, nonzero $\sigma_k$, $\delta > 0$, and
$R > 0$, increasing $\rho$ by $\Delta\rho > 0$ ($\rho + \Delta\rho < 1$) strictly increases the
high-SNR asymptotic outage probability. -/
theorem asympOutageProb_add_gt {ρ Δρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hK : 2 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hΔ : 0 < Δρ) (hρ1 : ρ + Δρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    asympOutageProb ρ δ P σ R < asympOutageProb (ρ + Δρ) δ P σ R := by
  rw [asympOutageProb_def, asympOutageProb_def]
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by rw [← snrThreshold_def]; exact snrThreshold_pos hR
  have hprod : 0 < ∏ k : Fin K, (1 / (P k * (σ k) ^ 2)) :=
    Finset.prod_pos fun k _ ↦ div_pos one_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k)))
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (pow_pos h2R K) hprod)
  exact one_div_lt_one_div_of_lt (timeCorrFactor_pos (by linarith) hρ1 hδ K)
    (timeCorrFactor_add_lt hK hρ0 hΔ hρ1 hδ)

/-- For $K \ge 2$ transmissions, positive powers $P_k > 0$, nonzero $\sigma_k$, $\delta > 0$, and
$R > 0$, the high-SNR asymptotic outage probability
$\rho \mapsto \mathrm{asympOutageProb}(\rho, \delta, P, \sigma, R)$ is strictly increasing on
$\rho \in [0, 1)$. -/
theorem strictMonoOn_asympOutageProb {δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hK : 2 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hδ : 0 < δ) (hR : 0 < R) :
    StrictMonoOn (fun ρ ↦ asympOutageProb ρ δ P σ R) (Set.Ico 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have h := asympOutageProb_add_gt (ρ := ρ₁) (Δρ := ρ₂ - ρ₁)
    hK hP hσ hρ₁.1 (sub_pos.mpr hlt) (by linarith [hρ₂.2]) hδ hR
  simpa using h

/-- Time correlation ($\rho \in [0, 1)$) never improves the high-SNR asymptotic outage probability
relative to uncorrelated fading ($\rho = 0$). -/
theorem asympOutageProb_zero_le {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hP : ∀ k, 0 ≤ P k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 ≤ R) :
    asympOutageProb 0 δ P σ R ≤ asympOutageProb ρ δ P σ R :=
  monotoneOn_asympOutageProb hP hδ hR ⟨le_rfl, zero_lt_one⟩ ⟨hρ0, hρ1⟩ hρ0

/-- For $K \ge 2$ transmissions and strictly positive time correlation $\rho \in (0, 1)$, time
correlation strictly increases the high-SNR asymptotic outage probability relative to uncorrelated
fading ($\rho = 0$). -/
theorem asympOutageProb_zero_lt {ρ δ : ℝ} {P σ : Fin K → ℝ} {R : ℝ}
    (hK : 2 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hR : 0 < R) :
    asympOutageProb 0 δ P σ R < asympOutageProb ρ δ P σ R :=
  strictMonoOn_asympOutageProb hK hP hσ hδ hR ⟨le_rfl, zero_lt_one⟩ ⟨hρ0.le, hρ1⟩ hρ0

end Papers.arxiv_2209_12784

end
