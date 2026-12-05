module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_14768.CCOutage
public import Papers.arxiv_2209_14768.PowerAllocation
public import Papers.arxiv_2209_14768.TypeIOutage

/-!
# HARQ-IR Outage Probability Lower Bound, Asymptotics, and Unified Bridges

This module formalizes Section 2.3 (Eq. (13)–(16), Theorem 3), the Section 2–3 bridges to the
unified asymptotic outage representation (Eq. (18)–(19)), and a non-degenerate numerical
benchmark witness from Section 4 of `arXiv:2209.14768v1` (`power_allocation.tex`):

1. **HARQ-IR exact outage probability and Jensen lower bound (Eq. (13), Eq. (14))**: Defines
   `irMutualInfoSum`, `NakagamiChannel.irOutage` ($p_{out,l}^{IR}$), and
   `NakagamiChannel.irOutageLower` ($p_{out,l}^{IR,lower}$), proves
   $p_{out,l}^{IR,lower} \le p_{out,l}^{IR}$ via concavity of $\log$, and identifies
   $p_{out,l}^{IR,lower} = F_{Y_l}(l(2^{R/l} - 1))$.
2. **Closed-form and high-SNR asymptotic expressions for $p_{out,l}^{IR,lower}$ (Theorem 3,
   Eq. (15), Eq. (16))**: Proves the exact partial-fraction / residue expansion for positive integer
   fading orders $m \in \mathbb{N}_+$ and the high-SNR asymptotic formula for all real fading
   orders $m > 0$.
3. **Section 2–3 unification and Section 4 benchmark witness**: Connects `typeIOutageAsym`,
   `ccOutageAsym`, and `irOutageLowerAsym` to `asymOutage`, and instantiates the optimal power
   allocation theorems on the Section 4 system parameters ($L = 2, m = 2, \rho = 0.5, \Omega = 1,
   \delta = 1, R = 2, \varepsilon = 10^{-6}$).

## Main declarations

- `Papers.«arxiv-2209.14768».irMutualInfoSum`: accumulated mutual information
  $\sum_{\iota=1}^l \log_2(1 + P_\iota z_\iota^2)$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.irOutage`: exact HARQ-IR outage probability
  $p_{out,l}^{IR}$ (Eq. (13)).
- `Papers.«arxiv-2209.14768».NakagamiChannel.irOutageLower`: Jensen lower bound
  $p_{out,l}^{IR,lower}$ (Eq. (14)).
- `Papers.«arxiv-2209.14768».NakagamiChannel.irOutageLower_le_irOutage`: inequality
  $p_{out,l}^{IR,lower} \le p_{out,l}^{IR}$ via concavity of $\log_2(1 + u)$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.irOutageLower_eq_residue_sum`: exact residue
  expansion (Eq. (15) in Theorem 3).
- `Papers.«arxiv-2209.14768».NakagamiChannel.irOutageLowerAsym`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.isLittleO_irOutageLower_sub_irOutageLowerAsym`,
  `Papers.«arxiv-2209.14768».NakagamiChannel.tendsto_irOutageLower_div_irOutageLowerAsym`:
  high-SNR asymptotic formula (Eq. (16) in Theorem 3).
- `Papers.«arxiv-2209.14768».asymOutage_typeI_eq`,
  `Papers.«arxiv-2209.14768».asymOutage_cc_eq`,
  `Papers.«arxiv-2209.14768».asymOutage_ir_eq`: Section 2–3 unified asymptotic bridges.
- `Papers.«arxiv-2209.14768».benchmarkChannel`,
  `Papers.«arxiv-2209.14768».benchmark_joint_hypotheses`: non-degenerate Section 4 witness.

## Source correspondence

- Eq. (13): `irMutualInfoSum`, `NakagamiChannel.irOutage`.
- Eq. (14): `NakagamiChannel.irOutageLower`, `irOutageLower_le_irOutage`,
  `irOutageLower_eq_cdf_ccLaw`.
- Theorem 3 (Eq. (15), Eq. (16)): `irOutageLower_eq_residue_sum`, `irOutageLowerAsym`,
  `isLittleO_irOutageLower_sub_irOutageLowerAsym`, `tendsto_irOutageLower_div_irOutageLowerAsym`
  (see `README.md#formalization-notes` and `Errata.lean` for the $m \in \mathbb{N}_+$
  requirement in Eq. (15)).
- Section 3 (Eq. (18), Eq. (19)): `asymOutage_typeI_eq`, `asymOutage_cc_eq`, `asymOutage_ir_eq`.
- Section 4: `benchmarkChannel`, `benchmark_joint_hypotheses`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2209_14768

/-! ### Accumulated mutual information and Jensen inequality -/

/-- Accumulated mutual information $\sum_{\iota=1}^l \log_2(1 + P_\iota z_\iota^2)$ across $l$
HARQ-IR rounds (Eq. (13)). -/
def irMutualInfoSum (l : ℕ) (P z : Fin l → ℝ) : ℝ :=
  ∑ ι : Fin l, mutualInfo (P ι) (z ι)

/-- Definitional equality for `irMutualInfoSum`. -/
lemma irMutualInfoSum_def (l : ℕ) (P z : Fin l → ℝ) :
    irMutualInfoSum l P z = ∑ ι : Fin l, mutualInfo (P ι) (z ι) := rfl

private lemma mean_log_one_add_le {l : ℕ} (hl : 0 < l) {a : Fin l → ℝ} (ha : ∀ ι, 0 ≤ a ι) :
    (∑ ι : Fin l, Real.log (1 + a ι)) / l ≤ Real.log (1 + (∑ ι : Fin l, a ι) / l) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let m : ℝ := 1 + (∑ ι : Fin l, a ι) / l
  have hm_pos : 0 < m := by
    have hsum_nn : 0 ≤ ∑ ι : Fin l, a ι := Finset.sum_nonneg fun ι _ ↦ ha ι
    dsimp only [m]
    positivity
  have hterm : ∀ ι : Fin l, Real.log (1 + a ι) - Real.log m ≤ (1 + a ι) / m - 1 := by
    intro ι
    have hx_pos : 0 < 1 + a ι := by linarith [ha ι]
    rw [← Real.log_div hx_pos.ne' hm_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx_pos hm_pos)
  have hsum_le : (∑ ι : Fin l, (Real.log (1 + a ι) - Real.log m)) ≤
      ∑ ι : Fin l, ((1 + a ι) / m - 1) :=
    Finset.sum_le_sum fun ι _ ↦ hterm ι
  have hsum_rhs : (∑ ι : Fin l, ((1 + a ι) / m - 1)) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hm_eq : (l : ℝ) + ∑ ι : Fin l, a ι = (l : ℝ) * m := by
      dsimp only [m]
      field_simp [hl_pos.ne']
    rw [hm_eq, mul_div_cancel_right₀ _ hm_pos.ne', sub_self]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le hsum_rhs
  rw [hsum_rhs, sub_nonpos] at hsum_le
  exact (div_le_iff₀' hl_pos).mpr hsum_le

private lemma irMutualInfoSum_div_le {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι)
    (z : Fin l → ℝ) :
    irMutualInfoSum l P z / l ≤ Real.log (1 + ccSum l P z / l) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmean : irMutualInfoSum l P z / l =
      ((∑ ι : Fin l, Real.log (1 + P ι * z ι ^ 2)) / l) / Real.log 2 := by
    simp only [irMutualInfoSum_def, mutualInfo_def, ← Finset.sum_div]
    rw [div_right_comm]
  rw [hmean]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  simpa only [ccSum_def] using
    mean_log_one_add_le hl (fun ι ↦ mul_nonneg (hP ι) (sq_nonneg (z ι)))

private lemma irLower_lt_iff {l : ℕ} (hl : 0 < l) (R : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y / l) / Real.log 2 < R / l ↔ y < l * (2 ^ (R / l) - 1) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1y : 0 < 1 + y / l := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (R / l) := Real.rpow_pos_of_pos zero_lt_two _
  rw [div_lt_iff₀ hlog2, ← Real.log_rpow zero_lt_two (R / l),
    Real.log_lt_log_iff h1y h2_pos]
  constructor
  · intro h
    have hdiv : y / l < (2 : ℝ) ^ (R / l) - 1 := by linarith
    exact (div_lt_iff₀' hl_pos).mp hdiv
  · intro hlt
    have hdiv : y / l < (2 : ℝ) ^ (R / l) - 1 := (div_lt_iff₀' hl_pos).mpr hlt
    linarith

private lemma measurable_ccSum_ir (l : ℕ) (P : Fin l → ℝ) :
    Measurable (fun z : Fin l → ℝ ↦ ccSum l P z) := by
  simp only [ccSum_def]
  fun_prop

private lemma finset_prod_rpow_eq {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) (s : ℝ) :
    (∏ i : Fin k, f i) ^ s = ∏ i : Fin k, f i ^ s := by
  induction k with
  | zero => simp
  | succ j ihj =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ),
      ihj (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

namespace NakagamiChannel

/-! ### HARQ-IR outage probability, Jensen lower bound, and Theorem 3 -/

section IROutage

variable (ch : NakagamiChannel)

/-- Exact HARQ-IR outage probability $p_{out,l}^{IR} = \Pr(\sum_{\iota=1}^l I_\iota < R)$
after $l$ transmission rounds (Eq. (13)). -/
def irOutage (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  (ch.jointMeasure l).real {z : Fin l → ℝ | irMutualInfoSum l P z < R}

/-- Definitional equality for `NakagamiChannel.irOutage`. -/
lemma irOutage_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.irOutage l P R = (ch.jointMeasure l).real {z : Fin l → ℝ | irMutualInfoSum l P z < R} :=
  rfl

/-- Jensen lower bound $p_{out,l}^{IR,lower} = \Pr(\log_2(1 + Y_l / l) < R / l)$ on the HARQ-IR
outage probability (Eq. (14)). -/
def irOutageLower (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  (ch.jointMeasure l).real
    {z : Fin l → ℝ | Real.log (1 + ccSum l P z / l) / Real.log 2 < R / l}

/-- Definitional equality for `NakagamiChannel.irOutageLower`. -/
lemma irOutageLower_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.irOutageLower l P R =
      (ch.jointMeasure l).real
        {z : Fin l → ℝ | Real.log (1 + ccSum l P z / l) / Real.log 2 < R / l} := rfl

/-- Jensen's inequality lower bound $p_{out,l}^{IR,lower} \le p_{out,l}^{IR}$
(Eq. (14)). -/
theorem irOutageLower_le_irOutage {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 ≤ P ι)
    (R : ℝ) :
    ch.irOutageLower l P R ≤ ch.irOutage l P R := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [irOutageLower_def, irOutage_def]
  refine measureReal_mono (fun z hz ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hle := irMutualInfoSum_div_le hl hP z
  have hdiv : irMutualInfoSum l P z / l < R / l := lt_of_le_of_lt hle hz
  exact (div_lt_div_iff_of_pos_right hl_pos).mp hdiv

/-- Identification of `irOutageLower l P R` with the combined-SNR CDF
$F_{Y_l}(l(2^{R/l} - 1))$ (Eq. (14)). -/
theorem irOutageLower_eq_cdf_ccLaw {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    (R : ℝ) :
    ch.irOutageLower l P R = ProbabilityTheory.cdf (ch.ccLaw l P) (l * (2 ^ (R / l) - 1)) := by
  have _ : NullSingletonClass (ch.ccLaw l P) := ch.nullSingletonClass_ccLaw hl hP
  have hset_eq :
      {z : Fin l → ℝ | Real.log (1 + ccSum l P z / l) / Real.log 2 < R / l} =
      (ccSum l P) ⁻¹' Set.Iio (l * (2 ^ (R / l) - 1)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    have hsum_nn : 0 ≤ ccSum l P z := by
      rw [ccSum_def]
      exact Finset.sum_nonneg fun ι _ ↦ mul_nonneg (hP ι).le (sq_nonneg _)
    exact irLower_lt_iff hl R hsum_nn
  rw [irOutageLower_def, hset_eq, measureReal_def,
    ← Measure.map_apply (measurable_ccSum_ir l P) measurableSet_Iio, ← ccLaw_def,
    measure_congr (Iio_ae_eq_Iic (μ := ch.ccLaw l P)), ← measureReal_def, cdf_eq_real]

/-- Exact closed-form residue series for $p_{out,l}^{IR,lower}$ when the fading order
$m \in \mathbb{N}_+$ is a positive integer (Theorem 3, Eq. (15)). -/
theorem irOutageLower_eq_residue_sum {l : ℕ} (hl : 0 < l) {P : Fin l → ℝ} (hP : ∀ ι, 0 < P ι)
    {m : ℕ} (hm : ch.m = m) {R : ℝ} (hR : 0 < R) :
    ch.irOutageLower l P R =
      1 + (ch.m ^ (ch.m * l) * ch.corrFactor l / ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) *
        ∑ lam ∈ ch.ccDistinctPoles l P,
          ∑ varsigma ∈ Finset.Icc 1 (m * ch.ccPoleMult l P lam),
            (ch.ccPoleAuxPhi l P lam varsigma (-lam) /
              (((m * ch.ccPoleMult l P lam - varsigma).factorial : ℝ) *
                ((varsigma - 1).factorial : ℝ))) *
              (l * (2 ^ (R / l) - 1)) ^ (m * ch.ccPoleMult l P lam - varsigma) *
              Real.exp (-lam * (l * (2 ^ (R / l) - 1))) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (R / l) := Real.one_lt_rpow one_lt_two (div_pos hR hl_pos)
  have hy_nonneg : 0 ≤ (l : ℝ) * ((2 : ℝ) ^ (R / l) - 1) :=
    mul_nonneg hl_pos.le (sub_nonneg.mpr h2_gt1.le)
  rw [ch.irOutageLower_eq_cdf_ccLaw hl hP R,
    ch.cdf_ccLaw_eq_residue_sum hl hP hm hy_nonneg]

/-- High-SNR asymptotic expression for the HARQ-IR outage probability lower bound
(Theorem 3, Eq. (16)):
$$p_{out,l,\mathrm{asym}}^{IR,lower} =
\frac{(lm)^{ml} \ell(l,\rho)(2^{R/l}-1)^{ml}}
{\Gamma(ml+1)\prod_{\iota=1}^l \Omega_\iota^m P_\iota^m}.$$ -/
def irOutageLowerAsym (l : ℕ) (P : Fin l → ℝ) (R : ℝ) : ℝ :=
  ((l * ch.m) ^ (ch.m * l) * ch.corrFactor l * (2 ^ (R / l) - 1) ^ (ch.m * l)) /
    (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m)

/-- Definitional equality for `NakagamiChannel.irOutageLowerAsym`. -/
lemma irOutageLowerAsym_def (l : ℕ) (P : Fin l → ℝ) (R : ℝ) :
    ch.irOutageLowerAsym l P R =
      ((l * ch.m) ^ (ch.m * l) * ch.corrFactor l * (2 ^ (R / l) - 1) ^ (ch.m * l)) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := rfl

private lemma irOutageLowerAsym_eq_ccLawLead {l : ℕ} (hl : 0 < l) (P : Fin l → ℝ)
    {R : ℝ} (hR : 0 < R) :
    ch.irOutageLowerAsym l P R =
      (ch.m ^ (ch.m * l) * ch.corrFactor l * (l * (2 ^ (R / l) - 1)) ^ (ch.m * l)) /
        (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m * P ι ^ ch.m) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have h2R : 0 ≤ (2 : ℝ) ^ (R / l) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow one_le_two (div_pos hR hl_pos).le)
  rw [irOutageLowerAsym_def, Real.mul_rpow hl_pos.le ch.m_pos.le,
    Real.mul_rpow hl_pos.le h2R]
  ring

/-- High-SNR little-$o$ error estimate between `irOutageLower` and `irOutageLowerAsym`
(Eq. (16) in Theorem 3), valid for all real fading orders $m > 0$. -/
theorem isLittleO_irOutageLower_sub_irOutageLowerAsym {l : ℕ} (hl : 0 < l)
    {R : ℝ} (hR : 0 < R) :
    (fun P : Fin l → ℝ ↦ ch.irOutageLower l P R - ch.irOutageLowerAsym l P R)
      =o[Filter.pi fun _ ↦ Filter.atTop] fun P ↦ ∏ ι : Fin l, P ι ^ (-ch.m) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hy_nonneg : 0 ≤ (l : ℝ) * ((2 : ℝ) ^ (R / l) - 1) :=
    mul_nonneg hl_pos.le
      (sub_nonneg.mpr (Real.one_le_rpow one_le_two (div_pos hR hl_pos).le))
  have hbase := ch.isLittleO_cdf_ccLaw_sub l hy_nonneg
  refine hbase.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hP_pos] with P hP
  rw [ch.irOutageLower_eq_cdf_ccLaw hl hP R, ch.irOutageLowerAsym_eq_ccLawLead hl P hR]

/-- High-SNR ratio convergence of `irOutageLower` to `irOutageLowerAsym`
(Eq. (16) in Theorem 3), valid for all real fading orders $m > 0$. -/
theorem tendsto_irOutageLower_div_irOutageLowerAsym {l : ℕ} (hl : 0 < l)
    {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun P : Fin l → ℝ ↦ ch.irOutageLower l P R / ch.irOutageLowerAsym l P R)
      (Filter.pi fun _ ↦ Filter.atTop) (nhds 1) := by
  let F : Filter (Fin l → ℝ) := Filter.pi fun _ ↦ Filter.atTop
  have hP_pos : ∀ᶠ P in F, ∀ ι : Fin l, 0 < P ι :=
    Filter.eventually_all.mpr fun ι ↦
      (Filter.tendsto_eval_pi (fun _ : Fin l ↦ Filter.atTop) ι).eventually_gt_atTop 0
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have h2R_pos : 0 < (2 : ℝ) ^ (R / l) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hl_pos))
  have hml1_pos : 0 < ch.m * l + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg ch.m_pos.le (Nat.cast_nonneg l)) zero_lt_one
  have hasym_pos : ∀ P : Fin l → ℝ, (∀ ι : Fin l, 0 < P ι) →
      0 < ch.irOutageLowerAsym l P R := by
    intro P hP
    rw [irOutageLowerAsym_def]
    exact div_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hl_pos ch.m_pos) _) (ch.corrFactor_pos l))
        (Real.rpow_pos_of_pos h2R_pos _))
      (mul_pos (Real.Gamma_pos_of_pos hml1_pos)
        (Finset.prod_pos fun ι _ ↦
          mul_pos (Real.rpow_pos_of_pos (ch.omega_pos ι) _) (Real.rpow_pos_of_pos (hP ι) _)))
  have hsub : Filter.Tendsto
      (fun P : Fin l → ℝ ↦
        (ch.irOutageLower l P R - ch.irOutageLowerAsym l P R) / ch.irOutageLowerAsym l P R)
      F (nhds 0) := by
    let C : ℝ := ((l * ch.m) ^ (ch.m * l) * ch.corrFactor l * (2 ^ (R / l) - 1) ^ (ch.m * l)) /
      (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m)
    have hC_pos : 0 < C :=
      div_pos
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hl_pos ch.m_pos) _)
          (ch.corrFactor_pos l)) (Real.rpow_pos_of_pos h2R_pos _))
        (mul_pos (Real.Gamma_pos_of_pos hml1_pos)
          (Finset.prod_pos fun ι _ ↦ Real.rpow_pos_of_pos (ch.omega_pos ι) _))
    have hlo := (ch.isLittleO_irOutageLower_sub_irOutageLowerAsym hl hR).tendsto_div_nhds_zero
    have hscale : Filter.Tendsto
        (fun P : Fin l → ℝ ↦
          C⁻¹ * ((ch.irOutageLower l P R - ch.irOutageLowerAsym l P R) /
            ∏ ι : Fin l, P ι ^ (-ch.m)))
        F (nhds 0) := by
      simpa only [mul_zero] using hlo.const_mul C⁻¹
    refine hscale.congr' ?_
    filter_upwards [hP_pos] with P hP
    have hprod_eq : (∏ ι : Fin l, P ι ^ (-ch.m)) = (∏ ι : Fin l, P ι ^ ch.m)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun ι _ ↦ ?_
      rw [Real.rpow_neg (hP ι).le]
    have hasym_eq : ch.irOutageLowerAsym l P R = C * (∏ ι : Fin l, P ι ^ (-ch.m)) := by
      rw [irOutageLowerAsym_def, hprod_eq]
      simp only [C, Finset.prod_mul_distrib]
      have hOm : (∏ ι : Fin l, ch.omega ι ^ ch.m) ≠ 0 :=
        (Finset.prod_pos fun (ι : Fin l) _ ↦ Real.rpow_pos_of_pos (ch.omega_pos ι) ch.m).ne'
      have hPm : (∏ ι : Fin l, P ι ^ ch.m) ≠ 0 :=
        (Finset.prod_pos fun (ι : Fin l) _ ↦ Real.rpow_pos_of_pos (hP ι) ch.m).ne'
      field_simp [hOm, hPm]
    rw [hasym_eq, div_mul_eq_div_div, inv_mul_eq_div, div_right_comm]
  have hadd1 := hsub.const_add 1
  simp only [add_zero] at hadd1
  refine hadd1.congr' ?_
  filter_upwards [hP_pos] with P hP
  have hasym_ne : ch.irOutageLowerAsym l P R ≠ 0 := (hasym_pos P hP).ne'
  field_simp [hasym_ne]
  ring

end IROutage

end NakagamiChannel

/-! ### Section 2–3 unified asymptotic bridges (Eq. (18)–(19)) -/

/-- Bridge from `asymOutage .typeI` (Eq. (18), Eq. (19)) to
`NakagamiChannel.typeIOutageAsym` (Eq. (9) in Theorem 1). -/
lemma asymOutage_typeI_eq (ch : NakagamiChannel) (R : ℝ) (l : ℕ) {P : Fin l → ℝ}
    (hP : ∀ k, 0 ≤ P k) :
    asymOutage .typeI ch R l P = ch.typeIOutageAsym l P R := by
  rw [asymOutage_def, asymOutageCoeff_def, NakagamiChannel.typeIOutageAsym_def,
    finset_prod_rpow_eq P hP]
  simp only [Finset.prod_mul_distrib]
  ring

/-- Bridge from `asymOutage .cc` (Eq. (18), Eq. (19)) to
`NakagamiChannel.ccOutageAsym` (Eq. (12) in Theorem 2). -/
lemma asymOutage_cc_eq (ch : NakagamiChannel) (R : ℝ) (l : ℕ) {P : Fin l → ℝ}
    (hP : ∀ k, 0 ≤ P k) :
    asymOutage .cc ch R l P = ch.ccOutageAsym l P R := by
  rw [asymOutage_def, asymOutageCoeff_def, NakagamiChannel.ccOutageAsym_def,
    finset_prod_rpow_eq P hP]
  simp only [Finset.prod_mul_distrib]
  ring

/-- Bridge from `asymOutage .ir` (Eq. (18), Eq. (19)) to
`NakagamiChannel.irOutageLowerAsym` (Eq. (16) in Theorem 3). -/
lemma asymOutage_ir_eq (ch : NakagamiChannel) (R : ℝ) (l : ℕ) {P : Fin l → ℝ}
    (hP : ∀ k, 0 ≤ P k) :
    asymOutage .ir ch R l P = ch.irOutageLowerAsym l P R := by
  rw [asymOutage_def, asymOutageCoeff_def, NakagamiChannel.irOutageLowerAsym_def,
    finset_prod_rpow_eq P hP]
  simp only [Finset.prod_mul_distrib]
  ring

/-! ### Section 4 intended-domain benchmark witness -/

/-- Non-degenerate 2-round correlated Nakagami-$m$ fading channel from Section 4
(Fig. 1): $m = 2$, $\rho = 0.5$, $\delta = 1$, $\Omega_l = 1$. -/
def benchmarkChannel : NakagamiChannel where
  m := 2
  m_pos := by norm_num
  rho := 1 / 2
  rho_nonneg := by norm_num
  rho_lt_one := by norm_num
  delta := 1
  delta_pos := by norm_num
  omega := fun _ ↦ 1
  omega_pos := fun _ ↦ zero_lt_one

/-- Joint satisfaction of all Theorem 4 hypotheses and optimality conclusions on the Section 4
benchmark channel ($L = 2, m = 2, \rho = 0.5, \Omega = 1, \delta = 1, R = 2, \varepsilon = 10^{-6}$)
for every HARQ scheme (`Type I`, `HARQ-CC`, `HARQ-IR`). -/
theorem benchmark_joint_hypotheses (scheme : HarqScheme) :
    0 < (2 : ℕ) ∧
    0 < (2 : ℝ) ∧
    0 < ((10 : ℝ) ^ (-6 : ℤ)) ∧
    (∀ n : Fin 2, 0 < optPower scheme benchmarkChannel 2 ((10 : ℝ) ^ (-6 : ℤ)) 2 n) ∧
    asymOutage scheme benchmarkChannel 2 2
      (optPower scheme benchmarkChannel 2 ((10 : ℝ) ^ (-6 : ℤ)) 2) = (10 : ℝ) ^ (-6 : ℤ) ∧
    avgTotalPower scheme benchmarkChannel 2 2
      (optPower scheme benchmarkChannel 2 ((10 : ℝ) ^ (-6 : ℤ)) 2) =
      optAvgPower scheme benchmarkChannel 2 ((10 : ℝ) ^ (-6 : ℤ)) 2 := by
  let eps : ℝ := (10 : ℝ) ^ (-6 : ℤ)
  have hL : 0 < (2 : ℕ) := by norm_num
  have hR : 0 < (2 : ℝ) := by norm_num
  have heps : 0 < eps := zpow_pos (by norm_num) _
  exact ⟨hL, hR, heps,
    fun n ↦ optPower_pos hR heps n,
    optPower_outage_eq hL hR heps,
    avgTotalPower_optPower hL hR heps⟩

end Papers.arxiv_2209_14768
