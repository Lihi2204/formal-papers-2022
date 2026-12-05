module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and
Xuan-Nam Tran, "Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus
ML receivers", arXiv:2207.14459 (v1, 2022), https://arxiv.org/abs/2207.14459.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_14459.BerFramework
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic BER Analysis under Perfect CSI and Shared High-SNR Tools

This module formalizes shared high-SNR and large-antenna asymptotic tools together with the
perfect-CSI ($\epsilon^2 = 0$) asymptotic bit error rate (BER) analysis and Theorem 1 for
post-combining maximum-likelihood (ML) and greedy detector (GD) receivers in MCIK-OFDM-SC from
Section IV-A of `arXiv:2207.14459v1`, using standard Lean axioms.

## Main declarations

- Shared asymptotic parameters and limits: `upsilonParam`, `omegaCapParam`,
  `tendsto_mul_pow_berMl_of_eps_tendsto`, `tendsto_mul_pow_berGd_of_eps_tendsto`,
  `tendsto_alternating_sum_div_leading_atTop`, `tendsto_ten_div_mul_logb_of_div_pow_tendsto`,
  `tendsto_ten_div_mul_logb_zero_of_le_one`, `tendsto_div_pow_of_div_tendsto_one`,
  `alternating_sum_pos`, `alternating_sum_le_of_le`.
- Perfect-CSI asymptotic BERs and coding gain: `omegaLowerParam`, `omegaLowerParam_pos`,
  `asympBerMlPerfect`, `asympBerGdPerfect`, `asympBerMlPerfect_pos`,
  `asympBerMlPerfect_lt_asympBerGdPerfect`, `tendsto_mul_pow_berMl_perfect_atTop`,
  `tendsto_mul_pow_berGd_perfect_atTop`, `eta1Param`, `eta1Param_pos`, `delta1CodingGain`,
  `delta1CodingGain_eq_logb_rpow`.
- Large-$L$ approximations and Theorem 1: `omegaLowerApprox`, `beta1Param`, `beta1Param_strictMono`,
  `beta1Param_lt_succ_example`, `lambda1Param`, `eta1Approx`, `delta1Approx`,
  `asympBerGdPerfect_div_asympBerMlPerfect_eq`,
  `tendsto_omegaLowerParam_div_omegaLowerApprox_atTop`,
  `tendsto_eta1Param_div_eta1Approx_atTop`, `theorem1_bpsk_approx_tendsto`,
  `theorem1_bpsk_coding_gain_tendsto`, `ten_mul_logb_two_bounds`,
  `lambda1Param_le_one_of_ge_four`, `theorem1_ge_four_approx_tendsto_zero`,
  `theorem1_ge_four_coding_gain_tendsto_zero`, `theorem1_ge_eight_lambda1_bound`,
  `theorem1_ge_eight_eta1Approx_tendsto_zero`, `theorem1_ge_eight_eta1_tendsto_zero`.

## Source correspondence

- Section IV-A (`MCIK_SC.tex`, lines 553–618): Eqs. `\label{eq:Pb_1_perfect}`, Theorem 1, and
  Remark 4
  contrast (`MCIK_SC.tex`, line 655).

## Formalization Notes

- In the proof of Theorem 1 (`MCIK_SC.tex`, lines 597–598), the paper states that
  $\beta_1 = 3(\eta p_1 + m)(N - K) / (\xi \Omega)$ decreases as $L$ increases due to
  $\Omega = 1 + 3^{L+1} / 4^L$. Because $\Omega(L)$ is strictly decreasing in $L$ and appears in
  the denominator, `beta1Param N K M` is strictly increasing in $L$ (`beta1Param_strictMono`,
  witnessed by `beta1Param_lt_succ_example`) while converging to a finite positive limit; Theorem 1
  itself remains unaffected.
-/

public section

namespace Papers.arxiv_2207_14459

/-! ### Shared Asymptotic Parameters and High-SNR Limit Tools -/

/-- Scaling factor $\Upsilon = K^{L+1} L! / (2 p N^L)$ in the high-SNR asymptotic BER. -/
noncomputable def upsilonParam (N K M L : ℕ) : ℝ :=
  ((K : ℝ) ^ (L + 1) * (Nat.factorial L : ℝ)) / (2 * (totalBits N K M : ℝ) * (N : ℝ) ^ L)

/-- Definitional expansion of `upsilonParam`. -/
theorem upsilonParam_def (N K M L : ℕ) :
    upsilonParam N K M L = ((K : ℝ) ^ (L + 1) * (Nat.factorial L : ℝ)) /
      (2 * (totalBits N K M : ℝ) * (N : ℝ) ^ L) := by rfl

/-- When $N \ge 1$, $K \ge 1$, and $M \ge 2$, the scaling parameter $\Upsilon$ is positive. -/
theorem upsilonParam_pos {N K M L : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) :
    0 < upsilonParam N K M L := by
  rw [upsilonParam_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hp_pos : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
  have hfact_pos : (0 : ℝ) < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L
  positivity

/-- High-SNR MGF weighting factor $\Omega = 1 + 3^{L+1} / 4^L$ for $L$ receive antennas. -/
noncomputable def omegaCapParam (L : ℕ) : ℝ := 1 + (3 : ℝ) ^ (L + 1) / (4 : ℝ) ^ L

/-- Definitional expansion of `omegaCapParam`. -/
theorem omegaCapParam_def (L : ℕ) : omegaCapParam L = 1 + (3 : ℝ) ^ (L + 1) / (4 : ℝ) ^ L := by
  rfl

/-- Reformulation of `omegaCapParam` as $1 + 3 (3/4)^L$. -/
theorem omegaCapParam_eq (L : ℕ) : omegaCapParam L = 1 + 3 * (3 / 4 : ℝ) ^ L := by
  rw [omegaCapParam_def, pow_succ', div_pow]; ring

/-- For every antenna count $L$, $\Omega = 1 + 3^{L+1} / 4^L$ strictly exceeds $1$. -/
theorem omegaCapParam_gt_one (L : ℕ) : 1 < omegaCapParam L := by
  rw [omegaCapParam_def]; linarith [show (0 : ℝ) < (3 : ℝ) ^ (L + 1) / (4 : ℝ) ^ L by positivity]

/-- For every antenna count $L$, the parameter $\Omega$ is strictly positive. -/
theorem omegaCapParam_pos (L : ℕ) : 0 < omegaCapParam L := by linarith [omegaCapParam_gt_one L]

/-- The parameter $\Omega(L) = 1 + 3^{L+1} / 4^L$ is strictly decreasing in $L$. -/
theorem omegaCapParam_strictAnti : StrictAnti omegaCapParam := fun _ _ hab ↦ by
  rw [omegaCapParam_eq, omegaCapParam_eq]
  linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hab]

/-- As the number of receive antennas $L \to \infty$, $\Omega(L) \to 1$. -/
theorem tendsto_omegaCapParam_atTop_nhds_one :
    Filter.Tendsto omegaCapParam Filter.atTop (nhds 1) := by
  rw [funext omegaCapParam_eq]
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)))

private lemma prod_const_Icc_one (L : ℕ) (c : ℝ) : (∏ _l ∈ Finset.Icc 1 L, c) = c ^ L := by
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma tendsto_finset_prod_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_const_div_atTop_nhds_zero (c : ℝ) :
    Filter.Tendsto (fun g : ℝ ↦ c / g) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun g : ℝ ↦ g⁻¹) Filter.atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

private lemma tendsto_add_div_self_of_tendsto {A : ℝ → ℝ} {c : ℝ} (l : ℕ)
    (hA : Filter.Tendsto (fun g : ℝ ↦ A g / g) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun g : ℝ ↦ ((l : ℝ) + A g) / g) Filter.atTop (nhds c) := by
  have h := (tendsto_const_div_atTop_nhds_zero (l : ℝ)).add hA; rw [zero_add] at h
  exact h.congr (fun g ↦ by ring)

private lemma tendsto_pow_mul_div_prod_add_atTop {A : ℝ → ℝ} {c : ℝ} (L : ℕ) (num : ℝ)
    (hc : c ≠ 0) (hA : Filter.Tendsto (fun g : ℝ ↦ A g / g) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * (num / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + A g)))
      Filter.atTop (nhds (num / c ^ L)) := by
  have hprod : Filter.Tendsto
      (fun g : ℝ ↦ ∏ l ∈ Finset.Icc 1 L, (((l : ℝ) + A g) / g)) Filter.atTop (nhds (c ^ L)) := by
    rw [← prod_const_Icc_one L c]
    exact tendsto_finset_prod_real (Finset.Icc 1 L)
      (fun l _ ↦ tendsto_add_div_self_of_tendsto l hA)
  have hdiv : Filter.Tendsto (fun g : ℝ ↦ num / ∏ l ∈ Finset.Icc 1 L, (((l : ℝ) + A g) / g))
      Filter.atTop (nhds (num / c ^ L)) := tendsto_const_nhds.div hprod (pow_ne_zero L hc)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  rw [Finset.prod_div_distrib, prod_const_Icc_one L g]
  have hgL : g ^ L ≠ 0 := pow_ne_zero L hg.ne'; field_simp [hgL]

private lemma tendsto_pow_mul_div_prod_add_sq_atTop {A : ℝ → ℝ} {c : ℝ} {L : ℕ}
    (hL : 1 ≤ L) (num : ℝ) (hc : c ≠ 0)
    (hA : Filter.Tendsto (fun g : ℝ ↦ A g / g) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * (num / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + A g) ^ 2))
      Filter.atTop (nhds 0) := by
  have hfactor : ∀ l ∈ Finset.Icc 1 L,
      Filter.Tendsto (fun g : ℝ ↦ (1 / g) / (((l : ℝ) + A g) / g) ^ 2) Filter.atTop (nhds 0) := by
    intro l _
    have hdiv : Filter.Tendsto (fun g : ℝ ↦ (1 / g) / (((l : ℝ) + A g) / g) ^ 2)
        Filter.atTop (nhds (0 / c ^ 2)) :=
      Filter.Tendsto.div (tendsto_const_div_atTop_nhds_zero 1)
        ((tendsto_add_div_self_of_tendsto l hA).pow 2) (pow_ne_zero 2 hc)
    simpa using hdiv
  have hp := tendsto_finset_prod_real (Finset.Icc 1 L) hfactor
  rw [prod_const_Icc_one L 0, zero_pow (by omega)] at hp
  have hprod : Filter.Tendsto
      (fun g : ℝ ↦ num * ∏ l ∈ Finset.Icc 1 L, ((1 / g) / (((l : ℝ) + A g) / g) ^ 2))
      Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hp
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  have hg0 : g ≠ 0 := hg.ne'
  have hpoint : ∀ l ∈ Finset.Icc 1 L,
      (1 / g) / (((l : ℝ) + A g) / g) ^ 2 = g / ((l : ℝ) + A g) ^ 2 := fun l _ ↦ by
    field_simp [hg0]
  rw [Finset.prod_congr rfl hpoint, Finset.prod_div_distrib, prod_const_Icc_one L g]; ring

private lemma tendsto_linear_div_self (c : ℝ) :
    Filter.Tendsto (fun g : ℝ ↦ (c * g) / g) Filter.atTop (nhds c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  exact (mul_div_cancel_right₀ c hg.ne').symm

private lemma tendsto_ratio_div_self_of_tendsto {num den : ℝ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hnum : Filter.Tendsto (fun g : ℝ ↦ num g / g) Filter.atTop (nhds a))
    (hden : Filter.Tendsto den Filter.atTop (nhds b)) :
    Filter.Tendsto (fun g : ℝ ↦ (num g / den g) / g) Filter.atTop (nhds (a / b)) := by
  have h : Filter.Tendsto (fun g : ℝ ↦ (num g / g) / den g) Filter.atTop (nhds (a / b)) :=
    Filter.Tendsto.div hnum hden hb
  exact h.congr (fun _ ↦ by ring)

private lemma tendsto_one_sub_mul_activeSnr_div_self (N K : ℕ) {eps : ℝ → ℝ}
    (heps0 : Filter.Tendsto eps Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun g : ℝ ↦ ((1 - eps g) * activeSnr N K g) / g)
      Filter.atTop (nhds (powerAllocRatio N K)) := by
  have h1_sub : Filter.Tendsto (fun g : ℝ ↦ 1 - eps g) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub heps0
  have hmul := h1_sub.mul (tendsto_linear_div_self (powerAllocRatio N K)); rw [one_mul] at hmul
  exact hmul.congr (fun g ↦ by rw [activeSnr_def]; ring)

private lemma generalBerApprox_mul (N K M : ℕ) (c avgPI avgPM : ℝ) :
    c * generalBerApprox N K M avgPI avgPM = generalBerApprox N K M (c * avgPI) (c * avgPM) := by
  simp only [generalBerApprox_def]; ring

private lemma tendsto_generalBerApprox {α : Type*} {l : Filter α} (N K M : ℕ)
    {f g : α → ℝ} {a b : ℝ}
    (hf : Filter.Tendsto f l (nhds a)) (hg : Filter.Tendsto g l (nhds b)) :
    Filter.Tendsto (fun x ↦ generalBerApprox N K M (f x) (g x))
      l (nhds (generalBerApprox N K M a b)) := by
  simp only [generalBerApprox_def]
  exact (((tendsto_const_nhds.mul hf).div_const 2).add (tendsto_const_nhds.mul hg)).div_const _

private lemma tendsto_mul_pow_avgSepMpsk_of_eps_tendsto {N K M L : ℕ} {eps : ℝ → ℝ} {eInf : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (heInf : 0 ≤ eInf)
    (heps0 : Filter.Tendsto eps Filter.atTop (nhds 0))
    (heps_prod : Filter.Tendsto (fun g : ℝ ↦ eps g * activeSnr N K g) Filter.atTop (nhds eInf)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * avgSepMpsk M L (eps g) (activeSnr N K g)) Filter.atTop
      (nhds ((xiParam M / 12) * (Nat.factorial L : ℝ) * omegaCapParam L *
        ((K : ℝ) * (1 + eInf) / (rhoParam M * (N : ℝ))) ^ L)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hrho_pos : 0 < rhoParam M := rhoParam_pos hM
  have hphi_pos : 0 < powerAllocRatio N K := powerAllocRatio_pos hN hK
  have h_act := tendsto_one_sub_mul_activeSnr_div_self N K heps0
  have hden : Filter.Tendsto (fun g : ℝ ↦ 1 + eps g * activeSnr N K g)
      Filter.atTop (nhds (1 + eInf)) := tendsto_const_nhds.add heps_prod
  have hnum1 : Filter.Tendsto (fun g : ℝ ↦ ((1 - eps g) * rhoParam M * activeSnr N K g) / g)
      Filter.atTop (nhds (rhoParam M * powerAllocRatio N K)) :=
    ((tendsto_const_nhds (x := rhoParam M)).mul h_act).congr (fun _ ↦ by ring)
  have h3 := tendsto_pow_mul_div_prod_add_atTop L (Nat.factorial L : ℝ) (by positivity)
    (tendsto_ratio_div_self_of_tendsto (by positivity) hnum1 hden)
  have hnum2 : Filter.Tendsto (fun g : ℝ ↦ (4 * (1 - eps g) * rhoParam M * activeSnr N K g) / g)
      Filter.atTop (nhds (4 * rhoParam M * powerAllocRatio N K)) :=
    ((tendsto_const_nhds (x := 4 * rhoParam M)).mul h_act).congr (fun _ ↦ by ring)
  have h4 := tendsto_pow_mul_div_prod_add_atTop L (3 * (Nat.factorial L : ℝ)) (by positivity)
    (tendsto_ratio_div_self_of_tendsto (by positivity) hnum2
      (tendsto_const_nhds (x := (3 : ℝ)).mul hden))
  have hsum := (tendsto_const_nhds (x := xiParam M / 12)).mul (h3.add h4)
  refine (hsum.congr (fun g ↦ by rw [avgSepMpsk_def]; ring)).trans_eq ?_
  congr 1; simp only [omegaCapParam_def, powerAllocRatio_def, pow_succ', mul_pow, div_pow]
  have hN0 : (N : ℝ) ^ L ≠ 0 := pow_ne_zero L hN_pos.ne'
  have hK0 : (K : ℝ) ^ L ≠ 0 := pow_ne_zero L hK_pos.ne'
  have hrho0 : rhoParam M ^ L ≠ 0 := pow_ne_zero L hrho_pos.ne'
  have he0 : (1 + eInf) ^ L ≠ 0 := pow_ne_zero L (by positivity)
  have h30 : (3 : ℝ) ^ L ≠ 0 := by positivity
  have h40 : (4 : ℝ) ^ L ≠ 0 := by positivity
  field_simp [hN0, hK0, hrho0, he0, h30, h40]

private lemma tendsto_mul_pow_avgIepMl_of_eps_tendsto {N K L : ℕ} {eps : ℝ → ℝ} {eInf : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L) (heInf : 0 ≤ eInf)
    (heps0 : Filter.Tendsto eps Filter.atTop (nhds 0))
    (heps_prod : Filter.Tendsto (fun g : ℝ ↦ eps g * activeSnr N K g) Filter.atTop (nhds eInf)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * avgIepMl N K L (eps g) (activeSnr N K g))
      Filter.atTop (nhds 0) := by
  have hphi_pos : 0 < powerAllocRatio N K := powerAllocRatio_pos hN hK
  have h_act := tendsto_one_sub_mul_activeSnr_div_self N K heps0
  have h_prod_comm : Filter.Tendsto (fun g : ℝ ↦ activeSnr N K g * eps g)
      Filter.atTop (nhds eInf) := heps_prod.congr (fun _ ↦ mul_comm _ _)
  have hden1 : Filter.Tendsto (fun g : ℝ ↦ 4 + 2 * (activeSnr N K g * eps g))
      Filter.atTop (nhds (4 + 2 * eInf)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h_prod_comm)
  have hA1 : Filter.Tendsto
      (fun g : ℝ ↦ ((1 - eps g) * activeSnr N K g / (4 + 2 * activeSnr N K g * eps g)) / g)
      Filter.atTop (nhds (powerAllocRatio N K / (4 + 2 * eInf))) := by
    simpa only [mul_assoc] using tendsto_ratio_div_self_of_tendsto (by positivity) h_act hden1
  have h1 := tendsto_pow_mul_div_prod_add_sq_atTop hL ((Nat.factorial L : ℝ) ^ 2)
    (by positivity) hA1
  have hnum2 : Filter.Tendsto (fun g : ℝ ↦ (2 * ((1 - eps g) * activeSnr N K g)) / g)
      Filter.atTop (nhds (2 * powerAllocRatio N K)) := by
    simpa [mul_div_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul h_act
  have hden2 : Filter.Tendsto (fun g : ℝ ↦ 6 + 3 * (activeSnr N K g * eps g))
      Filter.atTop (nhds (6 + 3 * eInf)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h_prod_comm)
  have hA2 : Filter.Tendsto
      (fun g : ℝ ↦ (2 * (1 - eps g) * activeSnr N K g / (6 + 3 * activeSnr N K g * eps g)) / g)
      Filter.atTop (nhds (2 * powerAllocRatio N K / (6 + 3 * eInf))) := by
    simpa only [mul_assoc] using tendsto_ratio_div_self_of_tendsto (by positivity) hnum2 hden2
  have h2 := tendsto_pow_mul_div_prod_add_sq_atTop hL (3 * (Nat.factorial L : ℝ) ^ 2)
    (by positivity) hA2
  have hsum := (tendsto_const_nhds (x := psi1Param N K / 12)).mul (h1.add h2)
  rw [add_zero, mul_zero] at hsum; exact hsum.congr (fun g ↦ by rw [avgIepMl_def]; ring)

private lemma tendsto_mul_pow_avgIepGd_of_eps_tendsto {N K L : ℕ} {eps : ℝ → ℝ} {eInf : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L) (heInf : 0 ≤ eInf)
    (heps0 : Filter.Tendsto eps Filter.atTop (nhds 0))
    (heps_prod : Filter.Tendsto (fun g : ℝ ↦ eps g * activeSnr N K g) Filter.atTop (nhds eInf)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * avgIepGd N K L (eps g) (activeSnr N K g)) Filter.atTop
      (nhds ((K : ℝ) * ((Nat.factorial L : ℝ) * (K : ℝ) ^ L / (N : ℝ) ^ L) *
        ∑ i ∈ Finset.Icc 1 (N - K), (-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) *
          ((i : ℝ) + 1 + (i : ℝ) * eInf) ^ (L - 1) / ((i : ℝ) ^ L))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hphi_pos : 0 < powerAllocRatio N K := powerAllocRatio_pos hN hK
  have h_act := tendsto_one_sub_mul_activeSnr_div_self N K heps0
  have hiep : ∀ i ∈ Finset.Icc 1 (N - K),
      Filter.Tendsto
        (fun g : ℝ ↦ g ^ L *
          (((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
            (((i : ℝ) + 1 + (i : ℝ) * eps g * activeSnr N K g) * ∏ l ∈ Finset.Icc 1 L,
              ((l : ℝ) + (1 - eps g) * (i : ℝ) * activeSnr N K g /
                ((i : ℝ) + 1 + (i : ℝ) * eps g * activeSnr N K g)))))
        Filter.atTop (nhds (((Nat.factorial L : ℝ) * (K : ℝ) ^ L / (N : ℝ) ^ L) *
          ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) *
            ((i : ℝ) + 1 + (i : ℝ) * eInf) ^ (L - 1) / (i : ℝ) ^ L))) := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hDi_pos : (0 : ℝ) < (i : ℝ) + 1 + (i : ℝ) * eInf := by positivity
    have hDi : Filter.Tendsto (fun g : ℝ ↦ (i : ℝ) + 1 + (i : ℝ) * eps g * activeSnr N K g)
        Filter.atTop (nhds ((i : ℝ) + 1 + (i : ℝ) * eInf)) :=
      ((tendsto_const_nhds (x := (i : ℝ) + 1)).add
        ((tendsto_const_nhds (x := (i : ℝ))).mul heps_prod)).congr (fun _ ↦ by ring)
    have hnum_i : Filter.Tendsto (fun g : ℝ ↦ ((1 - eps g) * (i : ℝ) * activeSnr N K g) / g)
        Filter.atTop (nhds ((i : ℝ) * powerAllocRatio N K)) :=
      ((tendsto_const_nhds (x := (i : ℝ))).mul h_act).congr (fun _ ↦ by ring)
    have hAi := tendsto_ratio_div_self_of_tendsto hDi_pos.ne' hnum_i hDi
    have hinv_Di : Filter.Tendsto
        (fun g : ℝ ↦ 1 / ((i : ℝ) + 1 + (i : ℝ) * eps g * activeSnr N K g))
        Filter.atTop (nhds (1 / ((i : ℝ) + 1 + (i : ℝ) * eInf))) :=
      Filter.Tendsto.div tendsto_const_nhds hDi hDi_pos.ne'
    have hp := hinv_Di.mul (tendsto_pow_mul_div_prod_add_atTop L
      ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ))
      (by positivity) hAi)
    refine (hp.congr (fun g ↦ by rw [div_mul_eq_div_div]; ring)).trans_eq ?_
    congr 1
    have hL_eq : ((i : ℝ) + 1 + (i : ℝ) * eInf) ^ L =
        ((i : ℝ) + 1 + (i : ℝ) * eInf) ^ (L - 1) * ((i : ℝ) + 1 + (i : ℝ) * eInf) := by
      rw [← pow_succ, Nat.sub_add_cancel hL]
    simp only [powerAllocRatio_def, div_pow, mul_pow, hL_eq]
    have hN0 : (N : ℝ) ^ L ≠ 0 := pow_ne_zero L hN_pos.ne'
    have hK0 : (K : ℝ) ^ L ≠ 0 := pow_ne_zero L hK_pos.ne'
    have hi0 : (i : ℝ) ^ L ≠ 0 := pow_ne_zero L hi_pos.ne'
    have hDi0 : (i : ℝ) + 1 + (i : ℝ) * eInf ≠ 0 := hDi_pos.ne'
    have hDiL0 : ((i : ℝ) + 1 + (i : ℝ) * eInf) ^ (L - 1) ≠ 0 := pow_ne_zero (L - 1) hDi0
    field_simp [hN0, hK0, hi0, hDi0, hDiL0]
  have hsum := (tendsto_const_nhds (x := (K : ℝ))).mul
    (tendsto_finset_sum_real (Finset.Icc 1 (N - K)) hiep)
  rw [← Finset.mul_sum, ← mul_assoc] at hsum
  exact hsum.congr (fun g ↦ by rw [avgIepGd_def, ← Finset.mul_sum]; ring)

/-- Generic high-SNR diversity-order-$L$ limit for the ML BER when $\epsilon^2(\gamma_0) \to 0$
and $\epsilon^2(\gamma_0) \bar{\gamma} \to e_\infty \ge 0$. -/
theorem tendsto_mul_pow_berMl_of_eps_tendsto {N K M L : ℕ} {eps : ℝ → ℝ} {eInf : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) (heInf : 0 ≤ eInf)
    (heps0 : Filter.Tendsto eps Filter.atTop (nhds 0))
    (heps_prod : Filter.Tendsto (fun g : ℝ ↦ eps g * activeSnr N K g) Filter.atTop (nhds eInf)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * berMl N K M L (eps g) (activeSnr N K g)) Filter.atTop
      (nhds (upsilonParam N K M L *
        (xiParam M * omegaCapParam L * (1 + eInf) ^ L / (6 * rhoParam M ^ L)))) := by
  have h := tendsto_generalBerApprox N K M
    (tendsto_mul_pow_avgIepMl_of_eps_tendsto hN hK hL heInf heps0 heps_prod)
    (tendsto_mul_pow_avgSepMpsk_of_eps_tendsto (L := L) hN hK hM heInf heps0 heps_prod)
  refine (h.congr (fun g ↦ by rw [berMl_eq_generalBerApprox, generalBerApprox_mul])).trans_eq ?_
  congr 1; simp only [generalBerApprox_def, upsilonParam_def, pow_succ', mul_pow, div_pow]; ring

/-- Generic high-SNR diversity-order-$L$ limit for the GD BER when $\epsilon^2(\gamma_0) \to 0$
and $\epsilon^2(\gamma_0) \bar{\gamma} \to e_\infty \ge 0$. -/
theorem tendsto_mul_pow_berGd_of_eps_tendsto {N K M L : ℕ} {eps : ℝ → ℝ} {eInf : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) (heInf : 0 ≤ eInf)
    (heps0 : Filter.Tendsto eps Filter.atTop (nhds 0))
    (heps_prod : Filter.Tendsto (fun g : ℝ ↦ eps g * activeSnr N K g) Filter.atTop (nhds eInf)) :
    Filter.Tendsto (fun g : ℝ ↦ g ^ L * berGd N K M L (eps g) (activeSnr N K g)) Filter.atTop
      (nhds (upsilonParam N K M L *
        ((etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
          (∑ i ∈ Finset.Icc 1 (N - K), (-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) *
            ((i : ℝ) + 1 + (i : ℝ) * eInf) ^ (L - 1) / ((i : ℝ) ^ L)) +
          xiParam M * omegaCapParam L * (1 + eInf) ^ L / (6 * rhoParam M ^ L)))) := by
  have h := tendsto_generalBerApprox N K M
    (tendsto_mul_pow_avgIepGd_of_eps_tendsto hN hK hL heInf heps0 heps_prod)
    (tendsto_mul_pow_avgSepMpsk_of_eps_tendsto (L := L) hN hK hM heInf heps0 heps_prod)
  refine (h.congr (fun g ↦ by rw [berGd_eq_generalBerApprox, generalBerApprox_mul])).trans_eq ?_
  congr 1; simp only [generalBerApprox_def, upsilonParam_def, pow_succ', mul_pow, div_pow]; ring

/-- Leading-term dominance for the alternating combinatorial sum
$\sum_{i=1}^m (-1)^{i+1} \binom{m}{i} (a i + 1)^{L - 1} / i^L$ as $L \to \infty$ when $m \ge 1$
and $a > 0$. -/
theorem tendsto_alternating_sum_div_leading_atTop {M : ℕ} {a : ℝ} (hM : 1 ≤ M) (ha : 0 < a) :
    Filter.Tendsto
      (fun L : ℕ ↦ (∑ i ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (i + 1) * (Nat.choose M i : ℝ) *
        (a * (i : ℝ) + 1) ^ (L - 1) / ((i : ℝ) ^ L)) / ((M : ℝ) * (a + 1) ^ (L - 1)))
      Filter.atTop (nhds 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have ha1_pos : 0 < a + 1 := by linarith
  have h1_mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hrest : ∀ i ∈ (Finset.Icc 1 M).erase 1,
      Filter.Tendsto
        (fun L : ℕ ↦ ((-1 : ℝ) ^ (i + 1) * (Nat.choose M i : ℝ) * (a + 1) /
          ((M : ℝ) * (a * (i : ℝ) + 1))) * ((a * (i : ℝ) + 1) / ((i : ℝ) * (a + 1))) ^ L)
        Filter.atTop (nhds 0) := by
    intro i hi
    have hi_ne : i ≠ 1 := (Finset.mem_erase.mp hi).1
    have hi_ge1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).1
    have hi_real : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i)
    have hr_nonneg : 0 ≤ (a * (i : ℝ) + 1) / ((i : ℝ) * (a + 1)) := by positivity
    have hr_lt : (a * (i : ℝ) + 1) / ((i : ℝ) * (a + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by nlinarith)
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
  have hs := tendsto_finset_sum_real ((Finset.Icc 1 M).erase 1) hrest
  rw [Finset.sum_const_zero] at hs
  have hsum_zero : Filter.Tendsto
      (fun L : ℕ ↦ 1 + ∑ i ∈ (Finset.Icc 1 M).erase 1,
        ((-1 : ℝ) ^ (i + 1) * (Nat.choose M i : ℝ) * (a + 1) / ((M : ℝ) * (a * (i : ℝ) + 1))) *
          ((a * (i : ℝ) + 1) / ((i : ℝ) * (a + 1))) ^ L)
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add hs
  refine hsum_zero.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  rw [← Finset.add_sum_erase (Finset.Icc 1 M) _ h1_mem, add_div]
  have h1_eq : ((-1 : ℝ) ^ (1 + 1) * (Nat.choose M 1 : ℝ) * (a * (1 : ℕ) + 1) ^ (L - 1) /
      (((1 : ℕ) : ℝ) ^ L)) / ((M : ℝ) * (a + 1) ^ (L - 1)) = 1 := by
    rw [Nat.choose_one_right]; push_cast
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    have ha1L : (a + 1) ^ (L - 1) ≠ 0 := pow_ne_zero (L - 1) ha1_pos.ne'
    field_simp [hM0, ha1L]; ring
  rw [h1_eq, div_eq_mul_inv, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).1
  have hai_pos : 0 < a * (i : ℝ) + 1 := by positivity
  have hpow_a1 : (a + 1) ^ L = (a + 1) ^ (L - 1) * (a + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hL]
  have hpow_ai : (a * (i : ℝ) + 1) ^ L = (a * (i : ℝ) + 1) ^ (L - 1) * (a * (i : ℝ) + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hL]
  rw [div_pow, mul_pow, hpow_a1, hpow_ai]
  have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hiL0 : (i : ℝ) ^ L ≠ 0 := pow_ne_zero L hi_pos.ne'
  have ha10 : a + 1 ≠ 0 := ha1_pos.ne'
  have ha1L0 : (a + 1) ^ (L - 1) ≠ 0 := pow_ne_zero (L - 1) ha10
  have hai0 : a * (i : ℝ) + 1 ≠ 0 := hai_pos.ne'
  field_simp [hM0, hiL0, ha10, ha1L0, hai0]

private lemma tendsto_natCast_div_atTop_nhds_zero (c : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ c / (L : ℝ)) Filter.atTop (nhds 0) :=
  (tendsto_const_div_atTop_nhds_zero c).comp tendsto_natCast_atTop_atTop

/-- Transfer of exponential scaling `f L / r ^ L → c` along an asymptotic equivalence
`f L / g L → 1`. -/
theorem tendsto_div_pow_of_div_tendsto_one {f g : ℕ → ℝ} {r c : ℝ}
    (hfg : Filter.Tendsto (fun L : ℕ ↦ f L / g L) Filter.atTop (nhds 1))
    (hg : Filter.Tendsto (fun L : ℕ ↦ g L / r ^ L) Filter.atTop (nhds c))
    (hg0 : ∀ L, g L ≠ 0) :
    Filter.Tendsto (fun L : ℕ ↦ f L / r ^ L) Filter.atTop (nhds c) := by
  have hmul := hfg.mul hg; rw [one_mul] at hmul
  exact hmul.congr (fun L ↦ div_mul_div_cancel₀ (hg0 L))

/-- If `eta L / r ^ L → c > 0` with `r > 1`, then `(10 / L) * log₁₀ (1 + eta L) → 10 * log₁₀ r`. -/
theorem tendsto_ten_div_mul_logb_of_div_pow_tendsto {eta : ℕ → ℝ} {r c : ℝ}
    (hr : 1 < r) (hc : 0 < c)
    (heta : Filter.Tendsto (fun L : ℕ ↦ eta L / r ^ L) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun L : ℕ ↦ (10 / (L : ℝ)) * Real.logb 10 (1 + eta L))
      Filter.atTop (nhds (10 * Real.logb 10 r)) := by
  have hr_pos : 0 < r := by linarith
  have hinv_pow : Filter.Tendsto (fun L : ℕ ↦ (1 / r) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr_pos).mpr hr)
  have hquot : Filter.Tendsto (fun L : ℕ ↦ (1 + eta L) / r ^ L) Filter.atTop (nhds c) := by
    have h := hinv_pow.add heta; rw [zero_add] at h
    exact h.congr (fun L ↦ by rw [div_pow, one_pow, add_div])
  have hlog : Filter.Tendsto (fun L : ℕ ↦ Real.logb 10 ((1 + eta L) / r ^ L))
      Filter.atTop (nhds (Real.logb 10 c)) :=
    ((Real.continuousAt_log hc.ne').tendsto.comp hquot).div_const (Real.log 10)
  have hrem : Filter.Tendsto
      (fun L : ℕ ↦ 10 * Real.logb 10 r + (10 / (L : ℝ)) * Real.logb 10 ((1 + eta L) / r ^ L))
      Filter.atTop (nhds (10 * Real.logb 10 r)) := by
    simpa using tendsto_const_nhds.add ((tendsto_natCast_div_atTop_nhds_zero 10).mul hlog)
  refine hrem.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hquot.eventually (lt_mem_nhds hc)] with L hL hq_pos
  have hrL_pos : 0 < r ^ L := pow_pos hr_pos L
  have hL0 : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    linarith
  have hsplit : 1 + eta L = r ^ L * ((1 + eta L) / r ^ L) := by field_simp [hrL_pos.ne']
  have hlog_split : Real.log (1 + eta L) =
      (L : ℝ) * Real.log r + Real.log ((1 + eta L) / r ^ L) := by
    conv_lhs => rw [hsplit]
    rw [Real.log_mul hrL_pos.ne' hq_pos.ne', Real.log_pow]
  have hlog_eq : Real.logb 10 (1 + eta L) =
      (L : ℝ) * Real.logb 10 r + Real.logb 10 ((1 + eta L) / r ^ L) := by
    rw [Real.logb, Real.logb, Real.logb, hlog_split]; ring
  rw [hlog_eq]; field_simp [hL0]

/-- If `eta L / r ^ L → c > 0` with `0 < r ≤ 1`, then `(10 / L) * log₁₀ (1 + eta L) → 0`. -/
theorem tendsto_ten_div_mul_logb_zero_of_le_one {eta : ℕ → ℝ} {r c : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c)
    (heta : Filter.Tendsto (fun L : ℕ ↦ eta L / r ^ L) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun L : ℕ ↦ (10 / (L : ℝ)) * Real.logb 10 (1 + eta L))
      Filter.atTop (nhds 0) := by
  have hev_gt : ∀ᶠ L : ℕ in Filter.atTop, 0 < eta L / r ^ L := heta.eventually (lt_mem_nhds hc)
  have hev_lt : ∀ᶠ L : ℕ in Filter.atTop, eta L / r ^ L < c + 1 :=
    heta.eventually (gt_mem_nhds (by linarith))
  have hupper : Filter.Tendsto (fun L : ℕ ↦ (10 / (L : ℝ)) * Real.logb 10 (c + 2))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_natCast_div_atTop_nhds_zero 10).mul
      (tendsto_const_nhds (x := Real.logb 10 (c + 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hev_gt] with L hq_pos
    have hrL_pos : 0 < r ^ L := pow_pos hr0 L
    have heta_pos : 0 < eta L := by
      have := mul_pos hq_pos hrL_pos; rwa [div_mul_cancel₀ _ hrL_pos.ne'] at this
    have hlog_nonneg : 0 ≤ Real.logb 10 (1 + eta L) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  · filter_upwards [hev_gt, hev_lt] with L hq_pos hq_lt
    have hrL_pos : 0 < r ^ L := pow_pos hr0 L
    have hrL_le : r ^ L ≤ 1 := pow_le_one₀ hr0.le hr1
    have heta_pos : 0 < eta L := by
      have := mul_pos hq_pos hrL_pos; rwa [div_mul_cancel₀ _ hrL_pos.ne'] at this
    have heta_le : eta L ≤ c + 1 := by
      calc eta L = (eta L / r ^ L) * r ^ L := (div_mul_cancel₀ _ hrL_pos.ne').symm
        _ ≤ (c + 1) * 1 := mul_le_mul hq_lt.le hrL_le hrL_pos.le (by linarith)
        _ = c + 1 := mul_one _
    have hlog_le : Real.logb 10 (1 + eta L) ≤ Real.logb 10 (c + 2) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by norm_num))
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-! ### Positivity and Monotonicity of the Alternating Combinatorial Sum -/

private noncomputable def altHarmonicSum (m r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) / ((i : ℝ) ^ r)

private lemma altHarmonicSum_zero_left (r : ℕ) : altHarmonicSum 0 r = 0 := by
  simp [altHarmonicSum]

private lemma altHarmonicSum_zero_right {m : ℕ} (hm : 1 ≤ m) : altHarmonicSum m 0 = 1 := by
  have hbin : (0 : ℝ) = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) m
    rw [neg_add_cancel, zero_pow (by omega : m ≠ 0)] at h
    simpa only [one_pow, mul_one] using h
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 1)] at hbin
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
  rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hIco] at hbin
  have hneg : ∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) =
      -(∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ i * (Nat.choose m i : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  rw [altHarmonicSum]
  simp only [pow_zero, div_one]
  linarith

private lemma altHarmonicSum_succ_left (m r : ℕ) :
    altHarmonicSum (m + 1) (r + 1) =
      altHarmonicSum m (r + 1) + altHarmonicSum (m + 1) r / ((m : ℝ) + 1) := by
  have hm_ext : altHarmonicSum m (r + 1) =
      ∑ i ∈ Finset.Icc 1 (m + 1),
        (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) / ((i : ℝ) ^ (r + 1)) := by
    rw [altHarmonicSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero, zero_div, add_zero]
  have hrhs : altHarmonicSum (m + 1) r / ((m : ℝ) + 1) =
      ∑ i ∈ Finset.Icc 1 (m + 1),
        ((-1 : ℝ) ^ (i + 1) * (Nat.choose (m + 1) i : ℝ) / ((i : ℝ) ^ r)) / ((m : ℝ) + 1) := by
    rw [altHarmonicSum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv _ _).symm
  have hsub : altHarmonicSum (m + 1) (r + 1) - altHarmonicSum m (r + 1) =
      altHarmonicSum (m + 1) r / ((m : ℝ) + 1) := by
    rw [hm_ext, hrhs, altHarmonicSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hchoose_sub : (Nat.choose (m + 1) i : ℝ) - (Nat.choose m i : ℝ) =
        (Nat.choose m (i - 1) : ℝ) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
      rw [Nat.choose_succ_succ, Nat.add_sub_cancel]; push_cast; ring
    have habs : ((m : ℝ) + 1) * (Nat.choose m (i - 1) : ℝ) =
        (i : ℝ) * (Nat.choose (m + 1) i : ℝ) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
      have hnat : (m + 1) * Nat.choose m j = (j + 1) * Nat.choose (m + 1) (j + 1) := by
        rw [Nat.add_one_mul_choose_eq, mul_comm]
      rw [Nat.add_sub_cancel]
      exact_mod_cast hnat
    have hi0 : (i : ℝ) ≠ 0 := hi_pos.ne'
    have hm0 : (m : ℝ) + 1 ≠ 0 := hm_pos.ne'
    have hir0 : (i : ℝ) ^ r ≠ 0 := pow_ne_zero r hi0
    have hnum : ((-1 : ℝ) ^ (i + 1) * (Nat.choose (m + 1) i : ℝ) -
        (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ)) * ((m : ℝ) + 1) =
        (-1 : ℝ) ^ (i + 1) * (Nat.choose (m + 1) i : ℝ) * (i : ℝ) := by
      linear_combination (-1 : ℝ) ^ (i + 1) * ((m : ℝ) + 1) * hchoose_sub +
        (-1 : ℝ) ^ (i + 1) * habs
    rw [pow_succ (i : ℝ) r, ← sub_div, div_div,
      div_eq_div_iff (mul_ne_zero hir0 hi0) (mul_ne_zero hir0 hm0)]
    linear_combination (i : ℝ) ^ r * hnum
  linarith

private lemma altHarmonicSum_nonneg (m r : ℕ) : 0 ≤ altHarmonicSum m r := by
  induction r generalizing m with
  | zero =>
    rcases m with _ | m
    · rw [altHarmonicSum_zero_left]
    · rw [altHarmonicSum_zero_right (Nat.succ_pos m)]; norm_num
  | succ r ihr =>
    induction m with
    | zero => rw [altHarmonicSum_zero_left]
    | succ m ihm =>
      rw [altHarmonicSum_succ_left]
      exact add_nonneg ihm (div_nonneg (ihr (m + 1)) (by positivity))

private lemma altHarmonicSum_pos {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : 0 < altHarmonicSum m r := by
  induction r generalizing m with
  | zero => rw [altHarmonicSum_zero_right hm]; exact zero_lt_one
  | succ r ihr =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    rw [altHarmonicSum_succ_left]
    exact add_pos_of_nonneg_of_pos (altHarmonicSum_nonneg m' (r + 1))
      (div_pos (ihr (Nat.succ_pos m')) (by positivity))

private lemma alternating_sum_eq_sum_altHarmonicSum {m L : ℕ} (hL : 1 ≤ L) (a : ℝ) :
    (∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) *
        (a * (i : ℝ) + 1) ^ (L - 1) / ((i : ℝ) ^ L)) =
      ∑ k ∈ Finset.range L, (Nat.choose (L - 1) k : ℝ) * a ^ k * altHarmonicSum m (L - k) := by
  have h1 : ∀ i ∈ Finset.Icc 1 m,
      (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) * (a * (i : ℝ) + 1) ^ (L - 1) / ((i : ℝ) ^ L) =
        ∑ k ∈ Finset.range L,
          (Nat.choose (L - 1) k : ℝ) * a ^ k *
            ((-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) / ((i : ℝ) ^ (L - k))) := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hbin : (a * (i : ℝ) + 1) ^ (L - 1) =
        ∑ k ∈ Finset.range L, (a * (i : ℝ)) ^ k * (Nat.choose (L - 1) k : ℝ) := by
      have h := add_pow (a * (i : ℝ)) (1 : ℝ) (L - 1)
      rw [Nat.sub_add_cancel hL] at h
      simpa only [one_pow, mul_one] using h
    rw [hbin, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL : k ≤ L := le_of_lt (Finset.mem_range.mp hk)
    have hpow : (i : ℝ) ^ L = (i : ℝ) ^ k * (i : ℝ) ^ (L - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkL]
    rw [mul_pow, hpow]
    have hik : (i : ℝ) ^ k ≠ 0 := pow_ne_zero k hi_pos.ne'
    have hiLk : (i : ℝ) ^ (L - k) ≠ 0 := pow_ne_zero (L - k) hi_pos.ne'
    field_simp [hik, hiLk]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, altHarmonicSum]

/-- The alternating combinatorial sum
$\sum_{i=1}^m (-1)^{i+1} \binom{m}{i} (a i + 1)^{L-1} / i^L$ is strictly positive whenever
$m \ge 1$, $L \ge 1$, and $a \ge 0$. -/
theorem alternating_sum_pos {m L : ℕ} {a : ℝ} (hm : 1 ≤ m) (hL : 1 ≤ L) (ha : 0 ≤ a) :
    0 < ∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) *
      (a * (i : ℝ) + 1) ^ (L - 1) / ((i : ℝ) ^ L) := by
  rw [alternating_sum_eq_sum_altHarmonicSum hL a]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr hL, ?_⟩
  · have hpos := altHarmonicSum_pos hm (L - k)
    have hc : (0 : ℝ) ≤ (Nat.choose (L - 1) k : ℝ) := Nat.cast_nonneg _
    positivity
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
    exact altHarmonicSum_pos hm L

/-- The alternating combinatorial sum
$\sum_{i=1}^m (-1)^{i+1} \binom{m}{i} (a i + 1)^{L-1} / i^L$ is monotone increasing in $a \ge 0$
whenever $m \ge 1$ and $L \ge 1$. -/
theorem alternating_sum_le_of_le {m L : ℕ} {a b : ℝ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) *
        (a * (i : ℝ) + 1) ^ (L - 1) / ((i : ℝ) ^ L)) ≤
      ∑ i ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (i + 1) * (Nat.choose m i : ℝ) *
        (b * (i : ℝ) + 1) ^ (L - 1) / ((i : ℝ) ^ L) := by
  rw [alternating_sum_eq_sum_altHarmonicSum hL a, alternating_sum_eq_sum_altHarmonicSum hL b]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpow : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
  have hc : (0 : ℝ) ≤ (Nat.choose (L - 1) k : ℝ) := Nat.cast_nonneg _
  have halt : 0 ≤ altHarmonicSum m (L - k) := (altHarmonicSum_pos hm (L - k)).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) halt

/-! ### Subsection IV-A: Asymptotic Analysis under Perfect CSI ($\epsilon^2 = 0$) -/

/-- Combinatorial sum $\omega = \sum_{i=1}^{N-K} (-1)^{i+1} \binom{N-K}{i} (1 + i)^{L-1} / i^L$
governing the high-SNR index error contribution of the GD receiver under perfect CSI. -/
noncomputable def omegaLowerParam (N K L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (N - K),
    (-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (1 + (i : ℝ)) ^ (L - 1) / ((i : ℝ) ^ L)

/-- Definitional expansion of `omegaLowerParam`. -/
theorem omegaLowerParam_def (N K L : ℕ) :
    omegaLowerParam N K L = ∑ i ∈ Finset.Icc 1 (N - K),
      (-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (1 + (i : ℝ)) ^ (L - 1) / ((i : ℝ) ^ L) :=
  by rfl

/-- When $K < N$ and $L \ge 1$, the combinatorial sum $\omega$ is strictly positive. -/
theorem omegaLowerParam_pos {N K L : ℕ} (hKN : K < N) (hL : 1 ≤ L) :
    0 < omegaLowerParam N K L := by
  rw [omegaLowerParam_def]
  have h := alternating_sum_pos (m := N - K) (L := L) (a := 1)
    (Nat.sub_pos_of_lt hKN) hL zero_le_one
  refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- High-SNR asymptotic BER expression $\Upsilon (\xi \Omega / (6 \rho^L)) \gamma_0^{-L}$ for the
post-combining ML receiver under perfect CSI ($\epsilon^2 = 0$). -/
noncomputable def asympBerMlPerfect (N K M L : ℕ) (gamma0 : ℝ) : ℝ :=
  upsilonParam N K M L * (xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)) * (1 / gamma0 ^ L)

/-- High-SNR asymptotic BER expression
$\Upsilon ((\eta p_1 + m)\omega + \xi \Omega / (6 \rho^L)) \gamma_0^{-L}$ for the post-combining GD
receiver under perfect CSI ($\epsilon^2 = 0$). -/
noncomputable def asympBerGdPerfect (N K M L : ℕ) (gamma0 : ℝ) : ℝ :=
  upsilonParam N K M L *
    ((etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * omegaLowerParam N K L +
      xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)) * (1 / gamma0 ^ L)

/-- Definitional expansion of `asympBerMlPerfect`. -/
theorem asympBerMlPerfect_def (N K M L : ℕ) (gamma0 : ℝ) :
    asympBerMlPerfect N K M L gamma0 = upsilonParam N K M L *
      (xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)) * (1 / gamma0 ^ L) := by rfl

/-- Definitional expansion of `asympBerGdPerfect`. -/
theorem asympBerGdPerfect_def (N K M L : ℕ) (gamma0 : ℝ) :
    asympBerGdPerfect N K M L gamma0 = upsilonParam N K M L *
      ((etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * omegaLowerParam N K L +
        xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)) * (1 / gamma0 ^ L) := by rfl

/-- The perfect-CSI asymptotic ML BER is strictly positive for $N \ge 1$, $K \ge 1$, $M \ge 2$,
and $\gamma_0 > 0$. -/
theorem asympBerMlPerfect_pos {N K M L : ℕ} {gamma0 : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hg : 0 < gamma0) :
    0 < asympBerMlPerfect N K M L gamma0 := by
  rw [asympBerMlPerfect_def]
  have hups := upsilonParam_pos (L := L) hN hK hM
  have hxi := xiParam_pos M
  have homega := omegaCapParam_pos L
  have hrho := rhoParam_pos hM
  positivity

private lemma eta_mul_indexBits_add_modBits_pos {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ) := by
  have hp1 : (0 : ℝ) < (indexBits N K : ℝ) := by exact_mod_cast indexBits_pos hK hKN
  have hm : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
  have heta : 0 < etaParam N := etaParam_pos N; positivity

/-- Under perfect CSI with $1 \le K < N$, $M \ge 2$, $L \ge 1$, and $\gamma_0 > 0$, the asymptotic
ML BER is strictly lower than the asymptotic GD BER. -/
theorem asympBerMlPerfect_lt_asympBerGdPerfect {N K M L : ℕ} {gamma0 : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    asympBerMlPerfect N K M L gamma0 < asympBerGdPerfect N K M L gamma0 := by
  rw [asympBerMlPerfect_def, asympBerGdPerfect_def]
  have hups := upsilonParam_pos (L := L) (by omega : 1 ≤ N) hK hM
  have hbits := eta_mul_indexBits_add_modBits_pos hK hKN hM
  have hom := omegaLowerParam_pos hKN hL
  have hgL : (0 : ℝ) < 1 / gamma0 ^ L := by positivity
  refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hups) hgL
  linarith [mul_pos hbits hom]

/-- Under perfect CSI ($\epsilon^2 = 0$), the scaled ML bit error rate
$\gamma_0^L P_{b_1}(0, \bar{\gamma})$ converges as $\gamma_0 \to \infty$ to the diversity-order-$L$
asymptotic coefficient $\Upsilon (\xi \Omega / (6 \rho^L))$. -/
theorem tendsto_mul_pow_berMl_perfect_atTop {N K M L : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    Filter.Tendsto (fun gamma0 : ℝ ↦ gamma0 ^ L * berMl N K M L 0 (activeSnr N K gamma0))
      Filter.atTop
      (nhds (upsilonParam N K M L * (xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)))) := by
  simpa using tendsto_mul_pow_berMl_of_eps_tendsto (N := N) (K := K) (M := M) (L := L)
    (eps := fun _ ↦ 0) (eInf := 0) hN hK hM hL le_rfl tendsto_const_nhds (by simp)

/-- Under perfect CSI ($\epsilon^2 = 0$), the scaled GD bit error rate
$\gamma_0^L P_{b_2}(0, \bar{\gamma})$ converges as $\gamma_0 \to \infty$ to the diversity-order-$L$
asymptotic coefficient $\Upsilon ((\eta p_1 + m)\omega + \xi \Omega / (6 \rho^L))$. -/
theorem tendsto_mul_pow_berGd_perfect_atTop {N K M L : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    Filter.Tendsto (fun gamma0 : ℝ ↦ gamma0 ^ L * berGd N K M L 0 (activeSnr N K gamma0))
      Filter.atTop
      (nhds (upsilonParam N K M L *
        ((etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * omegaLowerParam N K L +
          xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)))) := by
  have h := tendsto_mul_pow_berGd_of_eps_tendsto (N := N) (K := K) (M := M) (L := L)
    (eps := fun _ ↦ 0) (eInf := 0) hN hK hM hL le_rfl tendsto_const_nhds (by simp)
  convert h using 2; rw [omegaLowerParam_def]; simp [add_comm]

/-- Relative BER excess ratio $\eta_1 = 6 (\eta p_1 + m) \omega \rho^L / (\xi \Omega)$ between the
GD and ML receivers at high SNR under perfect CSI. -/
noncomputable def eta1Param (N K M L : ℕ) : ℝ :=
  6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * omegaLowerParam N K L *
    rhoParam M ^ L / (xiParam M * omegaCapParam L)

/-- Definitional expansion of `eta1Param`. -/
theorem eta1Param_def (N K M L : ℕ) :
    eta1Param N K M L = 6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
      omegaLowerParam N K L * rhoParam M ^ L / (xiParam M * omegaCapParam L) := by rfl

/-- When $1 \le K < N$, $M \ge 2$, and $L \ge 1$, the BER excess ratio $\eta_1$ is positive. -/
theorem eta1Param_pos {N K M L : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    0 < eta1Param N K M L := by
  rw [eta1Param_def]
  have hbits := eta_mul_indexBits_add_modBits_pos hK hKN hM
  have hom := omegaLowerParam_pos hKN hL
  have hrho := rhoParam_pos hM
  have hxi := xiParam_pos M
  have hOm := omegaCapParam_pos L
  positivity

/-- High-SNR coding gain $\Delta_1 = (10 / L) \log_{10} (1 + \eta_1)$ (in dB) under perfect CSI. -/
noncomputable def delta1CodingGain (N K M L : ℕ) : ℝ :=
  (10 / (L : ℝ)) * Real.logb 10 (1 + eta1Param N K M L)

/-- Definitional expansion of `delta1CodingGain`. -/
theorem delta1CodingGain_def (N K M L : ℕ) :
    delta1CodingGain N K M L = (10 / (L : ℝ)) * Real.logb 10 (1 + eta1Param N K M L) := by rfl

/-- The ratio of the perfect-CSI asymptotic GD and ML bit error rates equals $1 + \eta_1$. -/
theorem asympBerGdPerfect_div_asympBerMlPerfect_eq {N K M L : ℕ} {gamma0 : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hg : 0 < gamma0) :
    asympBerGdPerfect N K M L gamma0 / asympBerMlPerfect N K M L gamma0 =
      1 + eta1Param N K M L := by
  rw [asympBerGdPerfect_def, asympBerMlPerfect_def, eta1Param_def]
  have hups : upsilonParam N K M L ≠ 0 := (upsilonParam_pos hN hK hM).ne'
  have hxi : xiParam M ≠ 0 := (xiParam_pos M).ne'
  have homega : omegaCapParam L ≠ 0 := (omegaCapParam_pos L).ne'
  have hrho : rhoParam M ^ L ≠ 0 := pow_ne_zero L (rhoParam_pos hM).ne'
  have hgL : gamma0 ^ L ≠ 0 := pow_ne_zero L hg.ne'
  field_simp [hups, hxi, homega, hrho, hgL]; ring

/-- The coding gain $\Delta_1$ equals $10 \log_{10}((P_{b_2} / P_{b_1})^{1/L})$ for the
perfect-CSI asymptotic BER expressions. -/
theorem delta1CodingGain_eq_logb_rpow {N K M L : ℕ} {gamma0 : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    delta1CodingGain N K M L =
      10 * Real.logb 10
        ((asympBerGdPerfect N K M L gamma0 / asympBerMlPerfect N K M L gamma0) ^ ((L : ℝ)⁻¹)) := by
  rw [asympBerGdPerfect_div_asympBerMlPerfect_eq (by omega) hK hM hg, delta1CodingGain_def]
  have hpos : 0 < 1 + eta1Param N K M L := by linarith [eta1Param_pos hK hKN hM hL]
  rw [Real.logb, Real.logb, Real.log_rpow hpos]
  ring

/-! ### Large-$L$ Approximations and Theorem 1 -/

/-- Large-$L$ leading-term approximation $\omega \approx (N - K) 2^{L-1}$ of $\omega$. -/
def omegaLowerApprox (N K L : ℕ) : ℝ := ((N : ℝ) - (K : ℝ)) * (2 : ℝ) ^ (L - 1)

/-- Large-$L$ prefactor $\beta_1 = 3 (\eta p_1 + m)(N - K) / (\xi \Omega)$ in
$\eta_1 \approx \beta_1 \lambda_1^L$. -/
noncomputable def beta1Param (N K M L : ℕ) : ℝ :=
  3 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * ((N : ℝ) - (K : ℝ)) /
    (xiParam M * omegaCapParam L)

/-- Base ratio $\lambda_1 = 2 \rho = 2 \sin^2(\pi / M)$ under perfect CSI. -/
noncomputable def lambda1Param (M : ℕ) : ℝ := 2 * rhoParam M

/-- Large-$L$ leading-term approximation $\beta_1 \lambda_1^L$ of $\eta_1$. -/
noncomputable def eta1Approx (N K M L : ℕ) : ℝ := beta1Param N K M L * lambda1Param M ^ L

/-- Leading-term coding gain $(10 / L) \log_{10}(1 + \beta_1 \lambda_1^L)$ under perfect CSI. -/
noncomputable def delta1Approx (N K M L : ℕ) : ℝ :=
  (10 / (L : ℝ)) * Real.logb 10 (1 + eta1Approx N K M L)

/-- Definitional expansion of `omegaLowerApprox`. -/
theorem omegaLowerApprox_def (N K L : ℕ) :
    omegaLowerApprox N K L = ((N : ℝ) - (K : ℝ)) * (2 : ℝ) ^ (L - 1) := by rfl

/-- Definitional expansion of `beta1Param`. -/
theorem beta1Param_def (N K M L : ℕ) :
    beta1Param N K M L = 3 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
      ((N : ℝ) - (K : ℝ)) / (xiParam M * omegaCapParam L) := by rfl

/-- Definitional expansion of `lambda1Param`. -/
theorem lambda1Param_def (M : ℕ) : lambda1Param M = 2 * rhoParam M := by rfl

/-- Definitional expansion of `eta1Approx`. -/
theorem eta1Approx_def (N K M L : ℕ) :
    eta1Approx N K M L = beta1Param N K M L * lambda1Param M ^ L := by rfl

/-- Definitional expansion of `delta1Approx`. -/
theorem delta1Approx_def (N K M L : ℕ) :
    delta1Approx N K M L = (10 / (L : ℝ)) * Real.logb 10 (1 + eta1Approx N K M L) := by rfl

/-- Because $\Omega(L) = 1 + 3^{L+1} / 4^L$ strictly decreases with $L$, the prefactor
$\beta_1(L) = 3(\eta p_1 + m)(N - K) / (\xi \Omega(L))$ is strictly increasing in $L$ for
$1 \le K < N$ and $M \ge 2$. -/
theorem beta1Param_strictMono {N K M : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    StrictMono (beta1Param N K M) := by
  intro a b hab
  rw [beta1Param_def, beta1Param_def]
  have hbits := eta_mul_indexBits_add_modBits_pos hK hKN hM
  have hNK : (0 : ℝ) < (N : ℝ) - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hKN)
  have hxi := xiParam_pos M
  have hOm_b := omegaCapParam_pos b
  have hOm_lt : omegaCapParam b < omegaCapParam a := omegaCapParam_strictAnti hab
  exact div_lt_div_of_pos_left (by positivity) (mul_pos hxi hOm_b)
    (mul_lt_mul_of_pos_left hOm_lt hxi)

/-- Concrete monotonicity witness at $(N, K, M) = (4, 2, 4)$ confirming
$\beta_1(1) < \beta_1(2)$. -/
theorem beta1Param_lt_succ_example : beta1Param 4 2 4 1 < beta1Param 4 2 4 2 :=
  beta1Param_strictMono (by decide) (by decide) (by decide) (by decide)

/-- As $L \to \infty$, the ratio of $\omega$ to $(N - K) 2^{L-1}$ converges to $1$. -/
theorem tendsto_omegaLowerParam_div_omegaLowerApprox_atTop {N K : ℕ} (hKN : K < N) :
    Filter.Tendsto (fun L : ℕ ↦ omegaLowerParam N K L / omegaLowerApprox N K L)
      Filter.atTop (nhds 1) := by
  refine (tendsto_alternating_sum_div_leading_atTop (Nat.sub_pos_of_lt hKN) zero_lt_one).congr
    (fun L ↦ ?_)
  rw [omegaLowerParam_def, omegaLowerApprox_def, Nat.cast_sub hKN.le]
  congr 1; · exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  · ring

/-- When $1 \le K < N$ and $M \ge 2$, $\eta_1 / (\beta_1 \lambda_1^L) \to 1$ as $L \to \infty$. -/
theorem tendsto_eta1Param_div_eta1Approx_atTop {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta1Param N K M L / eta1Approx N K M L)
      Filter.atTop (nhds 1) := by
  refine (tendsto_omegaLowerParam_div_omegaLowerApprox_atTop hKN).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  rw [eta1Param_def, eta1Approx_def, beta1Param_def, lambda1Param_def, omegaLowerApprox_def]
  have h2L : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hL]
  rw [mul_pow, h2L]
  have hbits : etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ) ≠ 0 :=
    (eta_mul_indexBits_add_modBits_pos hK hKN hM).ne'
  have hNK : (N : ℝ) - (K : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hKN.ne')
  have hxi : xiParam M ≠ 0 := (xiParam_pos M).ne'
  have homega : omegaCapParam L ≠ 0 := (omegaCapParam_pos L).ne'
  have hrho : rhoParam M ^ L ≠ 0 := pow_ne_zero L (rhoParam_pos hM).ne'
  have h2pow : (2 : ℝ) ^ (L - 1) ≠ 0 := by positivity
  field_simp [hbits, hNK, hxi, homega, hrho, h2pow]; ring

private lemma beta1Param_pos {N K M : ℕ} (L : ℕ) (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < beta1Param N K M L := by
  rw [beta1Param_def]
  have hbits := eta_mul_indexBits_add_modBits_pos hK hKN hM
  have hNK : (0 : ℝ) < (N : ℝ) - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hKN)
  have hxi := xiParam_pos M; have homega := omegaCapParam_pos L; positivity

private lemma beta1_limit_pos {N K M : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < 3 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
      ((N : ℝ) - (K : ℝ)) / xiParam M := by
  have hbits := eta_mul_indexBits_add_modBits_pos hK hKN hM
  have hNK : (0 : ℝ) < (N : ℝ) - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hKN)
  have hxi := xiParam_pos M; positivity

private lemma tendsto_beta1Param_atTop {N K M : ℕ} :
    Filter.Tendsto (fun L : ℕ ↦ beta1Param N K M L) Filter.atTop
      (nhds (3 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
        ((N : ℝ) - (K : ℝ)) / xiParam M)) := by
  have h1 : Filter.Tendsto (fun L : ℕ ↦ xiParam M * omegaCapParam L) Filter.atTop
      (nhds (xiParam M * 1)) := tendsto_const_nhds.mul tendsto_omegaCapParam_atTop_nhds_one
  have h2 : Filter.Tendsto (fun L : ℕ ↦ beta1Param N K M L) Filter.atTop
      (nhds (3 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
        ((N : ℝ) - (K : ℝ)) / (xiParam M * 1))) :=
    Filter.Tendsto.div tendsto_const_nhds h1 (by simp [(xiParam_pos M).ne'])
  simpa using h2

private lemma tendsto_eta1Approx_div_lambda1_pow (N K M : ℕ) (hM : 2 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta1Approx N K M L / lambda1Param M ^ L) Filter.atTop
      (nhds (3 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
        ((N : ℝ) - (K : ℝ)) / xiParam M)) := by
  have hlam : 0 < lambda1Param M := by
    rw [lambda1Param_def]; exact mul_pos zero_lt_two (rhoParam_pos hM)
  refine tendsto_beta1Param_atTop.congr (fun L ↦ ?_)
  rw [eta1Approx_def, mul_div_cancel_right₀ _ (pow_ne_zero L hlam.ne')]

/-- For BPSK ($M = 2$) under perfect CSI with $1 \le K < N$, the leading-term coding gain
$\Delta_1 \approx (10 / L) \log_{10}(1 + \beta_1 \lambda_1^L)$ converges as $L \to \infty$ to
$10 \log_{10} 2$. -/
theorem theorem1_bpsk_approx_tendsto {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    Filter.Tendsto (fun L : ℕ ↦ delta1Approx N K 2 L)
      Filter.atTop (nhds (10 * Real.logb 10 2)) := by
  have hlam : lambda1Param 2 = 2 := by rw [lambda1Param_def, rhoParam_two, mul_one]
  have hquot := tendsto_eta1Approx_div_lambda1_pow N K 2 (by decide); rw [hlam] at hquot
  exact tendsto_ten_div_mul_logb_of_div_pow_tendsto (by norm_num)
    (beta1_limit_pos hK hKN (by decide)) hquot

/-- For BPSK ($M = 2$) under perfect CSI with $1 \le K < N$, the exact coding gain
$\Delta_1 = (10 / L) \log_{10}(1 + \eta_1)$ converges as $L \to \infty$ to $10 \log_{10} 2$. -/
theorem theorem1_bpsk_coding_gain_tendsto {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    Filter.Tendsto (fun L : ℕ ↦ delta1CodingGain N K 2 L)
      Filter.atTop (nhds (10 * Real.logb 10 2)) := by
  have hlam : lambda1Param 2 = 2 := by rw [lambda1Param_def, rhoParam_two, mul_one]
  have hquot := tendsto_div_pow_of_div_tendsto_one
    (tendsto_eta1Param_div_eta1Approx_atTop hK hKN (by decide))
    (tendsto_eta1Approx_div_lambda1_pow N K 2 (by decide))
    (fun L ↦ by
      rw [eta1Approx_def, hlam]
      exact mul_ne_zero (beta1Param_pos L hK hKN (by decide)).ne' (by positivity))
  rw [hlam] at hquot
  exact tendsto_ten_div_mul_logb_of_div_pow_tendsto (by norm_num)
    (beta1_limit_pos hK hKN (by decide)) hquot

/-- Certified numerical bounds $3 < 10 \log_{10} 2 < 3.02$ for the BPSK large-$L$ coding gain
limit. -/
theorem ten_mul_logb_two_bounds :
    3 < 10 * Real.logb 10 2 ∧ 10 * Real.logb 10 2 < 302 / 100 := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlow : Real.log ((10 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 10) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hpow500 : (2 : ℝ) ^ 500 < (10 : ℝ) ^ 151 := by
    have h1 : (2 : ℝ) ^ 50 < (1126 / 1000 : ℝ) * (10 : ℝ) ^ 15 := by norm_num
    have h2 : (1126 / 1000 : ℝ) ^ 10 < 10 := by norm_num
    have h3 : ((2 : ℝ) ^ 50) ^ 10 < ((1126 / 1000 : ℝ) * (10 : ℝ) ^ 15) ^ 10 :=
      pow_lt_pow_left₀ h1 (by positivity) (by decide)
    calc (2 : ℝ) ^ 500 = ((2 : ℝ) ^ 50) ^ 10 := by rw [← pow_mul]
      _ < ((1126 / 1000 : ℝ) * (10 : ℝ) ^ 15) ^ 10 := h3
      _ = (1126 / 1000 : ℝ) ^ 10 * (10 : ℝ) ^ 150 := by rw [mul_pow, ← pow_mul]
      _ < 10 * (10 : ℝ) ^ 150 := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (10 : ℝ) ^ 151 := by ring
  have hhigh : Real.log ((2 : ℝ) ^ 500) < Real.log ((10 : ℝ) ^ 151) :=
    Real.log_lt_log (by positivity) hpow500
  simp only [Real.log_pow, Nat.cast_ofNat] at hlow hhigh
  rw [Real.logb]
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', lt_div_iff₀ hlog10]; linarith
  · rw [mul_div_assoc', div_lt_iff₀ hlog10]; linarith

/-- For modulation order $M \ge 4$, $\lambda_1 = 2 \sin^2(\pi / M)$ satisfies
$0 < \lambda_1 \le 1$. -/
theorem lambda1Param_le_one_of_ge_four {M : ℕ} (hM : 4 ≤ M) :
    0 < lambda1Param M ∧ lambda1Param M ≤ 1 := by
  refine ⟨by rw [lambda1Param_def]; exact mul_pos zero_lt_two (rhoParam_pos (by omega)), ?_⟩
  rw [lambda1Param_def]
  have hle : rhoParam M ≤ rhoParam 4 := rhoParam_antitoneOn (by simp) (by simp; omega) hM
  rw [rhoParam_four] at hle; linarith

/-- For $M \ge 4$ under perfect CSI with $1 \le K < N$, the leading-term coding gain
$(10 / L) \log_{10}(1 + \beta_1 \lambda_1^L)$ converges to $0$ as $L \to \infty$. -/
theorem theorem1_ge_four_approx_tendsto_zero {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 4 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ delta1Approx N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, hlam_le⟩ := lambda1Param_le_one_of_ge_four hM
  exact tendsto_ten_div_mul_logb_zero_of_le_one hlam_pos hlam_le
    (beta1_limit_pos hK hKN (by omega)) (tendsto_eta1Approx_div_lambda1_pow N K M (by omega))

/-- For $M \ge 4$ under perfect CSI with $1 \le K < N$, the exact coding gain
$\Delta_1 = (10 / L) \log_{10}(1 + \eta_1)$ converges to $0$ as $L \to \infty$. -/
theorem theorem1_ge_four_coding_gain_tendsto_zero {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 4 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ delta1CodingGain N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, hlam_le⟩ := lambda1Param_le_one_of_ge_four hM
  have hquot := tendsto_div_pow_of_div_tendsto_one
    (tendsto_eta1Param_div_eta1Approx_atTop hK hKN (by omega : 2 ≤ M))
    (tendsto_eta1Approx_div_lambda1_pow N K M (by omega : 2 ≤ M))
    (fun L ↦ by
      rw [eta1Approx_def]
      exact mul_ne_zero (beta1Param_pos L hK hKN (by omega : 2 ≤ M)).ne'
        (pow_ne_zero L hlam_pos.ne'))
  exact tendsto_ten_div_mul_logb_zero_of_le_one hlam_pos hlam_le
    (beta1_limit_pos hK hKN (by omega : 2 ≤ M)) hquot

/-- For modulation order $M \ge 8$, $\lambda_1 \le 2 \sin^2(\pi / 8) < 3 / 10$. -/
theorem theorem1_ge_eight_lambda1_bound {M : ℕ} (hM : 8 ≤ M) :
    lambda1Param M ≤ 2 * Real.sin (Real.pi / 8) ^ 2 ∧
      2 * Real.sin (Real.pi / 8) ^ 2 < 3 / 10 := by
  refine ⟨?_, ?_⟩
  · rw [lambda1Param_def]
    have hle : rhoParam M ≤ rhoParam 8 := rhoParam_antitoneOn (by simp) (by simp; omega) hM
    have h8 : rhoParam 8 = Real.sin (Real.pi / 8) ^ 2 := by rw [rhoParam_def, Nat.cast_ofNat]
    linarith
  · have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
      have hangle : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
      rw [hangle, Real.cos_two_mul, Real.sin_sq]; ring
    rw [Real.cos_pi_div_four] at hcos
    have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- For $M \ge 8$ under perfect CSI, $\beta_1 \lambda_1^L \to 0$ as $L \to \infty$. -/
theorem theorem1_ge_eight_eta1Approx_tendsto_zero {N K M : ℕ} (hM : 8 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta1Approx N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, _⟩ := lambda1Param_le_one_of_ge_four (by omega : 4 ≤ M)
  obtain ⟨hlam_le, hsin_lt⟩ := theorem1_ge_eight_lambda1_bound hM
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le (by linarith)
  simpa [eta1Approx_def] using (tendsto_beta1Param_atTop (N := N) (K := K) (M := M)).mul hpow

/-- For $M \ge 8$ under perfect CSI with $1 \le K < N$, $\eta_1 \to 0$ as $L \to \infty$. -/
theorem theorem1_ge_eight_eta1_tendsto_zero {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 8 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta1Param N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, _⟩ := lambda1Param_le_one_of_ge_four (by omega : 4 ≤ M)
  have hmul := (tendsto_eta1Param_div_eta1Approx_atTop hK hKN (by omega : 2 ≤ M)).mul
    (theorem1_ge_eight_eta1Approx_tendsto_zero (N := N) (K := K) hM)
  rw [mul_zero] at hmul; refine hmul.congr (fun L ↦ div_mul_cancel₀ _ ?_); rw [eta1Approx_def]
  exact mul_ne_zero (beta1Param_pos L hK hKN (by omega : 2 ≤ M)).ne' (pow_ne_zero L hlam_pos.ne')

end Papers.arxiv_2207_14459

end
