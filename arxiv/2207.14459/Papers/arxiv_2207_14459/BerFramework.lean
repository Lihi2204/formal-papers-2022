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

public import Papers.arxiv_2207_14459.SystemModel

/-!
# Generalized BER Framework and Closed-Form BER Expressions for MCIK-OFDM-SC

This module formalizes the generalized bit error rate (BER) framework and closed-form average
symbol error probability (SEP), index error probability (IEP), and BER expressions for
maximum-likelihood (ML) and greedy detector (GD) receivers in multicarrier index keying
orthogonal frequency division multiplexing with selection combining (MCIK-OFDM-SC) under
imperfect channel state information (CSI), from Section III of `arXiv:2207.14459v1`, using
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_14459.etaParam`, `Papers.arxiv_2207_14459.xiParam`,
  `Papers.arxiv_2207_14459.rhoParam`, `Papers.arxiv_2207_14459.psi1Param`,
  `Papers.arxiv_2207_14459.psi1TildeParam`:
  BER and modulation parameters $\eta$, $\xi$, $\rho$, $\Psi_1$, and $\widetilde{\Psi}_1$.
- `Papers.arxiv_2207_14459.generalBer`, `Papers.arxiv_2207_14459.iberApprox`,
  `Papers.arxiv_2207_14459.sberBound`, `Papers.arxiv_2207_14459.generalBerApprox`,
  `Papers.arxiv_2207_14459.generalBer_eq_generalBerApprox`,
  `Papers.arxiv_2207_14459.generalBer_le_generalBerApprox`,
  `Papers.arxiv_2207_14459.generalBerApprox_self_zero_iep`:
  generalized BER framework combining index and symbol error probabilities and its classical OFDM
  specialization at $K = N$.
- `Papers.arxiv_2207_14459.avgSepMpsk`, `Papers.arxiv_2207_14459.avgIepMl`,
  `Papers.arxiv_2207_14459.berMl`, `Papers.arxiv_2207_14459.avgIepGd`,
  `Papers.arxiv_2207_14459.berGd`:
  closed-form average SEP, average IEP, and BER expressions for ML and GD under SC and CSI
  uncertainty.
- `Papers.arxiv_2207_14459.avgSepMpsk_succ_lt`, `Papers.arxiv_2207_14459.avgIepMl_succ_lt`,
  `Papers.arxiv_2207_14459.berMl_succ_lt`:
  strict improvement of average SEP, ML average IEP, and ML BER as the number of receive antennas
  $L$ increases.

## Source correspondence

- Section III (`MCIK_SC.tex`, lines 350–536): `generalBer`, `iberApprox`, `sberBound`,
  `generalBerApprox`,
  Remark 1 (`generalBerApprox_self_zero_iep`), Lemma 1 / `avgSepMpsk`,
  `avgIepMl`, `berMl`, monotonicity in $L$
  (`MCIK_SC.tex`, line 445: `avgSepMpsk_succ_lt`, `avgIepMl_succ_lt`, `berMl_succ_lt`),
  `avgIepGd`, `berGd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14459

/-! ### Section III: Modulation and Index-Error Parameters -/

/-- Index bit mapping factor $\eta$, equal to $2$ when $N = 2$ and $1$ when $N \ne 2$. -/
def etaParam (N : ℕ) : ℝ := if N = 2 then 2 else 1

/-- Definitional expansion of `etaParam`. -/
theorem etaParam_def (N : ℕ) : etaParam N = if N = 2 then 2 else 1 := by rfl

@[simp, grind =]
theorem etaParam_two : etaParam 2 = 2 := by rfl

@[simp, grind =]
theorem etaParam_of_ne_two {N : ℕ} (hN : N ≠ 2) : etaParam N = 1 := by simp [etaParam, hN]

/-- The parameter $\eta$ is strictly positive for every $N$. -/
theorem etaParam_pos (N : ℕ) : 0 < etaParam N := by rw [etaParam_def]; split_ifs <;> norm_num

/-- Nearest-neighbor constellation factor $\xi$, equal to $1$ for BPSK ($M = 2$) and $2$ for
higher-order PSK ($M \ne 2$). -/
def xiParam (M : ℕ) : ℝ := if M = 2 then 1 else 2

/-- Definitional expansion of `xiParam`. -/
theorem xiParam_def (M : ℕ) : xiParam M = if M = 2 then 1 else 2 := by rfl

@[simp, grind =]
theorem xiParam_two : xiParam 2 = 1 := by rfl

@[simp, grind =]
theorem xiParam_of_ne_two {M : ℕ} (hM : M ≠ 2) : xiParam M = 2 := by simp [xiParam, hM]

/-- The parameter $\xi$ is strictly positive for every $M$. -/
theorem xiParam_pos (M : ℕ) : 0 < xiParam M := by rw [xiParam_def]; split_ifs <;> norm_num

/-- Modulation angular parameter $\rho = \sin^2(\pi / M)$ for $M$-ary PSK. -/
noncomputable def rhoParam (M : ℕ) : ℝ := Real.sin (Real.pi / (M : ℝ)) ^ 2

/-- Definitional expansion of `rhoParam`. -/
theorem rhoParam_def (M : ℕ) : rhoParam M = Real.sin (Real.pi / (M : ℝ)) ^ 2 := by rfl

@[simp, grind =]
theorem rhoParam_two : rhoParam 2 = 1 := by rw [rhoParam_def]; norm_num

/-- For QPSK ($M = 4$), $\rho = \sin^2(\pi / 4) = 1 / 2$. -/
theorem rhoParam_four : rhoParam 4 = 1 / 2 := by
  rw [rhoParam_def, Nat.cast_ofNat, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hsq

/-- For $M \ge 2$, $\pi / M \in (0, \pi / 2]$ and $\rho = \sin^2(\pi / M) > 0$. -/
theorem rhoParam_pos {M : ℕ} (hM : 2 ≤ M) : 0 < rhoParam M := by
  rw [rhoParam_def]
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdiv_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMpos
  have hdiv_lt : Real.pi / (M : ℝ) < Real.pi :=
    (div_lt_iff₀ hMpos).mpr (by nlinarith [Real.pi_pos])
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi hdiv_pos hdiv_lt) 2

/-- For every $M$, $\rho = \sin^2(\pi / M) \le 1$. -/
theorem rhoParam_le_one (M : ℕ) : rhoParam M ≤ 1 := Real.sin_sq_le_one (Real.pi / (M : ℝ))

/-- The modulation parameter $\rho(M) = \sin^2(\pi / M)$ is antitone for $M \ge 2$. -/
theorem rhoParam_antitoneOn : AntitoneOn rhoParam (Set.Ici 2) := by
  intro M1 hM1 M2 hM2 h12
  rw [Set.mem_Ici] at hM1 hM2
  rw [rhoParam_def, rhoParam_def]
  have hM1_real : (2 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1
  have h12_real : (M1 : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast h12
  have hM1_pos : (0 : ℝ) < (M1 : ℝ) := by linarith
  have hM2_pos : (0 : ℝ) < (M2 : ℝ) := by linarith
  have h_angle_le : Real.pi / (M2 : ℝ) ≤ Real.pi / (M1 : ℝ) :=
    div_le_div_of_nonneg_left Real.pi_pos.le hM1_pos h12_real
  have h_angle_pos : 0 < Real.pi / (M2 : ℝ) := div_pos Real.pi_pos hM2_pos
  have h_angle_lt_pi : Real.pi / (M2 : ℝ) < Real.pi :=
    (div_lt_iff₀ hM2_pos).mpr (by nlinarith [Real.pi_pos])
  have h_angle_le_pi2 : Real.pi / (M1 : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM1_real
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (M2 : ℝ)) :=
    (Real.sin_pos_of_pos_of_lt_pi h_angle_pos h_angle_lt_pi).le
  have hsin_le : Real.sin (Real.pi / (M2 : ℝ)) ≤ Real.sin (Real.pi / (M1 : ℝ)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h_angle_le_pi2 h_angle_le
  exact pow_le_pow_left₀ hsin_nonneg hsin_le 2

/-- Pairwise index error count parameter $\Psi_1 = K(N - K)$. -/
def psi1Param (N K : ℕ) : ℝ := (K : ℝ) * ((N : ℝ) - (K : ℝ))

/-- Definitional expansion of `psi1Param`. -/
theorem psi1Param_def (N K : ℕ) : psi1Param N K = (K : ℝ) * ((N : ℝ) - (K : ℝ)) := by rfl

@[simp, grind =]
theorem psi1Param_self (N : ℕ) : psi1Param N N = 0 := by simp [psi1Param]

/-- For $1 \le K < N$, the parameter $\Psi_1 = K(N - K)$ is strictly positive. -/
theorem psi1Param_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) : 0 < psi1Param N K := by
  rw [psi1Param_def]
  have hK_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKN_real : (K : ℝ) < (N : ℝ) := by exact_mod_cast hKN
  exact mul_pos hK_real (sub_pos.mpr hKN_real)

/-- Weighted index error parameter $\widetilde{\Psi}_1 = \Psi_1 (\eta p_1 + m)$. -/
def psi1TildeParam (N K M : ℕ) : ℝ :=
  psi1Param N K * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ))

/-- Definitional expansion of `psi1TildeParam`. -/
theorem psi1TildeParam_def (N K M : ℕ) :
    psi1TildeParam N K M =
      psi1Param N K * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) := by rfl

@[simp, grind =]
theorem psi1TildeParam_self (N M : ℕ) : psi1TildeParam N N M = 0 := by simp [psi1TildeParam]

/-- For $1 \le K < N$ and $M \ge 2$, the parameter $\widetilde{\Psi}_1$ is strictly positive. -/
theorem psi1TildeParam_pos {N K M : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < psi1TildeParam N K M := by
  rw [psi1TildeParam_def]
  apply mul_pos (psi1Param_pos hK hKN)
  have heta : 0 < etaParam N := etaParam_pos N
  have hp1 : (0 : ℝ) ≤ (indexBits N K : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
  linarith [mul_nonneg heta.le hp1]

/-! ### Generalized BER Framework -/

/-- Total bit error rate $P_b = (p_1 P_1 + p_2 P_2) / (p_1 + p_2)$ expressed in terms of the
index bit error rate $P_1$ and symbol bit error rate $P_2$. -/
noncomputable def generalBer (N K M : ℕ) (P1 P2 : ℝ) : ℝ :=
  ((indexBits N K : ℝ) * P1 + (symbolBits K M : ℝ) * P2) / (totalBits N K M : ℝ)

/-- Index bit error rate expression $P_1 = \eta \overline{P}_I / 2$ in terms of the average
index error probability $\overline{P}_I$. -/
noncomputable def iberApprox (N : ℕ) (avgPI : ℝ) : ℝ := etaParam N * avgPI / 2

/-- Symbol bit error rate upper bound $P_2 = \overline{P}_I / (2K) + \overline{P}_M / \log_2 M$
in terms of the average IEP $\overline{P}_I$ and average SEP $\overline{P}_M$. -/
noncomputable def sberBound (K M : ℕ) (avgPI avgPM : ℝ) : ℝ :=
  avgPI / (2 * (K : ℝ)) + avgPM / (modBits M : ℝ)

/-- Generalized BER expression $P_b = ((\eta p_1 + m)\overline{P}_I / 2 + K \overline{P}_M) / p$
combining the index and symbol error contributions for both ML and GD receivers. -/
noncomputable def generalBerApprox (N K M : ℕ) (avgPI avgPM : ℝ) : ℝ :=
  ((etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * avgPI / 2 + (K : ℝ) * avgPM) /
    (totalBits N K M : ℝ)

/-- Definitional expansion of `generalBer`. -/
theorem generalBer_def (N K M : ℕ) (P1 P2 : ℝ) :
    generalBer N K M P1 P2 =
      ((indexBits N K : ℝ) * P1 + (symbolBits K M : ℝ) * P2) / (totalBits N K M : ℝ) := by rfl

/-- Definitional expansion of `iberApprox`. -/
theorem iberApprox_def (N : ℕ) (avgPI : ℝ) : iberApprox N avgPI = etaParam N * avgPI / 2 := by rfl

/-- Definitional expansion of `sberBound`. -/
theorem sberBound_def (K M : ℕ) (avgPI avgPM : ℝ) :
    sberBound K M avgPI avgPM = avgPI / (2 * (K : ℝ)) + avgPM / (modBits M : ℝ) := by rfl

/-- Definitional expansion of `generalBerApprox`. -/
theorem generalBerApprox_def (N K M : ℕ) (avgPI avgPM : ℝ) :
    generalBerApprox N K M avgPI avgPM =
      ((etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * avgPI / 2 + (K : ℝ) * avgPM) /
        (totalBits N K M : ℝ) := by rfl

/-- Substituting `iberApprox` for $P_1$ and `sberBound` for $P_2$ into `generalBer` yields
`generalBerApprox` whenever $K \ge 1$ and $M \ge 2$. -/
theorem generalBer_eq_generalBerApprox {N K M : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) (avgPI avgPM : ℝ) :
    generalBer N K M (iberApprox N avgPI) (sberBound K M avgPI avgPM) =
      generalBerApprox N K M avgPI avgPM := by
  rw [generalBer_def, iberApprox_def, sberBound_def, generalBerApprox_def, symbolBits_def]
  push_cast
  have hK0 : (K : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    linarith
  have hm0 : (modBits M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
    linarith
  congr 1
  field_simp [hK0, hm0]
  ring

/-- When $P_1 \le \eta \overline{P}_I / 2$ and
$P_2 \le \overline{P}_I / (2K) + \overline{P}_M / m$ with $K \ge 1$ and $M \ge 2$, the exact
cluster BER `generalBer` is bounded above by `generalBerApprox`. -/
theorem generalBer_le_generalBerApprox {N K M : ℕ} {P1 P2 avgPI avgPM : ℝ}
    (hK : 1 ≤ K) (hM : 2 ≤ M)
    (hP1 : P1 ≤ iberApprox N avgPI) (hP2 : P2 ≤ sberBound K M avgPI avgPM) :
    generalBer N K M P1 P2 ≤ generalBerApprox N K M avgPI avgPM := by
  rw [← generalBer_eq_generalBerApprox hK hM avgPI avgPM, generalBer_def, generalBer_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left hP1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hP2 (Nat.cast_nonneg _))

/-- When $K = N$ (all subcarriers active) and the index error probability vanishes, the
generalized BER reduces to the classical OFDM bit error rate $\overline{P}_M / m$. -/
theorem generalBerApprox_self_zero_iep {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) (avgPM : ℝ) :
    generalBerApprox N N M 0 avgPM = avgPM / (modBits M : ℝ) := by
  rw [generalBerApprox_def, totalBits_self, symbolBits_def]
  push_cast
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hm0 : (modBits M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
    linarith
  field_simp [hN0, hm0]
  ring

/-! ### Closed-Form SEP, IEP, and BER Expressions for ML and GD -/

/-- Closed-form MGF-based approximation for the average symbol error probability $\overline{P}_M$
of $M$-ary PSK detection in MCIK-OFDM-SC with $L$ receive antennas, CSI error variance
$\epsilon^2$, and average active SNR $\bar{\gamma}$. -/
noncomputable def avgSepMpsk (M L : ℕ) (epsSq gammaBar : ℝ) : ℝ :=
  (xiParam M / 12) *
    ((Nat.factorial L : ℝ) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
    3 * (Nat.factorial L : ℝ) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + 4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar)))))

/-- Closed-form MGF-based approximation for the average index error probability
$\overline{P}_{I_1}$ of the post-combining ML detector in MCIK-OFDM-SC under CSI uncertainty. -/
noncomputable def avgIepMl (N K L : ℕ) (epsSq gammaBar : ℝ) : ℝ :=
  (psi1Param N K / 12) *
    (((Nat.factorial L : ℝ) ^ 2) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq)) ^ 2) +
    3 * ((Nat.factorial L : ℝ) ^ 2) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq)) ^ 2))

/-- Closed-form BER expression $P_{b_1}$ for the post-combining ML detector in MCIK-OFDM-SC
under CSI uncertainty. -/
noncomputable def berMl (N K M L : ℕ) (epsSq gammaBar : ℝ) : ℝ :=
  (psi1TildeParam N K M / (24 * (totalBits N K M : ℝ))) *
    (((Nat.factorial L : ℝ) ^ 2) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq)) ^ 2) +
    3 * ((Nat.factorial L : ℝ) ^ 2) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq)) ^ 2)) +
  ((K : ℝ) * xiParam M / (12 * (totalBits N K M : ℝ))) *
    ((Nat.factorial L : ℝ) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
    3 * (Nat.factorial L : ℝ) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + 4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar)))))

/-- Closed-form average index error probability $\overline{P}_I$ of the post-combining GD
detector in MCIK-OFDM-SC under CSI uncertainty. -/
noncomputable def avgIepGd (N K L : ℕ) (epsSq gammaBar : ℝ) : ℝ :=
  (K : ℝ) *
    ∑ i ∈ Finset.Icc 1 (N - K),
      ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
        (((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) *
          ∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * (i : ℝ) * gammaBar /
              ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar)))

/-- Closed-form BER expression $P_{b_2}$ for the post-combining GD detector in MCIK-OFDM-SC
under CSI uncertainty. -/
noncomputable def berGd (N K M L : ℕ) (epsSq gammaBar : ℝ) : ℝ :=
  ((K : ℝ) * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) /
    (2 * (totalBits N K M : ℝ))) *
    (∑ i ∈ Finset.Icc 1 (N - K),
      ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
        (((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) *
          ∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * (i : ℝ) * gammaBar /
              ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar)))) +
  ((K : ℝ) * xiParam M / (12 * (totalBits N K M : ℝ))) *
    ((Nat.factorial L : ℝ) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
    3 * (Nat.factorial L : ℝ) /
      (∏ l ∈ Finset.Icc 1 L,
        ((l : ℝ) + 4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar)))))

/-- Definitional expansion of `avgSepMpsk`. -/
theorem avgSepMpsk_def (M L : ℕ) (epsSq gammaBar : ℝ) :
    avgSepMpsk M L epsSq gammaBar =
      (xiParam M / 12) *
        ((Nat.factorial L : ℝ) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
        3 * (Nat.factorial L : ℝ) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) +
              4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar))))) := by rfl

/-- Definitional expansion of `avgIepMl`. -/
theorem avgIepMl_def (N K L : ℕ) (epsSq gammaBar : ℝ) :
    avgIepMl N K L epsSq gammaBar =
      (psi1Param N K / 12) *
        (((Nat.factorial L : ℝ) ^ 2) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq)) ^ 2) +
        3 * ((Nat.factorial L : ℝ) ^ 2) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq)) ^ 2)) := by rfl

/-- Definitional expansion of `berMl`. -/
theorem berMl_def (N K M L : ℕ) (epsSq gammaBar : ℝ) :
    berMl N K M L epsSq gammaBar =
      (psi1TildeParam N K M / (24 * (totalBits N K M : ℝ))) *
        (((Nat.factorial L : ℝ) ^ 2) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq)) ^ 2) +
        3 * ((Nat.factorial L : ℝ) ^ 2) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq)) ^ 2)) +
      ((K : ℝ) * xiParam M / (12 * (totalBits N K M : ℝ))) *
        ((Nat.factorial L : ℝ) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
        3 * (Nat.factorial L : ℝ) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) +
              4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar))))) := by rfl

/-- Definitional expansion of `avgIepGd`. -/
theorem avgIepGd_def (N K L : ℕ) (epsSq gammaBar : ℝ) :
    avgIepGd N K L epsSq gammaBar =
      (K : ℝ) *
        ∑ i ∈ Finset.Icc 1 (N - K),
          ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
            (((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) *
              ∏ l ∈ Finset.Icc 1 L,
                ((l : ℝ) + (1 - epsSq) * (i : ℝ) * gammaBar /
                  ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar))) := by rfl

/-- Definitional expansion of `berGd`. -/
theorem berGd_def (N K M L : ℕ) (epsSq gammaBar : ℝ) :
    berGd N K M L epsSq gammaBar =
      ((K : ℝ) * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) /
        (2 * (totalBits N K M : ℝ))) *
        (∑ i ∈ Finset.Icc 1 (N - K),
          ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
            (((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar) *
              ∏ l ∈ Finset.Icc 1 L,
                ((l : ℝ) + (1 - epsSq) * (i : ℝ) * gammaBar /
                  ((i : ℝ) + 1 + (i : ℝ) * epsSq * gammaBar)))) +
      ((K : ℝ) * xiParam M / (12 * (totalBits N K M : ℝ))) *
        ((Nat.factorial L : ℝ) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
        3 * (Nat.factorial L : ℝ) /
          (∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) +
              4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar))))) := by rfl

/-- The closed-form ML BER `berMl` is obtained by substituting the ML average IEP `avgIepMl` and
average SEP `avgSepMpsk` into the generalized BER expression `generalBerApprox`. -/
theorem berMl_eq_generalBerApprox (N K M L : ℕ) (epsSq gammaBar : ℝ) :
    berMl N K M L epsSq gammaBar =
      generalBerApprox N K M (avgIepMl N K L epsSq gammaBar) (avgSepMpsk M L epsSq gammaBar) := by
  rw [berMl_def, generalBerApprox_def, avgIepMl_def, avgSepMpsk_def, psi1TildeParam_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The closed-form GD BER `berGd` is obtained by substituting the GD average IEP `avgIepGd` and
average SEP `avgSepMpsk` into the generalized BER expression `generalBerApprox`. -/
theorem berGd_eq_generalBerApprox (N K M L : ℕ) (epsSq gammaBar : ℝ) :
    berGd N K M L epsSq gammaBar =
      generalBerApprox N K M (avgIepGd N K L epsSq gammaBar) (avgSepMpsk M L epsSq gammaBar) := by
  rw [berGd_def, generalBerApprox_def, avgIepGd_def, avgSepMpsk_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

@[simp, grind =]
theorem avgIepMl_self (N L : ℕ) (epsSq gammaBar : ℝ) : avgIepMl N N L epsSq gammaBar = 0 := by
  simp [avgIepMl]

@[simp, grind =]
theorem avgIepGd_self (N L : ℕ) (epsSq gammaBar : ℝ) : avgIepGd N N L epsSq gammaBar = 0 := by
  simp [avgIepGd]

/-- When all subcarriers are active ($K = N$, with $N \ge 1$ and $M \ge 2$), the ML BER `berMl`
reduces to the classical OFDM BER $\overline{P}_M / m$. -/
theorem berMl_self_eq_classical_ofdm {N M L : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) (epsSq gammaBar : ℝ) :
    berMl N N M L epsSq gammaBar = avgSepMpsk M L epsSq gammaBar / (modBits M : ℝ) := by
  rw [berMl_eq_generalBerApprox, avgIepMl_self, generalBerApprox_self_zero_iep hN hM]

/-- When all subcarriers are active ($K = N$, with $N \ge 1$ and $M \ge 2$), the GD BER `berGd`
reduces to the classical OFDM BER $\overline{P}_M / m$. -/
theorem berGd_self_eq_classical_ofdm {N M L : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) (epsSq gammaBar : ℝ) :
    berGd N N M L epsSq gammaBar = avgSepMpsk M L epsSq gammaBar / (modBits M : ℝ) := by
  rw [berGd_eq_generalBerApprox, avgIepGd_self, generalBerApprox_self_zero_iep hN hM]

/-- When all subcarriers are active ($K = N$), the closed-form ML and GD BER expressions
coincide. -/
theorem berMl_self_eq_berGd_self (N M L : ℕ) (epsSq gammaBar : ℝ) :
    berMl N N M L epsSq gammaBar = berGd N N M L epsSq gammaBar := by
  rw [berMl_eq_generalBerApprox, berGd_eq_generalBerApprox, avgIepMl_self, avgIepGd_self]

/-! ### Strict Monotonicity of ML Error Probabilities in Receive Antenna Count $L$ -/

private lemma factorial_div_prod_pos (L : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < (Nat.factorial L : ℝ) / (∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c)) := by
  refine div_pos (by exact_mod_cast Nat.factorial_pos L) (Finset.prod_pos fun l hl ↦ ?_)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
  linarith

private lemma factorial_div_prod_succ_lt (L : ℕ) {c : ℝ} (hc : 0 < c) :
    (Nat.factorial (L + 1) : ℝ) / (∏ l ∈ Finset.Icc 1 (L + 1), ((l : ℝ) + c)) <
      (Nat.factorial L : ℝ) / (∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c)) := by
  have hprod_pos : 0 < ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c) :=
    Finset.prod_pos fun l hl ↦ by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L
  rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_Icc_succ_top (Nat.succ_pos L)]
  push_cast
  have hden_pos : 0 < (L : ℝ) + 1 + c := by positivity
  rw [div_lt_div_iff₀ (mul_pos hprod_pos hden_pos) hprod_pos]
  nlinarith [mul_pos hfac_pos hprod_pos]

private lemma factorial_sq_div_prod_sq_succ_lt (L : ℕ) {c : ℝ} (hc : 0 < c) :
    ((Nat.factorial (L + 1) : ℝ) ^ 2) / (∏ l ∈ Finset.Icc 1 (L + 1), ((l : ℝ) + c) ^ 2) <
      ((Nat.factorial L : ℝ) ^ 2) / (∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c) ^ 2) := by
  simp_rw [Finset.prod_pow, ← div_pow]
  exact pow_lt_pow_left₀ (factorial_div_prod_succ_lt L hc)
    (factorial_div_prod_pos (L + 1) hc).le (by decide)

/-- Increasing the number of receive antennas from $L$ to $L + 1$ strictly reduces the average
$M$-ary PSK symbol error probability $\overline{P}_M$ whenever $M \ge 2$,
$0 \le \epsilon^2 < 1$, and $\bar{\gamma} > 0$. -/
theorem avgSepMpsk_succ_lt {M : ℕ} (L : ℕ) {epsSq gammaBar : ℝ} (hM : 2 ≤ M)
    (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 < gammaBar) :
    avgSepMpsk M (L + 1) epsSq gammaBar < avgSepMpsk M L epsSq gammaBar := by
  rw [avgSepMpsk_def, avgSepMpsk_def]
  have hxi : 0 < xiParam M / 12 := div_pos (xiParam_pos M) (by norm_num)
  have hrho : 0 < rhoParam M := rhoParam_pos hM
  have h1e : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hden : 0 < 1 + epsSq * gammaBar := by nlinarith
  have hc1 : 0 < (1 - epsSq) * rhoParam M * gammaBar / (1 + epsSq * gammaBar) := by positivity
  have hc2 : 0 < 4 * (1 - epsSq) * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar)) := by
    positivity
  have h1 := factorial_div_prod_succ_lt L hc1
  have h2 := factorial_div_prod_succ_lt L hc2
  rw [mul_div_assoc (3 : ℝ), mul_div_assoc (3 : ℝ)]
  exact mul_lt_mul_of_pos_left (add_lt_add h1 (mul_lt_mul_of_pos_left h2 (by norm_num))) hxi

/-- Increasing the number of receive antennas from $L$ to $L + 1$ strictly reduces the average
index error probability $\overline{P}_{I_1}$ of the post-combining ML detector whenever
$1 \le K < N$, $0 \le \epsilon^2 < 1$, and $\bar{\gamma} > 0$. -/
theorem avgIepMl_succ_lt {N K : ℕ} (L : ℕ) {epsSq gammaBar : ℝ} (hK : 1 ≤ K) (hKN : K < N)
    (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 < gammaBar) :
    avgIepMl N K (L + 1) epsSq gammaBar < avgIepMl N K L epsSq gammaBar := by
  rw [avgIepMl_def, avgIepMl_def]
  have hpsi : 0 < psi1Param N K / 12 := div_pos (psi1Param_pos hK hKN) (by norm_num)
  have h1e : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hd1 : 0 < 4 + 2 * gammaBar * epsSq := by nlinarith
  have hd2 : 0 < 6 + 3 * gammaBar * epsSq := by nlinarith
  have hc1 : 0 < (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq) := by positivity
  have hc2 : 0 < 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq) := by positivity
  have h1 := factorial_sq_div_prod_sq_succ_lt L hc1
  have h2 := factorial_sq_div_prod_sq_succ_lt L hc2
  rw [mul_div_assoc (3 : ℝ), mul_div_assoc (3 : ℝ)]
  exact mul_lt_mul_of_pos_left (add_lt_add h1 (mul_lt_mul_of_pos_left h2 (by norm_num))) hpsi

/-- Increasing the number of receive antennas from $L$ to $L + 1$ strictly improves the closed-form
bit error rate $P_{b_1}$ of the post-combining ML detector whenever $1 \le K \le N$, $M \ge 2$,
$0 \le \epsilon^2 < 1$, and $\bar{\gamma} > 0$. -/
theorem berMl_succ_lt {N K M : ℕ} (L : ℕ) {epsSq gammaBar : ℝ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hM : 2 ≤ M) (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 < gammaBar) :
    berMl N K M (L + 1) epsSq gammaBar < berMl N K M L epsSq gammaBar := by
  rcases hKN.eq_or_lt with rfl | hlt
  · rw [berMl_self_eq_classical_ofdm hK hM, berMl_self_eq_classical_ofdm hK hM]
    have hm : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
    exact div_lt_div_of_pos_right (avgSepMpsk_succ_lt L hM heps0 heps1 hg) hm
  · rw [berMl_eq_generalBerApprox, berMl_eq_generalBerApprox,
      generalBerApprox_def, generalBerApprox_def]
    have hp : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hw : 0 < etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ) := by
      have heta : 0 < etaParam N := etaParam_pos N
      have hp1 : (0 : ℝ) ≤ (indexBits N K : ℝ) := Nat.cast_nonneg _
      have hm : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
      linarith [mul_nonneg heta.le hp1]
    have hiep := avgIepMl_succ_lt (N := N) (K := K) L hK hlt heps0 heps1 hg
    have hsep := avgSepMpsk_succ_lt (M := M) L hM heps0 heps1 hg
    refine div_lt_div_of_pos_right (add_lt_add ?_ (mul_lt_mul_of_pos_left hsep hK_pos)) hp
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hiep hw) (by norm_num)

end Papers.arxiv_2207_14459

end
