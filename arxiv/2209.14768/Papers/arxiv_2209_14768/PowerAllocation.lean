module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_14768.ChannelModel

/-!
# Optimal Power Allocation for Time-Correlated Nakagami-m HARQ

This module formalizes the outage-constrained power allocation problem, its KKT optimality
conditions, and its unique closed-form global solution from Section 3 and Appendix B of
`arXiv:2209.14768v1` (`power_allocation.tex`):

- Unified asymptotic outage coefficient `asymOutageCoeff` ($\phi_l$, Eq. (19)) and
  asymptotic outage probability `asymOutage` ($p_{out, l}$, Eq. (18)) across Type I
  HARQ, HARQ-CC, and HARQ-IR.
- Average total transmission power `avgTotalPower` ($\bar{P}$, Eq. (17)) and the
  Lagrangian `powerLagrangian` ($\mathfrak{L}$, Eq. (20)).
- Closed-form optimal final-round power `optPowerLast` ($P_L^*$, Eq. (24)),
  per-round optimal power `optPower` ($P_n^*$, Eq. (25)), optimal Lagrange
  multiplier `optMultiplier` ($\mu^*$, Eq. (37)), and minimal average total
  power `optAvgPower` ($\bar{P}^*$, Eq. (26)).
- Verification of the recurrence Eq. (36), active outage constraint Eq. (38),
  KKT conditions Eq. (21)–(23), and global optimality and strict uniqueness (Theorem 4) via a
  telescoping product identity and weighted AM–GM.

In zero-based Lean indexing, round $n \in \mathrm{Fin}\ L$ corresponds to the $(n + 1)$-th
transmission round ($1 \le n_{\mathrm{1-idx}} \le L$).

## Main declarations

- `Papers.«arxiv-2209.14768».asymOutageCoeff`: unified asymptotic outage coefficient $\phi_l$.
- `Papers.«arxiv-2209.14768».asymOutage`: unified asymptotic outage probability $p_{out, l}$.
- `Papers.«arxiv-2209.14768».avgTotalPower`: average total transmission power $\bar{P}$.
- `Papers.«arxiv-2209.14768».powerLagrangian`: optimization Lagrangian $\mathfrak{L}$.
- `Papers.«arxiv-2209.14768».optPowerLast`: closed-form optimal $L$-th round power $P_L^*$.
- `Papers.«arxiv-2209.14768».optPower`: closed-form optimal round power $P_n^*$.
- `Papers.«arxiv-2209.14768».optAvgPower`: closed-form minimal average power $\bar{P}^*$.
- `Papers.«arxiv-2209.14768».optMultiplier`: closed-form optimal multiplier $\mu^*$.
- `Papers.«arxiv-2209.14768».optPower_pos`: strict positivity of $P_n^*$.
- `Papers.«arxiv-2209.14768».optPower_last_eq`: boundary value $P_{L-1}^* = P_L^*$.
- `Papers.«arxiv-2209.14768».optPower_recur`: inter-round power recurrence.
- `Papers.«arxiv-2209.14768».optPower_outage_eq`: active outage equality
  $p_{out, L}(P^*) = \varepsilon$.
- `Papers.«arxiv-2209.14768».optPower_feasible`: primal feasibility of $P^*$.
- `Papers.«arxiv-2209.14768».avgTotalPower_optPower`: evaluation $\bar{P}(P^*) = \bar{P}^*$.
- `Papers.«arxiv-2209.14768».hasDerivAt_powerLagrangian_optPower`: stationarity KKT condition.
- `Papers.«arxiv-2209.14768».kkt2_optPower`: outage complementary slackness KKT condition.
- `Papers.«arxiv-2209.14768».kkt3_optPower`: nonnegativity complementary slackness condition.
- `Papers.«arxiv-2209.14768».optPower_optimal`: global optimality of $P^*$.
- `Papers.«arxiv-2209.14768».optPower_unique`: strict uniqueness of the global minimizer $P^*$.

## Source correspondence

- Eq. (19): `asymOutageCoeff`, `asymOutageCoeff_def`, `asymOutageCoeff_zero`,
  `asymOutageCoeff_pos`.
- Eq. (18): `asymOutage`, `asymOutage_def`, `asymOutage_pos`.
- Eq. (17): `avgTotalPower`, `avgTotalPower_def`.
- Eq. (20): `powerLagrangian`, `powerLagrangian_def`.
- Eq. (21)–(23): `hasDerivAt_powerLagrangian_optPower`, `kkt2_optPower`, `kkt3_optPower`.
- Theorem 4 (Eq. (24), Eq. (25), Eq. (26)) and Appendix B (Eq. (35)–(39)): `optPowerLast`,
  `optPower`, `optAvgPower`, `optMultiplier`, `optPower_pos`, `optPower_last_eq`, `optPower_recur`,
  `optPower_outage_eq`, `optPower_feasible`, `avgTotalPower_optPower`, `optPower_optimal`,
  `optPower_unique`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2209_14768

/-! ### Asymptotic outage, average total power, and Lagrangian -/

/-- Unified asymptotic outage coefficient $\phi_l$ (Eq. (19)) after $l$ HARQ rounds
at target rate $R$ for Type I HARQ, HARQ-CC, and HARQ-IR. -/
def asymOutageCoeff (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) (l : ℕ) : ℝ :=
  match scheme with
  | .typeI =>
    ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
      (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m)
  | .cc =>
    ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
      (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m)
  | .ir =>
    (l * ch.m) ^ (ch.m * l) * ch.corrFactor l * (2 ^ (R / l) - 1) ^ (ch.m * l) /
      (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m)

/-- Definitional equality for `asymOutageCoeff`. -/
lemma asymOutageCoeff_def (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) (l : ℕ) :
    asymOutageCoeff scheme ch R l =
      match scheme with
      | .typeI =>
        ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
          (Real.Gamma (ch.m + 1) ^ l * ∏ ι : Fin l, ch.omega ι ^ ch.m)
      | .cc =>
        ch.m ^ (ch.m * l) * ch.corrFactor l * (2 ^ R - 1) ^ (ch.m * l) /
          (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m)
      | .ir =>
        (l * ch.m) ^ (ch.m * l) * ch.corrFactor l * (2 ^ (R / l) - 1) ^ (ch.m * l) /
          (Real.Gamma (ch.m * l + 1) * ∏ ι : Fin l, ch.omega ι ^ ch.m) := rfl

/-- At $l = 0$, the asymptotic outage coefficient equals $1$ for every HARQ scheme. -/
@[simp]
lemma asymOutageCoeff_zero (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) :
    asymOutageCoeff scheme ch R 0 = 1 := by
  cases scheme <;> simp [asymOutageCoeff_def]

/-- Strict positivity of `asymOutageCoeff` for positive target rate $R > 0$. -/
lemma asymOutageCoeff_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ} {l : ℕ}
    (hR : 0 < R) : 0 < asymOutageCoeff scheme ch R l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have hm : 0 < ch.m := ch.m_pos
    have hcorr : 0 < ch.corrFactor l := ch.corrFactor_pos l
    have homega : 0 < ∏ ι : Fin l, ch.omega ι ^ ch.m :=
      Finset.prod_pos fun ι _ ↦ Real.rpow_pos_of_pos (ch.omega_pos ι) _
    have h2R : (0 : ℝ) < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
    cases scheme
    · rw [asymOutageCoeff_def]
      have hg : 0 < Real.Gamma (ch.m + 1) ^ l :=
        pow_pos (Real.Gamma_pos_of_pos (by linarith)) _
      exact div_pos
        (mul_pos (mul_pos (Real.rpow_pos_of_pos hm _) hcorr) (Real.rpow_pos_of_pos h2R _))
        (mul_pos hg homega)
    · rw [asymOutageCoeff_def]
      have hg : 0 < Real.Gamma (ch.m * l + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      exact div_pos
        (mul_pos (mul_pos (Real.rpow_pos_of_pos hm _) hcorr) (Real.rpow_pos_of_pos h2R _))
        (mul_pos hg homega)
    · rw [asymOutageCoeff_def]
      have hl_real : (0 : ℝ) < l := Nat.cast_pos.mpr hl
      have h2Rl : (0 : ℝ) < (2 : ℝ) ^ (R / l) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hl_real))
      have hg : 0 < Real.Gamma (ch.m * l + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      exact div_pos
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hl_real hm) _) hcorr)
          (Real.rpow_pos_of_pos h2Rl _))
        (mul_pos hg homega)

/-- Asymptotic outage probability $p_{out, l}$ after $l$ HARQ rounds (Eq. (18)). -/
def asymOutage (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) (l : ℕ)
    (P : Fin l → ℝ) : ℝ :=
  asymOutageCoeff scheme ch R l / (∏ k : Fin l, P k) ^ ch.m

/-- Definitional equality for `asymOutage`. -/
lemma asymOutage_def (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) (l : ℕ)
    (P : Fin l → ℝ) :
    asymOutage scheme ch R l P =
      asymOutageCoeff scheme ch R l / (∏ k : Fin l, P k) ^ ch.m := rfl

/-- Strict positivity of `asymOutage` for $R > 0$ and strictly positive round powers. -/
lemma asymOutage_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ} {l : ℕ}
    {P : Fin l → ℝ} (hR : 0 < R) (hP : ∀ k, 0 < P k) :
    0 < asymOutage scheme ch R l P := by
  rw [asymOutage_def]
  exact div_pos (asymOutageCoeff_pos hR)
    (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hP k) _)

/-- Average total transmission power $\bar{P}$ across $L$ HARQ rounds
(Eq. (17)). -/
def avgTotalPower (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) (L : ℕ)
    (P : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, P l * (asymOutageCoeff scheme ch R l / (∏ k : Fin L with k < l, P k) ^ ch.m)

/-- Definitional equality for `avgTotalPower`. -/
lemma avgTotalPower_def (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) (L : ℕ)
    (P : Fin L → ℝ) :
    avgTotalPower scheme ch R L P =
      ∑ l : Fin L,
        P l * (asymOutageCoeff scheme ch R l / (∏ k : Fin L with k < l, P k) ^ ch.m) := rfl

/-- Lagrangian $\mathfrak{L}(P_1, \dots, P_L, \mu, \nu_1, \dots, \nu_L)$ for outage-constrained
power minimization (Eq. (20)). -/
def powerLagrangian (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ)
    (P : Fin L → ℝ) (μ : ℝ) (ν : Fin L → ℝ) : ℝ :=
  avgTotalPower scheme ch R L P + μ * (asymOutage scheme ch R L P - ε) - ∑ l : Fin L, ν l * P l

/-- Definitional equality for `powerLagrangian`. -/
lemma powerLagrangian_def (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ)
    (P : Fin L → ℝ) (μ : ℝ) (ν : Fin L → ℝ) :
    powerLagrangian scheme ch R ε L P μ ν =
      avgTotalPower scheme ch R L P + μ * (asymOutage scheme ch R L P - ε) -
        ∑ l : Fin L, ν l * P l := rfl

/-! ### Closed-form optimal solution (Theorem 4) -/

/-- Closed-form optimal transmission power $P_L^*$ in the final ($L$-th) HARQ round
(Eq. (24)). -/
def optPowerLast (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) : ℝ :=
  ((asymOutageCoeff scheme ch R L *
      ∏ k ∈ Finset.Ico 1 L,
        ((ch.m + 1) * (asymOutageCoeff scheme ch R k / asymOutageCoeff scheme ch R (k - 1))) ^
          ((1 : ℝ) / (ch.m + 1) ^ k)) /
    (asymOutageCoeff scheme ch R (L - 1) * (ch.m + 1) ^ (L - 1) * ε)) ^
    ((ch.m + 1) ^ (L - 1) / ((ch.m + 1) ^ L - 1))

/-- Definitional equality for `optPowerLast`. -/
lemma optPowerLast_def (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) :
    optPowerLast scheme ch R ε L =
      ((asymOutageCoeff scheme ch R L *
          ∏ k ∈ Finset.Ico 1 L,
            ((ch.m + 1) *
              (asymOutageCoeff scheme ch R k / asymOutageCoeff scheme ch R (k - 1))) ^
              ((1 : ℝ) / (ch.m + 1) ^ k)) /
        (asymOutageCoeff scheme ch R (L - 1) * (ch.m + 1) ^ (L - 1) * ε)) ^
        ((ch.m + 1) ^ (L - 1) / ((ch.m + 1) ^ L - 1)) := rfl

/-- Closed-form optimal transmission power $P_n^*$ in round $n \in \mathrm{Fin}\ L$
(Eq. (25)). -/
def optPower (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) (n : Fin L) : ℝ :=
  (∏ k ∈ Finset.Ico ((n : ℕ) + 1) L,
    ((ch.m + 1) * (asymOutageCoeff scheme ch R k / asymOutageCoeff scheme ch R (k - 1))) ^
      ((1 : ℝ) / (ch.m + 1) ^ (k - (n : ℕ)))) *
    (optPowerLast scheme ch R ε L) ^ ((1 : ℝ) / (ch.m + 1) ^ (L - 1 - (n : ℕ)))

/-- Definitional equality for `optPower`. -/
lemma optPower_def (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) (n : Fin L) :
    optPower scheme ch R ε L n =
      (∏ k ∈ Finset.Ico ((n : ℕ) + 1) L,
        ((ch.m + 1) * (asymOutageCoeff scheme ch R k / asymOutageCoeff scheme ch R (k - 1))) ^
          ((1 : ℝ) / (ch.m + 1) ^ (k - (n : ℕ)))) *
        (optPowerLast scheme ch R ε L) ^ ((1 : ℝ) / (ch.m + 1) ^ (L - 1 - (n : ℕ))) := rfl

/-- Closed-form minimal average total transmission power $\bar{P}^*$
(Eq. (26)). -/
def optAvgPower (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) : ℝ :=
  (ε * (optPowerLast scheme ch R ε L) ^ (ch.m + 1) * asymOutageCoeff scheme ch R (L - 1) /
    asymOutageCoeff scheme ch R L) * (((ch.m + 1) ^ L - 1) / ch.m)

/-- Definitional equality for `optAvgPower`. -/
lemma optAvgPower_def (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) :
    optAvgPower scheme ch R ε L =
      (ε * (optPowerLast scheme ch R ε L) ^ (ch.m + 1) * asymOutageCoeff scheme ch R (L - 1) /
        asymOutageCoeff scheme ch R L) * (((ch.m + 1) ^ L - 1) / ch.m) := rfl

/-- Closed-form optimal Lagrange multiplier $\mu^*$ for the outage constraint
(Eq. (37)). -/
def optMultiplier (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) : ℝ :=
  (optPowerLast scheme ch R ε L) ^ (ch.m + 1) * asymOutageCoeff scheme ch R (L - 1) /
    (ch.m * asymOutageCoeff scheme ch R L)

/-- Definitional equality for `optMultiplier`. -/
lemma optMultiplier_def (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ) (L : ℕ) :
    optMultiplier scheme ch R ε L =
      (optPowerLast scheme ch R ε L) ^ (ch.m + 1) * asymOutageCoeff scheme ch R (L - 1) /
        (ch.m * asymOutageCoeff scheme ch R L) := rfl

/-! ### Positivity, recurrence, and primal feasibility -/

private lemma prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha0 hs0, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_fin_reflect (L : ℕ) (g : ℕ → ℝ) :
    (∑ l : Fin L, g (L - 1 - (l : ℕ))) = ∑ j ∈ Finset.range L, g j :=
  Finset.sum_bij (fun (l : Fin L) _ ↦ L - 1 - (l : ℕ))
    (fun l _ ↦ Finset.mem_range.mpr (by omega))
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨L - 1 - j, by rw [Finset.mem_range] at hj; omega⟩,
      Finset.mem_univ _, by dsimp; rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_Ico_div_pos (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0) {L : ℕ} (hL : 0 < L) :
    ∏ k ∈ Finset.Ico 1 L, f k / f (k - 1) = f (L - 1) / f 0 := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL'
    · simp [hf 0]
    · have hIco : Finset.Ico 1 (L + 1) = insert L (Finset.Ico 1 L) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : L ∉ Finset.Ico 1 L := by simp
      rw [hIco, Finset.prod_insert hnotmem, ih hL', Nat.add_sub_cancel]
      have hne : f (L - 1) ≠ 0 := hf (L - 1)
      field_simp

private lemma stepRatio_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ}
    (hR : 0 < R) (k : ℕ) :
    0 < (ch.m + 1) * (asymOutageCoeff scheme ch R k / asymOutageCoeff scheme ch R (k - 1)) :=
  mul_pos (by linarith [ch.m_pos]) (div_pos (asymOutageCoeff_pos hR) (asymOutageCoeff_pos hR))

private lemma optPowerLast_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ}
    (L : ℕ) (hR : 0 < R) (hε : 0 < ε) :
    0 < optPowerLast scheme ch R ε L := by
  rw [optPowerLast_def]
  refine Real.rpow_pos_of_pos (div_pos ?_ ?_) _
  · exact mul_pos (asymOutageCoeff_pos hR)
      (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (stepRatio_pos hR k) _)
  · exact mul_pos (mul_pos (asymOutageCoeff_pos hR) (pow_pos (by linarith [ch.m_pos]) _)) hε

/-- Strict positivity of every optimal round power $P_n^*$ for $L > 0$, $R > 0$,
and $\varepsilon > 0$. -/
theorem optPower_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hR : 0 < R) (hε : 0 < ε) (n : Fin L) :
    0 < optPower scheme ch R ε L n := by
  rw [optPower_def]
  refine mul_pos ?_ (Real.rpow_pos_of_pos (optPowerLast_pos L hR hε) _)
  exact Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (stepRatio_pos hR k) _

/-- At the final round $n = L - 1$, `optPower` agrees with `optPowerLast`. -/
theorem optPower_last_eq {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) :
    optPower scheme ch R ε L ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ =
      optPowerLast scheme ch R ε L := by
  rw [optPower_def]
  have hsub : L - 1 + 1 = L := Nat.sub_add_cancel hL
  simp [hsub]

/-- Inter-round recurrence satisfied by `optPower` (Eq. (36)):
$(P_n^*)^{m + 1} = (m + 1) P_{n + 1}^* \frac{\phi_{n + 1}}{\phi_n}$
for $(n : \mathbb{N}) + 1 < L$. -/
theorem optPower_recur {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    {n : Fin L} (hn : (n : ℕ) + 1 < L) (hR : 0 < R) (hε : 0 < ε) :
    optPower scheme ch R ε L n ^ (ch.m + 1) =
      (ch.m + 1) * optPower scheme ch R ε L ⟨(n : ℕ) + 1, hn⟩ *
        (asymOutageCoeff scheme ch R ((n : ℕ) + 1) / asymOutageCoeff scheme ch R n) := by
  let f : ℕ → ℝ := fun k ↦
    (ch.m + 1) * (asymOutageCoeff scheme ch R k / asymOutageCoeff scheme ch R (k - 1))
  let m1 : ℝ := ch.m + 1
  let PL : ℝ := optPowerLast scheme ch R ε L
  have hf_pos : ∀ k, 0 < f k := fun k ↦ stepRatio_pos hR k
  have hm1_pos : 0 < m1 := by linarith [ch.m_pos]
  have hm1_ne : m1 ≠ 0 := hm1_pos.ne'
  have hPL_pos : 0 < PL := optPowerLast_pos L hR hε
  rw [optPower_def, optPower_def]
  change ((∏ k ∈ Finset.Ico ((n : ℕ) + 1) L, f k ^ ((1 : ℝ) / m1 ^ (k - (n : ℕ)))) *
    PL ^ ((1 : ℝ) / m1 ^ (L - 1 - (n : ℕ)))) ^ m1 =
    m1 * ((∏ k ∈ Finset.Ico ((n : ℕ) + 1 + 1) L,
      f k ^ ((1 : ℝ) / m1 ^ (k - ((n : ℕ) + 1)))) *
      PL ^ ((1 : ℝ) / m1 ^ (L - 1 - ((n : ℕ) + 1)))) *
      (asymOutageCoeff scheme ch R ((n : ℕ) + 1) / asymOutageCoeff scheme ch R n)
  have hprod_nonneg :
      0 ≤ ∏ k ∈ Finset.Ico ((n : ℕ) + 1) L, f k ^ ((1 : ℝ) / m1 ^ (k - (n : ℕ))) :=
    Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hf_pos k).le _
  have hPL_nonneg : 0 ≤ PL ^ ((1 : ℝ) / m1 ^ (L - 1 - (n : ℕ))) :=
    Real.rpow_nonneg hPL_pos.le _
  rw [Real.mul_rpow hprod_nonneg hPL_nonneg,
    prod_rpow (Finset.Ico ((n : ℕ) + 1) L) _ (fun k _ ↦ Real.rpow_nonneg (hf_pos k).le _) m1]
  have hIco : Finset.Ico ((n : ℕ) + 1) L = insert ((n : ℕ) + 1) (Finset.Ico ((n : ℕ) + 2) L) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : (n : ℕ) + 1 ∉ Finset.Ico ((n : ℕ) + 2) L := by
    rw [Finset.mem_Ico]
    omega
  rw [hIco, Finset.prod_insert hnotmem]
  have hhead : (f ((n : ℕ) + 1) ^ ((1 : ℝ) / m1 ^ ((n : ℕ) + 1 - (n : ℕ)))) ^ m1 =
      f ((n : ℕ) + 1) := by
    have hsub1 : (n : ℕ) + 1 - (n : ℕ) = 1 := by omega
    rw [hsub1, pow_one, ← Real.rpow_mul (hf_pos _).le, one_div_mul_cancel hm1_ne, Real.rpow_one]
  have htail :
      (∏ k ∈ Finset.Ico ((n : ℕ) + 2) L,
        (f k ^ ((1 : ℝ) / m1 ^ (k - (n : ℕ)))) ^ m1) =
      ∏ k ∈ Finset.Ico ((n : ℕ) + 1 + 1) L,
        f k ^ ((1 : ℝ) / m1 ^ (k - ((n : ℕ) + 1))) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_ge : (n : ℕ) + 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hsub : k - (n : ℕ) = (k - ((n : ℕ) + 1)) + 1 := by omega
    rw [← Real.rpow_mul (hf_pos k).le, hsub, pow_succ]
    congr 1
    have hpow_ne : m1 ^ (k - ((n : ℕ) + 1)) ≠ 0 := pow_ne_zero _ hm1_ne
    field_simp
  have hlast :
      (PL ^ ((1 : ℝ) / m1 ^ (L - 1 - (n : ℕ)))) ^ m1 =
      PL ^ ((1 : ℝ) / m1 ^ (L - 1 - ((n : ℕ) + 1))) := by
    have hsubL : L - 1 - (n : ℕ) = (L - 1 - ((n : ℕ) + 1)) + 1 := by omega
    rw [← Real.rpow_mul hPL_pos.le, hsubL, pow_succ]
    congr 1
    have hpow_ne : m1 ^ (L - 1 - ((n : ℕ) + 1)) ≠ 0 := pow_ne_zero _ hm1_ne
    field_simp
  rw [hhead, htail, hlast]
  have hf_eq : f ((n : ℕ) + 1) =
      m1 * (asymOutageCoeff scheme ch R ((n : ℕ) + 1) / asymOutageCoeff scheme ch R n) := by
    simp only [f, m1, Nat.add_sub_cancel]
  rw [hf_eq]
  ring

private lemma sum_inv_pow_range {x : ℝ} (hx_pos : 0 < x) (hx_ne : x ≠ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / x ^ j = (x ^ N - 1) / ((x - 1) * x ^ (N - 1)) := by
  have hx0 : x ≠ 0 := hx_pos.ne'
  have hinv_ne : x⁻¹ ≠ 1 := inv_ne_one.mpr hx_ne
  have hsum : ∑ j ∈ Finset.range N, (1 : ℝ) / x ^ j = ∑ j ∈ Finset.range N, (x⁻¹) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div, inv_pow]
  rw [hsum, geom_sum_eq hinv_ne]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hpow : x ^ N = x ^ (N - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    have hpow0 : x ^ (N - 1) ≠ 0 := pow_ne_zero _ hx0
    rw [inv_pow, hpow]
    field_simp
    ring

private lemma sum_inv_pow_Ico_one {x : ℝ} (hx_pos : 0 < x) (hx_ne : x ≠ 1) (k : ℕ) :
    ∑ n ∈ Finset.range k, (1 : ℝ) / x ^ (k - n) = (1 - 1 / x ^ k) / (x - 1) := by
  have hx0 : x ≠ 0 := hx_pos.ne'
  have hbij :
      ∑ n ∈ Finset.range k, (1 : ℝ) / x ^ (k - n) =
      ∑ j ∈ Finset.range k, (1 : ℝ) / x ^ (j + 1) := by
    refine Finset.sum_bij (fun n _ ↦ k - 1 - n)
      (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hn; omega))
      (fun a ha b hb h ↦ by rw [Finset.mem_range] at ha hb; omega)
      (fun j hj ↦ ⟨k - 1 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun n hn ↦ ?_)
    rw [Finset.mem_range] at hn
    have hsub : k - 1 - n + 1 = k - n := by omega
    rw [hsub]
  rw [hbij]
  have hfactor :
      ∑ j ∈ Finset.range k, (1 : ℝ) / x ^ (j + 1) =
      x⁻¹ * ∑ j ∈ Finset.range k, (1 : ℝ) / x ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hfactor, sum_inv_pow_range hx_pos hx_ne k]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpow : x ^ k = x ^ (k - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hpow0 : x ^ (k - 1) ≠ 0 := pow_ne_zero _ hx0
    have hsub0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx_ne
    rw [hpow]
    field_simp

private lemma prod_double_Ico_swap (L : ℕ) (g : ℕ → ℕ → ℝ) :
    (∏ n : Fin L, ∏ k ∈ Finset.Ico ((n : ℕ) + 1) L, g n k) =
      ∏ k ∈ Finset.Ico 1 L, ∏ n ∈ Finset.range k, g n k := by
  have hfin :
      (∏ n : Fin L, ∏ k ∈ Finset.Ico ((n : ℕ) + 1) L, g n k) =
      ∏ n ∈ Finset.range L, ∏ k ∈ Finset.Ico (n + 1) L, g n k := by
    refine Finset.prod_bij (fun (n : Fin L) _ ↦ (n : ℕ))
      (fun n _ ↦ Finset.mem_range.mpr n.isLt)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hfin, Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun p hp ↦ ?_)
    (fun a _ b _ h ↦ ?_)
    (fun q hq ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    omega
  · cases a; cases b; simp only [Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · rcases q with ⟨k, n⟩
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
    refine ⟨⟨n, k⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
    exact ⟨by omega, by omega, by omega⟩

/-- Active outage constraint (Eq. (38)): at the optimal allocation $P^*$,
the asymptotic outage probability equals the target threshold $\varepsilon$. -/
theorem optPower_outage_eq {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) :
    asymOutage scheme ch R L (optPower scheme ch R ε L) = ε := by
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  let f : ℕ → ℝ := fun k ↦ (ch.m + 1) * (ϕ k / ϕ (k - 1))
  let m1 : ℝ := ch.m + 1
  let PL : ℝ := optPowerLast scheme ch R ε L
  have hm : 0 < ch.m := ch.m_pos
  have hm0 : ch.m ≠ 0 := hm.ne'
  have hm1_pos : 0 < m1 := by linarith
  have hm1_ne1 : m1 ≠ 1 := by linarith
  have hm1_ne0 : m1 ≠ 0 := hm1_pos.ne'
  have hϕ_pos : ∀ k, 0 < ϕ k := fun k ↦ asymOutageCoeff_pos hR
  have hf_pos : ∀ k, 0 < f k := fun k ↦ stepRatio_pos hR k
  have hPL_pos : 0 < PL := optPowerLast_pos L hR hε
  rw [asymOutage_def]
  suffices hpow : (∏ n : Fin L, optPower scheme ch R ε L n) ^ ch.m = ϕ L / ε by
    change ϕ L / (∏ n : Fin L, optPower scheme ch R ε L n) ^ ch.m = ε
    rw [hpow, div_div_cancel₀ (hϕ_pos L).ne']
  have hsplit :
      (∏ n : Fin L, optPower scheme ch R ε L n) =
      (∏ n : Fin L, ∏ k ∈ Finset.Ico ((n : ℕ) + 1) L, f k ^ ((1 : ℝ) / m1 ^ (k - (n : ℕ)))) *
      (∏ n : Fin L, PL ^ ((1 : ℝ) / m1 ^ (L - 1 - (n : ℕ)))) := by
    simp_rw [optPower_def]
    exact Finset.prod_mul_distrib
  have hfirst :
      (∏ n : Fin L, ∏ k ∈ Finset.Ico ((n : ℕ) + 1) L, f k ^ ((1 : ℝ) / m1 ^ (k - (n : ℕ)))) =
      ∏ k ∈ Finset.Ico 1 L, f k ^ ((1 - 1 / m1 ^ k) / ch.m) := by
    rw [prod_double_Ico_swap L (fun n k ↦ f k ^ ((1 : ℝ) / m1 ^ (k - n)))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hf_pos k), sum_inv_pow_Ico_one hm1_pos hm1_ne1 k]
    have hm1_sub : m1 - 1 = ch.m := by simp [m1]
    rw [hm1_sub]
  have hsecond :
      (∏ n : Fin L, PL ^ ((1 : ℝ) / m1 ^ (L - 1 - (n : ℕ)))) =
      PL ^ ((m1 ^ L - 1) / (ch.m * m1 ^ (L - 1))) := by
    rw [← Real.rpow_sum_of_pos hPL_pos, sum_fin_reflect L (fun j ↦ (1 : ℝ) / m1 ^ j),
      sum_inv_pow_range hm1_pos hm1_ne1 L]
    have hm1_sub : m1 - 1 = ch.m := by simp [m1]
    rw [hm1_sub, mul_comm ch.m]
  rw [hsplit, hfirst, hsecond]
  have h1_nonneg : 0 ≤ ∏ k ∈ Finset.Ico 1 L, f k ^ ((1 - 1 / m1 ^ k) / ch.m) :=
    Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hf_pos k).le _
  have h2_nonneg : 0 ≤ PL ^ ((m1 ^ L - 1) / (ch.m * m1 ^ (L - 1))) :=
    Real.rpow_nonneg hPL_pos.le _
  rw [Real.mul_rpow h1_nonneg h2_nonneg,
    prod_rpow (Finset.Ico 1 L) _ (fun k _ ↦ Real.rpow_nonneg (hf_pos k).le _) ch.m]
  have hA :
      (∏ k ∈ Finset.Ico 1 L, (f k ^ ((1 - 1 / m1 ^ k) / ch.m)) ^ ch.m) =
      (m1 ^ (L - 1) * ϕ (L - 1)) /
        (∏ k ∈ Finset.Ico 1 L, f k ^ ((1 : ℝ) / m1 ^ k)) := by
    have hsimp :
        (∏ k ∈ Finset.Ico 1 L, (f k ^ ((1 - 1 / m1 ^ k) / ch.m)) ^ ch.m) =
        ∏ k ∈ Finset.Ico 1 L, (f k / f k ^ ((1 : ℝ) / m1 ^ k)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_mul (hf_pos k).le, div_mul_cancel₀ _ hm0,
        Real.rpow_sub (hf_pos k), Real.rpow_one]
    rw [hsimp, Finset.prod_div_distrib]
    congr 1
    simp_rw [f]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
      prod_Ico_div_pos ϕ (fun k ↦ (hϕ_pos k).ne') hL]
    have hϕ0 : ϕ 0 = 1 := asymOutageCoeff_zero scheme ch R
    rw [hϕ0, div_one]
  have hB :
      (PL ^ ((m1 ^ L - 1) / (ch.m * m1 ^ (L - 1)))) ^ ch.m =
      (ϕ L * ∏ k ∈ Finset.Ico 1 L, f k ^ ((1 : ℝ) / m1 ^ k)) /
        (ϕ (L - 1) * m1 ^ (L - 1) * ε) := by
    have hbase_pos :
        0 < (ϕ L * ∏ k ∈ Finset.Ico 1 L, f k ^ ((1 : ℝ) / m1 ^ k)) /
          (ϕ (L - 1) * m1 ^ (L - 1) * ε) :=
      div_pos (mul_pos (hϕ_pos L) (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hf_pos k) _))
        (mul_pos (mul_pos (hϕ_pos (L - 1)) (pow_pos hm1_pos _)) hε)
    have hm1_gt1 : 1 < m1 := by linarith
    have hm1L_gt1 : 1 < m1 ^ L := one_lt_pow₀ hm1_gt1 hL.ne'
    have hnum_ne : m1 ^ L - 1 ≠ 0 := sub_ne_zero.mpr hm1L_gt1.ne'
    have hden_ne : m1 ^ (L - 1) ≠ 0 := pow_ne_zero _ hm1_ne0
    change ((PL) ^ ((m1 ^ L - 1) / (ch.m * m1 ^ (L - 1)))) ^ ch.m = _
    rw [← Real.rpow_mul hPL_pos.le]
    have hexp1 : ((m1 ^ L - 1) / (ch.m * m1 ^ (L - 1))) * ch.m =
        (m1 ^ L - 1) / m1 ^ (L - 1) := by
      field_simp
    rw [hexp1]
    have hPL_eq : PL =
        ((ϕ L * ∏ k ∈ Finset.Ico 1 L, f k ^ ((1 : ℝ) / m1 ^ k)) /
          (ϕ (L - 1) * m1 ^ (L - 1) * ε)) ^ (m1 ^ (L - 1) / (m1 ^ L - 1)) := by
      simp [PL, optPowerLast_def, ϕ, f, m1]
    rw [hPL_eq, ← Real.rpow_mul hbase_pos.le]
    have hexp2 : (m1 ^ (L - 1) / (m1 ^ L - 1)) * ((m1 ^ L - 1) / m1 ^ (L - 1)) = 1 := by
      field_simp
    rw [hexp2, Real.rpow_one]
  rw [hA, hB]
  have hprod_ne : (∏ k ∈ Finset.Ico 1 L, f k ^ ((1 : ℝ) / m1 ^ k)) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hf_pos k) _).ne'
  have hϕ_ne : ϕ (L - 1) ≠ 0 := (hϕ_pos (L - 1)).ne'
  have hm1_pow_ne : m1 ^ (L - 1) ≠ 0 := pow_ne_zero _ hm1_ne0
  field_simp

/-- Primal feasibility of the closed-form solution $P^*$: all round powers are strictly positive
and the asymptotic outage probability meets the threshold $\varepsilon$. -/
theorem optPower_feasible {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) :
    (∀ n, 0 < optPower scheme ch R ε L n) ∧
      asymOutage scheme ch R L (optPower scheme ch R ε L) ≤ ε :=
  ⟨optPower_pos hR hε, (optPower_outage_eq hL hR hε).le⟩

/-! ### Average total power evaluation and KKT conditions -/

private def roundPower (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) {L : ℕ}
    (P : Fin L → ℝ) (l : Fin L) : ℝ :=
  P l * (asymOutageCoeff scheme ch R l / (∏ k : Fin L with k < l, P k) ^ ch.m)

private lemma roundPower_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ} {L : ℕ}
    {P : Fin L → ℝ} (hR : 0 < R) (hP : ∀ k, 0 < P k) (l : Fin L) :
    0 < roundPower scheme ch R P l := by
  rw [roundPower]
  exact mul_pos (hP l) (div_pos (asymOutageCoeff_pos hR)
    (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hP k) _))

private lemma roundPower_optPower_step {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ}
    {L : ℕ} {l : Fin L} (hl : (l : ℕ) + 1 < L) (hR : 0 < R) (hε : 0 < ε) :
    roundPower scheme ch R (optPower scheme ch R ε L) l =
      (ch.m + 1) * roundPower scheme ch R (optPower scheme ch R ε L) ⟨(l : ℕ) + 1, hl⟩ := by
  have hL : 0 < L := lt_trans (Nat.succ_pos _) hl
  let P : Fin L → ℝ := optPower scheme ch R ε L
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  let l' : Fin L := ⟨(l : ℕ) + 1, hl⟩
  have hP_pos : ∀ k, 0 < P k := optPower_pos hR hε
  have hϕ_pos : ∀ k, 0 < ϕ k := fun k ↦ asymOutageCoeff_pos hR
  have hfilter :
      Finset.univ.filter (fun k : Fin L ↦ k < l') =
      insert l (Finset.univ.filter (fun k : Fin L ↦ k < l)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, l']
    omega
  have hnotmem : l ∉ Finset.univ.filter (fun k : Fin L ↦ k < l) := by
    simp
  have hprod_eq :
      (∏ k : Fin L with k < l', P k) = P l * ∏ k : Fin L with k < l, P k := by
    rw [hfilter, Finset.prod_insert hnotmem]
  have hpre_pos : 0 < ∏ k : Fin L with k < l, P k :=
    Finset.prod_pos fun k _ ↦ hP_pos k
  have hrpow_eq :
      (∏ k : Fin L with k < l', P k) ^ ch.m =
      P l ^ ch.m * (∏ k : Fin L with k < l, P k) ^ ch.m := by
    rw [hprod_eq, Real.mul_rpow (hP_pos l).le hpre_pos.le]
  have hrec : P l ^ (ch.m + 1) = (ch.m + 1) * P l' * (ϕ ((l : ℕ) + 1) / ϕ l) :=
    optPower_recur hl hR hε
  have hPl_add : P l ^ (ch.m + 1) = P l ^ ch.m * P l :=
    Real.rpow_add_one (hP_pos l).ne' ch.m
  simp only [roundPower]
  change P l * (ϕ l / (∏ k : Fin L with k < l, P k) ^ ch.m) =
    (ch.m + 1) * (P l' * (ϕ ((l : ℕ) + 1) / (∏ k : Fin L with k < l', P k) ^ ch.m))
  rw [hrpow_eq]
  have hPl_pow_ne : P l ^ ch.m ≠ 0 := (Real.rpow_pos_of_pos (hP_pos l) _).ne'
  have hpre_pow_ne : (∏ k : Fin L with k < l, P k) ^ ch.m ≠ 0 :=
    (Real.rpow_pos_of_pos hpre_pos _).ne'
  have hϕl_ne : ϕ l ≠ 0 := (hϕ_pos l).ne'
  have hmul : (ch.m + 1) * P l' * ϕ ((l : ℕ) + 1) = P l ^ ch.m * P l * ϕ l := by
    rw [← hPl_add, hrec]
    field_simp
  field_simp
  linarith

private lemma roundPower_optPower_eq (scheme : HarqScheme) (ch : NakagamiChannel) {R ε : ℝ}
    {L : ℕ} (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) (l : Fin L) :
    roundPower scheme ch R (optPower scheme ch R ε L) l =
      (ch.m + 1) ^ (L - 1 - (l : ℕ)) *
        roundPower scheme ch R (optPower scheme ch R ε L) ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ := by
  have haux : ∀ d : ℕ, ∀ j : Fin L, (j : ℕ) + d = L - 1 →
      roundPower scheme ch R (optPower scheme ch R ε L) j =
        (ch.m + 1) ^ d *
          roundPower scheme ch R (optPower scheme ch R ε L) ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_eq : j = ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ := Fin.ext (by omega)
      rw [hj_eq, pow_zero, one_mul]
    | succ d ih =>
      intro j hj
      have hj_lt : (j : ℕ) + 1 < L := by omega
      rw [roundPower_optPower_step hj_lt hR hε, ih ⟨(j : ℕ) + 1, hj_lt⟩ (by simp; omega),
        pow_succ]
      ring
  exact haux (L - 1 - (l : ℕ)) l (by omega)

private lemma roundPower_optPower_last (scheme : HarqScheme) (ch : NakagamiChannel) {R ε : ℝ}
    {L : ℕ} (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) :
    roundPower scheme ch R (optPower scheme ch R ε L) ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ =
      ε * (optPowerLast scheme ch R ε L) ^ (ch.m + 1) * asymOutageCoeff scheme ch R (L - 1) /
        asymOutageCoeff scheme ch R L := by
  let P : Fin L → ℝ := optPower scheme ch R ε L
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  let last : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
  have hP_pos : ∀ k, 0 < P k := optPower_pos hR hε
  have hϕ_pos : ∀ k, 0 < ϕ k := fun k ↦ asymOutageCoeff_pos hR
  have hfilter :
      Finset.univ.filter (fun k : Fin L ↦ k < last) = Finset.univ.erase last := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    rw [Fin.lt_def, Fin.ext_iff, and_true]
    have hk : k.val < L := k.isLt
    change k.val < L - 1 ↔ k.val ≠ L - 1
    omega
  have hprod_erase : P last * ∏ k : Fin L with k < last, P k = ∏ k : Fin L, P k := by
    rw [hfilter]
    exact Finset.mul_prod_erase Finset.univ P (Finset.mem_univ last)
  have hprod_all_pos : 0 < ∏ k : Fin L, P k := Finset.prod_pos fun k _ ↦ hP_pos k
  have hpre_eq : (∏ k : Fin L with k < last, P k) = (∏ k : Fin L, P k) / P last := by
    rw [← hprod_erase, mul_div_cancel_left₀ _ (hP_pos last).ne']
  have hrpow_pre :
      (∏ k : Fin L with k < last, P k) ^ ch.m =
      (∏ k : Fin L, P k) ^ ch.m / (P last) ^ ch.m := by
    rw [hpre_eq, Real.div_rpow hprod_all_pos.le (hP_pos last).le]
  have hout : ϕ L / (∏ k : Fin L, P k) ^ ch.m = ε := by
    simpa [asymOutage_def, P, ϕ] using optPower_outage_eq hL hR hε
  have hrpow_all : (∏ k : Fin L, P k) ^ ch.m = ϕ L / ε := by
    rw [← hout, div_div_cancel₀ (hϕ_pos L).ne']
  have hlast_eq : P last = optPowerLast scheme ch R ε L := optPower_last_eq hL
  have hPL_pos : 0 < optPowerLast scheme ch R ε L := optPowerLast_pos L hR hε
  have hPL_add :
      (optPowerLast scheme ch R ε L) ^ (ch.m + 1) =
      (optPowerLast scheme ch R ε L) ^ ch.m * optPowerLast scheme ch R ε L :=
    Real.rpow_add_one hPL_pos.ne' ch.m
  simp only [roundPower]
  change P last * (ϕ (L - 1) / (∏ k : Fin L with k < last, P k) ^ ch.m) =
    ε * (optPowerLast scheme ch R ε L) ^ (ch.m + 1) * ϕ (L - 1) / ϕ L
  rw [hrpow_pre, hrpow_all, hlast_eq, hPL_add]
  have hϕL_ne : ϕ L ≠ 0 := (hϕ_pos L).ne'
  have hPL_pow_ne : (optPowerLast scheme ch R ε L) ^ ch.m ≠ 0 :=
    (Real.rpow_pos_of_pos hPL_pos _).ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp

/-- Tail-product recurrence for the optimal power allocation (Eq. (39)):
$$P_n^* = \frac{(m + 1)^{L - 1 - n} \phi_{L - 1}}{\phi_n}
\frac{P_L^*}{\left(\prod_{n \le k < L - 1} P_k^*\right)^m}$$
for $(n : \mathbb{N}) + 1 < L$. -/
theorem optPower_recur_tail {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    {n : Fin L} (hn : (n : ℕ) + 1 < L) (hR : 0 < R) (hε : 0 < ε) :
    optPower scheme ch R ε L n =
      ((ch.m + 1) ^ (L - 1 - (n : ℕ)) * asymOutageCoeff scheme ch R (L - 1) /
        asymOutageCoeff scheme ch R n) *
      (optPowerLast scheme ch R ε L /
        (∏ k : Fin L with n ≤ k ∧ (k : ℕ) < L - 1, optPower scheme ch R ε L k) ^ ch.m) := by
  have hL : 0 < L := lt_trans (Nat.succ_pos _) hn
  let P : Fin L → ℝ := optPower scheme ch R ε L
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  let last : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
  have hP_pos : ∀ k, 0 < P k := optPower_pos hR hε
  have hϕ_pos : ∀ k, 0 < ϕ k := fun k ↦ asymOutageCoeff_pos hR
  have hsplit_filter :
      Finset.univ.filter (fun k : Fin L ↦ k < last) =
      Finset.univ.filter (fun k : Fin L ↦ k < n) ∪
        Finset.univ.filter (fun k : Fin L ↦ n ≤ k ∧ (k : ℕ) < L - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Fin.lt_def, Fin.le_def, last]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin L ↦ k < n))
      (Finset.univ.filter (fun k : Fin L ↦ n ≤ k ∧ (k : ℕ) < L - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def] at hk1 hk2
    omega
  have hprod_split :
      (∏ k : Fin L with k < last, P k) =
      (∏ k : Fin L with k < n, P k) *
        (∏ k : Fin L with n ≤ k ∧ (k : ℕ) < L - 1, P k) := by
    rw [hsplit_filter, Finset.prod_union hdisj]
  have hrpow_split :
      (∏ k : Fin L with k < last, P k) ^ ch.m =
      (∏ k : Fin L with k < n, P k) ^ ch.m *
        (∏ k : Fin L with n ≤ k ∧ (k : ℕ) < L - 1, P k) ^ ch.m := by
    rw [hprod_split, Real.mul_rpow
      (Finset.prod_pos fun k _ ↦ hP_pos k).le
      (Finset.prod_pos fun k _ ↦ hP_pos k).le]
  have hrp := roundPower_optPower_eq scheme ch hL hR hε n
  simp only [roundPower] at hrp
  change P n * (ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m) =
    (ch.m + 1) ^ (L - 1 - (n : ℕ)) *
      (P last * (ϕ (L - 1) / (∏ k : Fin L with k < last, P k) ^ ch.m)) at hrp
  rw [hrpow_split] at hrp
  have hlast_eq : P last = optPowerLast scheme ch R ε L := optPower_last_eq hL
  rw [hlast_eq] at hrp
  have hpre_ne : (∏ k : Fin L with k < n, P k) ^ ch.m ≠ 0 :=
    (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hP_pos k) _).ne'
  have hmid_ne : (∏ k : Fin L with n ≤ k ∧ (k : ℕ) < L - 1, P k) ^ ch.m ≠ 0 :=
    (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hP_pos k) _).ne'
  have hϕn_ne : ϕ n ≠ 0 := (hϕ_pos n).ne'
  calc P n
      = (P n * (ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m)) *
          ((∏ k : Fin L with k < n, P k) ^ ch.m / ϕ n) := by
        field_simp
    _ = ((ch.m + 1) ^ (L - 1 - (n : ℕ)) *
          (optPowerLast scheme ch R ε L * (ϕ (L - 1) /
            ((∏ k : Fin L with k < n, P k) ^ ch.m *
              (∏ k : Fin L with n ≤ k ∧ (k : ℕ) < L - 1, P k) ^ ch.m)))) *
          ((∏ k : Fin L with k < n, P k) ^ ch.m / ϕ n) := by
        rw [hrp]
    _ = ((ch.m + 1) ^ (L - 1 - (n : ℕ)) * asymOutageCoeff scheme ch R (L - 1) /
          asymOutageCoeff scheme ch R n) *
        (optPowerLast scheme ch R ε L /
          (∏ k : Fin L with n ≤ k ∧ (k : ℕ) < L - 1, P k) ^ ch.m) := by
        simp only [ϕ]
        field_simp

/-- Evaluation of `avgTotalPower` at `optPower` (Eq. (26)). -/
theorem avgTotalPower_optPower {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) :
    avgTotalPower scheme ch R L (optPower scheme ch R ε L) = optAvgPower scheme ch R ε L := by
  rw [avgTotalPower_def, optAvgPower_def]
  change (∑ l : Fin L, roundPower scheme ch R (optPower scheme ch R ε L) l) = _
  rw [Finset.sum_congr rfl fun l _ ↦ roundPower_optPower_eq scheme ch hL hR hε l, ← Finset.sum_mul,
    roundPower_optPower_last scheme ch hL hR hε, sum_fin_reflect L (fun j ↦ (ch.m + 1) ^ j)]
  have hm1_ne : ch.m + 1 ≠ 1 := by linarith [ch.m_pos]
  rw [geom_sum_eq hm1_ne]
  have hm1_sub : ch.m + 1 - 1 = ch.m := by ring
  rw [hm1_sub, mul_comm]

private lemma prod_update_pos {L : ℕ} (s : Finset (Fin L)) (P : Fin L → ℝ)
    (hP : ∀ k, 0 < P k) (n : Fin L) {x : ℝ} (hx : 0 < x) :
    0 < ∏ k ∈ s, Function.update P n x k := by
  refine Finset.prod_pos fun k _ ↦ ?_
  by_cases hkn : k = n
  · subst hkn; simpa using hx
  · rw [Function.update_of_ne hkn]; exact hP k

private lemma hasDerivAt_prod_update_rpow_neg {L : ℕ} (s : Finset (Fin L)) (P : Fin L → ℝ)
    (hP : ∀ k, 0 < P k) (n : Fin L) (hn : n ∈ s) (m : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (∏ k ∈ s, Function.update P n x k) ^ (-m))
      ((-m / P n) * (∏ k ∈ s, P k) ^ (-m)) (P n) := by
  let C : ℝ := ∏ k ∈ s.erase n, P k
  have hC_pos : 0 < C := Finset.prod_pos fun k _ ↦ hP k
  have hPn_pos : 0 < P n := hP n
  have hprod_P : (∏ k ∈ s, P k) = P n * C := (Finset.mul_prod_erase s P hn).symm
  have hfn : HasDerivAt (fun x : ℝ ↦ C ^ (-m) * x ^ (-m))
      (C ^ (-m) * ((-m) * (P n) ^ (-m - 1))) (P n) :=
    (Real.hasDerivAt_rpow_const (Or.inl hPn_pos.ne')).const_mul (C ^ (-m))
  have hderiv_eq :
      C ^ (-m) * ((-m) * (P n) ^ (-m - 1)) = (-m / P n) * (∏ k ∈ s, P k) ^ (-m) := by
    rw [hprod_P, Real.mul_rpow hPn_pos.le hC_pos.le]
    have hsub : (P n) ^ (-m - 1) = (P n) ^ (-m) / P n := by
      rw [sub_eq_add_neg, Real.rpow_add hPn_pos, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hsub]
    ring
  rw [hderiv_eq] at hfn
  refine hfn.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hPn_pos] with x hx
  have hx_pos : 0 < x := hx
  have hprod_x : (∏ k ∈ s, Function.update P n x k) = x * C := by
    rw [← Finset.mul_prod_erase s (fun k ↦ Function.update P n x k) hn,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hk).1 x P
  rw [hprod_x, Real.mul_rpow hx_pos.le hC_pos.le, mul_comm]

private lemma hasDerivAt_powerLagrangian (scheme : HarqScheme) (ch : NakagamiChannel) (R ε : ℝ)
    {L : ℕ} (P : Fin L → ℝ) (hP : ∀ k, 0 < P k) (μ : ℝ) (ν : Fin L → ℝ) (n : Fin L) :
    HasDerivAt
      (fun x : ℝ ↦ powerLagrangian scheme ch R ε L (Function.update P n x) μ ν)
      (asymOutageCoeff scheme ch R n / (∏ k : Fin L with k < n, P k) ^ ch.m -
        (ch.m / P n) * ∑ l : Fin L with n < l, roundPower scheme ch R P l -
        (ch.m / P n) * (μ * asymOutage scheme ch R L P) - ν n)
      (P n) := by
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  have hterm1 :
      HasDerivAt
        (fun x : ℝ ↦ ∑ l : Fin L,
          Function.update P n x l *
            (ϕ l / (∏ k : Fin L with k < l, Function.update P n x k) ^ ch.m))
        (∑ l : Fin L,
          if l = n then ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m
          else if n < l then -(ch.m / P n) * roundPower scheme ch R P l
          else 0)
        (P n) := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    by_cases hln : l = n
    · subst hln
      have hnotmem : l ∉ Finset.univ.filter (fun k : Fin L ↦ k < l) := by simp
      have hconst : ∀ x : ℝ,
          Function.update P l x l *
            (ϕ l / (∏ k : Fin L with k < l, Function.update P l x k) ^ ch.m) =
          x * (ϕ l / (∏ k : Fin L with k < l, P k) ^ ch.m) := by
        intro x
        rw [Function.update_self]
        congr 3
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ l := by
          intro h
          subst h
          exact hnotmem hk
        exact Function.update_of_ne hkne x P
      simp_rw [hconst]
      simp only [↓reduceIte]
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (P l) := hasDerivAt_id (P l)
      exact (hid.mul_const (ϕ l / (∏ k : Fin L with k < l, P k) ^ ch.m)).congr_deriv (one_mul _)
    · rw [ite_eq_right hln]
      by_cases hnl : n < l
      · rw [ite_eq_left hnl]
        have hmem : n ∈ Finset.univ.filter (fun k : Fin L ↦ k < l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ n, hnl⟩
        have hrpow := (hasDerivAt_prod_update_rpow_neg
          (Finset.univ.filter (fun k : Fin L ↦ k < l)) P hP n hmem ch.m).const_mul (P l * ϕ l)
        have hderiv :
            (P l * ϕ l) * ((-ch.m / P n) * (∏ k : Fin L with k < l, P k) ^ (-ch.m)) =
            -(ch.m / P n) * roundPower scheme ch R P l := by
          simp only [roundPower, Real.rpow_neg (Finset.prod_pos fun k _ ↦ hP k).le, div_eq_mul_inv]
          change (P l * ϕ l) * ((-ch.m / P n) * ((∏ k : Fin L with k < l, P k) ^ ch.m)⁻¹) = _
          ring
        rw [hderiv] at hrpow
        refine hrpow.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (hP n)] with x hx
        rw [Function.update_of_ne hln x P]
        have hprod_pos : 0 < ∏ k : Fin L with k < l, Function.update P n x k :=
          prod_update_pos (Finset.univ.filter (fun k : Fin L ↦ k < l)) P hP n hx
        simp only [Real.rpow_neg hprod_pos.le, div_eq_mul_inv]
        ring
      · rw [ite_eq_right hnl]
        have hnotmem : n ∉ Finset.univ.filter (fun k : Fin L ↦ k < l) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hnl
        have hconst : ∀ x : ℝ,
            Function.update P n x l *
              (ϕ l / (∏ k : Fin L with k < l, Function.update P n x k) ^ ch.m) =
            P l * (ϕ l / (∏ k : Fin L with k < l, P k) ^ ch.m) := by
          intro x
          rw [Function.update_of_ne hln x P]
          congr 3
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkne : k ≠ n := by
            intro h
            subst h
            exact hnotmem hk
          exact Function.update_of_ne hkne x P
        simp_rw [hconst]
        exact hasDerivAt_const (P n) _
  have hterm1_eq :
      (∑ l : Fin L,
        if l = n then ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m
        else if n < l then -(ch.m / P n) * roundPower scheme ch R P l
        else 0) =
      ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m -
        (ch.m / P n) * ∑ l : Fin L with n < l, roundPower scheme ch R P l := by
    have hsplit_n :
        (∑ l : Fin L,
          if l = n then ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m
          else if n < l then -(ch.m / P n) * roundPower scheme ch R P l
          else 0) =
        (ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m) +
        ∑ l ∈ Finset.univ.erase n,
          if n < l then -(ch.m / P n) * roundPower scheme ch R P l else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), ite_eq_left rfl]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hl).1]
    have herase_eq :
        (∑ l ∈ Finset.univ.erase n,
          if n < l then -(ch.m / P n) * roundPower scheme ch R P l else 0) =
        ∑ l : Fin L, if n < l then -(ch.m / P n) * roundPower scheme ch R P l else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
        ite_eq_right (lt_irrefl n), zero_add]
    rw [hsplit_n, herase_eq, ← Finset.sum_filter, ← Finset.mul_sum]
    ring
  rw [hterm1_eq] at hterm1
  have hterm2 :
      HasDerivAt
        (fun x : ℝ ↦ μ * (asymOutage scheme ch R L (Function.update P n x) - ε))
        (-(ch.m / P n) * (μ * asymOutage scheme ch R L P))
        (P n) := by
    have hrpow := ((hasDerivAt_prod_update_rpow_neg
      Finset.univ P hP n (Finset.mem_univ n) ch.m).const_mul (μ * ϕ L)).sub_const (μ * ε)
    have hderiv :
        (μ * ϕ L) * ((-ch.m / P n) * (∏ k : Fin L, P k) ^ (-ch.m)) =
        -(ch.m / P n) * (μ * asymOutage scheme ch R L P) := by
      simp only [asymOutage_def, Real.rpow_neg (Finset.prod_pos fun k _ ↦ hP k).le, div_eq_mul_inv]
      change (μ * ϕ L) * ((-ch.m / P n) * ((∏ k : Fin L, P k) ^ ch.m)⁻¹) = _
      ring
    rw [hderiv] at hrpow
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (hP n)] with x hx
    simp only [asymOutage_def]
    have hprod_pos : 0 < ∏ k : Fin L, Function.update P n x k :=
      prod_update_pos Finset.univ P hP n hx
    rw [Real.rpow_neg hprod_pos.le, div_eq_mul_inv]
    change μ * (ϕ L * ((∏ k : Fin L, Function.update P n x k) ^ ch.m)⁻¹ - ε) =
      μ * ϕ L * ((∏ k : Fin L, Function.update P n x k) ^ ch.m)⁻¹ - μ * ε
    ring
  have hterm3 :
      HasDerivAt (fun x : ℝ ↦ ∑ l : Fin L, ν l * Function.update P n x l) (ν n) (P n) := by
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ l : Fin L, ν l * Function.update P n x l)
        (∑ l : Fin L, if l = n then ν n else 0) (P n) := by
      refine HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun l x ↦ ν l * Function.update P n x l) fun l _ ↦ ?_
      by_cases hln : l = n
      · subst hln
        simp_rw [Function.update_self]
        simp only [↓reduceIte]
        have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (P l) := hasDerivAt_id (P l)
        exact (hid.const_mul (ν l)).congr_deriv (mul_one _)
      · simp_rw [Function.update_of_ne hln _ P, ite_eq_right hln]
        exact hasDerivAt_const (P n) _
    simpa using hsum
  simp_rw [powerLagrangian_def, avgTotalPower_def]
  exact ((hterm1.add hterm2).sub hterm3).congr_deriv (by ring)

/-- First KKT stationarity condition (Eq. (21)): the partial derivative of the
Lagrangian `powerLagrangian` with respect to $P_n$ vanishes at $(P^*, \mu^*, 0)$. -/
theorem hasDerivAt_powerLagrangian_optPower {scheme : HarqScheme} {ch : NakagamiChannel}
    {R ε : ℝ} {L : ℕ} (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) (n : Fin L) :
    HasDerivAt
      (fun x : ℝ ↦ powerLagrangian scheme ch R ε L
        (Function.update (optPower scheme ch R ε L) n x)
        (optMultiplier scheme ch R ε L) (fun _ ↦ 0))
      0 (optPower scheme ch R ε L n) := by
  let P : Fin L → ℝ := optPower scheme ch R ε L
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  let μ : ℝ := optMultiplier scheme ch R ε L
  have hP_pos : ∀ k, 0 < P k := optPower_pos hR hε
  have hd := hasDerivAt_powerLagrangian scheme ch R ε P hP_pos μ (fun _ ↦ 0) n
  have hzero :
      ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m -
        (ch.m / P n) * ∑ l : Fin L with n < l, roundPower scheme ch R P l -
        (ch.m / P n) * (μ * asymOutage scheme ch R L P) - 0 = 0 := by
    let last : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
    have hPn_ne : P n ≠ 0 := (hP_pos n).ne'
    have hm_ne : ch.m ≠ 0 := ch.m_pos.ne'
    have hfirst :
        ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m =
        (ch.m + 1) ^ (L - 1 - (n : ℕ)) * roundPower scheme ch R P last / P n := by
      have hrp := roundPower_optPower_eq scheme ch hL hR hε n
      simp only [roundPower] at hrp ⊢
      change P n * (ϕ n / (∏ k : Fin L with k < n, P k) ^ ch.m) = _ at hrp
      rw [← hrp, mul_div_cancel_left₀ _ hPn_ne]
    have hsum_gt :
        (∑ l : Fin L with n < l, roundPower scheme ch R P l) =
        (((ch.m + 1) ^ (L - 1 - (n : ℕ)) - 1) / ch.m) * roundPower scheme ch R P last := by
      rw [Finset.sum_congr rfl fun l _ ↦ roundPower_optPower_eq scheme ch hL hR hε l,
        ← Finset.sum_mul]
      congr 1
      have hbij :
          (∑ l : Fin L with n < l, (ch.m + 1) ^ (L - 1 - (l : ℕ))) =
          ∑ j ∈ Finset.range (L - 1 - (n : ℕ)), (ch.m + 1) ^ j := by
        refine Finset.sum_bij (fun (l : Fin L) _ ↦ L - 1 - (l : ℕ))
          (fun l hl ↦ ?_)
          (fun a ha b hb h ↦ ?_)
          (fun j hj ↦ ?_)
          (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl
          exact Finset.mem_range.mpr (by omega)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
          exact Fin.ext (by omega)
        · rw [Finset.mem_range] at hj
          refine ⟨⟨L - 1 - j, by omega⟩, ?_, by simp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          omega
      have hm1_ne : ch.m + 1 ≠ 1 := by linarith [ch.m_pos]
      rw [hbij, geom_sum_eq hm1_ne]
      congr 1
      ring
    have hmu :
        μ * asymOutage scheme ch R L P = roundPower scheme ch R P last / ch.m := by
      rw [optPower_outage_eq hL hR hε, roundPower_optPower_last scheme ch hL hR hε]
      simp only [μ, optMultiplier_def]
      have hϕL_ne : asymOutageCoeff scheme ch R L ≠ 0 := (asymOutageCoeff_pos hR).ne'
      field_simp
    rw [hfirst, hsum_gt, hmu]
    field_simp
    ring
  rw [hzero] at hd
  exact hd

/-- Second KKT complementary slackness condition (Eq. (22)):
$\mu^* (p_{out, L}(P^*) - \varepsilon) = 0$. -/
theorem kkt2_optPower {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) :
    optMultiplier scheme ch R ε L *
      (asymOutage scheme ch R L (optPower scheme ch R ε L) - ε) = 0 := by
  rw [optPower_outage_eq hL hR hε, sub_self, mul_zero]

/-- Third KKT complementary slackness condition (Eq. (23)):
$\nu_l^* P_l^* = 0$ with optimal multipliers $\nu_l^* = 0$. -/
theorem kkt3_optPower {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (l : Fin L) :
    (0 : ℝ) * optPower scheme ch R ε L l = 0 :=
  zero_mul (optPower scheme ch R ε L l)

/-! ### Global optimality and strict uniqueness (Theorem 4) -/

private lemma prod_eq_prod_roundPower_div {ch : NakagamiChannel} {L : ℕ}
    (P : Fin L → ℝ) (hP : ∀ k, 0 < P k) :
    (∏ k : Fin L, P k) =
      ∏ l : Fin L,
        (P l / (∏ k : Fin L with k < l, P k) ^ ch.m) ^ ((ch.m + 1) ^ (L - 1 - (l : ℕ))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    let P' : Fin L → ℝ := fun k ↦ P k.castSucc
    have hP' : ∀ k, 0 < P' k := fun k ↦ hP k.castSucc
    have ih' := ih P' hP'
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast_filter :
        Finset.univ.filter (fun k : Fin (L + 1) ↦ k < Fin.last L) =
        Finset.univ.map Fin.castSuccEmb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castSuccEmb, Fin.lt_def, Fin.val_last]
      constructor
      · intro hk
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    have hlast_prod :
        (∏ k : Fin (L + 1) with k < Fin.last L, P k) = ∏ k : Fin L, P' k := by
      rw [hlast_filter, Finset.prod_map]
      rfl
    have hcast_prod :
        (∏ l : Fin L,
          (P l.castSucc / (∏ k : Fin (L + 1) with k < l.castSucc, P k) ^ ch.m) ^
            ((ch.m + 1) ^ (L + 1 - 1 - (l.castSucc : ℕ)))) =
        (∏ k : Fin L, P' k) ^ (ch.m + 1) := by
      have hterm : ∀ l : Fin L,
          (P l.castSucc / (∏ k : Fin (L + 1) with k < l.castSucc, P k) ^ ch.m) ^
            ((ch.m + 1) ^ (L + 1 - 1 - (l.castSucc : ℕ))) =
          ((P' l / (∏ k : Fin L with k < l, P' k) ^ ch.m) ^ ((ch.m + 1) ^ (L - 1 - (l : ℕ)))) ^
            (ch.m + 1) := by
        intro l
        have hsub_filter :
            Finset.univ.filter (fun k : Fin (L + 1) ↦ k < l.castSucc) =
            (Finset.univ.filter (fun k : Fin L ↦ k < l)).map Fin.castSuccEmb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.coe_castSuccEmb, Fin.lt_def, Fin.val_castSucc]
          constructor
          · intro hk
            exact ⟨⟨k, lt_trans hk l.isLt⟩, hk, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            exact hj
        have hsub_prod :
            (∏ k : Fin (L + 1) with k < l.castSucc, P k) =
            ∏ k : Fin L with k < l, P' k := by
          rw [hsub_filter, Finset.prod_map]
          rfl
        have hbase_nn : 0 ≤ P' l / (∏ k : Fin L with k < l, P' k) ^ ch.m :=
          div_nonneg (hP' l).le (Real.rpow_nonneg (Finset.prod_pos fun k _ ↦ hP' k).le _)
        have hexp : L + 1 - 1 - (l.castSucc : ℕ) = (L - 1 - (l : ℕ)) + 1 := by
          simp only [Fin.val_castSucc]
          omega
        rw [hsub_prod, hexp, pow_succ, ← Real.rpow_mul hbase_nn]
      simp_rw [hterm]
      rw [← prod_rpow Finset.univ _ (fun l _ ↦
        Real.rpow_nonneg (div_nonneg (hP' l).le
          (Real.rpow_nonneg (Finset.prod_pos fun k _ ↦ hP' k).le _)) _) (ch.m + 1),
        ← ih']
    have hlast_exp : L + 1 - 1 - (Fin.last L : ℕ) = 0 := by
      simp
    rw [hcast_prod, hlast_prod, hlast_exp, pow_zero, Real.rpow_one]
    have hprod'_pos : 0 < ∏ k : Fin L, P' k := Finset.prod_pos fun k _ ↦ hP' k
    have hprod'_add :
        (∏ k : Fin L, P' k) ^ (ch.m + 1) = (∏ k : Fin L, P' k) ^ ch.m * ∏ k : Fin L, P' k :=
      Real.rpow_add_one hprod'_pos.ne' ch.m
    have hprod'_pow_ne : (∏ k : Fin L, P' k) ^ ch.m ≠ 0 :=
      (Real.rpow_pos_of_pos hprod'_pos _).ne'
    rw [hprod'_add]
    change (∏ k : Fin L, P' k) * P (Fin.last L) =
      ((∏ k : Fin L, P' k) ^ ch.m * ∏ k : Fin L, P' k) *
        (P (Fin.last L) / (∏ k : Fin L, P' k) ^ ch.m)
    field_simp

private def optWeight (ch : NakagamiChannel) (L : ℕ) (l : Fin L) : ℝ :=
  ch.m * (ch.m + 1) ^ (L - 1 - (l : ℕ)) / ((ch.m + 1) ^ L - 1)

private lemma optWeight_pos {ch : NakagamiChannel} {L : ℕ} (hL : 0 < L) (l : Fin L) :
    0 < optWeight ch L l := by
  have hm : 0 < ch.m := ch.m_pos
  have hm1_gt1 : 1 < ch.m + 1 := by linarith
  have hm1L_gt1 : 1 < (ch.m + 1) ^ L := one_lt_pow₀ hm1_gt1 hL.ne'
  exact div_pos (mul_pos hm (pow_pos (by linarith) _)) (sub_pos.mpr hm1L_gt1)

private lemma sum_optWeight {ch : NakagamiChannel} {L : ℕ} (hL : 0 < L) :
    ∑ l : Fin L, optWeight ch L l = 1 := by
  simp only [optWeight, ← Finset.sum_div, ← Finset.mul_sum,
    sum_fin_reflect L (fun j ↦ (ch.m + 1) ^ j)]
  have hm1_ne : ch.m + 1 ≠ 1 := by linarith [ch.m_pos]
  rw [geom_sum_eq hm1_ne]
  have hm1_sub : ch.m + 1 - 1 = ch.m := by ring
  rw [hm1_sub]
  have hm_ne : ch.m ≠ 0 := ch.m_pos.ne'
  have hm1_gt1 : 1 < ch.m + 1 := by linarith [ch.m_pos]
  have hm1L_ne : (ch.m + 1) ^ L - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hm1_gt1 hL.ne').ne'
  field_simp

private def amgmArg (scheme : HarqScheme) (ch : NakagamiChannel) (R : ℝ) {L : ℕ}
    (P : Fin L → ℝ) (l : Fin L) : ℝ :=
  roundPower scheme ch R P l / optWeight ch L l

private lemma amgmArg_pos {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) {P : Fin L → ℝ} (hP : ∀ k, 0 < P k) (l : Fin L) :
    0 < amgmArg scheme ch R P l :=
  div_pos (roundPower_pos hR hP l) (optWeight_pos hL l)

private lemma sum_optWeight_mul_amgmArg {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ}
    {L : ℕ} (hL : 0 < L) (P : Fin L → ℝ) :
    ∑ l : Fin L, optWeight ch L l * amgmArg scheme ch R P l = avgTotalPower scheme ch R L P := by
  rw [avgTotalPower_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hw_ne : optWeight ch L l ≠ 0 := (optWeight_pos hL l).ne'
  simp only [amgmArg, roundPower]
  field_simp

private lemma amgmArg_optPower {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) (l : Fin L) :
    amgmArg scheme ch R (optPower scheme ch R ε L) l = optAvgPower scheme ch R ε L := by
  rw [amgmArg, roundPower_optPower_eq scheme ch hL hR hε l,
    roundPower_optPower_last scheme ch hL hR hε, optWeight, optAvgPower_def]
  have hm_ne : ch.m ≠ 0 := ch.m_pos.ne'
  have hm1_pow_ne : (ch.m + 1) ^ (L - 1 - (l : ℕ)) ≠ 0 :=
    pow_ne_zero _ (by linarith [ch.m_pos])
  have hm1_gt1 : 1 < ch.m + 1 := by linarith [ch.m_pos]
  have hm1L_ne : (ch.m + 1) ^ L - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hm1_gt1 hL.ne').ne'
  have hϕL_ne : asymOutageCoeff scheme ch R L ≠ 0 := (asymOutageCoeff_pos hR).ne'
  field_simp

private lemma geom_mean_amgmArg_eq {scheme : HarqScheme} {ch : NakagamiChannel} {R : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) {P : Fin L → ℝ} (hP : ∀ k, 0 < P k) :
    (∏ l : Fin L, amgmArg scheme ch R P l ^ optWeight ch L l) =
      (∏ l : Fin L, (asymOutageCoeff scheme ch R l / optWeight ch L l) ^ optWeight ch L l) *
        ((∏ k : Fin L, P k) ^ ch.m) ^ ((1 : ℝ) / ((ch.m + 1) ^ L - 1)) := by
  let ϕ : ℕ → ℝ := asymOutageCoeff scheme ch R
  let w : Fin L → ℝ := optWeight ch L
  let Q : Fin L → ℝ := fun l ↦ P l / (∏ k : Fin L with k < l, P k) ^ ch.m
  have hQ_pos : ∀ l, 0 < Q l := fun l ↦
    div_pos (hP l) (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hP k) _)
  have hϕ_pos : ∀ l, 0 < ϕ l := fun l ↦ asymOutageCoeff_pos hR
  have hw_pos : ∀ l, 0 < w l := fun l ↦ optWeight_pos hL l
  have hsplit :
      (∏ l : Fin L, amgmArg scheme ch R P l ^ w l) =
      (∏ l : Fin L, (ϕ l / w l) ^ w l) * (∏ l : Fin L, Q l ^ w l) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hbase : amgmArg scheme ch R P l = (ϕ l / w l) * Q l := by
      simp only [amgmArg, roundPower, Q, ϕ, w]
      ring
    rw [hbase, Real.mul_rpow (div_pos (hϕ_pos l) (hw_pos l)).le (hQ_pos l).le]
  rw [hsplit]
  congr 1
  let c : ℝ := ch.m / ((ch.m + 1) ^ L - 1)
  have hm1_gt1 : 1 < ch.m + 1 := by linarith [ch.m_pos]
  have hm1L_pos : 0 < (ch.m + 1) ^ L - 1 := sub_pos.mpr (one_lt_pow₀ hm1_gt1 hL.ne')
  have hc_pos : 0 < c := div_pos ch.m_pos hm1L_pos
  have hQ_pow :
      (∏ l : Fin L, Q l ^ w l) =
      (∏ l : Fin L, Q l ^ ((ch.m + 1) ^ (L - 1 - (l : ℕ)))) ^ c := by
    rw [prod_rpow Finset.univ _ (fun l _ ↦ Real.rpow_nonneg (hQ_pos l).le _) c]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← Real.rpow_mul (hQ_pos l).le]
    congr 1
    simp only [w, optWeight, c]
    ring
  rw [hQ_pow, ← prod_eq_prod_roundPower_div P hP]
  have hprod_pos : 0 < ∏ k : Fin L, P k := Finset.prod_pos fun k _ ↦ hP k
  rw [← Real.rpow_mul hprod_pos.le]
  congr 1
  simp only [c]
  ring

private lemma geom_mean_amgmArg_ge {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) {P : Fin L → ℝ} (hP : ∀ k, 0 < P k)
    (hout : asymOutage scheme ch R L P ≤ ε) :
    optAvgPower scheme ch R ε L ≤ ∏ l : Fin L, amgmArg scheme ch R P l ^ optWeight ch L l := by
  let Pstar : Fin L → ℝ := optPower scheme ch R ε L
  have hPstar_pos : ∀ k, 0 < Pstar k := optPower_pos hR hε
  have hstar_gm :
      (∏ l : Fin L, amgmArg scheme ch R Pstar l ^ optWeight ch L l) =
      optAvgPower scheme ch R ε L := by
    have hconst : ∀ l : Fin L,
        amgmArg scheme ch R Pstar l ^ optWeight ch L l =
        optAvgPower scheme ch R ε L ^ optWeight ch L l := fun l ↦ by
      rw [amgmArg_optPower hL hR hε l]
    simp_rw [hconst]
    have hopt_pos : 0 < optAvgPower scheme ch R ε L := by
      rw [← amgmArg_optPower hL hR hε ⟨0, hL⟩]
      exact amgmArg_pos hL hR hPstar_pos ⟨0, hL⟩
    rw [← Real.rpow_sum_of_pos hopt_pos, sum_optWeight hL, Real.rpow_one]
  rw [← hstar_gm, geom_mean_amgmArg_eq hL hR hPstar_pos, geom_mean_amgmArg_eq hL hR hP]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun l _ ↦
    Real.rpow_nonneg (div_pos (asymOutageCoeff_pos hR) (optWeight_pos hL l)).le _)
  have hm1_gt1 : 1 < ch.m + 1 := by linarith [ch.m_pos]
  have hm1L_pos : 0 < (ch.m + 1) ^ L - 1 := sub_pos.mpr (one_lt_pow₀ hm1_gt1 hL.ne')
  have hexp_nn : 0 ≤ (1 : ℝ) / ((ch.m + 1) ^ L - 1) := div_nonneg zero_le_one hm1L_pos.le
  have hprod_star_pos : 0 < (∏ k : Fin L, Pstar k) ^ ch.m :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hPstar_pos k) _
  refine Real.rpow_le_rpow hprod_star_pos.le ?_ hexp_nn
  have hout_star : asymOutageCoeff scheme ch R L / (∏ k : Fin L, Pstar k) ^ ch.m = ε := by
    simpa [asymOutage_def, Pstar] using optPower_outage_eq hL hR hε
  have hout_P : asymOutageCoeff scheme ch R L / (∏ k : Fin L, P k) ^ ch.m ≤ ε := by
    simpa [asymOutage_def] using hout
  have hprod_P_pos : 0 < (∏ k : Fin L, P k) ^ ch.m :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hP k) _
  have hstar_eq : (∏ k : Fin L, Pstar k) ^ ch.m = asymOutageCoeff scheme ch R L / ε := by
    rw [← hout_star, div_div_cancel₀ (asymOutageCoeff_pos hR).ne']
  rw [hstar_eq, div_le_iff₀ hε]
  calc
    asymOutageCoeff scheme ch R L
      = (asymOutageCoeff scheme ch R L / (∏ k : Fin L, P k) ^ ch.m) *
          (∏ k : Fin L, P k) ^ ch.m := (div_mul_cancel₀ _ hprod_P_pos.ne').symm
    _ ≤ ε * (∏ k : Fin L, P k) ^ ch.m :=
        mul_le_mul_of_nonneg_right hout_P hprod_P_pos.le
    _ = (∏ k : Fin L, P k) ^ ch.m * ε := mul_comm _ _

/-- Global optimality of `optPower` (Theorem 4): for any strictly
positive power vector $P$ satisfying $p_{out, L}(P) \le \varepsilon$, the average total power
satisfies $\bar{P}^* \le \bar{P}(P)$. -/
theorem optPower_optimal {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) (P : Fin L → ℝ) (hP : ∀ k, 0 < P k)
    (hout : asymOutage scheme ch R L P ≤ ε) :
    optAvgPower scheme ch R ε L ≤ avgTotalPower scheme ch R L P := by
  have hamgm :
      (∏ l : Fin L, amgmArg scheme ch R P l ^ optWeight ch L l) ≤
      ∑ l : Fin L, optWeight ch L l * amgmArg scheme ch R P l :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (optWeight ch L) (amgmArg scheme ch R P)
      (fun l _ ↦ (optWeight_pos hL l).le) (sum_optWeight hL)
      (fun l _ ↦ (amgmArg_pos hL hR hP l).le)
  rw [sum_optWeight_mul_amgmArg hL P] at hamgm
  exact le_trans (geom_mean_amgmArg_ge hL hR hε hP hout) hamgm

/-- Strict uniqueness of the optimal power allocation (Theorem 4): if a
strictly positive feasible power vector $P$ attains $\bar{P}(P) = \bar{P}^*$, then $P = P^*$. -/
theorem optPower_unique {scheme : HarqScheme} {ch : NakagamiChannel} {R ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) (P : Fin L → ℝ) (hP : ∀ k, 0 < P k)
    (hout : asymOutage scheme ch R L P ≤ ε)
    (havg : avgTotalPower scheme ch R L P = optAvgPower scheme ch R ε L) :
    P = optPower scheme ch R ε L := by
  let Pstar : Fin L → ℝ := optPower scheme ch R ε L
  have hPstar_pos : ∀ k, 0 < Pstar k := optPower_pos hR hε
  have hamgm_le :
      (∏ l : Fin L, amgmArg scheme ch R P l ^ optWeight ch L l) ≤
      ∑ l : Fin L, optWeight ch L l * amgmArg scheme ch R P l :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (optWeight ch L) (amgmArg scheme ch R P)
      (fun l _ ↦ (optWeight_pos hL l).le) (sum_optWeight hL)
      (fun l _ ↦ (amgmArg_pos hL hR hP l).le)
  have hge :
      optAvgPower scheme ch R ε L ≤ ∏ l : Fin L, amgmArg scheme ch R P l ^ optWeight ch L l :=
    geom_mean_amgmArg_ge hL hR hε hP hout
  have hamgm_eq :
      (∏ l : Fin L, amgmArg scheme ch R P l ^ optWeight ch L l) =
      ∑ l : Fin L, optWeight ch L l * amgmArg scheme ch R P l := by
    rw [sum_optWeight_mul_amgmArg hL P, havg] at hamgm_le ⊢
    exact le_antisymm hamgm_le hge
  have hiff := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ
    (optWeight ch L) (amgmArg scheme ch R P)
    (fun l _ ↦ (optWeight_pos hL l).le) (sum_optWeight hL)
    (fun l _ ↦ (amgmArg_pos hL hR hP l).le)).mp hamgm_eq
  have hround_eq : ∀ l : Fin L,
      roundPower scheme ch R P l = roundPower scheme ch R Pstar l := by
    intro l
    have harg_eq : amgmArg scheme ch R P l = optAvgPower scheme ch R ε L := by
      have hl := hiff l (Finset.mem_univ l) (optWeight_pos hL l).ne'
      rwa [sum_optWeight_mul_amgmArg hL P, havg] at hl
    have harg_star : amgmArg scheme ch R Pstar l = optAvgPower scheme ch R ε L :=
      amgmArg_optPower hL hR hε l
    have hdiv_eq :
        roundPower scheme ch R P l / optWeight ch L l =
        roundPower scheme ch R Pstar l / optWeight ch L l :=
      harg_eq.trans harg_star.symm
    exact (div_left_inj₀ (optWeight_pos hL l).ne').mp hdiv_eq
  have hval_eq : ∀ (k : ℕ) (hk : k < L), P ⟨k, hk⟩ = Pstar ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let l : Fin L := ⟨k, hk⟩
      have hrp := hround_eq l
      simp only [roundPower] at hrp
      have hprod_eq :
          (∏ j : Fin L with j < l, P j) = ∏ j : Fin L with j < l, Pstar j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_lt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
        have hj_eq : j = ⟨(j : ℕ), j.isLt⟩ := Fin.ext rfl
        rw [hj_eq]
        exact ih (j : ℕ) hj_lt j.isLt
      have hϕ_pos : 0 < asymOutageCoeff scheme ch R k := asymOutageCoeff_pos hR
      have hpre_pos : 0 < (∏ j : Fin L with j < l, Pstar j) ^ ch.m :=
        Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hPstar_pos j) _
      have hfac_ne :
          asymOutageCoeff scheme ch R k / (∏ j : Fin L with j < l, Pstar j) ^ ch.m ≠ 0 :=
        (div_pos hϕ_pos hpre_pos).ne'
      change P l * (asymOutageCoeff scheme ch R k / (∏ j : Fin L with j < l, P j) ^ ch.m) =
        Pstar l * (asymOutageCoeff scheme ch R k / (∏ j : Fin L with j < l, Pstar j) ^ ch.m)
        at hrp
      rw [hprod_eq] at hrp
      exact mul_right_cancel₀ hfac_ne hrp
  ext n
  exact hval_eq n.1 n.2

end Papers.arxiv_2209_14768

end
