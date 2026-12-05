module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, Qing Zhao,
"Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering",
arXiv:2208.09781 (v5), https://arxiv.org/abs/2208.09781 (DOI: 10.1109/TSTE.2024.3417249).
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2208_09781.Formulation

/-!
# Optimal Prosumer Decisions under Relaxation of the Sandwiched Salvage Value Condition

This module formalizes Appendix C (`AppendixB_v7.tex`, Propositions 2–4) of Ahmed S. Alahmed,
Lang Tong, and Qing Zhao, *Co-Optimizing Distributed Energy Resources in Linear Complexity under Net
Energy Metering* (`arXiv:2208.09781v5`), characterizing optimal single-stage storage-consumption
co-optimization policies when the sandwiched salvage value condition is relaxed.

## Main declarations

- **Proposition 2 / Case 1 policies (both efficiency-adjusted salvage values outside
  $[\pi_t^-, \pi_t^+]$)**: `case1OptDeviceConsumption`, `case1OptNetConsumption`,
  `prop_PolicyCase1a_maximizes_stageCooptObjective`, `prop_PolicyCase1a_unique_maximizer`,
  `prop_PolicyCase1b_maximizes_stageCooptObjective`, `prop_PolicyCase1b_unique_maximizer`,
  `prop_PolicyCase1c_maximizes_stageCooptObjective`, `prop_PolicyCase1c_unique_maximizer`,
  `case1OptNetConsumption_eq_zero_iff`, `case1_netZeroZone_length`.
- **Proposition 3 / Case 2 policy ($\tau \gamma \le \pi_t^- \le \gamma / \rho \le \pi_t^+$,
  never charges)**: `case2OptStorageControl`, `case2OptDeviceConsumption`,
  `case2OptNetConsumption`, `case2Opt_eq_le_thresholds`,
  `prop_PolicyCase2_maximizes_stageCooptObjective`, `prop_PolicyCase2_unique_maximizer`.
- **Proposition 4 / Case 3 policy ($\pi_t^- \le \tau \gamma \le \pi_t^+ \le \gamma / \rho$,
  never discharges)**: `case3OptStorageControl`, `case3OptDeviceConsumption`,
  `case3OptNetConsumption`, `prop_PolicyCase3_maximizes_stageCooptObjective`,
  `prop_PolicyCase3_unique_maximizer`.
- **Exhaustive six-regime stagewise classification**: `salvage_regime_classification`.
- **Boundary and regime-condition counterexamples**:
  `errata_prop_PolicyCase1_horizonExtrema_discrepancy`,
  `errata_prop_PolicyCase2_netConsumption_zero_discrepancy`,
  `errata_prop_PolicyCase3_netConsumption_device_discrepancy` (see `README.md` Formalization Notes).

## Source correspondence

- `AppendixB_v7.tex` (Appendix C):
  - Six-regime salvage classification: `salvage_regime_classification`.
  - Proposition 2 (Optimal Policy under Case 1):
    `case1OptDeviceConsumption`, `case1OptNetConsumption`,
    `case1OptDeviceConsumption_mem_consumptionSet`, `case1OptDeviceConsumption_eq_ite`,
    `netConsumption_case1OptDeviceConsumption`, `monotone_case1OptDeviceConsumption`,
    `antitone_case1OptNetConsumption`, `prop_PolicyCase1a_maximizes_stageCooptObjective`,
    `prop_PolicyCase1a_unique_maximizer`, `prop_PolicyCase1b_maximizes_stageCooptObjective`,
    `prop_PolicyCase1b_unique_maximizer`, `prop_PolicyCase1c_maximizes_stageCooptObjective`,
    `prop_PolicyCase1c_unique_maximizer`, `case1OptNetConsumption_eq_zero_iff`,
    `case1_netZeroZone_length`.
  - Proposition 3 (Optimal Policy under Case 2): `case2OptStorageControl`,
    `case2OptDeviceConsumption`, `case2OptNetConsumption`, `case2Opt_eq_le_thresholds`,
    `case2OptDeviceConsumption_mem_consumptionSet`, `case2OptStorageControl_nonpos`,
    `case2OptStorageControl_mem_Icc`, `netConsumption_case2Opt`,
    `monotoneOn_case2OptStorageControl`, `monotoneOn_case2OptDeviceConsumption`,
    `antitoneOn_case2OptNetConsumption`, `prop_PolicyCase2_maximizes_stageCooptObjective`,
    `prop_PolicyCase2_unique_maximizer`.
  - Proposition 4 (Optimal Policy under Case 3): `case3OptStorageControl`,
    `case3OptDeviceConsumption`, `case3OptNetConsumption`,
    `case3OptDeviceConsumption_mem_consumptionSet`, `case3OptStorageControl_nonneg`,
    `case3OptStorageControl_mem_Icc`, `netConsumption_case3Opt`,
    `monotone_case3OptStorageControl`, `monotone_case3OptDeviceConsumption`,
    `antitone_case3OptNetConsumption`, `prop_PolicyCase3_maximizes_stageCooptObjective`,
    `prop_PolicyCase3_unique_maximizer`.
-/

public section

namespace Papers.arxiv_2208_09781

/-! ### Shared Lagrangian Optimality and Uniqueness Helpers -/

private lemma stageCooptObjective_le_of_shadow_price {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma lam : ℝ} {dStar d : Fin K → ℝ}
    {eStar e g : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hlam : lam ∈ Set.Icc piMinus piPlus)
    (hdStar : ∀ k, dStar k = invMarginalUtility LInv dBar k lam)
    (heStar : gamma * socDelta tau rho e - lam * e ≤ gamma * socDelta tau rho eStar - lam * eStar)
    (hNem : nemPayment piPlus piMinus 0 (netConsumption dStar eStar g) -
      lam * netConsumption dStar eStar g = 0)
    (hd : d ∈ consumptionSet dBar) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma dStar eStar g := by
  rw [stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam d e g,
    stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam dStar eStar g, hNem]
  have h_sum : (∑ k, (U k (d k) - lam * d k)) ≤ ∑ k, (U k (dStar k) - lam * dStar k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hdStar k]
    exact device_utility_sub_linear_le_invMarginalUtility (hdBar k) (hDeriv k) (hAnti k)
      (hRightInv k) lam (mem_consumptionSet_iff.mp hd k)
  linarith [lam_mul_le_nemPayment hlam.1 hlam.2 (netConsumption d e g)]

private lemma eq_of_stageCooptObjective_ge_of_shadow_price {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma lam : ℝ} {dStar d : Fin K → ℝ}
    {eStar e g : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hlam : lam ∈ Set.Icc piMinus piPlus)
    (hdStar : ∀ k, dStar k = invMarginalUtility LInv dBar k lam)
    (heStar : gamma * socDelta tau rho e - lam * e ≤ gamma * socDelta tau rho eStar - lam * eStar)
    (hNem : nemPayment piPlus piMinus 0 (netConsumption dStar eStar g) -
      lam * netConsumption dStar eStar g = 0)
    (hStrictE : e ≠ eStar →
      gamma * socDelta tau rho e - lam * e < gamma * socDelta tau rho eStar - lam * eStar ∨
        (netConsumption dStar eStar g = 0 ∧ piMinus < lam ∧ lam < piPlus))
    (hd : d ∈ consumptionSet dBar)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma dStar eStar g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = dStar ∧ e = eStar := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  have h_decomp_d := stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam d e g
  have h_decomp_s :=
    stageCooptObjective_lagrangian_decomp U piPlus piMinus tau rho gamma lam dStar eStar g
  have h_nem := lam_mul_le_nemPayment hlam.1 hlam.2 (netConsumption d e g)
  have hd_eq : d = dStar := by
    by_contra hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have h_lt : (∑ k, (U k (d k) - lam * d k)) < ∑ k, (U k (dStar k) - lam * dStar k) := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · rw [hdStar k]
        exact device_utility_sub_linear_le_invMarginalUtility (hdBar k) (hDeriv k) (hAnti k)
          (hRightInv k) lam (mem_consumptionSet_iff.mp hd k)
      · rw [hdStar k₀]
        exact device_utility_sub_linear_lt_invMarginalUtility (hdBar k₀) (hDeriv k₀)
          (hStrictAnti k₀) (hRightInv k₀) lam (mem_consumptionSet_iff.mp hd k₀)
          (by rwa [← hdStar k₀])
    linarith
  refine ⟨hd_eq, ?_⟩
  by_contra he_ne
  rw [hd_eq] at hMax h_decomp_d h_nem
  rcases hStrictE he_ne with h_stor_lt | ⟨hz0, hlo, hhi⟩
  · linarith
  · have hz_ne : netConsumption dStar e g ≠ 0 := fun hz ↦
      he_ne (by rw [netConsumption_def] at hz0 hz; linarith)
    linarith [nemPayment_sub_lam_mul_pos_of_ne_zero hlo hhi hz_ne]

/-! ### Case 1 Policies: Constant Storage Action Outside $[\pi_t^-, \pi_t^+]$ -/

/-- Optimal device consumption schedule $d_{tk}^\ast(g_t)$ under a constant storage action
$e^\ast$, obtained by evaluating `noStorageOptDeviceConsumption` at $g_t - e^\ast$. -/
noncomputable def case1OptDeviceConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eStar g : ℝ) (k : Fin K) : ℝ :=
  noStorageOptDeviceConsumption LInv dBar piPlus piMinus (g - eStar) k

theorem case1OptDeviceConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eStar g : ℝ) (k : Fin K) :
    case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g k =
      noStorageOptDeviceConsumption LInv dBar piPlus piMinus (g - eStar) k := by rfl

/-- Optimal three-zone net consumption schedule $z_t^\ast(g_t)$ under constant storage action
$e^\ast$, with thresholds $f_t(\pi_t^+) + e^\ast$ and $f_t(\pi_t^-) + e^\ast$. -/
noncomputable def case1OptNetConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eStar g : ℝ) : ℝ :=
  if g ≤ aggInvMarginalUtility LInv dBar piPlus + eStar then
    aggInvMarginalUtility LInv dBar piPlus + eStar - g
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eStar then 0
  else aggInvMarginalUtility LInv dBar piMinus + eStar - g

theorem case1OptNetConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eStar g : ℝ) :
    case1OptNetConsumption LInv dBar piPlus piMinus eStar g =
      if g ≤ aggInvMarginalUtility LInv dBar piPlus + eStar then
        aggInvMarginalUtility LInv dBar piPlus + eStar - g
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eStar then 0
      else aggInvMarginalUtility LInv dBar piMinus + eStar - g := by rfl

/-- For $\overline{d} \succeq 0$, `case1OptDeviceConsumption` lies in $\mathcal{D}$. -/
theorem case1OptDeviceConsumption_mem_consumptionSet {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus eStar g : ℝ) :
    case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g ∈ consumptionSet dBar :=
  thm_OptD_mem_consumptionSet LInv hdBar piPlus piMinus (g - eStar)

/-- Explicit three-branch piecewise form of `case1OptDeviceConsumption` with thresholds
$f_t(\pi_t^+) + e^\ast$ and $f_t(\pi_t^-) + e^\ast$. -/
theorem case1OptDeviceConsumption_eq_ite {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (hPi : piMinus ≤ piPlus)
    (eStar g : ℝ) (k : Fin K) :
    case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g k =
      if g ≤ aggInvMarginalUtility LInv dBar piPlus + eStar then
        invMarginalUtility LInv dBar k piPlus
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eStar then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eStar))
      else invMarginalUtility LInv dBar k piMinus := by
  rw [case1OptDeviceConsumption_def, noStorageOptDeviceConsumption_def]
  have hF := antitone_aggInvMarginalUtility dBar hAnti hPi
  by_cases h1 : g ≤ aggInvMarginalUtility LInv dBar piPlus + eStar
  · simp only [h1, ↓reduceIte]
    rcases lt_or_eq_of_le (show g - eStar ≤ aggInvMarginalUtility LInv dBar piPlus by linarith)
      with hlt | heq
    · simp only [hlt, ↓reduceIte]
    · simp only [heq, lt_self_iff_false, hF, ↓reduceIte]
      exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus k
  · have hnlt : ¬g - eStar < aggInvMarginalUtility LInv dBar piPlus := by linarith
    by_cases h2 : g ≤ aggInvMarginalUtility LInv dBar piMinus + eStar
    · have hle : g - eStar ≤ aggInvMarginalUtility LInv dBar piMinus := by linarith
      simp only [h1, h2, hnlt, hle, ↓reduceIte]
    · have hnle : ¬g - eStar ≤ aggInvMarginalUtility LInv dBar piMinus := by linarith
      simp only [h1, h2, hnlt, hnle, ↓reduceIte]

/-- Net consumption identity $\mathbf{1}^\top d^\ast(g_t) + e^\ast - g_t = z^\ast(g_t)$ in Case 1.
-/
theorem netConsumption_case1OptDeviceConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (eStar g : ℝ) :
    netConsumption (case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g) eStar g =
      case1OptNetConsumption LInv dBar piPlus piMinus eStar g := by
  have hd_eq : case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g =
      noStorageOptDeviceConsumption LInv dBar piPlus piMinus (g - eStar) :=
    funext fun k ↦ case1OptDeviceConsumption_def LInv dBar piPlus piMinus eStar g k
  have h_shift :
      netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus (g - eStar)) eStar g =
        netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus (g - eStar))
          0 (g - eStar) := by simp only [netConsumption_def]; ring
  rw [hd_eq, h_shift, thm_OptD_netConsumption dBar hCont hPi (g - eStar),
    case1OptNetConsumption_def]
  have hF := antitone_aggInvMarginalUtility dBar hAnti hPi
  split_ifs <;> linarith

/-- Under $\pi_t^- \le \pi_t^+$, `case1OptDeviceConsumption` is monotonically non-decreasing in
renewable generation $g_t$ for each device $k$. -/
theorem monotone_case1OptDeviceConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (eStar : ℝ) (k : Fin K) :
    Monotone (fun g ↦ case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g k) := by
  have hF := antitone_aggInvMarginalUtility dBar hAnti hPi
  let y : ℝ → ℝ := fun g ↦
    max (aggInvMarginalUtility LInv dBar piPlus)
      (min (g - eStar) (aggInvMarginalUtility LInv dBar piMinus))
  have hy_mem : ∀ g, y g ∈
      Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
        (aggInvMarginalUtility LInv dBar piMinus) :=
    fun g ↦ ⟨le_max_left _ _, max_le hF (min_le_right _ _)⟩
  have hy_eq : ∀ g, case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g k =
      invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (y g)) := by
    intro g
    rw [case1OptDeviceConsumption_def, noStorageOptDeviceConsumption_def]
    split_ifs with h1 h2
    · have hy1 : y g = aggInvMarginalUtility LInv dBar piPlus := by
        simp only [y]; rw [min_eq_left (le_trans (le_of_lt h1) hF), max_eq_left (le_of_lt h1)]
      rw [hy1]
      exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus k).symm
    · have hy2 : y g = g - eStar := by
        simp only [y]; rw [min_eq_left h2, max_eq_right (not_lt.mp h1)]
      rw [hy2]
    · have hy3 : y g = aggInvMarginalUtility LInv dBar piMinus := by
        simp only [y]; rw [min_eq_right (le_of_not_ge h2), max_eq_right hF]
      rw [hy3]
      exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piMinus k).symm
  intro g₁ g₂ hg; dsimp only; rw [hy_eq g₁, hy_eq g₂]
  exact monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv hAnti hCont hPi
    (hy_mem g₁) (hy_mem g₂) (max_le_max le_rfl (min_le_min (by linarith) le_rfl)) k

/-- Under $\pi_t^- \le \pi_t^+$, `case1OptNetConsumption` is antitone in renewable generation $g_t$.
-/
theorem antitone_case1OptNetConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (hPi : piMinus ≤ piPlus) (eStar : ℝ) :
    Antitone (case1OptNetConsumption LInv dBar piPlus piMinus eStar) := by
  have hF := antitone_aggInvMarginalUtility dBar hAnti hPi
  intro g₁ g₂ hg; simp only [case1OptNetConsumption_def]; split_ifs <;> linarith

private lemma exists_shadow_price_case1 {K : ℕ} {L LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {piPlus piMinus : ℝ} (hAnti : ∀ k, Antitone (L k))
    (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k)) (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (eStar g : ℝ) :
    let dStar := case1OptDeviceConsumption LInv dBar piPlus piMinus eStar g
    ∃ lam ∈ Set.Icc piMinus piPlus,
      (∀ k, dStar k = invMarginalUtility LInv dBar k lam) ∧
      nemPayment piPlus piMinus 0 (netConsumption dStar eStar g) -
        lam * netConsumption dStar eStar g = 0 := by
  have hAntiInv : ∀ k, Antitone (LInv k) :=
    fun k ↦ antitone_of_antitone_rightInverse (hAnti k) (hRightInv k)
  intro dStar
  have hz_eq : netConsumption dStar eStar g =
      case1OptNetConsumption LInv dBar piPlus piMinus eStar g :=
    netConsumption_case1OptDeviceConsumption dBar hAntiInv hCont hPi eStar g
  by_cases h1 : g - eStar < aggInvMarginalUtility LInv dBar piPlus
  · refine ⟨piPlus, ⟨hPi, le_rfl⟩, fun k ↦ ?_, ?_⟩
    · dsimp only [dStar]; rw [case1OptDeviceConsumption_def, noStorageOptDeviceConsumption_def]
      simp only [h1, ↓reduceIte]
    · have hz_nonneg : 0 ≤ netConsumption dStar eStar g := by
        rw [hz_eq, case1OptNetConsumption_def]
        have hle : g ≤ aggInvMarginalUtility LInv dBar piPlus + eStar := by linarith
        simp only [hle, ↓reduceIte]; linarith
      exact nemPayment_sub_piPlus_mul_eq_zero_of_nonneg piPlus piMinus hz_nonneg
  · by_cases h2 : g - eStar ≤ aggInvMarginalUtility LInv dBar piMinus
    · have h_mem : g - eStar ∈ Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
          (aggInvMarginalUtility LInv dBar piMinus) := ⟨not_lt.mp h1, h2⟩
      rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hPi h_mem with ⟨lam, hlam, hlam_eq⟩
      refine ⟨lam, hlam, fun k ↦ ?_, ?_⟩
      · dsimp only [dStar]; rw [case1OptDeviceConsumption_def, noStorageOptDeviceConsumption_def]
        simp only [h1, h2, ↓reduceIte]; rw [← hlam_eq]
        exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAntiInv lam k
      · have hz0 : netConsumption dStar eStar g = 0 := by
          rw [hz_eq, case1OptNetConsumption_def]; split_ifs <;> linarith
        exact nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz0
    · refine ⟨piMinus, ⟨le_rfl, hPi⟩, fun k ↦ ?_, ?_⟩
      · dsimp only [dStar]; rw [case1OptDeviceConsumption_def, noStorageOptDeviceConsumption_def]
        simp only [h1, h2, ↓reduceIte]
      · have hz_nonpos : netConsumption dStar eStar g ≤ 0 := by
          rw [hz_eq, case1OptNetConsumption_def]
          have hF := antitone_aggInvMarginalUtility dBar hAntiInv hPi
          split_ifs <;> linarith
        exact nemPayment_sub_piMinus_mul_eq_zero_of_nonpos piPlus piMinus hz_nonpos

/-- Global optimality in Case 1(a) ($\tau \gamma \le \gamma / \rho \le \pi_t^- \le \pi_t^+$):
maximal discharging $e^\ast = -\underline{e}$ paired with `case1OptDeviceConsumption` maximizes
`stageCooptObjective` over $\mathcal{D} \times [-\underline{e}, \overline{e}]$. -/
theorem prop_PolicyCase1a_maximizes_stageCooptObjective {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (hEff : tau * gamma ≤ gamma / rho)
    (hRho : gamma / rho ≤ piMinus) (hPi : piMinus ≤ piPlus) (g : ℝ)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (case1OptDeviceConsumption LInv dBar piPlus piMinus (-eUnder) g) (-eUnder) g := by
  rcases exists_shadow_price_case1 hAnti hRightInv hCont hPi (-eUnder) g with
    ⟨lam, hlam, hdStar, hNem⟩
  exact stageCooptObjective_le_of_shadow_price hdBar hDeriv hAnti hRightInv hlam hdStar
    (storage_lagrangian_le_of_discharge heUnder hEff (le_trans hRho hlam.1) he.1).1 hNem hd

/-- Strict uniqueness in Case 1(a) when $\gamma / \rho < \pi_t^-$ and each $L_k$ is strictly
antitone. -/
theorem prop_PolicyCase1a_unique_maximizer {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (hEff : tau * gamma ≤ gamma / rho)
    (hRho : gamma / rho < piMinus) (hPi : piMinus ≤ piPlus) (g : ℝ)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (case1OptDeviceConsumption LInv dBar piPlus piMinus (-eUnder) g) (-eUnder) g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = case1OptDeviceConsumption LInv dBar piPlus piMinus (-eUnder) g ∧ e = -eUnder := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_case1 hAnti hRightInv hCont hPi (-eUnder) g with
    ⟨lam, hlam, hdStar, hNem⟩
  have hStor := storage_lagrangian_le_of_discharge heUnder hEff
    (le_trans (le_of_lt hRho) hlam.1) he.1
  exact eq_of_stageCooptObjective_ge_of_shadow_price hdBar hDeriv hStrictAnti hRightInv hlam hdStar
    hStor.1 hNem (fun hne ↦ Or.inl (hStor.2 (lt_of_lt_of_le hRho hlam.1) hne)) hd hMax

/-- Global optimality in Case 1(b) ($\pi_t^- \le \pi_t^+ \le \tau \gamma \le \gamma / \rho$):
maximal charging $e^\ast = \overline{e}$ paired with `case1OptDeviceConsumption` maximizes
`stageCooptObjective` over $\mathcal{D} \times [-\underline{e}, \overline{e}]$. -/
theorem prop_PolicyCase1b_maximizes_stageCooptObjective {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heOver : 0 ≤ eOver) (hPi : piMinus ≤ piPlus)
    (hTau : piPlus ≤ tau * gamma) (hEff : tau * gamma ≤ gamma / rho) (g : ℝ)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (case1OptDeviceConsumption LInv dBar piPlus piMinus eOver g) eOver g := by
  rcases exists_shadow_price_case1 hAnti hRightInv hCont hPi eOver g with ⟨lam, hlam, hdStar, hNem⟩
  exact stageCooptObjective_le_of_shadow_price hdBar hDeriv hAnti hRightInv hlam hdStar
    (storage_lagrangian_le_of_charge heOver (le_trans hlam.2 hTau) hEff he.2).1 hNem hd

/-- Strict uniqueness in Case 1(b) when $\pi_t^+ < \tau \gamma$ and each $L_k$ is strictly
antitone. -/
theorem prop_PolicyCase1b_unique_maximizer {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heOver : 0 ≤ eOver) (hPi : piMinus ≤ piPlus)
    (hTau : piPlus < tau * gamma) (hEff : tau * gamma ≤ gamma / rho) (g : ℝ)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (case1OptDeviceConsumption LInv dBar piPlus piMinus eOver g) eOver g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = case1OptDeviceConsumption LInv dBar piPlus piMinus eOver g ∧ e = eOver := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_case1 hAnti hRightInv hCont hPi eOver g with ⟨lam, hlam, hdStar, hNem⟩
  have hStor := storage_lagrangian_le_of_charge heOver (le_trans hlam.2 (le_of_lt hTau)) hEff he.2
  exact eq_of_stageCooptObjective_ge_of_shadow_price hdBar hDeriv hStrictAnti hRightInv hlam hdStar
    hStor.1 hNem (fun hne ↦ Or.inl (hStor.2 (lt_of_le_of_lt hlam.2 hTau) hne)) hd hMax

/-- Global optimality in Case 1(c) ($\tau \gamma \le \pi_t^- \le \pi_t^+ \le \gamma / \rho$):
keeping storage idle $e^\ast = 0$ paired with `case1OptDeviceConsumption` maximizes
`stageCooptObjective` over all $(d, e) \in \mathcal{D} \times \mathbb{R}$ (and in particular over
$\mathcal{D} \times [-\underline{e}, \overline{e}]$). -/
theorem prop_PolicyCase1c_maximizes_stageCooptObjective {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (hTau : tau * gamma ≤ piMinus) (hPi : piMinus ≤ piPlus)
    (hRho : piPlus ≤ gamma / rho) (g : ℝ) {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) (e : ℝ) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (case1OptDeviceConsumption LInv dBar piPlus piMinus 0 g) 0 g := by
  rcases exists_shadow_price_case1 hAnti hRightInv hCont hPi 0 g with ⟨lam, hlam, hdStar, hNem⟩
  exact stageCooptObjective_le_of_shadow_price hdBar hDeriv hAnti hRightInv hlam hdStar
    (storage_lagrangian_le_of_idle (le_trans hTau hlam.1) (le_trans hlam.2 hRho)).1 hNem hd

/-- Strict uniqueness in Case 1(c) over all $(d, e) \in \mathcal{D} \times \mathbb{R}$ when
$\tau \gamma < \pi_t^-$, $\pi_t^+ < \gamma / \rho$, and each $L_k$ is strictly antitone. -/
theorem prop_PolicyCase1c_unique_maximizer {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (hTau : tau * gamma < piMinus) (hPi : piMinus ≤ piPlus)
    (hRho : piPlus < gamma / rho) (g : ℝ) {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) (e : ℝ)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (case1OptDeviceConsumption LInv dBar piPlus piMinus 0 g) 0 g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = case1OptDeviceConsumption LInv dBar piPlus piMinus 0 g ∧ e = 0 := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_case1 hAnti hRightInv hCont hPi 0 g with ⟨lam, hlam, hdStar, hNem⟩
  have hStor := storage_lagrangian_le_of_idle (e := e) (le_trans (le_of_lt hTau) hlam.1)
    (le_trans hlam.2 (le_of_lt hRho))
  exact eq_of_stageCooptObjective_ge_of_shadow_price hdBar hDeriv hStrictAnti hRightInv hlam hdStar
    hStor.1 hNem
    (fun hne ↦ Or.inl (hStor.2 (lt_of_lt_of_le hTau hlam.1) (lt_of_le_of_lt hlam.2 hRho) hne))
    hd hMax

/-- Exact characterization of the Case 1 net-zero zone: `case1OptNetConsumption` vanishes iff
$g_t \in [f_t(\pi_t^+) + e^\ast, f_t(\pi_t^-) + e^\ast]$. -/
theorem case1OptNetConsumption_eq_zero_iff {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (hPi : piMinus ≤ piPlus)
    (eStar g : ℝ) :
    case1OptNetConsumption LInv dBar piPlus piMinus eStar g = 0 ↔
      g ∈ Set.Icc (aggInvMarginalUtility LInv dBar piPlus + eStar)
        (aggInvMarginalUtility LInv dBar piMinus + eStar) := by
  have hF := antitone_aggInvMarginalUtility dBar hAnti hPi
  simp only [case1OptNetConsumption_def, Set.mem_Icc]
  split_ifs with h1 h2
  · constructor <;> intro h <;> [exact ⟨by linarith, by linarith⟩; linarith]
  · exact ⟨fun _ ↦ ⟨by linarith, h2⟩, fun _ ↦ rfl⟩
  · constructor <;> intro h <;> linarith

/-- Net-zero zone length invariance across Case 1(a)–1(c): for every constant storage action
$e^\ast \in \mathbb{R}$, the upper minus lower net-zero threshold equals
$f_t(\pi_t^-) - f_t(\pi_t^+)$. -/
theorem case1_netZeroZone_length {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eStar : ℝ) :
    (aggInvMarginalUtility LInv dBar piMinus + eStar) -
      (aggInvMarginalUtility LInv dBar piPlus + eStar) =
      aggInvMarginalUtility LInv dBar piMinus - aggInvMarginalUtility LInv dBar piPlus := by ring

/-! ### Case 2 Policy: $\tau \gamma \le \pi_t^- \le \gamma / \rho \le \pi_t^+$ (Never Charges) -/

/-- Optimal storage control schedule $e_t^\ast(g_t)$ in Case 2, using strict `<` at
$\sigma_t^+ = \max(f_t(\gamma / \rho) - \underline{e}, 0)$. -/
noncomputable def case2OptStorageControl {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma rho eUnder g : ℝ) : ℝ :=
  if g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 then -eUnder
  else if g ≤ aggInvMarginalUtility LInv dBar (gamma / rho) then
    g - aggInvMarginalUtility LInv dBar (gamma / rho)
  else 0

theorem case2OptStorageControl_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma rho eUnder g : ℝ) :
    case2OptStorageControl LInv dBar gamma rho eUnder g =
      if g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 then -eUnder
      else if g ≤ aggInvMarginalUtility LInv dBar (gamma / rho) then
        g - aggInvMarginalUtility LInv dBar (gamma / rho)
      else 0 := by rfl

/-- Optimal device consumption schedule $d_{tk}^\ast(g_t)$ in Case 2, partitioned by
$\Delta_t^+ = \max(f_t(\pi_t^+) - \underline{e}, 0)$,
$\sigma_t^+ = \max(f_t(\gamma / \rho) - \underline{e}, 0)$, $\sigma_t^{+o} = f_t(\gamma / \rho)$,
and $f_t(\pi_t^-)$. -/
noncomputable def case2OptDeviceConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus gamma rho eUnder g : ℝ) (k : Fin K) : ℝ :=
  if g < max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 then
    invMarginalUtility LInv dBar k piPlus
  else if g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
  else if g ≤ aggInvMarginalUtility LInv dBar (gamma / rho) then
    invMarginalUtility LInv dBar k (gamma / rho)
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else invMarginalUtility LInv dBar k piMinus

theorem case2OptDeviceConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus gamma rho eUnder g : ℝ) (k : Fin K) :
    case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g k =
      if g < max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 then
        invMarginalUtility LInv dBar k piPlus
      else if g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
      else if g ≤ aggInvMarginalUtility LInv dBar (gamma / rho) then
        invMarginalUtility LInv dBar k (gamma / rho)
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
      else invMarginalUtility LInv dBar k piMinus := by rfl

/-- Optimal three-zone net consumption schedule $z_t^\ast(g_t)$ in Case 2, using strict `<` at
$\Delta_t^+ = \max(f_t(\pi_t^+) - \underline{e}, 0)$. -/
noncomputable def case2OptNetConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder g : ℝ) : ℝ :=
  if g < max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 then
    aggInvMarginalUtility LInv dBar piPlus - eUnder - g
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus then 0
  else aggInvMarginalUtility LInv dBar piMinus - g

theorem case2OptNetConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eUnder g : ℝ) :
    case2OptNetConsumption LInv dBar piPlus piMinus eUnder g =
      if g < max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 then
        aggInvMarginalUtility LInv dBar piPlus - eUnder - g
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus then 0
      else aggInvMarginalUtility LInv dBar piMinus - g := by rfl

/-- Agreement with weak-inequality threshold formulas when $0 \le \underline{e} \le f_t(\pi_t^+)$.
-/
theorem case2Opt_eq_le_thresholds {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma rho eUnder : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (hPiMinus : piMinus ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus)
    (heUnder_le : eUnder ≤ aggInvMarginalUtility LInv dBar piPlus) (g : ℝ) (k : Fin K) :
    let dPlus := max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0
    let sPlus := max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0
    let sPlusO := aggInvMarginalUtility LInv dBar (gamma / rho)
    case2OptStorageControl LInv dBar gamma rho eUnder g =
        (if g ≤ sPlus then -eUnder else if g ≤ sPlusO then g - sPlusO else 0) ∧
      case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g k =
        (if g ≤ dPlus then invMarginalUtility LInv dBar k piPlus
          else if g ≤ sPlus then
            invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g + eUnder))
          else if g ≤ sPlusO then invMarginalUtility LInv dBar k (gamma / rho)
          else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
            invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
          else invMarginalUtility LInv dBar k piMinus) ∧
      case2OptNetConsumption LInv dBar piPlus piMinus eUnder g =
        (if g ≤ dPlus then aggInvMarginalUtility LInv dBar piPlus - eUnder - g
          else if g ≤ aggInvMarginalUtility LInv dBar piMinus then 0
          else aggInvMarginalUtility LInv dBar piMinus - g) := by
  intro dPlus sPlus sPlusO
  have h1 := antitone_aggInvMarginalUtility dBar hAnti hPiPlus
  have h2 := antitone_aggInvMarginalUtility dBar hAnti hPiMinus
  have hd_eq : dPlus = aggInvMarginalUtility LInv dBar piPlus - eUnder :=
    max_eq_left (sub_nonneg.mpr heUnder_le)
  have hs_eq : sPlus = aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder :=
    max_eq_left (sub_nonneg.mpr (le_trans heUnder_le h1))
  refine ⟨?_, ?_, ?_⟩
  · rw [case2OptStorageControl_def]
    change (if g < sPlus then -eUnder else if g ≤ sPlusO then g - sPlusO else 0) = _
    by_cases c1 : g ≤ sPlus
    · rcases lt_or_eq_of_le c1 with hlt | rfl
      · simp only [hlt, c1, ↓reduceIte]
      · have hle : sPlus ≤ sPlusO := by simp only [sPlusO]; linarith
        simp only [lt_self_iff_false, le_rfl, hle, ↓reduceIte]; simp only [sPlusO]; linarith
    · have hnlt : ¬g < sPlus := by linarith
      simp only [c1, hnlt, ↓reduceIte]
  · rw [case2OptDeviceConsumption_def]
    change (if g < dPlus then _ else if g < sPlus then _ else if g ≤ sPlusO then _
      else if g ≤ _ then _ else _) = _
    by_cases c1 : g ≤ dPlus
    · simp only [c1, ↓reduceIte]
      rcases lt_or_eq_of_le c1 with hlt | heq
      · simp only [hlt, ↓reduceIte]
      · have hn1 : ¬g < dPlus := by linarith
        have hg_eq : g + eUnder = aggInvMarginalUtility LInv dBar piPlus := by linarith
        by_cases c2 : g < sPlus
        · simp only [hn1, c2, ↓reduceIte]; rw [hg_eq]
          exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus k
        · have hleO : g ≤ sPlusO := by simp only [sPlusO]; linarith
          simp only [hn1, c2, hleO, ↓reduceIte]
          exact invMarginalUtility_eq_of_aggInvMarginalUtility_eq hAnti (by linarith) k
    · have hn1 : ¬g < dPlus := by linarith
      by_cases c2 : g ≤ sPlus
      · simp only [c1, hn1, c2, ↓reduceIte]
        rcases lt_or_eq_of_le c2 with hlt | heq
        · simp only [hlt, ↓reduceIte]
        · have hn2 : ¬g < sPlus := by linarith
          have hleO : g ≤ sPlusO := by simp only [sPlusO]; linarith
          have hg_eq : g + eUnder = aggInvMarginalUtility LInv dBar (gamma / rho) := by linarith
          simp only [hn2, hleO, ↓reduceIte]; rw [hg_eq]
          exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti
            (gamma / rho) k).symm
      · have hn2 : ¬g < sPlus := by linarith
        simp only [c1, hn1, c2, hn2, ↓reduceIte]
  · rw [case2OptNetConsumption_def]
    change (if g < dPlus then _ else if g ≤ _ then _ else _) = _
    by_cases c1 : g ≤ dPlus
    · rcases lt_or_eq_of_le c1 with hlt | heq
      · simp only [hlt, c1, ↓reduceIte]
      · have hn1 : ¬g < dPlus := by linarith
        have hleF : g ≤ aggInvMarginalUtility LInv dBar piMinus := by linarith
        simp only [hn1, c1, hleF, ↓reduceIte]; linarith
    · have hn1 : ¬g < dPlus := by linarith
      simp only [c1, hn1, ↓reduceIte]

/-- For $\overline{d} \succeq 0$, `case2OptDeviceConsumption` lies in $\mathcal{D}$. -/
theorem case2OptDeviceConsumption_mem_consumptionSet {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus gamma rho eUnder g : ℝ) :
    case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g ∈
      consumptionSet dBar := by
  rw [mem_consumptionSet_iff]; intro k; rw [case2OptDeviceConsumption_def]
  split_ifs <;> exact invMarginalUtility_mem_Icc LInv (hdBar k) _

/-- In Case 2 with $\underline{e} \ge 0$, the storage never charges ($e_t^\ast(g_t) \le 0$). -/
theorem case2OptStorageControl_nonpos {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma rho : ℝ) {eUnder : ℝ} (heUnder : 0 ≤ eUnder) (g : ℝ) :
    case2OptStorageControl LInv dBar gamma rho eUnder g ≤ 0 := by
  rw [case2OptStorageControl_def]; split_ifs <;> linarith

/-- For $\underline{e}, \overline{e} \ge 0$, `case2OptStorageControl` lies in
$[-\underline{e}, \overline{e}]$. -/
theorem case2OptStorageControl_mem_Icc {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma rho : ℝ) {eUnder eOver : ℝ} (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    case2OptStorageControl LInv dBar gamma rho eUnder g ∈ Set.Icc (-eUnder) eOver := by
  refine ⟨?_, le_trans (case2OptStorageControl_nonpos LInv dBar gamma rho heUnder g) heOver⟩
  rw [case2OptStorageControl_def]
  have hs := le_max_left (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0
  split_ifs <;> linarith

private noncomputable def case2TargetTotal {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus gamma rho eUnder g : ℝ) : ℝ :=
  if g < max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 then
    aggInvMarginalUtility LInv dBar piPlus
  else if g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 then g + eUnder
  else if g ≤ aggInvMarginalUtility LInv dBar (gamma / rho) then
    aggInvMarginalUtility LInv dBar (gamma / rho)
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus then g
  else aggInvMarginalUtility LInv dBar piMinus

private lemma case2_device_eq_target {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma rho eUnder : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (heUnder : 0 ≤ eUnder) (hPiMinus : piMinus ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) :
    (∀ g k, case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g k =
      invMarginalUtility LInv dBar k
        (aggInvMarginalUtilityInv LInv dBar
          (case2TargetTotal LInv dBar piPlus piMinus gamma rho eUnder g))) ∧
    (∀ g, case2TargetTotal LInv dBar piPlus piMinus gamma rho eUnder g ∈
      Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
        (aggInvMarginalUtility LInv dBar piMinus)) ∧
    MonotoneOn (case2TargetTotal LInv dBar piPlus piMinus gamma rho eUnder) (Set.Ici 0) := by
  have h1 := antitone_aggInvMarginalUtility dBar hAnti hPiPlus
  have h2 := antitone_aggInvMarginalUtility dBar hAnti hPiMinus
  have hClamp : ∀ g ≥ 0, case2TargetTotal LInv dBar piPlus piMinus gamma rho eUnder g =
      min (aggInvMarginalUtility LInv dBar piMinus)
        (max g (min (aggInvMarginalUtility LInv dBar (gamma / rho))
          (max (aggInvMarginalUtility LInv dBar piPlus) (g + eUnder)))) := by
    intro g hg
    set m1 := max (aggInvMarginalUtility LInv dBar piPlus) (g + eUnder)
    set m2 := min (aggInvMarginalUtility LInv dBar (gamma / rho)) m1
    set m3 := max g m2
    have hm2_le : m2 ≤ aggInvMarginalUtility LInv dBar (gamma / rho) := min_le_left _ _
    simp only [case2TargetTotal]; split_ifs with c1 c2 c3 c4
    · have hlt : g < aggInvMarginalUtility LInv dBar piPlus - eUnder := by
        rcases le_or_gt (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 with h | h
        · rw [max_eq_right h] at c1; linarith
        · rwa [max_eq_left (le_of_lt h)] at c1
      have hm1 : m1 = aggInvMarginalUtility LInv dBar piPlus := max_eq_left (by linarith)
      have hm2 : m2 = aggInvMarginalUtility LInv dBar piPlus := by
        simp only [m2, hm1]; exact min_eq_right h1
      have hm3 : m3 = aggInvMarginalUtility LInv dBar piPlus := by
        simp only [m3, hm2]; exact max_eq_right (by linarith)
      rw [hm3, min_eq_right (le_trans h1 h2)]
    · have hge := le_trans (le_max_left _ _) (not_lt.mp c1)
      have hlt : g < aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder := by
        rcases le_or_gt (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 with h | h
        · rw [max_eq_right h] at c2; linarith
        · rwa [max_eq_left (le_of_lt h)] at c2
      have hm1 : m1 = g + eUnder := max_eq_right (by linarith)
      have hm2 : m2 = g + eUnder := by simp only [m2, hm1]; exact min_eq_right (by linarith)
      have hm3 : m3 = g + eUnder := by simp only [m3, hm2]; exact max_eq_right (by linarith)
      rw [hm3, min_eq_right (by linarith)]
    · have hge := le_trans (le_max_left _ _) (not_lt.mp c2)
      have hm1_ge : aggInvMarginalUtility LInv dBar (gamma / rho) ≤ m1 :=
        le_trans (by linarith) (le_max_right _ _)
      have hm2 : m2 = aggInvMarginalUtility LInv dBar (gamma / rho) := min_eq_left hm1_ge
      have hm3 : m3 = aggInvMarginalUtility LInv dBar (gamma / rho) := by
        simp only [m3, hm2]; exact max_eq_right c3
      rw [hm3, min_eq_right h2]
    · have hm3 : m3 = g := max_eq_left (by linarith)
      rw [hm3, min_eq_right c4]
    · have hm3 : m3 = g := max_eq_left (by linarith)
      rw [hm3, min_eq_left (le_of_not_ge c4)]
  refine ⟨fun g k ↦ ?_, fun g ↦ ?_, fun g₁ hg₁ g₂ hg₂ hg ↦ ?_⟩
  · simp only [case2OptDeviceConsumption_def, case2TargetTotal]; split_ifs
    · exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus k).symm
    · rfl
    · exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti (gamma / rho)
        k).symm
    · rfl
    · exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piMinus k).symm
  · simp only [case2TargetTotal, Set.mem_Icc]; split_ifs with c1 c2 c3 c4
    · exact ⟨le_rfl, le_trans h1 h2⟩
    · have hg0 : 0 ≤ g := le_trans (le_max_right _ _) (not_lt.mp c1)
      have hge := le_trans (le_max_left _ _) (not_lt.mp c1)
      have hlt : g < aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder := by
        rcases le_or_gt (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 with h | h
        · rw [max_eq_right h] at c2; linarith
        · rwa [max_eq_left (le_of_lt h)] at c2
      exact ⟨by linarith, by linarith⟩
    · exact ⟨h1, h2⟩
    · exact ⟨by linarith, c4⟩
    · exact ⟨le_trans h1 h2, le_rfl⟩
  · rw [hClamp g₁ hg₁, hClamp g₂ hg₂]
    exact min_le_min le_rfl (max_le_max hg (min_le_min le_rfl (max_le_max le_rfl (by linarith))))

/-- Net consumption identity $\mathbf{1}^\top d^\ast(g_t) + e^\ast(g_t) - g_t = z^\ast(g_t)$ in
Case 2. -/
theorem netConsumption_case2Opt {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma rho eUnder : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder)
    (hPiMinus : piMinus ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (g : ℝ) :
    netConsumption (case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g)
      (case2OptStorageControl LInv dBar gamma rho eUnder g) g =
      case2OptNetConsumption LInv dBar piPlus piMinus eUnder g := by
  obtain ⟨hComp, hMem, _⟩ := case2_device_eq_target dBar hAnti heUnder hPiMinus hPiPlus
  have hTot :
      totalConsumption (case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g) =
        case2TargetTotal LInv dBar piPlus piMinus gamma rho eUnder g := by
    rw [totalConsumption_def]; simp_rw [hComp g, ← aggInvMarginalUtility_def]
    exact aggInvMarginalUtility_aggInvMarginalUtilityInv hCont (le_trans hPiMinus hPiPlus) (hMem g)
  rw [netConsumption_def, hTot, case2OptStorageControl_def, case2OptNetConsumption_def]
  simp only [case2TargetTotal]
  have h1 := antitone_aggInvMarginalUtility dBar hAnti hPiPlus
  have h2 := antitone_aggInvMarginalUtility dBar hAnti hPiMinus
  have hds : max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 ≤
      max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 :=
    max_le_max (by linarith) le_rfl
  have hsf : max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 ≤
      aggInvMarginalUtility LInv dBar (gamma / rho) :=
    max_le (by linarith) (aggInvMarginalUtility_nonneg LInv dBar (gamma / rho))
  split_ifs <;> linarith

/-- Monotonicity of `case2OptStorageControl` on $[0, \infty)$. -/
theorem monotoneOn_case2OptStorageControl {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma rho : ℝ) {eUnder : ℝ} (heUnder : 0 ≤ eUnder) :
    MonotoneOn (case2OptStorageControl LInv dBar gamma rho eUnder) (Set.Ici 0) := by
  intro g₁ _ g₂ _ hg; simp only [case2OptStorageControl_def]
  have hs1 := le_max_left (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0
  have hsf : max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 ≤
      aggInvMarginalUtility LInv dBar (gamma / rho) :=
    max_le (by linarith) (aggInvMarginalUtility_nonneg LInv dBar (gamma / rho))
  split_ifs <;> linarith

/-- Monotonicity of `case2OptDeviceConsumption` on $[0, \infty)$ for each device $k$. -/
theorem monotoneOn_case2OptDeviceConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma rho eUnder : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder)
    (hPiMinus : piMinus ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (k : Fin K) :
    MonotoneOn (fun g ↦ case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g k)
      (Set.Ici 0) := by
  obtain ⟨hComp, hMem, hMono⟩ := case2_device_eq_target dBar hAnti heUnder hPiMinus hPiPlus
  intro g₁ hg₁ g₂ hg₂ hg; dsimp only; rw [hComp g₁ k, hComp g₂ k]
  exact monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv hAnti hCont
    (le_trans hPiMinus hPiPlus) (hMem g₁) (hMem g₂) (hMono hg₁ hg₂ hg) k

/-- Antitonicity of `case2OptNetConsumption` on $[0, \infty)$. -/
theorem antitoneOn_case2OptNetConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus eUnder : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (heUnder : 0 ≤ eUnder)
    (hPi : piMinus ≤ piPlus) :
    AntitoneOn (case2OptNetConsumption LInv dBar piPlus piMinus eUnder) (Set.Ici 0) := by
  have hF := antitone_aggInvMarginalUtility dBar hAnti hPi
  have hEq : ∀ g ≥ 0, case2OptNetConsumption LInv dBar piPlus piMinus eUnder g =
      max (aggInvMarginalUtility LInv dBar piPlus - eUnder - g)
        (min 0 (aggInvMarginalUtility LInv dBar piMinus - g)) := by
    intro g hg; rw [case2OptNetConsumption_def]; split_ifs with c1 c2
    · have hlt : g < aggInvMarginalUtility LInv dBar piPlus - eUnder := by
        rcases le_or_gt (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 with h | h
        · rw [max_eq_right h] at c1; linarith
        · rwa [max_eq_left (le_of_lt h)] at c1
      exact (max_eq_left (le_trans (min_le_left _ _) (by linarith))).symm
    · have hge := le_trans (le_max_left _ _) (not_lt.mp c1)
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  intro g₁ hg₁ g₂ hg₂ hg; rw [hEq g₁ hg₁, hEq g₂ hg₂]
  exact max_le_max (by linarith) (min_le_min le_rfl (by linarith))

private lemma exists_shadow_price_case2 {K : ℕ} {L LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {piPlus piMinus tau rho gamma eUnder eOver g : ℝ} (hAnti : ∀ k, Antitone (L k))
    (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k)) (hCont : ∀ k, Continuous (LInv k))
    (heUnder : 0 ≤ eUnder) (hg : 0 ≤ g) (hTau : tau * gamma ≤ piMinus)
    (hPiMinus : piMinus ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) :
    let dStar := case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g
    let eStar := case2OptStorageControl LInv dBar gamma rho eUnder g
    let zStar := netConsumption dStar eStar g
    ∃ lam ∈ Set.Icc piMinus piPlus,
      (∀ k, dStar k = invMarginalUtility LInv dBar k lam) ∧
      (∀ e ∈ Set.Icc (-eUnder) eOver,
        gamma * socDelta tau rho e - lam * e ≤ gamma * socDelta tau rho eStar - lam * eStar) ∧
      nemPayment piPlus piMinus 0 zStar - lam * zStar = 0 ∧
      (tau * gamma < piMinus → piMinus < gamma / rho → gamma / rho < piPlus →
        ∀ e ∈ Set.Icc (-eUnder) eOver, e ≠ eStar →
          gamma * socDelta tau rho e - lam * e < gamma * socDelta tau rho eStar - lam * eStar ∨
            (zStar = 0 ∧ piMinus < lam ∧ lam < piPlus)) := by
  have hAntiInv : ∀ k, Antitone (LInv k) :=
    fun k ↦ antitone_of_antitone_rightInverse (hAnti k) (hRightInv k)
  have hEff : tau * gamma ≤ gamma / rho := le_trans hTau hPiMinus
  have hF1 := antitone_aggInvMarginalUtility dBar hAntiInv hPiPlus
  have hF2 := antitone_aggInvMarginalUtility dBar hAntiInv hPiMinus
  intro dStar eStar zStar
  have hz_eq : zStar = case2OptNetConsumption LInv dBar piPlus piMinus eUnder g :=
    netConsumption_case2Opt dBar hAntiInv hCont heUnder hPiMinus hPiPlus g
  by_cases h1 : g < max (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0
  · have hd_lt : g < aggInvMarginalUtility LInv dBar piPlus - eUnder := by
      rcases le_or_gt (aggInvMarginalUtility LInv dBar piPlus - eUnder) 0 with h | h
      · rw [max_eq_right h] at h1; linarith
      · rwa [max_eq_left (le_of_lt h)] at h1
    have h2 : g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 :=
      lt_of_lt_of_le h1 (max_le_max (by linarith) le_rfl)
    have heS : eStar = -eUnder := by dsimp only [eStar]; rw [case2OptStorageControl_def]; simp [h2]
    have hz_nonneg : 0 ≤ zStar := by
      rw [hz_eq, case2OptNetConsumption_def]; simp only [h1, ↓reduceIte]; linarith
    refine ⟨piPlus, ⟨le_trans hPiMinus hPiPlus, le_rfl⟩,
      fun k ↦ by
        dsimp only [dStar]; rw [case2OptDeviceConsumption_def]; simp only [h1, ↓reduceIte],
      fun e he ↦ by
        rw [heS]; exact (storage_lagrangian_le_of_discharge heUnder hEff hPiPlus he.1).1,
      nemPayment_sub_piPlus_mul_eq_zero_of_nonneg piPlus piMinus hz_nonneg,
      fun _ _ hPiPlus_lt e he hne ↦ Or.inl ?_⟩
    rw [heS] at hne ⊢
    exact (storage_lagrangian_le_of_discharge heUnder hEff hPiPlus he.1).2 hPiPlus_lt hne
  · by_cases h2 : g < max (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0
    · have hs_lt : g < aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder := by
        rcases le_or_gt (aggInvMarginalUtility LInv dBar (gamma / rho) - eUnder) 0 with h | h
        · rw [max_eq_right h] at h2; linarith
        · rwa [max_eq_left (le_of_lt h)] at h2
      have hd_ge := le_trans (le_max_left _ _) (not_lt.mp h1)
      have heS : eStar = -eUnder := by
        dsimp only [eStar]; rw [case2OptStorageControl_def]; simp [h2]
      have hleF : g ≤ aggInvMarginalUtility LInv dBar piMinus := by linarith
      have hz0 : zStar = 0 := by
        rw [hz_eq, case2OptNetConsumption_def]; simp only [h1, hleF, ↓reduceIte]
      have h_mem : g + eUnder ∈ Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
          (aggInvMarginalUtility LInv dBar (gamma / rho)) := ⟨by linarith, by linarith⟩
      rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hPiPlus h_mem with
        ⟨lam, hlam, hlam_eq⟩
      have hlam_gt : gamma / rho < lam :=
        lt_of_le_of_ne hlam.1 fun h_eq ↦ by rw [← h_eq] at hlam_eq; linarith
      refine ⟨lam, ⟨le_trans hPiMinus hlam.1, hlam.2⟩, fun k ↦ ?_,
        fun e he ↦ by
          rw [heS]; exact (storage_lagrangian_le_of_discharge heUnder hEff hlam.1 he.1).1,
        nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz0,
        fun _ _ _ e he hne ↦ Or.inl ?_⟩
      · dsimp only [dStar]; rw [case2OptDeviceConsumption_def]; simp only [h1, h2, ↓reduceIte]
        rw [← hlam_eq]
        exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAntiInv lam k
      · rw [heS] at hne ⊢
        exact (storage_lagrangian_le_of_discharge heUnder hEff hlam.1 he.1).2 hlam_gt hne
    · by_cases h3 : g ≤ aggInvMarginalUtility LInv dBar (gamma / rho)
      · have heS : eStar = g - aggInvMarginalUtility LInv dBar (gamma / rho) := by
          dsimp only [eStar]; rw [case2OptStorageControl_def]; simp only [h2, h3, ↓reduceIte]
        have hz0 : zStar = 0 := by
          rw [hz_eq, case2OptNetConsumption_def]; simp only [h1, le_trans h3 hF2, ↓reduceIte]
        refine ⟨gamma / rho, ⟨hPiMinus, hPiPlus⟩,
          fun k ↦ by
            dsimp only [dStar]; rw [case2OptDeviceConsumption_def]
            simp only [h1, h2, h3, ↓reduceIte],
          fun e _ ↦ (storage_lagrangian_le_of_eq_discharge_rate hEff rfl (by linarith)).2,
          nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus (gamma / rho) hz0,
          fun _ hPiMinus_lt hPiPlus_lt _ _ _ ↦ Or.inr ⟨hz0, hPiMinus_lt, hPiPlus_lt⟩⟩
      · by_cases h4 : g ≤ aggInvMarginalUtility LInv dBar piMinus
        · have heS : eStar = 0 := by
            dsimp only [eStar]; rw [case2OptStorageControl_def]; simp only [h2, h3, ↓reduceIte]
          have hz0 : zStar = 0 := by
            rw [hz_eq, case2OptNetConsumption_def]; simp only [h1, h4, ↓reduceIte]
          have h_mem : g ∈ Set.Icc (aggInvMarginalUtility LInv dBar (gamma / rho))
              (aggInvMarginalUtility LInv dBar piMinus) := ⟨le_of_not_ge h3, h4⟩
          rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hPiMinus h_mem with
            ⟨lam, hlam, hlam_eq⟩
          have hlam_lt : lam < gamma / rho :=
            lt_of_le_of_ne hlam.2 fun h_eq ↦ h3 (by rw [h_eq] at hlam_eq; linarith)
          refine ⟨lam, ⟨hlam.1, le_trans hlam.2 hPiPlus⟩, fun k ↦ ?_,
            fun e _ ↦ by
              rw [heS]; exact (storage_lagrangian_le_of_idle (le_trans hTau hlam.1) hlam.2).1,
            nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz0,
            fun hTau_lt _ _ e _ hne ↦ Or.inl ?_⟩
          · dsimp only [dStar]; rw [case2OptDeviceConsumption_def]
            simp only [h1, h2, h3, h4, ↓reduceIte]; rw [← hlam_eq]
            exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAntiInv lam k
          · rw [heS] at hne ⊢
            exact (storage_lagrangian_le_of_idle (e := e) (le_trans hTau hlam.1) hlam.2).2
              (lt_of_lt_of_le hTau_lt hlam.1) hlam_lt hne
        · have heS : eStar = 0 := by
            dsimp only [eStar]; rw [case2OptStorageControl_def]; simp only [h2, h3, ↓reduceIte]
          have hz_nonpos : zStar ≤ 0 := by
            rw [hz_eq, case2OptNetConsumption_def]; simp only [h1, h4, ↓reduceIte]; linarith
          refine ⟨piMinus, ⟨le_rfl, le_trans hPiMinus hPiPlus⟩,
            fun k ↦ by
              dsimp only [dStar]; rw [case2OptDeviceConsumption_def]
              simp only [h1, h2, h3, h4, ↓reduceIte],
            fun e _ ↦ by rw [heS]; exact (storage_lagrangian_le_of_idle hTau hPiMinus).1,
            nemPayment_sub_piMinus_mul_eq_zero_of_nonpos piPlus piMinus hz_nonpos,
            fun hTau_lt hPiMinus_lt _ e _ hne ↦ Or.inl ?_⟩
          rw [heS] at hne ⊢
          exact (storage_lagrangian_le_of_idle (e := e) hTau hPiMinus).2 hTau_lt hPiMinus_lt hne

/-- Global optimality in Case 2 ($\tau \gamma \le \pi_t^- \le \gamma / \rho \le \pi_t^+$) for
$g_t \ge 0$ and $\underline{e} \ge 0$. -/
theorem prop_PolicyCase2_maximizes_stageCooptObjective {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver g : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (hg : 0 ≤ g)
    (hTau : tau * gamma ≤ piMinus) (hPiMinus : piMinus ≤ gamma / rho)
    (hPiPlus : gamma / rho ≤ piPlus) {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar)
    {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g)
        (case2OptStorageControl LInv dBar gamma rho eUnder g) g := by
  rcases exists_shadow_price_case2 (eOver := eOver) hAnti hRightInv hCont heUnder hg hTau hPiMinus
      hPiPlus with ⟨lam, hlam, hdStar, heStar, hNem, _⟩
  exact stageCooptObjective_le_of_shadow_price hdBar hDeriv hAnti hRightInv hlam hdStar
    (heStar e he) hNem hd

/-- Strict uniqueness in Case 2 under $\tau \gamma < \pi_t^- < \gamma / \rho < \pi_t^+$,
$g_t \ge 0$, and strictly antitone marginal utilities $L_k$. -/
theorem prop_PolicyCase2_unique_maximizer {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver g : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heUnder : 0 ≤ eUnder) (hg : 0 ≤ g)
    (hTau : tau * gamma < piMinus) (hPiMinus : piMinus < gamma / rho)
    (hPiPlus : gamma / rho < piPlus) {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar)
    {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g)
        (case2OptStorageControl LInv dBar gamma rho eUnder g) g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = case2OptDeviceConsumption LInv dBar piPlus piMinus gamma rho eUnder g ∧
      e = case2OptStorageControl LInv dBar gamma rho eUnder g := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_case2 (eOver := eOver) hAnti hRightInv hCont heUnder hg
      (le_of_lt hTau) (le_of_lt hPiMinus) (le_of_lt hPiPlus) with
    ⟨lam, hlam, hdStar, heStar, hNem, hStrictE⟩
  exact eq_of_stageCooptObjective_ge_of_shadow_price hdBar hDeriv hStrictAnti hRightInv hlam hdStar
    (heStar e he) hNem (hStrictE hTau hPiMinus hPiPlus e he) hd hMax

/-! ### Case 3 Policy: $\pi_t^- \le \tau \gamma \le \pi_t^+ \le \gamma / \rho$ (Never Discharges) -/

/-- Optimal storage control schedule $e_t^\ast(g_t)$ in Case 3, partitioned by
$\sigma_t^{-o} = f_t(\tau \gamma)$ and $\sigma_t^- = f_t(\tau \gamma) + \overline{e}$. -/
noncomputable def case3OptStorageControl {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau eOver g : ℝ) : ℝ :=
  if g < aggInvMarginalUtility LInv dBar (tau * gamma) then 0
  else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) + eOver then
    g - aggInvMarginalUtility LInv dBar (tau * gamma)
  else eOver

theorem case3OptStorageControl_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau eOver g : ℝ) :
    case3OptStorageControl LInv dBar gamma tau eOver g =
      if g < aggInvMarginalUtility LInv dBar (tau * gamma) then 0
      else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) + eOver then
        g - aggInvMarginalUtility LInv dBar (tau * gamma)
      else eOver := by rfl

/-- Optimal device consumption schedule $d_{tk}^\ast(g_t)$ in Case 3, partitioned by
$f_t(\pi_t^+)$, $\sigma_t^{-o} = f_t(\tau \gamma)$, $\sigma_t^- = f_t(\tau \gamma) + \overline{e}$,
and $\Delta_t^- = f_t(\pi_t^-) + \overline{e}$. -/
noncomputable def case3OptDeviceConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus gamma tau eOver g : ℝ) (k : Fin K) : ℝ :=
  if g ≤ aggInvMarginalUtility LInv dBar piPlus then
    invMarginalUtility LInv dBar k piPlus
  else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) + eOver then
    invMarginalUtility LInv dBar k (tau * gamma)
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
  else invMarginalUtility LInv dBar k piMinus

theorem case3OptDeviceConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus gamma tau eOver g : ℝ) (k : Fin K) :
    case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g k =
      if g ≤ aggInvMarginalUtility LInv dBar piPlus then
        invMarginalUtility LInv dBar k piPlus
      else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
      else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) + eOver then
        invMarginalUtility LInv dBar k (tau * gamma)
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar (g - eOver))
      else invMarginalUtility LInv dBar k piMinus := by rfl

/-- Optimal three-zone net consumption schedule $z_t^\ast(g_t)$ in Case 3, with aggregated
consumption $f_t(\pi_t^+) - g_t$ in the net-consuming zone $g_t \le f_t(\pi_t^+)$. -/
noncomputable def case3OptNetConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eOver g : ℝ) : ℝ :=
  if g ≤ aggInvMarginalUtility LInv dBar piPlus then aggInvMarginalUtility LInv dBar piPlus - g
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver then 0
  else aggInvMarginalUtility LInv dBar piMinus + eOver - g

theorem case3OptNetConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus eOver g : ℝ) :
    case3OptNetConsumption LInv dBar piPlus piMinus eOver g =
      if g ≤ aggInvMarginalUtility LInv dBar piPlus then aggInvMarginalUtility LInv dBar piPlus - g
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver then 0
      else aggInvMarginalUtility LInv dBar piMinus + eOver - g := by rfl

/-- For $\overline{d} \succeq 0$, `case3OptDeviceConsumption` lies in $\mathcal{D}$. -/
theorem case3OptDeviceConsumption_mem_consumptionSet {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus gamma tau eOver g : ℝ) :
    case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g ∈
      consumptionSet dBar := by
  rw [mem_consumptionSet_iff]; intro k; rw [case3OptDeviceConsumption_def]
  split_ifs <;> exact invMarginalUtility_mem_Icc LInv (hdBar k) _

/-- In Case 3 with $\overline{e} \ge 0$, the storage never discharges ($0 \le e_t^\ast(g_t)$). -/
theorem case3OptStorageControl_nonneg {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau : ℝ) {eOver : ℝ} (heOver : 0 ≤ eOver) (g : ℝ) :
    0 ≤ case3OptStorageControl LInv dBar gamma tau eOver g := by
  rw [case3OptStorageControl_def]; split_ifs <;> linarith

/-- For $\underline{e}, \overline{e} \ge 0$, `case3OptStorageControl` lies in
$[-\underline{e}, \overline{e}]$. -/
theorem case3OptStorageControl_mem_Icc {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau : ℝ) {eUnder eOver : ℝ} (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    case3OptStorageControl LInv dBar gamma tau eOver g ∈ Set.Icc (-eUnder) eOver := by
  refine ⟨le_trans (neg_nonpos.mpr heUnder)
    (case3OptStorageControl_nonneg LInv dBar gamma tau heOver g), ?_⟩
  rw [case3OptStorageControl_def]; split_ifs <;> linarith

private noncomputable def case3TargetTotal {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus gamma tau eOver g : ℝ) : ℝ :=
  if g ≤ aggInvMarginalUtility LInv dBar piPlus then aggInvMarginalUtility LInv dBar piPlus
  else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) then g
  else if g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) + eOver then
    aggInvMarginalUtility LInv dBar (tau * gamma)
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver then g - eOver
  else aggInvMarginalUtility LInv dBar piMinus

private lemma case3_device_eq_target {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma tau eOver : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma) (hPiPlus : tau * gamma ≤ piPlus) :
    (∀ g k, case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g k =
      invMarginalUtility LInv dBar k
        (aggInvMarginalUtilityInv LInv dBar
          (case3TargetTotal LInv dBar piPlus piMinus gamma tau eOver g))) ∧
    (∀ g, case3TargetTotal LInv dBar piPlus piMinus gamma tau eOver g ∈
      Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
        (aggInvMarginalUtility LInv dBar piMinus)) ∧
    Monotone (case3TargetTotal LInv dBar piPlus piMinus gamma tau eOver) := by
  have h1 := antitone_aggInvMarginalUtility dBar hAnti hPiPlus
  have h2 := antitone_aggInvMarginalUtility dBar hAnti hPiMinus
  have hClamp : ∀ g, case3TargetTotal LInv dBar piPlus piMinus gamma tau eOver g =
      max (aggInvMarginalUtility LInv dBar piPlus)
        (min g (max (aggInvMarginalUtility LInv dBar (tau * gamma))
          (min (aggInvMarginalUtility LInv dBar piMinus) (g - eOver)))) := by
    intro g
    set m1 := min (aggInvMarginalUtility LInv dBar piMinus) (g - eOver)
    set m2 := max (aggInvMarginalUtility LInv dBar (tau * gamma)) m1
    set m3 := min g m2
    have hm2_ge : aggInvMarginalUtility LInv dBar (tau * gamma) ≤ m2 := le_max_left _ _
    simp only [case3TargetTotal]; split_ifs with c1 c2 c3 c4
    · have hm3 : m3 = g := min_eq_left (by linarith)
      rw [hm3, max_eq_left c1]
    · have hm3 : m3 = g := min_eq_left (by linarith)
      rw [hm3, max_eq_right (le_of_not_ge c1)]
    · have hm1_le : m1 ≤ aggInvMarginalUtility LInv dBar (tau * gamma) :=
        le_trans (min_le_right _ _) (by linarith)
      have hm2 : m2 = aggInvMarginalUtility LInv dBar (tau * gamma) := max_eq_left hm1_le
      have hm3 : m3 = aggInvMarginalUtility LInv dBar (tau * gamma) := by
        simp only [m3, hm2]; exact min_eq_right (le_of_not_ge c2)
      rw [hm3, max_eq_right h1]
    · have hm1 : m1 = g - eOver := min_eq_right (by linarith)
      have hm2 : m2 = g - eOver := by simp only [m2, hm1]; exact max_eq_right (by linarith)
      have hm3 : m3 = g - eOver := by simp only [m3, hm2]; exact min_eq_right (by linarith)
      rw [hm3, max_eq_right (by linarith)]
    · have hm1 : m1 = aggInvMarginalUtility LInv dBar piMinus := min_eq_left (by linarith)
      have hm2 : m2 = aggInvMarginalUtility LInv dBar piMinus := by
        simp only [m2, hm1]; exact max_eq_right h2
      have hm3 : m3 = aggInvMarginalUtility LInv dBar piMinus := by
        simp only [m3, hm2]; exact min_eq_right (by linarith)
      rw [hm3, max_eq_right (le_trans h1 h2)]
  refine ⟨fun g k ↦ ?_, fun g ↦ ?_, fun g₁ g₂ hg ↦ ?_⟩
  · simp only [case3OptDeviceConsumption_def, case3TargetTotal]; split_ifs
    · exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piPlus k).symm
    · rfl
    · exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti (tau * gamma)
        k).symm
    · rfl
    · exact (invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAnti piMinus k).symm
  · simp only [case3TargetTotal, Set.mem_Icc]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · rw [hClamp g₁, hClamp g₂]
    exact max_le_max le_rfl (min_le_min hg (max_le_max le_rfl (min_le_min le_rfl (by linarith))))

/-- Net consumption identity $\mathbf{1}^\top d^\ast(g_t) + e^\ast(g_t) - g_t = z^\ast(g_t)$ in
Case 3. -/
theorem netConsumption_case3Opt {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma tau eOver : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (hCont : ∀ k, Continuous (LInv k)) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hPiPlus : tau * gamma ≤ piPlus) (g : ℝ) :
    netConsumption (case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g)
      (case3OptStorageControl LInv dBar gamma tau eOver g) g =
      case3OptNetConsumption LInv dBar piPlus piMinus eOver g := by
  obtain ⟨hComp, hMem, _⟩ := case3_device_eq_target dBar hAnti heOver hPiMinus hPiPlus
  have hTot :
      totalConsumption (case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g) =
        case3TargetTotal LInv dBar piPlus piMinus gamma tau eOver g := by
    rw [totalConsumption_def]; simp_rw [hComp g, ← aggInvMarginalUtility_def]
    exact aggInvMarginalUtility_aggInvMarginalUtilityInv hCont (le_trans hPiMinus hPiPlus) (hMem g)
  rw [netConsumption_def, hTot, case3OptStorageControl_def, case3OptNetConsumption_def]
  simp only [case3TargetTotal]
  have h1 := antitone_aggInvMarginalUtility dBar hAnti hPiPlus
  have h2 := antitone_aggInvMarginalUtility dBar hAnti hPiMinus
  split_ifs <;> linarith

/-- In Case 3 with $\overline{e} \ge 0$, `case3OptStorageControl` is monotone in $g_t$. -/
theorem monotone_case3OptStorageControl {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau : ℝ) {eOver : ℝ} (heOver : 0 ≤ eOver) :
    Monotone (case3OptStorageControl LInv dBar gamma tau eOver) := by
  intro g₁ g₂ hg; simp only [case3OptStorageControl_def]; split_ifs <;> linarith

/-- In Case 3, `case3OptDeviceConsumption` is monotone in $g_t$ for each device $k$. -/
theorem monotone_case3OptDeviceConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus gamma tau eOver : ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (hCont : ∀ k, Continuous (LInv k)) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hPiPlus : tau * gamma ≤ piPlus) (k : Fin K) :
    Monotone (fun g ↦ case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g k) := by
  obtain ⟨hComp, hMem, hMono⟩ := case3_device_eq_target dBar hAnti heOver hPiMinus hPiPlus
  intro g₁ g₂ hg; dsimp only; rw [hComp g₁ k, hComp g₂ k]
  exact monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv hAnti hCont
    (le_trans hPiMinus hPiPlus) (hMem g₁) (hMem g₂) (hMono hg) k

/-- In Case 3, `case3OptNetConsumption` is antitone in $g_t$. -/
theorem antitone_case3OptNetConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus eOver : ℝ} (hAnti : ∀ k, Antitone (LInv k)) (heOver : 0 ≤ eOver)
    (hPi : piMinus ≤ piPlus) :
    Antitone (case3OptNetConsumption LInv dBar piPlus piMinus eOver) := by
  have hF : aggInvMarginalUtility LInv dBar piPlus ≤
      aggInvMarginalUtility LInv dBar piMinus + eOver := by
    linarith [antitone_aggInvMarginalUtility dBar hAnti hPi]
  have hEq : ∀ g, case3OptNetConsumption LInv dBar piPlus piMinus eOver g =
      max (aggInvMarginalUtility LInv dBar piPlus - g)
        (min 0 (aggInvMarginalUtility LInv dBar piMinus + eOver - g)) := by
    intro g; rw [case3OptNetConsumption_def]; split_ifs with c1 c2
    · exact (max_eq_left (le_trans (min_le_left _ _) (by linarith))).symm
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  intro g₁ g₂ hg; rw [hEq g₁, hEq g₂]
  exact max_le_max (by linarith) (min_le_min le_rfl (by linarith))

private lemma exists_shadow_price_case3 {K : ℕ} {L LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {piPlus piMinus tau rho gamma eUnder eOver g : ℝ} (hAnti : ∀ k, Antitone (L k))
    (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k)) (hCont : ∀ k, Continuous (LInv k))
    (heOver : 0 ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma) (hPiPlus : tau * gamma ≤ piPlus)
    (hRho : piPlus ≤ gamma / rho) :
    let dStar := case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g
    let eStar := case3OptStorageControl LInv dBar gamma tau eOver g
    let zStar := netConsumption dStar eStar g
    ∃ lam ∈ Set.Icc piMinus piPlus,
      (∀ k, dStar k = invMarginalUtility LInv dBar k lam) ∧
      (∀ e ∈ Set.Icc (-eUnder) eOver,
        gamma * socDelta tau rho e - lam * e ≤ gamma * socDelta tau rho eStar - lam * eStar) ∧
      nemPayment piPlus piMinus 0 zStar - lam * zStar = 0 ∧
      (piMinus < tau * gamma → tau * gamma < piPlus → piPlus < gamma / rho →
        ∀ e ∈ Set.Icc (-eUnder) eOver, e ≠ eStar →
          gamma * socDelta tau rho e - lam * e < gamma * socDelta tau rho eStar - lam * eStar ∨
            (zStar = 0 ∧ piMinus < lam ∧ lam < piPlus)) := by
  have hAntiInv : ∀ k, Antitone (LInv k) :=
    fun k ↦ antitone_of_antitone_rightInverse (hAnti k) (hRightInv k)
  have hEff : tau * gamma ≤ gamma / rho := le_trans hPiPlus hRho
  have hF1 := antitone_aggInvMarginalUtility dBar hAntiInv hPiPlus
  have hF2 := antitone_aggInvMarginalUtility dBar hAntiInv hPiMinus
  intro dStar eStar zStar
  have hz_eq : zStar = case3OptNetConsumption LInv dBar piPlus piMinus eOver g :=
    netConsumption_case3Opt dBar hAntiInv hCont heOver hPiMinus hPiPlus g
  by_cases h1 : g ≤ aggInvMarginalUtility LInv dBar piPlus
  · have heS : eStar = 0 := by
      dsimp only [eStar]; rw [case3OptStorageControl_def]; split_ifs <;> linarith
    have hz_nonneg : 0 ≤ zStar := by
      rw [hz_eq, case3OptNetConsumption_def]; simp only [h1, ↓reduceIte]; linarith
    refine ⟨piPlus, ⟨le_trans hPiMinus hPiPlus, le_rfl⟩,
      fun k ↦ by
        dsimp only [dStar]; rw [case3OptDeviceConsumption_def]; simp only [h1, ↓reduceIte],
      fun e _ ↦ by rw [heS]; exact (storage_lagrangian_le_of_idle hPiPlus hRho).1,
      nemPayment_sub_piPlus_mul_eq_zero_of_nonneg piPlus piMinus hz_nonneg,
      fun _ hPiPlus_lt hRho_lt e _ hne ↦ Or.inl ?_⟩
    rw [heS] at hne ⊢
    exact (storage_lagrangian_le_of_idle (e := e) hPiPlus hRho).2 hPiPlus_lt hRho_lt hne
  · by_cases h2 : g ≤ aggInvMarginalUtility LInv dBar (tau * gamma)
    · have heS : eStar = 0 := by
        dsimp only [eStar]; rw [case3OptStorageControl_def]; split_ifs <;> linarith
      have h_le : g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver := by linarith
      have hz0 : zStar = 0 := by
        rw [hz_eq, case3OptNetConsumption_def]; simp only [h1, h_le, ↓reduceIte]
      have h_mem : g ∈ Set.Icc (aggInvMarginalUtility LInv dBar piPlus)
          (aggInvMarginalUtility LInv dBar (tau * gamma)) := ⟨le_of_not_ge h1, h2⟩
      rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hPiPlus h_mem with
        ⟨lam, hlam, hlam_eq⟩
      have hlam_lt : lam < piPlus :=
        lt_of_le_of_ne hlam.2 fun h_eq ↦ h1 (by rw [h_eq] at hlam_eq; linarith)
      refine ⟨lam, ⟨le_trans hPiMinus hlam.1, hlam.2⟩, fun k ↦ ?_,
        fun e _ ↦ by
          rw [heS]; exact (storage_lagrangian_le_of_idle hlam.1 (le_trans hlam.2 hRho)).1,
        nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz0,
        fun hPiMinus_lt _ _ _ _ _ ↦ Or.inr ⟨hz0, lt_of_lt_of_le hPiMinus_lt hlam.1, hlam_lt⟩⟩
      dsimp only [dStar]; rw [case3OptDeviceConsumption_def]; simp only [h1, h2, ↓reduceIte]
      rw [← hlam_eq]
      exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAntiInv lam k
    · by_cases h3 : g ≤ aggInvMarginalUtility LInv dBar (tau * gamma) + eOver
      · have hnlt : ¬g < aggInvMarginalUtility LInv dBar (tau * gamma) :=
          not_lt.mpr (le_of_not_ge h2)
        have heS : eStar = g - aggInvMarginalUtility LInv dBar (tau * gamma) := by
          dsimp only [eStar]; rw [case3OptStorageControl_def]; simp only [hnlt, h3, ↓reduceIte]
        have h_le : g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver := by linarith
        have hz0 : zStar = 0 := by
          rw [hz_eq, case3OptNetConsumption_def]; simp only [h1, h_le, ↓reduceIte]
        refine ⟨tau * gamma, ⟨hPiMinus, hPiPlus⟩,
          fun k ↦ by
            dsimp only [dStar]; rw [case3OptDeviceConsumption_def]
            simp only [h1, h2, h3, ↓reduceIte],
          fun e _ ↦ (storage_lagrangian_le_of_eq_charge_rate hEff rfl (by linarith)).2,
          nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus (tau * gamma) hz0,
          fun hPiMinus_lt hPiPlus_lt _ _ _ _ ↦ Or.inr ⟨hz0, hPiMinus_lt, hPiPlus_lt⟩⟩
      · by_cases h4 : g ≤ aggInvMarginalUtility LInv dBar piMinus + eOver
        · have hnlt : ¬g < aggInvMarginalUtility LInv dBar (tau * gamma) :=
            not_lt.mpr (le_of_not_ge h2)
          have heS : eStar = eOver := by
            dsimp only [eStar]; rw [case3OptStorageControl_def]; simp only [hnlt, h3, ↓reduceIte]
          have hz0 : zStar = 0 := by
            rw [hz_eq, case3OptNetConsumption_def]; simp only [h1, h4, ↓reduceIte]
          have h_mem : g - eOver ∈ Set.Icc (aggInvMarginalUtility LInv dBar (tau * gamma))
              (aggInvMarginalUtility LInv dBar piMinus) := ⟨by linarith, by linarith⟩
          rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hPiMinus h_mem with
            ⟨lam, hlam, hlam_eq⟩
          have hlam_lt : lam < tau * gamma :=
            lt_of_le_of_ne hlam.2 fun h_eq ↦ by rw [h_eq] at hlam_eq; linarith
          refine ⟨lam, ⟨hlam.1, le_trans hlam.2 hPiPlus⟩, fun k ↦ ?_,
            fun e he ↦ by
              rw [heS]; exact (storage_lagrangian_le_of_charge heOver hlam.2 hEff he.2).1,
            nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz0,
            fun _ _ _ e he hne ↦ Or.inl ?_⟩
          · dsimp only [dStar]; rw [case3OptDeviceConsumption_def]
            simp only [h1, h2, h3, h4, ↓reduceIte]; rw [← hlam_eq]
            exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAntiInv lam k
          · rw [heS] at hne ⊢
            exact (storage_lagrangian_le_of_charge heOver hlam.2 hEff he.2).2 hlam_lt hne
        · have hnlt : ¬g < aggInvMarginalUtility LInv dBar (tau * gamma) :=
            not_lt.mpr (le_of_not_ge h2)
          have heS : eStar = eOver := by
            dsimp only [eStar]; rw [case3OptStorageControl_def]; simp only [hnlt, h3, ↓reduceIte]
          have hz_nonpos : zStar ≤ 0 := by
            rw [hz_eq, case3OptNetConsumption_def]; simp only [h1, h4, ↓reduceIte]; linarith
          refine ⟨piMinus, ⟨le_rfl, le_trans hPiMinus hPiPlus⟩,
            fun k ↦ by
              dsimp only [dStar]; rw [case3OptDeviceConsumption_def]
              simp only [h1, h2, h3, h4, ↓reduceIte],
            fun e he ↦ by
              rw [heS]; exact (storage_lagrangian_le_of_charge heOver hPiMinus hEff he.2).1,
            nemPayment_sub_piMinus_mul_eq_zero_of_nonpos piPlus piMinus hz_nonpos,
            fun hPiMinus_lt _ _ e he hne ↦ Or.inl ?_⟩
          rw [heS] at hne ⊢
          exact (storage_lagrangian_le_of_charge heOver hPiMinus hEff he.2).2 hPiMinus_lt hne

/-- Global optimality in Case 3 ($\pi_t^- \le \tau \gamma \le \pi_t^+ \le \gamma / \rho$) for all
$g_t \in \mathbb{R}$ and $\overline{e} \ge 0$. -/
theorem prop_PolicyCase3_maximizes_stageCooptObjective {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus ≤ tau * gamma) (hPiPlus : tau * gamma ≤ piPlus)
    (hRho : piPlus ≤ gamma / rho) (g : ℝ) {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar)
    {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g)
        (case3OptStorageControl LInv dBar gamma tau eOver g) g := by
  rcases exists_shadow_price_case3 (eUnder := eUnder) hAnti hRightInv hCont heOver hPiMinus hPiPlus
      hRho with ⟨lam, hlam, hdStar, heStar, hNem, _⟩
  exact stageCooptObjective_le_of_shadow_price hdBar hDeriv hAnti hRightInv hlam hdStar
    (heStar e he) hNem hd

/-- Strict uniqueness in Case 3 under $\pi_t^- < \tau \gamma < \pi_t^+ < \gamma / \rho$,
$\overline{e} \ge 0$, and strictly antitone marginal utilities $L_k$. -/
theorem prop_PolicyCase3_unique_maximizer {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus tau rho gamma eUnder eOver : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (heOver : 0 ≤ eOver)
    (hPiMinus : piMinus < tau * gamma) (hPiPlus : tau * gamma < piPlus)
    (hRho : piPlus < gamma / rho) (g : ℝ) {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar)
    {e : ℝ} (he : e ∈ Set.Icc (-eUnder) eOver)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g)
        (case3OptStorageControl LInv dBar gamma tau eOver g) g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = case3OptDeviceConsumption LInv dBar piPlus piMinus gamma tau eOver g ∧
      e = case3OptStorageControl LInv dBar gamma tau eOver g := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_case3 (eUnder := eUnder) hAnti hRightInv hCont heOver
      (le_of_lt hPiMinus) (le_of_lt hPiPlus) (le_of_lt hRho) with
    ⟨lam, hlam, hdStar, heStar, hNem, hStrictE⟩
  exact eq_of_stageCooptObjective_ge_of_shadow_price hdBar hDeriv hStrictAnti hRightInv hlam hdStar
    (heStar e he) hNem (hStrictE hPiMinus hPiPlus hRho e he) hd hMax

/-! ### Exhaustive Six-Regime Stagewise Salvage Classification -/

/-- Exhaustive stagewise classification: whenever $\pi_t^- \le \pi_t^+$ and
$\tau \gamma \le \gamma / \rho$, at least one of the six orderings between
$(\pi_t^-, \pi_t^+)$ and $(\tau \gamma, \gamma / \rho)$ holds. -/
theorem salvage_regime_classification {piPlus piMinus tau rho gamma : ℝ}
    (hPi : piMinus ≤ piPlus) (hEff : tau * gamma ≤ gamma / rho) :
    (piMinus ≤ tau * gamma ∧ tau * gamma ≤ gamma / rho ∧ gamma / rho ≤ piPlus) ∨
      (tau * gamma ≤ gamma / rho ∧ gamma / rho ≤ piMinus ∧ piMinus ≤ piPlus) ∨
      (piMinus ≤ piPlus ∧ piPlus ≤ tau * gamma ∧ tau * gamma ≤ gamma / rho) ∨
      (tau * gamma ≤ piMinus ∧ piMinus ≤ piPlus ∧ piPlus ≤ gamma / rho) ∨
      (tau * gamma ≤ piMinus ∧ piMinus ≤ gamma / rho ∧ gamma / rho ≤ piPlus) ∨
      (piMinus ≤ tau * gamma ∧ tau * gamma ≤ piPlus ∧ piPlus ≤ gamma / rho) := by
  rcases le_total piMinus (tau * gamma) with h1 | h1
  · rcases le_total piPlus (tau * gamma) with h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨hPi, h2, hEff⟩))
    · rcases le_total (gamma / rho) piPlus with h3 | h3
      · exact Or.inl ⟨h1, hEff, h3⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
  · rcases le_total (gamma / rho) piMinus with h2 | h2
    · exact Or.inr (Or.inl ⟨hEff, h2, hPi⟩)
    · rcases le_total (gamma / rho) piPlus with h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hPi, h3⟩)))

/-! ### Boundary and Regime-Condition Counterexample Witnesses -/

/-- Horizon-extrema vs. stagewise witness on a $T = 2, K = 1$ quadratic utility instance
($U(d) = 10 d - d^2$, $\overline{d} = 5$, $\tau = \rho = 1$, $\underline{e} = \overline{e} = 1$,
$\gamma = 2$, $\pi^- = (1, 3)$, $\pi^+ = (4, 5)$): $\gamma / \rho = 2 < \max_t \pi_t^- = 3 \le
\min_t \pi_t^+ = 4$, yet at stage $t = 0$ and $g_0 = 10$, maximal discharging $e_0 = -1$ yields
strictly smaller `stageCooptObjective` than maximal charging $e_0 = 1$ for every $d \in
\mathcal{D}$. -/
theorem errata_prop_PolicyCase1_horizonExtrema_discrepancy :
    let U : Fin 1 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let piMinus : Fin 2 → ℝ := ![1, 3]
    let piPlus : Fin 2 → ℝ := ![4, 5]
    (∀ t, 0 < piMinus t ∧ piMinus t ≤ piPlus t) ∧
      (2 : ℝ) / 1 < max (piMinus 0) (piMinus 1) ∧
      max (piMinus 0) (piMinus 1) ≤ min (piPlus 0) (piPlus 1) ∧
      ∀ d ∈ consumptionSet dBar,
        stageCooptObjective U (piPlus 0) (piMinus 0) 1 1 2 d (-1) 10 <
          stageCooptObjective U (piPlus 0) (piMinus 0) 1 1 2 d 1 10 := by
  intro U dBar piMinus piPlus
  refine ⟨fun t ↦ by fin_cases t <;> norm_num [piMinus, piPlus], by norm_num [piMinus],
    by norm_num [piMinus, piPlus], fun d hd ↦ ?_⟩
  have hd_hi : d 0 ≤ 5 := (mem_consumptionSet_iff.mp hd 0).2
  have hTot : totalConsumption d = d 0 := by simp [totalConsumption_def]
  have hz_neg1 : netConsumption d (-1) 10 ≤ 0 := by rw [netConsumption_def, hTot]; linarith
  have hz_pos1 : netConsumption d 1 10 ≤ 0 := by rw [netConsumption_def, hTot]; linarith
  rw [stageCooptObjective_def, stageCooptObjective_def, prosumerSurplus_def, prosumerSurplus_def,
    nemPayment_of_nonpos (piPlus 0) (piMinus 0) 0 hz_neg1,
    nemPayment_of_nonpos (piPlus 0) (piMinus 0) 0 hz_pos1,
    socDelta_of_nonpos 1 1 (by norm_num : (-1 : ℝ) ≤ 0),
    socDelta_of_nonneg 1 1 (by norm_num : (0 : ℝ) ≤ 1),
    netConsumption_def, netConsumption_def, hTot]
  simp only [piMinus, Matrix.cons_val_zero]
  linarith

/-- Case 2 zero-clipped threshold witness on a $K = 1$ quadratic utility instance
($U(d) = 10 d - d^2$, $\overline{d} = 5$, $\pi^+ = 8$, $\pi^- = 4$, $\tau = 1 / 2$,
$\rho = 2 / 3$, $\gamma = 4$, $\underline{e} = \overline{e} = 3 > f(\pi^+) = 1$ so $\Delta^+ = 0$):
at $g = 0 \le \Delta^+$, optimal net consumption is $0$, whereas
$f(\pi^+) - \underline{e} - g = -2$. -/
theorem errata_prop_PolicyCase2_netConsumption_zero_discrepancy :
    let U : Fin 1 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let LInv : Fin 1 → ℝ → ℝ := fun _ ↦ quadMarginalUtilityInv 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let dOpt := case2OptDeviceConsumption LInv dBar 8 4 4 (2 / 3) 3 0
    let eOpt := case2OptStorageControl LInv dBar 4 (2 / 3) 3 0
    (1 / 2 : ℝ) * 4 < 4 ∧ (4 : ℝ) < 4 / (2 / 3) ∧ (4 / (2 / 3) : ℝ) < 8 ∧
      max (aggInvMarginalUtility LInv dBar 8 - 3) 0 = 0 ∧
      (∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-3 : ℝ) 3,
        stageCooptObjective U 8 4 (1 / 2) (2 / 3) 4 d e 0 ≤
          stageCooptObjective U 8 4 (1 / 2) (2 / 3) 4 dOpt eOpt 0) ∧
      netConsumption dOpt eOpt 0 = 0 ∧
      aggInvMarginalUtility LInv dBar 8 - 3 - 0 = -2 ∧
      aggInvMarginalUtility LInv dBar 8 - 3 - 0 ≠ netConsumption dOpt eOpt 0 := by
  intro U LInv dBar dOpt eOpt
  have hInv : ∀ pi ∈ Set.Icc (0 : ℝ) 10, invMarginalUtility LInv dBar 0 pi = (10 - pi) / 2 := by
    intro pi hpi
    simp only [invMarginalUtility_def, LInv, dBar, quadMarginalUtilityInv_def]
    rw [min_eq_left (by linarith [hpi.1]), max_eq_right (by linarith [hpi.2])]
  have hAgg8 : aggInvMarginalUtility LInv dBar 8 = 1 := by
    rw [aggInvMarginalUtility_def, Fin.sum_univ_one, hInv 8 ⟨by norm_num, by norm_num⟩]; norm_num
  have hAgg6 : aggInvMarginalUtility LInv dBar (4 / (2 / 3)) = 2 := by
    rw [show (4 / (2 / 3) : ℝ) = 6 by norm_num, aggInvMarginalUtility_def, Fin.sum_univ_one,
      hInv 6 ⟨by norm_num, by norm_num⟩]; norm_num
  have hdOpt0 : dOpt 0 = 2 := by
    simp only [dOpt, case2OptDeviceConsumption_def, hAgg8, hAgg6]; norm_num
    rw [hInv 6 ⟨by norm_num, by norm_num⟩]; norm_num
  have heOpt : eOpt = -2 := by simp only [eOpt, case2OptStorageControl_def, hAgg6]; norm_num
  have hzOpt : netConsumption dOpt eOpt 0 = 0 := by
    rw [netConsumption_def, totalConsumption_def, Fin.sum_univ_one, hdOpt0, heOpt]; norm_num
  have hMax : ∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-3 : ℝ) 3,
      stageCooptObjective U 8 4 (1 / 2) (2 / 3) 4 d e 0 ≤
        stageCooptObjective U 8 4 (1 / 2) (2 / 3) 4 dOpt eOpt 0 := fun d hd e he ↦
    prop_PolicyCase2_maximizes_stageCooptObjective (L := fun _ ↦ quadMarginalUtility 10 2)
      (fun _ ↦ by norm_num [dBar])
      (fun _ x hx ↦ hasDerivAt_quadUtility (by norm_num) (by norm_num [dBar]) hx)
      (fun _ ↦ (strictAnti_quadMarginalUtility 10 (by norm_num)).antitone)
      (fun _ ↦ rightInverse_quadMarginalUtilityInv 10 (by norm_num))
      (fun _ ↦ continuous_quadMarginalUtilityInv 10 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) hd he
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hAgg8]; norm_num, hMax, hzOpt,
    by rw [hAgg8]; norm_num, by rw [hAgg8, hzOpt]; norm_num⟩

/-- Case 3 net-consumption device-subscript witness on a $K = 2$ quadratic utility instance
($U_k(d) = 10 d - d^2$, $\overline{d}_k = 5$, $\pi^+ = 6$, $\pi^- = 2$, $\tau = 2 / 3$,
$\rho = 3 / 4$, $\gamma = 6$, $\underline{e} = \overline{e} = 1$): at $g = 1 \le f_t(\pi^+) = 4$,
optimal net consumption is $f_t(\pi^+) - g = 3$, whereas $f_{tk}(\pi^+) - g = 1 \ne 3$ for each
device $k$. -/
theorem errata_prop_PolicyCase3_netConsumption_device_discrepancy :
    let U : Fin 2 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let LInv : Fin 2 → ℝ → ℝ := fun _ ↦ quadMarginalUtilityInv 10 2
    let dBar : Fin 2 → ℝ := fun _ ↦ 5
    let dOpt := case3OptDeviceConsumption LInv dBar 6 2 6 (2 / 3) 1 1
    let eOpt := case3OptStorageControl LInv dBar 6 (2 / 3) 1 1
    (2 : ℝ) < (2 / 3) * 6 ∧ ((2 / 3 : ℝ) * 6) < 6 ∧ (6 : ℝ) < 6 / (3 / 4) ∧
      (1 : ℝ) ≤ aggInvMarginalUtility LInv dBar 6 ∧
      (∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-1 : ℝ) 1,
        stageCooptObjective U 6 2 (2 / 3) (3 / 4) 6 d e 1 ≤
          stageCooptObjective U 6 2 (2 / 3) (3 / 4) 6 dOpt eOpt 1) ∧
      netConsumption dOpt eOpt 1 = aggInvMarginalUtility LInv dBar 6 - 1 ∧
      netConsumption dOpt eOpt 1 = 3 ∧
      ∀ k : Fin 2, invMarginalUtility LInv dBar k 6 - 1 = 1 ∧
        invMarginalUtility LInv dBar k 6 - 1 ≠ netConsumption dOpt eOpt 1 := by
  intro U LInv dBar dOpt eOpt
  have hInv6 : ∀ k : Fin 2, invMarginalUtility LInv dBar k 6 = 2 := fun k ↦ by
    simp only [invMarginalUtility_def, LInv, dBar, quadMarginalUtilityInv_def]; norm_num
  have hInv4 : ∀ k : Fin 2, invMarginalUtility LInv dBar k 4 = 3 := fun k ↦ by
    simp only [invMarginalUtility_def, LInv, dBar, quadMarginalUtilityInv_def]; norm_num
  have hAgg6 : aggInvMarginalUtility LInv dBar 6 = 4 := by
    rw [aggInvMarginalUtility_def, Fin.sum_univ_two, hInv6 0, hInv6 1]; norm_num
  have hAgg4 : aggInvMarginalUtility LInv dBar ((2 / 3) * 6) = 6 := by
    rw [show ((2 / 3 : ℝ) * 6) = 4 by norm_num, aggInvMarginalUtility_def, Fin.sum_univ_two,
      hInv4 0, hInv4 1]; norm_num
  have hdOpt : ∀ k : Fin 2, dOpt k = 2 := fun k ↦ by
    simp only [dOpt, case3OptDeviceConsumption_def, hAgg6]; norm_num; exact hInv6 k
  have heOpt : eOpt = 0 := by simp only [eOpt, case3OptStorageControl_def, hAgg4]; norm_num
  have hzOpt : netConsumption dOpt eOpt 1 = 3 := by
    rw [netConsumption_def, totalConsumption_def, Fin.sum_univ_two, hdOpt 0, hdOpt 1, heOpt]
    norm_num
  have hMax : ∀ d ∈ consumptionSet dBar, ∀ e ∈ Set.Icc (-1 : ℝ) 1,
      stageCooptObjective U 6 2 (2 / 3) (3 / 4) 6 d e 1 ≤
        stageCooptObjective U 6 2 (2 / 3) (3 / 4) 6 dOpt eOpt 1 := fun d hd e he ↦
    prop_PolicyCase3_maximizes_stageCooptObjective (L := fun _ ↦ quadMarginalUtility 10 2)
      (fun _ ↦ by norm_num [dBar])
      (fun _ x hx ↦ hasDerivAt_quadUtility (by norm_num) (by norm_num [dBar]) hx)
      (fun _ ↦ (strictAnti_quadMarginalUtility 10 (by norm_num)).antitone)
      (fun _ ↦ rightInverse_quadMarginalUtilityInv 10 (by norm_num))
      (fun _ ↦ continuous_quadMarginalUtilityInv 10 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 hd he
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hAgg6]; norm_num, hMax,
    by rw [hzOpt, hAgg6]; norm_num, hzOpt, fun k ↦ ⟨by rw [hInv6 k]; norm_num,
      by rw [hInv6 k, hzOpt]; norm_num⟩⟩

end Papers.arxiv_2208_09781

end
