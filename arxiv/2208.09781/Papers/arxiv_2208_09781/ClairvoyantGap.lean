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

public import Papers.arxiv_2208_09781.Myopic

/-!
# Clairvoyant Upper Bound, Solution Gap, and Midnight-Start Optimality of MCO

This module formalizes Section V-A (`num_v7.tex`, clairvoyant one-shot convex relaxation upper
bound $R_{\mu^\sharp}$, percentage solution gap $G$, and zero-gap sample-path optimality of Myopic
Co-Optimization) of Ahmed S. Alahmed, Lang Tong, and Qing Zhao, *Co-Optimizing Distributed Energy
Resources in Linear Complexity under Net Energy Metering* (`arXiv:2208.09781v5`).

## Main declarations

- **Sample-path reward & non-causal clairvoyant upper bound $R_{\mu^\sharp}$**:
  `samplePathReward`, `samplePathReward_eq_sum_stageCooptObjective`, `relaxedSoCTrajectory`,
  `relaxedOneShotObjective`, `relaxedOneShotFeasibleSet`, `clairvoyantUpperBound`,
  `unclippedStageUpperBound`, `solutionGapPct`, `relaxedOneShotReward_le_clairvoyantUpperBound`,
  `samplePathReward_le_clairvoyantUpperBound`, `clairvoyantUpperBound_le_unclippedStageUpperBound`,
  `mco_solutionGapPct_nonpos`.
- **Exact sample-path optimality of MCO**: `mcoSchedule_eq_opt_of_socTrajectory_mem_Icc`,
  `mco_samplePathReward_eq_clairvoyantUpperBound`, `mco_solutionGapPct_eq_zero`,
  `mco_maximizes_samplePathReward`, `mco_unique_maximizer_samplePathReward`,
  `mco_samplePathReward_eq_clairvoyantUpperBound_of_empty_init`,
  `mco_samplePathReward_eq_clairvoyantUpperBound_of_nsl`.
- **Intended-domain midnight-start benchmark at $s_0 = 0$ violating Theorem 2's sufficient
  condition**: `mco_zero_gap_at_empty_soc_violating_nsl`.

## Source correspondence

- `num_v7.tex` Section V-A (Performance of Myopic Co-optimization Algorithm): `samplePathReward`,
  `relaxedSoCTrajectory`, `relaxedOneShotObjective`, `relaxedOneShotFeasibleSet`,
  `clairvoyantUpperBound`, `unclippedStageUpperBound`, `solutionGapPct`,
  `mco_solutionGapPct_eq_zero`, `mco_samplePathReward_eq_clairvoyantUpperBound_of_empty_init`,
  `mco_samplePathReward_eq_clairvoyantUpperBound_of_nsl`,
  `mco_zero_gap_at_empty_soc_violating_nsl`.
-/

public section

namespace Papers.arxiv_2208_09781

private lemma antitone_of_rightInverse_antitone {f g : ℝ → ℝ} (hf : Antitone f)
    (hInv : Function.RightInverse g f) : Antitone g := fun x y hxy ↦ by
  by_contra! hlt
  have hle : f (g y) ≤ f (g x) := hf (le_of_lt hlt)
  rw [hInv y, hInv x] at hle
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · exact lt_irrefl _ hlt
  · linarith

/-! ### Clairvoyant Upper Bound, Percentage Gap, and Optimality of MCO -/

/-- Deterministic sample-path cumulative reward
$\gamma (s_T - s_0) + \sum_{t=0}^{T-1} S_{\pi_t}^{\mathrm{NEM}}(d_t, e_t; g_t)$. -/
noncomputable def samplePathReward {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ)
    (d : Fin T → Fin K → ℝ) (e g : Fin T → ℝ) : ℝ :=
  terminalSalvage gamma (socTrajectory T tau rho s0 e (Fin.last T)) s0 +
    ∑ t : Fin T, prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t)

theorem samplePathReward_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (piPlus piMinus : Fin T → ℝ)
    (tau rho gamma s0 : ℝ) (d : Fin T → Fin K → ℝ) (e g : Fin T → ℝ) :
    samplePathReward U piPlus piMinus tau rho gamma s0 d e g =
      terminalSalvage gamma (socTrajectory T tau rho s0 e (Fin.last T)) s0 +
        ∑ t : Fin T, prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (e t) (g t) := by rfl

/-- Telescoping identity equating `samplePathReward` to the sum of `stageCooptObjective`. -/
theorem samplePathReward_eq_sum_stageCooptObjective {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ) (d : Fin T → Fin K → ℝ)
    (e g : Fin T → ℝ) :
    samplePathReward U piPlus piMinus tau rho gamma s0 d e g =
      ∑ t : Fin T,
        stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (d t) (e t) (g t) := by
  rw [samplePathReward_def, terminalSalvage_def, socTrajectory_last_sub_init, Finset.mul_sum,
    add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ (stageCooptObjective_def _ _ _ _ _ _ _ _ _).symm

/-- Relaxed state-of-charge trajectory $s_{t+1} = s_t + \tau e_t^+ - e_t^- / \rho$ under separate
non-negative charging and discharging variables $(e_t^+, e_t^-)$. -/
noncomputable def relaxedSoCTrajectory (T : ℕ) (tau rho s0 : ℝ)
    (ePlus eMinus : Fin T → ℝ) (t : Fin (T + 1)) : ℝ :=
  Fin.induction s0 (fun i s ↦ s + (tau * ePlus i - eMinus i / rho)) t

theorem relaxedSoCTrajectory_def (T : ℕ) (tau rho s0 : ℝ) (ePlus eMinus : Fin T → ℝ)
    (t : Fin (T + 1)) :
    relaxedSoCTrajectory T tau rho s0 ePlus eMinus t =
      Fin.induction s0 (fun i s ↦ s + (tau * ePlus i - eMinus i / rho)) t := by rfl

@[simp]
theorem relaxedSoCTrajectory_zero (T : ℕ) (tau rho s0 : ℝ) (ePlus eMinus : Fin T → ℝ) :
    relaxedSoCTrajectory T tau rho s0 ePlus eMinus 0 = s0 := by simp [relaxedSoCTrajectory]

@[simp]
theorem relaxedSoCTrajectory_succ (T : ℕ) (tau rho s0 : ℝ) (ePlus eMinus : Fin T → ℝ)
    (t : Fin T) :
    relaxedSoCTrajectory T tau rho s0 ePlus eMinus t.succ =
      relaxedSoCTrajectory T tau rho s0 ePlus eMinus t.castSucc +
        (tau * ePlus t - eMinus t / rho) := by simp [relaxedSoCTrajectory]

/-- Evaluated on $([e_t]^+, [e_t]^-)$, `relaxedSoCTrajectory` equals `socTrajectory`. -/
theorem relaxedSoCTrajectory_posPart_negPart (T : ℕ) (tau rho s0 : ℝ) (e : Fin T → ℝ)
    (t : Fin (T + 1)) :
    relaxedSoCTrajectory T tau rho s0 (fun i ↦ posPart (e i)) (fun i ↦ negPart (e i)) t =
      socTrajectory T tau rho s0 e t := by
  induction t using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [relaxedSoCTrajectory_succ, socTrajectory_castSucc_succ, ih, nextSoC_def, socDelta_def]

/-- Objective $\gamma \sum_{t=0}^{T-1} (\tau e_t^+ - e_t^- / \rho) + \sum_{t=0}^{T-1}
S_{\pi_t}^{\mathrm{NEM}}(d_t, e_t^+ - e_t^-; g_t)$ of the convex one-shot relaxation dropping
$[e_t]^+ [e_t]^- = 0$. -/
noncomputable def relaxedOneShotObjective {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma : ℝ) (g : Fin T → ℝ)
    (d : Fin T → Fin K → ℝ) (ePlus eMinus : Fin T → ℝ) : ℝ :=
  gamma * (∑ t : Fin T, (tau * ePlus t - eMinus t / rho)) +
    ∑ t : Fin T, prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t) (ePlus t - eMinus t) (g t)

theorem relaxedOneShotObjective_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma : ℝ) (g : Fin T → ℝ)
    (d : Fin T → Fin K → ℝ) (ePlus eMinus : Fin T → ℝ) :
    relaxedOneShotObjective U piPlus piMinus tau rho gamma g d ePlus eMinus =
      gamma * (∑ t : Fin T, (tau * ePlus t - eMinus t / rho)) +
        ∑ t : Fin T, prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t)
          (ePlus t - eMinus t) (g t) := by rfl

/-- Evaluated on $([e_t]^+, [e_t]^-)$, `relaxedOneShotObjective` equals `samplePathReward`. -/
theorem relaxedOneShotObjective_posPart_negPart {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ) (d : Fin T → Fin K → ℝ)
    (e g : Fin T → ℝ) :
    relaxedOneShotObjective U piPlus piMinus tau rho gamma g d
        (fun t ↦ posPart (e t)) (fun t ↦ negPart (e t)) =
      samplePathReward U piPlus piMinus tau rho gamma s0 d e g := by
  rw [relaxedOneShotObjective_def, samplePathReward_def, terminalSalvage_def,
    socTrajectory_last_sub_init]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun t _ ↦ (socDelta_def tau rho (e t)).symm
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [posPart_sub_negPart]

/-- Feasible set of the non-causal convex one-shot relaxation retaining consumption bounds
$d_t \in \mathcal{D}$, separate charge/discharge bounds $e_t^+ \in [0, \overline{e}]$,
$e_t^- \in [0, \underline{e}]$, and state-of-charge capacity bounds $0 \le s_t \le B$ from $s_0$. -/
def relaxedOneShotFeasibleSet {T K : ℕ} (dBar : Fin K → ℝ)
    (tau rho B eUnder eOver s0 : ℝ) :
    Set ((Fin T → Fin K → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
  {w | (∀ t, w.1 t ∈ consumptionSet dBar) ∧
    (∀ t, w.2.1 t ∈ Set.Icc 0 eOver) ∧
    (∀ t, w.2.2 t ∈ Set.Icc 0 eUnder) ∧
    (∀ t : Fin (T + 1), relaxedSoCTrajectory T tau rho s0 w.2.1 w.2.2 t ∈ Set.Icc 0 B)}

/-- Non-emptiness of `relaxedOneShotFeasibleSet` whenever $\overline{d} \succeq 0$,
$\underline{e}, \overline{e} \ge 0$, and $s_0 \in [0, B]$. -/
theorem relaxedOneShotFeasibleSet_nonempty {T K : ℕ} {dBar : Fin K → ℝ}
    {tau rho B eUnder eOver s0 : ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hs0 : s0 ∈ Set.Icc 0 B) :
    (relaxedOneShotFeasibleSet (T := T) dBar tau rho B eUnder eOver s0).Nonempty := by
  refine ⟨(0, 0, 0), fun _ ↦ mem_consumptionSet_iff.mpr fun k ↦ ⟨le_rfl, hdBar k⟩,
    fun _ ↦ ⟨le_rfl, heOver⟩, fun _ ↦ ⟨le_rfl, heUnder⟩, fun t ↦ ?_⟩
  have hconst : relaxedSoCTrajectory T tau rho s0 0 0 t = s0 := by
    induction t using Fin.induction with
    | zero => simp
    | succ i ih => rw [relaxedSoCTrajectory_succ, ih]; simp
  rwa [hconst]

/-- Any schedule `(d, e)` satisfying $d_t \in \mathcal{D}$, $e_t \in [-\underline{e},
\overline{e}]$, and $s_t \in [0, B]$ embeds into `relaxedOneShotFeasibleSet` via
$([e_t]^+, [e_t]^-)$. -/
theorem mem_relaxedOneShotFeasibleSet_posPart_negPart {T K : ℕ} {dBar : Fin K → ℝ}
    {tau rho B eUnder eOver s0 : ℝ} {d : Fin T → Fin K → ℝ} {e : Fin T → ℝ}
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hd : ∀ t, d t ∈ consumptionSet dBar)
    (he : ∀ t, e t ∈ Set.Icc (-eUnder) eOver)
    (hSoc : ∀ t : Fin (T + 1), socTrajectory T tau rho s0 e t ∈ Set.Icc 0 B) :
    (d, (fun t ↦ posPart (e t)), (fun t ↦ negPart (e t))) ∈
      relaxedOneShotFeasibleSet dBar tau rho B eUnder eOver s0 :=
  ⟨hd, fun t ↦ ⟨posPart_nonneg (e t), by
      dsimp only; rw [posPart_def]; exact max_le heOver (he t).2⟩,
    fun t ↦ ⟨negPart_nonneg (e t), by
      dsimp only; rw [negPart_def]; exact max_le heUnder (by linarith [(he t).1])⟩,
    fun t ↦ by dsimp only; rw [relaxedSoCTrajectory_posPart_negPart]; exact hSoc t⟩

/-- Non-causal clairvoyant upper bound $R_{\mu^\sharp}(g)$: supremum of `relaxedOneShotObjective`
over `relaxedOneShotFeasibleSet`. -/
noncomputable def clairvoyantUpperBound {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) : ℝ :=
  sSup ((fun w ↦ relaxedOneShotObjective U piPlus piMinus tau rho gamma g w.1 w.2.1 w.2.2) ''
    relaxedOneShotFeasibleSet dBar tau rho B eUnder eOver s0)

theorem clairvoyantUpperBound_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) :
    clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g =
      sSup ((fun w ↦ relaxedOneShotObjective U piPlus piMinus tau rho gamma g w.1 w.2.1 w.2.2) ''
        relaxedOneShotFeasibleSet dBar tau rho B eUnder eOver s0) := by rfl

/-- Stagewise unclipped upper bound $\sum_{t=0}^{T-1}
\mathrm{stageCooptObjective}_t(d_t^\ast(g_t), e_t^\ast(g_t), g_t)$ ignoring state-of-charge
capacity limits. -/
noncomputable def unclippedStageUpperBound {T K : ℕ} (U LInv : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver : ℝ)
    (g : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma
    (optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma eUnder eOver (g t))
    (optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) (g t)

theorem unclippedStageUpperBound_def {T K : ℕ} (U LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver : ℝ) (g : Fin T → ℝ) :
    unclippedStageUpperBound U LInv dBar piPlus piMinus tau rho gamma eUnder eOver g =
      ∑ t : Fin T, stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma
        (optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma eUnder eOver (g t))
        (optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) (g t) := by rfl

/-- `unclippedStageUpperBound` equals `samplePathReward` of the unclipped optimal schedule. -/
theorem unclippedStageUpperBound_eq_samplePathReward {T K : ℕ} (U LInv : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver s0 : ℝ)
    (g : Fin T → ℝ) :
    unclippedStageUpperBound U LInv dBar piPlus piMinus tau rho gamma eUnder eOver g =
      samplePathReward U piPlus piMinus tau rho gamma s0
        (fun t ↦ optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma
          eUnder eOver (g t))
        (fun t ↦ optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) g :=
  (samplePathReward_eq_sum_stageCooptObjective U piPlus piMinus tau rho gamma s0 _ _ g).symm

/-- Percentage performance gap $G := \frac{R - R_{\mu^\sharp}}{R_{\mu^\sharp}} \times 100$. -/
noncomputable def solutionGapPct (R RSharp : ℝ) : ℝ := (R - RSharp) / RSharp * 100

theorem solutionGapPct_def (R RSharp : ℝ) :
    solutionGapPct R RSharp = (R - RSharp) / RSharp * 100 := by rfl

/-- For $R_{\mu^\sharp} > 0$, `solutionGapPct R RSharp ≤ 0` iff $R \le R_{\mu^\sharp}$. -/
theorem solutionGapPct_nonpos_iff {R RSharp : ℝ} (hPos : 0 < RSharp) :
    solutionGapPct R RSharp ≤ 0 ↔ R ≤ RSharp := by
  rw [solutionGapPct_def]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hPos)) (by norm_num)⟩
  have hdiv : (R - RSharp) / RSharp ≤ 0 := by linarith
  linarith [(div_le_iff₀ hPos).mp hdiv]

/-- For $R_{\mu^\sharp} > 0$, `solutionGapPct R RSharp = 0` iff $R = R_{\mu^\sharp}$. -/
theorem solutionGapPct_eq_zero_iff {R RSharp : ℝ} (hPos : 0 < RSharp) :
    solutionGapPct R RSharp = 0 ↔ R = RSharp := by
  rw [solutionGapPct_def, mul_eq_zero, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; left; left; ring⟩
  rcases h with (h | h) | h <;> linarith

private lemma relaxed_step_le_socDelta {tau rho ePlus eMinus : ℝ}
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hePlus : 0 ≤ ePlus) (heMinus : 0 ≤ eMinus) :
    tau * ePlus - eMinus / rho ≤ socDelta tau rho (ePlus - eMinus) := by
  rw [socDelta_def]; rcases le_total 0 (ePlus - eMinus) with hnn | hnp
  · rw [posPart_of_nonneg hnn, negPart_of_nonneg hnn, zero_div, sub_zero]
    linarith [(le_div_iff₀ hrho0).mpr
      (show tau * eMinus * rho ≤ eMinus by nlinarith [show tau * rho ≤ 1 by nlinarith])]
  · rw [posPart_of_nonpos hnp, negPart_of_nonpos hnp, mul_zero, zero_sub]
    have h1 := (le_div_iff₀ hrho0).mpr
      (show tau * ePlus * rho ≤ ePlus by nlinarith [show tau * rho ≤ 1 by nlinarith])
    have h2 : (-(ePlus - eMinus)) / rho = eMinus / rho - ePlus / rho := by ring
    linarith

private lemma relaxedOneShotObjective_le_sum_stageCooptObjective {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {piPlus piMinus : Fin T → ℝ} {tau rho gamma : ℝ}
    {g : Fin T → ℝ} {d : Fin T → Fin K → ℝ} {ePlus eMinus : Fin T → ℝ}
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hgamma : 0 ≤ gamma)
    (hePlus : ∀ t, 0 ≤ ePlus t) (heMinus : ∀ t, 0 ≤ eMinus t) :
    relaxedOneShotObjective U piPlus piMinus tau rho gamma g d ePlus eMinus ≤
      ∑ t : Fin T, stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (d t)
        (ePlus t - eMinus t) (g t) := by
  rw [relaxedOneShotObjective_def]
  have hsum_le : gamma * (∑ t : Fin T, (tau * ePlus t - eMinus t / rho)) ≤
      gamma * (∑ t : Fin T, socDelta tau rho (ePlus t - eMinus t)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
      relaxed_step_le_socDelta htau0 htau1 hrho0 hrho1 (hePlus t) (heMinus t)) hgamma
  have heq : gamma * (∑ t : Fin T, socDelta tau rho (ePlus t - eMinus t)) +
      (∑ t : Fin T, prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (d t)
        (ePlus t - eMinus t) (g t)) =
      ∑ t : Fin T, stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (d t)
        (ePlus t - eMinus t) (g t) := by
    rw [Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ (stageCooptObjective_def _ _ _ _ _ _ _ _ _).symm
  linarith

section MultiStageRegularity

variable {T K : ℕ} {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma B eUnder eOver s0 : ℝ} {g : Fin T → ℝ}
  (hdBar : ∀ k, 0 ≤ dBar k)
  (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
  (hAnti : ∀ t k, Antitone (L t k))
  (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
  (hCont : ∀ t k, Continuous (LInv t k))
  (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
  (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
  (hg : ∀ t, 0 ≤ g t)

include hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
  hSalvage hg in
private lemma relaxedOneShotObjective_le_unclippedStageUpperBound {d : Fin T → Fin K → ℝ}
    {ePlus eMinus : Fin T → ℝ} (hd : ∀ t, d t ∈ consumptionSet dBar)
    (hePlus : ∀ t, ePlus t ∈ Set.Icc 0 eOver) (heMinus : ∀ t, eMinus t ∈ Set.Icc 0 eUnder) :
    relaxedOneShotObjective U piPlus piMinus tau rho gamma g d ePlus eMinus ≤
      unclippedStageUpperBound U LInv dBar piPlus piMinus tau rho gamma eUnder eOver g := by
  refine le_trans (relaxedOneShotObjective_le_sum_stageCooptObjective htau0 htau1 hrho0 hrho1
    hgamma (fun t ↦ (hePlus t).1) (fun t ↦ (heMinus t).1)) ?_
  rw [unclippedStageUpperBound_def]
  have hEff := tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨hPM, hPP⟩ := (sandwichedSalvage_iff htau0 hrho0).mp (hSalvage t)
  exact thm_OptSD_maximizes_stageCooptObjective hdBar (hDeriv t) (hAnti t) (hRightInv t) (hCont t)
    heUnder heOver hPM hEff hPP (hg t) (hd t)
    ⟨by linarith [(hePlus t).1, (heMinus t).2], by linarith [(hePlus t).2, (heMinus t).1]⟩

include hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
  hSalvage hg in
private lemma bddAbove_relaxedOneShotObjective (B s0 : ℝ) :
    BddAbove ((fun w ↦ relaxedOneShotObjective U piPlus piMinus tau rho gamma g w.1 w.2.1 w.2.2) ''
      relaxedOneShotFeasibleSet dBar tau rho B eUnder eOver s0) := by
  refine ⟨unclippedStageUpperBound U LInv dBar piPlus piMinus tau rho gamma eUnder eOver g, ?_⟩
  rintro _ ⟨w, ⟨hd, heP, heM, _⟩, rfl⟩
  exact relaxedOneShotObjective_le_unclippedStageUpperBound hdBar hDeriv hAnti hRightInv hCont
    htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hSalvage hg hd heP heM

include hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
  hSalvage hg in
/-- Convex simultaneous-charging-discharging relaxation bound: for every schedule `(d, ePlus,
eMinus)` in `relaxedOneShotFeasibleSet`, `relaxedOneShotObjective` is at most
`clairvoyantUpperBound`. -/
theorem relaxedOneShotReward_le_clairvoyantUpperBound {d : Fin T → Fin K → ℝ}
    {ePlus eMinus : Fin T → ℝ}
    (hFeas : (d, ePlus, eMinus) ∈ relaxedOneShotFeasibleSet dBar tau rho B eUnder eOver s0) :
    relaxedOneShotObjective U piPlus piMinus tau rho gamma g d ePlus eMinus ≤
      clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g :=
  le_csSup (bddAbove_relaxedOneShotObjective hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0
    hrho1 hgamma heUnder heOver hSalvage hg B s0) (Set.mem_image_of_mem _ hFeas)

include hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
  hSalvage hg in
/-- Clairvoyant upper bound: for every SoC-feasible schedule `(d, e)` satisfying
$d_t \in \mathcal{D}$, $e_t \in [-\underline{e}, \overline{e}]$, and $s_t \in [0, B]$,
`samplePathReward ... d e g ≤ clairvoyantUpperBound ... s0 g`. -/
theorem samplePathReward_le_clairvoyantUpperBound {d : Fin T → Fin K → ℝ} {e : Fin T → ℝ}
    (hd : ∀ t, d t ∈ consumptionSet dBar) (he : ∀ t, e t ∈ Set.Icc (-eUnder) eOver)
    (hSoc : ∀ t : Fin (T + 1), socTrajectory T tau rho s0 e t ∈ Set.Icc 0 B) :
    samplePathReward U piPlus piMinus tau rho gamma s0 d e g ≤
      clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g := by
  rw [← relaxedOneShotObjective_posPart_negPart U piPlus piMinus tau rho gamma s0 d e g]
  exact relaxedOneShotReward_le_clairvoyantUpperBound hdBar hDeriv hAnti hRightInv hCont htau0
    htau1 hrho0 hrho1 hgamma heUnder heOver hSalvage hg
    (mem_relaxedOneShotFeasibleSet_posPart_negPart heUnder heOver hd he hSoc)

include hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
  hSalvage hg in
/-- `clairvoyantUpperBound` never exceeds `unclippedStageUpperBound` whenever $s_0 \in [0, B]$. -/
theorem clairvoyantUpperBound_le_unclippedStageUpperBound (hs0 : s0 ∈ Set.Icc 0 B) :
    clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g ≤
      unclippedStageUpperBound U LInv dBar piPlus piMinus tau rho gamma eUnder eOver g := by
  rw [clairvoyantUpperBound_def]
  refine csSup_le ((relaxedOneShotFeasibleSet_nonempty hdBar heUnder heOver hs0).image _) ?_
  rintro _ ⟨w, ⟨hd, heP, heM, _⟩, rfl⟩
  exact relaxedOneShotObjective_le_unclippedStageUpperBound hdBar hDeriv hAnti hRightInv hCont
    htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hSalvage hg hd heP heM

include hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
  hSalvage hg in
/-- Non-positivity of MCO `solutionGapPct` for any $s_0 \in [0, B]$ when $R_{\mu^\sharp}(g) > 0$.
-/
theorem mco_solutionGapPct_nonpos (hs0 : s0 ∈ Set.Icc 0 B)
    (hPos : 0 < clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g) :
    solutionGapPct
      (samplePathReward U piPlus piMinus tau rho gamma s0
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g)
      (clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g) ≤ 0 :=
  (solutionGapPct_nonpos_iff hPos).mpr
    (samplePathReward_le_clairvoyantUpperBound hdBar hDeriv hAnti hRightInv hCont
      htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hSalvage hg
      (mcoDeviceSchedule_mem_consumptionSet LInv hdBar piPlus piMinus tau rho gamma B eUnder
        eOver s0 g)
      (mcoStorageSchedule_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g)
      (fun t ↦ by
        rw [← mcoStateTrajectory_eq_socTrajectory]
        exact mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g t))

end MultiStageRegularity

section SamplePathExactOptimality

variable {T K : ℕ} {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma B eUnder eOver s0 : ℝ} {g : Fin T → ℝ}
  (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
  (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hg : ∀ t, 0 ≤ g t)

include htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hg in
/-- Sample-path trajectory coincidence of myopic co-optimization: on any sample path $g_t \ge 0$
whose unclipped optimal SoC trajectory stays inside $[0, B]$, the MCO state, storage, consumption,
and net schedules coincide identically with the unclipped optimal schedules. -/
theorem mcoSchedule_eq_opt_of_socTrajectory_mem_Icc (dBar : Fin K → ℝ)
    (hAnti : ∀ t k, Antitone (LInv t k))
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
    (hTraj : ∀ t : Fin (T + 1),
      socTrajectory T tau rho s0
        (fun i ↦ optStorageControl (LInv i) dBar tau rho gamma eUnder eOver (g i)) t ∈
        Set.Icc 0 B) :
    mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g =
        socTrajectory T tau rho s0
          (fun t ↦ optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) ∧
      mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g =
        (fun t ↦ optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) ∧
      mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g =
        (fun t ↦ optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma
          eUnder eOver (g t)) ∧
      mcoNetSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g =
        (fun t ↦ optNetConsumption (LInv t) dBar (piPlus t) (piMinus t) eUnder eOver (g t)) := by
  let eStar : Fin T → ℝ :=
    fun i ↦ optStorageControl (LInv i) dBar tau rho gamma eUnder eOver (g i)
  have hStep (t : Fin T) := mcoStep_eq_opt_of_nextSoC_mem_Icc (piPlus := piPlus t)
    (piMinus := piMinus t) (B := B) (hTraj t.castSucc) htau0 htau1 hrho0 hrho1 hgamma heUnder
    heOver dBar (hAnti t) (hSalvage t) (hg t)
    (by rw [← socTrajectory_castSucc_succ T tau rho s0 eStar t]; exact hTraj t.succ)
  have hState_eq : ∀ t : Fin (T + 1),
      mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t =
        socTrajectory T tau rho s0 eStar t := by
    intro t; induction t using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [mcoStateTrajectory_succ, mcoStorageSchedule_def, ih,
        socTrajectory_castSucc_succ T tau rho s0 eStar i, (hStep i).1]
  exact ⟨funext hState_eq,
    funext fun t ↦ by rw [mcoStorageSchedule_def, hState_eq t.castSucc]; exact (hStep t).1,
    funext fun t ↦ by rw [mcoDeviceSchedule_def, hState_eq t.castSucc]; exact (hStep t).2.1,
    funext fun t ↦ by rw [mcoNetSchedule_def, hState_eq t.castSucc]; exact (hStep t).2.2⟩

include htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hg in
/-- Exact sample-path reward optimality of myopic co-optimization whenever the unclipped optimal SoC
trajectory stays inside $[0, B]$. -/
theorem mco_samplePathReward_eq_clairvoyantUpperBound (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k)) (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
    (hTraj : ∀ t : Fin (T + 1),
      socTrajectory T tau rho s0
        (fun i ↦ optStorageControl (LInv i) dBar tau rho gamma eUnder eOver (g i)) t ∈
        Set.Icc 0 B) :
    samplePathReward U piPlus piMinus tau rho gamma s0
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g =
      clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g := by
  have hs0 : s0 ∈ Set.Icc 0 B := by simpa using hTraj 0
  have hAntiInv : ∀ t k, Antitone (LInv t k) :=
    fun t k ↦ antitone_of_rightInverse_antitone (hAnti t k) (hRightInv t k)
  obtain ⟨_, hStor, hDev, _⟩ := mcoSchedule_eq_opt_of_socTrajectory_mem_Icc htau0 htau1 hrho0
    hrho1 hgamma heUnder heOver hg dBar hAntiInv hSalvage hTraj
  have hEqUnc : samplePathReward U piPlus piMinus tau rho gamma s0
      (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
      (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g =
      unclippedStageUpperBound U LInv dBar piPlus piMinus tau rho gamma eUnder eOver g := by
    rw [hDev, hStor, ← unclippedStageUpperBound_eq_samplePathReward]
  refine le_antisymm
    (samplePathReward_le_clairvoyantUpperBound hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0
      hrho1 hgamma heUnder heOver hSalvage hg
      (mcoDeviceSchedule_mem_consumptionSet LInv hdBar piPlus piMinus tau rho gamma B eUnder eOver
        s0 g)
      (mcoStorageSchedule_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g)
      (fun t ↦ by
        rw [← mcoStateTrajectory_eq_socTrajectory]
        exact mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g t))
    (hEqUnc ▸ clairvoyantUpperBound_le_unclippedStageUpperBound hdBar hDeriv hAnti hRightInv hCont
      htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hSalvage hg hs0)

include htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hg in
/-- Exact zero percentage gap (`solutionGapPct = 0`) of MCO whenever the unclipped optimal SoC
trajectory stays inside $[0, B]$ and $R_{\mu^\sharp}(g) > 0$. -/
theorem mco_solutionGapPct_eq_zero (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k)) (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
    (hTraj : ∀ t : Fin (T + 1),
      socTrajectory T tau rho s0
        (fun i ↦ optStorageControl (LInv i) dBar tau rho gamma eUnder eOver (g i)) t ∈
        Set.Icc 0 B)
    (hPos : 0 < clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g) :
    solutionGapPct
      (samplePathReward U piPlus piMinus tau rho gamma s0
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g)
      (clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g) = 0 :=
  (solutionGapPct_eq_zero_iff hPos).mpr
    (mco_samplePathReward_eq_clairvoyantUpperBound htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
      hg hdBar hDeriv hAnti hRightInv hCont hSalvage hTraj)

include htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hg in
/-- Global sample-path maximization of `samplePathReward` by MCO over all box-feasible schedules
whenever the unclipped optimal SoC trajectory stays inside $[0, B]$. -/
theorem mco_maximizes_samplePathReward (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k)) (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
    (hTraj : ∀ t : Fin (T + 1),
      socTrajectory T tau rho s0
        (fun i ↦ optStorageControl (LInv i) dBar tau rho gamma eUnder eOver (g i)) t ∈
        Set.Icc 0 B)
    {d : Fin T → Fin K → ℝ} {e : Fin T → ℝ}
    (hd : ∀ t, d t ∈ consumptionSet dBar) (he : ∀ t, e t ∈ Set.Icc (-eUnder) eOver) :
    samplePathReward U piPlus piMinus tau rho gamma s0 d e g ≤
      samplePathReward U piPlus piMinus tau rho gamma s0
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g := by
  obtain ⟨_, hStor, hDev, _⟩ := mcoSchedule_eq_opt_of_socTrajectory_mem_Icc htau0 htau1 hrho0
    hrho1 hgamma heUnder heOver hg dBar
    (fun t k ↦ antitone_of_rightInverse_antitone (hAnti t k) (hRightInv t k)) hSalvage hTraj
  rw [hDev, hStor, samplePathReward_eq_sum_stageCooptObjective,
    samplePathReward_eq_sum_stageCooptObjective]
  have hEff := tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨hPM, hPP⟩ := (sandwichedSalvage_iff htau0 hrho0).mp (hSalvage t)
  exact thm_OptSD_maximizes_stageCooptObjective hdBar (hDeriv t) (hAnti t) (hRightInv t) (hCont t)
    heUnder heOver hPM hEff hPP (hg t) (hd t) (he t)

include htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hg in
/-- Strict sample-path uniqueness of MCO under `StrictAnti (L t k)` and strict sandwiched salvage
inequalities whenever the unclipped optimal SoC trajectory stays inside $[0, B]$. -/
theorem mco_unique_maximizer_samplePathReward (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hStrictAnti : ∀ t k, StrictAnti (L t k))
    (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (hPiMinus : ∀ t, piMinus t / tau < gamma) (hPiPlus : ∀ t, gamma < rho * piPlus t)
    (hTraj : ∀ t : Fin (T + 1),
      socTrajectory T tau rho s0
        (fun i ↦ optStorageControl (LInv i) dBar tau rho gamma eUnder eOver (g i)) t ∈
        Set.Icc 0 B)
    {d : Fin T → Fin K → ℝ} {e : Fin T → ℝ}
    (hd : ∀ t, d t ∈ consumptionSet dBar) (he : ∀ t, e t ∈ Set.Icc (-eUnder) eOver)
    (hMax : samplePathReward U piPlus piMinus tau rho gamma s0
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g ≤
      samplePathReward U piPlus piMinus tau rho gamma s0 d e g) :
    d = mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g ∧
      e = mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g := by
  have hAnti : ∀ t k, Antitone (L t k) := fun t k ↦ (hStrictAnti t k).antitone
  have hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma :=
    fun t ↦ (sandwichedSalvage_def _ _ _ _ _).mpr ⟨le_of_lt (hPiMinus t), le_of_lt (hPiPlus t)⟩
  obtain ⟨_, hStor, hDev, _⟩ := mcoSchedule_eq_opt_of_socTrajectory_mem_Icc htau0 htau1 hrho0
    hrho1 hgamma heUnder heOver hg dBar
    (fun t k ↦ antitone_of_rightInverse_antitone (hAnti t k) (hRightInv t k)) hSalvage hTraj
  rw [hDev, hStor] at hMax ⊢
  rw [samplePathReward_eq_sum_stageCooptObjective, samplePathReward_eq_sum_stageCooptObjective]
    at hMax
  have hEff := tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma
  have hTerm_le : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (d t) (e t) (g t) ≤
        stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma
          (optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma eUnder eOver
            (g t))
          (optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) (g t) := fun t _ ↦ by
    obtain ⟨hPM, hPP⟩ := (sandwichedSalvage_iff htau0 hrho0).mp (hSalvage t)
    exact thm_OptSD_maximizes_stageCooptObjective hdBar (hDeriv t) (hAnti t) (hRightInv t)
      (hCont t) heUnder heOver hPM hEff hPP (hg t) (hd t) (he t)
  have hStage_eq := (Finset.sum_eq_sum_iff_of_le hTerm_le).mp
    (le_antisymm (Finset.sum_le_sum hTerm_le) hMax)
  have hPair (t : Fin T) := thm_OptSD_unique_maximizer hdBar (hDeriv t) (hStrictAnti t)
    (hRightInv t) (hCont t) heUnder heOver (by linarith [(div_lt_iff₀ htau0).mp (hPiMinus t)])
    hEff (by rw [div_lt_iff₀ hrho0]; linarith [hPiPlus t]) (hg t) (hd t) (he t)
    (le_of_eq (hStage_eq t (Finset.mem_univ t)).symm)
  exact ⟨funext fun t ↦ (hPair t).1, funext fun t ↦ (hPair t).2⟩

end SamplePathExactOptimality

/-- Exact zero-gap optimality of myopic co-optimization from an initially empty battery $s_0 = 0$:
whenever $\tau \overline{e} \le B$ and every stage $t \ge 1$ along the MCO trajectory keeps the
unclipped storage transition inside $[0, B]$, MCO attains `clairvoyantUpperBound` (even when
stage $0$ actively clips discharging at $s_0 = 0$). -/
theorem mco_samplePathReward_eq_clairvoyantUpperBound_of_empty_init {T K : ℕ}
    {U L LInv : Fin (T + 1) → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {piPlus piMinus : Fin (T + 1) → ℝ} {tau rho gamma B eUnder eOver : ℝ} {g : Fin (T + 1) → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k)) (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hB : tau * eOver ≤ B)
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma) (hg : ∀ t, 0 ≤ g t)
    (hTail : ∀ j : Fin T,
      nextSoC tau rho
        (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver 0 g j.succ.castSucc)
        (optStorageControl (LInv j.succ) dBar tau rho gamma eUnder eOver (g j.succ)) ∈
          Set.Icc 0 B) :
    samplePathReward U piPlus piMinus tau rho gamma 0
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver 0 g)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver 0 g) g =
      clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver 0 g := by
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, le_trans (mul_nonneg (le_of_lt htau0) heOver) hB⟩
  refine le_antisymm
    (samplePathReward_le_clairvoyantUpperBound hdBar hDeriv hAnti hRightInv hCont htau0 htau1 hrho0
      hrho1 hgamma heUnder heOver hSalvage hg
      (mcoDeviceSchedule_mem_consumptionSet LInv hdBar piPlus piMinus tau rho gamma B eUnder eOver
        0 g)
      (mcoStorageSchedule_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g)
      (fun t ↦ by
        rw [← mcoStateTrajectory_eq_socTrajectory]
        exact mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g t)) ?_
  rw [clairvoyantUpperBound_def]
  refine csSup_le ((relaxedOneShotFeasibleSet_nonempty hdBar heUnder heOver hs0).image _) ?_
  rintro _ ⟨w, ⟨hd, heP, heM, hSoc⟩, rfl⟩
  refine le_trans (relaxedOneShotObjective_le_sum_stageCooptObjective htau0 htau1 hrho0 hrho1
    hgamma (fun t ↦ (heP t).1) (fun t ↦ (heM t).1)) ?_
  rw [samplePathReward_eq_sum_stageCooptObjective]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) t
  · have hs1 : 0 ≤ tau * w.2.1 0 - w.2.2 0 / rho := by
      have h1 := (hSoc (0 : Fin (T + 1)).succ).1
      rw [relaxedSoCTrajectory_succ, show (0 : Fin (T + 1)).castSucc = 0 from rfl,
        relaxedSoCTrajectory_zero, zero_add] at h1
      exact h1
    have he0_nn : 0 ≤ w.2.1 0 - w.2.2 0 := by
      have hle : w.2.2 0 ≤ tau * w.2.1 0 * rho := (div_le_iff₀ hrho0).mp (by linarith)
      nlinarith [show tau * rho ≤ 1 by nlinarith, (heP 0).1]
    have he0_mem : w.2.1 0 - w.2.2 0 ∈
        Set.Icc (-mcoDischargeLimit eUnder rho 0) (mcoChargeLimit eOver B tau 0) := by
      rw [mcoDischargeLimit_def, mul_zero, min_eq_right heUnder, neg_zero,
        mcoChargeLimit_eq_eOver htau0 (by linarith)]
      exact ⟨he0_nn, by linarith [(heP 0).2, (heM 0).1]⟩
    have hFeas0 : (w.1 0, w.2.1 0 - w.2.2 0) ∈ socActionSet dBar tau rho B eUnder eOver 0 := by
      rw [socActionSet_eq_nslActionSet_mcoLimits dBar hs0 htau0 hrho0 heUnder heOver,
        mem_nslActionSet_iff]
      exact ⟨hd 0, he0_mem⟩
    rw [mcoDeviceSchedule_def, mcoStorageSchedule_def,
      show (0 : Fin (T + 1)).castSucc = 0 from rfl, mcoStateTrajectory_zero]
    exact mcoStep_maximizes_stageCooptObjective hs0 htau0 htau1 hrho0 hrho1 hgamma heUnder heOver
      hdBar (hDeriv 0) (hAnti 0) (hRightInv 0) (hCont 0) (hSalvage 0) (hg 0) hFeas0
  · have hAntiInv :=
      fun k ↦ antitone_of_rightInverse_antitone (hAnti j.succ k) (hRightInv j.succ k)
    have hStep := mcoStep_eq_opt_of_nextSoC_mem_Icc (piPlus := piPlus j.succ)
      (piMinus := piMinus j.succ)
      (mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g j.succ.castSucc)
      htau0 htau1 hrho0 hrho1 hgamma heUnder heOver dBar hAntiInv (hSalvage j.succ) (hg j.succ)
      (hTail j)
    rw [mcoDeviceSchedule_def, mcoStorageSchedule_def, hStep.1, hStep.2.1]
    obtain ⟨hPM, hPP⟩ := (sandwichedSalvage_iff htau0 hrho0).mp (hSalvage j.succ)
    exact thm_OptSD_maximizes_stageCooptObjective hdBar (hDeriv j.succ) (hAnti j.succ)
      (hRightInv j.succ) (hCont j.succ) heUnder heOver hPM
      (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma) hPP (hg j.succ) (hd j.succ)
      ⟨by linarith [(heP j.succ).1, (heM j.succ).2], by linarith [(heP j.succ).2, (heM j.succ).1]⟩

/-- Uniform sample-path optimality of MCO under $T \underline{e} / \rho \le s_0 \le B - T \tau
\overline{e}$: on every non-negative sample path $g_t \ge 0$, MCO matches `(optDeviceConsumption,
optStorageControl)` and achieves `clairvoyantUpperBound`. -/
theorem mco_samplePathReward_eq_clairvoyantUpperBound_of_nsl {T K : ℕ}
    {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {g : Fin T → ℝ} (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
    (hAnti : ∀ t k, Antitone (L t k)) (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
    (hCont : ∀ t k, Continuous (LInv t k))
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    (hgamma : 0 ≤ gamma) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
    (hs0_lo : (T : ℝ) * eUnder / rho ≤ s0) (hs0_hi : s0 ≤ B - (T : ℝ) * tau * eOver)
    (hg : ∀ t, 0 ≤ g t) :
    mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g =
        (fun t ↦ optDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma
          eUnder eOver (g t)) ∧
      mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g =
        (fun t ↦ optStorageControl (LInv t) dBar tau rho gamma eUnder eOver (g t)) ∧
      samplePathReward U piPlus piMinus tau rho gamma s0
          (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g)
          (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) g =
        clairvoyantUpperBound U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g := by
  have hTraj := socTrajectory_mem_Icc_of_nsl htau0 hrho0 heUnder heOver hs0_lo hs0_hi
    fun i ↦ optStorageControl_mem_Icc (LInv i) dBar tau rho gamma heUnder heOver (g i)
  obtain ⟨_, hStor, hDev, _⟩ := mcoSchedule_eq_opt_of_socTrajectory_mem_Icc htau0 htau1 hrho0
    hrho1 hgamma heUnder heOver hg dBar
    (fun t k ↦ antitone_of_rightInverse_antitone (hAnti t k) (hRightInv t k)) hSalvage hTraj
  exact ⟨hDev, hStor, mco_samplePathReward_eq_clairvoyantUpperBound htau0 htau1 hrho0 hrho1 hgamma
    heUnder heOver hg hdBar hDeriv hAnti hRightInv hCont hSalvage hTraj⟩

/-! ### Multi-Stage Midnight-Start Non-Vacuity Benchmark at $s_0 = 0$ Violating A2 -/

private lemma quad1_agg_eval {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 10) :
    invMarginalUtility (fun _ : Fin 1 ↦ quadMarginalUtilityInv 10 2) (fun _ : Fin 1 ↦ 5) 0 p =
        (10 - p) / 2 ∧
      aggInvMarginalUtility (fun _ : Fin 1 ↦ quadMarginalUtilityInv 10 2) (fun _ : Fin 1 ↦ 5) p =
        (10 - p) / 2 := by
  have h1 : invMarginalUtility (fun _ : Fin 1 ↦ quadMarginalUtilityInv 10 2) (fun _ : Fin 1 ↦ 5)
      0 p = (10 - p) / 2 := by
    rw [invMarginalUtility_def, quadMarginalUtilityInv_def, min_eq_left (by linarith [hp.1]),
      max_eq_right (by linarith [hp.2])]
  exact ⟨h1, by rw [aggInvMarginalUtility_def, Fin.sum_univ_one, h1]⟩

/-- Four-stage residential solar-storage benchmark starting at midnight with an empty battery
$s_0 = 0$ and zero solar generation $g_0 = 0$, lossy efficiencies $\tau = \rho = 4 / 5$, capacity
$B = 3$, symmetric limits $\underline{e} = \overline{e} = 3 / 2$, quadratic utility
$U(d) = 10 d - d^2$ ($\overline{d} = 5$), and $\pi^+ = 7, \pi^- = 2, \gamma = 4$: along
$g = (0, 22/5, 49/10, 0)$, the unclipped policy violates $s_1 \ge 0$ at midnight, whereas MCO
clips midnight discharge to keep $s_1 = 0$, charges during midday PV to $s_2 = 4/5$ and
$s_3 = 2 < B$, and discharges in the evening to $s_4 = 1/8 > 0$, achieving
`clairvoyantUpperBound = 3019 / 50 < unclippedStageUpperBound`, `solutionGapPct = 0`, and unique
global optimality over all SoC-feasible schedules. -/
theorem mco_zero_gap_at_empty_soc_violating_nsl :
    let U : Fin 4 → Fin 1 → ℝ → ℝ := fun _ _ ↦ quadUtility 10 2
    let LInv : Fin 4 → Fin 1 → ℝ → ℝ := fun _ _ ↦ quadMarginalUtilityInv 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let piPlus : Fin 4 → ℝ := fun _ ↦ 7
    let piMinus : Fin 4 → ℝ := fun _ ↦ 2
    let g : Fin 4 → ℝ :=
      fun t ↦ if t.val = 0 then 0 else if t.val = 1 then 22 / 5 else if t.val = 2 then 49 / 10
        else 0
    let sMCO := mcoStateTrajectory LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g
    let dMCO := mcoDeviceSchedule LInv dBar piPlus piMinus (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g
    let eMCO := mcoStorageSchedule LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g
    let RSharp := clairvoyantUpperBound U dBar piPlus piMinus (4 / 5) (4 / 5) 4 3 (3 / 2)
      (3 / 2) 0 g
    let RUnclip := unclippedStageUpperBound U LInv dBar piPlus piMinus (4 / 5) (4 / 5) 4 (3 / 2)
      (3 / 2) g
    (∀ t, SandwichedSalvage (piPlus t) (piMinus t) (4 / 5) (4 / 5) 4) ∧
      g 0 = 0 ∧ (0 : ℝ) < (4 : ℝ) * (3 / 2) / (4 / 5) ∧
      socTrajectory 4 (4 / 5) (4 / 5) 0
          (fun i ↦ optStorageControl (LInv i) dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (g i)) 1 < 0 ∧
      (∀ t : Fin 5, sMCO t ∈ Set.Icc 0 3) ∧
      mcoDischargeLimit (3 / 2) (4 / 5) (sMCO 0) < 3 / 2 ∧
      mcoDischargeLimit (3 / 2) (4 / 5) (sMCO 2) < 3 / 2 ∧
      mcoChargeLimit (3 / 2) 3 (4 / 5) (sMCO 3) < 3 / 2 ∧
      sMCO 0 = 0 ∧ sMCO 1 = 0 ∧ sMCO 2 = 4 / 5 ∧ sMCO 3 = 2 ∧ sMCO 4 = 1 / 8 ∧
      0 < RSharp ∧ RSharp = 3019 / 50 ∧ RSharp < RUnclip ∧
      samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 dMCO eMCO g = RSharp ∧
      solutionGapPct (samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 dMCO eMCO g) RSharp =
        0 ∧
      (∀ d e, (∀ t, d t ∈ consumptionSet dBar) → (∀ t, e t ∈ Set.Icc (-(3 / 2)) (3 / 2)) →
        (∀ t : Fin 5, socTrajectory 4 (4 / 5) (4 / 5) 0 e t ∈ Set.Icc 0 3) →
          samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 d e g ≤
            samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 dMCO eMCO g ∧
          (samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 dMCO eMCO g ≤
            samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 d e g →
              d = dMCO ∧ e = eMCO)) := by
  intro U LInv dBar piPlus piMinus g sMCO dMCO eMCO RSharp RUnclip
  let L : Fin 4 → Fin 1 → ℝ → ℝ := fun _ _ ↦ quadMarginalUtility 10 2
  let LInv1 : Fin 1 → ℝ → ℝ := fun _ ↦ quadMarginalUtilityInv 10 2
  have hSPO : sigmaPlusO LInv1 dBar 4 (4 / 5) = 5 / 2 := by
    rw [sigmaPlusO_def, show (4 : ℝ) / (4 / 5) = 5 by norm_num,
      (quad1_agg_eval ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hSP : sigmaPlus LInv1 dBar 4 (4 / 5) (3 / 2) = 1 := by
    rw [sigmaPlus_def, ← sigmaPlusO_def, hSPO]; norm_num
  have hSMO : sigmaMinusO LInv1 dBar 4 (4 / 5) = 17 / 5 := by
    rw [sigmaMinusO_def, show (4 / 5 : ℝ) * 4 = 16 / 5 by norm_num,
      (quad1_agg_eval ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hSM : sigmaMinus LInv1 dBar 4 (4 / 5) (3 / 2) = 49 / 10 := by
    rw [sigmaMinus_def, ← sigmaMinusO_def, hSMO]; norm_num
  have hDP : deltaPlus LInv1 dBar 7 (3 / 2) = 0 := by
    rw [deltaPlus_def, (quad1_agg_eval ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hDP0 : deltaPlus LInv1 dBar 7 0 = 3 / 2 := by
    rw [deltaPlus_def, (quad1_agg_eval ⟨by norm_num, by norm_num⟩).2]; norm_num
  have hSP0 : sigmaPlus LInv1 dBar 4 (4 / 5) 0 = 5 / 2 := by
    rw [sigmaPlus_def, ← sigmaPlusO_def, hSPO]; norm_num
  have heOpt0 : optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) 0 = -(3 / 2) := by
    rw [optStorageControl_def, hSP]; norm_num
  have heOpt1 : optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (22 / 5) = 1 := by
    rw [optStorageControl_def, hSP, hSPO, hSMO, hSM]; norm_num
  have heOpt2 :
      optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (49 / 10) = 3 / 2 := by
    rw [optStorageControl_def, hSP, hSPO, hSMO, hSM]; norm_num
  have hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) (4 / 5) (4 / 5) 4 := fun _ ↦ by
    rw [sandwichedSalvage_def]; norm_num [piPlus, piMinus]
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by dsimp [g]; split_ifs <;> norm_num
  have hAntiInv : ∀ t k, Antitone (LInv t k) := fun _ _ ↦
    antitone_quadMarginalUtilityInv 10 (by norm_num)
  have hsMCO0 : mcoStateTrajectory LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 0 = 0 :=
    mcoStateTrajectory_zero _ _ _ _ _ _ _ _ _ _
  have heMCO0 : mcoStorageSchedule LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 0 = 0 := by
    rw [mcoStorageSchedule_def, show (0 : Fin 4).castSucc = 0 from rfl, hsMCO0,
      mcoStepStorageControl_def, mcoDischargeLimit_def, mul_zero, min_eq_right (by norm_num)]
    dsimp [LInv, g]; rw [optStorageControl_def, hSP0]; norm_num
  have hdMCO0 :
      mcoDeviceSchedule LInv dBar piPlus piMinus (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 0 =
        fun _ ↦ 3 / 2 := funext fun k ↦ by
    rw [Subsingleton.elim k 0, mcoDeviceSchedule_def, show (0 : Fin 4).castSucc = 0 from rfl,
      hsMCO0, mcoStepDeviceConsumption_def, mcoDischargeLimit_def, mul_zero,
      min_eq_right (by norm_num)]
    dsimp [LInv, piPlus, piMinus, g]; rw [optDeviceConsumption_def, hDP0]; norm_num
    rw [(quad1_agg_eval ⟨by norm_num, by norm_num⟩).1]; norm_num
  have hsMCO1 : mcoStateTrajectory LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 1 = 0 := by
    change mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ (0 : Fin 4).succ = 0
    rw [mcoStateTrajectory_succ, show (0 : Fin 4).castSucc = 0 from rfl, hsMCO0, heMCO0,
      nextSoC_def, socDelta_of_nonneg _ _ le_rfl]; norm_num
  have hStep1 := mcoStep_eq_opt_of_nextSoC_mem_Icc (LInv := LInv 1) (piPlus := 7) (piMinus := 2)
    (tau := 4 / 5) (rho := 4 / 5) (gamma := 4) (B := 3) (eUnder := 3 / 2) (eOver := 3 / 2)
    (s := 0) (g := 22 / 5) ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) dBar (hAntiInv 1) (hSalvage 1)
    (by norm_num)
    (by dsimp [LInv]; rw [heOpt1, nextSoC_def, socDelta_of_nonneg _ _ (by norm_num)]; norm_num)
  have heMCO1 : mcoStorageSchedule LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 1 = 1 := by
    rw [mcoStorageSchedule_def, show (1 : Fin 4).castSucc = 1 from rfl, hsMCO1]
    dsimp [LInv, g]; rw [hStep1.1, heOpt1]
  have hsMCO2 :
      mcoStateTrajectory LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 2 = 4 / 5 := by
    change mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ (1 : Fin 4).succ = 4 / 5
    rw [mcoStateTrajectory_succ, show (1 : Fin 4).castSucc = 1 from rfl, hsMCO1, heMCO1,
      nextSoC_def, socDelta_of_nonneg _ _ (by norm_num)]; norm_num
  have hStep2 := mcoStep_eq_opt_of_nextSoC_mem_Icc (LInv := LInv 2) (piPlus := 7) (piMinus := 2)
    (tau := 4 / 5) (rho := 4 / 5) (gamma := 4) (B := 3) (eUnder := 3 / 2) (eOver := 3 / 2)
    (s := 4 / 5) (g := 49 / 10) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) dBar (hAntiInv 2)
    (hSalvage 2) (by norm_num)
    (by dsimp [LInv]; rw [heOpt2, nextSoC_def, socDelta_of_nonneg _ _ (by norm_num)]; norm_num)
  have heMCO2 :
      mcoStorageSchedule LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 2 = 3 / 2 := by
    rw [mcoStorageSchedule_def, show (2 : Fin 4).castSucc = 2 from rfl, hsMCO2]
    dsimp [LInv, g]; rw [hStep2.1, heOpt2]
  have hsMCO3 : mcoStateTrajectory LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 3 = 2 := by
    change mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ (2 : Fin 4).succ = 2
    rw [mcoStateTrajectory_succ, show (2 : Fin 4).castSucc = 2 from rfl, hsMCO2, heMCO2,
      nextSoC_def, socDelta_of_nonneg _ _ (by norm_num)]; norm_num
  have hStep3 := mcoStep_eq_opt_of_nextSoC_mem_Icc (LInv := LInv 3) (piPlus := 7) (piMinus := 2)
    (tau := 4 / 5) (rho := 4 / 5) (gamma := 4) (B := 3) (eUnder := 3 / 2) (eOver := 3 / 2)
    (s := 2) (g := 0) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) dBar (hAntiInv 3) (hSalvage 3)
    (by norm_num)
    (by dsimp [LInv]; rw [heOpt0, nextSoC_def, socDelta_of_nonpos _ _ (by norm_num)]; norm_num)
  have heMCO3 :
      mcoStorageSchedule LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 3 = -(3 / 2) := by
    rw [mcoStorageSchedule_def, show (3 : Fin 4).castSucc = 3 from rfl, hsMCO3]
    dsimp [LInv, g]; rw [hStep3.1, heOpt0]
  have hsMCO4 :
      mcoStateTrajectory LInv dBar (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 4 = 1 / 8 := by
    change mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ (3 : Fin 4).succ = 1 / 8
    rw [mcoStateTrajectory_succ, show (3 : Fin 4).castSucc = 3 from rfl, hsMCO3, heMCO3,
      nextSoC_def, socDelta_of_nonpos _ _ (by norm_num)]; norm_num
  have hTail : ∀ j : Fin 3,
      nextSoC (4 / 5) (4 / 5) (sMCO j.succ.castSucc)
        (optStorageControl (LInv j.succ) dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (g j.succ)) ∈
          Set.Icc 0 3 := fun j ↦ by
    dsimp [sMCO]; fin_cases j
    · change nextSoC (4 / 5) (4 / 5) (mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ 1) _ ∈ Set.Icc 0 3
      rw [hsMCO1]; dsimp [LInv, g]; rw [heOpt1, nextSoC_def, socDelta_of_nonneg _ _ (by norm_num)]
      norm_num
    · change nextSoC (4 / 5) (4 / 5) (mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ 2) _ ∈ Set.Icc 0 3
      rw [hsMCO2]; dsimp [LInv, g]; rw [heOpt2, nextSoC_def, socDelta_of_nonneg _ _ (by norm_num)]
      norm_num
    · change nextSoC (4 / 5) (4 / 5) (mcoStateTrajectory _ _ _ _ _ _ _ _ _ _ 3) _ ∈ Set.Icc 0 3
      rw [hsMCO3]; dsimp [LInv, g]; rw [heOpt0, nextSoC_def, socDelta_of_nonpos _ _ (by norm_num)]
      norm_num
  have hdBar : ∀ k, 0 ≤ dBar k := fun _ ↦ by norm_num [dBar]
  have hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x :=
    fun _ _ x hx ↦ hasDerivAt_quadUtility (by norm_num) (by norm_num [dBar]) hx
  have hStrictAnti : ∀ t k, StrictAnti (L t k) := fun _ _ ↦
    strictAnti_quadMarginalUtility 10 (by norm_num)
  have hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k) := fun _ _ ↦
    rightInverse_quadMarginalUtilityInv 10 (by norm_num)
  have hCont : ∀ t k, Continuous (LInv t k) := fun _ _ ↦ continuous_quadMarginalUtilityInv 10 2
  have hRewEqRSharp : samplePathReward U piPlus piMinus (4 / 5) (4 / 5) 4 0 dMCO eMCO g = RSharp :=
    mco_samplePathReward_eq_clairvoyantUpperBound_of_empty_init hdBar hDeriv
      (fun t k ↦ (hStrictAnti t k).antitone) hRightInv hCont (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hSalvage
      hg_nn hTail
  have hStageEval (d0 e0 g0 : ℝ) (hd0_le : d0 ≤ 5) :
      stageCooptObjective (fun _ : Fin 1 ↦ quadUtility 10 2) 7 2 (4 / 5) (4 / 5) 4 (fun _ ↦ d0)
          e0 g0 =
        (10 * d0 - d0 ^ 2) - (7 * max 0 (d0 + e0 - g0) - 2 * max 0 (-(d0 + e0 - g0))) +
          4 * ((4 / 5) * max 0 e0 - max 0 (-e0) / (4 / 5)) := by
    rw [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, Fin.sum_univ_one,
      quadUtility_def, show (10 : ℝ) / 2 = 5 by norm_num, nemPayment_def, netConsumption_def,
      totalConsumption_def, Fin.sum_univ_one, socDelta_def, posPart_def, negPart_def, posPart_def,
      negPart_def]
    simp only [hd0_le, ↓reduceIte]; ring
  have hdOpt22 : optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (22 / 5) =
      fun _ ↦ 17 / 5 := funext fun k ↦ by
    rw [Subsingleton.elim k 0, optDeviceConsumption_def, hDP, hSP, hSPO, hSMO, hSM]; norm_num
    rw [(quad1_agg_eval ⟨by norm_num, by norm_num⟩).1]; norm_num
  have hdOpt49 : optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (49 / 10) =
      fun _ ↦ 17 / 5 := funext fun k ↦ by
    rw [Subsingleton.elim k 0, optDeviceConsumption_def, hDP, hSP, hSPO, hSMO, hSM]; norm_num
    rw [(quad1_agg_eval ⟨by norm_num, by norm_num⟩).1]; norm_num
  have hdOpt0 : optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) 0 =
      fun _ ↦ 3 / 2 := funext fun k ↦ by
    rw [Subsingleton.elim k 0]
    have hEq : aggInvMarginalUtility LInv1 dBar (aggInvMarginalUtilityInv LInv1 dBar (3 / 2)) =
        3 / 2 := by
      rw [aggInvMarginalUtilityInv_def]
      exact Function.invFun_eq ⟨7, by rw [(quad1_agg_eval ⟨by norm_num, by norm_num⟩).2]; norm_num⟩
    rw [aggInvMarginalUtility_def, Fin.sum_univ_one] at hEq
    rw [optDeviceConsumption_def, hDP, hSP]; norm_num; exact hEq
  have hdMCO1 :
      mcoDeviceSchedule LInv dBar piPlus piMinus (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 1 =
        fun _ ↦ 17 / 5 := by
    rw [mcoDeviceSchedule_def, show (1 : Fin 4).castSucc = 1 from rfl, hsMCO1]
    dsimp [LInv, piPlus, piMinus, g]; rw [hStep1.2.1, hdOpt22]
  have hdMCO2 :
      mcoDeviceSchedule LInv dBar piPlus piMinus (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 2 =
        fun _ ↦ 17 / 5 := by
    rw [mcoDeviceSchedule_def, show (2 : Fin 4).castSucc = 2 from rfl, hsMCO2]
    dsimp [LInv, piPlus, piMinus, g]; rw [hStep2.2.1, hdOpt49]
  have hdMCO3 :
      mcoDeviceSchedule LInv dBar piPlus piMinus (4 / 5) (4 / 5) 4 3 (3 / 2) (3 / 2) 0 g 3 =
        fun _ ↦ 3 / 2 := by
    rw [mcoDeviceSchedule_def, show (3 : Fin 4).castSucc = 3 from rfl, hsMCO3]
    dsimp [LInv, piPlus, piMinus, g]; rw [hStep3.2.1, hdOpt0]
  have hRSharp_eq : RSharp = 3019 / 50 := by
    rw [← hRewEqRSharp, samplePathReward_eq_sum_stageCooptObjective, Fin.sum_univ_succ,
      Fin.sum_univ_three]
    change stageCooptObjective (U 0) 7 2 (4 / 5) (4 / 5) 4 (dMCO 0) (eMCO 0) 0 +
      (stageCooptObjective (U 1) 7 2 (4 / 5) (4 / 5) 4 (dMCO 1) (eMCO 1) (22 / 5) +
        stageCooptObjective (U 2) 7 2 (4 / 5) (4 / 5) 4 (dMCO 2) (eMCO 2) (49 / 10) +
        stageCooptObjective (U 3) 7 2 (4 / 5) (4 / 5) 4 (dMCO 3) (eMCO 3) 0) = 3019 / 50
    dsimp [dMCO, eMCO]
    rw [hdMCO0, heMCO0, hdMCO1, heMCO1, hdMCO2, heMCO2, hdMCO3, heMCO3]
    dsimp [U]
    rw [hStageEval (3 / 2) 0 0 (by norm_num), hStageEval (17 / 5) 1 (22 / 5) (by norm_num),
      hStageEval (17 / 5) (3 / 2) (49 / 10) (by norm_num),
      hStageEval (3 / 2) (-(3 / 2)) 0 (by norm_num)]
    norm_num
  have hRUnclip_eq : RUnclip = 3169 / 50 := by
    dsimp [RUnclip]; rw [unclippedStageUpperBound_def, Fin.sum_univ_succ, Fin.sum_univ_three]
    change stageCooptObjective (U 0) 7 2 (4 / 5) (4 / 5) 4
        (optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) 0)
        (optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) 0) 0 +
      (stageCooptObjective (U 1) 7 2 (4 / 5) (4 / 5) 4
        (optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (22 / 5))
        (optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (22 / 5)) (22 / 5) +
      stageCooptObjective (U 2) 7 2 (4 / 5) (4 / 5) 4
        (optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (49 / 10))
        (optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (49 / 10)) (49 / 10) +
      stageCooptObjective (U 3) 7 2 (4 / 5) (4 / 5) 4
        (optDeviceConsumption LInv1 dBar 7 2 (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) 0)
        (optStorageControl LInv1 dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) 0) 0) = 3169 / 50
    rw [hdOpt0, heOpt0, hdOpt22, heOpt1, hdOpt49, heOpt2]
    dsimp [U]
    rw [hStageEval (3 / 2) (-(3 / 2)) 0 (by norm_num),
      hStageEval (17 / 5) 1 (22 / 5) (by norm_num),
      hStageEval (17 / 5) (3 / 2) (49 / 10) (by norm_num)]
    norm_num
  have hRSharp_pos : 0 < RSharp := by linarith
  have hUnclip_viol : socTrajectory 4 (4 / 5) (4 / 5) 0
      (fun i ↦ optStorageControl (LInv i) dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (g i)) 1 < 0 := by
    change socTrajectory 4 (4 / 5) (4 / 5) 0 _ (0 : Fin 4).succ < 0
    rw [socTrajectory_castSucc_succ, show (0 : Fin 4).castSucc = 0 from rfl, socTrajectory_zero,
      nextSoC_def, show optStorageControl (LInv 0) dBar (4 / 5) (4 / 5) 4 (3 / 2) (3 / 2) (g 0) =
        -(3 / 2) by simpa [LInv, LInv1, g] using heOpt0,
      socDelta_of_nonpos _ _ (by norm_num)]; norm_num
  refine ⟨hSalvage, rfl, by norm_num, hUnclip_viol,
    mcoStateTrajectory_mem_Icc LInv dBar 4 ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) g,
    by dsimp [sMCO]; rw [hsMCO0, mcoDischargeLimit_def]; norm_num,
    by dsimp [sMCO]; rw [hsMCO2, mcoDischargeLimit_def]; norm_num,
    by dsimp [sMCO]; rw [hsMCO3, mcoChargeLimit_def]; norm_num,
    hsMCO0, hsMCO1, hsMCO2, hsMCO3, hsMCO4, hRSharp_pos, hRSharp_eq, by linarith, hRewEqRSharp,
    (solutionGapPct_eq_zero_iff hRSharp_pos).mpr hRewEqRSharp,
    fun d e hd he hSoc ↦ ⟨?_, fun hMax ↦ ?_⟩⟩
  · rw [hRewEqRSharp]
    exact samplePathReward_le_clairvoyantUpperBound hdBar hDeriv
      (fun t k ↦ (hStrictAnti t k).antitone) hRightInv hCont (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hSalvage hg_nn hd he
      hSoc
  · have hFeas0 : (d 0, e 0) ∈ socActionSet dBar (4 / 5) (4 / 5) 3 (3 / 2) (3 / 2) 0 := by
      rw [mem_socActionSet_iff, mem_nslActionSet_iff]
      refine ⟨⟨hd 0, he 0⟩, ?_⟩
      have hs1 := hSoc (0 : Fin 4).succ
      rwa [socTrajectory_castSucc_succ, show (0 : Fin 4).castSucc = 0 from rfl,
        socTrajectory_zero] at hs1
    have hTerm_le : ∀ t ∈ (Finset.univ : Finset (Fin 4)),
        stageCooptObjective (U t) (piPlus t) (piMinus t) (4 / 5) (4 / 5) 4 (d t) (e t) (g t) ≤
          stageCooptObjective (U t) (piPlus t) (piMinus t) (4 / 5) (4 / 5) 4 (dMCO t) (eMCO t)
            (g t) := fun t _ ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) t
      · dsimp [dMCO, eMCO]
        rw [mcoDeviceSchedule_def, mcoStorageSchedule_def, show (0 : Fin 4).castSucc = 0 from rfl,
          mcoStateTrajectory_zero]
        exact mcoStep_maximizes_stageCooptObjective ⟨le_rfl, by norm_num⟩ (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdBar
          (hDeriv 0) (fun k ↦ (hStrictAnti 0 k).antitone) (hRightInv 0) (hCont 0) (hSalvage 0)
          (hg_nn 0) hFeas0
      · have hStep := mcoStep_eq_opt_of_nextSoC_mem_Icc (piPlus := piPlus j.succ)
          (piMinus := piMinus j.succ)
          (mcoStateTrajectory_mem_Icc LInv dBar 4 ⟨le_rfl, by norm_num⟩ (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) g j.succ.castSucc)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) dBar (hAntiInv j.succ) (hSalvage j.succ) (hg_nn j.succ) (hTail j)
        dsimp [dMCO, eMCO]; rw [mcoDeviceSchedule_def, mcoStorageSchedule_def, hStep.1, hStep.2.1]
        exact thm_OptSD_maximizes_stageCooptObjective hdBar (hDeriv j.succ)
          (fun k ↦ (hStrictAnti j.succ k).antitone) (hRightInv j.succ) (hCont j.succ)
          (by norm_num) (by norm_num) (by norm_num [piMinus]) (by norm_num) (by norm_num [piPlus])
          (hg_nn j.succ) (hd j.succ) (he j.succ)
    rw [samplePathReward_eq_sum_stageCooptObjective, samplePathReward_eq_sum_stageCooptObjective]
      at hMax
    have hStage_eq := (Finset.sum_eq_sum_iff_of_le hTerm_le).mp
      (le_antisymm (Finset.sum_le_sum hTerm_le) hMax)
    have hPair0 : d 0 = dMCO 0 ∧ e 0 = eMCO 0 := by
      have h0 := hStage_eq 0 (Finset.mem_univ 0)
      dsimp [dMCO, eMCO] at h0 ⊢
      rw [mcoDeviceSchedule_def, mcoStorageSchedule_def, show (0 : Fin 4).castSucc = 0 from rfl,
        mcoStateTrajectory_zero] at h0 ⊢
      exact mcoStep_unique_maximizer ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdBar (hDeriv 0)
        (hStrictAnti 0) (hRightInv 0) (hCont 0) (by norm_num [piMinus]) (by norm_num [piPlus])
        (hg_nn 0) hFeas0 (le_of_eq h0.symm)
    have hPairSucc (j : Fin 3) : d j.succ = dMCO j.succ ∧ e j.succ = eMCO j.succ := by
      have hj := hStage_eq j.succ (Finset.mem_univ j.succ)
      have hStep := mcoStep_eq_opt_of_nextSoC_mem_Icc (piPlus := piPlus j.succ)
        (piMinus := piMinus j.succ)
        (mcoStateTrajectory_mem_Icc LInv dBar 4 ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) g j.succ.castSucc)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) dBar (hAntiInv j.succ) (hSalvage j.succ) (hg_nn j.succ) (hTail j)
      dsimp [dMCO, eMCO] at hj ⊢
      rw [mcoDeviceSchedule_def, mcoStorageSchedule_def, hStep.1, hStep.2.1] at hj ⊢
      exact thm_OptSD_unique_maximizer hdBar (hDeriv j.succ) (hStrictAnti j.succ)
        (hRightInv j.succ) (hCont j.succ) (by norm_num) (by norm_num) (by norm_num [piMinus])
        (by norm_num) (by norm_num [piPlus]) (hg_nn j.succ) (hd j.succ) (he j.succ)
        (le_of_eq hj.symm)
    exact ⟨funext fun t ↦ Fin.cases hPair0.1 (fun j ↦ (hPairSucc j).1) t,
      funext fun t ↦ Fin.cases hPair0.2 (fun j ↦ (hPairSucc j).2) t⟩

end Papers.arxiv_2208_09781

end
