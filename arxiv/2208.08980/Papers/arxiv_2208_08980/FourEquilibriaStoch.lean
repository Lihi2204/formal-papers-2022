module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.AlphaEstimation
public import Papers.arxiv_2208_08980.NoiseBorelCantelli

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stochastic Stabilization Below $\underline{\alpha}$ for Four-Equilibria Maps

This module formalizes noisy prediction-based control stabilization below the deterministic
threshold $\underline{\alpha}$ from Section 2.4 (`\label{subsec:stoch}`) and Appendix 6.1 of
Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy
prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean axioms:

1. Admissible baseline control and noise amplitude predicate `IsAdmissibleFourEqNoiseControl`
   (`\eqref{def:alphaell1}`), basic interval bounds, and its existence characterization
   $\underline{\alpha}_0 < \underline{\alpha}$.
2. Deterministic finite-time absorption into $[g_m^2, g_m]$ and uniform $J$-step high-control
   burst entry into $[d_1(\alpha - \ell), c_1(\alpha - \ell)]$, covering both $\delta > 0$ and
   $\delta = 0$.
3. Almost-sure and probability-one global convergence to an equilibrium of $g$ under bounded i.i.d.
   noise (`\label{thm:stoch2sides}`), together with an intended-domain joint non-vacuity witness
   `stochWitnessMap` paired with `clampedRademacherSeq`.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:alphaell1}` (lines 490--497): `IsAdmissibleFourEqNoiseControl`,
    `IsFourEquilibriaMap.exists_isAdmissibleFourEqNoiseControl_iff`.
  * `\label{thm:stoch2sides}` (lines 509--514, 1134--1164):
    `IsFourEquilibriaMap.tendsto_K₁_or_K₃_or_hit_K₂_ae_of_stochPBC`,
    `IsFourEquilibriaMap.tendsto_K₁_or_K₂_or_K₃_ae_of_stochPBC`,
    `IsFourEquilibriaMap.tendsto_isFixedPt_ae_of_stochPBC`,
    `IsFourEquilibriaMap.prob_tendsto_isFixedPt_eq_one_of_stochPBC`,
    `IsFourEquilibriaMap.prob_tendsto_isFixedPt_eq_one_of_stochPBC_top`,
    `IsFourEquilibriaMap.tendsto_K₁_or_K₃_ae_of_stochPBC`.

## Formalization notes

* Under Assumption `\ref{as:4eq1}` with finite $K_4$, initial states are taken in `upperIoo K₀ K₄`
  (which specializes verbatim to $(K_0, \infty)$ when $K_4 = \top$); see Erratum 1.
-/

public section

namespace Papers.arxiv_2208_08980

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### 1. Admissible Baseline Control and Noise Amplitude `\eqref{def:alphaell1}` -/

/-- Admissible baseline control and noise amplitude $(\alpha, \ell)$ for stochastic four-equilibria
stabilization: $\alpha \in ((\underline{\alpha}_0 + \underline{\alpha}) / 2, \underline{\alpha})$
and $\ell \in (\underline{\alpha} - \alpha, \min\{1 - \alpha, \alpha - \underline{\alpha}_0\})$. -/
def IsAdmissibleFourEqNoiseControl (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ α ℓ : ℝ) : Prop :=
  α ∈ Set.Ioo ((alphaZero g K₁ K₂ K₃ L δ + underAlpha g K₀ K₁ K₂ K₃ L δ) / 2)
      (underAlpha g K₀ K₁ K₂ K₃ L δ) ∧
    ℓ ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ - α)
      (min (1 - α) (α - alphaZero g K₁ K₂ K₃ L δ))

/-- Definitional unfolding of `IsAdmissibleFourEqNoiseControl`. -/
lemma isAdmissibleFourEqNoiseControl_def (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ α ℓ : ℝ) :
    IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ =
      (α ∈ Set.Ioo ((alphaZero g K₁ K₂ K₃ L δ + underAlpha g K₀ K₁ K₂ K₃ L δ) / 2)
          (underAlpha g K₀ K₁ K₂ K₃ L δ) ∧
        ℓ ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ - α)
          (min (1 - α) (α - alphaZero g K₁ K₂ K₃ L δ))) := by rfl

@[simp, grind =]
lemma isAdmissibleFourEqNoiseControl_iff {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ L δ α ℓ : ℝ} :
    IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ ↔
      α ∈ Set.Ioo ((alphaZero g K₁ K₂ K₃ L δ + underAlpha g K₀ K₁ K₂ K₃ L δ) / 2)
          (underAlpha g K₀ K₁ K₂ K₃ L δ) ∧
        ℓ ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ - α)
          (min (1 - α) (α - alphaZero g K₁ K₂ K₃ L δ)) := by rfl

namespace IsAdmissibleFourEqNoiseControl

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ α ℓ : ℝ}

/-- Baseline control interval membership from `IsAdmissibleFourEqNoiseControl`. -/
lemma alpha_mem_Ioo (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) :
    α ∈ Set.Ioo ((alphaZero g K₁ K₂ K₃ L δ + underAlpha g K₀ K₁ K₂ K₃ L δ) / 2)
      (underAlpha g K₀ K₁ K₂ K₃ L δ) :=
  (isAdmissibleFourEqNoiseControl_iff.mp hc).1

/-- Noise amplitude interval membership from `IsAdmissibleFourEqNoiseControl`. -/
lemma ell_mem_Ioo (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) :
    ℓ ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ - α)
      (min (1 - α) (α - alphaZero g K₁ K₂ K₃ L δ)) :=
  (isAdmissibleFourEqNoiseControl_iff.mp hc).2

/-- Baseline control lies strictly below `underAlpha`: $\alpha < \underline{\alpha}$. -/
lemma lt_underAlpha (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) :
    α < underAlpha g K₀ K₁ K₂ K₃ L δ :=
  hc.alpha_mem_Ioo.2

/-- Strict positivity $0 < \ell$ of the noise amplitude. -/
lemma pos_ell (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) : 0 < ℓ := by
  linarith [hc.alpha_mem_Ioo.2, hc.ell_mem_Ioo.1]

/-- Strict threshold gap $\underline{\alpha}_0 < \underline{\alpha}$ implied by admissibility. -/
lemma alphaZero_lt_underAlpha (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) :
    alphaZero g K₁ K₂ K₃ L δ < underAlpha g K₀ K₁ K₂ K₃ L δ := by
  linarith [hc.alpha_mem_Ioo.1, hc.alpha_mem_Ioo.2]

/-- Lower endpoint membership $\alpha - \ell \in (\underline{\alpha}_0, \underline{\alpha})$. -/
theorem sub_mem_Ioo_underAlpha (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) :
    α - ℓ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) (underAlpha g K₀ K₁ K₂ K₃ L δ) :=
  ⟨by linarith [lt_of_lt_of_le hc.ell_mem_Ioo.2 (min_le_right _ _)],
    by linarith [hc.lt_underAlpha, hc.pos_ell]⟩

/-- Lower endpoint membership $\alpha - \ell \in (\underline{\alpha}_0, 1)$. -/
theorem sub_mem_Ioo (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    α - ℓ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
  ⟨hc.sub_mem_Ioo_underAlpha.1, lt_trans hc.sub_mem_Ioo_underAlpha.2 h.underAlpha_lt_one⟩

/-- Upper endpoint membership $\alpha + \ell \in (\underline{\alpha}, 1)$. -/
theorem add_mem_Ioo (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) :
    α + ℓ ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1 :=
  ⟨by linarith [hc.ell_mem_Ioo.1], by linarith [lt_of_lt_of_le hc.ell_mem_Ioo.2 (min_le_left _ _)]⟩

/-- Samplewise control bounds $\alpha + \ell \xi_n(\omega) \in [\alpha - \ell, \alpha + \ell]$. -/
theorem control_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) (hξ : IsBoundedIIDNoise P ξ)
    (n : ℕ) (ω : Ω) :
    α + ℓ * ξ n ω ∈ Set.Icc (α - ℓ) (α + ℓ) :=
  ⟨hξ.sub_le_add_mul α hc.pos_ell.le n ω, hξ.add_mul_le_add α hc.pos_ell.le n ω⟩

end IsAdmissibleFourEqNoiseControl

/-- Necessary and sufficient condition for the existence of admissible stochastic control
parameters $(\alpha, \ell)$: $\underline{\alpha}_0 < \underline{\alpha}$. -/
theorem IsFourEquilibriaMap.exists_isAdmissibleFourEqNoiseControl_iff
    {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    (∃ α ℓ : ℝ, IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ) ↔
      alphaZero g K₁ K₂ K₃ L δ < underAlpha g K₀ K₁ K₂ K₃ L δ := by
  refine ⟨fun ⟨_, _, hc⟩ ↦ hc.alphaZero_lt_underAlpha, fun hlt ↦ ?_⟩
  let α₀ := alphaZero g K₁ K₂ K₃ L δ
  let αu := underAlpha g K₀ K₁ K₂ K₃ L δ
  have hαu_lt : αu < 1 := h.underAlpha_lt_one
  let α := (α₀ + 3 * αu) / 4
  have hmin : αu - α < min (1 - α) (α - α₀) :=
    lt_min (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  refine ⟨α, (αu - α + min (1 - α) (α - α₀)) / 2, isAdmissibleFourEqNoiseControl_iff.mpr ?_⟩
  exact ⟨⟨by dsimp [α, α₀, αu]; linarith, by dsimp [α, α₀, αu]; linarith⟩,
    ⟨by dsimp [αu]; linarith, by dsimp [α₀]; linarith⟩⟩

/-! ### 2. Absorption into $[g_m^2, g_m]$ and Uniform High-Control Burst Entry -/

private lemma exists_first_exit_Icc_of_step_ge {a b Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ N : ℕ, ∀ y : ℕ → ℝ, (∀ i < N, y i ∈ Set.Icc a b → y i + Δ ≤ y (i + 1)) →
      ∃ i₀ ≤ N, y i₀ ∉ Set.Icc a b ∧ ∀ j < i₀, y j ∈ Set.Icc a b := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / Δ)
  have hN_mul : b - a < (N : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hN
  refine ⟨N, fun y hstep ↦ ?_⟩
  have hex : ∃ i : ℕ, i ≤ N ∧ y i ∉ Set.Icc a b := by
    by_contra hall; push Not at hall
    have hlow : ∀ k : ℕ, k ≤ N → y 0 + (k : ℝ) * Δ ≤ y k := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hk
        have h1 := ih hk_lt.le
        have h2 := hstep k hk_lt (hall k hk_lt.le)
        push_cast; linarith
    linarith [(hall 0 (Nat.zero_le N)).1, (hall N le_rfl).2, hlow N le_rfl]
  obtain ⟨i₁, hi₁_le, hi₁_not⟩ := hex
  have hex' : ∃ i : ℕ, y i ∉ Set.Icc a b := ⟨i₁, hi₁_not⟩
  exact ⟨Nat.find hex', le_trans (Nat.find_min' hex' hi₁_not) hi₁_le, Nat.find_spec hex',
    fun j hj ↦ not_not.mp (Nat.find_min hex' hj)⟩

namespace IsFourEquilibriaMap

section UniformBurst

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Every deterministic PBC trajectory starting in `upperIoo K₀ K₄` under controls in
$[\beta_{\mathrm{low}}, \beta_{\mathrm{high}}]$ with $\beta_{\mathrm{low}} \in
(\underline{\alpha}_0, \underline{\alpha})$ enters $[g_m^2, g_m]$ in finite time and remains
there thereafter. -/
theorem exists_mem_Icc_gMaxMin_gMax_of_mem_upperIoo
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {βLow βHigh : ℝ} {αSeq x : ℕ → ℝ}
    (hβLow : βLow ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) (underAlpha g K₀ K₁ K₂ K₃ L δ))
    (hβHigh : βHigh ∈ Set.Ico βLow 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc βLow βHigh) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ upperIoo K₀ K₄) :
    ∃ M : ℕ, ∀ n ≥ M, x n ∈ Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ) := by
  obtain ⟨hov, hd1_lt, hc1_gt, hgm2_d1, hc1_gm⟩ := h.hasTwoSidedOvershoot_of_lt_underAlpha hβLow
  have hβLow_Ioo : βLow ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨hβLow.1, lt_of_le_of_lt hβHigh.1 hβHigh.2⟩
  have hβ_pos : 0 < βLow := lt_trans h.alphaZero_pos hβLow.1
  have hgm_gt : K₃ + δ < gMax g K₀ K₁ δ := lt_trans hc1_gt hc1_gm
  have hgm2_lt : gMaxMin g K₀ K₁ K₃ δ < K₁ - δ := lt_trans hgm2_d1 hd1_lt
  have hx_up : ∀ n : ℕ, x n ∈ upperIoo K₀ K₄ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx.step_eq_pbcMap n]
      exact h.mapsTo_pbcMap_upperIoo
        ⟨lt_of_lt_of_le hβ_pos (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hβHigh.2⟩ ih
  have hex : ∃ M : ℕ, x M ∈ Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ) := by
    by_contra hnever; push Not at hnever
    by_cases hall_gt : ∀ n : ℕ, gMax g K₀ K₁ δ < x n
    · have htend := h.tendsto_K₃_of_forall_mem_right (N := 0) hβLow_Ioo hβHigh hαSeq hx fun n ↦ by
        simpa using mem_upperIoo.mpr ⟨lt_trans hgm_gt (hall_gt n), (mem_upperIoo.mp (hx_up n)).2⟩
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp htend _
        (Iio_mem_nhds (by linarith [hgm_gt, h.delta_nonneg] : K₃ < gMax g K₀ K₁ δ))
      exact not_lt_of_ge (Set.mem_Iio.mp (hN N le_rfl)).le (hall_gt N)
    · push Not at hall_gt; obtain ⟨N₀, hN₀⟩ := hall_gt
      have hstay_lt : ∀ m : ℕ, x (m + N₀) < gMaxMin g K₀ K₁ K₃ δ := fun m ↦ by
        induction m with
        | zero => simpa using not_le.mp fun hge ↦ hnever N₀ ⟨hge, hN₀⟩
        | succ m ihm =>
          have hup := mem_upperIoo.mp (hx_up (m + N₀))
          have hle_gm : x (m + 1 + N₀) ≤ gMax g K₀ K₁ δ := by
            rw [Nat.add_right_comm m 1 N₀, hx.step_eq_pbcMap (m + N₀)]
            exact h.pbcMap_le_gMax ⟨(lt_of_lt_of_le hβ_pos (hαSeq (m + N₀)).1).le,
              (lt_of_le_of_lt (hαSeq (m + N₀)).2 hβHigh.2).le⟩
              ⟨hup.1.le, (lt_trans ihm hgm2_lt).le⟩
          exact not_le.mp fun hge ↦ hnever (m + 1 + N₀) ⟨hge, hle_gm⟩
      have htend := h.tendsto_K₁_of_forall_mem_left (N := N₀) hβLow_Ioo hβHigh hαSeq hx fun m ↦
        ⟨(mem_upperIoo.mp (hx_up (m + N₀))).1, lt_trans (hstay_lt m) hgm2_lt⟩
      obtain ⟨M₁, hM₁⟩ := Filter.tendsto_atTop'.mp htend _
        ((isOpen_lt' (gMaxMin g K₀ K₁ K₃ δ)).mem_nhds
          (by linarith [hgm2_lt, h.delta_nonneg] : gMaxMin g K₀ K₁ K₃ δ < K₁))
      exact not_lt_of_ge (hstay_lt M₁).le (hM₁ (M₁ + N₀) (Nat.le_add_right M₁ N₀))
  obtain ⟨M, hM⟩ := hex
  have hinv : ∀ k : ℕ, x (M + k) ∈ Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ) := fun k ↦ by
    induction k with
    | zero => simpa using hM
    | succ k ih =>
      rw [← Nat.add_assoc, hx.step_eq_pbcMap (M + k)]
      exact h.mapsTo_pbcMap_Icc_gMaxMin_gMax hov
        ⟨lt_of_lt_of_le hβLow.1 (hαSeq (M + k)).1, lt_of_le_of_lt (hαSeq (M + k)).2 hβHigh.2⟩ ih
  exact ⟨M, fun n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hinv k⟩

/-- Uniform deterministic burst length $J$: for any $\beta_{\mathrm{low}} \in
(\underline{\alpha}_0, \underline{\alpha})$ and $\underline{\alpha} < \alpha_* \le \alpha^* < 1$,
there exists $J \in \mathbb{N}$ such that every PBC trajectory starting in $[g_m^2, g_m]$ under
controls in $[\alpha_*, \alpha^*]$ enters $[d_1(\beta_{\mathrm{low}}), c_1(\beta_{\mathrm{low}})]$
within at most $J$ steps. -/
theorem exists_burst_len_mem_Icc_dSeq_cSeq_one
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {βLow αStar αTop : ℝ}
    (hβLow : βLow ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) (underAlpha g K₀ K₁ K₂ K₃ L δ))
    (hαStar : αStar ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1)
    (hαTop : αTop ∈ Set.Ico αStar 1) :
    ∃ J : ℕ, ∀ {γSeq y : ℕ → ℝ}, (∀ n : ℕ, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y →
      y 0 ∈ Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ) →
      ∃ j ≤ J, y j ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ βLow 1) (cSeq g K₀ K₁ K₃ δ βLow 1) := by
  obtain ⟨hov, hdt_lt, hct_gt, hgm2_dt, hct_gm⟩ := h.hasTwoSidedOvershoot_of_lt_underAlpha hβLow
  set gm2 := gMaxMin g K₀ K₁ K₃ δ; set gm := gMax g K₀ K₁ δ
  set dt := dSeq g K₀ K₁ K₃ δ βLow 1; set ct := cSeq g K₀ K₁ K₃ δ βLow 1
  have hα₀ : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_trans (lt_trans hβLow.1 hβLow.2) hαStar.1, hαStar.2⟩
  have h1αTop : 0 < 1 - αTop := sub_pos.mpr hαTop.2
  have hK₀_gm2 : K₀ < gm2 := h.K₀_lt_gMaxMin (lt_trans hct_gt hct_gm).le
  let f₁ : ℝ → ℝ := fun x ↦ (1 - αTop) * (g x - x)
  have hf₁ : Continuous f₁ := continuous_const.mul (h.continuous.sub continuous_id)
  obtain ⟨x₁, hx₁, hx₁_eq⟩ :=
    (isCompact_Icc.image hf₁).sInf_mem ((Set.nonempty_Icc.mpr hgm2_dt.le).image f₁)
  set Δ₁ := sInf (f₁ '' Set.Icc gm2 dt)
  have hΔ₁_pos : 0 < Δ₁ := by
    rw [← hx₁_eq]
    exact mul_pos h1αTop (h.sub_pos_Ioo_K₀_K₁ ⟨lt_of_lt_of_le hK₀_gm2 hx₁.1,
      by linarith [hx₁.2, hdt_lt, h.delta_nonneg]⟩)
  have hΔ₁_le : ∀ x ∈ Set.Icc gm2 dt, ∀ γ ∈ Set.Icc αStar αTop, Δ₁ ≤ pbcMap g γ x - x := by
    intro x hx γ hγ
    have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨lt_of_lt_of_le hK₀_gm2 hx.1,
      by linarith [hx.2, hdt_lt, h.delta_nonneg]⟩
    have hf₁_le : Δ₁ ≤ f₁ x :=
      csInf_le (isCompact_Icc.image hf₁).bddBelow (Set.mem_image_of_mem f₁ hx)
    linarith [pbcMap_sub_self g γ x, mul_le_mul_of_nonneg_right (by linarith [hγ.2] :
      1 - αTop ≤ 1 - γ) hdisp.le]
  let f₂ : ℝ → ℝ := fun x ↦ (1 - αTop) * (x - g x)
  have hf₂ : Continuous f₂ := continuous_const.mul (continuous_id.sub h.continuous)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ :=
    (isCompact_Icc.image hf₂).sInf_mem ((Set.nonempty_Icc.mpr hct_gm.le).image f₂)
  set Δ₂ := sInf (f₂ '' Set.Icc ct gm)
  have hup_Icc : ∀ x ∈ Set.Icc ct gm, x ∈ upperIoo K₃ K₄ := fun x hx ↦
    mem_upperIoo.mpr ⟨by linarith [hx.1, hct_gt, h.delta_nonneg],
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) h.gMax_coe_lt_K₄⟩
  have hΔ₂_pos : 0 < Δ₂ := by
    rw [← hx₂_eq]
    exact mul_pos h1αTop (by linarith [h.sub_neg_upperIoo_K₃_K₄ (hup_Icc x₂ hx₂)])
  have hΔ₂_le : ∀ x ∈ Set.Icc ct gm, ∀ γ ∈ Set.Icc αStar αTop, Δ₂ ≤ x - pbcMap g γ x := by
    intro x hx γ hγ
    have hdisp : 0 < x - g x := by linarith [h.sub_neg_upperIoo_K₃_K₄ (hup_Icc x hx)]
    have hf₂_le : Δ₂ ≤ f₂ x :=
      csInf_le (isCompact_Icc.image hf₂).bddBelow (Set.mem_image_of_mem f₂ hx)
    linarith [pbcMap_sub_self g γ x, mul_le_mul_of_nonneg_right (by linarith [hγ.2] :
      1 - αTop ≤ 1 - γ) hdisp.le]
  obtain ⟨N₁, hN₁_exit⟩ := exists_first_exit_Icc_of_step_ge (a := gm2) (b := dt) hΔ₁_pos
  obtain ⟨N₂, hN₂_exit⟩ := exists_first_exit_Icc_of_step_ge (a := -gm) (b := -ct) hΔ₂_pos
  have hinv_gm : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y → y 0 ∈ Set.Icc gm2 gm → ∀ n, y n ∈ Set.Icc gm2 gm := by
    intro γSeq y hγ hy hy0 n
    induction n with
    | zero => exact hy0
    | succ n ih =>
      rw [hy.step_eq_pbcMap n]
      exact h.mapsTo_pbcMap_Icc_gMaxMin_gMax hov
        ⟨lt_of_lt_of_le hα₀.1 (hγ n).1, lt_of_le_of_lt (hγ n).2 hαTop.2⟩ ih
  have hexit_L : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y → y 0 ∈ Set.Icc gm2 gm →
      ∃ i₀ ≤ N₁, dt < y i₀ ∧ (∀ j < i₀, y j ∈ Set.Icc gm2 dt) ∧
        (0 < i₀ → y 0 ≤ y (i₀ - 1) ∧ y i₀ ≤ pbcMap g αStar (y (i₀ - 1))) := by
    intro γSeq y hγ hy hy0
    have hgm := hinv_gm hγ hy hy0
    obtain ⟨i₀, hi₀_le, hi₀_not, hj_mem⟩ := hN₁_exit y fun i _ hi ↦ by
      rw [hy.step_eq_pbcMap i]; linarith [hΔ₁_le (y i) hi (γSeq i) (hγ i)]
    have hdt_yi₀ : dt < y i₀ := not_le.mp fun hle ↦ hi₀_not ⟨(hgm i₀).1, hle⟩
    refine ⟨i₀, hi₀_le, hdt_yi₀, hj_mem, fun hi₀_pos ↦ ?_⟩
    have hmono : ∀ j < i₀, y 0 ≤ y j := fun j hj ↦ by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have hj' : j < i₀ := Nat.lt_of_succ_lt hj
        have hstep : y j + Δ₁ ≤ y (j + 1) := by
          rw [hy.step_eq_pbcMap j]; linarith [hΔ₁_le (y j) (hj_mem j hj') (γSeq j) (hγ j)]
        linarith [ih hj', hΔ₁_pos]
    have hprev := hj_mem (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos)
    have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨lt_of_lt_of_le hK₀_gm2 hprev.1,
      by linarith [hprev.2, hdt_lt, h.delta_nonneg]⟩
    have hid : pbcMap g αStar (y (i₀ - 1)) - pbcMap g (γSeq (i₀ - 1)) (y (i₀ - 1)) =
        (γSeq (i₀ - 1) - αStar) * (g (y (i₀ - 1)) - y (i₀ - 1)) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    have hstep := hy.step_eq_pbcMap (i₀ - 1)
    rw [Nat.sub_add_cancel hi₀_pos] at hstep
    exact ⟨hmono (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos),
      by linarith [mul_nonneg (sub_nonneg.mpr (hγ (i₀ - 1)).1) hdisp.le]⟩
  have hexit_R : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y → y 0 ∈ Set.Icc gm2 gm →
      ∃ j₀ ≤ N₂, y j₀ < ct ∧ (∀ j < j₀, y j ∈ Set.Icc ct gm) ∧
        (0 < j₀ → y (j₀ - 1) ≤ y 0 ∧ pbcMap g αStar (y (j₀ - 1)) ≤ y j₀) := by
    intro γSeq y hγ hy hy0
    have hgm := hinv_gm hγ hy hy0
    obtain ⟨j₀, hj₀_le, hj₀_not, hj_mem⟩ := hN₂_exit (fun n ↦ - y n) fun i _ hi ↦ by
      have hi' : y i ∈ Set.Icc ct gm := ⟨by linarith [hi.2], by linarith [hi.1]⟩
      rw [hy.step_eq_pbcMap i]; linarith [hΔ₂_le (y i) hi' (γSeq i) (hγ i)]
    have hj_mem' : ∀ j < j₀, y j ∈ Set.Icc ct gm := fun j hj ↦
      ⟨by linarith [(hj_mem j hj).2], by linarith [(hj_mem j hj).1]⟩
    have hyj₀_ct : y j₀ < ct := not_le.mp fun hge ↦
      hj₀_not ⟨by linarith [(hgm j₀).2], by linarith⟩
    refine ⟨j₀, hj₀_le, hyj₀_ct, hj_mem', fun hj₀_pos ↦ ?_⟩
    have hant : ∀ j < j₀, y j ≤ y 0 := fun j hj ↦ by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have hj' : j < j₀ := Nat.lt_of_succ_lt hj
        have hstep : Δ₂ ≤ y j - y (j + 1) := by
          rw [hy.step_eq_pbcMap j]; linarith [hΔ₂_le (y j) (hj_mem' j hj') (γSeq j) (hγ j)]
        linarith [ih hj', hΔ₂_pos]
    have hprev := hj_mem' (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos)
    have hdisp : 0 < y (j₀ - 1) - g (y (j₀ - 1)) := by
      linarith [h.sub_neg_upperIoo_K₃_K₄ (hup_Icc _ hprev)]
    have hid : pbcMap g (γSeq (j₀ - 1)) (y (j₀ - 1)) - pbcMap g αStar (y (j₀ - 1)) =
        (γSeq (j₀ - 1) - αStar) * (y (j₀ - 1) - g (y (j₀ - 1))) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    have hstep := hy.step_eq_pbcMap (j₀ - 1)
    rw [Nat.sub_add_cancel hj₀_pos] at hstep
    exact ⟨hant (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos),
      by linarith [mul_nonneg (sub_nonneg.mpr (hγ (j₀ - 1)).1) hdisp.le]⟩
  have hstage : ∀ k : ℕ, ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y →
      y 0 ∈ Set.Icc (max gm2 (dSeq g K₀ K₁ K₃ δ αStar k))
        (min gm (cSeq g K₀ K₁ K₃ δ αStar k)) →
      ∃ n ≤ k * (N₁ + N₂), y n ∈ Set.Icc dt ct := by
    intro k; induction k with
    | zero =>
      intro γSeq y _ _ hy0
      rw [dSeq_zero, cSeq_zero] at hy0
      exact ⟨0, Nat.zero_le _, le_trans hdt_lt.le (le_trans (le_max_right _ _) hy0.1),
        le_trans hy0.2 (le_trans (min_le_right _ _) hct_gt.le)⟩
    | succ k ih =>
      have hdk := h.dSeq_mem_Ioc hα₀ k
      have hck := h.add_delta_le_cSeq hα₀ k
      have hhalf : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
          IsPBCSolution g γSeq y →
          y 0 ∈ Set.Icc (max gm2 (dSeq g K₀ K₁ K₃ δ αStar (k + 1)))
            (min gm (cSeq g K₀ K₁ K₃ δ αStar k)) →
          ∃ n ≤ N₁ + k * (N₁ + N₂), y n ∈ Set.Icc dt ct := by
        intro γSeq y hγ hy hy0
        have hy0_gm : y 0 ∈ Set.Icc gm2 gm :=
          ⟨le_trans (le_max_left _ _) hy0.1, le_trans hy0.2 (min_le_left _ _)⟩
        have hgm := hinv_gm hγ hy hy0_gm
        obtain ⟨i₀, hi₀_le, hdt_yi₀, hj_mem, hpos_fn⟩ := hexit_L hγ hy hy0_gm
        have hyi₀_le : y i₀ ≤ min gm (cSeq g K₀ K₁ K₃ δ αStar k) := by
          rcases Nat.eq_zero_or_pos i₀ with rfl | hi₀_pos
          · exact hy0.2
          · obtain ⟨h0_le, hle_pbc⟩ := hpos_fn hi₀_pos
            have hprev_Icc : y (i₀ - 1) ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (K₁ - δ) :=
              ⟨le_trans (le_max_right _ _) (le_trans hy0.1 h0_le),
                le_trans (hj_mem (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos)).2 hdt_lt.le⟩
            exact le_min (hgm i₀).2 (le_trans hle_pbc (by
              simpa using h.pbcMap_le_cSeq_pred hα₀ (Nat.le_add_left 1 k) hprev_Icc))
        rcases le_or_gt (y i₀) ct with hle_ct | hgt_ct
        · exact ⟨i₀, le_trans hi₀_le (Nat.le_add_right _ _), hdt_yi₀.le, hle_ct⟩
        · have hmem_Bk : y i₀ ∈ Set.Icc (max gm2 (dSeq g K₀ K₁ K₃ δ αStar k))
              (min gm (cSeq g K₀ K₁ K₃ δ αStar k)) :=
            ⟨max_le (hgm i₀).1 (by linarith [hdk.2, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hct_gt]),
              hyi₀_le⟩
          obtain ⟨n', hn'_le, hn'_mem⟩ :=
            ih (fun n ↦ hγ (n + i₀)) (hy.shift i₀) (by simpa using hmem_Bk)
          exact ⟨n' + i₀, by omega, hn'_mem⟩
      intro γSeq y hγ hy hy0
      have hy0_gm : y 0 ∈ Set.Icc gm2 gm :=
        ⟨le_trans (le_max_left _ _) hy0.1, le_trans hy0.2 (min_le_left _ _)⟩
      have hgm := hinv_gm hγ hy hy0_gm
      obtain ⟨j₀, hj₀_le, hyj₀_ct, hj_mem, hpos_fn⟩ := hexit_R hγ hy hy0_gm
      have hyj₀_ge : max gm2 (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) ≤ y j₀ := by
        rcases Nat.eq_zero_or_pos j₀ with rfl | hj₀_pos
        · exact hy0.1
        · obtain ⟨hle_0, hpbc_le⟩ := hpos_fn hj₀_pos
          have hprev_Icc : y (j₀ - 1) ∈ Set.Icc (K₃ + δ) (cSeq g K₀ K₁ K₃ δ αStar (k + 1)) :=
            ⟨le_trans hct_gt.le (hj_mem (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos)).1,
              le_trans hle_0 (le_trans hy0.2 (min_le_right _ _))⟩
          exact max_le (hgm j₀).1 (le_trans (h.dSeq_le_pbcMap hα₀ (k + 1) hprev_Icc) hpbc_le)
      rcases le_or_gt dt (y j₀) with hge_dt | hlt_dt
      · exact ⟨j₀, by rw [Nat.succ_mul]; omega, hge_dt, hyj₀_ct.le⟩
      · have hmem_half : y j₀ ∈ Set.Icc (max gm2 (dSeq g K₀ K₁ K₃ δ αStar (k + 1)))
            (min gm (cSeq g K₀ K₁ K₃ δ αStar k)) :=
          ⟨hyj₀_ge, le_min (hgm j₀).2
            (by linarith [hdt_lt, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hck])⟩
        obtain ⟨n', hn'_le, hn'_mem⟩ :=
          hhalf (fun n ↦ hγ (n + j₀)) (hy.shift j₀) (by simpa using hmem_half)
        exact ⟨n' + j₀, by rw [Nat.succ_mul]; omega, hn'_mem⟩
  obtain ⟨m, hstop⟩ :=
    h.exists_cSeq_ge_or_dSeq_le_of_kZero_lt_top hα₀ (h.kZero_lt_top_of_gt_underAlpha hαStar)
  refine ⟨(m + 1) * (N₁ + N₂), fun {γSeq y} hγ hy hy0 ↦ ?_⟩
  have hgm := hinv_gm hγ hy hy0
  have hdm := h.dSeq_mem_Ioc hα₀ m
  have hcm := h.add_delta_le_cSeq hα₀ m
  rcases hstop with hleft_stop | ⟨_, hright_stop⟩
  · obtain ⟨j₀, hj₀_le, hyj₀_ct, _, _⟩ := hexit_R hγ hy hy0
    rcases le_or_gt dt (y j₀) with hge_dt | hlt_dt
    · exact ⟨j₀, by rw [Nat.succ_mul]; omega, hge_dt, hyj₀_ct.le⟩
    · obtain ⟨i₀, hi₀_le, hdt_zi₀, hj_mem, hpos_fn⟩ :=
        hexit_L (fun n ↦ hγ (n + j₀)) (hy.shift j₀) (by simpa using hgm j₀)
      have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hdt_zi₀; exact not_lt_of_ge hlt_dt.le (by simpa using hdt_zi₀)
      obtain ⟨_, hle_pbc⟩ := hpos_fn hi₀_pos
      have hprev := hj_mem (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos)
      have hle_cm : y (i₀ + j₀) ≤ cSeq g K₀ K₁ K₃ δ αStar m :=
        le_trans (by simpa using hle_pbc)
          (hleft_stop _ ⟨le_trans hK₀_gm2.le hprev.1, le_trans hprev.2 hdt_lt.le⟩)
      rcases le_or_gt (y (i₀ + j₀)) ct with hle_ct | hgt_ct
      · exact ⟨i₀ + j₀, by rw [Nat.succ_mul]; omega, by simpa using hdt_zi₀.le, hle_ct⟩
      · have hmem_Bm : y (i₀ + j₀) ∈ Set.Icc (max gm2 (dSeq g K₀ K₁ K₃ δ αStar m))
            (min gm (cSeq g K₀ K₁ K₃ δ αStar m)) :=
          ⟨max_le (hgm (i₀ + j₀)).1
            (by linarith [hdm.2, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hct_gt]),
            le_min (hgm (i₀ + j₀)).2 hle_cm⟩
        obtain ⟨n', hn'_le, hn'_mem⟩ := hstage m (fun n ↦ hγ (n + (i₀ + j₀)))
          (hy.shift (i₀ + j₀)) (by simpa using hmem_Bm)
        exact ⟨n' + (i₀ + j₀), by rw [Nat.succ_mul]; omega, hn'_mem⟩
  · obtain ⟨i₀, hi₀_le, hdt_yi₀, _, _⟩ := hexit_L hγ hy hy0
    rcases le_or_gt (y i₀) ct with hle_ct | hgt_ct
    · exact ⟨i₀, by rw [Nat.succ_mul]; omega, hdt_yi₀.le, hle_ct⟩
    · obtain ⟨j₀, hj₀_le, hzj₀_ct, hj_mem, hpos_fn⟩ :=
        hexit_R (fun n ↦ hγ (n + i₀)) (hy.shift i₀) (by simpa using hgm i₀)
      have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hzj₀_ct; exact not_lt_of_ge hgt_ct.le (by simpa using hzj₀_ct)
      obtain ⟨_, hpbc_le⟩ := hpos_fn hj₀_pos
      have hprev := hj_mem (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos)
      have hge_dm : dSeq g K₀ K₁ K₃ δ αStar m ≤ y (j₀ + i₀) :=
        le_trans (hright_stop _ ⟨le_trans hct_gt.le hprev.1, hprev.2⟩) (by simpa using hpbc_le)
      rcases le_or_gt dt (y (j₀ + i₀)) with hge_dt | hlt_dt
      · exact ⟨j₀ + i₀, by rw [Nat.succ_mul]; omega, hge_dt, by simpa using hzj₀_ct.le⟩
      · have hmem_Bm : y (j₀ + i₀) ∈ Set.Icc (max gm2 (dSeq g K₀ K₁ K₃ δ αStar m))
            (min gm (cSeq g K₀ K₁ K₃ δ αStar m)) :=
          ⟨max_le (hgm (j₀ + i₀)).1 hge_dm,
            le_min (hgm (j₀ + i₀)).2
              (by linarith [hdt_lt, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hcm])⟩
        obtain ⟨n', hn'_le, hn'_mem⟩ := hstage m (fun n ↦ hγ (n + (j₀ + i₀)))
          (hy.shift (j₀ + i₀)) (by simpa using hmem_Bm)
        exact ⟨n' + (j₀ + i₀), by rw [Nat.succ_mul]; omega, hn'_mem⟩

end UniformBurst

/-! ### 3. Stochastic Stabilization Below $\underline{\alpha}$ (`\label{thm:stoch2sides}`) -/

section StochasticStabilization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ x : ℕ → Ω → ℝ}
variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ α ℓ : ℝ}

private lemma sample_tendsto_of_burst
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) :
    ∃ (J : ℕ) (ε : ℝ) (M : Ω → ℕ), 0 < ε ∧
      ∀ ω : Ω, x 0 ω ∈ upperIoo K₀ K₄ →
        (∃ n ≥ M ω, ∀ i ≤ J, 1 - ε ≤ ξ (n + i) ω) →
        Tendsto (fun k ↦ x k ω) atTop (nhds K₁) ∨
          Tendsto (fun k ↦ x k ω) atTop (nhds K₃) ∨
          (∃ K : ℕ, x K ω = K₂ ∧ Tendsto (fun k ↦ x k ω) atTop (nhds K₂)) := by
  classical
  have hβLow := hc.sub_mem_Ioo_underAlpha
  have hβLow_Ioo := hc.sub_mem_Ioo h
  have hαTop_Ioo := hc.add_mem_Ioo
  have hℓ_pos := hc.pos_ell
  let ε : ℝ := (α + ℓ - underAlpha g K₀ K₁ K₂ K₃ L δ) / (2 * ℓ)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hαTop_Ioo.1) (by linarith)
  let αStar : ℝ := α + (1 - ε) * ℓ
  have hαStar_eq : αStar = (underAlpha g K₀ K₁ K₂ K₃ L δ + (α + ℓ)) / 2 := by
    dsimp [αStar, ε]; field_simp [hℓ_pos.ne']; ring
  have hαStar_Ioo : αStar ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1 :=
    ⟨by linarith [hαTop_Ioo.1, hαStar_eq], by linarith [hαTop_Ioo.1, hαTop_Ioo.2, hαStar_eq]⟩
  have hαTop_Ico : α + ℓ ∈ Set.Ico αStar 1 :=
    ⟨by linarith [hαTop_Ioo.1, hαStar_eq], hαTop_Ioo.2⟩
  obtain ⟨J, hJ⟩ := h.exists_burst_len_mem_Icc_dSeq_cSeq_one hβLow hαStar_Ioo hαTop_Ico
  have hβHigh_Ico : α + ℓ ∈ Set.Ico (α - ℓ) 1 := ⟨by linarith, hαTop_Ioo.2⟩
  let M : Ω → ℕ := fun ω ↦
    if hω : x 0 ω ∈ upperIoo K₀ K₄ then
      Classical.choose (h.exists_mem_Icc_gMaxMin_gMax_of_mem_upperIoo hβLow hβHigh_Ico
        (fun k ↦ hc.control_mem_Icc hξ k ω) (hx.isPBCSolution_sample ω) hω)
    else 0
  refine ⟨J, ε, M, hε_pos, fun ω hω ⟨n, hnM, hburst⟩ ↦ ?_⟩
  have hM_spec : ∀ k ≥ M ω, x k ω ∈ Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ) := by
    have hM_eq : M ω = Classical.choose (h.exists_mem_Icc_gMaxMin_gMax_of_mem_upperIoo hβLow
        hβHigh_Ico (fun k ↦ hc.control_mem_Icc hξ k ω) (hx.isPBCSolution_sample ω) hω) := by
      simp only [M, hω, ↓reduceDIte]
    rw [hM_eq]
    exact Classical.choose_spec (h.exists_mem_Icc_gMaxMin_gMax_of_mem_upperIoo hβLow hβHigh_Ico
      (fun k ↦ hc.control_mem_Icc hξ k ω) (hx.isPBCSolution_sample ω) hω)
  let γClamped : ℕ → ℝ := fun i ↦ if i ≤ J then α + ℓ * ξ (n + i) ω else αStar
  let z : ℕ → ℝ := pbcTraj g γClamped (x n ω)
  have hγ_Icc : ∀ i : ℕ, γClamped i ∈ Set.Icc αStar (α + ℓ) := fun i ↦ by
    dsimp [γClamped]; split_ifs with hi
    · exact ⟨by dsimp [αStar]; nlinarith [hburst i hi, hℓ_pos],
        (hc.control_mem_Icc hξ (n + i) ω).2⟩
    · exact ⟨le_rfl, hαTop_Ico.1⟩
  have hz_eq : ∀ i ≤ J, z i = x (i + n) ω := fun i hi ↦ by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hi' : i < J := Nat.lt_of_succ_le hi
      have h1 : z (i + 1) = pbcMap g (γClamped i) (z i) :=
        (isPBCSolution_pbcTraj g γClamped (x n ω)).step_eq_pbcMap i
      have hγi : γClamped i = α + ℓ * ξ (n + i) ω := by
        dsimp [γClamped]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hi'.le hnot
      rw [h1, hγi, ih hi'.le, Nat.add_right_comm i 1 n, hx.step_eq_pbcMap (i + n) ω,
        Nat.add_comm n i]
  obtain ⟨j, hjJ, hj_mem⟩ := hJ hγ_Icc (isPBCSolution_pbcTraj g γClamped (x n ω))
    (by simpa [z] using hM_spec n hnM)
  change z j ∈ _ at hj_mem; rw [hz_eq j hjJ] at hj_mem
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Icc_dSeq_cSeq hβLow_Ioo hβHigh_Ico 1
      (fun k ↦ hc.control_mem_Icc hξ (k + (j + n)) ω)
      ((hx.isPBCSolution_sample ω).shift (j + n)) (by simpa using hj_mem)
    with h₁ | h₃ | ⟨K, hK, h₂⟩
  · exact Or.inl ((Filter.tendsto_add_atTop_iff_nat (j + n)).mp h₁)
  · exact Or.inr (Or.inl ((Filter.tendsto_add_atTop_iff_nat (j + n)).mp h₃))
  · exact Or.inr (Or.inr ⟨K + (j + n), hK, (Filter.tendsto_add_atTop_iff_nat (j + n)).mp h₂⟩)

/-- Almost-sure three-equilibrium classification for stochastically perturbed PBC with almost-sure
initial states in `upperIoo K₀ K₄`. -/
theorem tendsto_K₁_or_K₃_or_hit_K₂_ae_of_stochPBC
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) (hx0 : ∀ᵐ ω ∂P, x 0 ω ∈ upperIoo K₀ K₄) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (nhds K₁) ∨
      Tendsto (fun k ↦ x k ω) atTop (nhds K₃) ∨
      (∃ K : ℕ, x K ω = K₂ ∧ Tendsto (fun k ↦ x k ω) atTop (nhds K₂)) := by
  obtain ⟨J, ε, M, hε_pos, hpath⟩ := h.sample_tendsto_of_burst hξ hc hx
  filter_upwards [hx0, hξ.ae_forall_exists_consecutive_ge J hε_pos] with ω hω0 hω_burst
  exact hpath ω hω0 (hω_burst (M ω))

/-- Almost-sure convergence to $K_1$, $K_2$, or $K_3$ from any deterministic initial state
$x_0 \in (K_0, K_4)$ under admissible noisy prediction-based control. -/
theorem tendsto_K₁_or_K₂_or_K₃_ae_of_stochPBC
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ upperIoo K₀ K₄) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (nhds K₁) ∨
      Tendsto (fun k ↦ x k ω) atTop (nhds K₂) ∨
      Tendsto (fun k ↦ x k ω) atTop (nhds K₃) := by
  filter_upwards [h.tendsto_K₁_or_K₃_or_hit_K₂_ae_of_stochPBC hξ hc hx
    (Filter.Eventually.of_forall fun ω ↦ hx0_eq ω ▸ hx₀)] with ω hω
  rcases hω with h₁ | h₃ | ⟨_, _, h₂⟩
  · exact Or.inl h₁
  · exact Or.inr (Or.inr h₃)
  · exact Or.inr (Or.inl h₂)

/-- Almost-sure convergence to a fixed point of $g$ from any deterministic initial state
$x_0 \in (K_0, K_4)$ under admissible noisy prediction-based control. -/
theorem tendsto_isFixedPt_ae_of_stochPBC
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ upperIoo K₀ K₄) :
    ∀ᵐ ω ∂P, ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds xLim) := by
  filter_upwards [h.tendsto_K₁_or_K₂_or_K₃_ae_of_stochPBC hξ hc hx hx0_eq hx₀] with ω hω
  rcases hω with h₁ | h₂ | h₃
  · exact ⟨K₁, h.isFixedPt_K₁, h₁⟩
  · exact ⟨K₂, h.isFixedPt_K₂, h₂⟩
  · exact ⟨K₃, h.isFixedPt_K₃, h₃⟩

/-- Total-probability-one convergence to an equilibrium point in $\{K_1, K_2, K_3\}$ from any
deterministic initial state $x_0 \in (K_0, K_4)$. -/
theorem prob_tendsto_isFixedPt_eq_one_of_stochPBC
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ upperIoo K₀ K₄) :
    P {ω : Ω | ∃ xLim ∈ ({K₁, K₂, K₃} : Set ℝ),
      Function.IsFixedPt g xLim ∧ Tendsto (fun k ↦ x k ω) atTop (nhds xLim)} = 1 := by
  let _ : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  obtain ⟨J, ε, M, hε_pos, hpath⟩ := h.sample_tendsto_of_burst hξ hc hx
  obtain ⟨N_mom, hM_le, hprob⟩ := hξ.exists_moment_consecutive_ge J hε_pos M
  refine le_antisymm prob_le_one (hprob ▸ measure_mono fun ω hω ↦ ?_)
  rcases hpath ω (hx0_eq ω ▸ hx₀) ⟨N_mom ω, hM_le ω, hω⟩ with h₁ | h₃ | ⟨_, _, h₂⟩
  · exact ⟨K₁, by simp, h.isFixedPt_K₁, h₁⟩
  · exact ⟨K₃, by simp, h.isFixedPt_K₃, h₃⟩
  · exact ⟨K₂, by simp, h.isFixedPt_K₂, h₂⟩

/-- Total-probability-one convergence to an equilibrium point on $(K_0, \infty)$ when
$K_4 = \top$. -/
theorem prob_tendsto_isFixedPt_eq_one_of_stochPBC_top
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ ⊤ L δ) (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ Set.Ioi K₀) :
    P {ω : Ω | ∃ xLim ∈ ({K₁, K₂, K₃} : Set ℝ),
      Function.IsFixedPt g xLim ∧ Tendsto (fun k ↦ x k ω) atTop (nhds xLim)} = 1 :=
  h.prob_tendsto_isFixedPt_eq_one_of_stochPBC hξ hc hx hx0_eq (by rwa [upperIoo_top])

/-- Almost-sure convergence to $K_1$ or $K_3$ when the stochastic trajectory avoids the unstable
middle equilibrium $K_2$ almost surely. -/
theorem tendsto_K₁_or_K₃_ae_of_stochPBC
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) (hx0 : ∀ᵐ ω ∂P, x 0 ω ∈ upperIoo K₀ K₄)
    (hne : ∀ᵐ ω ∂P, ∀ n : ℕ, x n ω ≠ K₂) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (nhds K₁) ∨
      Tendsto (fun k ↦ x k ω) atTop (nhds K₃) := by
  filter_upwards [h.tendsto_K₁_or_K₃_or_hit_K₂_ae_of_stochPBC hξ hc hx hx0, hne] with ω hω hω_ne
  rcases hω with h₁ | h₃ | ⟨K, hK, _⟩
  · exact Or.inl h₁
  · exact Or.inr h₃
  · exact False.elim (hω_ne K hK)

end StochasticStabilization

end IsFourEquilibriaMap

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

/-- Explicit continuous piecewise-linear map on $\mathbb{R}$ with $K_0 = 0, K_1 = 10, K_2 = 11,
K_3 = 12, K_4 = \top, L = 3/2, \delta = 0$ admitting a rational $2$-cycle $\{9, 13\}$ at
$\beta = 2/3 > 3/5 = \underline{\alpha}_0$, so $\underline{\alpha}_0 < \underline{\alpha}$. -/
noncomputable def stochWitnessMap (x : ℝ) : ℝ :=
  if x ≤ 10 then
    if x ≤ 0 then 0 else if x ≤ 9 then (7 / 3) * x else 120 - 11 * x
  else
    if x ≤ 51 / 5 then 20 - x else if x ≤ 59 / 5 then (3 / 2) * x - 11 / 2
    else if x ≤ 12 then 24 - x else if x ≤ 13 then 144 - 11 * x else 1

/-- Unapplied definitional unfolding of `stochWitnessMap`. -/
lemma stochWitnessMap_def :
    stochWitnessMap = fun x ↦
      if x ≤ 10 then
        if x ≤ 0 then 0 else if x ≤ 9 then (7 / 3) * x else 120 - 11 * x
      else
        if x ≤ 51 / 5 then 20 - x else if x ≤ 59 / 5 then (3 / 2) * x - 11 / 2
        else if x ≤ 12 then 24 - x else if x ≤ 13 then 144 - 11 * x else 1 := by rfl

@[simp, grind =]
lemma stochWitnessMap_apply (x : ℝ) :
    stochWitnessMap x =
      if x ≤ 10 then
        if x ≤ 0 then 0 else if x ≤ 9 then (7 / 3) * x else 120 - 11 * x
      else
        if x ≤ 51 / 5 then 20 - x else if x ≤ 59 / 5 then (3 / 2) * x - 11 / 2
        else if x ≤ 12 then 24 - x else if x ≤ 13 then 144 - 11 * x else 1 := by rfl

private lemma stoch_if_le {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f c = g c) : Continuous (fun x ↦ if x ≤ c then f x else g x) :=
  hf.if_le hg continuous_id continuous_const fun _ hx ↦ hx ▸ hfg

/-- Continuity of `stochWitnessMap`. -/
theorem continuous_stochWitnessMap : Continuous stochWitnessMap := by
  rw [stochWitnessMap_def]
  exact stoch_if_le
    (stoch_if_le continuous_const (stoch_if_le (continuous_const.mul continuous_id)
      (continuous_const.sub (continuous_const.mul continuous_id)) (by norm_num)) (by norm_num))
    (stoch_if_le (continuous_const.sub continuous_id)
      (stoch_if_le ((continuous_const.mul continuous_id).sub continuous_const)
        (stoch_if_le (continuous_const.sub continuous_id)
          (stoch_if_le (continuous_const.sub (continuous_const.mul continuous_id))
            continuous_const (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
    (by norm_num)

private lemma stochWitnessMap_le_10 {x : ℝ} (hx : x ≤ 10) : stochWitnessMap x =
    if x ≤ 0 then 0 else if x ≤ 9 then (7 / 3) * x else 120 - 11 * x := by
  rw [stochWitnessMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma stochWitnessMap_gt_10 {x : ℝ} (hx : 10 < x) : stochWitnessMap x =
    if x ≤ 51 / 5 then 20 - x else if x ≤ 59 / 5 then (3 / 2) * x - 11 / 2
    else if x ≤ 12 then 24 - x else if x ≤ 13 then 144 - 11 * x else 1 := by
  rw [stochWitnessMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- `stochWitnessMap` satisfies `IsFourEquilibriaMap` with $K_0 = 0, K_1 = 10, K_2 = 11, K_3 = 12,
K_4 = \top, L = 3/2, \delta = 0$. -/
theorem isFourEquilibriaMap_stochWitnessMap :
    IsFourEquilibriaMap stochWitnessMap 0 10 11 12 ⊤ (3 / 2) 0 := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < stochWitnessMap x := fun x hx ↦ by
    rcases le_or_gt x 10 with h10 | h10
    · rw [stochWitnessMap_le_10 h10]; split_ifs <;> linarith
    · rw [stochWitnessMap_gt_10 h10]; split_ifs <;> linarith
  rw [isFourEquilibriaMap_iff]
  refine ⟨continuous_stochWitnessMap, ?_,
    ⟨by norm_num, by norm_num, by norm_num, WithTop.coe_lt_top _⟩,
    by simp only [stochWitnessMap_apply]; norm_num, ?_, ⟨?_, ?_, ?_, ?_⟩, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, WithTop.coe_lt_top _⟩, ⟨?_, ?_⟩⟩
  · intro x hx; rw [upperIco_top, Set.mem_Ici] at hx ⊢
    exact (eq_or_lt_of_le hx).elim (fun h0 ↦ by rw [← h0, stochWitnessMap_apply]; norm_num)
      fun hp ↦ (hpos x hp).le
  · intro x hx; rw [upperIoo_top, Set.mem_Ioi] at hx; exact hpos x hx
  · intro x hx; rw [stochWitnessMap_le_10 hx.2.le]; split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx; rw [stochWitnessMap_gt_10 hx.1]; split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx; rw [stochWitnessMap_gt_10 (by linarith [hx.1])]; split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx; rw [upperIoo_top, Set.mem_Ioi] at hx
    rw [stochWitnessMap_gt_10 (by linarith)]; split_ifs <;> linarith
  · intro x hx; rw [sub_zero] at hx; rw [stochWitnessMap_gt_10 hx.1,
      abs_of_neg (by linarith [hx.1] : 10 - x < 0), abs_le]
    constructor <;> (split_ifs <;> linarith [hx.1, hx.2])
  · intro x hx; rw [add_zero] at hx; rw [stochWitnessMap_gt_10 (by linarith [hx.1]),
      abs_of_neg (by linarith [hx.2] : x - 12 < 0), abs_le]
    constructor <;> (split_ifs <;> linarith [hx.1, hx.2])

/-- Intended-domain joint witness simultaneously instantiating `IsFourEquilibriaMap`,
`IsBoundedIIDNoise`, `IsAdmissibleFourEqNoiseControl`, `IsStochPBCSolution`, and probability-one
equilibrium convergence on $(0, \infty)$ with strictly sub-deterministic baseline control
$\alpha < \underline{\alpha}$. -/
theorem exists_fourEquilibriaStoch_witness :
    ∃ (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ α ℓ x₀ : ℝ)
      (P : Measure (ℕ → ℝ)) (ξ x : ℕ → (ℕ → ℝ) → ℝ),
      IsFourEquilibriaMap g K₀ K₁ K₂ K₃ ⊤ L δ ∧ IsBoundedIIDNoise P ξ ∧
      IsAdmissibleFourEqNoiseControl g K₀ K₁ K₂ K₃ L δ α ℓ ∧
      α < underAlpha g K₀ K₁ K₂ K₃ L δ ∧ IsStochPBCSolution g α ℓ ξ x ∧
      (∀ ω, x 0 ω = x₀) ∧ x₀ ∈ Set.Ioi K₀ ∧
      P {ω | ∃ xLim ∈ ({K₁, K₂, K₃} : Set ℝ),
        Function.IsFixedPt g xLim ∧ Tendsto (fun k ↦ x k ω) atTop (nhds xLim)} = 1 := by
  have h4 := isFourEquilibriaMap_stochWitnessMap
  have hα0 : alphaZero stochWitnessMap 10 11 12 (3 / 2) 0 = 3 / 5 := by
    rw [alphaZero_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
  have h23_le : (2 / 3 : ℝ) ≤ underAlpha stochWitnessMap 0 10 11 12 (3 / 2) 0 := by
    by_contra hlt; push Not at hlt
    let y : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 9 else 13
    have hy : IsPBCSolution stochWitnessMap (fun _ ↦ 2 / 3) y :=
      isPBCSolution_iff.mpr fun n ↦ by
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn
        · have hn1 : (n + 1) % 2 ≠ 0 := by omega
          simp only [y, hn, ↓reduceIte, hn1, stochWitnessMap_apply]; norm_num
        · have hn0 : ¬ n % 2 = 0 := by omega
          have hn1 : (n + 1) % 2 = 0 := by omega
          simp only [y, hn0, ↓reduceIte, hn1, stochWitnessMap_apply]; norm_num
    obtain ⟨xLim, _, htend⟩ := h4.tendsto_isFixedPt_of_gt_underAlpha_top ⟨hlt, by norm_num⟩
      (αTop := 5 / 6) ⟨by norm_num, by norm_num⟩ (fun _ ↦ ⟨le_rfl, by norm_num⟩) hy
      (show y 0 ∈ Set.Ioi (0 : ℝ) by simp [y])
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp htend _ (Metric.ball_mem_nhds xLim zero_lt_one)
    have hN0 := Metric.mem_ball.mp (hN (2 * N) (by omega))
    have hN1 := Metric.mem_ball.mp (hN (2 * N + 1) (by omega))
    rw [show y (2 * N) = 9 by simp [y], Real.dist_eq] at hN0
    rw [show y (2 * N + 1) = 13 by simp [y], Real.dist_eq] at hN1
    linarith [abs_lt.mp hN0, abs_lt.mp hN1]
  obtain ⟨α, ℓ, hc⟩ := h4.exists_isAdmissibleFourEqNoiseControl_iff.mpr (by linarith)
  let xTraj := stochPBCTraj stochWitnessMap α ℓ clampedRademacherSeq 9
  have hxTraj := isStochPBCSolution_stochPBCTraj stochWitnessMap α ℓ clampedRademacherSeq 9
  have hx0 := stochPBCTraj_zero stochWitnessMap α ℓ clampedRademacherSeq 9
  exact ⟨stochWitnessMap, 0, 10, 11, 12, 3 / 2, 0, α, ℓ, 9, rademacherProductMeasure,
    clampedRademacherSeq, xTraj, h4, isBoundedIIDNoise_clampedRademacherSeq, hc, hc.lt_underAlpha,
    hxTraj, hx0, by norm_num, h4.prob_tendsto_isFixedPt_eq_one_of_stochPBC_top
      isBoundedIIDNoise_clampedRademacherSeq hc hxTraj hx0 (by norm_num)⟩

end Papers.arxiv_2208_08980
