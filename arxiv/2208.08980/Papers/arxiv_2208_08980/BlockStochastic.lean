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

public import Papers.arxiv_2208_08980.BlockDeterministic
public import Papers.arxiv_2208_08980.BlockStochWindow
public import Papers.arxiv_2208_08980.NoiseBorelCantelli

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stochastic Stabilization on Circulation Blocks

Formalizes noisy prediction-based control stabilization below the deterministic threshold
$\beta_3$ on a circulation block (`\eqref{def:almr0}`, `\label{rem:beta23}`, `\label{thm:stochmr}`)
from Appendix 6.3.4 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and
cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean axioms:

1. Admissible baseline control and noise amplitude predicate `IsAdmissibleBlockNoiseControl`
   (`\eqref{def:almr0}`), window bounds, and existence characterization `(beta3Set ...).Nonempty`.
2. Deterministic forward-invariant absorption box $[M_{\mathrm{bot}}, M_{\mathrm{top}}]$,
   left-wing invariance $(K_0, M_{\mathrm{top}}]$, inner trap
   $[a_{\mathrm{trap}}, b_{\mathrm{trap}}]$, and uniform $J$-step burst entry for
   $\alpha_* \ge \beta_{\mathrm{low}}$ with $k_0(\alpha_*) < \top$.
3. Almost-sure and total-probability-one convergence to an equilibrium in $\mathbb{K}$ under
   active bounded i.i.d. noise (`\label{thm:stochmr}`), together with passive-noise stability when
   $\underline{\beta}_2 = \beta_3$ (`\label{rem:beta23}`).

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{rem:beta23}` (lines 1531--1537):
    `IsStochCirculationBlock.tendsto_grid_eq_of_underBeta2_eq_beta3`,
    `IsStochCirculationBlock.tendsto_grid_eq_ae_of_underBeta2_eq_beta3`.
  * `\eqref{def:almr0}` (lines 1538--1544): `IsAdmissibleBlockNoiseControl`,
    `exists_isAdmissibleBlockNoiseControl_iff`.
  * `\label{thm:stochmr}` (lines 1548--1644):
    `IsStochCirculationBlock.tendsto_grid_eq_ae_of_stochPBC`,
    `IsStochCirculationBlock.tendsto_isFixedPt_ae_of_stochPBC`,
    `IsStochCirculationBlock.prob_tendsto_grid_eq_one_of_stochPBC`,
    `IsStochCirculationBlock.prob_tendsto_grid_eq_one_of_stochPBC_top`.

## Formalization notes

* The proof avoids the unguarded full-tail lower bound on $(K_{2\theta+2}, K_{2(m+r)})$ in lines
  1564--1567 (see `Papers.«arxiv-2208.08980».BlockStochErrata`) via forward invariance of
  $(K_0, M_{\mathrm{top}}]$ and $[M_{\mathrm{bot}}, M_{\mathrm{top}}]$.
-/

public section

namespace Papers.arxiv_2208_08980

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### 1. Admissible Baseline Control and Noise Amplitude `\eqref{def:almr0}` -/

/-- Admissible baseline control and noise amplitude $(\alpha, \ell)$ for stochastic block
stabilization: $0 < \ell$, $\alpha \in ((\underline{\beta}_2 + \beta_3)/2, \bar{\beta}_2)$, and
$\ell \in (\beta_3 - \alpha, \min\{\alpha - \underline{\beta}_2, \bar{\beta}_2 - \alpha\})$. -/
def IsAdmissibleBlockNoiseControl (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (α ℓ : ℝ) : Prop :=
  0 < ℓ ∧
  α ∈ Set.Ioo ((underBeta2 g m r K Ktop Lminus Lplus +
      beta3 g m r K Ktop Lminus Lplus) / 2)
    (barBeta2 g m r K Ktop Lminus Lplus) ∧
  ℓ ∈ Set.Ioo (beta3 g m r K Ktop Lminus Lplus - α)
    (min (α - underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus - α))

/-- Definitional unfolding of `IsAdmissibleBlockNoiseControl`. -/
lemma isAdmissibleBlockNoiseControl_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ)
    (Ktop : WithTop ℝ) (Lminus Lplus : ℕ → WithTop ℝ) (α ℓ : ℝ) :
    IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ =
      (0 < ℓ ∧
        α ∈ Set.Ioo ((underBeta2 g m r K Ktop Lminus Lplus +
            beta3 g m r K Ktop Lminus Lplus) / 2)
          (barBeta2 g m r K Ktop Lminus Lplus) ∧
        ℓ ∈ Set.Ioo (beta3 g m r K Ktop Lminus Lplus - α)
          (min (α - underBeta2 g m r K Ktop Lminus Lplus)
            (barBeta2 g m r K Ktop Lminus Lplus - α))) := by rfl

@[simp, grind =]
lemma isAdmissibleBlockNoiseControl_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {α ℓ : ℝ} :
    IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ ↔
      0 < ℓ ∧
      α ∈ Set.Ioo ((underBeta2 g m r K Ktop Lminus Lplus +
          beta3 g m r K Ktop Lminus Lplus) / 2)
        (barBeta2 g m r K Ktop Lminus Lplus) ∧
      ℓ ∈ Set.Ioo (beta3 g m r K Ktop Lminus Lplus - α)
        (min (α - underBeta2 g m r K Ktop Lminus Lplus)
          (barBeta2 g m r K Ktop Lminus Lplus - α)) := by rfl

namespace IsAdmissibleBlockNoiseControl

variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
variable {α ℓ : ℝ}

/-- Strict positivity $0 < \ell$ of the noise amplitude. -/
lemma pos_ell (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) : 0 < ℓ :=
  (isAdmissibleBlockNoiseControl_iff.mp hc).1

/-- Baseline control interval membership from `IsAdmissibleBlockNoiseControl`. -/
lemma alpha_mem_Ioo (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    α ∈ Set.Ioo ((underBeta2 g m r K Ktop Lminus Lplus +
        beta3 g m r K Ktop Lminus Lplus) / 2)
      (barBeta2 g m r K Ktop Lminus Lplus) :=
  (isAdmissibleBlockNoiseControl_iff.mp hc).2.1

/-- Noise amplitude interval membership from `IsAdmissibleBlockNoiseControl`. -/
lemma ell_mem_Ioo (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    ℓ ∈ Set.Ioo (beta3 g m r K Ktop Lminus Lplus - α)
      (min (α - underBeta2 g m r K Ktop Lminus Lplus)
        (barBeta2 g m r K Ktop Lminus Lplus - α)) :=
  (isAdmissibleBlockNoiseControl_iff.mp hc).2.2

/-- Nonemptiness of `beta3Set` implied by admissibility. -/
theorem beta3Set_nonempty (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    (beta3Set g m r K Ktop Lminus Lplus).Nonempty := by
  classical
  by_contra hemp
  have hβ3 : beta3 g m r K Ktop Lminus Lplus = barBeta2 g m r K Ktop Lminus Lplus := by
    rw [beta3_def, ite_eq_right_iff.mpr fun hne ↦ absurd hne hemp]
  have h1 := hc.ell_mem_Ioo.1
  have h2 := lt_of_lt_of_le hc.ell_mem_Ioo.2 (min_le_right _ _)
  rw [hβ3] at h1
  linarith

/-- Ordering $\underline{\beta}_2 \le \beta_3 < \bar{\beta}_2$ implied by admissibility. -/
theorem beta3_bounds (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    underBeta2 g m r K Ktop Lminus Lplus ≤ beta3 g m r K Ktop Lminus Lplus ∧
    beta3 g m r K Ktop Lminus Lplus < barBeta2 g m r K Ktop Lminus Lplus :=
  ⟨(beta3_bounds_of_nonempty hc.beta3Set_nonempty).2.1,
    (beta3_bounds_of_nonempty hc.beta3Set_nonempty).2.2⟩

/-- Lower endpoint membership $\alpha - \ell \in (\underline{\beta}_2, \bar{\beta}_2)$. -/
theorem sub_mem_Ioo_beta2Window
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    α - ℓ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus) :=
  ⟨by linarith [lt_of_lt_of_le hc.ell_mem_Ioo.2 (min_le_left _ _)],
    by linarith [hc.alpha_mem_Ioo.2, hc.pos_ell]⟩

/-- Upper endpoint membership $\alpha + \ell \in (\underline{\beta}_2, \bar{\beta}_2)$. -/
theorem add_mem_Ioo_beta2Window
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    α + ℓ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus) :=
  ⟨by linarith [hc.beta3_bounds.1, hc.ell_mem_Ioo.1],
    by linarith [lt_of_lt_of_le hc.ell_mem_Ioo.2 (min_le_right _ _)]⟩

/-- Active upper endpoint bound $\beta_3 < \alpha + \ell$. -/
theorem add_gt_beta3 (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) :
    beta3 g m r K Ktop Lminus Lplus < α + ℓ := by
  linarith [hc.ell_mem_Ioo.1]

/-- Samplewise control bounds $\alpha + \ell \xi_n(\omega) \in [\alpha - \ell, \alpha + \ell]$. -/
theorem control_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ)
    (hξ : IsBoundedIIDNoise P ξ) (n : ℕ) (ω : Ω) :
    α + ℓ * ξ n ω ∈ Set.Icc (α - ℓ) (α + ℓ) :=
  ⟨hξ.sub_le_add_mul α hc.pos_ell.le n ω, hξ.add_mul_le_add α hc.pos_ell.le n ω⟩

end IsAdmissibleBlockNoiseControl

/-- Necessary and sufficient condition for the existence of admissible stochastic block control
parameters $(\alpha, \ell)$: nonemptiness of `beta3Set`. -/
theorem exists_isAdmissibleBlockNoiseControl_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} :
    (∃ α ℓ : ℝ, IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ) ↔
      (beta3Set g m r K Ktop Lminus Lplus).Nonempty := by
  refine ⟨fun ⟨_, _, hc⟩ ↦ hc.beta3Set_nonempty, fun hne ↦ ?_⟩
  obtain ⟨_, hle, hlt⟩ := beta3_bounds_of_nonempty hne
  let u := underBeta2 g m r K Ktop Lminus Lplus
  let b₃ := beta3 g m r K Ktop Lminus Lplus
  let b₂ := barBeta2 g m r K Ktop Lminus Lplus
  let α := (b₃ + b₂) / 2
  let ℓ := min (α - u) (b₂ - α) / 2
  have hα_pos : 0 < min (α - u) (b₂ - α) := lt_min (by dsimp [α, u, b₃, b₂]; linarith)
    (by dsimp [α, b₃, b₂]; linarith)
  refine ⟨α, ℓ, isAdmissibleBlockNoiseControl_iff.mpr ⟨by dsimp [ℓ]; linarith,
    ⟨by dsimp [α, u, b₃, b₂]; linarith, by dsimp [α, b₃, b₂]; linarith⟩,
    ⟨by dsimp [α, ℓ, b₃, b₂]; linarith, by dsimp [ℓ]; linarith⟩⟩⟩

/-! ### 2. Absorption Box, Inner Trap, and Uniform Burst Entry -/

private lemma pbc_bddA {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddAbove (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddAbove

private lemma pbc_bddB {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddBelow (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddBelow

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
        have := ih hk_lt.le; have := hstep k hk_lt (hall k hk_lt.le)
        push_cast; linarith
    linarith [(hall 0 (Nat.zero_le N)).1, (hall N le_rfl).2, hlow N le_rfl]
  obtain ⟨i₁, hi₁_le, hi₁_not⟩ := hex
  have hex' : ∃ i : ℕ, y i ∉ Set.Icc a b := ⟨i₁, hi₁_not⟩
  exact ⟨Nat.find hex', le_trans (Nat.find_min' hex' hi₁_not) hi₁_le, Nat.find_spec hex',
    fun j hj ↦ not_not.mp (Nat.find_min hex' hj)⟩

private lemma tendsto_const_grid {g : ℝ → ℝ} {j₀ p N : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {αSeq x : ℕ → ℝ} (hmap : IsArbEquilibriaMap g j₀ K Ktop) (hp : p < j₀)
    (hx : IsPBCSolution g αSeq x) (hxN : x N = K p) :
    Tendsto x atTop (nhds (K p)) := by
  have hshift : (fun k ↦ x (k + N)) = fun _ ↦ K p := by
    rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, hxN]
    exact (isPBCSolution_const_of_isFixedPt (hmap.isFixedPt_K hp)
      (fun k ↦ αSeq (k + N))).eq_pbcTraj.symm
  exact (Filter.tendsto_add_atTop_iff_nat N).mp (hshift ▸ tendsto_const_nhds)

private lemma tendsto_grid_of_forall_mem_left_wing {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {βLow αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hβLow : βLow ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) (hαTop : αTop < 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc βLow αTop) (hx : IsPBCSolution g αSeq x)
    (hwing : ∀ n : ℕ, x n ∈ Set.Ioc (K 0) (K (2 * m + 1))) :
    ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Tendsto x atTop (nhds (K j)) := by
  have hblk := h.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  have hlt3 := hblk.two_m_add_three_lt
  have hα_bL : barL g (2 * (m + r)) K Ktop Lminus Lplus /
      (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1) < βLow :=
    hblk.blockBetaZero_eq ▸ hβLow.1
  by_cases hhit : ∃ N p : ℕ, 0 < p ∧ p ≤ 2 * m + 1 ∧ x N = K p
  · obtain ⟨N, p, hp0, hp_le, hxN⟩ := hhit
    exact ⟨p, hp0, by omega, tendsto_const_grid hmap (by omega) hx hxN⟩
  · by_cases hodd_enter : ∃ N : ℕ, ∃ i < m, x N ∈ segIoo K (2 * (m + r)) Ktop (2 * i + 1)
    · obtain ⟨N, i, hi_lt, hxN⟩ := hodd_enter
      obtain ⟨_, xLim, hlim_s, hfix, hloc⟩ := tendsto_segIoo_of_mem_iPlusSet hblk.toAdmissible
        (hblk.mem_iPlusSet_of_le hi_lt.le) hα_bL hαTop (fun k ↦ hαSeq (k + N)) (hx.shift N)
        (by simpa using hxN)
      rcases hloc with rfl | hseg
      · exact ⟨2 * i + 1, by omega, by omega, (Filter.tendsto_add_atTop_iff_nat N).mp hlim_s⟩
      · exact absurd hfix.eq (h.map_ne_self (by omega) hseg)
    · push Not at hhit hodd_enter
      have heven_all : ∀ n : ℕ, ∃ i ≤ m, x n ∈ segIoo K (2 * (m + r)) Ktop (2 * i) := fun n ↦ by
        have hsub : x n ∈ upperIoo (K 0) (equilAt K (2 * (m + r)) Ktop (2 * m + 1)) := by
          rw [equilAt_of_lt (by omega), upperIoo_coe]
          exact ⟨(hwing n).1, lt_of_le_of_ne (hwing n).2 (hhit n (2 * m + 1) (by omega) le_rfl)⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) (by omega) hsub with
          ⟨p, hp0, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
        · exact absurd heq (hhit n p hp0 hp2.le)
        · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hp2 hp_seg; exact ⟨i, by omega, hp_seg⟩
          · exact absurd hp_seg (hodd_enter n i (by omega))
      have hmono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
        obtain ⟨i, _, hseg⟩ := heven_all n
        linarith [mul_nonneg (sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop)).le
          (hmap.even_sub_nonneg (by omega) ⟨i, by ring⟩ hseg),
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
      have hbdd : BddAbove (Set.range x) := ⟨K (2 * m + 1), by rintro _ ⟨n, rfl⟩; exact (hwing n).2⟩
      have hlim := tendsto_atTop_ciSup hmono hbdd
      have hβ_pos := lt_trans hblk.blockBetaZero_mem_Ioo.1 hβLow.1
      have hfix := isFixedPt_of_tendsto_isPBCSolution hmap.continuous hx
        ⟨lt_of_lt_of_le hβ_pos (le_trans (hαSeq 0).1 (hαSeq 0).2), hαTop⟩
        (fun n ↦ ⟨le_trans hβ_pos.le (hαSeq n).1, (hαSeq n).2⟩) hlim
      have hxLim_mem : (⨆ n, x n) ∈ upperIoo (K 0) Ktop := mem_upperIoo.mpr
        ⟨lt_of_lt_of_le (hwing 0).1 (le_ciSup hbdd 0),
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (ciSup_le fun n ↦ (hwing n).2))
            (hmap.coe_lt_Ktop (by omega))⟩
      obtain ⟨j, hj0, hj_lt, heq⟩ := (h.isFixedPt_iff_of_mem_upperIoo hxLim_mem).mp hfix
      exact ⟨j, hj0, hj_lt, heq ▸ hlim⟩

private lemma tendsto_grid_of_forall_mem_right_wing {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {βLow αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hβLow : βLow ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) (hαTop : αTop < 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc βLow αTop) (hx : IsPBCSolution g αSeq x)
    (hwing : ∀ n : ℕ, x n ∈ upperIco (K (2 * m + 3)) Ktop) :
    ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Tendsto x atTop (nhds (K j)) := by
  have hblk := h.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  have hlt3 := hblk.two_m_add_three_lt
  have hα_bL : barL g (2 * (m + r)) K Ktop Lminus Lplus /
      (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1) < βLow :=
    hblk.blockBetaZero_eq ▸ hβLow.1
  by_cases hhit : ∃ N p : ℕ, 2 * m + 3 ≤ p ∧ p < 2 * (m + r) ∧ x N = K p
  · obtain ⟨N, p, hp_ge, hp_lt, hxN⟩ := hhit
    exact ⟨p, by omega, hp_lt, tendsto_const_grid hmap hp_lt hx hxN⟩
  · by_cases heven_enter : ∃ N i : ℕ, m + 2 ≤ i ∧ i < m + r ∧
        x N ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))
    · obtain ⟨N, i, hi1, hi2, hxN⟩ := heven_enter
      obtain ⟨_, xLim, hlim_s, hfix, hloc⟩ := tendsto_Ioo_of_mem_iMinusSet hblk.toAdmissible
        (hblk.mem_iMinusSet_of_Ico (i := i) (by omega) hi2) hα_bL hαTop
        (fun k ↦ hαSeq (k + N)) (hx.shift N) (by simpa using hxN)
      rcases hloc with rfl | hm
      · exact ⟨2 * i + 1, by omega, by omega, (Filter.tendsto_add_atTop_iff_nat N).mp hlim_s⟩
      · rw [← segIoo_of_add_one_lt (j₀ := 2 * (m + r)) (Ktop := Ktop) (by omega)] at hm
        exact absurd hfix.eq (h.map_ne_self (by omega) hm)
    · push Not at hhit heven_enter
      have hodd_all : ∀ n : ℕ, ∃ i : ℕ, m + 1 ≤ i ∧ i < m + r ∧
          x n ∈ segIoo K (2 * (m + r)) Ktop (2 * i + 1) := fun n ↦ by
        have hw := mem_upperIco.mp (hwing n)
        have hsub : x n ∈ upperIoo (K (2 * m + 3))
            (equilAt K (2 * (m + r)) Ktop (2 * (m + r))) := by
          rw [equilAt_of_ge le_rfl]
          exact mem_upperIoo.mpr ⟨lt_of_le_of_ne hw.1 (Ne.symm (hhit n (2 * m + 3) le_rfl hlt3)),
            hw.2⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap hlt3 le_rfl hsub with
          ⟨p, hp1, hp2, heq⟩ | ⟨p, hp1, hp2, hp_seg⟩
        · exact absurd heq (hhit n p hp1.le hp2)
        · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hp1 hp2 hp_seg; rw [segIoo_of_add_one_lt (by omega)] at hp_seg
            exact absurd hp_seg (heven_enter n i (by omega) (by omega))
          · exact ⟨i, by omega, by omega, hp_seg⟩
      have hanti : Antitone x := antitone_nat_of_succ_le fun n ↦ by
        obtain ⟨i, _, hi2, hseg⟩ := hodd_all n
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop)).le
          (hmap.odd_sub_nonpos (by omega) ⟨i, rfl⟩ hseg),
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
      have hbdd : BddBelow (Set.range x) :=
        ⟨K (2 * m + 3), by rintro _ ⟨n, rfl⟩; exact (mem_upperIco.mp (hwing n)).1⟩
      have hlim := tendsto_atTop_ciInf hanti hbdd
      have hβ_pos := lt_trans hblk.blockBetaZero_mem_Ioo.1 hβLow.1
      have hfix := isFixedPt_of_tendsto_isPBCSolution hmap.continuous hx
        ⟨lt_of_lt_of_le hβ_pos (le_trans (hαSeq 0).1 (hαSeq 0).2), hαTop⟩
        (fun n ↦ ⟨le_trans hβ_pos.le (hαSeq n).1, (hαSeq n).2⟩) hlim
      have hxLim_mem : (⨅ n, x n) ∈ upperIoo (K 0) Ktop := mem_upperIoo.mpr
        ⟨lt_of_lt_of_le (hmap.lt_of_lt (by omega) hlt3)
            (le_ciInf fun n ↦ (mem_upperIco.mp (hwing n)).1),
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (ciInf_le hbdd 0))
            (mem_upperIco.mp (hwing 0)).2⟩
      obtain ⟨j, hj0, hj_lt, heq⟩ := (h.isFixedPt_iff_of_mem_upperIoo hxLim_mem).mp hfix
      exact ⟨j, hj0, hj_lt, heq ▸ hlim⟩

private lemma exists_blockStop_dichotomy {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) {β : ℝ}
    (hfin : blockKZero g m K Ktop β < ⊤) :
    ∃ k : ℕ,
      (∀ y ∈ Set.Icc (K 0) (K (2 * m + 1)),
        pbcMap g β y ≤ blockCSeq g m K Ktop β k) ∨
      (∀ y ∈ Set.Icc (K (2 * m + 3)) (blockUpperCapReal g m K Ktop),
        blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y) := by
  classical
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hK01 : K 0 < K (2 * m + 1) := hmap.lt_of_lt (by omega) (by omega)
  have hK13 : K (2 * m + 1) < K (2 * m + 3) := hmap.lt_of_lt (by omega) hlt3
  have hcore := blockDCSeq_core h β
  have hne : ((Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [blockKZero_apply, hemp, sInf_empty] at hfin; exact lt_irrefl ⊤ hfin
  obtain ⟨_, ⟨k₀, hk₀, rfl⟩⟩ := hne
  have hk₀_ex : ∃ k : ℕ, blockDSeq g m K Ktop β (k + 1) = blockDSeq g m K Ktop β k ∨
      blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k := by
    obtain ⟨_, hst⟩ := mem_blockStopSet.mp hk₀; exact ⟨k₀, hst.imp Eq.symm Eq.symm⟩
  set k := Nat.find hk₀_ex
  have hk_spec := Nat.find_spec hk₀_ex
  have hk_min : ∀ j < k, blockDSeq g m K Ktop β (j + 1) < blockDSeq g m K Ktop β j ∧
      blockCSeq g m K Ktop β j < blockCSeq g m K Ktop β (j + 1) := fun j hj ↦ by
    have hnot := Nat.find_min hk₀_ex hj; push Not at hnot
    exact ⟨lt_of_le_of_ne (hcore j).2.2.1 hnot.1,
      lt_of_le_of_ne (hcore j).2.2.2.2.2.1 (Ne.symm hnot.2)⟩
  by_cases hd_eq : blockDSeq g m K Ktop β (k + 1) = blockDSeq g m K Ktop β k
  · have hK0c : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
      exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore k).2.2.2.1
    rcases (blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β) hmap.continuous
        (k := k) (hcore k).1 hK0c (hcore k).2.2.2.2.2.2.1).2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
    · refine ⟨k, Or.inl fun y hy ↦ ?_⟩
      rcases le_or_gt y (blockDSeq g m K Ktop β k) with hle | hgt
      · exact hall y ⟨hy.1, hle⟩
      · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, blockDSeq_zero] at hgt; linarith [hy.2]
        · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hj_eq] at hgt
          exact le_trans ((hcore j).2.2.2.2.2.2.2.2.1 y ⟨hgt.le, hy.2⟩)
            (hj_eq ▸ (hcore j).2.2.2.2.2.1)
    · exfalso; have hval' : pbcMap g β (blockDSeq g m K Ktop β k) = blockCSeq g m K Ktop β k :=
        hd_eq ▸ hval
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0, blockDSeq_zero, blockCSeq_zero,
          pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))] at hval'
        exact hK13.ne hval'
      · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        have hcj_lt := (hk_min j (by omega)).2; rw [← hj_eq] at hcj_lt
        have hle := (hcore j).2.2.2.2.2.2.2.2.1 (blockDSeq g m K Ktop β k)
          ⟨by rw [hj_eq], (hcore k).2.1⟩
        linarith
  · have hc_eq : blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k :=
      hk_spec.resolve_left hd_eq
    rcases (blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β) hmap.continuous (k := k)
        (le_trans (hcore k).2.2.1 (hcore k).2.2.2.2.2.2.2.1)).2.2 with
      ⟨hall, _⟩ | ⟨_, _, hval⟩
    · refine ⟨k, Or.inr ?_⟩
      have hlt_u : K (2 * m + 3) < blockUpperCapReal g m K Ktop :=
        (coe_lt_blockUpperCap_iff h).2.mp (hcirc.coe_lt_blockUpperCap h)
      have hall_Ico : ∀ y ∈ Set.Ico (K (2 * m + 3)) (blockUpperCapReal g m K Ktop),
          blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y := fun y hy ↦ by
        rcases lt_or_ge y (blockCSeq g m K Ktop β k) with hlt | hge
        · exact le_trans (hcore k).2.2.1 ((hcore k).2.2.2.2.2.2.2.2.2.1 y ⟨hy.1, hlt.le⟩)
        · exact hall y (by rw [← coe_blockUpperCapReal, upperIco_coe]; exact ⟨hge, hy.2⟩)
      have hcl := (isClosed_le continuous_const
        (continuous_pbcMap hmap.continuous β)).closure_subset_iff.mpr hall_Ico
      rwa [closure_Ico hlt_u.ne] at hcl
    · exfalso; rw [hc_eq] at hval
      exact not_lt_of_ge (hval ▸ (hcore k).2.2.2.2.2.2.2.1) (lt_of_le_of_ne (hcore k).2.2.1 hd_eq)

private noncomputable def blockMBot (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (βLow : ℝ) : ℝ :=
  let θ := blockTheta g m r K Ktop Lminus Lplus
  sInf (pbcMap g βLow '' upperIcc (K (2 * θ + 1)) (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)))

private noncomputable def blockMTop (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (βLow : ℝ) : ℝ :=
  let τ := blockTau g m r K Ktop Lminus Lplus
  sSup (pbcMap g βLow '' Set.Icc (K (2 * τ)) (K (2 * τ + 1)))

private lemma blockBox_props {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {βLow : ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hβLow : βLow ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus)) :
    let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
    let M_bot := blockMBot g m r K Ktop Lminus Lplus βLow
    let M_top := blockMTop g m r K Ktop Lminus Lplus βLow
    M_bot ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) ∧
    K (2 * θ + 1) < M_top ∧
    (M_top : WithTop ℝ) < equilAt K (2 * (m + r)) Ktop (2 * θ + 2) ∧
    M_top ≤ blockUpperCapReal g m K Ktop ∧
    ∀ γ ∈ Set.Icc βLow (barBeta2 g m r K Ktop Lminus Lplus),
      (γ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) 1 ∧
        ∀ x ∈ Set.Icc (K 0) M_top, pbcMap g γ x ≤ M_top) ∧
      (∀ x ∈ Set.Icc (K (2 * τ + 1)) (K (2 * m + 1)), pbcMap g γ x < K (2 * m + 3)) ∧
      (∀ x ∈ Set.Icc (K (2 * m + 3)) (K (2 * θ + 1)), K (2 * τ + 1) < pbcMap g γ x) ∧
      Set.MapsTo (pbcMap g γ) (Set.Ioc (K 0) M_top) (Set.Ioc (K 0) M_top) ∧
      Set.MapsTo (pbcMap g γ) (Set.Icc M_bot M_top) (Set.Icc M_bot M_top) := by
  dsimp only; set τ := blockTau g m r K Ktop Lminus Lplus
  set θ := blockTheta g m r K Ktop Lminus Lplus
  set M_bot := blockMBot g m r K Ktop Lminus Lplus βLow
  set M_top := blockMTop g m r K Ktop Lminus Lplus βLow
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hτ_le : τ ≤ m := (blockTau_spec h hcirc).1
  obtain ⟨hθ_ge, hθ_lt, _⟩ := blockTheta_spec h hcirc
  change m + 1 ≤ θ at hθ_ge; change θ < m + r at hθ_lt
  have hrem := rem_beta1234_bounds h hcirc
  obtain ⟨hβ0_le, hbar_lt1, hIoo_eq⟩ := hrem.2.2.2.2.2 hwin
  have hβLow_int := hIoo_eq ▸ hβLow
  have hMbot_mem : M_bot ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) :=
    (hrem.2.1 (hasActiveBeta2Window_iff.mp hwin).2.2.2.1).2.2.2 βLow hβLow_int.2
  obtain ⟨hMtop_gt, hMtop_lt⟩ :=
    (hrem.1 (hasActiveBeta2Window_iff.mp hwin).2.1).2.2.2 βLow hβLow_int.1
  have hβLow_b0 : βLow ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_le_of_lt hβ0_le hβLow.1, lt_trans hβLow.2 hbar_lt1⟩
  have hMtop_cap : M_top ≤ blockUpperCapReal g m K Ktop :=
    csSup_le ((Set.nonempty_Icc.mpr (hmap.le_of_le (by omega) (by omega))).image _)
      fun _ ⟨x, hx, he⟩ ↦ he ▸ pbcMap_le_blockUpperCapReal h hβLow_b0
        ⟨le_trans (hmap.le_of_le (Nat.zero_le _) (by omega)) hx.1,
          le_trans hx.2 (hmap.le_of_le (by omega) (by omega))⟩
  change K (2 * θ + 1) < M_top at hMtop_gt
  have hK13_lt_Mtop : K (2 * m + 3) < M_top :=
    lt_of_le_of_lt (hmap.le_of_le (p := 2 * m + 3) (q := 2 * θ + 1) (by omega) (by omega)) hMtop_gt
  refine ⟨hMbot_mem, hMtop_gt, hMtop_lt, hMtop_cap, fun γ hγ ↦ ?_⟩
  have hγ_u : γ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_lt_of_le hβLow.1 hγ.1, lt_of_le_of_lt hγ.2 hbar_lt1⟩
  have hγ_b0 : γ ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_le_of_lt hβ0_le hγ_u.1, hγ_u.2⟩
  have hγ_21 : γ ∈ beta21Set g m r K Ktop Lminus Lplus := (beta21_bounds h hcirc).2.2.2 ▸
    ⟨lt_of_le_of_lt (le_max_left _ _) (underBeta2_def g m r K Ktop Lminus Lplus ▸ hγ_u.1), hγ_u.2⟩
  have hγ_23 : γ ∈ beta23Set g m r K Ktop Lminus Lplus := (beta23_bounds h hcirc).2.2.2 ▸
    ⟨lt_of_le_of_lt (le_max_right _ _) (underBeta2_def g m r K Ktop Lminus Lplus ▸ hγ_u.1), hγ_u.2⟩
  have h21_lt : ∀ x ∈ Set.Icc (K (2 * τ + 1)) (K (2 * m + 1)), pbcMap g γ x < K (2 * m + 3) :=
    fun x hx ↦ lt_of_le_of_lt (le_csSup (pbc_bddA hmap.continuous γ) ⟨x, hx, rfl⟩)
      (mem_beta21Set.mp hγ_21).2.1
  have h23_gt : ∀ x ∈ Set.Icc (K (2 * m + 3)) (K (2 * θ + 1)), K (2 * τ + 1) < pbcMap g γ x :=
    fun x hx ↦ lt_of_lt_of_le (mem_beta23Set.mp hγ_23).2.1
      (csInf_le (pbc_bddB hmap.continuous γ) ⟨x, hx, rfl⟩)
  have heven_τ : ∀ x ∈ Set.Icc (K (2 * τ)) (K (2 * τ + 1)), 0 ≤ g x - x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · linarith [(hmap.isFixedPt_K (by omega : 2 * τ < 2 * (m + r))).eq]
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · linarith [(hmap.isFixedPt_K (by omega : 2 * τ + 1 < 2 * (m + r))).eq]
      · exact hmap.even_sub_nonneg (p := 2 * τ) (by omega) ⟨τ, by ring⟩
          (by rw [segIoo_of_add_one_lt (by omega)]; exact ⟨hgt, hlt⟩)
  have hodd_θ : ∀ x ∈ upperIcc (K (2 * θ + 1)) (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)),
      g x - x ≤ 0 := fun x hx ↦ by
    rw [mem_upperIcc] at hx; rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · linarith [(hmap.isFixedPt_K (by omega : 2 * θ + 1 < 2 * (m + r))).eq]
    · rcases lt_or_eq_of_le hx.2 with hlt | heq_x
      · exact hmap.odd_sub_nonpos (p := 2 * θ + 1) (by omega) ⟨θ, rfl⟩
          (mem_segIoo_iff.mpr ⟨hgt, hlt⟩)
      · rcases lt_or_ge (2 * θ + 2) (2 * (m + r)) with hmr | hmr
        · rw [equilAt_of_lt hmr, WithTop.coe_eq_coe] at heq_x
          linarith [heq_x ▸ (hmap.isFixedPt_K hmr).eq]
        · rw [equilAt_of_ge hmr] at heq_x; linarith [hmap.map_of_Ktop_eq heq_x.symm]
  have hle_Mtop : ∀ x ∈ Set.Icc (K 0) M_top, pbcMap g γ x ≤ M_top := fun x hx ↦ by
    rcases le_or_gt x (K (2 * τ)) with hxτ | hxτ
    · rcases le_or_gt (g x) x with hgx | hgx
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hγ_u.2).le (sub_nonpos.mpr hgx),
          pbcMap_sub_self g γ x, hmap.le_of_le (by omega : 2 * τ ≤ 2 * m + 3) hlt3]
      · have h1 : pbcMap g γ x ≤ pbcMap g βLow x := by
          rw [pbcMap_apply, pbcMap_apply]; nlinarith [hγ.1, hgx]
        have h2 := pbcMap_lt_blockLowerKappa_of_le_two_tau h hcirc hβLow_b0 ⟨hx.1, hxτ⟩
        exact le_trans h1 (lt_of_lt_of_le h2.1 h2.2).le
    · rcases le_or_gt x (K (2 * τ + 1)) with hx1 | hx1
      · have h1 : pbcMap g γ x ≤ pbcMap g βLow x := by
          rw [pbcMap_apply, pbcMap_apply]; nlinarith [hγ.1, heven_τ x ⟨hxτ.le, hx1⟩]
        exact le_trans h1 (le_csSup (pbc_bddA hmap.continuous βLow) ⟨x, ⟨hxτ.le, hx1⟩, rfl⟩)
      · rcases le_or_gt x (K (2 * m + 1)) with hxm1 | hxm1
        · exact (lt_trans (h21_lt x ⟨hx1.le, hxm1⟩) hK13_lt_Mtop).le
        · rcases lt_or_ge x (K (2 * m + 3)) with hxm3 | hxm3
          · exact (lt_trans (h.mapsTo_mid_Ioo hγ_b0 ⟨hxm1, hxm3⟩).2 hK13_lt_Mtop).le
          · rcases le_or_gt x (K (2 * θ + 1)) with hxθ | hxθ
            · rcases eq_or_lt_of_le hxθ with rfl | hxθ_lt
              · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; exact hMtop_gt.le
              · rcases eq_or_lt_of_le hxm3 with rfl | hxm3'
                · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]; exact hK13_lt_Mtop.le
                · have hmθ : 2 * m + 3 < 2 * θ + 1 := by
                    by_contra! hle
                    have := hmap.le_of_le hle hlt3
                    linarith
                  have hsub' : x ∈ upperIoo (K (2 * m + 3))
                      (equilAt K (2 * (m + r)) Ktop (2 * θ + 1)) := by
                    rw [equilAt_of_lt (by omega), upperIoo_coe]; exact ⟨hxm3', hxθ_lt⟩
                  rcases eq_K_or_mem_segIoo_of_subrange hmap hmθ (by omega) hsub' with
                    ⟨p, _, hp2, rfl⟩ | ⟨p, hp1, hp2, hp_seg⟩
                  · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
                    exact le_trans (hmap.le_of_le (p := p) (q := 2 * θ + 1)
                      hp2.le (by omega)) hMtop_gt.le
                  · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
                    · rw [← two_mul] at hp1 hp2 hp_seg
                      rw [segIoo_of_add_one_lt (by omega)] at hp_seg
                      have hm := (step_Ioo_of_mem_iMinusSet h.toAdmissible
                        (h.mem_iMinusSet_of_Ico (i := i) (by omega) (by omega))
                        (h.blockBetaZero_eq ▸ hγ_b0) hp_seg).2
                      exact (lt_of_lt_of_le (lt_of_lt_of_le hm.2
                        (hmap.le_of_le (p := 2 * i + 1) (q := 2 * θ + 1)
                          (by omega) (by omega))) hMtop_gt.le).le
                    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hγ_u.2).le
                        (hmap.odd_sub_nonpos (p := 2 * i + 1) (by omega) ⟨i, rfl⟩ hp_seg),
                        pbcMap_sub_self g γ x, hx.2]
            · have hux : x ∈ upperIcc (K (2 * θ + 1))
                  (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)) := mem_upperIcc.mpr
                ⟨hxθ.le, le_trans (WithTop.coe_le_coe.mpr hx.2) hMtop_lt.le⟩
              linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hγ_u.2).le (hodd_θ x hux),
                pbcMap_sub_self g γ x, hx.2]
  have hmaps_ioc : Set.MapsTo (pbcMap g γ) (Set.Ioc (K 0) M_top) (Set.Ioc (K 0) M_top) :=
    fun x hx ↦ ⟨(mem_upperIoo.mp (h.mapsTo_upperIoo_of_gt_blockBetaZero ⟨hγ_b0.1, hγ_b0.2.le⟩
      (mem_upperIoo.mpr ⟨hx.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2)
        (lt_of_lt_of_le hMtop_lt (by
          have := hmap.monotone_equilAt (show 2 * θ + 2 ≤ 2 * (m + r) by omega)
          rwa [equilAt_of_ge le_rfl] at this))⟩))).1, hle_Mtop x ⟨hx.1.le, hx.2⟩⟩
  have hge_Mbot : ∀ x ∈ Set.Icc M_bot M_top, M_bot ≤ pbcMap g γ x := fun x hx ↦ by
    rcases le_or_gt x (K (2 * τ + 1)) with hx1 | hx1
    · linarith [mul_nonneg (sub_pos.mpr hγ_u.2).le
        (heven_τ x ⟨le_trans hMbot_mem.1.le hx.1, hx1⟩), pbcMap_sub_self g γ x, hx.1]
    · rcases le_or_gt x (K (2 * m + 1)) with hxm1 | hxm1
      · rcases eq_or_lt_of_le hxm1 with rfl | hxm1_lt
        · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
          exact le_trans hMbot_mem.2.le
            (hmap.le_of_le (p := 2 * τ + 1) (q := 2 * m + 1) (by omega) (by omega))
        · have hτm : 2 * τ + 1 < 2 * m + 1 := by
            by_contra! hle
            have := hmap.le_of_le hle (by omega : 2 * τ + 1 < 2 * (m + r))
            linarith
          have hsub' : x ∈ upperIoo (K (2 * τ + 1))
              (equilAt K (2 * (m + r)) Ktop (2 * m + 1)) := by
            rw [equilAt_of_lt (by omega), upperIoo_coe]; exact ⟨hx1, hxm1_lt⟩
          rcases eq_K_or_mem_segIoo_of_subrange hmap hτm (by omega) hsub' with
            ⟨p, hp1, _, rfl⟩ | ⟨p, hp1, _, hp_seg⟩
          · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
            exact le_trans hMbot_mem.2.le (hmap.le_of_le hp1.le (by omega))
          · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · linarith [mul_nonneg (sub_pos.mpr hγ_u.2).le
                (hmap.even_sub_nonneg (p := i + i) (by omega) ⟨i, by ring⟩ hp_seg),
                pbcMap_sub_self g γ x, hMbot_mem.2,
                hmap.le_of_le (p := 2 * τ + 1) (q := i + i) (by omega) (by omega)]
            · have hm := (step_segIoo_of_mem_iPlusSet h.toAdmissible
                (h.mem_iPlusSet_of_le (i := i) (by omega)) (h.blockBetaZero_eq ▸ hγ_b0) hp_seg).2
              exact le_trans hMbot_mem.2.le (le_trans (hmap.le_of_le hp1 (by omega))
                (mem_segIoo_iff.mp hm).1.le)
      · rcases lt_or_ge x (K (2 * m + 3)) with hxm3 | hxm3
        · have hm := h.mapsTo_mid_Ioo hγ_b0 ⟨hxm1, hxm3⟩
          exact le_trans hMbot_mem.2.le (le_trans (hmap.le_of_le (p := 2 * τ + 1)
            (q := 2 * m + 1) (by omega) (by omega)) hm.1.le)
        · rcases le_or_gt x (K (2 * θ + 1)) with hxθ | hxθ
          · exact le_trans hMbot_mem.2.le (h23_gt x ⟨hxm3, hxθ⟩).le
          · have hux : x ∈ upperIcc (K (2 * θ + 1))
                (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)) := mem_upperIcc.mpr
              ⟨hxθ.le, le_trans (WithTop.coe_le_coe.mpr hx.2) hMtop_lt.le⟩
            have h1 : pbcMap g βLow x ≤ pbcMap g γ x := by
              rw [pbcMap_apply, pbcMap_apply]; nlinarith [hγ.1, hodd_θ x hux]
            obtain ⟨_, _, _, hR_eq⟩ := sInf_upperIcc_blockTheta_eq h hcirc
            have hbdd := (hR_eq βLow ⟨hβLow_b0.1.le, hβLow_b0.2.le⟩).1
            exact le_trans (csInf_le hbdd ⟨x, hux, rfl⟩) h1
  exact ⟨⟨hγ_u, hle_Mtop⟩, h21_lt, h23_gt, hmaps_ioc, fun x hx ↦ ⟨hge_Mbot x hx, hle_Mtop x
    ⟨le_trans (hmap.le_of_le (Nat.zero_le _) (by omega)) (le_trans hMbot_mem.1.le hx.1), hx.2⟩⟩⟩

private lemma det_absorption_or_tendsto_of_stochBlock {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {βLow αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hβLow : βLow ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus))
    (hαTop : αTop ∈ Set.Ico βLow (barBeta2 g m r K Ktop Lminus Lplus))
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc βLow αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ upperIoo (K 0) Ktop) :
    (∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Tendsto x atTop (nhds (K j))) ∨
    (∃ M : ℕ, ∀ n ≥ M,
      x n ∈ Set.Icc (blockMBot g m r K Ktop Lminus Lplus βLow)
        (blockMTop g m r K Ktop Lminus Lplus βLow)) := by
  have hblk := h.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  have hlt3 := hblk.two_m_add_three_lt; have hτ_le := (blockTau_spec hblk hcirc).1
  obtain ⟨hθ_ge, hθ_lt, _⟩ := blockTheta_spec hblk hcirc
  obtain ⟨hMbot_mem, hMtop_gt, _, _, hbox⟩ := blockBox_props hblk hcirc hwin hβLow
  have hrem := (rem_beta1234_bounds hblk hcirc).2.2.2.2.2 hwin
  have hβLow_b0 : βLow ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_le_of_lt hrem.1 hβLow.1, lt_trans hβLow.2 hrem.2.1⟩
  have hαTop_lt1 : αTop < 1 := lt_trans hαTop.2 hrem.2.1
  have hx_dom : ∀ n : ℕ, x n ∈ upperIoo (K 0) Ktop := fun n ↦ Nat.rec hx0 (fun n ih ↦ by
    rw [hx.step_eq_pbcMap n]
    exact hblk.mapsTo_upperIoo_of_gt_blockBetaZero
      ⟨lt_of_lt_of_le hβLow_b0.1 (hαSeq n).1, (lt_of_le_of_lt (hαSeq n).2 hαTop_lt1).le⟩ ih) n
  by_cases hle_Mtop : ∃ N₀ : ℕ, x N₀ ≤ blockMTop g m r K Ktop Lminus Lplus βLow
  · obtain ⟨N₀, hN₀⟩ := hle_Mtop
    have hstay_ioc : ∀ k : ℕ, x (k + N₀) ∈ Set.Ioc (K 0)
        (blockMTop g m r K Ktop Lminus Lplus βLow) := fun k ↦ by
      induction k with
      | zero => exact ⟨by simpa using (mem_upperIoo.mp (hx_dom N₀)).1, by simpa using hN₀⟩
      | succ k ih =>
        rw [Nat.add_right_comm k 1 N₀, hx.step_eq_pbcMap (k + N₀)]
        exact (hbox (αSeq (k + N₀)) ⟨(hαSeq _).1, le_trans (hαSeq _).2 hαTop.2.le⟩).2.2.2.1 ih
    by_cases hex_ge : ∃ N₁ : ℕ, N₀ ≤ N₁ ∧
        blockMBot g m r K Ktop Lminus Lplus βLow ≤ x N₁
    · obtain ⟨N₁, hN01, hN₁⟩ := hex_ge
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN01
      have hinv : ∀ t : ℕ, x (t + (N₀ + k)) ∈ Set.Icc
          (blockMBot g m r K Ktop Lminus Lplus βLow)
          (blockMTop g m r K Ktop Lminus Lplus βLow) := fun t ↦ by
        induction t with
        | zero => exact ⟨by simpa using hN₁, by simpa [Nat.add_comm] using (hstay_ioc k).2⟩
        | succ t ih =>
          rw [Nat.add_right_comm t 1 (N₀ + k), hx.step_eq_pbcMap (t + (N₀ + k))]
          exact (hbox (αSeq _) ⟨(hαSeq _).1, le_trans (hαSeq _).2 hαTop.2.le⟩).2.2.2.2 ih
      exact Or.inr ⟨N₀ + k, fun n hn ↦ by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn; simpa [Nat.add_comm] using hinv t⟩
    · push Not at hex_ge
      obtain ⟨j, hj0, hj_lt, hlim⟩ := tendsto_grid_of_forall_mem_left_wing h hβLow_b0 hαTop_lt1
        (fun k ↦ hαSeq (k + N₀)) (hx.shift N₀) fun k ↦ ⟨(hstay_ioc k).1,
          (lt_trans (hex_ge (k + N₀) (Nat.le_add_left N₀ k))
            (lt_of_lt_of_le hMbot_mem.2 (hmap.le_of_le (p := 2 * (blockTau g m r K Ktop Lminus
              Lplus) + 1) (q := 2 * m + 1) (by omega) (by omega)))).le⟩
      exact Or.inl ⟨j, hj0, hj_lt, (Filter.tendsto_add_atTop_iff_nat N₀).mp hlim⟩
  · push Not at hle_Mtop
    refine Or.inl (tendsto_grid_of_forall_mem_right_wing h hβLow_b0 hαTop_lt1 hαSeq hx fun n ↦ ?_)
    exact mem_upperIco.mpr
      ⟨(lt_of_le_of_lt (le_trans (hmap.le_of_le (p := 2 * m + 3)
        (q := 2 * (blockTheta g m r K Ktop Lminus Lplus) + 1) (by omega) (by omega)) hMtop_gt.le)
        (hle_Mtop n)).le, (mem_upperIoo.mp (hx_dom n)).2⟩

private lemma det_burst_tendsto_of_stochBlock {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {βLow αStar αTop : ℝ}
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hβLow : βLow ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus))
    (hαStar : αStar ∈ Set.Ico βLow (barBeta2 g m r K Ktop Lminus Lplus))
    (hfin : blockKZero g m K Ktop αStar < ⊤)
    (hαTop : αTop ∈ Set.Ico αStar (barBeta2 g m r K Ktop Lminus Lplus)) :
    ∃ (J : ℕ) (aTrap bTrap : ℝ),
      (∀ {γSeq y : ℕ → ℝ}, (∀ n : ℕ, γSeq n ∈ Set.Icc αStar αTop) →
        IsPBCSolution g γSeq y →
        y 0 ∈ Set.Icc (blockMBot g m r K Ktop Lminus Lplus βLow)
          (blockMTop g m r K Ktop Lminus Lplus βLow) →
        ∃ j ≤ J, y j ∈ Set.Icc aTrap bTrap) ∧
      (∀ {γSeq z : ℕ → ℝ}, (∀ n : ℕ, γSeq n ∈ Set.Icc βLow αTop) →
        IsPBCSolution g γSeq z → z 0 ∈ Set.Icc aTrap bTrap →
        ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Tendsto z atTop (nhds (K j))) := by
  have hblk := h.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  have hlt3 := hblk.two_m_add_three_lt
  set τ := blockTau g m r K Ktop Lminus Lplus; set θ := blockTheta g m r K Ktop Lminus Lplus
  have hτ_le : τ ≤ m := (blockTau_spec hblk hcirc).1
  obtain ⟨hθ_ge, hθ_lt, _⟩ := blockTheta_spec hblk hcirc
  change m + 1 ≤ θ at hθ_ge; change θ < m + r at hθ_lt
  set M_bot := blockMBot g m r K Ktop Lminus Lplus βLow
  set M_top := blockMTop g m r K Ktop Lminus Lplus βLow
  obtain ⟨hMbot_mem, hMtop_gt, hMtop_lt, hMtop_cap, hbox⟩ := blockBox_props hblk hcirc hwin hβLow
  change M_bot ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) at hMbot_mem
  have hrem := (rem_beta1234_bounds hblk hcirc).2.2.2.2.2 hwin
  have hβLow_b0 : βLow ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_le_of_lt hrem.1 hβLow.1, lt_trans hβLow.2 hrem.2.1⟩
  have hαStar_b0 : αStar ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_lt_of_le hβLow_b0.1 hαStar.1, lt_trans hαStar.2 hrem.2.1⟩
  have hαTop_lt1 : αTop < 1 := lt_trans hαTop.2 hrem.2.1
  have h1αTop : 0 < 1 - αTop := sub_pos.mpr hαTop_lt1
  have hKτ13 : K (2 * τ + 1) < K (2 * m + 3) := hmap.lt_of_lt (by omega) hlt3
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp (hmap.continuous.continuousAt
    (x := K (2 * τ + 1))) (K (2 * m + 3) - K (2 * τ + 1)) (sub_pos.mpr hKτ13)
  let η₁ := min (δ₁ / 2) ((K (2 * τ + 1) - M_bot) / 2)
  have hη₁ : 0 < η₁ := lt_min (by linarith) (by linarith [hMbot_mem.2])
  let aTrap := K (2 * τ + 1) - η₁
  have ha_gt : M_bot < aTrap := by
    dsimp [aTrap, η₁]; linarith [min_le_right (δ₁ / 2) ((K (2 * τ + 1) - M_bot) / 2)]
  have ha_lt : aTrap < K (2 * τ + 1) := by dsimp [aTrap]; linarith
  have hg_a : ∀ x ∈ Set.Icc aTrap (K (2 * τ + 1)), g x < K (2 * m + 3) := fun x hx ↦ by
    have hdist : dist x (K (2 * τ + 1)) < δ₁ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1, min_le_left (δ₁ / 2) ((K (2 * τ + 1) - M_bot) / 2)]
    have hfixτ : g (K (2 * τ + 1)) = K (2 * τ + 1) := (hmap.isFixedPt_K (by omega)).eq
    have hbd := hball₁ hdist
    rw [hfixτ, Real.dist_eq, abs_lt] at hbd
    linarith [hbd.2]
  have hK1θ : K (2 * m + 1) < K (2 * θ + 1) := hmap.lt_of_lt (by omega) (by omega)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp (hmap.continuous.continuousAt
    (x := K (2 * θ + 1))) (K (2 * θ + 1) - K (2 * m + 1)) (sub_pos.mpr hK1θ)
  let η₂ := min (δ₂ / 2) ((M_top - K (2 * θ + 1)) / 2)
  have hη₂ : 0 < η₂ := lt_min (by linarith) (by linarith [hMtop_gt])
  let bTrap := K (2 * θ + 1) + η₂
  have hb_gt : K (2 * θ + 1) < bTrap := by dsimp [bTrap]; linarith
  have hb_lt : bTrap < M_top := by
    dsimp [bTrap, η₂]; linarith [min_le_right (δ₂ / 2) ((M_top - K (2 * θ + 1)) / 2)]
  have hg_b : ∀ x ∈ Set.Icc (K (2 * θ + 1)) bTrap, K (2 * m + 1) < g x := fun x hx ↦ by
    have hdist : dist x (K (2 * θ + 1)) < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2, min_le_left (δ₂ / 2) ((M_top - K (2 * θ + 1)) / 2)]
    have hfixθ : g (K (2 * θ + 1)) = K (2 * θ + 1) := (hmap.isFixedPt_K (by omega)).eq
    have hbd := hball₂ hdist
    rw [hfixθ, Real.dist_eq, abs_lt] at hbd
    linarith [hbd.1]
  have hTrap_inv : ∀ γ ∈ Set.Icc βLow (barBeta2 g m r K Ktop Lminus Lplus),
      Set.MapsTo (pbcMap g γ) (Set.Icc aTrap bTrap) (Set.Icc aTrap bTrap) ∧
      (∀ x ∈ Set.Icc aTrap (K (2 * m + 1)), pbcMap g γ x < K (2 * m + 3)) := fun γ hγ ↦ by
    obtain ⟨⟨hγ_u, _⟩, h21_lt, _, _⟩ := hbox γ hγ
    have hγ_pos : 0 < γ := lt_trans hblk.blockBetaZero_mem_Ioo.1 (lt_of_le_of_lt hrem.1 hγ_u.1)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases le_or_gt x (K (2 * τ + 1)) with hx1 | hx1
      · rcases eq_or_lt_of_le hx1 with rfl | hx1'
        · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
          exact ⟨ha_lt.le, le_trans (hmap.le_of_le (p := 2 * τ + 1) (q := 2 * θ + 1)
            (by omega) (by omega)) hb_gt.le⟩
        · have hseg' : x ∈ segIoo K (2 * (m + r)) Ktop (2 * τ) := by
            rw [segIoo_of_add_one_lt (by omega)]
            exact ⟨lt_trans hMbot_mem.1 (lt_of_lt_of_le ha_gt hx.1), hx1'⟩
          have hgx := (h.even_sub_pos (p := 2 * τ) (by omega) ⟨τ, by ring⟩ hseg').le
          have hge : aTrap ≤ pbcMap g γ x := by
            linarith [mul_nonneg (sub_pos.mpr hγ_u.2).le hgx, pbcMap_sub_self g γ x, hx.1]
          have hlt_b : pbcMap g γ x < K (2 * m + 3) := by
            rw [pbcMap_apply]; nlinarith [hg_a x ⟨hx.1, hx1⟩, hγ_u.2, hKτ13]
          exact ⟨hge, le_trans hlt_b.le (le_trans (hmap.le_of_le (p := 2 * m + 3)
            (q := 2 * θ + 1) (by omega) (by omega)) hb_gt.le)⟩
      · rcases lt_or_ge x (K (2 * θ + 1)) with hxθ | hxθ
        · have hm := mapsTo_innerTrap_Ioo hblk hcirc hγ_u ⟨hx1, hxθ⟩
          exact ⟨(lt_trans ha_lt hm.1).le, (lt_trans hm.2 hb_gt).le⟩
        · rcases eq_or_lt_of_le hxθ with rfl | hxθ'
          · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
            exact ⟨(lt_trans ha_lt (hmap.lt_of_lt (p := 2 * τ + 1) (q := 2 * θ + 1)
              (by omega) (by omega))).le, hb_gt.le⟩
          · have hux' : x ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) :=
              mem_segIoo_iff.mpr ⟨hxθ',
                lt_of_le_of_lt (WithTop.coe_le_coe.mpr (le_trans hx.2 hb_lt.le)) hMtop_lt⟩
            have hgx := (h.odd_sub_neg (p := 2 * θ + 1) (by omega) ⟨θ, rfl⟩ hux').le
            have hle : pbcMap g γ x ≤ bTrap := by
              linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hγ_u.2).le hgx,
                pbcMap_sub_self g γ x, hx.2]
            have hgt_a : K (2 * m + 1) < pbcMap g γ x := by
              rw [pbcMap_apply]; nlinarith [hg_b x ⟨hxθ, hx.2⟩, hγ_u.2, hK1θ]
            exact ⟨(lt_trans ha_lt (lt_of_le_of_lt (hmap.le_of_le (p := 2 * τ + 1)
              (q := 2 * m + 1) (by omega) (by omega)) hgt_a)).le, hle⟩
    · rcases le_or_gt x (K (2 * τ + 1)) with hx1 | hx1
      · rw [pbcMap_apply]; nlinarith [hg_a x ⟨hx.1, hx1⟩, hγ_u.2, hKτ13]
      · exact h21_lt x ⟨hx1.le, hx.2⟩
  let f₁ : ℝ → ℝ := fun x ↦ (1 - αTop) * (g x - x)
  have hf₁ : Continuous f₁ := continuous_const.mul (hmap.continuous.sub continuous_id)
  obtain ⟨x₁, hx₁, hx₁_eq⟩ :=
    (isCompact_Icc.image hf₁).sInf_mem ((Set.nonempty_Icc.mpr ha_gt.le).image f₁)
  set Δ₁ := sInf (f₁ '' Set.Icc M_bot aTrap)
  have hdisp₁ : ∀ x ∈ Set.Icc M_bot aTrap, 0 < g x - x := fun x hx ↦
    h.even_sub_pos (p := 2 * τ) (by omega) ⟨τ, by ring⟩ (by
      rw [segIoo_of_add_one_lt (by omega)]
      exact ⟨lt_of_lt_of_le hMbot_mem.1 hx.1, lt_of_le_of_lt hx.2 ha_lt⟩)
  have hΔ₁_pos : 0 < Δ₁ := by rw [← hx₁_eq]; exact mul_pos h1αTop (hdisp₁ x₁ hx₁)
  have hΔ₁_le : ∀ x ∈ Set.Icc M_bot aTrap, ∀ γ ∈ Set.Icc αStar αTop, Δ₁ ≤ pbcMap g γ x - x :=
    fun x hx γ hγ ↦ by
      have hf₁_le : Δ₁ ≤ f₁ x :=
        csInf_le (isCompact_Icc.image hf₁).bddBelow (Set.mem_image_of_mem f₁ hx)
      linarith [pbcMap_sub_self g γ x,
        mul_le_mul_of_nonneg_right (by linarith [hγ.2] : 1 - αTop ≤ 1 - γ) (hdisp₁ x hx).le]
  let f₂ : ℝ → ℝ := fun x ↦ (1 - αTop) * (x - g x)
  have hf₂ : Continuous f₂ := continuous_const.mul (continuous_id.sub hmap.continuous)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ :=
    (isCompact_Icc.image hf₂).sInf_mem ((Set.nonempty_Icc.mpr hb_lt.le).image f₂)
  set Δ₂ := sInf (f₂ '' Set.Icc bTrap M_top)
  have hdisp₂ : ∀ x ∈ Set.Icc bTrap M_top, 0 < x - g x := fun x hx ↦ by
    have hux : x ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) := mem_segIoo_iff.mpr
      ⟨lt_of_lt_of_le hb_gt hx.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) hMtop_lt⟩
    linarith [h.odd_sub_neg (p := 2 * θ + 1) (by omega) ⟨θ, rfl⟩ hux]
  have hΔ₂_pos : 0 < Δ₂ := by rw [← hx₂_eq]; exact mul_pos h1αTop (hdisp₂ x₂ hx₂)
  have hΔ₂_le : ∀ x ∈ Set.Icc bTrap M_top, ∀ γ ∈ Set.Icc αStar αTop, Δ₂ ≤ x - pbcMap g γ x :=
    fun x hx γ hγ ↦ by
      have hf₂_le : Δ₂ ≤ f₂ x :=
        csInf_le (isCompact_Icc.image hf₂).bddBelow (Set.mem_image_of_mem f₂ hx)
      linarith [pbcMap_sub_self g γ x,
        mul_le_mul_of_nonneg_right (by linarith [hγ.2] : 1 - αTop ≤ 1 - γ) (hdisp₂ x hx).le]
  obtain ⟨N₁, hN₁_exit⟩ := exists_first_exit_Icc_of_step_ge (a := M_bot) (b := aTrap) hΔ₁_pos
  obtain ⟨N₂, hN₂_exit⟩ := exists_first_exit_Icc_of_step_ge (a := -M_top) (b := -bTrap) hΔ₂_pos
  have hinv_box : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y → y 0 ∈ Set.Icc M_bot M_top → ∀ n, y n ∈ Set.Icc M_bot M_top := by
    intro γSeq y hγ hy hy0 n
    exact Nat.rec hy0 (fun n ihn ↦ hy.step_eq_pbcMap n ▸ (hbox (γSeq n)
      ⟨le_trans hαStar.1 (hγ n).1, le_trans (hγ n).2 hαTop.2.le⟩).2.2.2.2 ihn) n
  have hexit_L : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y → y 0 ∈ Set.Icc M_bot M_top →
      ∃ i₀ ≤ N₁, aTrap < y i₀ ∧ (∀ j < i₀, y j ∈ Set.Icc M_bot aTrap) ∧
        (0 < i₀ → y 0 ≤ y (i₀ - 1) ∧ y i₀ ≤ pbcMap g αStar (y (i₀ - 1))) := by
    intro γSeq y hγ hy hy0
    have hgm := hinv_box hγ hy hy0
    obtain ⟨i₀, hi₀_le, hi₀_not, hj_mem⟩ := hN₁_exit y fun i _ hi ↦ by
      rw [hy.step_eq_pbcMap i]; linarith [hΔ₁_le (y i) hi (γSeq i) (hγ i)]
    refine ⟨i₀, hi₀_le, not_le.mp fun hle ↦ hi₀_not ⟨(hgm i₀).1, hle⟩, hj_mem, fun hi₀_pos ↦ ?_⟩
    have hmono : ∀ j < i₀, y 0 ≤ y j := fun j hj ↦ by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have hj' : j < i₀ := Nat.lt_of_succ_lt hj
        have hstep : y j + Δ₁ ≤ y (j + 1) := by
          rw [hy.step_eq_pbcMap j]; linarith [hΔ₁_le (y j) (hj_mem j hj') (γSeq j) (hγ j)]
        linarith [ih hj', hΔ₁_pos]
    have hprev := hj_mem (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos)
    have hid : pbcMap g αStar (y (i₀ - 1)) - pbcMap g (γSeq (i₀ - 1)) (y (i₀ - 1)) =
        (γSeq (i₀ - 1) - αStar) * (g (y (i₀ - 1)) - y (i₀ - 1)) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    have hstep := hy.step_eq_pbcMap (i₀ - 1); rw [Nat.sub_add_cancel hi₀_pos] at hstep
    exact ⟨hmono (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos),
      by linarith [mul_nonneg (sub_nonneg.mpr (hγ (i₀ - 1)).1) (hdisp₁ _ hprev).le]⟩
  have hexit_R : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y → y 0 ∈ Set.Icc M_bot M_top →
      ∃ j₀ ≤ N₂, y j₀ < bTrap ∧ (∀ j < j₀, y j ∈ Set.Icc bTrap M_top) ∧
        (0 < j₀ → y (j₀ - 1) ≤ y 0 ∧ pbcMap g αStar (y (j₀ - 1)) ≤ y j₀) := by
    intro γSeq y hγ hy hy0
    have hgm := hinv_box hγ hy hy0
    obtain ⟨j₀, hj₀_le, hj₀_not, hj_mem⟩ := hN₂_exit (fun n ↦ -y n) fun i _ hi ↦ by
      have hi' : y i ∈ Set.Icc bTrap M_top := ⟨by linarith [hi.2], by linarith [hi.1]⟩
      rw [hy.step_eq_pbcMap i]; linarith [hΔ₂_le (y i) hi' (γSeq i) (hγ i)]
    have hj_mem' : ∀ j < j₀, y j ∈ Set.Icc bTrap M_top := fun j hj ↦
      ⟨by linarith [(hj_mem j hj).2], by linarith [(hj_mem j hj).1]⟩
    refine ⟨j₀, hj₀_le, not_le.mp fun hge ↦ hj₀_not ⟨by linarith [(hgm j₀).2], by linarith⟩,
      hj_mem', fun hj₀_pos ↦ ?_⟩
    have hant : ∀ j < j₀, y j ≤ y 0 := fun j hj ↦ by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have hj' : j < j₀ := Nat.lt_of_succ_lt hj
        have hstep : Δ₂ ≤ y j - y (j + 1) := by
          rw [hy.step_eq_pbcMap j]; linarith [hΔ₂_le (y j) (hj_mem' j hj') (γSeq j) (hγ j)]
        linarith [ih hj', hΔ₂_pos]
    have hprev := hj_mem' (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos)
    have hid : pbcMap g (γSeq (j₀ - 1)) (y (j₀ - 1)) - pbcMap g αStar (y (j₀ - 1)) =
        (γSeq (j₀ - 1) - αStar) * (y (j₀ - 1) - g (y (j₀ - 1))) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    have hstep := hy.step_eq_pbcMap (j₀ - 1); rw [Nat.sub_add_cancel hj₀_pos] at hstep
    exact ⟨hant (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos),
      by linarith [mul_nonneg (sub_nonneg.mpr (hγ (j₀ - 1)).1) (hdisp₂ _ hprev).le]⟩
  have hstage : ∀ k : ℕ, ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
      IsPBCSolution g γSeq y →
      y 0 ∈ Set.Icc (max M_bot (blockDSeq g m K Ktop αStar k))
        (min M_top (blockCSeq g m K Ktop αStar k)) →
      ∃ n ≤ k * (N₁ + N₂), y n ∈ Set.Icc aTrap bTrap := by
    intro k; induction k with
    | zero =>
      intro γSeq y _ _ hy0
      rw [blockDSeq_zero, blockCSeq_zero] at hy0
      exact ⟨0, Nat.zero_le _, le_trans (le_trans ha_lt.le (hmap.le_of_le (by omega) (by omega)))
          (le_trans (le_max_right _ _) hy0.1),
        le_trans hy0.2 (le_trans (min_le_right _ _) (le_trans (hmap.le_of_le (by omega) (by omega))
          hb_gt.le))⟩
    | succ k ih =>
      have hcorek := blockDCSeq_core hblk αStar k
      have hcorek1 := blockDCSeq_core hblk αStar (k + 1)
      have hhalf : ∀ {γSeq y : ℕ → ℝ}, (∀ n, γSeq n ∈ Set.Icc αStar αTop) →
          IsPBCSolution g γSeq y →
          y 0 ∈ Set.Icc (max M_bot (blockDSeq g m K Ktop αStar (k + 1)))
            (min M_top (blockCSeq g m K Ktop αStar k)) →
          ∃ n ≤ N₁ + k * (N₁ + N₂), y n ∈ Set.Icc aTrap bTrap := by
        intro γSeq y hγ hy hy0
        have hy0_box : y 0 ∈ Set.Icc M_bot M_top :=
          ⟨le_trans (le_max_left _ _) hy0.1, le_trans hy0.2 (min_le_left _ _)⟩
        have hgm := hinv_box hγ hy hy0_box
        obtain ⟨i₀, hi₀_le, ha_yi₀, hj_mem, hpos_fn⟩ := hexit_L hγ hy hy0_box
        have hyi₀_le : y i₀ ≤ min M_top (blockCSeq g m K Ktop αStar k) := by
          rcases Nat.eq_zero_or_pos i₀ with rfl | hi₀_pos
          · exact hy0.2
          · obtain ⟨h0_le, hle_pbc⟩ := hpos_fn hi₀_pos
            have hprev_Icc : y (i₀ - 1) ∈
                Set.Icc (blockDSeq g m K Ktop αStar (k + 1)) (K (2 * m + 1)) :=
              ⟨le_trans (le_max_right _ _) (le_trans hy0.1 h0_le),
                le_trans (hj_mem (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos)).2
                  (le_trans ha_lt.le (hmap.le_of_le (by omega) (by omega)))⟩
            exact le_min (hgm i₀).2 (le_trans hle_pbc (hcorek.2.2.2.2.2.2.2.2.1 _ hprev_Icc))
        rcases le_or_gt (y i₀) bTrap with hle_b | hgt_b
        · exact ⟨i₀, le_trans hi₀_le (Nat.le_add_right _ _), ha_yi₀.le, hle_b⟩
        · have hmem_Bk : y i₀ ∈ Set.Icc (max M_bot (blockDSeq g m K Ktop αStar k))
              (min M_top (blockCSeq g m K Ktop αStar k)) :=
            ⟨max_le (hgm i₀).1 (le_trans hcorek.2.1 (le_trans
              (hmap.lt_of_lt (by omega) (by omega)).le (le_trans hb_gt.le hgt_b.le))), hyi₀_le⟩
          obtain ⟨n', hn'_le, hn'_mem⟩ :=
            ih (fun n ↦ hγ (n + i₀)) (hy.shift i₀) (by simpa using hmem_Bk)
          exact ⟨n' + i₀, by omega, hn'_mem⟩
      intro γSeq y hγ hy hy0
      have hy0_box : y 0 ∈ Set.Icc M_bot M_top :=
        ⟨le_trans (le_max_left _ _) hy0.1, le_trans hy0.2 (min_le_left _ _)⟩
      have hgm := hinv_box hγ hy hy0_box
      obtain ⟨j₀, hj₀_le, hyj₀_b, hj_mem, hpos_fn⟩ := hexit_R hγ hy hy0_box
      have hyj₀_ge : max M_bot (blockDSeq g m K Ktop αStar (k + 1)) ≤ y j₀ := by
        rcases Nat.eq_zero_or_pos j₀ with rfl | hj₀_pos
        · exact hy0.1
        · obtain ⟨hle_0, hpbc_le⟩ := hpos_fn hj₀_pos
          have hprev_Icc : y (j₀ - 1) ∈
              Set.Icc (K (2 * m + 3)) (blockCSeq g m K Ktop αStar (k + 1)) :=
            ⟨le_trans (le_trans (hmap.le_of_le (by omega) (by omega)) hb_gt.le)
                (hj_mem (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos)).1,
              le_trans hle_0 (le_trans hy0.2 (min_le_right _ _))⟩
          exact max_le (hgm j₀).1 (le_trans (hcorek1.2.2.2.2.2.2.2.2.2.1 _ hprev_Icc) hpbc_le)
      rcases le_or_gt aTrap (y j₀) with hge_a | hlt_a
      · exact ⟨j₀, by rw [Nat.succ_mul]; omega, hge_a, hyj₀_b.le⟩
      · have hmem_half : y j₀ ∈ Set.Icc (max M_bot (blockDSeq g m K Ktop αStar (k + 1)))
            (min M_top (blockCSeq g m K Ktop αStar k)) :=
          ⟨hyj₀_ge, le_min (hgm j₀).2 (le_trans hlt_a.le (le_trans ha_lt.le
            (le_trans (hmap.lt_of_lt (by omega) hlt3).le hcorek.2.2.2.1)))⟩
        obtain ⟨n', hn'_le, hn'_mem⟩ :=
          hhalf (fun n ↦ hγ (n + j₀)) (hy.shift j₀) (by simpa using hmem_half)
        exact ⟨n' + j₀, by rw [Nat.succ_mul]; omega, hn'_mem⟩
  obtain ⟨k₀, hstop⟩ := exists_blockStop_dichotomy hblk hcirc hfin
  refine ⟨(k₀ + 2) * (N₁ + N₂), aTrap, bTrap, ?_, ?_⟩
  · intro γSeq y hγ hy hy0
    have hgm := hinv_box hγ hy hy0
    have hcorek := blockDCSeq_core hblk αStar k₀
    rcases hstop with hleft_stop | hright_stop
    · obtain ⟨j₀, hj₀_le, hyj₀_b, _, _⟩ := hexit_R hγ hy hy0
      rcases le_or_gt aTrap (y j₀) with hge_a | hlt_a
      · have hle_J : j₀ ≤ (k₀ + 2) * (N₁ + N₂) := by
          rw [show (k₀ + 2) * (N₁ + N₂) = (k₀ + 1) * (N₁ + N₂) + (N₁ + N₂) by ring]; omega
        exact ⟨j₀, hle_J, hge_a, hyj₀_b.le⟩
      · obtain ⟨i₀, hi₀_le, ha_zi₀, hj_mem, hpos_fn⟩ :=
          hexit_L (fun n ↦ hγ (n + j₀)) (hy.shift j₀) (by simpa using hgm j₀)
        have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0] at ha_zi₀; exact not_lt_of_ge hlt_a.le (by simpa using ha_zi₀)
        obtain ⟨_, hle_pbc⟩ := hpos_fn hi₀_pos
        have hprev := hj_mem (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.one_pos)
        have hle_ck : y (i₀ + j₀) ≤ blockCSeq g m K Ktop αStar k₀ :=
          le_trans (by simpa using hle_pbc) (hleft_stop _ ⟨le_trans (hmap.le_of_le (Nat.zero_le _)
            (by omega)) (le_trans hMbot_mem.1.le hprev.1), le_trans hprev.2 (le_trans ha_lt.le
            (hmap.le_of_le (by omega) (by omega)))⟩)
        rcases le_or_gt (y (i₀ + j₀)) bTrap with hle_b | hgt_b
        · have hle_J : i₀ + j₀ ≤ (k₀ + 2) * (N₁ + N₂) := by
            rw [show (k₀ + 2) * (N₁ + N₂) = (k₀ + 1) * (N₁ + N₂) + (N₁ + N₂) by ring]; omega
          exact ⟨i₀ + j₀, hle_J, by simpa using ha_zi₀.le, hle_b⟩
        · have hmem_Bk : y (i₀ + j₀) ∈ Set.Icc (max M_bot (blockDSeq g m K Ktop αStar k₀))
              (min M_top (blockCSeq g m K Ktop αStar k₀)) :=
            ⟨max_le (hgm (i₀ + j₀)).1 (le_trans hcorek.2.1 (le_trans
              (hmap.lt_of_lt (by omega) (by omega)).le (le_trans hb_gt.le hgt_b.le))),
              le_min (hgm (i₀ + j₀)).2 hle_ck⟩
          obtain ⟨n', hn'_le, hn'_mem⟩ := hstage k₀ (fun n ↦ hγ (n + (i₀ + j₀)))
            (hy.shift (i₀ + j₀)) (by simpa using hmem_Bk)
          have hle_J : n' + (i₀ + j₀) ≤ (k₀ + 2) * (N₁ + N₂) := by
            rw [show (k₀ + 2) * (N₁ + N₂) = k₀ * (N₁ + N₂) + 2 * (N₁ + N₂) by ring]; omega
          exact ⟨n' + (i₀ + j₀), hle_J, hn'_mem⟩
    · obtain ⟨i₀, hi₀_le, ha_yi₀, _, _⟩ := hexit_L hγ hy hy0
      rcases le_or_gt (y i₀) bTrap with hle_b | hgt_b
      · have hle_J : i₀ ≤ (k₀ + 2) * (N₁ + N₂) := by
          rw [show (k₀ + 2) * (N₁ + N₂) = (k₀ + 1) * (N₁ + N₂) + (N₁ + N₂) by ring]; omega
        exact ⟨i₀, hle_J, ha_yi₀.le, hle_b⟩
      · obtain ⟨j₀, hj₀_le, hzj₀_b, hj_mem, hpos_fn⟩ :=
          hexit_R (fun n ↦ hγ (n + i₀)) (hy.shift i₀) (by simpa using hgm i₀)
        have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0] at hzj₀_b; exact not_lt_of_ge hgt_b.le (by simpa using hzj₀_b)
        obtain ⟨_, hpbc_le⟩ := hpos_fn hj₀_pos
        have hprev := hj_mem (j₀ - 1) (Nat.sub_lt hj₀_pos Nat.one_pos)
        have hge_dk1 : blockDSeq g m K Ktop αStar (k₀ + 1) ≤ y (j₀ + i₀) :=
          le_trans (hright_stop _ ⟨le_trans (le_trans (hmap.le_of_le (by omega) (by omega))
            hb_gt.le) hprev.1, le_trans hprev.2 hMtop_cap⟩) (by simpa using hpbc_le)
        rcases le_or_gt aTrap (y (j₀ + i₀)) with hge_a | hlt_a
        · have hle_J : j₀ + i₀ ≤ (k₀ + 2) * (N₁ + N₂) := by
            rw [show (k₀ + 2) * (N₁ + N₂) = (k₀ + 1) * (N₁ + N₂) + (N₁ + N₂) by ring]; omega
          exact ⟨j₀ + i₀, hle_J, hge_a, by simpa using hzj₀_b.le⟩
        · have hmem_Bk1 : y (j₀ + i₀) ∈
              Set.Icc (max M_bot (blockDSeq g m K Ktop αStar (k₀ + 1)))
                (min M_top (blockCSeq g m K Ktop αStar (k₀ + 1))) :=
            ⟨max_le (hgm (j₀ + i₀)).1 hge_dk1,
              le_min (hgm (j₀ + i₀)).2 (le_trans hlt_a.le (le_trans ha_lt.le
                (le_trans (hmap.lt_of_lt (by omega) hlt3).le
                  (le_trans hcorek.2.2.2.1 hcorek.2.2.2.2.2.1))))⟩
          obtain ⟨n', hn'_le, hn'_mem⟩ := hstage (k₀ + 1) (fun n ↦ hγ (n + (j₀ + i₀)))
            (hy.shift (j₀ + i₀)) (by simpa using hmem_Bk1)
          have hle_J : n' + (j₀ + i₀) ≤ (k₀ + 2) * (N₁ + N₂) := by
            rw [show (k₀ + 2) * (N₁ + N₂) = (k₀ + 1) * (N₁ + N₂) + (N₁ + N₂) by ring]; omega
          exact ⟨n' + (j₀ + i₀), hle_J, hn'_mem⟩
  · intro γSeq z hγ hz hz0
    have hz_trap : ∀ n : ℕ, z n ∈ Set.Icc aTrap bTrap := fun n ↦ Nat.rec hz0 (fun n ihn ↦
      hz.step_eq_pbcMap n ▸ (hTrap_inv (γSeq n) ⟨(hγ n).1, le_trans (hγ n).2
        hαTop.2.le⟩).1 ihn) n
    have hα_bL : barL g (2 * (m + r)) K Ktop Lminus Lplus /
        (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1) < βLow :=
      hblk.blockBetaZero_eq ▸ hβLow_b0.1
    by_cases hmid : ∃ N : ℕ, z N ∈ Set.Icc (K (2 * m + 1)) (K (2 * m + 3))
    · obtain ⟨N, hN⟩ := hmid
      obtain ⟨_, xLim, hlim, hfix, hloc⟩ := tendsto_Icc_of_iPlus_iMinus hblk.toAdmissible
        hblk.m_mem_iPlusSet hblk.m_add_one_mem_iMinusSet hα_bL hαTop_lt1
        (fun k ↦ hγ (k + N)) (hz.shift N) (by simpa using hN)
      have hxLim_mem : xLim ∈ upperIoo (K 0) Ktop := by
        have hIcc : xLim ∈ Set.Icc (K (2 * m + 1)) (K (2 * m + 3)) := by
          rcases hloc with rfl | ⟨_, rfl⟩ | rfl | (hm1 | hm2)
          · exact ⟨le_rfl, (hmap.lt_of_lt (by omega) hlt3).le⟩
          · exact ⟨(hmap.lt_succ (by omega)).le, (hmap.lt_succ (by omega)).le⟩
          · exact ⟨(hmap.lt_of_lt (by omega) hlt3).le, le_rfl⟩
          · exact ⟨hm1.1.le, le_trans hm1.2.le (hmap.lt_succ (by omega)).le⟩
          · exact ⟨le_trans (hmap.lt_succ (by omega)).le hm2.1.le, hm2.2.le⟩
        exact mem_upperIoo.mpr ⟨lt_of_lt_of_le (hmap.lt_of_lt (by omega) (by omega)) hIcc.1,
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hIcc.2) (hmap.coe_lt_Ktop hlt3)⟩
      obtain ⟨j, hj0, hj_lt, heq⟩ := (h.isFixedPt_iff_of_mem_upperIoo hxLim_mem).mp hfix
      exact ⟨j, hj0, hj_lt, (Filter.tendsto_add_atTop_iff_nat N).mp (heq ▸ hlim)⟩
    · push Not at hmid
      by_cases hex_left : ∃ n₁ : ℕ, z n₁ < K (2 * m + 1)
      · obtain ⟨n₁, hn₁⟩ := hex_left
        have hstay_lt : ∀ k : ℕ, z (k + n₁) ∈ Set.Ioc (K 0) (K (2 * m + 1)) := fun k ↦ by
          have hk_lt : z (k + n₁) < K (2 * m + 1) := by
            induction k with
            | zero => simpa using hn₁
            | succ k ih =>
              have hstep : z (k + 1 + n₁) = pbcMap g (γSeq (k + n₁)) (z (k + n₁)) := by
                rw [Nat.add_right_comm k 1 n₁, hz.step_eq_pbcMap (k + n₁)]
              have hup := (hTrap_inv (γSeq (k + n₁)) ⟨(hγ _).1,
                le_trans (hγ _).2 hαTop.2.le⟩).2 (z (k + n₁)) ⟨(hz_trap _).1, ih.le⟩
              by_contra! hge
              exact hmid (k + 1 + n₁) ⟨hge, (hstep.symm ▸ hup).le⟩
          exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (hmap.le_of_le (Nat.zero_le _) (by omega))
            (lt_trans hMbot_mem.1 ha_gt)) (hz_trap (k + n₁)).1, hk_lt.le⟩
        obtain ⟨j, hj0, hj_lt, hlim⟩ := tendsto_grid_of_forall_mem_left_wing h hβLow_b0
          hαTop_lt1 (fun k ↦ hγ (k + n₁)) (hz.shift n₁) hstay_lt
        exact ⟨j, hj0, hj_lt, (Filter.tendsto_add_atTop_iff_nat n₁).mp hlim⟩
      · push Not at hex_left
        refine tendsto_grid_of_forall_mem_right_wing h hβLow_b0 hαTop_lt1 hγ hz fun n ↦ ?_
        have hgt3 : K (2 * m + 3) < z n := by
          by_contra! hle; exact hmid n ⟨hex_left n, hle⟩
        exact mem_upperIco.mpr ⟨hgt3.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr
          (le_trans (hz_trap n).2 hb_lt.le)) (lt_of_lt_of_le hMtop_lt (by
            have := hmap.monotone_equilAt (show 2 * θ + 2 ≤ 2 * (m + r) by omega)
            rwa [equilAt_of_ge le_rfl] at this))⟩

/-! ### 3. Stochastic & Passive-Noise Theorems (`\label{thm:stochmr}`, `\label{rem:beta23}`) -/

namespace IsStochCirculationBlock

section MainStochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ x : ℕ → Ω → ℝ}
variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
variable {α ℓ : ℝ}

private lemma sample_tendsto_of_burst
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) :
    ∃ (J : ℕ) (ε : ℝ) (M : Ω → ℕ), 0 < ε ∧
      ∀ ω : Ω, x 0 ω ∈ upperIoo (K 0) Ktop →
        (∃ n ≥ M ω, ∀ i ≤ J, 1 - ε ≤ ξ (n + i) ω) →
        ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
          Tendsto (fun k ↦ x k ω) atTop (nhds (K j)) := by
  classical
  have hblk := h.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  have hβLow := hc.sub_mem_Ioo_beta2Window
  have hαTop_win := hc.add_mem_Ioo_beta2Window
  have hℓ_pos := hc.pos_ell
  let m₀ : ℝ := max (α - ℓ) (beta3 g m r K Ktop Lminus Lplus)
  have hm₀_lt : m₀ < α + ℓ := max_lt (by linarith) hc.add_gt_beta3
  let ε : ℝ := (α + ℓ - m₀) / (2 * ℓ)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hm₀_lt) (by linarith)
  let αStar : ℝ := α + (1 - ε) * ℓ
  have hαStar_eq : αStar = (m₀ + (α + ℓ)) / 2 := by
    dsimp [αStar, ε]; field_simp [hℓ_pos.ne']; ring
  have hrem := (rem_beta1234_bounds hblk hcirc).2.2.2.2.2 hwin
  have hαStar_gt_b3 : beta3 g m r K Ktop Lminus Lplus < αStar := by
    have := le_max_right (α - ℓ) (beta3 g m r K Ktop Lminus Lplus)
    dsimp [m₀] at hαStar_eq hm₀_lt; linarith
  have hαStar_lt_top : αStar < α + ℓ := by linarith [hαStar_eq, hm₀_lt]
  have hαStar_Ioo1 : αStar ∈ Set.Ioo (beta3 g m r K Ktop Lminus Lplus) 1 :=
    ⟨hαStar_gt_b3, lt_trans hαStar_lt_top (lt_trans hαTop_win.2 hrem.2.1)⟩
  have hfin : blockKZero g m K Ktop αStar < ⊤ :=
    blockKZero_lt_top_of_gt_beta3 hblk hcirc hwin hc.beta3Set_nonempty hαStar_Ioo1
  have hαStar_Ico : αStar ∈ Set.Ico (α - ℓ) (barBeta2 g m r K Ktop Lminus Lplus) :=
    ⟨by have := le_max_left (α - ℓ) (beta3 g m r K Ktop Lminus Lplus)
        dsimp [m₀] at hαStar_eq hm₀_lt; linarith, lt_trans hαStar_lt_top hαTop_win.2⟩
  have hαTop_Ico : α + ℓ ∈ Set.Ico αStar (barBeta2 g m r K Ktop Lminus Lplus) :=
    ⟨hαStar_lt_top.le, hαTop_win.2⟩
  have hβHigh_Ico : α + ℓ ∈ Set.Ico (α - ℓ) (barBeta2 g m r K Ktop Lminus Lplus) :=
    ⟨by linarith, hαTop_win.2⟩
  obtain ⟨J, aTrap, bTrap, hburst, htrap_tend⟩ :=
    det_burst_tendsto_of_stochBlock h hcirc hwin hβLow hαStar_Ico hfin hαTop_Ico
  let M : Ω → ℕ := fun ω ↦
    if hω : x 0 ω ∈ upperIoo (K 0) Ktop then
      if hnot : ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧
          Tendsto (fun k ↦ x k ω) atTop (nhds (K j)) then 0
      else
        Classical.choose ((det_absorption_or_tendsto_of_stochBlock h hcirc hwin hβLow hβHigh_Ico
          (fun k ↦ hc.control_mem_Icc hξ k ω) (hx.isPBCSolution_sample ω) hω).resolve_left hnot)
    else 0
  refine ⟨J, ε, M, hε_pos, fun ω hω ⟨n, hnM, hrun⟩ ↦ ?_⟩
  by_cases hdone : ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds (K j))
  · obtain ⟨j, hj0, hj_lt, hlim⟩ := hdone
    exact ⟨j, hj0, hj_lt, hmap.isFixedPt_K hj_lt, hlim⟩
  · have hM_spec : ∀ k ≥ M ω, x k ω ∈ Set.Icc
        (blockMBot g m r K Ktop Lminus Lplus (α - ℓ))
        (blockMTop g m r K Ktop Lminus Lplus (α - ℓ)) := by
      have hM_eq : M ω = Classical.choose ((det_absorption_or_tendsto_of_stochBlock h hcirc hwin
          hβLow hβHigh_Ico (fun k ↦ hc.control_mem_Icc hξ k ω)
          (hx.isPBCSolution_sample ω) hω).resolve_left hdone) := by
        dsimp [M]; split_ifs; rfl
      rw [hM_eq]
      exact Classical.choose_spec ((det_absorption_or_tendsto_of_stochBlock h hcirc hwin
        hβLow hβHigh_Ico (fun k ↦ hc.control_mem_Icc hξ k ω)
        (hx.isPBCSolution_sample ω) hω).resolve_left hdone)
    let γClamped : ℕ → ℝ := fun i ↦ if i ≤ J then α + ℓ * ξ (n + i) ω else αStar
    let y : ℕ → ℝ := pbcTraj g γClamped (x n ω)
    have hγ_Icc : ∀ i : ℕ, γClamped i ∈ Set.Icc αStar (α + ℓ) := fun i ↦ by
      dsimp [γClamped]; split_ifs with hi
      · exact ⟨by dsimp [αStar]; nlinarith [hrun i hi, hℓ_pos],
          (hc.control_mem_Icc hξ (n + i) ω).2⟩
      · exact ⟨le_rfl, hαStar_lt_top.le⟩
    have hy_eq : ∀ i ≤ J, y i = x (i + n) ω := fun i hi ↦ by
      induction i with
      | zero => simp [y]
      | succ i ih =>
        have hi' : i < J := Nat.lt_of_succ_le hi
        have h1 : y (i + 1) = pbcMap g (γClamped i) (y i) :=
          (isPBCSolution_pbcTraj g γClamped (x n ω)).step_eq_pbcMap i
        have hγi : γClamped i = α + ℓ * ξ (n + i) ω := by
          dsimp [γClamped]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hi'.le hnot
        rw [h1, hγi, ih hi'.le, Nat.add_right_comm i 1 n, hx.step_eq_pbcMap (i + n) ω,
          Nat.add_comm n i]
    obtain ⟨j, hjJ, hj_trap⟩ := hburst hγ_Icc (isPBCSolution_pbcTraj g γClamped (x n ω))
      (by simpa [y] using hM_spec n hnM)
    change y j ∈ Set.Icc aTrap bTrap at hj_trap; rw [hy_eq j hjJ] at hj_trap
    obtain ⟨q, hq0, hq_lt, hlim⟩ := htrap_tend (fun k ↦ hc.control_mem_Icc hξ (k + (j + n)) ω)
      ((hx.isPBCSolution_sample ω).shift (j + n)) (by simpa using hj_trap)
    exact ⟨q, hq0, hq_lt, hmap.isFixedPt_K hq_lt,
      (Filter.tendsto_add_atTop_iff_nat (j + n)).mp hlim⟩

/-- Almost-sure convergence to an equilibrium in $\mathbb{K}$ for stochastically perturbed PBC on
a circulation block with almost-sure initial states in `upperIoo (K 0) Ktop`. -/
theorem tendsto_grid_eq_ae_of_stochPBC_ae
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) (hx0 : ∀ᵐ ω ∂P, x 0 ω ∈ upperIoo (K 0) Ktop) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds (K j)) := by
  obtain ⟨J, ε, M, hε_pos, hpath⟩ := h.sample_tendsto_of_burst hcirc hwin hξ hc hx
  filter_upwards [hx0, hξ.ae_forall_exists_consecutive_ge J hε_pos] with ω hω0 hω_burst
  exact hpath ω hω0 (hω_burst (M ω))

/-- Almost-sure convergence to an equilibrium in $\mathbb{K}$ from any deterministic initial state
$x_0 \in (K_0, K_{2(m+r)})$ under admissible noisy prediction-based control. -/
theorem tendsto_grid_eq_ae_of_stochPBC
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ upperIoo (K 0) Ktop) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds (K j)) :=
  h.tendsto_grid_eq_ae_of_stochPBC_ae hcirc hwin hξ hc hx
    (Filter.Eventually.of_forall fun ω ↦ hx0_eq ω ▸ hx₀)

/-- Almost-sure convergence to a fixed point of $g$ in $(K_0, K_{2(m+r)})$ under admissible noisy
prediction-based control. -/
theorem tendsto_isFixedPt_ae_of_stochPBC
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ upperIoo (K 0) Ktop) :
    ∀ᵐ ω ∂P, ∃ xLim ∈ upperIoo (K 0) Ktop,
      Function.IsFixedPt g xLim ∧ Tendsto (fun k ↦ x k ω) atTop (nhds xLim) := by
  have hmap := h.toCirculationBlock.toArbEquilibriaMap
  filter_upwards [h.tendsto_grid_eq_ae_of_stochPBC hcirc hwin hξ hc hx hx0_eq hx₀]
    with ω ⟨j, hj0, hj_lt, hfix, hlim⟩
  exact ⟨K j, mem_upperIoo.mpr
    ⟨hmap.lt_of_lt (Nat.zero_lt_of_lt hj0) hj_lt, hmap.coe_lt_Ktop hj_lt⟩, hfix, hlim⟩

/-- Total-probability-one convergence to an equilibrium point in $\mathbb{K}$ from any deterministic
initial state $x_0 \in (K_0, K_{2(m+r)})$ (`\label{thm:stochmr}`). -/
theorem prob_tendsto_grid_eq_one_of_stochPBC
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ upperIoo (K 0) Ktop) :
    P {ω : Ω | ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds (K j))} = 1 := by
  let _ : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  obtain ⟨J, ε, M, hε_pos, hpath⟩ := h.sample_tendsto_of_burst hcirc hwin hξ hc hx
  obtain ⟨N_mom, _, hprob⟩ := hξ.exists_moment_consecutive_ge J hε_pos M
  refine le_antisymm prob_le_one (hprob ▸ measure_mono fun ω hω ↦ ?_)
  exact hpath ω (hx0_eq ω ▸ hx₀) ⟨N_mom ω, ‹∀ ω, M ω ≤ N_mom ω› ω, hω⟩

/-- Total-probability-one convergence to an equilibrium point in $\mathbb{K}$ on $(K_0, \infty)$
when $K_{2(m+r)} = \top$. -/
theorem prob_tendsto_grid_eq_one_of_stochPBC_top
    (h : IsStochCirculationBlock g m r K ⊤ Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K ⊤ Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K ⊤ Lminus Lplus)
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl g m r K ⊤ Lminus Lplus α ℓ)
    (hx : IsStochPBCSolution g α ℓ ξ x) {x₀ : ℝ}
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ Set.Ioi (K 0)) :
    P {ω : Ω | ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds (K j))} = 1 :=
  h.prob_tendsto_grid_eq_one_of_stochPBC hcirc hwin hξ hc hx hx0_eq (by rwa [upperIoo_top])

/-- Deterministic / samplewise passive-noise stability when $\underline{\beta}_2 = \beta_3$
(`\label{rem:beta23}`): any control sequence in $[\alpha - \ell, \alpha + \ell] \subset
(\underline{\beta}_2, \bar{\beta}_2)$ stabilizes every trajectory from $(K_0, K_{2(m+r)})$ to
an equilibrium in $\mathbb{K}$. -/
theorem tendsto_grid_eq_of_underBeta2_eq_beta3
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (heq : underBeta2 g m r K Ktop Lminus Lplus = beta3 g m r K Ktop Lminus Lplus)
    {α ℓ : ℝ} (hα : α ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus)) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ < min (barBeta2 g m r K Ktop Lminus Lplus - α)
      (α - underBeta2 g m r K Ktop Lminus Lplus))
    {αSeq y : ℕ → ℝ} (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc (α - ℓ) (α + ℓ))
    (hy : IsPBCSolution g αSeq y) (hy₀ : y 0 ∈ upperIoo (K 0) Ktop) :
    ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
      Tendsto y atTop (nhds (K j)) := by
  have hblk := h.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  have hpass := (blockKZero_lt_top_of_underBeta2_eq_beta3 hblk hcirc hwin heq).2 α hα ℓ hℓ0 hℓ
  have hβLow := (hpass (α - ℓ) ⟨le_rfl, by linarith⟩).1
  have hfin := (hpass (α - ℓ) ⟨le_rfl, by linarith⟩).2
  have hαTop := (hpass (α + ℓ) ⟨by linarith, le_rfl⟩).1
  have hβLow_Ico : α + ℓ ∈ Set.Ico (α - ℓ) (barBeta2 g m r K Ktop Lminus Lplus) :=
    ⟨by linarith, hαTop.2⟩
  rcases det_absorption_or_tendsto_of_stochBlock h hcirc hwin hβLow hβLow_Ico hαSeq hy hy₀ with
    ⟨j, hj0, hj_lt, hlim⟩ | ⟨M, hM⟩
  · exact ⟨j, hj0, hj_lt, hmap.isFixedPt_K hj_lt, hlim⟩
  · obtain ⟨J, aTrap, bTrap, hburst, htrap_tend⟩ := det_burst_tendsto_of_stochBlock h hcirc hwin
      hβLow ⟨le_rfl, hβLow.2⟩ hfin hβLow_Ico
    obtain ⟨j, _, hj_trap⟩ := hburst (fun n ↦ hαSeq (n + M)) (hy.shift M)
      (by simpa using hM M le_rfl)
    obtain ⟨q, hq0, hq_lt, hlim⟩ := htrap_tend (fun k ↦ hαSeq (k + (j + M)))
      (hy.shift (j + M)) (by simpa using hj_trap)
    exact ⟨q, hq0, hq_lt, hmap.isFixedPt_K hq_lt,
      (Filter.tendsto_add_atTop_iff_nat (j + M)).mp hlim⟩

/-- Almost-sure passive-noise stability when $\underline{\beta}_2 = \beta_3$ and $|\xi_n| \le 1$
for all $n$ (`\label{rem:beta23}`), requiring no independence or upper-tail positivity. -/
theorem tendsto_grid_eq_ae_of_underBeta2_eq_beta3
    (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (heq : underBeta2 g m r K Ktop Lminus Lplus = beta3 g m r K Ktop Lminus Lplus)
    (hα : α ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus)) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ < min (barBeta2 g m r K Ktop Lminus Lplus - α)
      (α - underBeta2 g m r K Ktop Lminus Lplus))
    (hξ_bd : ∀ (n : ℕ) (ω : Ω), |ξ n ω| ≤ 1)
    (hx : IsStochPBCSolution g α ℓ ξ x) (hx0 : ∀ᵐ ω ∂P, x 0 ω ∈ upperIoo (K 0) Ktop) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ Function.IsFixedPt g (K j) ∧
      Tendsto (fun k ↦ x k ω) atTop (nhds (K j)) := by
  filter_upwards [hx0] with ω hω0
  exact h.tendsto_grid_eq_of_underBeta2_eq_beta3 hcirc hwin heq hα hℓ0 hℓ
    (fun n ↦ ⟨by nlinarith [(abs_le.mp (hξ_bd n ω)).1], by nlinarith [(abs_le.mp (hξ_bd n ω)).2]⟩)
    (hx.isPBCSolution_sample ω) hω0

end MainStochastic

end IsStochCirculationBlock

end Papers.arxiv_2208_08980
