module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v1), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10211.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Water-Filling Characterization and Chain-Rule Bounds for the Parallel Gaussian MAC

Formalization of the water-filling Nash equilibrium characterization, sum-rate chain-rule
identities, successive interference cancellation (SIC) rate bounds, and interference-free
subset water-filling formulas of `arXiv:2206.10211v1`.

## Main declarations

- `Papers.«arxiv-2206.10211».isBestResponseOn_mac_iff_waterfilling`: characterization of player
  $n$'s best response in the parallel Gaussian MAC game via multi-user water-filling.
- `Papers.«arxiv-2206.10211».lemma_ne_eq_waterfilling`,
  `Papers.«arxiv-2206.10211».isMacWaterfilling_imp_ne`,
  `Papers.«arxiv-2206.10211».isNashEquilibriumOn_mac_iff_waterfilling`: equivalence between
  Nash equilibria of the MAC power-control game and simultaneous water-filling profiles.
- `Papers.«arxiv-2206.10211».exists_nontrivial_mac_nash_equilibrium`: non-degenerate
  $N = 2, K = 2$ interior Nash equilibrium witness for the parallel Gaussian MAC power-control
  game.
- `Papers.«arxiv-2206.10211».sum_rate_chain_rule`,
  `Papers.«arxiv-2206.10211».sum_achievable_rate_le_sic`: telescoping product and base-2
  logarithmic chain-rule decomposition of the MAC sum-rate capacity.
- `Papers.«arxiv-2206.10211».pointwise_mac_rate_le_sic`,
  `Papers.«arxiv-2206.10211».macUtility_le_sic_bound`,
  `Papers.«arxiv-2206.10211».socialWelfare_le_sum_rate_capacity`: dominance of descending-order
  SIC rates over treating interference as noise, and total social welfare upper bound.
- `Papers.«arxiv-2206.10211».isSubsetWaterfilling_iff_isMaxOn`,
  `Papers.«arxiv-2206.10211».existsUnique_isSubsetWaterfilling`,
  `Papers.«arxiv-2206.10211».subsetWaterfilling_pos_of_active`,
  `Papers.«arxiv-2206.10211».subsetWaterfilling_eq_closed_form`: characterization, uniqueness,
  and closed-form utility of interference-free single-user water-filling on a carrier subset.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- `\label{sec:game-model}`, Lemma 1 (`\label{eq:wf}`, `\label{eq:Nash}`):
  `isBestResponseOn_mac_iff_waterfilling`, `lemma_ne_eq_waterfilling`,
  `isMacWaterfilling_imp_ne`, `isNashEquilibriumOn_mac_iff_waterfilling`.
- `\label{sec:opt}` & Appendix `\label{proof:opt}` (`\label{eq:util_opt}`, `\label{eq:util_unk}`,
  `\label{eq:util_rn}`, `\label{eq:util_rnn}`, `\label{eq:util_ub}`, `\label{eq:inequn}`,
  `\label{eq:proof_util_1}`, `\label{eq:proof_util_2}`):
  `sum_rate_chain_rule`, `sum_achievable_rate_le_sic`, `pointwise_mac_rate_le_sic`,
  `macUtility_le_sic_bound`, `socialWelfare_le_sum_rate_capacity`.
- Phase C.1 utility expression: `isSubsetWaterfilling_iff_isMaxOn`,
  `existsUnique_isSubsetWaterfilling`, `subsetWaterfilling_pos_of_active`,
  `subsetWaterfilling_eq_closed_form`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section MacWaterfillingEquilibrium

variable {N K : ℕ}

private noncomputable def effectiveGain (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  g n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k)

private lemma effectiveGain_pos {g : Fin N → Fin K → ℝ} {sigmaSq : ℝ} {p : Fin N → Fin K → ℝ}
    {n : Fin N}
    (hg : ∀ m k, 0 < g m k) (hsigma : 0 < sigmaSq) (hp : ∀ m ≠ n, ∀ k, 0 ≤ p m k)
    (k : Fin K) :
    0 < effectiveGain g sigmaSq p n k := by
  unfold effectiveGain
  refine div_pos (hg n k) ?_
  have hsum : 0 ≤ ∑ m ∈ Finset.univ.erase n, g m k * p m k := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    exact mul_nonneg (hg m k).le (hp m (Finset.ne_of_mem_erase hm) k)
  linarith

private lemma macWaterfillingStep_eq_waterfillingAlloc (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) (lam : ℝ) (k : Fin K) :
    macWaterfillingStep g sigmaSq p n lam k =
      Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam k := by
  rw [macWaterfillingStep_def, Optimization.waterfillingAlloc_apply]
  congr 2
  unfold effectiveGain
  rw [one_div_div]

private lemma macUtility_update_eq_logb_effectiveGain (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) (q : Fin K → ℝ) :
    macUtility g sigmaSq (Function.update p n q) n =
      ∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + effectiveGain g sigmaSq p n k * q k) := by
  rw [macUtility_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ∑ m ∈ Finset.univ.erase n, g m k * Function.update p n q m k =
      ∑ m ∈ Finset.univ.erase n, g m k * p m k := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [Function.update_self, hsum, one_mul]
  congr 2
  unfold effectiveGain
  ring

private lemma macUtility_eq_logb_effectiveGain (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) :
    macUtility g sigmaSq p n =
      ∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + effectiveGain g sigmaSq p n k * p n k) := by
  simpa [Function.update_eq_self] using macUtility_update_eq_logb_effectiveGain g sigmaSq p n (p n)

/-- Player $n$'s allocation $p_n$ is a best response on $\mathcal{P}_n$ against $\mathbf{p}_{-n}$
if and only if $p_n$ satisfies the multi-user water-filling condition. -/
theorem isBestResponseOn_mac_iff_waterfilling {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq : ℝ} {p : Fin N → Fin K → ℝ} {n : Fin N}
    (hg : ∀ m k, 0 < g m k) (hP : 0 < Pbar n) (hsigma : 0 < sigmaSq) [NeZero K]
    (hp_other : ∀ m ≠ n, ∀ k, 0 ≤ p m k) :
    GameTheory.IsBestResponseOn (powerBudgetSet Pbar) (fun m q ↦ macUtility g sigmaSq q m) n p
        (p n) ↔
      IsMacWaterfilling g Pbar sigmaSq p n := by
  have hgEff : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < effectiveGain g sigmaSq p n k :=
    fun k _ ↦ effectiveGain_pos hg hsigma hp_other k
  have hw : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  constructor
  · intro hbr
    rw [GameTheory.isBestResponseOn_iff, Function.update_eq_self] at hbr
    obtain ⟨lam, ⟨hlam, htot⟩, _⟩ :=
      Optimization.existsUnique_waterLevel Finset.univ_nonempty hw hgEff hP
    let qStar : Fin K → ℝ :=
      Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam
    have hqStar_mem : qStar ∈ powerBudgetSet Pbar n := by
      rw [mem_powerBudgetSet_iff]
      refine ⟨fun k ↦ Optimization.waterfillingAlloc_nonneg _ _ _ k, ?_⟩
      change ∑ k ∈ Finset.univ,
        Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam k = Pbar n
      rw [Optimization.sum_waterfillingAlloc]
      exact htot
    have hle_star : macUtility g sigmaSq (Function.update p n qStar) n ≤ macUtility g sigmaSq p n :=
      hbr.2 qStar hqStar_mem
    rw [macUtility_update_eq_logb_effectiveGain, macUtility_eq_logb_effectiveGain] at hle_star
    have hmax_le :
        IsMaxOn (fun q : Fin K → ℝ ↦
            ∑ k ∈ Finset.univ, (1 : ℝ) * Real.logb 2 (1 + effectiveGain g sigmaSq p n k * q k))
          {q : Fin K → ℝ | (∀ k ∈ Finset.univ, 0 ≤ q k) ∧ ∑ k ∈ Finset.univ, q k ≤ Pbar n}
          (p n) := by
      intro q hq
      have hq_le_star := Optimization.isMaxOn_waterfillingAlloc_logb hw hgEff hlam htot hq
      exact hq_le_star.trans hle_star
    have hpn_le_set :
        p n ∈ {q : Fin K → ℝ | (∀ k ∈ Finset.univ, 0 ≤ q k) ∧ ∑ k ∈ Finset.univ, q k ≤ Pbar n} := by
      rw [mem_powerBudgetSet_iff] at hbr
      exact ⟨fun k _ ↦ hbr.1.1 k, hbr.1.2.le⟩
    have heq := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb
      hw hgEff hlam htot hpn_le_set hmax_le
    rw [isMacWaterfilling_def]
    refine ⟨hbr.1, lam, hlam, fun k ↦ ?_⟩
    rw [macWaterfillingStep_eq_waterfillingAlloc]
    exact heq (Finset.mem_univ k)
  · intro hwf
    rw [isMacWaterfilling_def] at hwf
    obtain ⟨hmem, lam, hlam, hstep⟩ := hwf
    have htot :
        Optimization.waterLevelTotal (fun _ ↦ 1) (effectiveGain g sigmaSq p n) Finset.univ lam =
          Pbar n := by
      rw [← Optimization.sum_waterfillingAlloc]
      have hcongr :
          ∑ k ∈ Finset.univ,
            Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam k =
            ∑ k : Fin K, p n k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← macWaterfillingStep_eq_waterfillingAlloc, hstep k]
      rw [hcongr]
      exact (mem_powerBudgetSet_iff.mp hmem).2
    rw [GameTheory.isBestResponseOn_iff, Function.update_eq_self]
    refine ⟨hmem, fun q hq ↦ ?_⟩
    rw [macUtility_update_eq_logb_effectiveGain, macUtility_eq_logb_effectiveGain]
    have hq_le_set :
        q ∈ {r : Fin K → ℝ | (∀ k ∈ Finset.univ, 0 ≤ r k) ∧ ∑ k ∈ Finset.univ, r k ≤ Pbar n} := by
      rw [mem_powerBudgetSet_iff] at hq
      exact ⟨fun k _ ↦ hq.1 k, hq.2.le⟩
    have hmax := Optimization.isMaxOn_waterfillingAlloc_logb hw hgEff hlam htot hq_le_set
    have hcongr_rhs :
        ∑ k ∈ Finset.univ,
          (1 : ℝ) * Real.logb 2
            (1 + effectiveGain g sigmaSq p n k *
              Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam k) =
          ∑ k ∈ Finset.univ,
            (1 : ℝ) * Real.logb 2 (1 + effectiveGain g sigmaSq p n k * p n k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← macWaterfillingStep_eq_waterfillingAlloc, hstep k]
    rw [← hcongr_rhs]
    exact hmax

/-- Every Nash equilibrium of the parallel Gaussian MAC power-control game satisfies the
simultaneous water-filling equations. -/
theorem lemma_ne_eq_waterfilling {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ} {sigmaSq : ℝ}
    {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq) [NeZero K]
    (hne : GameTheory.IsNashEquilibriumOn (powerBudgetSet Pbar)
      (fun n q ↦ macUtility g sigmaSq q n) p) :
    ∀ n, IsMacWaterfilling g Pbar sigmaSq p n := by
  have hp_nonneg : ∀ m k, 0 ≤ p m k := fun m k ↦ (mem_powerBudgetSet_iff.mp (hne.mem m)).1 k
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn] at hne
  intro n
  exact (isBestResponseOn_mac_iff_waterfilling hg (hP n) hsigma
    (fun m _ k ↦ hp_nonneg m k)).mp (hne n)

/-- Any feasible power profile satisfying the simultaneous multi-user water-filling equations is
a Nash equilibrium of the parallel Gaussian MAC game. -/
theorem isMacWaterfilling_imp_ne {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ} {sigmaSq : ℝ}
    {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hsigma : 0 < sigmaSq)
    (hwf : ∀ n, IsMacWaterfilling g Pbar sigmaSq p n) :
    GameTheory.IsNashEquilibriumOn (powerBudgetSet Pbar)
      (fun n q ↦ macUtility g sigmaSq q n) p := by
  have hmem : ∀ n, p n ∈ powerBudgetSet Pbar n := fun n ↦
    ((isMacWaterfilling_def g Pbar sigmaSq p n).mp (hwf n)).1
  have hp_nonneg : ∀ m k, 0 ≤ p m k := fun m k ↦ (mem_powerBudgetSet_iff.mp (hmem m)).1 k
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨hmem, fun n q hq ↦ ?_⟩
  obtain ⟨_, lam, hlam, hstep⟩ := (isMacWaterfilling_def g Pbar sigmaSq p n).mp (hwf n)
  have hgEff : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < effectiveGain g sigmaSq p n k :=
    fun k _ ↦ effectiveGain_pos hg hsigma (fun m _ k ↦ hp_nonneg m k) k
  have hw : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  have htot :
      Optimization.waterLevelTotal (fun _ ↦ 1) (effectiveGain g sigmaSq p n) Finset.univ lam =
        Pbar n := by
    rw [← Optimization.sum_waterfillingAlloc]
    have hcongr :
        ∑ k ∈ Finset.univ,
          Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam k =
          ∑ k : Fin K, p n k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← macWaterfillingStep_eq_waterfillingAlloc, hstep k]
    rw [hcongr]
    exact (mem_powerBudgetSet_iff.mp (hmem n)).2
  rw [macUtility_update_eq_logb_effectiveGain, macUtility_eq_logb_effectiveGain]
  have hq_le_set :
      q ∈ {r : Fin K → ℝ | (∀ k ∈ Finset.univ, 0 ≤ r k) ∧ ∑ k ∈ Finset.univ, r k ≤ Pbar n} := by
    rw [mem_powerBudgetSet_iff] at hq
    exact ⟨fun k _ ↦ hq.1 k, hq.2.le⟩
  have hmax := Optimization.isMaxOn_waterfillingAlloc_logb hw hgEff hlam htot hq_le_set
  have hcongr_rhs :
      ∑ k ∈ Finset.univ,
        (1 : ℝ) * Real.logb 2
          (1 + effectiveGain g sigmaSq p n k *
            Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveGain g sigmaSq p n) lam k) =
        ∑ k ∈ Finset.univ,
          (1 : ℝ) * Real.logb 2 (1 + effectiveGain g sigmaSq p n k * p n k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← macWaterfillingStep_eq_waterfillingAlloc, hstep k]
  rw [← hcongr_rhs]
  exact hmax

/-- Equivalence between Nash equilibria of the parallel Gaussian MAC power-control game and
simultaneous multi-user water-filling profiles. -/
theorem isNashEquilibriumOn_mac_iff_waterfilling {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq) [NeZero K] :
    GameTheory.IsNashEquilibriumOn (powerBudgetSet Pbar)
        (fun n q ↦ macUtility g sigmaSq q n) p ↔
      ∀ n, IsMacWaterfilling g Pbar sigmaSq p n :=
  ⟨lemma_ne_eq_waterfilling hg hP hsigma, isMacWaterfilling_imp_ne hg hsigma⟩

/-- Non-degenerate $N = 2, K = 2$ interior Nash equilibrium witness for the parallel Gaussian MAC
power-control game: both users allocate positive power $p_n^k = 1/2$ across both shared carriers
under mutual interference ($g_n^k = 1$, $\overline{P}_n = 1$, $\sigma^2 = 1$). -/
theorem exists_nontrivial_mac_nash_equilibrium :
    ∃ (g : Fin 2 → Fin 2 → ℝ) (Pbar : Fin 2 → ℝ) (sigmaSq : ℝ) (p : Fin 2 → Fin 2 → ℝ),
      Nontrivial (Fin 2) ∧
      (∀ n k, 0 < g n k) ∧
      (∀ n, 0 < Pbar n) ∧
      0 < sigmaSq ∧
      (∀ n k, 0 < p n k) ∧
      (∀ n, IsMacWaterfilling g Pbar sigmaSq p n) ∧
      GameTheory.IsNashEquilibriumOn (powerBudgetSet Pbar)
        (fun n q ↦ macUtility g sigmaSq q n) p := by
  let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Pbar : Fin 2 → ℝ := fun _ ↦ 1
  let sigmaSq : ℝ := 1
  let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hg : ∀ n k, 0 < g n k := fun _ _ ↦ zero_lt_one
  have hP : ∀ n, 0 < Pbar n := fun _ ↦ zero_lt_one
  have hsigma : 0 < sigmaSq := zero_lt_one
  have hp_pos : ∀ n k, 0 < p n k := fun _ _ ↦ by positivity
  have hwf : ∀ n, IsMacWaterfilling g Pbar sigmaSq p n := by
    intro n
    rw [isMacWaterfilling_def]
    refine ⟨?_, 1 / 2, by positivity, fun k ↦ ?_⟩
    · rw [mem_powerBudgetSet_iff]
      refine ⟨fun k ↦ (hp_pos n k).le, ?_⟩
      simp only [p, Pbar, Fin.sum_univ_two]
      linarith
    · rw [macWaterfillingStep_def]
      simp only [g, sigmaSq, p, one_div, div_inv_eq_mul, one_mul, Finset.mem_univ,
        Finset.sum_erase_eq_sub, Fin.sum_univ_two, add_sub_cancel_right]
      rw [max_eq_right (by linarith)]
      linarith
  exact ⟨g, Pbar, sigmaSq, p, inferInstance, hg, hP, hsigma, hp_pos, hwf,
    isMacWaterfilling_imp_ne hg hsigma hwf⟩

end MacWaterfillingEquilibrium

section ChainRuleAndSicBounds

variable {N K : ℕ}

private lemma sum_filter_lt_castSucc {N : ℕ} (a : Fin (N + 1) → ℝ) (i : Fin N) :
    ∑ m ∈ Finset.univ.filter (· < i.castSucc), a m =
      ∑ m ∈ Finset.univ.filter (· < i), a m.castSucc := by
  symm
  refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hm.2⟩
  · intro m₁ _ m₂ _ h
    exact Fin.castSucc_injective N h
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter] at hm
    have hlt : m.val < i.val := hm.2
    refine ⟨⟨m.val, hlt.trans i.isLt⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hlt⟩
    · ext
      rfl
  · intro _ _
    rfl

private lemma sum_filter_lt_last {N : ℕ} (a : Fin (N + 1) → ℝ) :
    ∑ m ∈ Finset.univ.filter (· < Fin.last N), a m = ∑ m : Fin N, a m.castSucc := by
  have hfilter :
      (Finset.univ.filter (· < Fin.last N) : Finset (Fin (N + 1))) =
        Finset.univ.erase (Fin.last N) := by
    ext m
    simp [Fin.lt_last_iff_ne_last]
  rw [hfilter]
  have hsum := Fin.sum_univ_castSucc a
  have herase := Finset.add_sum_erase Finset.univ a (Finset.mem_univ (Fin.last N))
  linarith

private lemma prod_one_add_div_prefix {N : ℕ} {a : Fin N → ℝ} {sigmaSq : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hsigma : 0 < sigmaSq) :
    ∏ n : Fin N, (1 + a n / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), a m)) =
      1 + (∑ n : Fin N, a n) / sigmaSq := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hcongr :
        ∏ i : Fin N,
          (1 + a i.castSucc / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < i.castSucc), a m)) =
          ∏ i : Fin N,
            (1 + a i.castSucc / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < i), a m.castSucc)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [sum_filter_lt_castSucc]
    rw [hcongr, ih (fun i ↦ ha i.castSucc), sum_filter_lt_last]
    set S : ℝ := ∑ i : Fin N, a i.castSucc
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ ha i.castSucc
    have hden1 : sigmaSq ≠ 0 := hsigma.ne'
    have hden2 : sigmaSq + S ≠ 0 := by linarith
    field_simp [hden1, hden2]
    ring

private lemma logb_one_add_div_eq_sum_prefix {N : ℕ} {a : Fin N → ℝ} {sigmaSq : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hsigma : 0 < sigmaSq) :
    Real.logb 2 (1 + (∑ n : Fin N, a n) / sigmaSq) =
      ∑ n : Fin N, Real.logb 2 (1 + a n / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), a m)) := by
  rw [← prod_one_add_div_prefix ha hsigma, Real.logb_prod]
  intro n _
  have hsum : 0 ≤ ∑ m ∈ Finset.univ.filter (· < n), a m :=
    Finset.sum_nonneg fun m _ ↦ ha m
  have hden : 0 < sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), a m := by linarith
  have hdiv : 0 ≤ a n / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), a m) :=
    div_nonneg (ha n) hden.le
  linarith

/-- Chain-rule decomposition of the parallel Gaussian MAC sum-rate capacity into descending
successive interference cancellation (SIC) individual rates. -/
theorem sum_rate_chain_rule {g : Fin N → Fin K → ℝ} {p : Fin N → Fin K → ℝ} {sigmaSq : ℝ}
    (hg : ∀ n k, 0 ≤ g n k) (hp : ∀ n k, 0 ≤ p n k) (hsigma : 0 < sigmaSq) :
    ∑ k : Fin K, Real.logb 2 (1 + (∑ n : Fin N, g n k * p n k) / sigmaSq) =
      ∑ n : Fin N, ∑ k : Fin K, Real.logb 2
        (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k)) := by
  have hk : ∀ k : Fin K,
      Real.logb 2 (1 + (∑ n : Fin N, g n k * p n k) / sigmaSq) =
        ∑ n : Fin N, Real.logb 2
          (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k)) :=
    fun k ↦ logb_one_add_div_eq_sum_prefix (fun n ↦ mul_nonneg (hg n k) (hp n k)) hsigma
  simp_rw [hk]
  exact Finset.sum_comm

/-- Any achievable rate tuple bounded in sum by the MAC sum-rate capacity is bounded in sum by
the descending-order SIC rate sum. -/
theorem sum_achievable_rate_le_sic {g : Fin N → Fin K → ℝ} {p : Fin N → Fin K → ℝ}
    {R : Fin N → ℝ} {sigmaSq : ℝ}
    (hg : ∀ n k, 0 ≤ g n k) (hp : ∀ n k, 0 ≤ p n k) (hsigma : 0 < sigmaSq)
    (hsum : ∑ n : Fin N, R n ≤
      ∑ k : Fin K, Real.logb 2 (1 + (∑ n : Fin N, g n k * p n k) / sigmaSq)) :
    ∑ n : Fin N, R n ≤
      ∑ n : Fin N, ∑ k : Fin K, Real.logb 2
        (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k)) := by
  rwa [← sum_rate_chain_rule hg hp hsigma]

/-- On every carrier $k$, treating all other users' signals as noise yields at most the
descending-order SIC rate for user $n$. -/
theorem pointwise_mac_rate_le_sic {g : Fin N → Fin K → ℝ} {p : Fin N → Fin K → ℝ} {sigmaSq : ℝ}
    (hg : ∀ m k, 0 ≤ g m k) (hp : ∀ m k, 0 ≤ p m k) (hsigma : 0 < sigmaSq)
    (n : Fin N) (k : Fin K) :
    Real.logb 2 (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k)) ≤
      Real.logb 2
        (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k)) := by
  have hsub :
      (Finset.univ.filter (· < n) : Finset (Fin N)) ⊆ Finset.univ.erase n := by
    intro m hm
    rw [Finset.mem_filter] at hm
    exact Finset.mem_erase.mpr ⟨ne_of_lt hm.2, Finset.mem_univ m⟩
  have hsum_le :
      ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k ≤
        ∑ m ∈ Finset.univ.erase n, g m k * p m k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ mul_nonneg (hg m k) (hp m k)
  have hsum_lt_nonneg : 0 ≤ ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k) (hp m k)
  have hden_pos : 0 < sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k := by linarith
  have hden_le :
      sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k ≤
        sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k := by linarith
  have hnum_nonneg : 0 ≤ g n k * p n k := mul_nonneg (hg n k) (hp n k)
  have hdiv_le :
      g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k) ≤
        g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k) :=
    div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have harg_pos :
      0 < 1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k) := by
    have : 0 ≤ g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k) :=
      div_nonneg hnum_nonneg (hden_pos.trans_le hden_le).le
    linarith
  exact Real.logb_le_logb_of_le one_lt_two harg_pos (by linarith)

/-- User $n$'s interference-as-noise MAC utility is bounded above by the descending-order SIC
rate bound. -/
theorem macUtility_le_sic_bound {g : Fin N → Fin K → ℝ} {p : Fin N → Fin K → ℝ} {sigmaSq : ℝ}
    (hg : ∀ m k, 0 ≤ g m k) (hp : ∀ m k, 0 ≤ p m k) (hsigma : 0 < sigmaSq) (n : Fin N) :
    macUtility g sigmaSq p n ≤
      ∑ k : Fin K, Real.logb 2
        (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < n), g m k * p m k)) := by
  rw [macUtility_def]
  exact Finset.sum_le_sum fun k _ ↦ pointwise_mac_rate_le_sic hg hp hsigma n k

/-- Total interference-as-noise social welfare is bounded above by the MAC sum-rate capacity. -/
theorem socialWelfare_le_sum_rate_capacity {g : Fin N → Fin K → ℝ} {p : Fin N → Fin K → ℝ}
    {sigmaSq : ℝ} (hg : ∀ m k, 0 ≤ g m k) (hp : ∀ m k, 0 ≤ p m k) (hsigma : 0 < sigmaSq) :
    socialWelfare g sigmaSq p ≤
      ∑ k : Fin K, Real.logb 2 (1 + (∑ n : Fin N, g n k * p n k) / sigmaSq) := by
  rw [socialWelfare_def, sum_rate_chain_rule hg hp hsigma]
  exact Finset.sum_le_sum fun n _ ↦ macUtility_le_sic_bound hg hp hsigma n

end ChainRuleAndSicBounds

section SubsetWaterfilling

variable {K : ℕ}

private lemma subsetUtility_eq_sum_logb {g : Fin K → ℝ} {sigmaSq : ℝ} {S : Finset (Fin K)}
    {q : Fin K → ℝ} :
    subsetUtility g sigmaSq S q =
      ∑ k ∈ S, (1 : ℝ) * Real.logb 2 (1 + (g k / sigmaSq) * q k) := by
  rw [subsetUtility_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_mul]
  congr 2
  ring

/-- Characterization of interference-free single-user water-filling on a carrier subset $S$ as
global optimality over `subsetBudgetSet P S`. -/
theorem isSubsetWaterfilling_iff_isMaxOn {g : Fin K → ℝ} {P sigmaSq : ℝ} {S : Finset (Fin K)}
    {q : Fin K → ℝ}
    (hS : S.Nonempty) (hg : ∀ k ∈ S, 0 < g k) (hP : 0 < P) (hsigma : 0 < sigmaSq) :
    IsSubsetWaterfilling g P sigmaSq S q ↔
      q ∈ subsetBudgetSet P S ∧
        ∀ q' ∈ subsetBudgetSet P S, subsetUtility g sigmaSq S q' ≤ subsetUtility g sigmaSq S q := by
  have hgSub : ∀ k ∈ S, 0 < g k / sigmaSq := fun k hk ↦ div_pos (hg k hk) hsigma
  have hw : ∀ k ∈ S, 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  constructor
  · intro hwf
    rw [isSubsetWaterfilling_def] at hwf
    obtain ⟨hq_mem, lam, hlam, hq_eq⟩ := hwf
    have htot :
        Optimization.waterLevelTotal (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) S lam = P := by
      rw [← Optimization.sum_waterfillingAlloc]
      have hcongr :
          ∑ k ∈ S, Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k =
            ∑ k ∈ S, q k :=
        Finset.sum_congr rfl fun k hk ↦ (hq_eq k hk).symm
      rw [hcongr]
      exact (mem_subsetBudgetSet_iff.mp hq_mem).2.2
    refine ⟨hq_mem, fun q' hq' ↦ ?_⟩
    rw [subsetUtility_eq_sum_logb, subsetUtility_eq_sum_logb]
    have hq'_le :
        q' ∈ {r : Fin K → ℝ | (∀ k ∈ S, 0 ≤ r k) ∧ ∑ k ∈ S, r k ≤ P} := by
      rw [mem_subsetBudgetSet_iff] at hq'
      exact ⟨fun k _ ↦ hq'.1 k, hq'.2.2.le⟩
    have hmax := Optimization.isMaxOn_waterfillingAlloc_logb hw hgSub hlam htot hq'_le
    have hcongr_rhs :
        ∑ k ∈ S,
          (1 : ℝ) * Real.logb 2
            (1 + (g k / sigmaSq) *
              Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k) =
          ∑ k ∈ S, (1 : ℝ) * Real.logb 2 (1 + (g k / sigmaSq) * q k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← hq_eq k hk]
    rw [← hcongr_rhs]
    exact hmax
  · rintro ⟨hq_mem, hq_max⟩
    obtain ⟨lam, ⟨hlam, htot⟩, _⟩ :=
      Optimization.existsUnique_waterLevel hS hw hgSub hP
    let qStar : Fin K → ℝ := fun k ↦
      if k ∈ S then Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k
      else 0
    have hqStar_mem : qStar ∈ subsetBudgetSet P S := by
      rw [mem_subsetBudgetSet_iff]
      refine ⟨?_, fun k hkS ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (hkS hk), ?_⟩
      · intro k
        by_cases hkS : k ∈ S
        · simp only [qStar, hkS, ↓reduceIte]
          exact Optimization.waterfillingAlloc_nonneg _ _ _ k
        · simp [qStar, hkS]
      · have hcongr :
            ∑ k ∈ S, qStar k =
              ∑ k ∈ S, Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun hkS ↦ False.elim (hkS hk)
        rw [hcongr, Optimization.sum_waterfillingAlloc]
        exact htot
    have hle_star : subsetUtility g sigmaSq S qStar ≤ subsetUtility g sigmaSq S q :=
      hq_max qStar hqStar_mem
    rw [subsetUtility_eq_sum_logb, subsetUtility_eq_sum_logb] at hle_star
    have hcongr_star :
        ∑ k ∈ S, (1 : ℝ) * Real.logb 2 (1 + (g k / sigmaSq) * qStar k) =
          ∑ k ∈ S,
            (1 : ℝ) * Real.logb 2
              (1 + (g k / sigmaSq) *
                Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [qStar, hk]
    rw [hcongr_star] at hle_star
    have hmax_le :
        IsMaxOn (fun r : Fin K → ℝ ↦ ∑ k ∈ S, (1 : ℝ) * Real.logb 2 (1 + (g k / sigmaSq) * r k))
          {r : Fin K → ℝ | (∀ k ∈ S, 0 ≤ r k) ∧ ∑ k ∈ S, r k ≤ P} q := by
      intro r hr
      exact (Optimization.isMaxOn_waterfillingAlloc_logb hw hgSub hlam htot hr).trans hle_star
    have hq_le_set :
        q ∈ {r : Fin K → ℝ | (∀ k ∈ S, 0 ≤ r k) ∧ ∑ k ∈ S, r k ≤ P} := by
      rw [mem_subsetBudgetSet_iff] at hq_mem
      exact ⟨fun k _ ↦ hq_mem.1 k, hq_mem.2.2.le⟩
    have heq := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb
      hw hgSub hlam htot hq_le_set hmax_le
    rw [isSubsetWaterfilling_def]
    exact ⟨hq_mem, lam, hlam, fun k hk ↦ heq hk⟩

/-- Existence and uniqueness of the interference-free water-filling allocation on a nonempty
carrier subset $S$. -/
theorem existsUnique_isSubsetWaterfilling {g : Fin K → ℝ} {P sigmaSq : ℝ} {S : Finset (Fin K)}
    (hS : S.Nonempty) (hg : ∀ k ∈ S, 0 < g k) (hP : 0 < P) (hsigma : 0 < sigmaSq) :
    ∃! q : Fin K → ℝ, IsSubsetWaterfilling g P sigmaSq S q := by
  have hgSub : ∀ k ∈ S, 0 < g k / sigmaSq := fun k hk ↦ div_pos (hg k hk) hsigma
  have hw : ∀ k ∈ S, 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  obtain ⟨lam, ⟨hlam, htot⟩, _⟩ :=
    Optimization.existsUnique_waterLevel hS hw hgSub hP
  let qStar : Fin K → ℝ := fun k ↦
    if k ∈ S then Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k
    else 0
  have hqStar_mem : qStar ∈ subsetBudgetSet P S := by
    rw [mem_subsetBudgetSet_iff]
    refine ⟨?_, fun k hkS ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim (hkS hk), ?_⟩
    · intro k
      by_cases hkS : k ∈ S
      · simp only [qStar, hkS, ↓reduceIte]
        exact Optimization.waterfillingAlloc_nonneg _ _ _ k
      · simp [qStar, hkS]
    · have hcongr :
          ∑ k ∈ S, qStar k =
            ∑ k ∈ S, Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k :=
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun hkS ↦ False.elim (hkS hk)
      rw [hcongr, Optimization.sum_waterfillingAlloc]
      exact htot
  have hqStar_wf : IsSubsetWaterfilling g P sigmaSq S qStar := by
    rw [isSubsetWaterfilling_def]
    exact ⟨hqStar_mem, lam, hlam,
      fun k hk ↦ ite_eq_left_iff.mpr fun hkS ↦ False.elim (hkS hk)⟩
  refine ⟨qStar, hqStar_wf, fun q hq ↦ ?_⟩
  have hmax_q := (isSubsetWaterfilling_iff_isMaxOn hS hg hP hsigma).mp hq
  have hq_le_set :
      q ∈ {r : Fin K → ℝ | (∀ k ∈ S, 0 ≤ r k) ∧ ∑ k ∈ S, r k ≤ P} := by
    rw [mem_subsetBudgetSet_iff] at hmax_q
    exact ⟨fun k _ ↦ hmax_q.1.1 k, hmax_q.1.2.2.le⟩
  have hmax_on :
      IsMaxOn (fun r : Fin K → ℝ ↦ ∑ k ∈ S, (1 : ℝ) * Real.logb 2 (1 + (g k / sigmaSq) * r k))
        {r : Fin K → ℝ | (∀ k ∈ S, 0 ≤ r k) ∧ ∑ k ∈ S, r k ≤ P} q := by
    intro r hr
    have hr_le_star := Optimization.isMaxOn_waterfillingAlloc_logb hw hgSub hlam htot hr
    have hstar_le_q :
        subsetUtility g sigmaSq S qStar ≤ subsetUtility g sigmaSq S q :=
      hmax_q.2 qStar hqStar_mem
    rw [subsetUtility_eq_sum_logb, subsetUtility_eq_sum_logb] at hstar_le_q
    have hcongr_star :
        ∑ k ∈ S, (1 : ℝ) * Real.logb 2 (1 + (g k / sigmaSq) * qStar k) =
          ∑ k ∈ S,
            (1 : ℝ) * Real.logb 2
              (1 + (g k / sigmaSq) *
                Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [qStar, hk]
    rw [hcongr_star] at hstar_le_q
    exact hr_le_star.trans hstar_le_q
  have heq := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb
    hw hgSub hlam htot hq_le_set hmax_on
  have hq_mem : q ∈ subsetBudgetSet P S := ((isSubsetWaterfilling_def g P sigmaSq S q).mp hq).1
  funext k
  by_cases hkS : k ∈ S
  · simpa [qStar, hkS] using heq hkS
  · have hq0 := (mem_subsetBudgetSet_iff.mp hq_mem).2.1 k hkS
    simp [qStar, hkS, hq0]

private lemma subsetWaterfilling_active_coord {g : Fin K → ℝ} {P sigmaSq : ℝ}
    {S : Finset (Fin K)} {q : Fin K → ℝ}
    (hS : S.Nonempty) (hg : ∀ k ∈ S, 0 < g k) (hP : 0 < P) (hsigma : 0 < sigmaSq)
    (hactive : ∀ k ∈ S, (S.card : ℝ) / g k - P / sigmaSq < ∑ l ∈ S, 1 / g l)
    (hq : IsSubsetWaterfilling g P sigmaSq S q) :
    ∀ k ∈ S, q k = (P + sigmaSq * ∑ l ∈ S, 1 / g l) / (S.card : ℝ) - sigmaSq / g k := by
  have hgSub : ∀ k ∈ S, 0 < g k / sigmaSq := fun k hk ↦ div_pos (hg k hk) hsigma
  have hw : ∀ k ∈ S, 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hinv_sum_pos : 0 < ∑ l ∈ S, 1 / g l :=
    Finset.sum_pos (fun l hl ↦ one_div_pos.mpr (hg l hl)) hS
  let invLamStar : ℝ := (P + sigmaSq * ∑ l ∈ S, 1 / g l) / (S.card : ℝ)
  have hinvLamStar_pos : 0 < invLamStar := by
    dsimp [invLamStar]
    positivity
  let lamStar : ℝ := 1 / invLamStar
  have hlamStar_pos : 0 < lamStar := one_div_pos.mpr hinvLamStar_pos
  have hdiff_pos : ∀ k ∈ S, 0 < invLamStar - sigmaSq / g k := by
    intro k hk
    have hact := hactive k hk
    have hmul : sigmaSq * ((S.card : ℝ) / g k - P / sigmaSq) < sigmaSq * ∑ l ∈ S, 1 / g l :=
      mul_lt_mul_of_pos_left hact hsigma
    have hsigma_ne : sigmaSq ≠ 0 := hsigma.ne'
    have hrewrite : sigmaSq * ((S.card : ℝ) / g k - P / sigmaSq) =
        (S.card : ℝ) * (sigmaSq / g k) - P := by
      field_simp [hsigma_ne]
    rw [hrewrite] at hmul
    have hlt : sigmaSq / g k < invLamStar := by
      dsimp [invLamStar]
      rw [lt_div_iff₀ hcard_pos]
      linarith
    linarith
  have htot_star :
      Optimization.waterLevelTotal (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) S lamStar = P := by
    rw [Optimization.waterLevelTotal_def]
    have hcongr :
        ∑ k ∈ S, max 0 ((1 : ℝ) / lamStar - 1 / (g k / sigmaSq)) =
          ∑ k ∈ S, (invLamStar - sigmaSq / g k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h1 : (1 : ℝ) / lamStar = invLamStar := one_div_one_div invLamStar
      have h2 : (1 : ℝ) / (g k / sigmaSq) = sigmaSq / g k := one_div_div (g k) sigmaSq
      rw [h1, h2, max_eq_right (hdiff_pos k hk).le]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_div : ∑ k ∈ S, sigmaSq / g k = sigmaSq * ∑ k ∈ S, 1 / g k := by
      simp only [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
    rw [hsum_div]
    dsimp [invLamStar]
    have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hcard_ne]
    ring
  rw [isSubsetWaterfilling_def] at hq
  obtain ⟨hq_mem, lam, hlam, hq_eq⟩ := hq
  have htot :
      Optimization.waterLevelTotal (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) S lam = P := by
    rw [← Optimization.sum_waterfillingAlloc]
    have hcongr :
        ∑ k ∈ S, Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k =
          ∑ k ∈ S, q k :=
      Finset.sum_congr rfl fun k hk ↦ (hq_eq k hk).symm
    rw [hcongr]
    exact (mem_subsetBudgetSet_iff.mp hq_mem).2.2
  obtain ⟨_, _, huniq⟩ := Optimization.existsUnique_waterLevel hS hw hgSub hP
  have hlam_eq : lam = lamStar :=
    (huniq lam ⟨hlam, htot⟩).trans (huniq lamStar ⟨hlamStar_pos, htot_star⟩).symm
  intro k hk
  rw [hq_eq k hk, hlam_eq, Optimization.waterfillingAlloc_apply]
  have h1 : (1 : ℝ) / lamStar = invLamStar := one_div_one_div invLamStar
  have h2 : (1 : ℝ) / (g k / sigmaSq) = sigmaSq / g k := one_div_div (g k) sigmaSq
  rw [h1, h2, max_eq_right (hdiff_pos k hk).le]

/-- Under the active water-filling condition on a carrier subset $S$, every carrier $k \in S$
receives strictly positive power. -/
theorem subsetWaterfilling_pos_of_active {g : Fin K → ℝ} {P sigmaSq : ℝ} {S : Finset (Fin K)}
    {q : Fin K → ℝ}
    (hS : S.Nonempty) (hg : ∀ k ∈ S, 0 < g k) (hP : 0 < P) (hsigma : 0 < sigmaSq)
    (hactive : ∀ k ∈ S, (S.card : ℝ) / g k - P / sigmaSq < ∑ l ∈ S, 1 / g l)
    (hq : IsSubsetWaterfilling g P sigmaSq S q) :
    ∀ k ∈ S, 0 < q k := by
  have hcoord := subsetWaterfilling_active_coord hS hg hP hsigma hactive hq
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  intro k hk
  rw [hcoord k hk]
  have hact := hactive k hk
  have hmul : sigmaSq * ((S.card : ℝ) / g k - P / sigmaSq) < sigmaSq * ∑ l ∈ S, 1 / g l :=
    mul_lt_mul_of_pos_left hact hsigma
  have hsigma_ne : sigmaSq ≠ 0 := hsigma.ne'
  have hrewrite : sigmaSq * ((S.card : ℝ) / g k - P / sigmaSq) =
      (S.card : ℝ) * (sigmaSq / g k) - P := by
    field_simp [hsigma_ne]
  rw [hrewrite] at hmul
  have hlt : sigmaSq / g k < (P + sigmaSq * ∑ l ∈ S, 1 / g l) / (S.card : ℝ) := by
    rw [lt_div_iff₀ hcard_pos]
    linarith
  linarith

/-- Closed-form interference-free water-filling utility on an active carrier subset $S$. -/
theorem subsetWaterfilling_eq_closed_form {g : Fin K → ℝ} {P sigmaSq : ℝ} {S : Finset (Fin K)}
    {q : Fin K → ℝ}
    (hS : S.Nonempty) (hg : ∀ k ∈ S, 0 < g k) (hP : 0 < P) (hsigma : 0 < sigmaSq)
    (hactive : ∀ k ∈ S, (S.card : ℝ) / g k - P / sigmaSq < ∑ l ∈ S, 1 / g l)
    (hq : IsSubsetWaterfilling g P sigmaSq S q) :
    subsetUtility g sigmaSq S q =
      ∑ k ∈ S, Real.logb 2 ((g k / (S.card : ℝ)) * (P / sigmaSq + ∑ l ∈ S, 1 / g l)) := by
  have hcoord := subsetWaterfilling_active_coord hS hg hP hsigma hactive hq
  have hcard_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  have hsigma_ne : sigmaSq ≠ 0 := hsigma.ne'
  rw [subsetUtility_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hcoord k hk]
  congr 1
  have hgk_ne : g k ≠ 0 := (hg k hk).ne'
  field_simp [hcard_ne, hsigma_ne, hgk_ne]
  ring

end SubsetWaterfilling

end Papers.arxiv_2206_10211
