module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua
   Geng, Syed A. Jafar, "The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$
   User Interference Networks Is $\Theta(\sqrt{K})$", arXiv:2205.02216 (v2),
   https://arxiv.org/abs/2205.02216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.WithBot
import Mathlib.Algebra.BigOperators.Field

/-!
# System Model, TIN Rates, and GDoF Definitions

This module defines the $K$-user Gaussian interference network channel-strength topology model,
optimal and binary power-control sets, treating-interference-as-noise (TIN) finite-SNR user and
sum rates, and generalized degrees of freedom (GDoF) user and sum limits.

## Main declarations

* `Papers.arxiv_2205_02216.IsTopology`, `Papers.arxiv_2205_02216.TopologySet`:
  nonnegative $K \times K$ channel-strength matrices $\mathcal{A}_K$.
* `Papers.arxiv_2205_02216.IsPowerAlloc`, `Papers.arxiv_2205_02216.PowerAllocSet`,
  `Papers.arxiv_2205_02216.IsBinaryPowerAlloc`, `Papers.arxiv_2205_02216.BinaryPowerAllocSet`,
  `Papers.arxiv_2205_02216.binaryPowerAlloc`: optimal power-control exponents $\Omega^K$,
  binary power-control exponents $\Omega_b^K$, and subset indicator allocations
  $\boldsymbol{r}(\mathcal{S})$.
* `Papers.arxiv_2205_02216.linkPower`, `Papers.arxiv_2205_02216.userRate`,
  `Papers.arxiv_2205_02216.sumRate`, `Papers.arxiv_2205_02216.opcSumRate`,
  `Papers.arxiv_2205_02216.bpcSumRate`: finite-SNR TIN link power, user rate, sum rate, and
  optimal/binary power-control sum rates.
* `Papers.arxiv_2205_02216.interfererLevel`, `Papers.arxiv_2205_02216.maxInterference`,
  `Papers.arxiv_2205_02216.userGdof`, `Papers.arxiv_2205_02216.sumGdof`:
  asymptotic high-SNR GDoF expressions.
* `Papers.arxiv_2205_02216.tendsto_userRate_div_logb_atTop`,
  `Papers.arxiv_2205_02216.tendsto_sumRate_div_logb_atTop`: high-SNR limit connecting finite-SNR
  TIN rates to GDoF.

## Source correspondence

* `arXiv:2205.02216v2`, Section `sec:model`: `eq:alpha`, `eq:tinRate`, `eq:tinGDoF`,
  Subsection `sec:pwrctrl` (`eq:Rsumo`, `eq:Rsumb`).
* `arXiv:2205.02216v2`, Section `Key Lemmas`: subset binary allocation $\boldsymbol{r}(\mathcal{S})$
  in `eq:dsumb_lbd` and Subsection `sec:proofCor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02216

open Filter Topology

/-! ### Network Topologies -/

/-- A $K \times K$ real matrix represents a valid interference network topology when all direct
and cross-channel strength parameters are nonnegative. -/
def IsTopology {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  ∀ i j : Fin K, 0 ≤ α i j

@[simp]
theorem isTopology_iff {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} :
    IsTopology α ↔ ∀ i j : Fin K, 0 ≤ α i j := by rfl

theorem IsTopology.nonneg {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} (hα : IsTopology α)
    (i j : Fin K) : 0 ≤ α i j := hα i j

/-- The set $\mathcal{A}_K$ of all $K$-user interference network topologies. -/
def TopologySet (K : ℕ) : Set (Matrix (Fin K) (Fin K) ℝ) := {α | IsTopology α}

theorem topologySet_def (K : ℕ) : TopologySet K = {α | IsTopology α} := by rfl

@[simp]
theorem mem_topologySet_iff {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} :
    α ∈ TopologySet K ↔ IsTopology α := by rfl

/-- The zero matrix is a valid network topology. -/
theorem isTopology_zero (K : ℕ) : IsTopology (0 : Matrix (Fin K) (Fin K) ℝ) := by
  intro i j; simp

/-- The identity matrix is a valid network topology. -/
theorem isTopology_one (K : ℕ) : IsTopology (1 : Matrix (Fin K) (Fin K) ℝ) := by
  intro i j; rw [Matrix.one_apply]; split_ifs <;> norm_num

/-- The set of $K$-user network topologies is nonempty. -/
theorem topologySet_nonempty (K : ℕ) : (TopologySet K).Nonempty := ⟨1, isTopology_one K⟩

/-! ### Optimal and Binary Power Allocations -/

/-- A power-allocation vector in $[-\infty, 0]^K$ assigns to each user an extended real exponent
`r k ≤ 0`, where `⊥` represents $-\infty$ (switching the transmitter off). -/
def IsPowerAlloc {K : ℕ} (r : Fin K → WithBot ℝ) : Prop := ∀ k : Fin K, r k ≤ 0

@[simp]
theorem isPowerAlloc_iff {K : ℕ} {r : Fin K → WithBot ℝ} :
    IsPowerAlloc r ↔ ∀ k : Fin K, r k ≤ 0 := by rfl

/-- The set $\Omega^K$ of all valid power allocations for a $K$-user network. -/
def PowerAllocSet (K : ℕ) : Set (Fin K → WithBot ℝ) := {r | IsPowerAlloc r}

theorem powerAllocSet_def (K : ℕ) : PowerAllocSet K = {r | IsPowerAlloc r} := by rfl

@[simp]
theorem mem_powerAllocSet_iff {K : ℕ} {r : Fin K → WithBot ℝ} :
    r ∈ PowerAllocSet K ↔ IsPowerAlloc r := by rfl

/-- A binary power-allocation vector restricts every user's power exponent to `⊥` ($-\infty$,
switched off) or `0` (full power). -/
def IsBinaryPowerAlloc {K : ℕ} (r : Fin K → WithBot ℝ) : Prop :=
  ∀ k : Fin K, r k = ⊥ ∨ r k = 0

@[simp]
theorem isBinaryPowerAlloc_iff {K : ℕ} {r : Fin K → WithBot ℝ} :
    IsBinaryPowerAlloc r ↔ ∀ k : Fin K, r k = ⊥ ∨ r k = 0 := by rfl

/-- The set $\Omega_b^K$ of all binary power allocations for a $K$-user network. -/
def BinaryPowerAllocSet (K : ℕ) : Set (Fin K → WithBot ℝ) := {r | IsBinaryPowerAlloc r}

theorem binaryPowerAllocSet_def (K : ℕ) : BinaryPowerAllocSet K = {r | IsBinaryPowerAlloc r} := by
  rfl

@[simp]
theorem mem_binaryPowerAllocSet_iff {K : ℕ} {r : Fin K → WithBot ℝ} :
    r ∈ BinaryPowerAllocSet K ↔ IsBinaryPowerAlloc r := by rfl

/-- The binary power allocation $\boldsymbol{r}(\mathcal{S})$ that activates transmitters in `S`
at full power (`0`) and switches off transmitters outside `S` (`⊥`). -/
def binaryPowerAlloc {K : ℕ} (S : Finset (Fin K)) : Fin K → WithBot ℝ :=
  fun k ↦ if k ∈ S then 0 else ⊥

theorem binaryPowerAlloc_def {K : ℕ} (S : Finset (Fin K)) :
    binaryPowerAlloc S = fun k ↦ if k ∈ S then 0 else ⊥ := by rfl

@[simp]
theorem binaryPowerAlloc_apply {K : ℕ} (S : Finset (Fin K)) (k : Fin K) :
    binaryPowerAlloc S k = if k ∈ S then 0 else ⊥ := by rfl

theorem binaryPowerAlloc_of_mem {K : ℕ} {S : Finset (Fin K)} {k : Fin K} (hk : k ∈ S) :
    binaryPowerAlloc S k = 0 := by simp [hk]

theorem binaryPowerAlloc_of_notMem {K : ℕ} {S : Finset (Fin K)} {k : Fin K} (hk : k ∉ S) :
    binaryPowerAlloc S k = ⊥ := by simp [hk]

/-- Every binary power allocation is a valid power allocation. -/
theorem IsBinaryPowerAlloc.isPowerAlloc {K : ℕ} {r : Fin K → WithBot ℝ}
    (hr : IsBinaryPowerAlloc r) : IsPowerAlloc r := by
  intro k; rcases hr k with hk | hk <;> simp [hk]

/-- Binary power allocations form a subset of all valid power allocations. -/
theorem binaryPowerAllocSet_subset_powerAllocSet (K : ℕ) :
    BinaryPowerAllocSet K ⊆ PowerAllocSet K := fun _ hr ↦ hr.isPowerAlloc

/-- For every active user subset `S`, `binaryPowerAlloc S` is a binary power allocation. -/
theorem isBinaryPowerAlloc_binaryPowerAlloc {K : ℕ} (S : Finset (Fin K)) :
    IsBinaryPowerAlloc (binaryPowerAlloc S) := by
  intro k; by_cases hk : k ∈ S <;> simp [hk]

theorem binaryPowerAlloc_mem_binaryPowerAllocSet {K : ℕ} (S : Finset (Fin K)) :
    binaryPowerAlloc S ∈ BinaryPowerAllocSet K := isBinaryPowerAlloc_binaryPowerAlloc S

theorem binaryPowerAlloc_mem_powerAllocSet {K : ℕ} (S : Finset (Fin K)) :
    binaryPowerAlloc S ∈ PowerAllocSet K := (isBinaryPowerAlloc_binaryPowerAlloc S).isPowerAlloc

/-- A vector belongs to `BinaryPowerAllocSet K` if and only if it equals `binaryPowerAlloc S` for
some active subset `S`. -/
theorem mem_binaryPowerAllocSet_iff_exists_finset {K : ℕ} {r : Fin K → WithBot ℝ} :
    r ∈ BinaryPowerAllocSet K ↔ ∃ S : Finset (Fin K), r = binaryPowerAlloc S := by
  constructor
  · intro hr
    classical
    refine ⟨Finset.univ.filter (fun k ↦ r k = 0), ?_⟩
    ext k
    rcases hr k with hk | hk
    · have hne : (⊥ : WithBot ℝ) ≠ 0 := WithBot.bot_ne_coe
      simp [hk, hne]
    · simp [hk]
  · rintro ⟨S, rfl⟩; exact isBinaryPowerAlloc_binaryPowerAlloc S

theorem binaryPowerAllocSet_eq_range (K : ℕ) :
    BinaryPowerAllocSet K = Set.range (binaryPowerAlloc (K := K)) := by
  ext r; rw [mem_binaryPowerAllocSet_iff_exists_finset, Set.mem_range]; tauto

/-- The set of binary power allocations on `K` users is finite. -/
theorem binaryPowerAllocSet_finite (K : ℕ) : (BinaryPowerAllocSet K).Finite := by
  rw [binaryPowerAllocSet_eq_range]; exact Set.finite_range _

/-- The set of binary power allocations on `K` users is nonempty. -/
theorem binaryPowerAllocSet_nonempty (K : ℕ) : (BinaryPowerAllocSet K).Nonempty :=
  ⟨binaryPowerAlloc ∅, binaryPowerAlloc_mem_binaryPowerAllocSet ∅⟩

/-- The set of valid power allocations on `K` users is nonempty. -/
theorem powerAllocSet_nonempty (K : ℕ) : (PowerAllocSet K).Nonempty :=
  (binaryPowerAllocSet_nonempty K).mono (binaryPowerAllocSet_subset_powerAllocSet K)

/-! ### Link Power and Finite-SNR TIN Rates -/

/-- Received link power $P^{a + r_k}$ at SNR parameter `P`, channel exponent `a`, and power
exponent `rk` (equal to `0` when the transmitter is switched off at `rk = ⊥`). -/
noncomputable def linkPower (P a : ℝ) (rk : WithBot ℝ) : ℝ :=
  match rk with
  | ⊥ => 0
  | (x : ℝ) => P ^ (a + x)

theorem linkPower_def (P a : ℝ) (rk : WithBot ℝ) :
    linkPower P a rk = match rk with | ⊥ => 0 | (x : ℝ) => P ^ (a + x) := by rfl

@[simp]
theorem linkPower_bot (P a : ℝ) : linkPower P a ⊥ = 0 := by rfl

@[simp]
theorem linkPower_coe (P a x : ℝ) : linkPower P a (x : WithBot ℝ) = P ^ (a + x) := by rfl

@[simp]
theorem linkPower_zero (P a : ℝ) : linkPower P a 0 = P ^ a := by
  rw [← WithBot.coe_zero, linkPower_coe, add_zero]

theorem linkPower_binaryPowerAlloc {K : ℕ} (P a : ℝ) (S : Finset (Fin K)) (k : Fin K) :
    linkPower P a (binaryPowerAlloc S k) = if k ∈ S then P ^ a else 0 := by
  by_cases hk : k ∈ S <;> simp [hk]

/-- For nonnegative `P`, link power is always nonnegative. -/
theorem linkPower_nonneg {P : ℝ} (hP : 0 ≤ P) (a : ℝ) (rk : WithBot ℝ) :
    0 ≤ linkPower P a rk := by
  cases rk with
  | bot => simp
  | coe x => exact Real.rpow_nonneg hP (a + x)

/-- For `1 ≤ P` and `rk ≤ 0`, `linkPower P a rk` never exceeds full-power `P ^ a`. -/
theorem linkPower_le_rpow_of_le_zero {P : ℝ} (hP : 1 ≤ P) (a : ℝ) {rk : WithBot ℝ}
    (hrk : rk ≤ 0) : linkPower P a rk ≤ P ^ a := by
  cases rk with
  | bot => simp only [linkPower_bot]; exact Real.rpow_nonneg (by linarith) a
  | coe x =>
    simp only [linkPower_coe]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith [WithBot.coe_le_coe.mp hrk])

/-- Achievable finite-SNR rate of user `i` under power allocation `r` when treating interference
as noise. -/
noncomputable def userRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) : ℝ :=
  Real.logb 2
    (1 + linkPower P (α i i) (r i) /
      (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)))

theorem userRate_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) :
    userRate α P r i =
      Real.logb 2
        (1 + linkPower P (α i i) (r i) /
          (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k))) := by rfl

/-- Switching transmitter `i` off (`r i = ⊥`) yields zero rate for user `i`. -/
theorem userRate_bot {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    {r : Fin K → WithBot ℝ} {i : Fin K} (hi : r i = ⊥) : userRate α P r i = 0 := by
  simp [userRate, hi]

/-- Explicit TIN user-rate formula when transmitter `i` uses a finite power exponent `ri`. -/
theorem userRate_coe {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    {r : Fin K → WithBot ℝ} {i : Fin K} {ri : ℝ} (hi : r i = ri) :
    userRate α P r i =
      Real.logb 2
        (1 + P ^ (α i i + ri) /
          (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k))) := by
  simp [userRate, hi]

/-- For nonnegative `P`, every user's TIN rate is nonnegative. -/
theorem userRate_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : 0 ≤ P)
    (r : Fin K → WithBot ℝ) (i : Fin K) : 0 ≤ userRate α P r i := by
  rw [userRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
    Finset.sum_nonneg (fun k _ ↦ linkPower_nonneg hP _ _)
  have hdiv : 0 ≤ linkPower P (α i i) (r i) /
      (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) :=
    div_nonneg (linkPower_nonneg hP _ _) (by linarith)
  linarith

/-- For `1 ≤ P` and any valid power allocation `r`, user `i`'s TIN rate is bounded above by the
interference-free full-power rate $\log_2(1 + P^{\alpha_{ii}})$. -/
theorem userRate_le_logb_one_add_rpow {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) {r : Fin K → WithBot ℝ} (hr : IsPowerAlloc r) (i : Fin K) :
    userRate α P r i ≤ Real.logb 2 (1 + P ^ (α i i)) := by
  rw [userRate_def]
  have hP0 : 0 ≤ P := by linarith
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
    Finset.sum_nonneg (fun k _ ↦ linkPower_nonneg hP0 _ _)
  have hnum_nonneg : 0 ≤ linkPower P (α i i) (r i) := linkPower_nonneg hP0 _ _
  have hnum_le : linkPower P (α i i) (r i) ≤ P ^ (α i i) :=
    linkPower_le_rpow_of_le_zero hP (α i i) (hr i)
  have hquot : linkPower P (α i i) (r i) /
      (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) ≤ P ^ (α i i) :=
    (div_le_div_of_nonneg_left hnum_nonneg zero_lt_one (by linarith)).trans
      ((div_one _).le.trans hnum_le)
  have hdiv_nonneg : 0 ≤ linkPower P (α i i) (r i) /
      (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) :=
    div_nonneg hnum_nonneg (by linarith)
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Sum rate $R_\Sigma(\boldsymbol{\alpha}, P, \boldsymbol{r})$ achieved across all $K$ users by
power control and treating interference as noise. -/
noncomputable def sumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    (r : Fin K → WithBot ℝ) : ℝ := ∑ i : Fin K, userRate α P r i

theorem sumRate_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    (r : Fin K → WithBot ℝ) : sumRate α P r = ∑ i : Fin K, userRate α P r i := by rfl

/-- For nonnegative `P`, the TIN sum rate is nonnegative. -/
theorem sumRate_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : 0 ≤ P)
    (r : Fin K → WithBot ℝ) : 0 ≤ sumRate α P r :=
  Finset.sum_nonneg (fun i _ ↦ userRate_nonneg α hP r i)

/-- Activating only user `i` at full power yields sum rate $\log_2(1 + P^{\alpha_{ii}})$. -/
theorem sumRate_binaryPowerAlloc_singleton {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    (i : Fin K) : sumRate α P (binaryPowerAlloc {i}) = Real.logb 2 (1 + P ^ (α i i)) := by
  rw [sumRate_def, Finset.sum_eq_single i]
  · rw [userRate_def]
    have hsum : ∑ k ∈ Finset.univ.erase i,
        linkPower P (α i k) (binaryPowerAlloc {i} k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [(Finset.mem_erase.mp hk).1]
    rw [hsum]; simp
  · intro j _ hji; exact userRate_bot α P (by simp [hji])
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Optimal power-control (OPC) TIN sum rate $R_{\Sigma, o}(\boldsymbol{\alpha}, P)$. -/
noncomputable def opcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) : ℝ :=
  sSup (sumRate α P '' PowerAllocSet K)

theorem opcSumRate_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) :
    opcSumRate α P = sSup (sumRate α P '' PowerAllocSet K) := by rfl

/-- Binary power-control (BPC) TIN sum rate $R_{\Sigma, b}(\boldsymbol{\alpha}, P)$. -/
noncomputable def bpcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) : ℝ :=
  sSup (sumRate α P '' BinaryPowerAllocSet K)

theorem bpcSumRate_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) :
    bpcSumRate α P = sSup (sumRate α P '' BinaryPowerAllocSet K) := by rfl

/-- For `1 ≤ P`, the set of TIN sum rates achievable under all valid power allocations is bounded
above. -/
theorem bddAbove_image_sumRate_powerAllocSet {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) : BddAbove (sumRate α P '' PowerAllocSet K) := by
  refine ⟨∑ i : Fin K, Real.logb 2 (1 + P ^ (α i i)), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact Finset.sum_le_sum (fun i _ ↦ userRate_le_logb_one_add_rpow α hP hr i)

/-- The set of TIN sum rates achievable under binary power allocations is always bounded above. -/
theorem bddAbove_image_sumRate_binaryPowerAllocSet {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) : BddAbove (sumRate α P '' BinaryPowerAllocSet K) :=
  ((binaryPowerAllocSet_finite K).image (sumRate α P)).bddAbove

/-- For `1 ≤ P`, every valid power allocation achieves sum rate at most `opcSumRate α P`. -/
theorem sumRate_le_opcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : 1 ≤ P)
    {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K) :
    sumRate α P r ≤ opcSumRate α P :=
  le_csSup (bddAbove_image_sumRate_powerAllocSet α hP) ⟨r, hr, rfl⟩

/-- Every binary power allocation achieves sum rate at most `bpcSumRate α P`. -/
theorem sumRate_le_bpcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    {r : Fin K → WithBot ℝ} (hr : r ∈ BinaryPowerAllocSet K) :
    sumRate α P r ≤ bpcSumRate α P :=
  le_csSup (bddAbove_image_sumRate_binaryPowerAllocSet α P) ⟨r, hr, rfl⟩

theorem sumRate_binaryPowerAlloc_le_bpcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ)
    (S : Finset (Fin K)) : sumRate α P (binaryPowerAlloc S) ≤ bpcSumRate α P :=
  sumRate_le_bpcSumRate α P (binaryPowerAlloc_mem_binaryPowerAllocSet S)

/-- `bpcSumRate α P` equals the finite maximum over all active subsets `S ⊆ Fin K`. -/
theorem bpcSumRate_eq_sup'_univ {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) :
    bpcSumRate α P =
      (Finset.univ : Finset (Finset (Fin K))).sup' Finset.univ_nonempty
        (fun S ↦ sumRate α P (binaryPowerAlloc S)) := by
  have himg : sumRate α P '' BinaryPowerAllocSet K =
      (fun S ↦ sumRate α P (binaryPowerAlloc S)) ''
        ↑(Finset.univ : Finset (Finset (Fin K))) := by
    rw [binaryPowerAllocSet_eq_range, Finset.coe_univ, Set.image_univ, ← Set.range_comp]; rfl
  rw [bpcSumRate_def, himg, ← Finset.sup'_eq_csSup_image]

/-- There exists a binary power allocation attaining `bpcSumRate α P`. -/
theorem exists_mem_binaryPowerAllocSet_sumRate_eq_bpcSumRate {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) :
    ∃ r ∈ BinaryPowerAllocSet K, sumRate α P r = bpcSumRate α P := by
  rw [bpcSumRate_eq_sup'_univ]
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun S : Finset (Fin K) ↦ sumRate α P (binaryPowerAlloc S))
  exact ⟨binaryPowerAlloc S, binaryPowerAlloc_mem_binaryPowerAllocSet S, hS.symm⟩

/-- There exists an active subset `S` whose binary power allocation attains `bpcSumRate α P`. -/
theorem exists_finset_sumRate_binaryPowerAlloc_eq_bpcSumRate {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) :
    ∃ S : Finset (Fin K), sumRate α P (binaryPowerAlloc S) = bpcSumRate α P := by
  obtain ⟨r, hr, hreq⟩ := exists_mem_binaryPowerAllocSet_sumRate_eq_bpcSumRate α P
  obtain ⟨S, rfl⟩ := mem_binaryPowerAllocSet_iff_exists_finset.mp hr
  exact ⟨S, hreq⟩

theorem bpcSumRate_le_iff {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) {c : ℝ} :
    bpcSumRate α P ≤ c ↔ ∀ S : Finset (Fin K), sumRate α P (binaryPowerAlloc S) ≤ c := by
  rw [bpcSumRate_eq_sup'_univ, Finset.sup'_le_iff]; simp

theorem opcSumRate_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ opcSumRate α P := by
  rw [opcSumRate_def]; exact Real.sSup_nonneg (by rintro _ ⟨r, _, rfl⟩; exact sumRate_nonneg α hP r)

theorem bpcSumRate_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ bpcSumRate α P := by
  rw [bpcSumRate_def]; exact Real.sSup_nonneg (by rintro _ ⟨r, _, rfl⟩; exact sumRate_nonneg α hP r)

/-- For `1 ≤ P`, binary power-control sum rate never exceeds optimal power-control sum rate. -/
theorem bpcSumRate_le_opcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP : 1 ≤ P) :
    bpcSumRate α P ≤ opcSumRate α P :=
  csSup_le_csSup (bddAbove_image_sumRate_powerAllocSet α hP)
    ((binaryPowerAllocSet_nonempty K).image (sumRate α P))
    (Set.image_mono (binaryPowerAllocSet_subset_powerAllocSet K))

/-- For `1 ≤ P`, optimal power-control sum rate is at most `K` times binary power-control sum
rate. -/
theorem opcSumRate_le_card_mul_bpcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) : opcSumRate α P ≤ (K : ℝ) * bpcSumRate α P := by
  rw [opcSumRate_def]
  apply csSup_le ((powerAllocSet_nonempty K).image (sumRate α P))
  rintro _ ⟨r, hr, rfl⟩
  calc
    sumRate α P r ≤ ∑ i : Fin K, Real.logb 2 (1 + P ^ (α i i)) :=
      Finset.sum_le_sum (fun i _ ↦ userRate_le_logb_one_add_rpow α hP hr i)
    _ ≤ ∑ _i : Fin K, bpcSumRate α P := Finset.sum_le_sum (fun i _ ↦ by
      rw [← sumRate_binaryPowerAlloc_singleton α P i]
      exact sumRate_binaryPowerAlloc_le_bpcSumRate α P {i})
    _ = (K : ℝ) * bpcSumRate α P := by simp

/-! ### Generalized Degrees of Freedom (GDoF) and High-SNR Limit -/

/-- Nonnegative interference exponent $(\alpha_{ik} + r_k)^+$ contributed by interferer `k` with
link strength `a` and power exponent `rk` (`0` when `rk = ⊥`). -/
noncomputable def interfererLevel (a : ℝ) (rk : WithBot ℝ) : ℝ :=
  match rk with
  | ⊥ => 0
  | (x : ℝ) => max 0 (a + x)

theorem interfererLevel_def (a : ℝ) (rk : WithBot ℝ) :
    interfererLevel a rk = match rk with | ⊥ => 0 | (x : ℝ) => max 0 (a + x) := by rfl

@[simp]
theorem interfererLevel_bot (a : ℝ) : interfererLevel a ⊥ = 0 := by rfl

@[simp]
theorem interfererLevel_coe (a x : ℝ) : interfererLevel a (x : WithBot ℝ) = max 0 (a + x) := by
  rfl

@[simp]
theorem interfererLevel_zero (a : ℝ) : interfererLevel a 0 = max 0 a := by
  rw [← WithBot.coe_zero, interfererLevel_coe, add_zero]

theorem interfererLevel_nonneg (a : ℝ) (rk : WithBot ℝ) : 0 ≤ interfererLevel a rk := by
  cases rk with
  | bot => simp
  | coe x => exact le_max_left 0 (a + x)

theorem interfererLevel_binaryPowerAlloc {K : ℕ} (a : ℝ) (S : Finset (Fin K)) (k : Fin K) :
    interfererLevel a (binaryPowerAlloc S k) = if k ∈ S then max 0 a else 0 := by
  by_cases hk : k ∈ S <;> simp [hk]

private lemma fold_max_eq_zero_or_exists_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    s.fold max 0 f = 0 ∨ ∃ k ∈ s, s.fold max 0 f = f k := by
  classical
  induction s using Finset.induction with
  | empty => left; simp
  | @insert a s has ih =>
    rw [Finset.fold_insert has]
    rcases le_total (f a) (s.fold max 0 f) with hle | hle
    · rw [max_eq_right hle]
      rcases ih with h0 | ⟨k, hks, hkeq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨k, Finset.mem_insert_of_mem hks, hkeq⟩
    · rw [max_eq_left hle]
      exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

/-- Maximum interference GDoF level $\max_{k \ne i} (\alpha_{ik} + r_k)^+$ experienced at
receiver `i` (equal to the noise floor `0` when no interferers exist, e.g. for $K = 1$). -/
noncomputable def maxInterference {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) : ℝ :=
  (Finset.univ.erase i).fold max 0 (fun k ↦ interfererLevel (α i k) (r k))

theorem maxInterference_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) :
    maxInterference α r i =
      (Finset.univ.erase i).fold max 0 (fun k ↦ interfererLevel (α i k) (r k)) := by rfl

theorem maxInterference_le_iff {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    {r : Fin K → WithBot ℝ} {i : Fin K} {c : ℝ} :
    maxInterference α r i ≤ c ↔
      0 ≤ c ∧ ∀ k : Fin K, k ≠ i → interfererLevel (α i k) (r k) ≤ c := by
  rw [maxInterference_def, Finset.fold_max_le]; simp

theorem lt_maxInterference_iff {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    {r : Fin K → WithBot ℝ} {i : Fin K} {c : ℝ} :
    c < maxInterference α r i ↔
      c < 0 ∨ ∃ k : Fin K, k ≠ i ∧ c < interfererLevel (α i k) (r k) := by
  rw [maxInterference_def, Finset.lt_fold_max]; simp

theorem maxInterference_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) : 0 ≤ maxInterference α r i :=
  ((maxInterference_le_iff (α := α) (r := r) (i := i)
    (c := maxInterference α r i)).mp le_rfl).1

theorem interfererLevel_le_maxInterference {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) {i k : Fin K} (hk : k ≠ i) :
    interfererLevel (α i k) (r k) ≤ maxInterference α r i :=
  ((maxInterference_le_iff (α := α) (r := r) (i := i)
    (c := maxInterference α r i)).mp le_rfl).2 k hk

/-- `maxInterference α r i` is either `0` or achieved by some interferer `k ≠ i`. -/
theorem eq_zero_or_exists_eq_maxInterference {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) :
    maxInterference α r i = 0 ∨
      ∃ k : Fin K, k ≠ i ∧ maxInterference α r i = interfererLevel (α i k) (r k) := by
  rcases fold_max_eq_zero_or_exists_mem (Finset.univ.erase i)
    (fun k ↦ interfererLevel (α i k) (r k)) with h0 | ⟨k, hk, hkeq⟩
  · exact Or.inl h0
  · exact Or.inr ⟨k, (Finset.mem_erase.mp hk).1, hkeq⟩

/-- When `1 < K`, `maxInterference α r i` is achieved by at least one interferer `k ≠ i`. -/
theorem exists_ne_interfererLevel_eq_maxInterference {K : ℕ} (hK : 1 < K)
    (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → WithBot ℝ) (i : Fin K) :
    ∃ k : Fin K, k ≠ i ∧ interfererLevel (α i k) (r k) = maxInterference α r i := by
  rcases eq_zero_or_exists_eq_maxInterference α r i with h0 | ⟨k, hk, hkeq⟩
  · have hne : ∃ k : Fin K, k ≠ i := by
      by_cases hi0 : i.val = 0
      · refine ⟨⟨1, hK⟩, fun heq ↦ ?_⟩
        rw [Fin.ext_iff] at heq; dsimp at heq; omega
      · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
        rw [Fin.ext_iff] at heq; dsimp at heq; omega
    obtain ⟨k, hk⟩ := hne
    refine ⟨k, hk, ?_⟩
    have hle := interfererLevel_le_maxInterference α r hk
    have hge := interfererLevel_nonneg (α i k) (r k)
    linarith
  · exact ⟨k, hk, hkeq.symm⟩

theorem maxInterference_eq_zero_of_subsingleton {K : ℕ} [Subsingleton (Fin K)]
    (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → WithBot ℝ) (i : Fin K) :
    maxInterference α r i = 0 := by
  apply le_antisymm _ (maxInterference_nonneg α r i)
  rw [maxInterference_le_iff]
  exact ⟨le_rfl, fun k hk ↦ False.elim (hk (Subsingleton.elim k i))⟩

theorem maxInterference_mono {K : ℕ} {α α' : Matrix (Fin K) (Fin K) ℝ}
    {r r' : Fin K → WithBot ℝ} {i : Fin K}
    (h : ∀ k : Fin K, k ≠ i → interfererLevel (α i k) (r k) ≤ interfererLevel (α' i k) (r' k)) :
    maxInterference α r i ≤ maxInterference α' r' i := by
  rw [maxInterference_le_iff]
  exact ⟨maxInterference_nonneg α' r' i, fun k hk ↦
    (h k hk).trans (interfererLevel_le_maxInterference α' r' hk)⟩

theorem maxInterference_congr {K : ℕ} {α α' : Matrix (Fin K) (Fin K) ℝ}
    {r r' : Fin K → WithBot ℝ} {i : Fin K}
    (h : ∀ k : Fin K, k ≠ i → interfererLevel (α i k) (r k) = interfererLevel (α' i k) (r' k)) :
    maxInterference α r i = maxInterference α' r' i :=
  le_antisymm (maxInterference_mono (fun k hk ↦ (h k hk).le))
    (maxInterference_mono (fun k hk ↦ (h k hk).symm.le))

/-- User `i`'s GDoF $d_i(\boldsymbol{\alpha}, \boldsymbol{r})$ under power allocation `r` and
treating interference as noise. -/
noncomputable def userGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) : ℝ :=
  match r i with
  | ⊥ => 0
  | (ri : ℝ) => max 0 (α i i + ri - maxInterference α r i)

theorem userGdof_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) :
    userGdof α r i =
      match r i with | ⊥ => 0 | (ri : ℝ) => max 0 (α i i + ri - maxInterference α r i) := by
  rfl

/-- Switching transmitter `i` off (`r i = ⊥`) yields zero GDoF for user `i`. -/
theorem userGdof_bot {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    {r : Fin K → WithBot ℝ} {i : Fin K} (hi : r i = ⊥) : userGdof α r i = 0 := by
  simp [userGdof, hi]

/-- Explicit GDoF formula when transmitter `i` uses a finite power exponent `ri`. -/
theorem userGdof_coe {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    {r : Fin K → WithBot ℝ} {i : Fin K} {ri : ℝ} (hi : r i = ri) :
    userGdof α r i = max 0 (α i i + ri - maxInterference α r i) := by
  simp [userGdof, hi]

/-- Every user's GDoF is nonnegative. -/
theorem userGdof_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) : 0 ≤ userGdof α r i := by
  rw [userGdof_def]; cases r i with | bot => rfl | coe ri => exact le_max_left 0 _

/-- If user `i` achieves strictly positive GDoF, then transmitter `i` cannot be switched off and
its GDoF equals `α i i + ri - maxInterference α r i` without outer truncation. -/
theorem exists_coe_of_userGdof_pos {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    {r : Fin K → WithBot ℝ} {i : Fin K} (h : 0 < userGdof α r i) :
    ∃ ri : ℝ, r i = ri ∧ userGdof α r i = α i i + ri - maxInterference α r i := by
  cases hri : r i with
  | bot => rw [userGdof_bot α hri] at h; exact absurd h (lt_irrefl 0)
  | coe ri =>
    refine ⟨ri, rfl, ?_⟩
    rw [userGdof_coe α hri] at h ⊢
    have hpos : 0 < α i i + ri - maxInterference α r i := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at h; exact lt_irrefl 0 h
    exact max_eq_right hpos.le

/-- For any valid topology and power allocation, user `i`'s GDoF is at most the direct link
strength `α i i`. -/
theorem userGdof_le_diag {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} (hα : IsTopology α)
    {r : Fin K → WithBot ℝ} (hr : IsPowerAlloc r) (i : Fin K) :
    userGdof α r i ≤ α i i := by
  cases hri : r i with
  | bot => rw [userGdof_bot α hri]; exact hα i i
  | coe ri =>
    rw [userGdof_coe α hri]
    have hri0 : ri ≤ 0 := WithBot.coe_le_coe.mp (hri ▸ hr i)
    have hM : 0 ≤ maxInterference α r i := maxInterference_nonneg α r i
    exact max_le (hα i i) (by linarith)

/-- Under binary power allocation `binaryPowerAlloc S` on a valid topology, `maxInterference` at
receiver `i` equals the fold of `max` over active interferers `S.erase i`. -/
theorem maxInterference_binaryPowerAlloc_of_isTopology {K : ℕ}
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : IsTopology α) (S : Finset (Fin K)) (i : Fin K) :
    maxInterference α (binaryPowerAlloc S) i = (S.erase i).fold max 0 (fun k ↦ α i k) := by
  have hf0 : 0 ≤ (S.erase i).fold max 0 (fun k ↦ α i k) :=
    (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  apply le_antisymm
  · rw [maxInterference_le_iff]
    refine ⟨hf0, fun k hk ↦ ?_⟩
    rw [interfererLevel_binaryPowerAlloc]
    by_cases hkS : k ∈ S
    · simp only [hkS, ↓reduceIte, max_eq_right (hα i k)]
      exact (Finset.le_fold_max _).mpr (Or.inr ⟨k, Finset.mem_erase.mpr ⟨hk, hkS⟩, le_rfl⟩)
    · simp only [hkS, ↓reduceIte]; exact hf0
  · rw [Finset.fold_max_le]
    refine ⟨maxInterference_nonneg α (binaryPowerAlloc S) i, fun k hk ↦ ?_⟩
    obtain ⟨hki, hkS⟩ := Finset.mem_erase.mp hk
    have hlev : interfererLevel (α i k) (binaryPowerAlloc S k) = α i k := by
      simp only [interfererLevel_binaryPowerAlloc, hkS, ↓reduceIte, max_eq_right (hα i k)]
    rw [← hlev]
    exact interfererLevel_le_maxInterference α (binaryPowerAlloc S) hki

theorem userGdof_binaryPowerAlloc {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (S : Finset (Fin K)) (i : Fin K) :
    userGdof α (binaryPowerAlloc S) i =
      if i ∈ S then max 0 (α i i - maxInterference α (binaryPowerAlloc S) i) else 0 := by
  by_cases hi : i ∈ S
  · simp [userGdof_coe α (binaryPowerAlloc_of_mem hi), hi]
  · simp [userGdof_bot α (binaryPowerAlloc_of_notMem hi), hi]

private lemma rpow_maxInterference_le_denom {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) {P : ℝ} (hP : 1 ≤ P) :
    P ^ maxInterference α r i ≤
      1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) := by
  have hP0 : 0 ≤ P := by linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
    Finset.sum_nonneg (fun k _ ↦ linkPower_nonneg hP0 _ _)
  rcases eq_zero_or_exists_eq_maxInterference α r i with h0 | ⟨k₀, hk₀, hkeq⟩
  · rw [h0, Real.rpow_zero]; linarith
  · rw [hkeq]
    cases hrk : r k₀ with
    | bot => rw [interfererLevel_bot, Real.rpow_zero]; linarith
    | coe x =>
      rw [interfererLevel_coe]
      rcases le_total (α i k₀ + x) 0 with hle | hge
      · rw [max_eq_left hle, Real.rpow_zero]; linarith
      · rw [max_eq_right hge]
        have hterm : linkPower P (α i k₀) (r k₀) ≤
            ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
          Finset.single_le_sum (fun k _ ↦ linkPower_nonneg hP0 _ _)
            (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩)
        rw [hrk, linkPower_coe] at hterm; linarith

private lemma denom_le_card_mul_rpow_maxInterference {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) {P : ℝ} (hP : 1 ≤ P) :
    1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) ≤
      (K : ℝ) * P ^ maxInterference α r i := by
  let M := maxInterference α r i
  have hP0 : 0 ≤ P := by linarith
  have h1le : 1 ≤ P ^ M := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP (maxInterference_nonneg α r i)
  have hrew : 1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) =
      ∑ k : Fin K, (if k = i then 1 else linkPower P (α i k) (r k)) := by
    rw [(Finset.add_sum_erase Finset.univ
      (fun k : Fin K ↦ if k = i then (1 : ℝ) else linkPower P (α i k) (r k))
      (Finset.mem_univ i)).symm]
    simp only [↓reduceIte, add_right_inj]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    exact (ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hk).1)).symm
  rw [hrew]
  calc
    ∑ k : Fin K, (if k = i then 1 else linkPower P (α i k) (r k))
      ≤ ∑ _k : Fin K, P ^ M := by
        refine Finset.sum_le_sum (fun k _ ↦ ?_)
        split_ifs with hki
        · exact h1le
        · cases hrk : r k with
          | bot => rw [linkPower_bot]; exact Real.rpow_nonneg hP0 M
          | coe x =>
            rw [linkPower_coe]
            have hlev : α i k + x ≤ M :=
              (le_max_right 0 _).trans
                (le_of_eq_of_le (by simp [hrk]) (interfererLevel_le_maxInterference α r hki))
            exact Real.rpow_le_rpow_of_exponent_le hP hlev
    _ = (K : ℝ) * P ^ M := by simp

private lemma tendsto_const_div_logb_atTop (c : ℝ) :
    Tendsto (fun P : ℝ ↦ c / Real.logb 2 P) atTop (𝓝 0) := by
  have hlog : Tendsto (fun P : ℝ ↦ Real.logb 2 P) atTop atTop := by
    simp only [Real.logb]
    exact Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun P : ℝ ↦ ∑ i ∈ s, f i P) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- High-SNR GDoF limit for user `i`: as $P \to \infty$, `userRate α P r i / log₂ P` converges to
`userGdof α r i`. -/
theorem tendsto_userRate_div_logb_atTop {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) (i : Fin K) :
    Tendsto (fun P : ℝ ↦ userRate α P r i / Real.logb 2 P) atTop (𝓝 (userGdof α r i)) := by
  cases hri : r i with
  | bot =>
    simp only [userRate_bot α _ hri, userGdof_bot α hri, zero_div]
    exact tendsto_const_nhds
  | coe ri =>
    rw [userGdof_coe α hri]
    let M := maxInterference α r i
    let Δ := α i i + ri - M
    have hKposR : (0 : ℝ) < K := by exact_mod_cast Fin.pos i
    have hKinv_pos : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hKposR
    have hKinv_le : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fin.pos i)
    let lb : ℝ → ℝ := fun P ↦ Real.logb 2 ((K : ℝ)⁻¹) / Real.logb 2 P + max 0 Δ
    let ub : ℝ → ℝ := fun P ↦ Real.logb 2 2 / Real.logb 2 P + max 0 Δ
    have hlb_tendsto : Tendsto lb atTop (𝓝 (max 0 Δ)) := by
      simpa [lb, zero_add] using
        (tendsto_const_div_logb_atTop (Real.logb 2 ((K : ℝ)⁻¹))).add tendsto_const_nhds
    have hub_tendsto : Tendsto ub atTop (𝓝 (max 0 Δ)) := by
      simpa [ub, zero_add] using
        (tendsto_const_div_logb_atTop (Real.logb 2 2)).add tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto hub_tendsto ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
      have hP0 : 0 < P := by linarith
      have hP1 : 1 ≤ P := hP.le
      have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP
      have hD_lo : P ^ M ≤ 1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
        rpow_maxInterference_le_denom α r i hP1
      have hD_hi : 1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) ≤
          (K : ℝ) * P ^ M :=
        denom_le_card_mul_rpow_maxInterference α r i hP1
      have hPM_pos : 0 < P ^ M := Real.rpow_pos_of_pos hP0 M
      have hD_pos : 0 < 1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
        lt_of_lt_of_le hPM_pos hD_lo
      have hquot_lo : (K : ℝ)⁻¹ * P ^ Δ ≤
          P ^ (α i i + ri) / (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) := by
        calc
          (K : ℝ)⁻¹ * P ^ Δ = P ^ (α i i + ri) / ((K : ℝ) * P ^ M) := by
            rw [show Δ = (α i i + ri) - M from rfl, Real.rpow_sub hP0]; field_simp
          _ ≤ P ^ (α i i + ri) /
              (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hP0.le _) hD_pos hD_hi
      have harg_lo : (K : ℝ)⁻¹ * P ^ max 0 Δ ≤
          1 + P ^ (α i i + ri) /
            (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) := by
        rcases le_total Δ 0 with hΔ | hΔ
        · rw [max_eq_left hΔ, Real.rpow_zero, mul_one]
          have hq0 : 0 ≤ P ^ (α i i + ri) /
              (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) :=
            div_nonneg (Real.rpow_nonneg hP0.le _) hD_pos.le
          linarith
        · rw [max_eq_right hΔ]; linarith
      have hlog_lo : Real.logb 2 ((K : ℝ)⁻¹) + max 0 Δ * Real.logb 2 P ≤
          userRate α P r i := by
        rw [userRate_coe α P hri]
        have hmul_pos : 0 < (K : ℝ)⁻¹ * P ^ max 0 Δ :=
          mul_pos hKinv_pos (Real.rpow_pos_of_pos hP0 _)
        have hlog_eq : Real.logb 2 ((K : ℝ)⁻¹ * P ^ max 0 Δ) =
            Real.logb 2 ((K : ℝ)⁻¹) + max 0 Δ * Real.logb 2 P := by
          rw [Real.logb_mul hKinv_pos.ne' (Real.rpow_pos_of_pos hP0 _).ne']
          simp [Real.logb, Real.log_rpow hP0, mul_div_assoc]
        rw [← hlog_eq]
        exact Real.logb_le_logb_of_le (by norm_num) hmul_pos harg_lo
      have hdiv := div_le_div_of_nonneg_right hlog_lo hlogP.le
      simpa [lb, add_div, mul_div_assoc, div_self hlogP.ne'] using hdiv
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
      have hP0 : 0 < P := by linarith
      have hP1 : 1 ≤ P := hP.le
      have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP
      have hD_lo : P ^ M ≤ 1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) :=
        rpow_maxInterference_le_denom α r i hP1
      have hPM_pos : 0 < P ^ M := Real.rpow_pos_of_pos hP0 M
      have hquot_hi :
          P ^ (α i i + ri) / (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) ≤
            P ^ Δ :=
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hP0.le _) hPM_pos hD_lo).trans
          (Real.rpow_sub hP0 (α i i + ri) M).symm.le
      have harg_hi :
          1 + P ^ (α i i + ri) /
            (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) ≤
            2 * P ^ max 0 Δ := by
        have h1 : 1 ≤ P ^ max 0 Δ := by
          simpa using Real.rpow_le_rpow_of_exponent_le hP1 (le_max_left 0 Δ)
        have h2 : P ^ Δ ≤ P ^ max 0 Δ :=
          Real.rpow_le_rpow_of_exponent_le hP1 (le_max_right 0 Δ)
        linarith
      have harg_pos : 0 < 1 + P ^ (α i i + ri) /
          (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) := by
        have hq0 : 0 ≤ P ^ (α i i + ri) /
            (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) :=
          div_nonneg (Real.rpow_nonneg hP0.le _) (lt_of_lt_of_le hPM_pos hD_lo).le
        linarith
      have hlog_hi : userRate α P r i ≤
          Real.logb 2 2 + max 0 Δ * Real.logb 2 P := by
        rw [userRate_coe α P hri]
        have hlog_eq : Real.logb 2 (2 * P ^ max 0 Δ) =
            Real.logb 2 2 + max 0 Δ * Real.logb 2 P := by
          rw [Real.logb_mul two_ne_zero (Real.rpow_pos_of_pos hP0 _).ne']
          simp [Real.logb, Real.log_rpow hP0, mul_div_assoc]
        rw [← hlog_eq]
        exact Real.logb_le_logb_of_le (by norm_num) harg_pos harg_hi
      have hdiv := div_le_div_of_nonneg_right hlog_hi hlogP.le
      simpa [ub, add_div, mul_div_assoc, div_self hlogP.ne'] using hdiv

/-- Sum GDoF $D_\Sigma(\boldsymbol{\alpha}, \boldsymbol{r})$ achieved across all $K$ users by power
control and treating interference as noise. -/
noncomputable def sumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) : ℝ := ∑ i : Fin K, userGdof α r i

theorem sumGdof_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) : sumGdof α r = ∑ i : Fin K, userGdof α r i := by rfl

/-- High-SNR sum-GDoF limit: as $P \to \infty$, `sumRate α P r / log₂ P` converges to
`sumGdof α r`. -/
theorem tendsto_sumRate_div_logb_atTop {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin K → WithBot ℝ) :
    Tendsto (fun P : ℝ ↦ sumRate α P r / Real.logb 2 P) atTop (𝓝 (sumGdof α r)) := by
  simp only [sumRate_def, sumGdof_def, Finset.sum_div]
  exact tendsto_finset_sum_real _ _ _ (fun i _ ↦ tendsto_userRate_div_logb_atTop α r i)

/-- Every power allocation achieves nonnegative sum GDoF. -/
theorem sumGdof_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → WithBot ℝ) :
    0 ≤ sumGdof α r := Finset.sum_nonneg (fun i _ ↦ userGdof_nonneg α r i)

/-- Explicit finite-sum formula for `sumGdof` under `binaryPowerAlloc S` on a valid topology. -/
theorem sumGdof_binaryPowerAlloc_of_isTopology {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) (S : Finset (Fin K)) :
    sumGdof α (binaryPowerAlloc S) =
      ∑ i ∈ S, max 0 (α i i - (S.erase i).fold max 0 (fun k ↦ α i k)) := by
  rw [sumGdof_def, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    simp only [userGdof_binaryPowerAlloc, hi, ↓reduceIte,
      maxInterference_binaryPowerAlloc_of_isTopology hα]
  · intro i _ hi; simp only [userGdof_binaryPowerAlloc, hi, ↓reduceIte]

end Papers.arxiv_2205_02216

end
